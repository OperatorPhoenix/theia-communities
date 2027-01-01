"""theia_communities.adapters.email_org -- Organizational email (Enron/EU-Core/College) & dyadic CGA adapters."""
from __future__ import annotations

import bisect
from bisect import bisect_right
from collections import Counter, defaultdict
import csv
from dataclasses import dataclass
from datetime import datetime, timezone
from fractions import Fraction
import gzip
import io
import json
from pathlib import Path
from typing import Any, Mapping, Sequence
import zipfile

from theia_dynamics.core.schema import TheiaRefusal, theia_check
from ._common import (
    AdaptedStream,
    CGA_VOLLEY_SEC,
    DAY,
    EMAIL_BROADCAST_FANOUT,
    EMAIL_MAX_FANOUT,
    EMAIL_REPLY_WINDOW_SEC,
    EMAIL_SILENCE_TIMEOUT_SEC,
    ENRON_WINDOW,
    _EventBuilder,
    _add_lifecycle,
    _finish,
    _holiday_windows,
    _observed,
    _utc_ts,
)

@dataclass(frozen=True)
class EmailMessage:
    ts: int
    sender: str
    recipients: tuple[str, ...]
    cc_count: int = 0


def adapt_email_messages(
    messages: Sequence[EmailMessage],
    *,
    stream_id: str,
    group_of: Mapping[str, str] | None = None,
    horizon_end_ts: int | None = None,
) -> AdaptedStream:
    """Mass-conserving `1/k` fan-out mapping of routed messages (one row per recipient, `recipient_fanout = k`).

    Row kind: RESPONSE if the recipient sent to the sender within the prior 7 d (structural dyadic reply, latency =
    gap), else REQUEST. Horizon order: `1` if `k >= 4` (broadcast / CC-witness CYA), else `3` if sender and recipient
    sit in different public groups (cross-silo), else `2` if reciprocal, else `1`. A sub-broadcast REQUEST that draws
    no reply from that recipient within 14 d emits SILENCE_TIMEOUT. No headers beyond routing/time are read."""
    b = _EventBuilder()
    stats = defaultdict(int)
    activity: dict[str, list[tuple[int, int, str]]] = defaultdict(list)
    msgs = sorted(messages, key=lambda m: (m.ts, m.sender, m.recipients))
    last_sent: dict[tuple[str, str], tuple[int, int]] = {}
    open_requests: list[tuple[str, str, int, int]] = []
    g = group_of or {}
    has_groups = bool(group_of)
    end_ts = int(horizon_end_ts) if horizon_end_ts is not None else (msgs[-1].ts if msgs else 0)
    for mi, m in enumerate(msgs):
        rcpts = tuple(sorted({r for r in m.recipients if r and r != m.sender}))
        k = len(rcpts)
        if k == 0:
            stats["no_recipient_dropped"] += 1
            continue
        if k > EMAIL_MAX_FANOUT:
            stats["mass_broadcast_dropped"] += 1
            continue
        stats["messages"] += 1
        gs = g.get(m.sender, "org")
        ch = f"msg:{mi}"
        activity[m.sender].append((m.ts, 0, gs))
        for r in rcpts:
            back = last_sent.get((r, m.sender))
            is_reply = back is not None and 0 <= m.ts - back[0] <= EMAIL_REPLY_WINDOW_SEC
            reclag = b.reciprocity(m.sender, r, m.ts)
            if k >= EMAIL_BROADCAST_FANOUT:
                horizon = 1
            elif has_groups and g.get(r, "org") != gs:
                horizon = 3
            elif is_reply:
                horizon = 2
            else:
                horizon = 1
            key = b.add(
                m.ts, m.sender, gs, ch, "RESPONSE" if is_reply else "REQUEST", target=r,
                ref=back[1] if is_reply else None, latency=(m.ts - back[0]) if is_reply else None,
                horizon=horizon, reclag=reclag if horizon == 2 else None, fanout=k, mag=Fraction(1, k),
            )
            last_sent[(m.sender, r)] = (m.ts, key)
            if k < EMAIL_BROADCAST_FANOUT and not is_reply:
                open_requests.append((m.sender, r, m.ts, key))
        stats["rows"] += k
    # Silence timeouts: a sub-broadcast REQUEST whose recipient never wrote back within the timeout window
    # (emitted at `t_req + timeout`, i.e. only once that silence is actually observable).
    sends_by_pair: dict[tuple[str, str], list[int]] = defaultdict(list)
    for m in msgs:
        for r in set(m.recipients):
            sends_by_pair[(m.sender, r)].append(m.ts)
    for s, r, t_req, key in open_requests:
        backs = sends_by_pair.get((r, s), [])
        i = bisect_right(backs, t_req)
        answered = i < len(backs) and backs[i] <= t_req + EMAIL_SILENCE_TIMEOUT_SEC
        t_sil = t_req + EMAIL_SILENCE_TIMEOUT_SEC
        if not answered and t_sil <= end_ts:
            b.add(t_sil, s, g.get(s, "org"), f"sil:{s}>{r}", "SILENCE_TIMEOUT", target=r, ref=key)
            stats["silence_timeouts"] += 1
    _add_lifecycle(b, activity, end_ts=end_ts)
    drop = () if has_groups else ("group_id",)
    obs = _observed("group_id", "response_latency", "reciprocity_lag", "recipient_fanout", "absence_window",
                    drop=drop)
    return _finish(stream_id, b, obs, stats=stats)


def load_eu_core_messages(edges_path: str | Path, labels_path: str | Path | None = None) -> tuple[list[EmailMessage], dict[str, str]]:
    """SNAP `email-Eu-core-temporal` (`SRC TGT TS`): same-(sender, second) edges form one message (Benson convention)."""
    groups: dict[tuple[int, str], list[str]] = defaultdict(list)
    with gzip.open(Path(edges_path), "rt", encoding="utf-8") as f:
        for line in f:
            p = line.split()
            if len(p) < 3 or line.startswith("#"):
                continue
            groups[(int(p[2]), p[0])].append(p[1])
    base = _utc_ts(2003, 10, 1)  # SNAP timestamps are relative seconds; anchor is an arbitrary fixed origin.
    msgs = [EmailMessage(ts=base + ts, sender=f"eu{s}", recipients=tuple(f"eu{r}" for r in rs))
            for (ts, s), rs in groups.items()]
    group_of: dict[str, str] = {}
    if labels_path is not None:
        with gzip.open(Path(labels_path), "rt", encoding="utf-8") as f:
            for line in f:
                p = line.split()
                if len(p) >= 2:
                    group_of[f"eu{p[0]}"] = f"dept{p[1]}"
    return msgs, group_of


def _enron_from_csv_text(text: str, window: tuple[int, int] = ENRON_WINDOW) -> tuple[list[EmailMessage], dict[str, int]]:
    by_cust: dict[str, dict[str, int]] = defaultdict(lambda: defaultdict(int))
    raw: list[tuple[int, str, tuple[str, ...], int]] = []
    st: dict[str, int] = defaultdict(int)
    for r in csv.DictReader(io.StringIO(text, newline="")):
        try:
            ts = int(r["unix_ts"])
        except (TypeError, ValueError):
            st["bad_ts"] += 1
            continue
        frm = (r.get("from") or "").strip().lower()
        if not frm:
            continue
        cust = r.get("custodian") or ""
        if cust:
            by_cust[cust][frm] += 1
        cc = r.get("cc") or ""
        rc = tuple(x for x in ((r.get("to") or "") + ";" + cc + ";" + (r.get("bcc") or "")).split(";") if x)
        raw.append((ts, frm, rc, len([x for x in cc.split(";") if x])))
    core: set[str] = set()
    for cnt in by_cust.values():
        best = sorted(cnt.items(), key=lambda kv: (-kv[1], kv[0]))[0][0]
        if best.endswith("@enron.com"):
            core.add(best)
    st["raw_rows"] = len(raw)
    st["core_addresses"] = len(core)
    seen: set[tuple[int, str, tuple[str, ...]]] = set()
    msgs: list[EmailMessage] = []
    for ts, frm, rc, ncc in raw:
        if not (window[0] <= ts < window[1]):
            st["out_of_window"] += 1
            continue
        if frm not in core:
            continue
        rcore = tuple(sorted({x for x in rc if x in core and x != frm}))
        if not rcore:
            continue
        key = (ts, frm, tuple(sorted(set(rc))))
        if key in seen:
            st["duplicate_copies"] += 1
            continue
        seen.add(key)
        msgs.append(EmailMessage(ts=ts, sender=frm, recipients=rcore, cc_count=ncc))
    st["messages"] = len(msgs)
    return msgs, dict(st)


def load_enron_routing_messages(path: str | Path, *, window: tuple[int, int] = ENRON_WINDOW) -> tuple[list[EmailMessage], dict[str, int]]:
    """CMU Enron routing headers (`unix_ts,from,to,cc,bcc,custodian,message_id`) restricted to the FERC custodian core.

    Core address of each custodian mailbox = its plurality `From` address (deterministic). Duplicate copies across
    mailboxes are collapsed on `(ts, sender, recipient-set)`; only core->core routing inside `window` is kept."""
    with gzip.open(Path(path), "rt", encoding="utf-8", newline="") as f:
        return _enron_from_csv_text(f.read(), window)



@dataclass(frozen=True)
class Utterance:
    uid: str
    conversation_id: str
    speaker: str
    reply_to: str | None
    ts: int
    is_section_header: bool = False


def utterance_from_convokit(obj: Mapping[str, Any]) -> Utterance:
    """Keep ONLY structural keys from a ConvoKit utterance record (text/labels/parses are dropped here)."""
    meta = obj.get("meta") or {}
    rt = obj.get("reply-to", obj.get("reply_to"))
    return Utterance(
        uid=str(obj["id"]),
        conversation_id=str(obj.get("conversation_id") or obj.get("root") or obj["id"]),
        speaker=str(obj.get("speaker") or obj.get("user") or ""),
        reply_to=None if rt is None else str(rt),
        ts=int(float(obj.get("timestamp") or 0)),
        is_section_header=bool(meta.get("is_section_header", False)),
    )


def adapt_cga_conversation(utts: Sequence[Utterance], *, stream_id: str, group_id: str = "talk") -> AdaptedStream:
    """Reply tree -> events: root REQUEST, replies RESPONSE to the parent's speaker (latency = parent gap), JOIN on a
    speaker's first turn. Horizon: `1` = immediate A-B-A volley (< 1 h), `3` = third-party entry into a dyad,
    `2` = delayed reciprocal reply, else `1`."""
    b = _EventBuilder()
    stats = defaultdict(int)
    by_id: dict[str, tuple[Utterance, int]] = {}
    seen: set[str] = set()
    parties: set[str] = set()
    for u in sorted(utts, key=lambda x: (x.ts, x.uid)):
        if u.is_section_header or not u.speaker:
            stats["headers_skipped"] += 1
            continue
        ch = f"conv:{u.conversation_id}"
        if u.speaker not in seen:
            b.add(u.ts, u.speaker, group_id, f"life:{u.speaker}", "JOIN")
            seen.add(u.speaker)
        parent = by_id.get(u.reply_to) if u.reply_to else None
        if parent is None:
            key = b.add(u.ts, u.speaker, group_id, ch, "REQUEST")
        else:
            pu, pkey = parent
            target = pu.speaker if pu.speaker != u.speaker else None
            lat = max(0, u.ts - pu.ts)
            reclag = b.reciprocity(u.speaker, target, u.ts)
            grand = by_id.get(pu.reply_to) if pu.reply_to else None
            if grand is not None and grand[0].speaker == u.speaker and lat < CGA_VOLLEY_SEC:
                horizon = 1
            elif target is not None and len(parties) >= 2 and u.speaker not in parties:
                horizon = 3
            elif reclag is not None:
                horizon = 2
            else:
                horizon = 1
            key = b.add(u.ts, u.speaker, group_id, ch, "RESPONSE", target=target, ref=pkey, latency=lat,
                        horizon=horizon, reclag=reclag if horizon == 2 else None)
        parties.add(u.speaker)
        by_id[u.uid] = (u, key)
        stats["utterances"] += 1
    obs = _observed("response_latency", "reciprocity_lag")
    return _finish(stream_id, b, obs, calendar=None, holidays=False, stats=stats)


def load_cga_utterances(zip_path: str | Path) -> dict[str, list[Utterance]]:
    """Stream `utterances.jsonl` from the ConvoKit zip keeping only structural keys (text never retained)."""
    out: dict[str, list[Utterance]] = defaultdict(list)
    with zipfile.ZipFile(Path(zip_path)) as z:
        name = next(n for n in z.namelist() if n.endswith("utterances.jsonl"))
        with z.open(name) as fh:
            for raw in io.TextIOWrapper(fh, encoding="utf-8"):
                if not raw.strip():
                    continue
                u = utterance_from_convokit(json.loads(raw))
                out[u.conversation_id].append(u)
    return dict(out)


def cga_label_manifest(zip_path: str | Path) -> dict[str, Any]:
    """LABEL SIDE ONLY: `pair_id`, conversation outcome, page id (validation runner use only)."""
    with zipfile.ZipFile(Path(zip_path)) as z:
        name = next(n for n in z.namelist() if n.endswith("conversations.json"))
        convs = json.loads(z.read(name))
    out = {}
    for cid, meta in convs.items():
        m = meta.get("meta", meta) if isinstance(meta, Mapping) else {}
        out[str(cid)] = {
            "pair_id": str(m.get("pair_id")),
            "derailed": bool(m.get("conversation_has_personal_attack", False)),
            "page_id": str(m.get("page_id")),
            "split": str(m.get("split", "")),
        }
    return out




def load_college_temporal_messages(gz_path: str | Path) -> list[EmailMessage]:
    """Load UC Irvine `CollegeMsg.txt.gz` (`src dst unix_ts`) into `EmailMessage` records (`0` text)."""
    grouped: dict[tuple[int, str], list[str]] = defaultdict(list)
    with gzip.open(Path(gz_path), "rt", encoding="utf-8") as f:
        for line in f:
            p = line.split()
            if len(p) >= 3:
                try:
                    u_s = f"uci_{int(p[0])}"
                    u_t = f"uci_{int(p[1])}"
                    ts = int(p[2])
                except ValueError:
                    continue
                if u_s != u_t:
                    grouped[(ts, u_s)].append(u_t)
    msgs = [
        EmailMessage(ts=ts, sender=s, recipients=tuple(sorted(set(rs))))
        for (ts, s), rs in sorted(grouped.items())
        if rs
    ]
    return msgs

