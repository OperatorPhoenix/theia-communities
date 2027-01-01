"""theia_communities.adapters.github_asfi -- GitHub OSS & Apache Incubator (ASFI) zero-NLP adapters."""
from __future__ import annotations

from bisect import bisect_right
from collections import Counter, defaultdict
import csv
from dataclasses import dataclass
from fractions import Fraction
import gzip
import io
import json
from pathlib import Path
import re
from typing import Any, Mapping, Sequence
import zipfile

from theia_dynamics.core.schema import TheiaRefusal, theia_check
from ._common import (
    AdaptedStream,
    DAY,
    EMAIL_BROADCAST_FANOUT,
    EMAIL_MAX_FANOUT,
    EMAIL_REPLY_WINDOW_SEC,
    EMAIL_SILENCE_TIMEOUT_SEC,
    GITHUB_SILENCE_TIMEOUT_SEC,
    WEEK,
    _ASFI_BOT_RE,
    _BOT_RE,
    _EventBuilder,
    _GH_TIER,
    _add_lifecycle,
    _finish,
    _holiday_windows,
    _iso_to_ts,
    _observed,
    _utc_ts,
)


def _is_bot(login: str | None, utype: str | None) -> bool:
    if not login:
        return True
    if (utype or "") == "Bot":
        return True
    return bool(_BOT_RE.search(login))


def adapt_github_slices(
    slices: Sequence[Mapping[str, Any]],
    *,
    stream_id: str,
    horizon_end_ts: int | None = None,
) -> AdaptedStream:
    """Map one or more GitHub structural slices (`{repo, window, issues[], comments[]}`) into one telemetry stream.

    Per thread (`channel = repo#number`): open -> REQUEST; each later comment -> RESPONSE to the previous distinct
    poster (latency = gap to that post); first core-tier (`OWNER/MEMBER`) responder after >= 1 lower-tier responder ->
    ESCALATE (`hops` = distinct prior responders); merged PR -> CONTRIBUTE (`knob=+1`); unmerged closed PR with a
    tier>=1 gatekeeper in-thread -> REVERT_CONTEST (`knob=-1`); no non-opener reply within 30 d -> SILENCE_TIMEOUT.
    Bots (`type == "Bot"`, `[bot]`, `-bot`) are stripped before mapping."""
    b = _EventBuilder()
    activity: dict[str, list[tuple[int, int, str]]] = defaultdict(list)
    stats = defaultdict(int)
    end_ts = 0
    threads: list[tuple[str, Mapping[str, Any], list[Mapping[str, Any]]]] = []
    for sl in slices:
        repo = str(sl["repo"])
        win = sl.get("window") or [None, None]
        if win[1]:
            end_ts = max(end_ts, _utc_ts(*[int(x) for x in str(win[1]).split("-")]) + DAY - 1)
        by_num: dict[int, list[Mapping[str, Any]]] = defaultdict(list)
        for cm in sl.get("comments", []):
            by_num[int(cm["number"])].append(cm)
        for it in sl.get("issues", []):
            threads.append((repo, it, sorted(by_num.get(int(it["number"]), []), key=lambda c: (c["created_at"], c.get("id", 0)))))
    if horizon_end_ts is not None:
        end_ts = int(horizon_end_ts)
    threads.sort(key=lambda x: (x[1]["created_at"], x[0], int(x[1]["number"])))
    for repo, it, comments in threads:
        opener = it.get("user")
        if _is_bot(opener, it.get("user_type")):
            stats["bot_threads_dropped"] += 1
            continue
        t_open = _iso_to_ts(it["created_at"])
        if t_open is None or (end_ts > 0 and t_open > end_ts):
            continue
        ch = f"{repo}#{int(it['number'])}"
        l_open = _GH_TIER.get(str(it.get("author_association") or ""), 0)
        k_open = b.add(t_open, opener, repo, ch, "REQUEST", layer=l_open, horizon=1)
        activity[opener].append((t_open, l_open, repo))
        stats["threads"] += 1
        stats["prs"] += int(bool(it.get("is_pr")))
        last_poster, last_ts, last_key = opener, t_open, k_open
        responders: list[str] = []
        responder_tiers: list[int] = []
        escalated = False
        first_reply_ts: int | None = None
        gatekeeper: str | None = None
        gate_tier = 0
        for cm in comments:
            who = cm.get("user")
            if _is_bot(who, cm.get("user_type")):
                stats["bot_comments_dropped"] += 1
                continue
            tc = _iso_to_ts(cm["created_at"])
            if tc is None or tc < t_open or (end_ts > 0 and tc > end_ts):
                continue
            lc = _GH_TIER.get(str(cm.get("author_association") or ""), 0)
            if who == last_poster:
                target = None if who == opener else opener
                lat = None
            else:
                target = last_poster
                lat = tc - last_ts
            reclag = b.reciprocity(who, target, tc)
            if target is not None and lc >= 1 and target == opener and l_open == 0:
                horizon = 3
            elif reclag is not None:
                horizon = 2
            else:
                horizon = 1
            key = b.add(tc, who, repo, ch, "RESPONSE", target=target, layer=lc, ref=last_key, latency=lat,
                        horizon=horizon, reclag=reclag if horizon == 2 else None)
            stats["comments"] += 1
            activity[who].append((tc, lc, repo))
            if who != opener:
                if first_reply_ts is None:
                    first_reply_ts = tc
                if lc >= 2 and not escalated and responders and max(responder_tiers) < 2:
                    b.add(tc, who, repo, ch, "ESCALATE", target=opener, layer=lc, ref=k_open,
                          hops=len(set(responders)), horizon=1)
                    escalated = True
                    stats["escalations"] += 1
                if lc >= 2:
                    escalated = True
                responders.append(who)
                responder_tiers.append(lc)
                if lc >= 1:
                    gatekeeper, gate_tier = who, lc
            last_poster, last_ts, last_key = who, tc, key
        if first_reply_ts is None or first_reply_ts - t_open > GITHUB_SILENCE_TIMEOUT_SEC:
            t_sil = t_open + GITHUB_SILENCE_TIMEOUT_SEC
            if t_sil <= end_ts:
                b.add(t_sil, opener, repo, ch, "SILENCE_TIMEOUT", layer=l_open, ref=k_open)
                stats["silence_timeouts"] += 1
        if it.get("is_pr"):
            t_m = _iso_to_ts(it.get("merged_at"))
            t_c = _iso_to_ts(it.get("closed_at"))
            if t_m is not None and (end_ts == 0 or t_m <= end_ts):
                b.add(t_m, opener, repo, ch, "CONTRIBUTE", layer=l_open, ref=k_open, knob=1,
                      latency=t_m - t_open, horizon=1)
                stats["merged"] += 1
            elif t_c is not None and gatekeeper is not None and (end_ts == 0 or t_c <= end_ts):
                b.add(t_c, gatekeeper, repo, ch, "REVERT_CONTEST", target=opener, layer=gate_tier, ref=k_open,
                      knob=-1, latency=t_c - t_open, horizon=1)
                stats["rejected"] += 1
    _add_lifecycle(b, activity, end_ts=end_ts, tiered=True)
    obs = _observed("group_id", "layer_rank", "response_latency", "reciprocity_lag", "escalation_hops",
                    "knob_direction", "absence_window")
    return _finish(stream_id, b, obs, stats=stats)


def load_github_slice(path: str | Path) -> dict[str, Any]:
    with gzip.open(Path(path), "rt", encoding="utf-8") as g:
        return json.load(g)



@dataclass(frozen=True)
class ASFIRawPodling:
    """Label-free structural event bundle for one Apache Incubator podling (`emails` + `commits`)."""

    podling_id: str
    n_months: int
    email_rows: tuple[tuple[int, str, str], ...]
    commit_rows: tuple[tuple[int, str, str], ...]


def _norm_asfi_person(raw_id: str, id_map: Mapping[str, str]) -> str | None:
    mapped = id_map.get(raw_id, raw_id).strip()
    if not mapped or _ASFI_BOT_RE.search(mapped):
        return None
    if mapped.count(" ") == 1:
        first, last = mapped.split(" ")
        if first and last:
            mapped = first[:1].upper() + last.lower()
    return mapped


def _norm_asfi_module(raw_file: str) -> str:
    s = raw_file.strip().lower()
    if not s:
        return "mod_core"
    ext = s.rsplit(".", 1)[-1] if "." in s else s
    clean = re.sub(r"[^a-z0-9_]+", "", ext)[:16]
    return f"mod_{clean}" if clean else "mod_core"


def adapt_asfi_podling(
    podling: ASFIRawPodling | Mapping[str, Any],
    *,
    stream_id: str | None = None,
    horizon_end_ts: int | None = None,
) -> AdaptedStream:
    """Map one ASFI podling's timestamped directed emails + module commits into a `theia_telemetry_event_v1` stream.

    Hard label quarantine: refuses any mapping carrying `status`, `retired`, `graduated`, or `outcome`.
    Zero NLP/text: reads only `(timestamp, canonical_author, canonical_respondent_or_file_extension)`.
    """
    if isinstance(podling, Mapping):
        leaked_keys = set(podling.keys()) & {"status", "retired", "graduated", "outcome", "intro", "text"}
        if leaked_keys:
            raise TheiaRefusal(f"[TELEMETRY-LABEL-QUARANTINE] ASFI adapter refuses label/text keys {sorted(leaked_keys)}")
        pid = str(podling["podling_id"])
        em_rows = tuple((int(r[0]), str(r[1]), str(r[2])) for r in podling.get("email_rows", ()))
        cm_rows = tuple((int(r[0]), str(r[1]), str(r[2])) for r in podling.get("commit_rows", ()))
    else:
        pid = str(podling.podling_id)
        em_rows = podling.email_rows
        cm_rows = podling.commit_rows

    sid = stream_id or f"asfi_p{pid}"
    b = _EventBuilder()
    stats: dict[str, int] = defaultdict(int)
    activity: dict[str, list[tuple[int, int, str]]] = defaultdict(list)

    # Collapse simultaneous multi-file commits `(ts, author)` into one commit event with plurality module
    commit_buckets: dict[tuple[int, str], list[str]] = defaultdict(list)
    for ts, auth, mod in cm_rows:
        if not auth or _ASFI_BOT_RE.search(auth):
            stats["bot_commits_dropped"] += 1
            continue
        if horizon_end_ts is not None and ts > horizon_end_ts:
            continue
        commit_buckets[(int(ts), auth)].append(_norm_asfi_module(mod))

    # Collapse simultaneous multi-recipient emails `(ts, sender)` into mass-conserving `1/k` rows
    email_buckets: dict[tuple[int, str], set[str]] = defaultdict(set)
    for ts, snd, rcv in em_rows:
        if not snd or not rcv or snd == rcv:
            continue
        if _ASFI_BOT_RE.search(snd) or _ASFI_BOT_RE.search(rcv):
            stats["bot_emails_dropped"] += 1
            continue
        if horizon_end_ts is not None and ts > horizon_end_ts:
            continue
        email_buckets[(int(ts), snd)].add(rcv)

    # Merge commits and emails chronologically so actor tier (`layer_rank`) & module (`group_id`) evolve causally!
    merged_actions: list[tuple[int, int, str, Any]] = []
    for (ts, auth), mods in commit_buckets.items():
        merged_actions.append((ts, 0, auth, mods))
    for (ts, snd), rcpts in email_buckets.items():
        merged_actions.append((ts, 1, snd, tuple(sorted(rcpts))))
    merged_actions.sort(key=lambda item: (item[0], item[1], item[2]))

    actor_commit_cnt: dict[str, int] = defaultdict(int)
    actor_mod_cnt: dict[str, dict[str, int]] = defaultdict(lambda: defaultdict(int))
    last_sent: dict[tuple[str, str], tuple[int, int]] = {}
    open_requests: list[tuple[str, str, int, int, str, int]] = []
    sends_by_pair: dict[tuple[str, str], list[int]] = defaultdict(list)

    def _actor_tier(actor: str) -> int:
        c = actor_commit_cnt.get(actor, 0)
        if c >= 20:
            return 2
        if c >= 1:
            return 1
        return 0

    def _actor_group(actor: str) -> str:
        mc = actor_mod_cnt.get(actor)
        if not mc:
            return "mailing_list"
        best_c = max(mc.values())
        return next(m for m, c in sorted(mc.items()) if c == best_c)

    max_ts_seen = 0
    for idx_act, (ts, kind_flag, actor, payload) in enumerate(merged_actions):
        if ts > max_ts_seen:
            max_ts_seen = ts
        if kind_flag == 0:
            # Git/SVN commit
            mods_list: list[str] = payload
            mod_counts: dict[str, int] = defaultdict(int)
            for m in mods_list:
                mod_counts[m] += 1
                actor_mod_cnt[actor][m] += 1
            best_mc = max(mod_counts.values())
            prim_mod = next(m for m, c in sorted(mod_counts.items()) if c == best_mc)
            prior_c = actor_commit_cnt[actor]
            actor_commit_cnt[actor] = prior_c + 1
            tier = _actor_tier(actor)
            if len(mod_counts) >= 2:
                hor = 3
            elif prior_c >= 1:
                hor = 2
            else:
                hor = 1
            b.add(ts, actor, prim_mod, f"commit:{prim_mod}", "CONTRIBUTE", layer=tier, horizon=hor)
            activity[actor].append((ts, tier, prim_mod))
            stats["commits"] += 1
        else:
            # Directed mailing-list interaction(s)
            rcpts_tup: tuple[str, ...] = payload
            k = len(rcpts_tup)
            if k == 0 or k > EMAIL_MAX_FANOUT:
                continue
            tier_s = _actor_tier(actor)
            grp_s = _actor_group(actor)
            ch = f"ml:{idx_act}"
            activity[actor].append((ts, tier_s, grp_s))
            stats["email_messages"] += 1
            for r in rcpts_tup:
                sends_by_pair[(actor, r)].append(ts)
                tier_r = _actor_tier(r)
                grp_r = _actor_group(r)
                back = last_sent.get((r, actor))
                is_reply = back is not None and 0 <= ts - back[0] <= EMAIL_REPLY_WINDOW_SEC
                reclag = b.reciprocity(actor, r, ts)
                if k >= EMAIL_BROADCAST_FANOUT:
                    hor = 1
                elif (tier_s >= 1 and tier_r == 0) or (grp_s != "mailing_list" and grp_r != "mailing_list" and grp_s != grp_r):
                    hor = 3
                elif is_reply or reclag is not None:
                    hor = 2
                else:
                    hor = 1
                hops = 1 if (is_reply and tier_s == 2 and tier_r == 0) else 0
                key = b.add(
                    ts,
                    actor,
                    grp_s,
                    ch,
                    "RESPONSE" if is_reply else "REQUEST",
                    target=r,
                    layer=tier_s,
                    ref=back[1] if is_reply else None,
                    latency=(ts - back[0]) if is_reply else None,
                    horizon=hor,
                    reclag=reclag if hor == 2 else None,
                    hops=hops,
                    fanout=k,
                    mag=Fraction(1, k),
                )
                last_sent[(actor, r)] = (ts, key)
                if k < EMAIL_BROADCAST_FANOUT and not is_reply:
                    open_requests.append((actor, r, ts, key, grp_s, tier_s))
            stats["email_edges"] += k

    end_ts = int(horizon_end_ts) if horizon_end_ts is not None else max_ts_seen
    for s, r, t_req, key, grp_s, tier_s in open_requests:
        backs = sends_by_pair.get((r, s), [])
        i = bisect_right(backs, t_req)
        answered = i < len(backs) and backs[i] <= t_req + EMAIL_SILENCE_TIMEOUT_SEC
        t_sil = t_req + EMAIL_SILENCE_TIMEOUT_SEC
        if not answered and t_sil <= end_ts:
            b.add(t_sil, s, grp_s, f"sil:{s}>{r}", "SILENCE_TIMEOUT", target=r, layer=tier_s, ref=key)
            stats["silence_timeouts"] += 1

    _add_lifecycle(b, activity, end_ts=end_ts, min_events=10, tiered=False)
    obs = _observed(
        "group_id",
        "layer_rank",
        "response_latency",
        "reciprocity_lag",
        "escalation_hops",
        "recipient_fanout",
        "absence_window",
    )
    return _finish(sid, b, obs, stats=stats)


def load_asfi_raw_podlings(
    explorer_zip_path: str | Path,
    *,
    max_months: int | None = None,
    min_months: int = 6,
) -> dict[str, ASFIRawPodling]:
    """Load label-free `ASFIRawPodling` bundles from `ASFI_Project_Explorer.zip` (`monthly_data/`).

    Never opens `lists_2019_8.csv` or `project_info.json` (strict outcome quarantine).
    If `max_months` is provided (e.g. `max_months=12`), loads only `month1..month{max_months}` for
    strict early-stage prefix prediction before late-incubation retirement decay.
    """
    zpath = Path(explorer_zip_path)
    em_files: dict[str, list[tuple[int, str]]] = defaultdict(list)
    cm_files: dict[str, list[tuple[int, str]]] = defaultdict(list)
    with zipfile.ZipFile(zpath) as z:
        idm_name = next(n for n in z.namelist() if n.endswith("id_name_match_final.json"))
        id_map: dict[str, str] = json.loads(z.read(idm_name).decode("utf-8"))
        for n in z.namelist():
            if not n.endswith(".csv") or "/monthly_data/" not in n:
                continue
            parts = n.split("/")
            # <root>/monthly_data/{emails_monthly|commits_monthly}/<pid>/month<m>.csv
            if len(parts) < 5:
                continue
            kind_dir, pid, fname = parts[2], parts[3], parts[4]
            if not fname.startswith("month"):
                continue
            try:
                m_num = int(fname[5:-4])
            except ValueError:
                continue
            if max_months is not None and m_num > int(max_months):
                continue
            if kind_dir == "emails_monthly":
                em_files[pid].append((m_num, n))
            elif kind_dir == "commits_monthly":
                cm_files[pid].append((m_num, n))

        all_pids = sorted(set(em_files.keys()) | set(cm_files.keys()), key=lambda s: (len(s), s))
        out: dict[str, ASFIRawPodling] = {}
        for pid in all_pids:
            m_set = {m for m, _ in em_files.get(pid, ())} | {m for m, _ in cm_files.get(pid, ())}
            if len(m_set) < int(min_months):
                continue
            em_rows: list[tuple[int, str, str]] = []
            for _, fn in sorted(em_files.get(pid, ())):
                text = z.read(fn).decode("utf-8", errors="replace")
                for ln in text.splitlines()[1:]:
                    p = ln.split(",")
                    if len(p) < 3:
                        continue
                    ts = _iso_to_ts(p[0].strip())
                    if ts is None:
                        continue
                    snd = _norm_asfi_person(p[1].strip(), id_map)
                    rcv = _norm_asfi_person(p[2].strip(), id_map)
                    if snd and rcv and snd != rcv:
                        em_rows.append((ts, snd, rcv))
            cm_rows: list[tuple[int, str, str]] = []
            for _, fn in sorted(cm_files.get(pid, ())):
                text = z.read(fn).decode("utf-8", errors="replace")
                for ln in text.splitlines()[1:]:
                    p = ln.split(",", 2)
                    if len(p) < 3:
                        continue
                    ts = _iso_to_ts(p[0].strip())
                    if ts is None:
                        continue
                    auth = _norm_asfi_person(p[1].strip(), id_map)
                    if auth:
                        cm_rows.append((ts, auth, p[2].strip()))
            out[pid] = ASFIRawPodling(
                podling_id=pid,
                n_months=len(m_set),
                email_rows=tuple(em_rows),
                commit_rows=tuple(cm_rows),
            )
    return out


def asfi_label_manifest(explorer_zip_path: str | Path) -> dict[str, dict[str, Any]]:
    """LABEL SIDE ONLY: map `listid` -> `{"name", "alias", "status_code", "outcome", "retired", "start_date", "end_date"}`."""
    out: dict[str, dict[str, Any]] = {}
    with zipfile.ZipFile(Path(explorer_zip_path)) as z:
        csv_name = next(n for n in z.namelist() if n.endswith("lists_2019_8.csv"))
        rows = csv.DictReader(io.StringIO(z.read(csv_name).decode("utf-8-sig")))
        for r in rows:
            pid = str(r["listid"]).strip()
            st = str(r["status"]).strip()
            if st == "1":
                outcome, retired = "Graduated", False
            elif st == "2":
                outcome, retired = "Retired", True
            else:
                outcome, retired = "Incubating", None
            out[pid] = {
                "podling_id": pid,
                "name": str(r.get("listname") or "").strip(),
                "alias": str(r.get("pj_alias") or "").strip(),
                "status_code": st,
                "outcome": outcome,
                "retired": retired,
                "start_date": str(r.get("start_date") or "").strip(),
                "end_date": str(r.get("end_date") or "").strip(),
            }
    return out

