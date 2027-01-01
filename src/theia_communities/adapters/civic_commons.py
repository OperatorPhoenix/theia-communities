"""theia_communities.adapters.civic_commons -- Wikipedia RfA, HTG, Dannenberg, Bitcoin Trust, Polycentric Crisis & StackExchange adapters."""
from __future__ import annotations

from collections import Counter, defaultdict
import csv
from dataclasses import dataclass
from datetime import datetime, timezone
from fractions import Fraction
import gzip
import io
import json
from pathlib import Path
import re
from typing import Any, Iterable, Mapping, Sequence
import xml.etree.ElementTree as ET
import zipfile

from theia_dynamics.core.schema import TheiaRefusal, theia_check
from ._common import (
    AdaptedStream,
    DAY,
    HTG_MAX_PERIOD,
    WEEK,
    _EventBuilder,
    _add_lifecycle,
    _finish,
    _holiday_windows,
    _iso_to_ts,
    _observed,
    _parse_flexible_date_ts,
    _utc_ts,
)


_RFA_DATE_FORMATS = ("%H:%M, %d %B %Y", "%H:%M, %d %b %Y", "%H:%M, %B %d, %Y", "%H:%M, %b %d, %Y")


def _parse_rfa_date(s: str) -> int | None:
    s = s.strip()
    for fmt in _RFA_DATE_FORMATS:
        try:
            return int(datetime.strptime(s, fmt).replace(tzinfo=timezone.utc).timestamp())
        except ValueError:
            continue
    return None


def iter_wiki_rfa_records(lines: Iterable[str], *, with_outcome: bool = False) -> Iterable[dict[str, str]]:
    """Yield RfA ballot blocks. `TXT` is always discarded here; `RES` is yielded only for the label manifest."""
    keep = {"SRC", "TGT", "VOT", "YEA", "DAT"} | ({"RES"} if with_outcome else set())
    cur: dict[str, str] = {}
    for line in lines:
        line = line.rstrip("\n")
        if not line.strip():
            if cur:
                yield cur
                cur = {}
            continue
        if ":" not in line:
            continue
        k, v = line.split(":", 1)
        if k in keep:
            cur[k] = v
    if cur:
        yield cur


def adapt_wiki_rfa(records: Iterable[Mapping[str, str]], *, stream_id: str = "wiki_rfa") -> AdaptedStream:
    """Ballot -> event. Channel = `(candidate, year)`. Nomination proxy REQUEST by the candidate at the channel's first
    ballot; ballots: `+1` CONTRIBUTE (`knob=+1`), `0` DISSENT_VOICE, `-1` REVERT_CONTEST (`knob=-1`), latency = gap to
    the REQUEST. Tier: `2` = voter previously stood as a candidate, `1` = >= 10 prior ballots, `0` otherwise.
    Horizon: `3` = support of a first-time candidate, `2` = reciprocal ballot (candidate earlier voted on the voter),
    `1` otherwise. Never reads `TXT` or `RES`."""
    stats = defaultdict(int)
    ballots: list[tuple[int, str, str, int, str]] = []
    for r in records:
        if "RES" in r or "TXT" in r:
            raise TheiaRefusal("[TELEMETRY-LABEL-QUARANTINE] wiki-RfA adapter refuses records carrying RES/TXT")
        src, tgt = (r.get("SRC") or "").strip(), (r.get("TGT") or "").strip()
        ts = _parse_rfa_date(r.get("DAT") or "")
        if not src or not tgt or ts is None:
            stats["unparsed_dropped"] += 1
            continue
        try:
            vot = int((r.get("VOT") or "0").strip())
        except ValueError:
            stats["unparsed_dropped"] += 1
            continue
        ballots.append((ts, src, tgt, max(-1, min(1, vot)), (r.get("YEA") or "").strip()))
    ballots.sort()
    b = _EventBuilder()
    prior_votes: dict[str, int] = defaultdict(int)
    stood: dict[str, int] = {}
    first_channel: dict[str, str] = {}
    chan_req: dict[str, tuple[int, int]] = {}
    voted_on: set[tuple[str, str]] = set()
    seen_actor: set[str] = set()
    for ts, src, tgt, vot, yea in ballots:
        ch = f"rfa:{tgt}|{yea}"
        if ch not in chan_req:
            first_time = tgt not in stood
            first_channel.setdefault(tgt, ch)
            stood.setdefault(tgt, ts)
            if tgt not in seen_actor:
                b.add(ts, tgt, "rfa", f"life:{tgt}", "JOIN")
                seen_actor.add(tgt)
            chan_req[ch] = (ts, b.add(ts, tgt, "rfa", ch, "REQUEST", layer=_rfa_tier(tgt, ts, prior_votes, stood),
                                       horizon=3 if first_time else 1))
            stats["candidacies"] += 1
        if src not in seen_actor:
            b.add(ts, src, "rfa", f"life:{src}", "JOIN")
            seen_actor.add(src)
        t_req, k_req = chan_req[ch]
        tier = _rfa_tier(src, ts, prior_votes, stood)
        first_time_cand = first_channel.get(tgt) == ch
        reclag = b.reciprocity(src, tgt, ts)
        if vot > 0 and first_time_cand:
            horizon = 3
        elif (tgt, src) in voted_on:
            horizon = 2
        else:
            horizon = 1
        kind = "CONTRIBUTE" if vot > 0 else ("REVERT_CONTEST" if vot < 0 else "DISSENT_VOICE")
        b.add(ts, src, "rfa", ch, kind, target=tgt, layer=tier, ref=k_req, latency=ts - t_req, horizon=horizon,
              reclag=reclag if horizon == 2 else None, knob=vot)
        voted_on.add((src, tgt))
        prior_votes[src] += 1
        stats["ballots"] += 1
    obs = _observed("layer_rank", "response_latency", "reciprocity_lag", "knob_direction")
    return _finish(stream_id, b, obs, stats=stats)


def _rfa_tier(actor: str, ts: int, prior_votes: Mapping[str, int], stood: Mapping[str, int]) -> int:
    if actor in stood and stood[actor] < ts:
        return 2
    if prior_votes.get(actor, 0) >= 10:
        return 1
    return 0


def load_wiki_rfa_records(path: str | Path) -> list[dict[str, str]]:
    with gzip.open(Path(path), "rt", encoding="utf-8", errors="replace") as f:
        return list(iter_wiki_rfa_records(f, with_outcome=False))


def wiki_rfa_label_manifest(path_or_lines: str | Path | Iterable[str]) -> dict[str, Any]:
    """LABEL SIDE ONLY: per-year candidacy count and promotion count from `RES` (validation runner use only)."""
    if isinstance(path_or_lines, (str, Path)):
        f = gzip.open(Path(path_or_lines), "rt", encoding="utf-8", errors="replace")
        lines: Iterable[str] = f
    else:
        f = None
        lines = path_or_lines
    chans: dict[tuple[str, str], int] = {}
    try:
        for r in iter_wiki_rfa_records(lines, with_outcome=True):
            tgt, yea = (r.get("TGT") or "").strip(), (r.get("YEA") or "").strip()
            try:
                res = int((r.get("RES") or "0").strip())
            except ValueError:
                continue
            if tgt and yea:
                chans[(tgt, yea)] = res
    finally:
        if f is not None:
            f.close()
    per_year: dict[str, dict[str, int]] = defaultdict(lambda: {"candidacies": 0, "promoted": 0})
    for (tgt, yea), res in chans.items():
        per_year[yea]["candidacies"] += 1
        per_year[yea]["promoted"] += int(res == 1)
    return {"per_year": {k: dict(v) for k, v in sorted(per_year.items())}}



@dataclass(frozen=True)
class HTGRow:
    sessionid: str
    groupid: str
    subjectid: str
    p: str
    period: int
    senderscontribution: int
    otherscontribution: int
    punishment: int | None
    city: str


def iter_htg_rows(csv_text: str) -> Iterable[HTGRow]:
    lines = csv_text.splitlines()
    start = next(i for i, l in enumerate(lines) if l.startswith("sessionid,"))
    for r in csv.DictReader(lines[start:]):
        pun = (r.get("punishment") or "").strip()
        yield HTGRow(
            sessionid=r["sessionid"], groupid=r["groupid"], subjectid=r["subjectid"], p=r["p"],
            period=int(r["period"]), senderscontribution=int(r["senderscontribution"]),
            otherscontribution=int(r["otherscontribution"]), punishment=int(pun) if pun else None, city=r["city"],
        )


def load_htg_rows(zip_path: str | Path) -> list[HTGRow]:
    with zipfile.ZipFile(Path(zip_path)) as z:
        return list(iter_htg_rows(z.read("HerrmannThoeniGaechterDATA.csv").decode("utf-8-sig")))


def htg_group_keys(rows: Sequence[HTGRow]) -> list[tuple[str, str, str, str]]:
    return sorted({(r.city, r.p, r.sessionid, r.groupid) for r in rows})


def adapt_htg_group(rows: Sequence[HTGRow], *, stream_id: str, max_period: int = HTG_MAX_PERIOD) -> AdaptedStream:
    """One 4-person group, rounds `1..max_period` (end-game rounds excluded by pre-registration).

    `ts = 2*period` contribution stage, `2*period+1` punishment stage. Contribution -> CONTRIBUTE (`knob=+1` if > 0,
    magnitude `c/20`; horizon `3` if >= the other members' previous-round mean else `1`). Punishment -> REVERT_CONTEST
    (`knob=-1`, magnitude `points/10`) on the resolved target; horizon `2` = normative (target contributed less than the
    punisher), `1` = antisocial (target contributed >= punisher); `escalation_hops=1` + latency for counter-punishment
    of someone who punished the actor in the previous round. Targets are resolved by the file's documented row order
    (other members in ascending `subjectid`), verified against `otherscontribution`."""
    stats = defaultdict(int)
    rows = [r for r in rows if r.period <= max_period]
    members = sorted({r.subjectid for r in rows}, key=lambda s: (len(s), s))
    contrib: dict[tuple[int, str], int] = {}
    for r in rows:
        contrib[(r.period, r.subjectid)] = r.senderscontribution
    b = _EventBuilder()
    grp = f"htg:{rows[0].sessionid}:{rows[0].groupid}" if rows else "htg"
    ch_pool = f"{grp}:pool"
    periods = sorted({r.period for r in rows})
    by_sp: dict[tuple[str, int], list[HTGRow]] = defaultdict(list)
    for r in rows:
        by_sp[(r.subjectid, r.period)].append(r)
    last_pun: dict[tuple[str, str], tuple[int, int]] = {}
    for t in periods:
        for s in members:
            if (t, s) not in contrib:
                continue
            c = contrib[(t, s)]
            prev_others = [contrib[(t - 1, o)] for o in members if o != s and (t - 1, o) in contrib]
            horizon = 1
            if prev_others and c * len(prev_others) >= sum(prev_others):
                horizon = 3
            elif not prev_others and c > 0:
                horizon = 3
            b.add(2 * t, s, grp, ch_pool, "CONTRIBUTE", knob=1 if c > 0 else 0, mag=Fraction(c, 20), horizon=horizon)
            stats["contributions"] += 1
        cur_pun: dict[tuple[str, str], tuple[int, int]] = {}
        for s in members:
            rs = by_sp.get((s, t), [])
            others = [o for o in members if o != s]
            if len(rs) != len(others):
                stats["row_shape_mismatch"] += 1
                continue
            for o, r in zip(others, rs):
                if contrib.get((t, o)) != r.otherscontribution:
                    stats["target_resolution_mismatch"] += 1
                pts = r.punishment
                if not pts:
                    continue
                prior = last_pun.get((o, s))
                normative = contrib.get((t, o), 0) < contrib.get((t, s), 0)
                key = b.add(
                    2 * t + 1, s, grp, f"{grp}:{min(s, o)}~{max(s, o)}", "REVERT_CONTEST", target=o, knob=-1,
                    mag=Fraction(pts, 10), horizon=2 if normative else 1,
                    hops=1 if prior is not None else 0,
                    ref=prior[1] if prior is not None else None,
                    latency=(2 * t + 1 - prior[0]) if prior is not None else None,
                )
                cur_pun[(s, o)] = (2 * t + 1, key)
                stats["punishments"] += 1
                stats["antisocial_punishments"] += int(not normative)
        last_pun = cur_pun
    obs = _observed("group_id", "knob_direction", "escalation_hops", "response_latency")
    return _finish(stream_id, b, obs, time_axis="discrete_round", tick_unit_sec=0, calendar=None, holidays=False,
                   stats=stats)


def htg_label_manifest(rows: Sequence[HTGRow], *, max_period: int = HTG_MAX_PERIOD) -> dict[str, Any]:
    """LABEL SIDE ONLY (pre-registered): group RUPTURED iff its mean contribution falls below 50% of its round-1 mean
    for >= 2 consecutive rounds within `1..max_period`; `T_rupture = 2*first_round_of_that_run`."""
    acc: dict[tuple[str, str, str, str], dict[int, dict[str, int]]] = defaultdict(lambda: defaultdict(dict))
    for r in rows:
        if r.period <= max_period:
            acc[(r.city, r.p, r.sessionid, r.groupid)][r.period][r.subjectid] = r.senderscontribution
    out = {}
    for key, per in sorted(acc.items()):
        means = {t: Fraction(sum(v.values()), max(1, len(v))) for t, v in per.items()}
        base = means.get(1, Fraction(0))
        t_r = None
        if base > 0:
            ts = sorted(means)
            for a, c in zip(ts, ts[1:]):
                if means[a] < base / 2 and means[c] < base / 2:
                    t_r = 2 * a
                    break
        out["|".join(key)] = {"city": key[0], "treatment": key[1], "ruptured": t_r is not None, "t_rupture": t_r,
                              "round1_mean": float(base)}
    return out



@dataclass(frozen=True)
class DannenbergPhaseRow:
    """One deduplicated `(SessionID, Period, Group, Subject)` 5-subround phase record (`0` text)."""

    session_id: str
    group_id: str
    subject_id: str
    period: int
    endogenous: bool
    endowment_a: int
    endowment_b: int
    vote_game: int | None
    chosen_game: int
    group_size: int
    curr_group_size: int
    contributions: tuple[int, ...]
    ostracized: tuple[int, ...]


_XLSX_COL_RE = re.compile(r"^([A-Z]+)")


def _parse_int_safe(val: Any, default: int = 0) -> int:
    if val is None or val == "":
        return default
    try:
        return int(round(float(val)))
    except (TypeError, ValueError):
        return default


def load_dannenberg_xlsx_rows(xlsx_path: str | Path, *, endogenous: bool) -> list[DannenbergPhaseRow]:
    """Read deduplicated (`round == 1`) phase rows from Zenodo `2594793` `.xlsx` files via stdlib XML."""
    p = Path(xlsx_path)
    out: list[DannenbergPhaseRow] = []
    seen_keys: set[tuple[str, int, str, str]] = set()
    with zipfile.ZipFile(p) as z:
        ss: list[str] = []
        if "xl/sharedStrings.xml" in z.namelist():
            root_ss = ET.fromstring(z.read("xl/sharedStrings.xml"))
            for si in root_ss:
                ss.append("".join(t.text or "" for t in si.iter() if t.tag.endswith("}t")))
        sh = ET.fromstring(z.read("xl/worksheets/sheet1.xml"))
        headers: list[str] | None = None
        for row_el in sh.iter():
            if not row_el.tag.endswith("}row"):
                continue
            vals: dict[int, str] = {}
            for i, c_el in enumerate(row_el):
                ref = c_el.attrib.get("r", "")
                m = _XLSX_COL_RE.match(ref)
                if m:
                    idx = 0
                    for ch in m.group(1):
                        idx = idx * 26 + (ord(ch) - ord("A") + 1)
                    idx -= 1
                else:
                    idx = i
                v_el = next((ch for ch in c_el if ch.tag.endswith("}v")), None)
                v = v_el.text if v_el is not None else ""
                if c_el.attrib.get("t") == "s" and v != "":
                    v = ss[int(v)]
                vals[idx] = v
            if headers is None:
                max_i = max(vals.keys()) if vals else -1
                headers = [vals.get(k, f"col_{k}") for k in range(max_i + 1)]
                continue
            rec = {headers[k]: v for k, v in vals.items() if k < len(headers)}
            if str(rec.get("round") or "1").strip() not in ("1", "1.0"):
                continue
            sess = str(rec.get("SessionID") or rec.get("session") or "").strip()
            per = _parse_int_safe(rec.get("Period"), 0)
            grp = str(rec.get("Group") or rec.get("groupid") or "").strip()
            subj = str(rec.get("Subject") or rec.get("id") or "").strip()
            if not sess or per <= 0 or not grp or not subj:
                continue
            ukey = (sess, per, grp, subj)
            if ukey in seen_keys:
                continue
            seen_keys.add(ukey)
            end_a = max(1, _parse_int_safe(rec.get("EndowmentA"), 10))
            end_b = max(1, _parse_int_safe(rec.get("EndowmentB"), 10))
            if endogenous:
                vg_raw = _parse_int_safe(rec.get("VoteGame"), 0)
                vote_g = vg_raw if vg_raw in (1, 2) else None
                chosen_g = _parse_int_safe(rec.get("ResGV"), 1)
            else:
                vote_g = None
                chosen_g = _parse_int_safe(rec.get("game"), 1)
            if chosen_g not in (1, 2):
                chosen_g = 1
            contribs = tuple(_parse_int_safe(rec.get(f"Contribution{r_i}"), -99) for r_i in range(1, 6))
            ostras = tuple(_parse_int_safe(rec.get(f"Ostracized[{r_i}]"), 0) for r_i in range(1, 6))
            out.append(
                DannenbergPhaseRow(
                    session_id=sess,
                    group_id=grp,
                    subject_id=subj,
                    period=per,
                    endogenous=endogenous,
                    endowment_a=end_a,
                    endowment_b=end_b,
                    vote_game=vote_g,
                    chosen_game=chosen_g,
                    group_size=max(1, _parse_int_safe(rec.get("GroupSize"), 5)),
                    curr_group_size=max(0, _parse_int_safe(rec.get("CurrGroupSize"), 5)),
                    contributions=contribs,
                    ostracized=ostras,
                )
            )
    return out


def adapt_dannenberg_group(
    rows: Sequence[DannenbergPhaseRow | Mapping[str, Any]],
    *,
    stream_id: str,
) -> AdaptedStream:
    """Map one `(SessionID, Group)` multi-phase institution-choice / public-goods sequence into `discrete_round` events.

    Hard label quarantine: refuses any mapping carrying `collapse_label` or raw `text`.
    Each phase `p` (`1..P`) unfolds across 5 discrete ticks `t = (p - 1) * 5 + r` (`r in 1..5`):
      - At `r = 1`: in endogenous treatments, institutional ballot `VoteGame` emits `DISSENT_VOICE` when the actor
        votes against the majority institution (`vote_game != chosen_game`) or `JOIN` into the chosen regime.
      - At each sub-round `r in 1..5`: active subjects (`contrib >= 0` and not yet ostracized) emit `CONTRIBUTE`
        (`knob=+1`, `mag = contrib/endowment`) when `contrib > 0`, or `SILENCE_TIMEOUT` (`mag = 1`) on `0` free-riding;
        subjects excluded (`ostracized[r-1] > 0` or `contrib < 0` sentinel) emit `REVERT_CONTEST` (`knob=-1`) and `EXIT`.
    """
    norm_rows: list[DannenbergPhaseRow] = []
    for r in rows:
        if isinstance(r, Mapping):
            bad = set(r.keys()) & {"collapse_label", "t_rupture", "text"}
            if bad:
                raise TheiaRefusal(f"[TELEMETRY-LABEL-QUARANTINE] Dannenberg adapter refuses {sorted(bad)}")
            norm_rows.append(
                DannenbergPhaseRow(
                    session_id=str(r["session_id"]),
                    group_id=str(r["group_id"]),
                    subject_id=str(r["subject_id"]),
                    period=int(r["period"]),
                    endogenous=bool(r.get("endogenous", True)),
                    endowment_a=int(r.get("endowment_a", 10)),
                    endowment_b=int(r.get("endowment_b", 10)),
                    vote_game=None if r.get("vote_game") is None else int(r["vote_game"]),
                    chosen_game=int(r.get("chosen_game", 1)),
                    group_size=int(r.get("group_size", 5)),
                    curr_group_size=int(r.get("curr_group_size", 5)),
                    contributions=tuple(int(x) for x in r["contributions"]),
                    ostracized=tuple(int(x) for x in r["ostracized"]),
                )
            )
        else:
            norm_rows.append(r)

    norm_rows.sort(key=lambda x: (x.period, x.subject_id))
    b = _EventBuilder()
    stats: dict[str, int] = defaultdict(int)
    seen_join: set[str] = set()
    by_period: dict[int, list[DannenbergPhaseRow]] = defaultdict(list)
    for r in norm_rows:
        by_period[r.period].append(r)

    for per in sorted(by_period):
        prows = by_period[per]
        chosen = prows[0].chosen_game
        endow = prows[0].endowment_b if chosen == 2 else prows[0].endowment_a
        g_name = f"inst_B_excl" if chosen == 2 else "inst_A_free"
        t_base = (per - 1) * 5
        exited_in_phase: set[str] = set()
        for r in prows:
            aid = f"s{r.subject_id}"
            if aid not in seen_join:
                b.add(t_base + 1, aid, g_name, f"life:{aid}", "JOIN", horizon=2)
                seen_join.add(aid)
            if r.endogenous and r.vote_game is not None:
                stats["institution_votes"] += 1
                if r.vote_game != r.chosen_game:
                    b.add(t_base + 1, aid, g_name, f"vote:p{per}", "DISSENT_VOICE", horizon=2)
                    stats["dissent_votes"] += 1
        for sub_r in range(1, 6):
            ts = t_base + sub_r
            active_cooperators = [
                f"s{r.subject_id}"
                for r in prows
                if f"s{r.subject_id}" not in exited_in_phase and r.contributions[sub_r - 1] >= (endow // 2)
            ]
            lead_coop = active_cooperators[0] if active_cooperators else None
            for r in prows:
                aid = f"s{r.subject_id}"
                if aid in exited_in_phase:
                    continue
                c_val = r.contributions[sub_r - 1]
                ost_val = r.ostracized[sub_r - 1] if sub_r - 1 < len(r.ostracized) else 0
                if c_val < 0:
                    b.add(ts, aid, g_name, f"exit:p{per}", "EXIT", horizon=1)
                    exited_in_phase.add(aid)
                    stats["ostracism_exits"] += 1
                    continue
                c_clamped = max(0, min(endow, c_val))
                if c_clamped > 0:
                    hor = 3 if c_clamped >= int(0.8 * endow) else (2 if c_clamped >= (endow // 2) else 1)
                    tgt = lead_coop if (lead_coop and lead_coop != aid) else None
                    reclag = b.reciprocity(aid, tgt, ts)
                    b.add(
                        ts, aid, g_name, f"pg:p{per}r{sub_r}", "CONTRIBUTE",
                        target=tgt, horizon=hor, reclag=reclag if hor == 2 else None,
                        knob=1, mag=Fraction(c_clamped, endow),
                    )
                    stats["contributions"] += 1
                else:
                    b.add(ts, aid, g_name, f"pg:p{per}r{sub_r}", "SILENCE_TIMEOUT", horizon=1)
                    stats["free_rides"] += 1
                if ost_val > 0:
                    enf = lead_coop if (lead_coop and lead_coop != aid) else aid
                    b.add(
                        ts, enf, g_name, f"ost:p{per}r{sub_r}", "REVERT_CONTEST",
                        target=aid if enf != aid else None, horizon=2, knob=-1, hops=1,
                    )
                    b.add(ts, aid, g_name, f"exit:p{per}", "EXIT", horizon=1)
                    exited_in_phase.add(aid)
                    stats["ostracism_exits"] += 1

    obs = _observed("group_id", "reciprocity_lag", "escalation_hops", "knob_direction")
    return _finish(stream_id, b, obs, time_axis="discrete_round", calendar=None, holidays=False, stats=stats)


def dannenberg_label_manifest(rows: Sequence[DannenbergPhaseRow]) -> dict[tuple[str, str], dict[str, Any]]:
    """LABEL SIDE ONLY: compute group-level institutional choice share & final-phase cooperation survival."""
    by_grp: dict[tuple[str, str], list[DannenbergPhaseRow]] = defaultdict(list)
    for r in rows:
        by_grp[(r.session_id, r.group_id)].append(r)
    out: dict[tuple[str, str], dict[str, Any]] = {}
    for key, grows in sorted(by_grp.items()):
        periods = sorted({r.period for r in grows})
        p_first, p_last = periods[0], periods[-1]
        game_b_phases = sum(
            1 for p in periods
            if next(r.chosen_game for r in grows if r.period == p) == 2
        )
        vote_b_cnt = sum(1 for r in grows if r.vote_game == 2)
        vote_tot = sum(1 for r in grows if r.vote_game in (1, 2))

        def _phase_coop(p: int) -> float:
            pr = [r for r in grows if r.period == p]
            endow = pr[0].endowment_b if pr[0].chosen_game == 2 else pr[0].endowment_a
            vals = [max(0, c) / float(endow) for r in pr for c in r.contributions if c >= 0]
            return sum(vals) / float(len(vals)) if vals else 0.0

        c_first = _phase_coop(p_first)
        c_last = _phase_coop(p_last)
        out[key] = {
            "session_id": key[0],
            "group_id": key[1],
            "endogenous": grows[0].endogenous,
            "n_periods": len(periods),
            "game_b_phase_share": round(game_b_phases / float(max(1, len(periods))), 4),
            "vote_b_share": round(vote_b_cnt / float(vote_tot), 4) if vote_tot > 0 else None,
            "first_phase_coop_rate": round(c_first, 4),
            "last_phase_coop_rate": round(c_last, 4),
            "collapsed": bool(c_last < 0.35),
        }
    return out


# ---------------------------------------------------------------------------------------------------------------------
# 6. Temporal Signed Trust & Clearing Networks (SNAP soc-sign-bitcoinotc & soc-sign-bitcoinalpha, Zero Text)
# ---------------------------------------------------------------------------------------------------------------------


@dataclass(frozen=True)
class BitcoinTrustEdge:
    """One timestamped directed signed trust rating (`source -> target`, `rating in [-10..+10]`, `0` text)."""

    ts: int
    source: str
    target: str
    rating: int


def load_bitcoin_trust_edges(csv_gz_path: str | Path) -> list[BitcoinTrustEdge]:
    """Load SNAP `soc-sign-bitcoinotc.csv.gz` or `soc-sign-bitcoinalpha.csv.gz` (`SRC,TGT,RATING,TIME`)."""
    out: list[BitcoinTrustEdge] = []
    with gzip.open(Path(csv_gz_path), "rt", encoding="utf-8", errors="replace") as f:
        for line in f:
            line = line.strip()
            if not line or line.startswith("#"):
                continue
            parts = line.split(",")
            if len(parts) < 4:
                continue
            src, tgt = parts[0].strip(), parts[1].strip()
            if not src or not tgt or src == tgt:
                continue
            try:
                rat = int(round(float(parts[2].strip())))
                ts = int(float(parts[3].strip()))
            except ValueError:
                continue
            if rat == 0:
                continue
            out.append(BitcoinTrustEdge(ts=ts, source=f"u{src}", target=f"u{tgt}", rating=max(-10, min(10, rat))))
    out.sort(key=lambda e: (e.ts, e.source, e.target))
    return out


def adapt_bitcoin_trust_network(
    edges: Sequence[BitcoinTrustEdge | Mapping[str, Any]],
    *,
    stream_id: str,
) -> AdaptedStream:
    """Map timestamped directed signed trust ratings into a `theia_telemetry_event_v1` stream (`0` text).

    Hard label quarantine: refuses any mapping carrying `scam_wave_label` or `text`.
    Positive ratings (`rating > 0`) emit `CONTRIBUTE` (`knob=+1`, `mag = rating/10`, `horizon=3` when extending
    trust to a newcomer, `horizon=2` when reciprocating an existing `target -> source` trust edge, else `1`).
    Negative distrust ratings (`rating < 0`) emit `REVERT_CONTEST` (`knob=-1`, `mag = |rating|/10`, `hops=1`
    when issued by a high-reputation tier `>= 2` actor), and severing an existing mutual positive trust pair
    emits `SILENCE_TIMEOUT` on that clearing pair.
    """
    norm_edges: list[BitcoinTrustEdge] = []
    for e in edges:
        if isinstance(e, Mapping):
            bad = set(e.keys()) & {"scam_wave_label", "freeze_label", "text"}
            if bad:
                raise TheiaRefusal(f"[TELEMETRY-LABEL-QUARANTINE] Bitcoin trust adapter refuses {sorted(bad)}")
            norm_edges.append(
                BitcoinTrustEdge(
                    ts=int(e["ts"]),
                    source=str(e["source"]),
                    target=str(e["target"]),
                    rating=max(-10, min(10, int(e["rating"]))),
                )
            )
        else:
            norm_edges.append(e)

    norm_edges.sort(key=lambda x: (x.ts, x.source, x.target))
    b = _EventBuilder()
    stats: dict[str, int] = defaultdict(int)
    activity: dict[str, list[tuple[int, int, str]]] = defaultdict(list)
    pos_in_count: dict[str, int] = defaultdict(int)
    pos_pairs: dict[tuple[str, str], tuple[int, int]] = {}
    seen_target: set[str] = set()

    def _tier(u: str) -> int:
        c = pos_in_count.get(u, 0)
        return 2 if c >= 10 else (1 if c >= 2 else 0)

    def _grp(u: str) -> str:
        # Deterministic 8-bucket hash partition of node IDs into clearing desks? No: use structural tier cluster
        # or hash-free first-rater anchor so S_N invariance / group routing is purely behavioral!
        return anchor_group.get(u, "desk_0")

    anchor_group: dict[str, str] = {}
    next_desk = 0

    for e in norm_edges:
        if e.source not in anchor_group:
            anchor_group[e.source] = f"desk_{next_desk % 8}"
            next_desk += 1
        if e.target not in anchor_group:
            anchor_group[e.target] = anchor_group[e.source] if e.rating > 0 else f"desk_{next_desk % 8}"
            if e.rating <= 0:
                next_desk += 1

        ts = e.ts
        t_src = _tier(e.source)
        g_src = _grp(e.source)
        ch = f"tr:{e.target}"
        reclag = b.reciprocity(e.source, e.target, ts)

        if e.rating > 0:
            back = pos_pairs.get((e.target, e.source))
            first_for_tgt = e.target not in seen_target
            seen_target.add(e.target)
            if first_for_tgt and t_src >= 1:
                hor = 3
            elif back is not None:
                hor = 2
            else:
                hor = 1
            lat = (ts - back[0]) if (back is not None and ts >= back[0]) else None
            key = b.add(
                ts, e.source, g_src, ch, "CONTRIBUTE",
                target=e.target, layer=t_src, ref=back[1] if back is not None else None,
                latency=lat, horizon=hor, reclag=reclag if hor == 2 else None,
                knob=1, mag=Fraction(e.rating, 10),
            )
            pos_pairs[(e.source, e.target)] = (ts, key)
            pos_in_count[e.target] += 1
            stats["positive_trust"] += 1
        else:
            prior_pos = pos_pairs.pop((e.source, e.target), None)
            hops = 1 if t_src >= 2 else 0
            key = b.add(
                ts, e.source, g_src, ch, "REVERT_CONTEST",
                target=e.target, layer=t_src, ref=prior_pos[1] if prior_pos is not None else None,
                horizon=1, hops=hops, knob=-1, mag=Fraction(abs(e.rating), 10),
            )
            stats["negative_distrust"] += 1
            if prior_pos is not None or (e.target, e.source) in pos_pairs:
                b.add(ts, e.source, g_src, f"sev:{e.source}>{e.target}", "SILENCE_TIMEOUT",
                      target=e.target, layer=t_src, ref=key)
                stats["trust_severances"] += 1
        activity[e.source].append((ts, t_src, g_src))

    end_ts = norm_edges[-1].ts if norm_edges else 0
    _add_lifecycle(b, activity, end_ts=end_ts, min_events=10, tiered=False)
    obs = _observed(
        "group_id", "layer_rank", "response_latency", "reciprocity_lag",
        "escalation_hops", "knob_direction", "absence_window",
    )
    return _finish(stream_id, b, obs, stats=stats)




_CRYPTO_SLEUTH_ACTORS: frozenset[str] = frozenset({"SLEUTH", "WHITEHAT", "SECURITY_FIRM", "RESEARCHER"})
_CRYPTO_PROJECT_ACTORS: frozenset[str] = frozenset({
    "PROJECT", "PROTOCOL", "BRIDGE", "CORPORATE", "GOVERNOR", "DAO_GOVERNANCE", "VALIDATOR", "INFRASTRUCTURE",
})
_CRYPTO_ENFORCER_ACTORS: frozenset[str] = frozenset({
    "EXCHANGE", "CEX", "ISSUER", "LEA", "LAW_ENFORCEMENT", "COURT", "REGULATOR", "COALITION", "INSURER",
    "INCIDENT_RESPONSE_GROUP",
})
_CRYPTO_OUTCOME_SUBTYPE_TOKENS: tuple[str, ...] = (
    "RETURN_REPORTED",
    "ATTACKER_RETURN",
    "RECOVERY_ANNOUNCEMENT",
    "REIMBURSEMENT",
    "COMPENSATION",
)
_CRYPTO_FORBIDDEN_KEYS: frozenset[str] = frozenset({
    "return_confirmed", "frozen_observed", "reimbursement_reported",
    "confirmed_return_usd", "first_return_earliest", "first_return_latest", "text", "url",
})


def _crypto_actor_tier_and_group(actor_type: str) -> tuple[int, str]:
    at = (actor_type or "").strip().upper()
    if at in _CRYPTO_SLEUTH_ACTORS:
        return 0, "tier_sleuth"
    if at in _CRYPTO_PROJECT_ACTORS:
        return 1, "tier_project"
    if at in _CRYPTO_ENFORCER_ACTORS:
        return 2, "tier_enforcer"
    return 0, "tier_external"


@dataclass(frozen=True)
class PolycentricCrisisEvent:
    """One pre-outcome operational polycentric crisis coordination step (`0` text, `0` outcome fields)."""

    ts: int
    event_family: str
    event_stage: str
    actor_type: str
    recipient_type: str
    receipt_confirmed: str
    execution_confirmed: str
    failed_or_expired: bool = False


@dataclass(frozen=True)
class PolycentricCrisisCase:
    """Label-quarantined multi-tier crisis coordination trace for one incident (`cases_370` + `events_370`)."""

    case_id: str
    attack_ts: int
    is_cross_chain: bool
    events: tuple[PolycentricCrisisEvent, ...]


def _is_crypto_outcome_subtype(subtype: str) -> bool:
    up = (subtype or "").strip().upper()
    return any(tok in up for tok in _CRYPTO_OUTCOME_SUBTYPE_TOKENS)


def load_polycentric_crypto_cases(zip_path: str | Path) -> list[PolycentricCrisisCase]:
    """Load pre-recovery multi-tier crisis coordination traces from Zenodo `24884268` (`0` text, outcomes stripped!).

    Strictly strips all case outcome columns (`return_confirmed`, `frozen_observed`, `confirmed_return_usd`,
    `reimbursement_reported`), all URLs/names, all post-return events (`ts > first_return_earliest`), and all
    return/reimbursement/compensation announcement subtypes.
    """
    import zipfile

    with zipfile.ZipFile(Path(zip_path), "r") as zf:
        cases_rows = list(csv.DictReader(io.TextIOWrapper(zf.open("cases_370.csv"), encoding="utf-8-sig")))
        event_rows = list(csv.DictReader(io.TextIOWrapper(zf.open("events_370.csv"), encoding="utf-8-sig")))

    evs_by_case: dict[str, list[dict[str, str]]] = defaultdict(list)
    for r in event_rows:
        cid = (r.get("case_id") or "").strip()
        if cid:
            evs_by_case[cid].append(r)

    out: list[PolycentricCrisisCase] = []
    for idx, c in enumerate(cases_rows):
        cid = (c.get("case_id") or "").strip()
        if not cid:
            continue
        atk_ts = _parse_flexible_date_ts(c.get("attack_start_earliest")) or _parse_flexible_date_ts(c.get("attack_start_latest"))
        if atk_ts is None:
            atk_ts = _utc_ts(2020, 1, 1) + idx * 86_400
        ret_cutoff = _parse_flexible_date_ts(c.get("first_return_earliest"))
        p_chain = (c.get("primary_chain") or "").strip()
        i_chain = (c.get("initial_asset_chain") or "").strip().upper()
        atk_type = (c.get("attack_type") or "").strip().upper()
        is_cross = ("|" in p_chain) or (i_chain == "MULTI") or ("BRIDGE" in atk_type)

        cevs: list[PolycentricCrisisEvent] = []
        for step_i, er in enumerate(evs_by_case.get(cid, [])):
            sub = (er.get("event_subtype") or "").strip().upper()
            if _is_crypto_outcome_subtype(sub):
                continue
            ev_ts = _parse_flexible_date_ts(er.get("time_earliest")) or _parse_flexible_date_ts(er.get("time_latest"))
            if ev_ts is None:
                ev_ts = atk_ts + (step_i + 1) * 600
            else:
                ev_ts = max(atk_ts, ev_ts) + step_i * 60
            # Strict causal pre-return filter: drop any event strictly after recorded first return day (+86399s)
            if ret_cutoff is not None and ev_ts > (ret_cutoff + 86_399):
                continue
            fam = (er.get("event_family") or "OTHER").strip().upper()
            stg = (er.get("event_stage") or "REPORTED").strip().upper()
            act = (er.get("actor_type") or "OTHER").strip().upper()
            rec = (er.get("recipient_type") or "NA").strip().upper()
            rc_conf = (er.get("receipt_confirmed") or "NA").strip().upper()
            ex_conf = (er.get("execution_confirmed") or "NA").strip().upper()
            failed = stg in ("REJECTED", "REVERSED") or any(k in sub for k in ("FAILED", "NO_RESPONSE", "EXPIRED"))
            cevs.append(
                PolycentricCrisisEvent(
                    ts=ev_ts,
                    event_family=fam,
                    event_stage=stg,
                    actor_type=act,
                    recipient_type=rec,
                    receipt_confirmed=rc_conf,
                    execution_confirmed=ex_conf,
                    failed_or_expired=failed,
                )
            )
        cevs.sort(key=lambda e: e.ts)
        out.append(PolycentricCrisisCase(case_id=cid, attack_ts=atk_ts, is_cross_chain=is_cross, events=tuple(cevs)))
    out.sort(key=lambda c: (c.attack_ts, c.case_id))
    return out


def polycentric_crypto_label_manifest(zip_path: str | Path) -> dict[str, dict[str, Any]]:
    """LABEL SIDE ONLY: extract strictly quarantined asset-freeze & return outcomes from `cases_370.csv`."""
    import zipfile

    with zipfile.ZipFile(Path(zip_path), "r") as zf:
        cases_rows = list(csv.DictReader(io.TextIOWrapper(zf.open("cases_370.csv"), encoding="utf-8-sig")))

    out: dict[str, dict[str, Any]] = {}
    for c in cases_rows:
        cid = (c.get("case_id") or "").strip()
        if not cid:
            continue
        ret_flag = (c.get("return_confirmed") or "U").strip()
        frz_flag = (c.get("frozen_observed") or "U").strip()
        reimb_flag = (c.get("reimbursement_reported") or "U").strip()
        loss_raw = (c.get("loss_usd_reported") or "").strip()
        ret_raw = (c.get("confirmed_return_usd") or "").strip()
        try:
            loss_usd = float(loss_raw) if loss_raw else None
        except ValueError:
            loss_usd = None
        try:
            ret_usd = float(ret_raw) if ret_raw else None
        except ValueError:
            ret_usd = None
        out[cid] = {
            "case_id": cid,
            "victim_type": (c.get("victim_type") or "").strip(),
            "attack_type": (c.get("attack_type") or "").strip(),
            "return_confirmed": ret_flag == "1",
            "return_known": ret_flag in ("0", "1"),
            "frozen_observed": frz_flag == "1",
            "frozen_known": frz_flag in ("0", "1"),
            "any_containment_or_return": (ret_flag == "1") or (frz_flag == "1"),
            "reimbursement_reported": reimb_flag == "1",
            "loss_usd": loss_usd,
            "confirmed_return_usd": ret_usd,
        }
    return out


def adapt_polycentric_crypto_crisis(
    cases: Sequence[PolycentricCrisisCase | Mapping[str, Any]],
    *,
    stream_id: str = "polycentric_crypto_370",
) -> AdaptedStream:
    """Map label-quarantined multi-tier crisis coordination traces into `theia_telemetry_event_v1` (`0` text)."""
    norm_cases: list[PolycentricCrisisCase] = []
    for c in cases:
        if isinstance(c, Mapping):
            bad = set(c.keys()) & _CRYPTO_FORBIDDEN_KEYS
            if bad:
                raise TheiaRefusal(f"[TELEMETRY-LABEL-QUARANTINE] Polycentric crisis adapter refuses {sorted(bad)}")
            raw_evs = []
            for e in c.get("events", ()):
                if isinstance(e, Mapping):
                    ebad = set(e.keys()) & _CRYPTO_FORBIDDEN_KEYS
                    if ebad:
                        raise TheiaRefusal(f"[TELEMETRY-LABEL-QUARANTINE] Polycentric event refuses {sorted(ebad)}")
                    sub_chk = str(e.get("event_subtype", ""))
                    if _is_crypto_outcome_subtype(sub_chk):
                        raise TheiaRefusal(f"[TELEMETRY-LABEL-QUARANTINE] Outcome subtype {sub_chk!r} forbidden")
                    raw_evs.append(
                        PolycentricCrisisEvent(
                            ts=int(e["ts"]),
                            event_family=str(e["event_family"]).upper(),
                            event_stage=str(e.get("event_stage", "EXECUTED")).upper(),
                            actor_type=str(e["actor_type"]).upper(),
                            recipient_type=str(e.get("recipient_type", "NA")).upper(),
                            receipt_confirmed=str(e.get("receipt_confirmed", "NA")).upper(),
                            execution_confirmed=str(e.get("execution_confirmed", "NA")).upper(),
                            failed_or_expired=bool(e.get("failed_or_expired", False)),
                        )
                    )
                else:
                    raw_evs.append(e)
            norm_cases.append(
                PolycentricCrisisCase(
                    case_id=str(c["case_id"]),
                    attack_ts=int(c["attack_ts"]),
                    is_cross_chain=bool(c.get("is_cross_chain", False)),
                    events=tuple(raw_evs),
                )
            )
        else:
            norm_cases.append(c)

    b = _EventBuilder()
    stats: dict[str, int] = defaultdict(int)
    seen_actors: set[str] = set()

    for c in sorted(norm_cases, key=lambda x: (x.attack_ts, x.case_id)):
        ch = f"crisis:{c.case_id}"
        stats["cases"] += 1
        last_key: int | None = None
        last_ts = c.attack_ts
        for ev in c.events:
            lyr, grp = _crypto_actor_tier_and_group(ev.actor_type)
            aid = f"act_{ev.actor_type.lower()}"
            if aid not in seen_actors:
                b.add(ev.ts, aid, grp, f"life:{aid}", "JOIN", layer=lyr)
                seen_actors.add(aid)
            has_rec = ev.recipient_type not in ("NA", "", "U")
            tgt = f"act_{ev.recipient_type.lower()}" if has_rec else None
            if tgt is not None and tgt not in seen_actors:
                t_lyr, t_grp = _crypto_actor_tier_and_group(ev.recipient_type)
                b.add(ev.ts, tgt, t_grp, f"life:{tgt}", "JOIN", layer=t_lyr)
                seen_actors.add(tgt)

            lat = max(0, ev.ts - last_ts) if last_key is not None else max(0, ev.ts - c.attack_ts)
            reclag = b.reciprocity(aid, tgt, ev.ts) if tgt is not None else None

            if ev.failed_or_expired:
                last_key = b.add(
                    ev.ts, aid, grp, ch, "REVERT_CONTEST",
                    target=tgt, layer=lyr, ref=last_key, latency=lat,
                    horizon=1, hops=1, knob=-1,
                )
                b.add(ev.ts, aid, grp, ch, "SILENCE_TIMEOUT", target=tgt, layer=lyr, ref=last_key)
                stats["failed_or_unacknowledged"] += 1
            elif ev.event_family == "IS":
                if ev.receipt_confirmed == "1" and tgt is not None:
                    last_key = b.add(
                        ev.ts, aid, grp, ch, "RESPONSE",
                        target=tgt, layer=lyr, ref=last_key, latency=lat,
                        horizon=3, reclag=reclag, knob=1,
                    )
                    stats["confirmed_cross_tier_handoffs"] += 1
                else:
                    last_key = b.add(
                        ev.ts, aid, grp, ch, "REQUEST",
                        target=tgt, layer=lyr, ref=last_key, latency=lat,
                        horizon=1,
                    )
                    stats["alert_broadcasts"] += 1
                    if ev.receipt_confirmed == "0" or (not has_rec and ev.execution_confirmed == "0"):
                        b.add(ev.ts, aid, grp, ch, "SILENCE_TIMEOUT", target=tgt, layer=lyr, ref=last_key)
                        stats["unacknowledged_broadcasts"] += 1
            elif ev.event_family == "PE":
                last_key = b.add(
                    ev.ts, aid, grp, ch, "ESCALATE",
                    target=tgt, layer=2, ref=last_key, latency=lat,
                    horizon=2 if ev.execution_confirmed == "1" else 1, hops=2,
                )
                stats["public_enforcements"] += 1
            elif ev.event_family == "NEG":
                kind = "RESPONSE" if ev.receipt_confirmed == "1" else "REQUEST"
                last_key = b.add(
                    ev.ts, aid, grp, ch, kind,
                    target=tgt, layer=lyr, ref=last_key, latency=lat,
                    horizon=2 if ev.receipt_confirmed == "1" else 1,
                )
                stats["negotiation_steps"] += 1
            else:
                # IP (forensic trace) or PI (protocol pause / governance / enforcement execution)
                if ev.execution_confirmed == "0":
                    last_key = b.add(
                        ev.ts, aid, grp, ch, "SILENCE_TIMEOUT",
                        target=tgt, layer=lyr, ref=last_key, latency=lat,
                    )
                    stats["unexecuted_stalls"] += 1
                else:
                    hor = 3 if (ev.event_family == "PI" and lyr == 2 and ev.execution_confirmed == "1") else (
                        2 if ev.execution_confirmed == "1" else 1
                    )
                    last_key = b.add(
                        ev.ts, aid, grp, ch, "CONTRIBUTE",
                        target=tgt, layer=lyr, ref=last_key, latency=lat if lat > 0 else None,
                        horizon=hor, knob=1,
                    )
                    stats["executed_interventions"] += 1
            last_ts = ev.ts

    obs = _observed("group_id", "layer_rank", "response_latency", "reciprocity_lag", "escalation_hops", "knob_direction")
    return _finish(stream_id, b, obs, stats=stats)




_SE_FORBIDDEN_KEYS: frozenset[str] = frozenset({
    "retained_after_48h", "graduated_to_answerer", "future_answers_count", "retention_label", "text", "body",
})
_SE_VALID_KINDS: frozenset[str] = frozenset({"a2q", "c2q", "c2a"})
_SE_RECENT_ANSWER_WINDOW_SEC: int = 48 * 3600


@dataclass(frozen=True)
class StackExchangeInteraction:
    """One pure-structural timestamped knowledge-commons interaction (`a2q`, `c2q`, or `c2a`; `0` text)."""

    ts: int
    src: str
    tgt: str
    kind: str  # 'a2q' (answer to question), 'c2q' (comment on question), 'c2a' (comment on answer)


def load_stackexchange_temporal_commons(
    a2q_gz_path: str | Path,
    c2q_gz_path: str | Path,
    c2a_gz_path: str | Path,
    *,
    prefix: str = "mo",
) -> list[StackExchangeInteraction]:
    """Load merged chronological `(a2q, c2q, c2a)` interactions from SNAP StackExchange `.txt.gz` triples (`0` text)."""
    rows: list[StackExchangeInteraction] = []
    for kind, pth in (("a2q", a2q_gz_path), ("c2q", c2q_gz_path), ("c2a", c2a_gz_path)):
        with gzip.open(Path(pth), "rt", encoding="utf-8") as f:
            for line in f:
                parts = line.split()
                if len(parts) < 3:
                    continue
                try:
                    u_src = f"{prefix}_{int(parts[0])}"
                    u_tgt = f"{prefix}_{int(parts[1])}"
                    ts = int(parts[2])
                except ValueError:
                    continue
                rows.append(StackExchangeInteraction(ts=ts, src=u_src, tgt=u_tgt, kind=kind))
    rows.sort(key=lambda r: (r.ts, 0 if r.kind == "a2q" else (1 if r.kind == "c2a" else 2), r.src, r.tgt))
    return rows


def stackexchange_newcomer_retention_manifest(
    interactions: Sequence[StackExchangeInteraction],
    *,
    onboarding_window_sec: int = 48 * 3600,
    min_followup_horizon_sec: int = 90 * 86_400,
) -> dict[str, Any]:
    """LABEL SIDE ONLY: evaluate strictly quarantined newcomer post-48h retention & mentor-graduation outcomes.

    For every user `u` whose first appearance in the commons is asking a question (`tgt` of `a2q` or `c2q`
    at `t_first <= t_max - min_followup_horizon_sec`), classifies their initial `[t_first, t_first + 48h]`
    community reception into:
      - `answer_plus_refinement`: `>= 1` constructive `a2q` answer (`src != u`) AND `>= 1`
        additional peer refinement (`c2a` or `2nd` independent `a2q`);
      - `answer_only`: `1` constructive `a2q` answer (`src != u`), `0` peer refinement;
      - `c2q_gatekeeping_only_no_answer`: `>= 1` `c2q` question comment (`src != u`) and `0` `a2q` answers!
    Then measures strictly out-of-band future survival at `t > t_first + 48h`:
      - `retained_after_48h`: user `u` returns to contribute/interact at `t > t_first + 48h`;
      - `graduated_to_answerer`: user `u` subsequently answers (`a2q` as `src != tgt`) other users' questions!
    """
    if not interactions:
        return {"cohorts": {}, "total_evaluated_newcomers": 0}
    ordered = sorted(interactions, key=lambda r: r.ts)
    t_max = ordered[-1].ts
    cutoff_first = t_max - min_followup_horizon_sec

    first_seen_ts: dict[str, int] = {}
    first_as_asker: dict[str, bool] = {}
    for r in ordered:
        if r.src not in first_seen_ts:
            first_seen_ts[r.src] = r.ts
            first_as_asker[r.src] = False
        if r.tgt not in first_seen_ts:
            first_seen_ts[r.tgt] = r.ts
            first_as_asker[r.tgt] = r.kind in ("a2q", "c2q")

    elig_askers: dict[str, int] = {
        u: t0 for u, t0 in first_seen_ts.items()
        if first_as_asker.get(u, False) and t0 <= cutoff_first
    }

    ans_in_48h: dict[str, set[str]] = defaultdict(set)
    c2q_in_48h: dict[str, set[str]] = defaultdict(set)
    c2a_on_ans_48h: dict[str, int] = defaultdict(int)
    active_after_48h: set[str] = set()
    graduated_answerer_after_48h: set[str] = set()

    recent_ans_pair_ts: dict[str, list[tuple[str, int]]] = defaultdict(list)
    for r in ordered:
        if r.tgt in elig_askers and r.src != r.tgt:
            t0 = elig_askers[r.tgt]
            if t0 <= r.ts <= t0 + onboarding_window_sec:
                if r.kind == "a2q":
                    ans_in_48h[r.tgt].add(r.src)
                    recent_ans_pair_ts[r.src].append((r.tgt, r.ts))
                elif r.kind == "c2q":
                    c2q_in_48h[r.tgt].add(r.src)
        if r.kind == "c2a" and r.src != r.tgt and r.tgt in recent_ans_pair_ts:
            for newcomer_u, ans_ts in recent_ans_pair_ts[r.tgt]:
                t0 = elig_askers[newcomer_u]
                if ans_ts <= r.ts <= t0 + onboarding_window_sec and r.src != newcomer_u:
                    c2a_on_ans_48h[newcomer_u] += 1

        if r.src in elig_askers and r.ts > elig_askers[r.src] + onboarding_window_sec:
            active_after_48h.add(r.src)
            if r.kind == "a2q" and r.src != r.tgt:
                graduated_answerer_after_48h.add(r.src)
        if r.tgt in elig_askers and r.ts > elig_askers[r.tgt] + onboarding_window_sec:
            active_after_48h.add(r.tgt)

    cohort_buckets: dict[str, list[str]] = {
        "answer_plus_refinement": [],
        "answer_only": [],
        "c2q_gatekeeping_only_no_answer": [],
    }
    for u in elig_askers:
        n_ans = len(ans_in_48h.get(u, ()))
        n_c2q = len(c2q_in_48h.get(u, ()))
        n_c2a = c2a_on_ans_48h.get(u, 0)
        if n_ans >= 1 and (n_ans >= 2 or n_c2a >= 1):
            cohort_buckets["answer_plus_refinement"].append(u)
        elif n_ans == 1:
            cohort_buckets["answer_only"].append(u)
        elif n_ans == 0 and n_c2q >= 1:
            cohort_buckets["c2q_gatekeeping_only_no_answer"].append(u)

    summary_cohorts: dict[str, dict[str, Any]] = {}
    for cname, users in cohort_buckets.items():
        n_u = len(users)
        n_ret = sum(1 for u in users if u in active_after_48h)
        n_grad = sum(1 for u in users if u in graduated_answerer_after_48h)
        summary_cohorts[cname] = {
            "newcomers": n_u,
            "retained_after_48h": n_ret,
            "retention_rate": round(n_ret / max(1, n_u), 4),
            "graduated_to_answerer": n_grad,
            "answerer_graduation_rate": round(n_grad / max(1, n_u), 4),
        }

    c_arp = summary_cohorts["answer_plus_refinement"]
    c_gate = summary_cohorts["c2q_gatekeeping_only_no_answer"]
    return {
        "total_evaluated_newcomers": sum(len(v) for v in cohort_buckets.values()),
        "cohorts": summary_cohorts,
        "retention_lift_answer_refinement_vs_gatekeeping": round(
            c_arp["retention_rate"] / max(1e-6, c_gate["retention_rate"]), 3
        ) if c_gate["newcomers"] > 0 else None,
        "graduation_lift_answer_refinement_vs_gatekeeping": round(
            c_arp["answerer_graduation_rate"] / max(1e-6, c_gate["answerer_graduation_rate"]), 3
        ) if c_gate["newcomers"] > 0 else None,
    }


def adapt_stackexchange_knowledge_commons(
    interactions: Sequence[StackExchangeInteraction | Mapping[str, Any]],
    *,
    stream_id: str = "stackexchange_commons",
) -> AdaptedStream:
    """Map strictly causal, label-quarantined `(a2q, c2q, c2a)` interactions into `theia_telemetry_event_v1` (`0` text)."""
    norm: list[StackExchangeInteraction] = []
    for r in interactions:
        if isinstance(r, Mapping):
            bad = set(r.keys()) & _SE_FORBIDDEN_KEYS
            if bad:
                raise TheiaRefusal(f"[TELEMETRY-LABEL-QUARANTINE] StackExchange adapter refuses {sorted(bad)}")
            kd = str(r["kind"]).strip().lower()
            if kd not in _SE_VALID_KINDS:
                raise TheiaRefusal(f"[TELEMETRY-ADAPT-SE] Unknown StackExchange interaction kind {kd!r}")
            norm.append(StackExchangeInteraction(ts=int(r["ts"]), src=str(r["src"]), tgt=str(r["tgt"]), kind=kd))
        else:
            if r.kind not in _SE_VALID_KINDS:
                raise TheiaRefusal(f"[TELEMETRY-ADAPT-SE] Unknown StackExchange interaction kind {r.kind!r}")
            norm.append(r)

    norm.sort(key=lambda x: (x.ts, 0 if x.kind == "a2q" else (1 if x.kind == "c2a" else 2), x.src, x.tgt))
    b = _EventBuilder()
    stats: dict[str, int] = defaultdict(int)
    seen_users: set[str] = set()
    ans_count: dict[str, int] = defaultdict(int)
    last_ask_ts: dict[str, int] = {}
    last_ask_key: dict[str, int] = {}
    last_answered_ts: dict[str, int] = {}

    for r in norm:
        for uid in (r.src, r.tgt):
            if uid not in seen_users:
                lyr_u = 1 if ans_count[uid] >= 5 else 0
                grp_u = "mentor_core" if lyr_u == 1 else "newcomer_pool"
                b.add(r.ts, uid, grp_u, f"life:{uid}", "JOIN", layer=lyr_u)
                seen_users.add(uid)

        src_lyr = 1 if ans_count[r.src] >= 5 else 0
        src_grp = "mentor_core" if src_lyr == 1 else "newcomer_pool"
        tgt_lyr = 1 if ans_count[r.tgt] >= 5 else 0
        tgt_grp = "mentor_core" if tgt_lyr == 1 else "newcomer_pool"
        ch = f"qthread:{r.tgt}"

        if r.tgt not in last_ask_ts or (r.ts - last_ask_ts[r.tgt]) > _SE_RECENT_ANSWER_WINDOW_SEC:
            last_ask_key[r.tgt] = b.add(r.ts, r.tgt, tgt_grp, ch, "REQUEST", layer=tgt_lyr, horizon=1)
            last_ask_ts[r.tgt] = r.ts
            stats["question_threads"] += 1

        lat = max(0, r.ts - last_ask_ts[r.tgt])
        reclag = b.reciprocity(r.src, r.tgt, r.ts) if r.src != r.tgt else None

        if r.kind == "a2q":
            ans_count[r.src] += 1
            last_answered_ts[r.tgt] = r.ts
            hor = 3 if (r.src != r.tgt and (reclag is not None or src_grp != tgt_grp)) else 2
            last_ask_key[r.tgt] = b.add(
                r.ts, r.src, src_grp, ch, "RESPONSE",
                target=r.tgt if r.src != r.tgt else None,
                layer=src_lyr, ref=last_ask_key.get(r.tgt),
                latency=lat if lat > 0 else None,
                horizon=hor, reclag=reclag, knob=1,
            )
            b.add(r.ts, r.src, src_grp, ch, "CONTRIBUTE", layer=src_lyr, horizon=2, knob=1)
            stats["a2q_answers"] += 1
        elif r.kind == "c2a":
            hor_ca = 3 if r.src != r.tgt else 1
            b.add(
                r.ts, r.src, src_grp, f"athread:{r.tgt}", "RESPONSE",
                target=r.tgt if r.src != r.tgt else None,
                layer=src_lyr, horizon=hor_ca, reclag=reclag, knob=1,
            )
            stats["c2a_peer_refinements"] += 1
        else:
            recently_answered = (
                r.tgt in last_answered_ts and (r.ts - last_answered_ts[r.tgt]) <= _SE_RECENT_ANSWER_WINDOW_SEC
            )
            if r.src != r.tgt and not recently_answered:
                b.add(
                    r.ts, r.src, src_grp, ch, "REVERT_CONTEST",
                    target=r.tgt, layer=src_lyr, ref=last_ask_key.get(r.tgt),
                    latency=lat if lat > 0 else None,
                    horizon=1, hops=1, knob=-1,
                )
                stats["c2q_unanswered_gatekeeping_shunts"] += 1
            else:
                b.add(
                    r.ts, r.src, src_grp, ch, "REQUEST",
                    target=r.tgt if r.src != r.tgt else None,
                    layer=src_lyr, ref=last_ask_key.get(r.tgt), horizon=1,
                )
                stats["c2q_clarifications"] += 1

    obs = _observed("group_id", "layer_rank", "response_latency", "reciprocity_lag", "escalation_hops", "knob_direction")
    return _finish(stream_id, b, obs, stats=stats)

