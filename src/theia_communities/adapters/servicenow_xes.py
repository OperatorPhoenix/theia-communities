"""theia_communities.adapters.servicenow_xes -- ServiceNow ITIL & BPIC13 Volvo multi-tier incident adapters."""
from __future__ import annotations

from collections import Counter, defaultdict
import csv
from dataclasses import dataclass
from datetime import datetime, timezone
from fractions import Fraction
import gzip
import io
from pathlib import Path
import re
from typing import Any, Mapping, Sequence
import xml.etree.ElementTree as ET
import zipfile

from theia_dynamics.core.schema import TheiaRefusal, theia_check
from ._common import (
    AdaptedStream,
    DAY,
    _EventBuilder,
    _finish,
    _observed,
    _parse_flexible_date_ts,
)
from .ocel_erp import _parse_xes_iso_ts


_SN_OUTCOME_STATES: frozenset[str] = frozenset({"RESOLVED", "CLOSED"})
_SN_PARKED_STATES: frozenset[str] = frozenset({
    "AWAITING USER INFO", "AWAITING VENDOR", "AWAITING EVIDENCE",
})
_SN_FORBIDDEN_KEYS: frozenset[str] = frozenset({
    "made_sla", "closed_code", "resolved_by", "resolved_at", "closed_at", "reopen_count", "text",
})


def _parse_dmy_hm_ts(s: str | None) -> int | None:
    """Parse ServiceNow `D/M/YYYY HH:MM` (or ISO) timestamp cleanly into UTC epoch seconds."""
    if not s:
        return None
    st = s.strip()
    if not st or st == "?" or not st[0].isdigit():
        return None
    if "/" in st and st.index("/") <= 2:
        try:
            date_p, time_p = st.split(" ", 1) if " " in st else (st, "00:00")
            d_s, m_s, y_s = date_p.split("/")
            hm = time_p.split(":")
            hh = int(hm[0])
            mm = int(hm[1]) if len(hm) > 1 else 0
            ss = int(float(hm[2])) if len(hm) > 2 else 0
            return int(datetime(int(y_s), int(m_s), int(d_s), hh, mm, ss, tzinfo=timezone.utc).timestamp())
        except (ValueError, IndexError):
            return None
    return _parse_flexible_date_ts(st)


@dataclass(frozen=True)
class ServiceNowStep:
    """One pre-resolution operational ServiceNow incident lifecycle step (`0` text, `made_sla` stripped)."""

    ts: int
    incident_state: str
    assignment_group: str
    assigned_to: str
    layer_rank: int
    has_problem_link: bool


@dataclass(frozen=True)
class ServiceNowIncidentCase:
    """Label-quarantined pre-resolution operational trace for one ServiceNow incident (`number`)."""

    incident_id: str
    steps: tuple[ServiceNowStep, ...]


def load_servicenow_incident_cases(zip_path: str | Path) -> list[ServiceNowIncidentCase]:
    """Load pre-resolution operational ServiceNow traces from UCI #498 (`0` text, `Resolved`/`Closed` & `made_sla` stripped!)."""
    with zipfile.ZipFile(Path(zip_path), "r") as zf:
        cname = next(n for n in zf.namelist() if n.endswith(".csv"))
        rows = list(csv.DictReader(io.TextIOWrapper(zf.open(cname), encoding="utf-8-sig")))

    grp_counts: Counter[str] = Counter()
    for r in rows:
        st = (r.get("incident_state") or "").strip().upper()
        if st in _SN_OUTCOME_STATES or st == "-100":
            continue
        g = (r.get("assignment_group") or "").strip()
        if g and g != "?":
            grp_counts[g] += 1
    top_hubs = {g for g, _ in grp_counts.most_common(5)}

    by_inc: dict[str, list[tuple[int, int, ServiceNowStep]]] = defaultdict(list)
    for row_i, r in enumerate(rows):
        st_raw = (r.get("incident_state") or "").strip()
        st_up = st_raw.upper()
        if not st_raw or st_up in _SN_OUTCOME_STATES or st_up == "-100":
            continue
        inc_id = (r.get("number") or "").strip()
        if not inc_id:
            continue
        ts = _parse_dmy_hm_ts(r.get("sys_updated_at")) or _parse_dmy_hm_ts(r.get("opened_at"))
        if ts is None:
            continue
        raw_g = (r.get("assignment_group") or "").strip()
        grp_id = "grp_" + re.sub(r"[^A-Za-z0-9_]+", "_", raw_g) if (raw_g and raw_g != "?") else "grp_UNASSIGNED"
        raw_a = (r.get("assigned_to") or "").strip()
        act_id = "ag_" + re.sub(r"[^A-Za-z0-9_]+", "_", raw_a) if (raw_a and raw_a != "?") else grp_id
        prob = (r.get("problem_id") or "").strip()
        has_prob = bool(prob and prob != "?")
        lyr = 2 if raw_g in top_hubs else (0 if grp_id == "grp_UNASSIGNED" else 1)
        mod_ord = int(r.get("sys_mod_count") or 0) if (r.get("sys_mod_count") or "").strip().isdigit() else row_i
        by_inc[inc_id].append(
            (
                mod_ord,
                row_i,
                ServiceNowStep(
                    ts=ts,
                    incident_state=st_raw,
                    assignment_group=grp_id,
                    assigned_to=act_id,
                    layer_rank=lyr,
                    has_problem_link=has_prob,
                ),
            )
        )

    out: list[ServiceNowIncidentCase] = []
    for inc_id, triples in by_inc.items():
        triples.sort(key=lambda t: (t[2].ts, t[0], t[1]))
        steps = tuple(t[2] for t in triples)
        if steps:
            out.append(ServiceNowIncidentCase(incident_id=inc_id, steps=steps))
    out.sort(key=lambda c: (c.steps[0].ts, c.incident_id))
    return out


def servicenow_label_manifest(zip_path: str | Path) -> dict[str, dict[str, Any]]:
    """LABEL SIDE ONLY: extract strictly quarantined `made_sla` breach & `reopen_count` outcomes from UCI #498."""
    with zipfile.ZipFile(Path(zip_path), "r") as zf:
        cname = next(n for n in zf.namelist() if n.endswith(".csv"))
        rows = list(csv.DictReader(io.TextIOWrapper(zf.open(cname), encoding="utf-8-sig")))

    grp_counts: Counter[str] = Counter()
    for r in rows:
        st_up = (r.get("incident_state") or "").strip().upper()
        if st_up not in _SN_OUTCOME_STATES and st_up != "-100":
            g = (r.get("assignment_group") or "").strip()
            if g and g != "?":
                grp_counts[g] += 1
    top_hubs = {g for g, _ in grp_counts.most_common(5)}

    by_inc: dict[str, list[dict[str, str]]] = defaultdict(list)
    for r in rows:
        inc_id = (r.get("number") or "").strip()
        if inc_id:
            by_inc[inc_id].append(r)

    out: dict[str, dict[str, Any]] = {}
    for inc_id, irs in by_inc.items():
        sla_breached = any((r.get("made_sla") or "").strip().lower() == "false" for r in irs)
        max_reopen = max(
            (int(r["reopen_count"]) for r in irs if (r.get("reopen_count") or "").strip().isdigit()),
            default=0,
        )
        pre_groups: list[str] = []
        parked_user = False
        has_prob = False
        direct_hub_bypass = False
        first_ts: int | None = None
        outcome_ts: int | None = None
        for idx_r, r in enumerate(irs):
            ts = _parse_dmy_hm_ts(r.get("sys_updated_at")) or _parse_dmy_hm_ts(r.get("opened_at"))
            if ts is not None and (first_ts is None or ts < first_ts):
                first_ts = ts
            st_up = (r.get("incident_state") or "").strip().upper()
            if st_up in _SN_OUTCOME_STATES:
                if ts is not None and (outcome_ts is None or ts > outcome_ts):
                    outcome_ts = ts
                continue
            if st_up in _SN_PARKED_STATES:
                parked_user = True
            prob = (r.get("problem_id") or "").strip()
            if prob and prob != "?":
                has_prob = True
            g = (r.get("assignment_group") or "").strip()
            if g and g != "?":
                if idx_r == 0 and g in top_hubs:
                    direct_hub_bypass = True
                pre_groups.append(g)
        grp_switches = sum(1 for a, b in zip(pre_groups, pre_groups[1:]) if a != b)
        out[inc_id] = {
            "incident_id": inc_id,
            "first_ts": first_ts or 0,
            "outcome_ts": outcome_ts or first_ts or 0,
            "sla_breached": sla_breached,
            "reopened": max_reopen > 0,
            "sla_breached_or_reopened": bool(sla_breached or max_reopen > 0),
            "pre_outcome_group_switches": grp_switches,
            "pre_outcome_distinct_groups": len(set(pre_groups)),
            "pre_outcome_parked_wait_user": parked_user,
            "pre_outcome_has_problem_link": has_prob,
            "pre_outcome_direct_hub_bypass": direct_hub_bypass,
        }
    return out


def adapt_servicenow_incident_csv(
    cases: Sequence[ServiceNowIncidentCase | Mapping[str, Any]],
    *,
    stream_id: str = "servicenow_itsm",
) -> AdaptedStream:
    """Map label-quarantined pre-resolution ServiceNow IT incident traces into `theia_telemetry_event_v1` (`0` text)."""
    norm_cases: list[ServiceNowIncidentCase] = []
    for c in cases:
        if isinstance(c, Mapping):
            bad = set(c.keys()) & _SN_FORBIDDEN_KEYS
            if bad:
                raise TheiaRefusal(f"[TELEMETRY-LABEL-QUARANTINE] ServiceNow adapter refuses {sorted(bad)}")
            st_list: list[ServiceNowStep] = []
            for s in c.get("steps", ()):
                if isinstance(s, Mapping):
                    sbad = set(s.keys()) & _SN_FORBIDDEN_KEYS
                    if sbad:
                        raise TheiaRefusal(f"[TELEMETRY-LABEL-QUARANTINE] ServiceNow step refuses {sorted(sbad)}")
                    ist = str(s["incident_state"]).strip()
                    if ist.upper() in _SN_OUTCOME_STATES:
                        raise TheiaRefusal(f"[TELEMETRY-LABEL-QUARANTINE] Outcome state {ist!r} forbidden")
                    st_list.append(
                        ServiceNowStep(
                            ts=int(s["ts"]),
                            incident_state=ist,
                            assignment_group=str(s["assignment_group"]),
                            assigned_to=str(s.get("assigned_to", s["assignment_group"])),
                            layer_rank=int(s.get("layer_rank", 1)),
                            has_problem_link=bool(s.get("has_problem_link", False)),
                        )
                    )
                else:
                    if s.incident_state.upper() in _SN_OUTCOME_STATES:
                        raise TheiaRefusal(f"[TELEMETRY-LABEL-QUARANTINE] Outcome state {s.incident_state!r} forbidden")
                    st_list.append(s)
            norm_cases.append(ServiceNowIncidentCase(incident_id=str(c["incident_id"]), steps=tuple(st_list)))
        else:
            norm_cases.append(c)

    b = _EventBuilder()
    stats: dict[str, int] = defaultdict(int)
    seen_actors: set[str] = set()

    for c in sorted(norm_cases, key=lambda x: (x.steps[0].ts if x.steps else 0, x.incident_id)):
        if not c.steps:
            continue
        ch = f"inc:{c.incident_id}"
        s0 = c.steps[0]
        if s0.incident_state.upper() in _SN_OUTCOME_STATES:
            raise TheiaRefusal(f"[TELEMETRY-LABEL-QUARANTINE] Outcome state {s0.incident_state!r} forbidden")
        if s0.assignment_group not in seen_actors:
            b.add(s0.ts, s0.assignment_group, s0.assignment_group, f"life:{s0.assignment_group}", "JOIN", layer=s0.layer_rank)
            seen_actors.add(s0.assignment_group)
        last_key = b.add(s0.ts, s0.assignment_group, s0.assignment_group, ch, "REQUEST", layer=s0.layer_rank, horizon=1)
        last_ts = s0.ts
        last_grp = s0.assignment_group
        visited_grps: list[str] = [s0.assignment_group]
        stats["incidents"] += 1

        for st in c.steps[1:]:
            st_up = st.incident_state.upper()
            if st_up in _SN_OUTCOME_STATES:
                raise TheiaRefusal(f"[TELEMETRY-LABEL-QUARANTINE] Outcome state {st.incident_state!r} forbidden")
            if st.assignment_group not in seen_actors:
                b.add(st.ts, st.assignment_group, st.assignment_group, f"life:{st.assignment_group}", "JOIN", layer=st.layer_rank)
                seen_actors.add(st.assignment_group)
            gap = max(0, st.ts - last_ts)

            if st_up in _SN_PARKED_STATES:
                last_key = b.add(
                    st.ts, st.assignment_group, st.assignment_group, ch, "SILENCE_TIMEOUT",
                    target=last_grp if st.assignment_group != last_grp else None,
                    layer=st.layer_rank, ref=last_key, latency=gap if gap > 0 else None,
                )
                stats["parked_wait_user_stalls"] += 1
            elif st.assignment_group != last_grp:
                reclag = b.reciprocity(st.assignment_group, last_grp, st.ts)
                hor = 3 if st.has_problem_link else (2 if reclag is not None else 1)
                last_key = b.add(
                    st.ts, st.assignment_group, st.assignment_group, ch, "RESPONSE",
                    target=last_grp, layer=st.layer_rank, ref=last_key, latency=gap,
                    horizon=hor, reclag=reclag if hor == 2 else None,
                )
                stats["group_handoffs"] += 1
                visited_grps.append(st.assignment_group)
                if len(visited_grps) >= 3:
                    b.add(
                        st.ts, st.assignment_group, st.assignment_group, ch, "ESCALATE",
                        target=last_grp, layer=st.layer_rank, ref=last_key,
                        hops=len(visited_grps) - 1, horizon=1,
                    )
                    stats["pingpong_escalations"] += 1
            else:
                hor = 3 if (st_up == "AWAITING PROBLEM" or st.has_problem_link) else (
                    2 if st.assigned_to != st.assignment_group else 1
                )
                last_key = b.add(
                    st.ts, st.assignment_group, st.assignment_group, ch, "CONTRIBUTE",
                    layer=st.layer_rank, ref=last_key, latency=gap if gap > 0 else None,
                    horizon=hor, knob=1,
                )
                stats["intra_group_work"] += 1

            last_ts = st.ts
            last_grp = st.assignment_group

    obs = _observed("group_id", "layer_rank", "response_latency", "reciprocity_lag", "escalation_hops", "knob_direction")
    return _finish(stream_id, b, obs, stats=stats)


# ---------------------------------------------------------------------------------------------------------------------
# 11. Volvo IT Multi-Line Enterprise Incident Management (4TU BPI Challenge 2013 XES, 7,554 Incidents, Zero Text)
# ---------------------------------------------------------------------------------------------------------------------

_BPIC13_OUTCOME_CONCEPTS: frozenset[str] = frozenset({"COMPLETED"})
_BPIC13_OUTCOME_TRANSITIONS: frozenset[str] = frozenset({"RESOLVED", "CLOSED", "CANCELLED"})
_BPIC13_WAIT_TRANSITIONS: frozenset[str] = frozenset({
    "WAIT - USER", "WAIT", "WAIT - VENDOR", "WAIT - CUSTOMER", "WAIT - IMPLEMENTATION",
})
_BPIC13_FORBIDDEN_KEYS: frozenset[str] = frozenset({
    "reopened_after_resolve", "sla_breached_14d", "total_duration_sec", "unclosed", "text",
})


def _bpic13_support_layer(org_line: str, org_group: str) -> int:
    combo = f"{org_line} {org_group}".lower()
    if "3rd" in combo:
        return 2
    if "2nd" in combo:
        return 1
    return 0


@dataclass(frozen=True)
class Bpic13VolvoStep:
    """One pre-first-resolution operational Volvo IT support event (`0` text, `Completed` stripped)."""

    ts: int
    concept: str
    transition: str
    support_group: str
    layer_rank: int


@dataclass(frozen=True)
class Bpic13VolvoCase:
    """Label-quarantined pre-first-resolution trace for one Volvo IT incident."""

    case_id: str
    steps: tuple[Bpic13VolvoStep, ...]


def load_bpic13_volvo_cases(xes_gz_path: str | Path) -> list[Bpic13VolvoCase]:
    """Load strictly pre-first-resolution operational traces from `BPI_Challenge_2013_incidents.xes.gz` (`0` text!)."""
    cases: list[Bpic13VolvoCase] = []
    with gzip.open(Path(xes_gz_path), "rb") as f:
        c_idx = 0
        for _, elem in ET.iterparse(f, events=("end",)):
            if not elem.tag.endswith("trace"):
                continue
            cid = f"volvo_{c_idx}"
            c_idx += 1
            raw_evs: list[tuple[int, int, str, str, str, int]] = []
            ev_ord = 0
            for ch in elem:
                if ch.tag.endswith("string") and ch.attrib.get("key") == "concept:name":
                    v = (ch.attrib.get("value") or "").strip()
                    if v:
                        cid = v
                elif ch.tag.endswith("event"):
                    ev_ord += 1
                    concept, trans, grp, line_inv, ts_raw = "", "", "", "", ""
                    for a in ch:
                        k = a.attrib.get("key")
                        val = (a.attrib.get("value") or "").strip()
                        if k == "concept:name":
                            concept = val
                        elif k == "lifecycle:transition":
                            trans = val
                        elif k == "org:group":
                            grp = val
                        elif k == "organization involved":
                            line_inv = val
                        elif k == "time:timestamp":
                            ts_raw = val
                    ts = _parse_xes_iso_ts(ts_raw)
                    if ts is None or not concept:
                        continue
                    g_clean = "vgrp_" + re.sub(r"[^A-Za-z0-9_]+", "_", grp) if grp else "vgrp_UNK"
                    lyr = _bpic13_support_layer(line_inv, grp)
                    raw_evs.append((ts, ev_ord, concept, trans, g_clean, lyr))
            raw_evs.sort(key=lambda x: (x[0], x[1]))
            pre_steps: list[Bpic13VolvoStep] = []
            for ts, _, concept, trans, g_clean, lyr in raw_evs:
                if concept.upper() in _BPIC13_OUTCOME_CONCEPTS or trans.upper() in _BPIC13_OUTCOME_TRANSITIONS:
                    break
                pre_steps.append(
                    Bpic13VolvoStep(
                        ts=ts,
                        concept=concept,
                        transition=trans,
                        support_group=g_clean,
                        layer_rank=lyr,
                    )
                )
            if pre_steps:
                cases.append(Bpic13VolvoCase(case_id=cid, steps=tuple(pre_steps)))
            elem.clear()
    cases.sort(key=lambda c: (c.steps[0].ts, c.case_id))
    return cases


def bpic13_volvo_label_manifest(xes_gz_path: str | Path) -> dict[str, dict[str, Any]]:
    """LABEL SIDE ONLY: extract strictly quarantined post-resolution reopen & `>14d` SLA-breach outcomes."""
    out: dict[str, dict[str, Any]] = {}
    with gzip.open(Path(xes_gz_path), "rb") as f:
        c_idx = 0
        for _, elem in ET.iterparse(f, events=("end",)):
            if not elem.tag.endswith("trace"):
                continue
            cid = f"volvo_{c_idx}"
            c_idx += 1
            raw_evs: list[tuple[int, int, str, str, str, int]] = []
            ev_ord = 0
            for ch in elem:
                if ch.tag.endswith("string") and ch.attrib.get("key") == "concept:name":
                    v = (ch.attrib.get("value") or "").strip()
                    if v:
                        cid = v
                elif ch.tag.endswith("event"):
                    ev_ord += 1
                    concept, trans, grp, line_inv, ts_raw = "", "", "", "", ""
                    for a in ch:
                        k = a.attrib.get("key")
                        val = (a.attrib.get("value") or "").strip()
                        if k == "concept:name":
                            concept = val
                        elif k == "lifecycle:transition":
                            trans = val
                        elif k == "org:group":
                            grp = val
                        elif k == "organization involved":
                            line_inv = val
                        elif k == "time:timestamp":
                            ts_raw = val
                    ts = _parse_xes_iso_ts(ts_raw)
                    if ts is not None and concept:
                        raw_evs.append((ts, ev_ord, concept, trans, grp, _bpic13_support_layer(line_inv, grp)))
            raw_evs.sort(key=lambda x: (x[0], x[1]))
            if not raw_evs:
                elem.clear()
                continue
            first_ts = raw_evs[0][0]
            last_ts = raw_evs[-1][0]
            seen_resolve = False
            reopened = False
            first_resolve_ts: int | None = None
            pre_grps: list[str] = []
            pre_queued_bounces = 0
            pre_wait_user = False
            pre_hit_3rd_line = False
            for ts, _, concept, trans, grp, lyr in raw_evs:
                is_out = concept.upper() in _BPIC13_OUTCOME_CONCEPTS or trans.upper() in _BPIC13_OUTCOME_TRANSITIONS
                if is_out:
                    if not seen_resolve:
                        seen_resolve = True
                        first_resolve_ts = ts
                else:
                    if seen_resolve:
                        reopened = True
                    else:
                        if grp:
                            pre_grps.append(grp)
                        if concept.upper() == "QUEUED" or trans.upper() == "AWAITING ASSIGNMENT":
                            pre_queued_bounces += 1
                        if trans.upper() in _BPIC13_WAIT_TRANSITIONS:
                            pre_wait_user = True
                        if lyr == 2:
                            pre_hit_3rd_line = True
            dur_sec = max(0, (first_resolve_ts or last_ts) - first_ts)
            sla_14d = dur_sec > (14 * 86_400)
            grp_switches = sum(1 for a, b in zip(pre_grps, pre_grps[1:]) if a != b)
            out[cid] = {
                "case_id": cid,
                "first_ts": first_ts,
                "outcome_ts": first_resolve_ts or last_ts,
                "reopened_after_resolve": reopened,
                "sla_breached_14d": sla_14d,
                "unclosed": not seen_resolve,
                "adverse_sla_or_reopen": bool(sla_14d or reopened or not seen_resolve),
                "pre_outcome_group_switches": grp_switches,
                "pre_outcome_queued_bounces": pre_queued_bounces,
                "pre_outcome_wait_user": pre_wait_user,
                "pre_outcome_hit_3rd_line": pre_hit_3rd_line,
            }
            elem.clear()
    return out


def adapt_bpic13_volvo_incidents_xes(
    cases: Sequence[Bpic13VolvoCase | Mapping[str, Any]],
    *,
    stream_id: str = "bpic13_volvo_incidents",
) -> AdaptedStream:
    """Map label-quarantined pre-resolution Volvo IT multi-line incident traces into `theia_telemetry_event_v1` (`0` text)."""
    norm_cases: list[Bpic13VolvoCase] = []
    for c in cases:
        if isinstance(c, Mapping):
            bad = set(c.keys()) & _BPIC13_FORBIDDEN_KEYS
            if bad:
                raise TheiaRefusal(f"[TELEMETRY-LABEL-QUARANTINE] Volvo BPIC13 adapter refuses {sorted(bad)}")
            st_list: list[Bpic13VolvoStep] = []
            for s in c.get("steps", ()):
                if isinstance(s, Mapping):
                    sbad = set(s.keys()) & _BPIC13_FORBIDDEN_KEYS
                    if sbad:
                        raise TheiaRefusal(f"[TELEMETRY-LABEL-QUARANTINE] Volvo BPIC13 step refuses {sorted(sbad)}")
                    conc = str(s["concept"]).strip()
                    tr = str(s.get("transition", "In Progress")).strip()
                    if conc.upper() in _BPIC13_OUTCOME_CONCEPTS or tr.upper() in _BPIC13_OUTCOME_TRANSITIONS:
                        raise TheiaRefusal(f"[TELEMETRY-LABEL-QUARANTINE] Outcome step {conc}/{tr} forbidden")
                    st_list.append(
                        Bpic13VolvoStep(
                            ts=int(s["ts"]),
                            concept=conc,
                            transition=tr,
                            support_group=str(s["support_group"]),
                            layer_rank=int(s.get("layer_rank", 0)),
                        )
                    )
                else:
                    if s.concept.upper() in _BPIC13_OUTCOME_CONCEPTS or s.transition.upper() in _BPIC13_OUTCOME_TRANSITIONS:
                        raise TheiaRefusal(f"[TELEMETRY-LABEL-QUARANTINE] Outcome step {s.concept}/{s.transition} forbidden")
                    st_list.append(s)
            norm_cases.append(Bpic13VolvoCase(case_id=str(c["case_id"]), steps=tuple(st_list)))
        else:
            norm_cases.append(c)

    b = _EventBuilder()
    stats: dict[str, int] = defaultdict(int)
    seen_grps: set[str] = set()

    for c in sorted(norm_cases, key=lambda x: (x.steps[0].ts if x.steps else 0, x.case_id)):
        if not c.steps:
            continue
        ch = f"vinc:{c.case_id}"
        s0 = c.steps[0]
        if s0.concept.upper() in _BPIC13_OUTCOME_CONCEPTS or s0.transition.upper() in _BPIC13_OUTCOME_TRANSITIONS:
            raise TheiaRefusal(f"[TELEMETRY-LABEL-QUARANTINE] Outcome step {s0.concept}/{s0.transition} forbidden")
        if s0.support_group not in seen_grps:
            b.add(s0.ts, s0.support_group, s0.support_group, f"life:{s0.support_group}", "JOIN", layer=s0.layer_rank)
            seen_grps.add(s0.support_group)
        last_key = b.add(s0.ts, s0.support_group, s0.support_group, ch, "REQUEST", layer=s0.layer_rank, horizon=1)
        last_ts = s0.ts
        last_grp = s0.support_group
        visited_grps: list[str] = [s0.support_group]
        stats["incidents"] += 1

        for st in c.steps[1:]:
            c_up, t_up = st.concept.upper(), st.transition.upper()
            if c_up in _BPIC13_OUTCOME_CONCEPTS or t_up in _BPIC13_OUTCOME_TRANSITIONS:
                raise TheiaRefusal(f"[TELEMETRY-LABEL-QUARANTINE] Outcome step {st.concept}/{st.transition} forbidden")
            if st.support_group not in seen_grps:
                b.add(st.ts, st.support_group, st.support_group, f"life:{st.support_group}", "JOIN", layer=st.layer_rank)
                seen_grps.add(st.support_group)
            gap = max(0, st.ts - last_ts)

            if t_up in _BPIC13_WAIT_TRANSITIONS:
                last_key = b.add(
                    st.ts, st.support_group, st.support_group, ch, "SILENCE_TIMEOUT",
                    target=last_grp if st.support_group != last_grp else None,
                    layer=st.layer_rank, ref=last_key, latency=gap if gap > 0 else None,
                )
                stats["wait_user_stalls"] += 1
            elif c_up == "QUEUED" or t_up == "AWAITING ASSIGNMENT":
                last_key = b.add(
                    st.ts, st.support_group, st.support_group, ch, "REVERT_CONTEST",
                    target=last_grp if st.support_group != last_grp else None,
                    layer=st.layer_rank, ref=last_key, latency=gap if gap > 0 else None,
                    horizon=1, hops=1, knob=-1,
                )
                stats["queued_pingpong_bounces"] += 1
            elif st.support_group != last_grp:
                reclag = b.reciprocity(st.support_group, last_grp, st.ts)
                last_key = b.add(
                    st.ts, st.support_group, st.support_group, ch, "RESPONSE",
                    target=last_grp, layer=st.layer_rank, ref=last_key, latency=gap,
                    horizon=2 if reclag is not None else 1,
                    reclag=reclag,
                )
                stats["line_handoffs"] += 1
                visited_grps.append(st.support_group)
                if len(visited_grps) >= 3 or st.layer_rank == 2:
                    b.add(
                        st.ts, st.support_group, st.support_group, ch, "ESCALATE",
                        target=last_grp, layer=st.layer_rank, ref=last_key,
                        hops=max(1, len(visited_grps) - 1), horizon=1,
                    )
                    stats["tier_escalations"] += 1
            else:
                last_key = b.add(
                    st.ts, st.support_group, st.support_group, ch, "CONTRIBUTE",
                    layer=st.layer_rank, ref=last_key, latency=gap if gap > 0 else None,
                    horizon=2 if t_up == "IN CALL" else 1, knob=1,
                )
                stats["in_progress_steps"] += 1

            last_ts = st.ts
            last_grp = st.support_group

    obs = _observed("group_id", "layer_rank", "response_latency", "reciprocity_lag", "escalation_hops", "knob_direction")
    return _finish(stream_id, b, obs, stats=stats)

