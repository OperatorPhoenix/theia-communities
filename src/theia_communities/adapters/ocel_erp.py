"""theia_communities.adapters.ocel_erp -- Clinical XES & Enterprise OCEL/ERP (BPIC15/17/19) zero-NLP adapters."""
from __future__ import annotations

from collections import Counter, defaultdict
from dataclasses import dataclass
from datetime import datetime, timezone
from fractions import Fraction
import gzip
import json
from pathlib import Path
import re
from typing import Any, Mapping, Sequence
import xml.etree.ElementTree as ET

from theia_dynamics.core.schema import TheiaRefusal, theia_check
from ._common import (
    AdaptedStream,
    DAY,
    _EventBuilder,
    _finish,
    _iso_to_ts,
    _observed,
    _parse_flexible_date_ts,
)


_SEPSIS_OUTCOME_CONCEPTS: frozenset[str] = frozenset({
    "Admission IC",
    "Return ER",
    "Release A",
    "Release B",
    "Release C",
    "Release D",
    "Release E",
})

_SEPSIS_BUNDLE_SEC: int = 3 * 3_600       # Surviving Sepsis Campaign 3-hour antibiotic bundle threshold
_SEPSIS_BOARDING_STALL_SEC: int = 6 * 3_600  # 6-hour ER/ward handoff boarding stall threshold


@dataclass(frozen=True)
class HospitalXesCase:
    """Label-quarantined structural trace of one hospital clinical case (`(ts, concept, org_group)`)."""

    case_id: str
    events: tuple[tuple[int, str, str], ...]


def _parse_xes_iso_ts(s: str | None) -> int | None:
    if not s:
        return None
    try:
        return int(datetime.fromisoformat(s).timestamp())
    except ValueError:
        return _iso_to_ts(s)


def load_hospital_sepsis_xes_cases(xes_gz_path: str | Path) -> list[HospitalXesCase]:
    """Load pre-outcome operational ward-handoff traces from `sepsis_cases.xes.gz` (`0` text, outcomes stripped!).

    Strictly strips all outcome concepts (`Admission IC`, `Return ER`, `Release A..E`) at load time
    so downstream adapters and `community_observatory` see ONLY pre-outcome operational handoff events.
    """
    cases: list[HospitalXesCase] = []
    with gzip.open(Path(xes_gz_path), "rb") as f:
        case_idx = 0
        for _, elem in ET.iterparse(f, events=("end",)):
            if not elem.tag.endswith("trace"):
                continue
            cid = f"case_{case_idx}"
            case_idx += 1
            evs: list[tuple[int, str, str]] = []
            for ch in elem:
                if ch.tag.endswith("string") and ch.attrib.get("key") == "concept:name":
                    val = (ch.attrib.get("value") or "").strip()
                    if val:
                        cid = val
                elif ch.tag.endswith("event"):
                    concept = ""
                    grp = ""
                    ts_raw = ""
                    for attr in ch:
                        k = attr.attrib.get("key")
                        if k == "concept:name":
                            concept = (attr.attrib.get("value") or "").strip()
                        elif k == "org:group":
                            grp = (attr.attrib.get("value") or "").strip()
                        elif k == "time:timestamp":
                            ts_raw = (attr.attrib.get("value") or "").strip()
                    if not concept or concept in _SEPSIS_OUTCOME_CONCEPTS:
                        continue
                    ts = _parse_xes_iso_ts(ts_raw)
                    if ts is None:
                        continue
                    ward = f"ward_{grp}" if (grp and grp != "?") else "ward_UNK"
                    evs.append((ts, concept, ward))
            evs.sort(key=lambda x: x[0])
            if evs:
                cases.append(HospitalXesCase(case_id=cid, events=tuple(evs)))
            elem.clear()
    cases.sort(key=lambda c: (c.events[0][0], c.case_id))
    return cases


def sepsis_xes_label_manifest(xes_gz_path: str | Path) -> dict[str, dict[str, Any]]:
    """LABEL SIDE ONLY: extract strictly quarantined clinical outcome flags (`Admission IC`, `Return ER`, `Release B..E`)."""
    out: dict[str, dict[str, Any]] = {}
    with gzip.open(Path(xes_gz_path), "rb") as f:
        case_idx = 0
        for _, elem in ET.iterparse(f, events=("end",)):
            if not elem.tag.endswith("trace"):
                continue
            cid = f"case_{case_idx}"
            case_idx += 1
            admitted_ic = False
            returned_er = False
            release_code: str | None = None
            first_ts: int | None = None
            triage_ts: int | None = None
            iv_abx_ts: int | None = None
            pre_wards: list[str] = []
            for ch in elem:
                if ch.tag.endswith("string") and ch.attrib.get("key") == "concept:name":
                    val = (ch.attrib.get("value") or "").strip()
                    if val:
                        cid = val
                elif ch.tag.endswith("event"):
                    concept = ""
                    grp = ""
                    ts_raw = ""
                    for attr in ch:
                        k = attr.attrib.get("key")
                        if k == "concept:name":
                            concept = (attr.attrib.get("value") or "").strip()
                        elif k == "org:group":
                            grp = (attr.attrib.get("value") or "").strip()
                        elif k == "time:timestamp":
                            ts_raw = (attr.attrib.get("value") or "").strip()
                    ts = _parse_xes_iso_ts(ts_raw)
                    if ts is not None and (first_ts is None or ts < first_ts):
                        first_ts = ts
                    if concept == "Admission IC":
                        admitted_ic = True
                    elif concept == "Return ER":
                        returned_er = True
                    elif concept.startswith("Release "):
                        release_code = concept.split(" ", 1)[1].strip()
                    else:
                        if concept in ("ER Triage", "ER Sepsis Triage") and triage_ts is None and ts is not None:
                            triage_ts = ts
                        if concept == "IV Antibiotics" and iv_abx_ts is None and ts is not None:
                            iv_abx_ts = ts
                        if grp and grp != "?" and not admitted_ic and release_code is None:
                            pre_wards.append(grp)
            abx_delay = (iv_abx_ts - triage_ts) if (triage_ts is not None and iv_abx_ts is not None and iv_abx_ts >= triage_ts) else None
            # Count ward handoff transitions & post-ER inpatient ward switches (`E..Y`) strictly BEFORE any outcome event
            handoffs = sum(1 for a, b in zip(pre_wards, pre_wards[1:]) if a != b)
            non_lab_wards = [w for w in pre_wards if w != "B"]
            inpatient_only_wards = [w for w in pre_wards if w not in ("A", "B", "C")]
            inpatient_switches = sum(1 for a, b in zip(inpatient_only_wards, inpatient_only_wards[1:]) if a != b)
            clinical_switches = sum(1 for a, b in zip(non_lab_wards, non_lab_wards[1:]) if a != b)
            non_routine_release = release_code in ("B", "C", "D", "E")
            out[cid] = {
                "case_id": cid,
                "first_ts": first_ts or 0,
                "admitted_ic": admitted_ic,
                "returned_er": returned_er,
                "release_code": release_code,
                "non_routine_release": non_routine_release,
                "any_adverse_outcome": bool(admitted_ic or returned_er or non_routine_release),
                "pre_outcome_handoffs": handoffs,
                "pre_outcome_clinical_ward_switches": clinical_switches,
                "pre_outcome_inpatient_ward_switches": inpatient_switches,
                "entered_normal_care_inpatient": bool(len(inpatient_only_wards) > 0),
                "abx_delay_sec": abx_delay,
                "breached_3h_sepsis_bundle": bool(abx_delay is not None and abx_delay > _SEPSIS_BUNDLE_SEC),
            }
            elem.clear()
    return out


def _ward_layer(ward: str) -> int:
    # Lab diagnostics (`ward_B`) = peripheral service layer 0; Front-door ER/Triage (`ward_A`, `ward_C`) = layer 1;
    # Downstream Inpatient / Specialty wards (`ward_E..Y`) = core bottleneck layer 2!
    if ward == "ward_B":
        return 0
    if ward in ("ward_A", "ward_C"):
        return 1
    return 2


def adapt_hospital_sepsis_xes(
    cases: Sequence[HospitalXesCase | Mapping[str, Any]],
    *,
    stream_id: str = "hospital_sepsis_ed",
) -> AdaptedStream:
    """Map label-quarantined multi-ward clinical pathways into a `theia_telemetry_event_v1` stream (`0` text).

    Hard label quarantine: refuses any case carrying `admitted_ic`, `returned_er`, `any_adverse_outcome`,
    or any event naming an outcome concept (`Admission IC`, `Return ER`, `Release A..E`).
    """
    norm_cases: list[HospitalXesCase] = []
    for c in cases:
        if isinstance(c, Mapping):
            bad = set(c.keys()) & {"admitted_ic", "returned_er", "any_adverse_outcome", "release_code", "text"}
            if bad:
                raise TheiaRefusal(f"[TELEMETRY-LABEL-QUARANTINE] Hospital XES adapter refuses {sorted(bad)}")
            evs_tup = tuple((int(e[0]), str(e[1]), str(e[2])) for e in c.get("events", ()))
            norm_cases.append(HospitalXesCase(case_id=str(c["case_id"]), events=evs_tup))
        else:
            norm_cases.append(c)

    b = _EventBuilder()
    stats: dict[str, int] = defaultdict(int)
    seen_wards: set[str] = set()

    for c in sorted(norm_cases, key=lambda x: (x.events[0][0] if x.events else 0, x.case_id)):
        if not c.events:
            continue
        ch = f"case:{c.case_id}"
        t0, concept0, w0 = c.events[0]
        if concept0 in _SEPSIS_OUTCOME_CONCEPTS:
            raise TheiaRefusal(f"[TELEMETRY-LABEL-QUARANTINE] Outcome concept {concept0!r} forbidden inside telemetry stream")
        if w0 not in seen_wards:
            b.add(t0, w0, w0, f"life:{w0}", "JOIN", layer=_ward_layer(w0))
            seen_wards.add(w0)
        last_key = b.add(t0, w0, w0, ch, "REQUEST", layer=_ward_layer(w0), horizon=1)
        last_ts = t0
        last_ward = w0
        triage_ts: int | None = t0 if concept0 in ("ER Triage", "ER Sepsis Triage") else None
        clinical_wards_visited: list[str] = [w0] if w0 != "ward_B" else []
        stats["cases"] += 1

        for ts, concept, ward in c.events[1:]:
            if concept in _SEPSIS_OUTCOME_CONCEPTS:
                raise TheiaRefusal(f"[TELEMETRY-LABEL-QUARANTINE] Outcome concept {concept!r} forbidden inside telemetry stream")
            if ward not in seen_wards:
                b.add(ts, ward, ward, f"life:{ward}", "JOIN", layer=_ward_layer(ward))
                seen_wards.add(ward)
            lyr = _ward_layer(ward)
            if concept in ("ER Triage", "ER Sepsis Triage") and triage_ts is None:
                triage_ts = ts
            gap = max(0, ts - last_ts)

            if ward != last_ward:
                reclag = b.reciprocity(ward, last_ward, ts)
                hor = 3 if (ward != "ward_B" and last_ward != "ward_B") else (2 if reclag is not None else 1)
                last_key = b.add(
                    ts, ward, ward, ch, "RESPONSE",
                    target=last_ward, layer=lyr, ref=last_key, latency=gap,
                    horizon=hor, reclag=reclag if hor == 2 else None,
                )
                stats["ward_handoffs"] += 1
                if ward != "ward_B" and (not clinical_wards_visited or clinical_wards_visited[-1] != ward):
                    clinical_wards_visited.append(ward)
                    if len(clinical_wards_visited) >= 3:
                        b.add(
                            ts, ward, ward, ch, "ESCALATE",
                            target=last_ward, layer=lyr, ref=last_key,
                            hops=len(set(clinical_wards_visited)), horizon=1,
                        )
                        stats["ward_pingpong_escalations"] += 1
            else:
                hor = 2 if concept in ("IV Liquid", "IV Antibiotics", "Admission NC") else 1
                last_key = b.add(
                    ts, ward, ward, ch, "CONTRIBUTE",
                    layer=lyr, ref=last_key, latency=gap if gap > 0 else None,
                    horizon=hor, knob=1,
                )
                stats["intra_ward_care"] += 1

            if concept == "IV Antibiotics" and triage_ts is not None and (ts - triage_ts) > _SEPSIS_BUNDLE_SEC:
                b.add(
                    ts, ward, ward, ch, "ESCALATE",
                    target="ward_A", layer=lyr, ref=last_key,
                    latency=ts - triage_ts, hops=1, horizon=1,
                )
                stats["bundle_3h_breaches"] += 1
            if gap > _SEPSIS_BOARDING_STALL_SEC:
                b.add(ts, ward, ward, ch, "SILENCE_TIMEOUT", target=last_ward, layer=lyr, ref=last_key)
                stats["boarding_stalls"] += 1

            last_ts = ts
            last_ward = ward

    obs = _observed("group_id", "layer_rank", "response_latency", "reciprocity_lag", "escalation_hops", "knob_direction")
    return _finish(stream_id, b, obs, stats=stats)




_BPIC15_OUTCOME_OR_APPEAL_PREFIXES: tuple[str, ...] = (
    "01_BB_",          # Post-decision objection/appeal & irrevocability closeout stage
    "05_EIND_",        # Procedure termination gateway & closeout
    "08_AWB45_06",     # Permanent suspension decision ('Buiten behandeling gelaten')
    "08_AWB45_07",
    "08_AWB45_08",
    "08_AWB45_09",
    "08_AWB45_1",
    "08_AWB45_WAW",
    "02_DRZ_030",
    "02_DRZ_045",
    "14_VRIJ_035",
    "14_VRIJ_175",
    "01_HOOFD_37",     # Decision merits / refusal-grounds & post-decision stages (`>= 370`)
    "01_HOOFD_38",
    "01_HOOFD_4",
    "01_HOOFD_5",
    "01_HOOFD_6",
    "01_HOOFD_7",
    "01_HOOFD_8",
)
_BPIC15_TRUE_APPEAL_PREFIXES: tuple[str, ...] = (
    "01_BB_545", "01_BB_546", "01_BB_55", "01_BB_56", "01_BB_59",
    "01_BB_635", "01_BB_636", "01_BB_64", "01_BB_67", "01_BB_68",
    "01_BB_70", "01_BB_71", "01_BB_73", "01_BB_74", "01_BB_760", "01_BB_765", "01_BB_766",
)
_BPIC15_TRUE_ABORT_PREFIXES: tuple[str, ...] = (
    "05_EIND_02", "05_EIND_03", "05_EIND_04", "05_EIND_05", "05_EIND_06", "05_EIND_07",
    "02_DRZ_030", "02_DRZ_045", "14_VRIJ_035", "14_VRIJ_175",
)
_BPIC15_ADVERSE_PHASES: frozenset[str] = frozenset({
    "Procedure afgebroken",
    "Buiten behandeling gelaten",
    "Procedure tussentijds beëindigd",
    "Vergunning geweigerd",
    "Besluit vernietigd",
    "Bezwaar of beroep ontvangen",
    "Bezwaar ingediend",
    "Beroep aangetekend",
})
_BPIC15_FORBIDDEN_KEYS: frozenset[str] = frozenset({
    "last_phase", "caseStatus", "endDate", "aborted_or_appealed", "text",
})
_BPIC15_STALL_SEC: int = 30 * 86_400  # 30-day inter-step bureaucratic stall threshold


def _is_bpic15_quarantined_code(code: str) -> bool:
    c = (code or "").strip().upper()
    return any(c.startswith(p) for p in _BPIC15_OUTCOME_OR_APPEAL_PREFIXES)


def _clean_bpic_id(v: Any, prefix: str) -> str:
    if v is None:
        return f"{prefix}_UNK"
    s = str(v).strip()
    if not s or s in ("Unknown", "NA", "?"):
        return f"{prefix}_UNK"
    if s.endswith(".0"):
        s = s[:-2]
    return f"{prefix}_{s}"


@dataclass(frozen=True)
class Bpic15Step:
    """One pre-outcome operational municipal permit workflow step (`0` text, `last_phase` stripped)."""

    ts: int
    event_code: str
    resource_id: str
    dept_id: str
    includes_subcases: bool
    due_breached: bool


@dataclass(frozen=True)
class Bpic15MunicipalityCase:
    """Label-quarantined pre-outcome operational permit trace for one municipal case (`cID`)."""

    case_id: str
    includes_subcases: bool
    steps: tuple[Bpic15Step, ...]


def load_bpic15_municipality_cases(
    ocel_zip_path: str | Path,
    *,
    municipality_tag: str = "M1",
) -> list[Bpic15MunicipalityCase]:
    """Load pre-outcome operational permit traces from `BPIC15_Municipality*_ocel2.zip` (`0` text, outcomes stripped!).

    Strictly strips `last_phase`, `caseStatus`, `endDate`, and all terminal/appeal activity codes
    (`01_BB_*`, `05_EIND_*`, `08_AWB45_060+`, `01_HOOFD_500+`) at load time so `community_observatory` sees ONLY
    early/mid-procedure operational civil-service intake, completeness review, suspension, and inter-desk handoffs.
    """
    import zipfile

    with zipfile.ZipFile(Path(ocel_zip_path), "r") as zf:
        jname = next(n for n in zf.namelist() if n.endswith(".json"))
        obj = json.loads(zf.read(jname).decode("utf-8"))

    by_case: dict[str, list[tuple[float, Bpic15Step]]] = defaultdict(list)
    sub_flag: dict[str, bool] = {}

    for ev in obj.get("events", ()):
        amap = {a["name"]: a["value"] for a in ev.get("attributes", ())}
        code = str(amap.get("event") or "").strip().upper()
        if not code or _is_bpic15_quarantined_code(code):
            continue
        q_val = str(amap.get("question") or "").strip()
        # In Dutch WABO OCEL logs, `08_AWB45_005` ('request complete?') with `question == 'True'` means
        # the application PASSED completeness review (`0` deficiency!), whereas negative gateway checks
        # (`question == 'False'` on `06_VD_010` extend term?, `02_DRZ_010` forward?, `11_AH_II_010` suspend?)
        # mean that optional branch was NOT taken.
        if code in ("08_AWB45_005", "09_AWB45_005") and q_val == "True":
            code = "01_HOOFD_COMPLETE_OK"
        elif q_val == "False" and not code.startswith(("08_AWB45_", "09_AWB45_")):
            continue
        cid_raw = amap.get("cID")
        if cid_raw is None:
            continue
        cid = f"{municipality_tag}_{_clean_bpic_id(cid_raw, 'case')}"
        ts = _parse_flexible_date_ts(str(amap.get("dateFinished") or "")) or _parse_flexible_date_ts(ev.get("time"))
        if ts is None:
            continue
        idx_ord = float(amap.get("idx") or 0.0)
        res_id = f"{municipality_tag}_{_clean_bpic_id(amap.get('resource'), 'res')}"
        dept_id = f"{municipality_tag}_{_clean_bpic_id(amap.get('monitoringResource') or amap.get('Responsible_actor'), 'dept')}"
        inc_sub = str(amap.get("Includes_subCases") or "").strip().upper() in ("J", "Y", "TRUE", "1")
        due_ts = _parse_flexible_date_ts(str(amap.get("dueDate") or ""))
        due_breach = bool(due_ts is not None and ts > due_ts)
        if inc_sub:
            sub_flag[cid] = True
        by_case[cid].append(
            (
                idx_ord,
                Bpic15Step(
                    ts=ts,
                    event_code=code,
                    resource_id=res_id,
                    dept_id=dept_id,
                    includes_subcases=inc_sub,
                    due_breached=due_breach,
                ),
            )
        )

    out: list[Bpic15MunicipalityCase] = []
    for cid, pairs in by_case.items():
        pairs.sort(key=lambda p: (p[1].ts, p[0]))
        steps = tuple(p[1] for p in pairs)
        if steps:
            out.append(
                Bpic15MunicipalityCase(
                    case_id=cid,
                    includes_subcases=sub_flag.get(cid, False),
                    steps=steps,
                )
            )
    out.sort(key=lambda c: (c.steps[0].ts, c.case_id))
    return out


def bpic15_label_manifest(
    ocel_zip_path: str | Path,
    *,
    municipality_tag: str = "M1",
) -> dict[str, dict[str, Any]]:
    """LABEL SIDE ONLY: extract strictly quarantined permit disposition, abortion/dismissal & `01_BB` appeal outcomes."""
    import zipfile

    with zipfile.ZipFile(Path(ocel_zip_path), "r") as zf:
        jname = next(n for n in zf.namelist() if n.endswith(".json"))
        obj = json.loads(zf.read(jname).decode("utf-8"))

    first_ts: dict[str, int] = {}
    last_ts: dict[str, int] = {}
    rupture_ts: dict[str, int] = {}
    last_phase_of: dict[str, str] = {}
    has_bb_appeal: dict[str, bool] = defaultdict(bool)
    has_eind_abort: dict[str, bool] = defaultdict(bool)
    has_perm_susp: dict[str, bool] = defaultdict(bool)
    pre_depts: dict[str, list[str]] = defaultdict(list)
    pre_resources: dict[str, list[str]] = defaultdict(list)
    has_awb45_deficiency: dict[str, bool] = defaultdict(bool)
    sub_flag: dict[str, bool] = defaultdict(bool)

    raw_by_case: dict[str, list[tuple[int, float, str, str, str]]] = defaultdict(list)
    for ev in obj.get("events", ()):
        amap = {a["name"]: a["value"] for a in ev.get("attributes", ())}
        cid_raw = amap.get("cID")
        if cid_raw is None:
            continue
        cid = f"{municipality_tag}_{_clean_bpic_id(cid_raw, 'case')}"
        code = str(amap.get("event") or "").strip().upper()
        lp = str(amap.get("last_phase") or "").strip()
        if lp and lp != "Unknown":
            last_phase_of[cid] = lp
        if str(amap.get("Includes_subCases") or "").strip().upper() in ("J", "Y", "TRUE", "1"):
            sub_flag[cid] = True
        ts = _parse_flexible_date_ts(str(amap.get("dateFinished") or "")) or _parse_flexible_date_ts(ev.get("time"))
        if ts is not None:
            if cid not in first_ts or ts < first_ts[cid]:
                first_ts[cid] = ts
            if cid not in last_ts or ts > last_ts[cid]:
                last_ts[cid] = ts
        if code.startswith(_BPIC15_TRUE_APPEAL_PREFIXES) or (
            code in ("01_BB_540", "01_BB_630") and str(amap.get("question") or "").strip() == "True"
        ):
            has_bb_appeal[cid] = True
            if ts is not None and (cid not in rupture_ts or ts < rupture_ts[cid]):
                rupture_ts[cid] = ts
        elif code.startswith(_BPIC15_TRUE_ABORT_PREFIXES) or (
            code == "05_EIND_010" and str(amap.get("question") or "").strip() == "True"
        ):
            has_eind_abort[cid] = True
            if ts is not None and (cid not in rupture_ts or ts < rupture_ts[cid]):
                rupture_ts[cid] = ts
        elif code.startswith(("08_AWB45_06", "08_AWB45_07", "08_AWB45_08", "08_AWB45_09", "08_AWB45_1", "08_AWB45_WAW")):
            has_perm_susp[cid] = True
            if ts is not None and (cid not in rupture_ts or ts < rupture_ts[cid]):
                rupture_ts[cid] = ts
        elif not _is_bpic15_quarantined_code(code) and ts is not None:
            q_val = str(amap.get("question") or "").strip()
            is_true_awb_def = (
                code.startswith(("08_AWB45_01", "08_AWB45_02", "08_AWB45_03", "08_AWB45_04", "08_AWB45_05", "09_AWB45_01", "09_AWB45_02"))
                or (code in ("08_AWB45_005", "09_AWB45_005") and q_val == "False")
            )
            if is_true_awb_def:
                has_awb45_deficiency[cid] = True
            if q_val == "False" and not is_true_awb_def:
                continue
            res_id = f"{municipality_tag}_{_clean_bpic_id(amap.get('resource'), 'res')}"
            dept_id = f"{municipality_tag}_{_clean_bpic_id(amap.get('monitoringResource') or amap.get('Responsible_actor'), 'dept')}"
            raw_by_case[cid].append((ts, float(amap.get("idx") or 0.0), code, res_id, dept_id))

    out: dict[str, dict[str, Any]] = {}
    all_cids = set(first_ts) | set(last_phase_of)
    for cid in sorted(all_cids):
        steps = sorted(raw_by_case.get(cid, []))
        depts = [s[4] for s in steps if not s[4].endswith("_UNK")]
        ress = [s[3] for s in steps if not s[3].endswith("_UNK")]
        pre_depts[cid] = depts
        pre_resources[cid] = ress
        dept_switches = sum(1 for a, b in zip(depts, depts[1:]) if a != b)
        res_switches = sum(1 for a, b in zip(ress, ress[1:]) if a != b)
        lp = last_phase_of.get(cid, "Unknown")
        adverse_lp = lp in _BPIC15_ADVERSE_PHASES
        ruptured = bool(adverse_lp or has_bb_appeal[cid] or has_eind_abort[cid] or has_perm_susp[cid])
        out[cid] = {
            "case_id": cid,
            "municipality": municipality_tag,
            "first_ts": first_ts.get(cid, 0),
            "outcome_ts": rupture_ts.get(cid, last_ts.get(cid, first_ts.get(cid, 0))),
            "last_phase": lp,
            "includes_subcases": bool(sub_flag[cid]),
            "has_formal_bb_appeal": bool(has_bb_appeal[cid]),
            "has_eind_termination": bool(has_eind_abort[cid]),
            "has_permanent_suspension": bool(has_perm_susp[cid]),
            "aborted_dismissed_or_appealed": ruptured,
            "pre_outcome_awb45_deficiency": bool(has_awb45_deficiency[cid]),
            "pre_outcome_dept_switches": dept_switches,
            "pre_outcome_resource_switches": res_switches,
            "pre_outcome_distinct_resources": len(set(ress)),
            "pre_outcome_distinct_depts": len(set(depts)),
        }
    return out


def adapt_bpic15_municipality_ocel(
    cases: Sequence[Bpic15MunicipalityCase | Mapping[str, Any]],
    *,
    stream_id: str = "bpic15_municipality",
) -> AdaptedStream:
    """Map label-quarantined multi-department civil-service permit traces into `theia_telemetry_event_v1` (`0` text)."""
    norm_cases: list[Bpic15MunicipalityCase] = []
    for c in cases:
        if isinstance(c, Mapping):
            bad = set(c.keys()) & _BPIC15_FORBIDDEN_KEYS
            if bad:
                raise TheiaRefusal(f"[TELEMETRY-LABEL-QUARANTINE] BPIC15 adapter refuses {sorted(bad)}")
            steps_tup: list[Bpic15Step] = []
            for s in c.get("steps", ()):
                if isinstance(s, Mapping):
                    sbad = set(s.keys()) & _BPIC15_FORBIDDEN_KEYS
                    if sbad:
                        raise TheiaRefusal(f"[TELEMETRY-LABEL-QUARANTINE] BPIC15 step refuses {sorted(sbad)}")
                    code = str(s["event_code"]).upper()
                    if _is_bpic15_quarantined_code(code):
                        raise TheiaRefusal(f"[TELEMETRY-LABEL-QUARANTINE] Outcome/appeal code {code!r} forbidden")
                    steps_tup.append(
                        Bpic15Step(
                            ts=int(s["ts"]),
                            event_code=code,
                            resource_id=str(s["resource_id"]),
                            dept_id=str(s["dept_id"]),
                            includes_subcases=bool(s.get("includes_subcases", False)),
                            due_breached=bool(s.get("due_breached", False)),
                        )
                    )
                else:
                    if _is_bpic15_quarantined_code(s.event_code):
                        raise TheiaRefusal(f"[TELEMETRY-LABEL-QUARANTINE] Outcome/appeal code {s.event_code!r} forbidden")
                    steps_tup.append(s)
            norm_cases.append(
                Bpic15MunicipalityCase(
                    case_id=str(c["case_id"]),
                    includes_subcases=bool(c.get("includes_subcases", False)),
                    steps=tuple(steps_tup),
                )
            )
        else:
            norm_cases.append(c)

    b = _EventBuilder()
    stats: dict[str, int] = defaultdict(int)
    seen_actors: set[str] = set()

    for c in sorted(norm_cases, key=lambda x: (x.steps[0].ts if x.steps else 0, x.case_id)):
        if not c.steps:
            continue
        ch = f"permit:{c.case_id}"
        s0 = c.steps[0]
        if _is_bpic15_quarantined_code(s0.event_code):
            raise TheiaRefusal(f"[TELEMETRY-LABEL-QUARANTINE] Outcome/appeal code {s0.event_code!r} forbidden")
        lyr0 = 2 if s0.resource_id.split("_")[-1] == s0.dept_id.split("_")[-1] else 1
        if s0.resource_id not in seen_actors:
            b.add(s0.ts, s0.resource_id, s0.dept_id, f"life:{s0.resource_id}", "JOIN", layer=lyr0)
            seen_actors.add(s0.resource_id)
        last_key = b.add(s0.ts, s0.resource_id, s0.dept_id, ch, "REQUEST", layer=lyr0, horizon=1)
        last_ts = s0.ts
        last_res = s0.resource_id
        last_dept = s0.dept_id
        visited_desks: list[str] = [s0.resource_id]
        stats["cases"] += 1

        for st in c.steps[1:]:
            if _is_bpic15_quarantined_code(st.event_code):
                raise TheiaRefusal(f"[TELEMETRY-LABEL-QUARANTINE] Outcome/appeal code {st.event_code!r} forbidden")
            lyr = 2 if st.resource_id.split("_")[-1] == st.dept_id.split("_")[-1] else 1
            if st.resource_id not in seen_actors:
                b.add(st.ts, st.resource_id, st.dept_id, f"life:{st.resource_id}", "JOIN", layer=lyr)
                seen_actors.add(st.resource_id)
            gap = max(0, st.ts - last_ts)

            if st.event_code.startswith(("08_AWB45_", "09_AWB45_")):
                last_key = b.add(
                    st.ts, st.resource_id, st.dept_id, ch, "REVERT_CONTEST",
                    target=last_res if st.resource_id != last_res else None,
                    layer=lyr, ref=last_key, latency=gap if gap > 0 else None,
                    horizon=1, hops=1, knob=-1,
                )
                stats["awb45_deficiency_contests"] += 1
            elif st.event_code.startswith("07_OPS_"):
                last_key = b.add(
                    st.ts, st.resource_id, st.dept_id, ch, "SILENCE_TIMEOUT",
                    target=last_res if st.resource_id != last_res else None,
                    layer=lyr, ref=last_key, latency=gap if gap > 0 else None,
                )
                stats["term_suspensions"] += 1
            elif st.dept_id != last_dept or st.resource_id != last_res:
                reclag = b.reciprocity(st.resource_id, last_res, st.ts)
                hor = 3 if (st.dept_id != last_dept and not c.includes_subcases) else (2 if reclag is not None else 1)
                last_key = b.add(
                    st.ts, st.resource_id, st.dept_id, ch, "RESPONSE",
                    target=last_res, layer=lyr, ref=last_key, latency=gap,
                    horizon=hor, reclag=reclag if hor == 2 else None,
                )
                stats["desk_handoffs"] += 1
                if visited_desks[-1] != st.resource_id:
                    visited_desks.append(st.resource_id)
                    if len(set(visited_desks)) >= 4:
                        b.add(
                            st.ts, st.resource_id, st.dept_id, ch, "ESCALATE",
                            target=last_res, layer=lyr, ref=last_key,
                            hops=len(set(visited_desks)), horizon=1,
                        )
                        stats["fragmentation_escalations"] += 1
            else:
                hor = 2 if not c.includes_subcases else 1
                last_key = b.add(
                    st.ts, st.resource_id, st.dept_id, ch, "CONTRIBUTE",
                    layer=lyr, ref=last_key, latency=gap if gap > 0 else None,
                    horizon=hor, knob=1,
                )
                stats["intra_desk_steps"] += 1

            if st.due_breached or gap > _BPIC15_STALL_SEC:
                b.add(
                    st.ts, st.resource_id, st.dept_id, ch, "SILENCE_TIMEOUT",
                    target=last_res if st.resource_id != last_res else None,
                    layer=lyr, ref=last_key,
                )
                stats["sla_or_stall_timeouts"] += 1

            last_ts = st.ts
            last_res = st.resource_id
            last_dept = st.dept_id

    obs = _observed("group_id", "layer_rank", "response_latency", "reciprocity_lag", "escalation_hops", "knob_direction")
    return _finish(stream_id, b, obs, stats=stats)




_BPIC17_QUARANTINED_EVENTS: frozenset[str] = frozenset({
    "A_PENDING", "A_CANCELLED", "A_DENIED",
    "O_ACCEPTED", "O_CANCELLED", "O_REFUSED",
})
_BPIC17_FORBIDDEN_KEYS: frozenset[str] = frozenset({
    "Accepted", "Selected", "funded_pending", "cancelled_abandoned", "denied_rejected", "adverse_outcome", "text",
})


@dataclass(frozen=True)
class Bpic17LoanStep:
    """One pre-disposition operational retail bank loan-underwriting step (`0` text, outcomes stripped)."""

    ts: int
    event_type: str
    origin_layer: int
    resource_id: str
    offer_id: str
    lifecycle: str


@dataclass(frozen=True)
class Bpic17LoanCase:
    """Label-quarantined pre-disposition loan application trace (`BPIC17`)."""

    case_id: str
    steps: tuple[Bpic17LoanStep, ...]


def load_bpic17_loan_cases_and_labels(
    ocel_zip_path: str | Path,
) -> tuple[list[Bpic17LoanCase], dict[str, dict[str, Any]]]:
    """Single-pass loader returning `(quarantined_pre_outcome_cases, out_of_band_labels)` for `BPIC17_ocel2.zip`."""
    import zipfile

    with zipfile.ZipFile(Path(ocel_zip_path), "r") as zf:
        jname = next(n for n in zf.namelist() if n.endswith(".json"))
        obj = json.loads(zf.read(jname).decode("utf-8"))

    raw_by_case: dict[str, list[tuple[int, float, str, int, str, str, str]]] = defaultdict(list)
    for ev in obj.get("events", ()):
        et = str(ev.get("type") or "").strip()
        if not et:
            continue
        ts = _parse_flexible_date_ts(ev.get("time"))
        if ts is None:
            continue
        cid = ""
        orig = "Application"
        res = "User_UNK"
        off_id = ""
        lcyc = "COMPLETE"
        idx_v = 0.0
        for a in ev.get("attributes", ()):
            nm = a.get("name")
            val = a.get("value")
            if nm == "case" and val:
                cid = str(val).strip()
            elif nm == "EventOrigin" and val:
                orig = str(val).strip()
            elif nm == "resource" and val:
                res = "uw_" + re.sub(r"[^A-Za-z0-9_]+", "_", str(val).strip())
            elif nm == "OfferID" and val and str(val).strip() != "Unknown":
                off_id = str(val).strip()
            elif nm == "lifecycle" and val:
                lcyc = str(val).strip().upper()
            elif nm == "idx" and val is not None:
                try:
                    idx_v = float(val)
                except (TypeError, ValueError):
                    idx_v = 0.0
        if not cid:
            continue
        lyr = 2 if orig == "Workflow" else (1 if orig == "Offer" else 0)
        raw_by_case[cid].append((ts, idx_v, et, lyr, res, off_id, lcyc))

    cases_out: list[Bpic17LoanCase] = []
    labels_out: dict[str, dict[str, Any]] = {}

    for cid, rows in raw_by_case.items():
        rows.sort(key=lambda r: (r[0], r[1]))
        first_ts = rows[0][0]
        outcome_ts = rows[-1][0]
        seen_terminal = False
        funded = False
        cancelled = False
        denied = False
        pre_steps: list[Bpic17LoanStep] = []
        incomplete_cnt = 0
        seen_o_returned = False
        fraud_flag = False
        offers_seen: set[str] = set()
        resources_seq: list[str] = []

        for ts, _, et, lyr, res, off_id, lcyc in rows:
            et_up = et.upper()
            if et_up in _BPIC17_QUARANTINED_EVENTS:
                if not seen_terminal:
                    seen_terminal = True
                    outcome_ts = ts
                if et_up in ("A_PENDING", "O_ACCEPTED"):
                    funded = True
                elif et_up in ("A_CANCELLED", "O_CANCELLED"):
                    cancelled = True
                elif et_up in ("A_DENIED", "O_REFUSED"):
                    denied = True
                continue
            if seen_terminal:
                continue
            # Keep COMPLETE / SCHEDULE / SUSPEND milestones (collapse duplicate START/RESUME chatter)
            if lcyc not in ("COMPLETE", "SUSPEND", "ATE_ABORT", "WITHDRAW"):
                continue
            if et_up == "A_INCOMPLETE":
                incomplete_cnt += 1
            if et_up == "O_RETURNED":
                seen_o_returned = True
            if "FRAUD" in et_up:
                fraud_flag = True
            if off_id:
                offers_seen.add(off_id)
            elif et_up == "O_CREATE OFFER":
                offers_seen.add(f"off_{len(offers_seen) + 1}")
            if res != "uw_Unknown":
                resources_seq.append(res)
            pre_steps.append(
                Bpic17LoanStep(
                    ts=ts,
                    event_type=et,
                    origin_layer=lyr,
                    resource_id=res,
                    offer_id=off_id,
                    lifecycle=lcyc,
                )
            )

        if not pre_steps:
            continue
        cases_out.append(Bpic17LoanCase(case_id=cid, steps=tuple(pre_steps)))
        res_switches = sum(1 for a, b in zip(resources_seq, resources_seq[1:]) if a != b)
        # An application is Funded iff A_Pending reached without A_Cancelled/A_Denied override
        is_funded = bool(funded and not (cancelled and not funded))
        is_cancelled_only = bool(cancelled and not funded and not denied)
        is_denied_only = bool(denied and not funded)
        labels_out[cid] = {
            "case_id": cid,
            "first_ts": first_ts,
            "outcome_ts": outcome_ts,
            "turnaround_days": round(max(0, outcome_ts - first_ts) / 86_400.0, 3),
            "funded_pending": is_funded,
            "cancelled_abandoned": is_cancelled_only,
            "denied_rejected": is_denied_only,
            "adverse_unfunded": not is_funded,
            "pre_outcome_o_returned": seen_o_returned,
            "pre_outcome_incomplete_bounces": incomplete_cnt,
            "pre_outcome_offer_count": len(offers_seen),
            "pre_outcome_fraud_assessed": fraud_flag,
            "pre_outcome_underwriter_switches": res_switches,
        }

    cases_out.sort(key=lambda c: (c.steps[0].ts, c.case_id))
    return cases_out, labels_out


def adapt_bpic17_loan_underwriting_ocel(
    cases: Sequence[Bpic17LoanCase | Mapping[str, Any]],
    *,
    stream_id: str = "bpic17_loan_underwriting",
) -> AdaptedStream:
    """Map strictly pre-disposition `BPIC17` loan-underwriting traces into `theia_telemetry_event_v1` (`0` text)."""
    norm: list[Bpic17LoanCase] = []
    for c in cases:
        if isinstance(c, Mapping):
            bad = set(c.keys()) & _BPIC17_FORBIDDEN_KEYS
            if bad:
                raise TheiaRefusal(f"[TELEMETRY-LABEL-QUARANTINE] BPIC17 adapter refuses {sorted(bad)}")
            st_list: list[Bpic17LoanStep] = []
            for s in c.get("steps", ()):
                if isinstance(s, Mapping):
                    sbad = set(s.keys()) & _BPIC17_FORBIDDEN_KEYS
                    if sbad:
                        raise TheiaRefusal(f"[TELEMETRY-LABEL-QUARANTINE] BPIC17 step refuses {sorted(sbad)}")
                    et = str(s["event_type"]).strip()
                    if et.upper() in _BPIC17_QUARANTINED_EVENTS:
                        raise TheiaRefusal(f"[TELEMETRY-LABEL-QUARANTINE] Disposition event {et!r} forbidden")
                    st_list.append(
                        Bpic17LoanStep(
                            ts=int(s["ts"]),
                            event_type=et,
                            origin_layer=int(s.get("origin_layer", 0)),
                            resource_id=str(s.get("resource_id", "uw_1")),
                            offer_id=str(s.get("offer_id", "")),
                            lifecycle=str(s.get("lifecycle", "COMPLETE")).upper(),
                        )
                    )
                else:
                    if s.event_type.upper() in _BPIC17_QUARANTINED_EVENTS:
                        raise TheiaRefusal(f"[TELEMETRY-LABEL-QUARANTINE] Disposition event {s.event_type!r} forbidden")
                    st_list.append(s)
            norm.append(Bpic17LoanCase(case_id=str(c["case_id"]), steps=tuple(st_list)))
        else:
            norm.append(c)

    b = _EventBuilder()
    stats: dict[str, int] = defaultdict(int)
    seen_res: set[str] = set()

    for c in sorted(norm, key=lambda x: (x.steps[0].ts if x.steps else 0, x.case_id)):
        if not c.steps:
            continue
        ch = f"loan:{c.case_id}"
        s0 = c.steps[0]
        if s0.event_type.upper() in _BPIC17_QUARANTINED_EVENTS:
            raise TheiaRefusal(f"[TELEMETRY-LABEL-QUARANTINE] Disposition event {s0.event_type!r} forbidden")
        if s0.resource_id not in seen_res:
            b.add(s0.ts, s0.resource_id, f"tier_{s0.origin_layer}", f"life:{s0.resource_id}", "JOIN", layer=s0.origin_layer)
            seen_res.add(s0.resource_id)
        last_key = b.add(s0.ts, s0.resource_id, f"tier_{s0.origin_layer}", ch, "REQUEST", layer=s0.origin_layer, horizon=1)
        last_ts = s0.ts
        last_res = s0.resource_id
        offers_seen: set[str] = set()
        stats["applications"] += 1

        for st in c.steps[1:]:
            et_up = st.event_type.upper()
            if et_up in _BPIC17_QUARANTINED_EVENTS:
                raise TheiaRefusal(f"[TELEMETRY-LABEL-QUARANTINE] Disposition event {st.event_type!r} forbidden")
            if st.resource_id not in seen_res:
                b.add(st.ts, st.resource_id, f"tier_{st.origin_layer}", f"life:{st.resource_id}", "JOIN", layer=st.origin_layer)
                seen_res.add(st.resource_id)
            gap = max(0, st.ts - last_ts)
            if st.offer_id:
                offers_seen.add(st.offer_id)

            if et_up in ("A_INCOMPLETE", "W_CALL INCOMPLETE FILES") or st.lifecycle in ("ATE_ABORT", "WITHDRAW"):
                last_key = b.add(
                    st.ts, st.resource_id, f"tier_{st.origin_layer}", ch, "REVERT_CONTEST",
                    target=last_res if st.resource_id != last_res else None,
                    layer=st.origin_layer, ref=last_key, latency=gap if gap > 0 else None,
                    horizon=1, hops=1, knob=-1,
                )
                stats["incomplete_rework_bounces"] += 1
            elif st.lifecycle == "SUSPEND" or gap >= 7 * 86_400:
                last_key = b.add(
                    st.ts, st.resource_id, f"tier_{st.origin_layer}", ch, "SILENCE_TIMEOUT",
                    target=last_res if st.resource_id != last_res else None,
                    layer=st.origin_layer, ref=last_key, latency=gap if gap > 0 else None,
                )
                stats["underwriting_stalls"] += 1
            elif "FRAUD" in et_up or (et_up.startswith("O_CREATE") and len(offers_seen) >= 2):
                hops_v = max(1, len(offers_seen) - 1) if et_up.startswith("O_") else 2
                last_key = b.add(
                    st.ts, st.resource_id, f"tier_{st.origin_layer}", ch, "ESCALATE",
                    target=last_res if st.resource_id != last_res else None,
                    layer=2, ref=last_key, latency=gap if gap > 0 else None,
                    horizon=1, hops=hops_v,
                )
                if "FRAUD" in et_up:
                    stats["fraud_escalations"] += 1
                else:
                    stats["shotgun_competing_offers"] += 1
            elif st.resource_id != last_res:
                reclag = b.reciprocity(st.resource_id, last_res, st.ts)
                last_key = b.add(
                    st.ts, st.resource_id, f"tier_{st.origin_layer}", ch, "RESPONSE",
                    target=last_res, layer=st.origin_layer, ref=last_key,
                    latency=gap if gap > 0 else None,
                    horizon=3 if (et_up in ("A_COMPLETE", "O_RETURNED") and reclag is not None) else 2,
                    reclag=reclag, knob=1,
                )
                stats["underwriter_handoffs"] += 1
            else:
                last_key = b.add(
                    st.ts, st.resource_id, f"tier_{st.origin_layer}", ch, "CONTRIBUTE",
                    layer=st.origin_layer, ref=last_key,
                    horizon=3 if et_up in ("A_COMPLETE", "O_RETURNED") else 2,
                    knob=1,
                )
                stats["validation_progress"] += 1

            last_ts = st.ts
            last_res = st.resource_id

    obs = _observed("group_id", "layer_rank", "response_latency", "reciprocity_lag", "escalation_hops", "knob_direction")
    return _finish(stream_id, b, obs, stats=stats)


_BPIC19_QUARANTINED_EVENTS: frozenset[str] = frozenset({
    "CLEAR INVOICE",
    "DELETE PURCHASE ORDER ITEM",
    "BLOCK PURCHASE ORDER ITEM",
    "SET PAYMENT BLOCK",
    "REMOVE PAYMENT BLOCK",
    "CANCEL INVOICE RECEIPT",
    "CANCEL GOODS RECEIPT",
    "CANCEL SUBSEQUENT INVOICE",
    "SRM: DELETED",
})
_BPIC19_CHANGE_REWORK_PREFIXES: tuple[str, ...] = (
    "CHANGE PRICE",
    "CHANGE QUANTITY",
    "CHANGE DELIVERY INDICATOR",
    "CHANGE APPROVAL FOR PURCHASE ORDER",
    "CHANGE STORAGE LOCATION",
    "CHANGE CURRENCY",
    "CHANGE PAYMENT TERM",
    "CHANGE REJECTION INDICATOR",
    "CHANGE FINAL INVOICE INDICATOR",
    "SRM: INCOMPLETE",
    "SRM: TRANSFER FAILED",
)
_BPIC19_FORBIDDEN_KEYS: frozenset[str] = frozenset({
    "invoice_cleared", "payment_blocked_or_cancelled", "deleted_or_reversed", "settlement_outcome", "text",
})
_BPIC19_MIN_VALID_TS: int = 1514764800  # 2018-01-01T00:00:00Z (filters SAP 1948 backdate placeholders)
_BPIC19_MAX_VALID_TS: int = 1580515200  # 2020-02-01T00:00:00Z


@dataclass(frozen=True)
class Bpic19P2PStep:
    """One pre-settlement operational Purchase-to-Pay (`P2P`) procurement event (`0` text, outcomes stripped)."""

    ts: int
    event_type: str
    actor_id: str
    spend_group: str
    layer_rank: int


@dataclass(frozen=True)
class Bpic19P2PCase:
    """Label-quarantined pre-settlement Purchase-Order Item trace (`BPIC19`)."""

    case_id: str
    requires_3way_gr: bool
    steps: tuple[Bpic19P2PStep, ...]


def load_bpic19_p2p_cases_and_labels(
    ocel_zip_path: str | Path,
) -> tuple[list[Bpic19P2PCase], dict[str, dict[str, Any]]]:
    """Single-pass loader returning `(quarantined_pre_settlement_cases, out_of_band_labels)` for `BPIC19_ocel2.zip`."""
    import zipfile

    with zipfile.ZipFile(Path(ocel_zip_path), "r") as zf:
        jname = next(n for n in zf.namelist() if n.endswith(".json"))
        obj = json.loads(zf.read(jname).decode("utf-8"))

    raw_by_case: dict[str, list[tuple[int, float, str, str, str, int, bool]]] = defaultdict(list)
    for ev in obj.get("events", ()):
        et = str(ev.get("type") or "").strip()
        if not et:
            continue
        ts = _parse_flexible_date_ts(ev.get("time"))
        if ts is None or not (_BPIC19_MIN_VALID_TS <= ts <= _BPIC19_MAX_VALID_TS):
            continue
        cid = ""
        res = "NONE"
        vend = "vend_UNK"
        comp = "comp_0"
        item_cat = ""
        idx_v = 0.0
        for a in ev.get("attributes", ()):
            nm = a.get("name")
            val = a.get("value")
            if nm == "cID" and val:
                cid = str(val).strip()
            elif nm == "resource" and val:
                res = str(val).strip()
            elif nm == "cVendor" and val:
                vend = str(val).strip()
            elif nm == "cCompany" and val:
                comp = str(val).strip()
            elif nm == "cItemCat" and val:
                item_cat = str(val).strip()
            elif nm == "idx" and val is not None:
                try:
                    idx_v = float(val)
                except (TypeError, ValueError):
                    idx_v = 0.0
        if not cid:
            continue
        et_up = et.upper()
        if res and res not in ("NONE", "Unknown", "batch_00"):
            actor = "buyer_" + re.sub(r"[^A-Za-z0-9_]+", "_", res)
            lyr = 2 if ("RELEASE" in et_up or "APPROVAL" in et_up or "SRM:" in et_up) else 1
        elif "VENDOR" in et_up or "INVOICE" in et_up or "ORDER CONFIRMATION" in et_up:
            actor = "vend_" + re.sub(r"[^A-Za-z0-9_]+", "_", vend)
            lyr = 0
        else:
            actor = "sys_" + re.sub(r"[^A-Za-z0-9_]+", "_", comp)
            lyr = 1
        req_3way = "3-way" in item_cat.lower()
        grp = "p2p_" + re.sub(r"[^A-Za-z0-9_]+", "_", comp)
        raw_by_case[cid].append((ts, idx_v, et, actor, grp, lyr, req_3way))

    cases_out: list[Bpic19P2PCase] = []
    labels_out: dict[str, dict[str, Any]] = {}

    for cid, rows in raw_by_case.items():
        rows.sort(key=lambda r: (r[0], r[1]))
        first_ts = rows[0][0]
        outcome_ts = rows[-1][0]
        req_3way = any(r[6] for r in rows)
        seen_terminal = False
        cleared = False
        pay_blocked = False
        cancelled_or_deleted = False

        seen_po = False
        seen_gr = False
        seen_inv = False
        maverick_inv_before_po = False
        premature_inv_before_gr = False
        change_rework_cnt = 0
        pre_steps: list[Bpic19P2PStep] = []
        actors_seq: list[str] = []

        for ts, _, et, actor, grp, lyr, _ in rows:
            et_up = et.upper()
            if et_up in _BPIC19_QUARANTINED_EVENTS:
                if not seen_terminal:
                    seen_terminal = True
                    outcome_ts = ts
                if et_up == "CLEAR INVOICE":
                    cleared = True
                elif et_up in ("SET PAYMENT BLOCK", "BLOCK PURCHASE ORDER ITEM"):
                    pay_blocked = True
                elif et_up in (
                    "DELETE PURCHASE ORDER ITEM", "CANCEL INVOICE RECEIPT",
                    "CANCEL GOODS RECEIPT", "CANCEL SUBSEQUENT INVOICE", "SRM: DELETED",
                ):
                    cancelled_or_deleted = True
                continue
            if seen_terminal:
                continue

            if et_up in ("CREATE PURCHASE ORDER ITEM", "SRM: ORDERED"):
                seen_po = True
            elif et_up in ("RECORD GOODS RECEIPT", "RECORD SERVICE ENTRY SHEET"):
                seen_gr = True
            elif et_up in ("VENDOR CREATES INVOICE", "RECORD INVOICE RECEIPT", "VENDOR CREATES DEBIT MEMO"):
                if not seen_po:
                    maverick_inv_before_po = True
                if req_3way and not seen_gr:
                    premature_inv_before_gr = True
                seen_inv = True

            if et_up.startswith(_BPIC19_CHANGE_REWORK_PREFIXES):
                change_rework_cnt += 1

            actors_seq.append(actor)
            pre_steps.append(
                Bpic19P2PStep(
                    ts=ts,
                    event_type=et,
                    actor_id=actor,
                    spend_group=grp,
                    layer_rank=lyr,
                )
            )

        if not pre_steps:
            continue
        cases_out.append(Bpic19P2PCase(case_id=cid, requires_3way_gr=req_3way, steps=tuple(pre_steps)))
        has_exception = bool(pay_blocked or cancelled_or_deleted)
        clean_settled = bool(cleared and not has_exception)
        labels_out[cid] = {
            "case_id": cid,
            "first_ts": first_ts,
            "outcome_ts": outcome_ts,
            "requires_3way_gr": req_3way,
            "invoice_cleared": cleared,
            "payment_blocked": pay_blocked,
            "cancelled_or_deleted": cancelled_or_deleted,
            "exception_or_unsettled": not clean_settled,
            "payment_blocked_or_cancelled": has_exception,
            "pre_outcome_maverick_invoice_before_po": maverick_inv_before_po,
            "pre_outcome_invoice_before_gr": premature_inv_before_gr,
            "pre_outcome_all_3_legs_matched": bool(seen_po and seen_gr and seen_inv),
            "pre_outcome_change_rework_count": change_rework_cnt,
            "pre_outcome_actor_switches": sum(1 for a, b in zip(actors_seq, actors_seq[1:]) if a != b),
        }

    cases_out.sort(key=lambda c: (c.steps[0].ts, c.case_id))
    return cases_out, labels_out


def adapt_bpic19_p2p_supply_ocel(
    cases: Sequence[Bpic19P2PCase | Mapping[str, Any]],
    *,
    stream_id: str = "bpic19_p2p_supply",
) -> AdaptedStream:
    """Map strictly pre-settlement `BPIC19` Purchase-to-Pay traces into `theia_telemetry_event_v1` (`0` text)."""
    norm: list[Bpic19P2PCase] = []
    for c in cases:
        if isinstance(c, Mapping):
            bad = set(c.keys()) & _BPIC19_FORBIDDEN_KEYS
            if bad:
                raise TheiaRefusal(f"[TELEMETRY-LABEL-QUARANTINE] BPIC19 adapter refuses {sorted(bad)}")
            st_list: list[Bpic19P2PStep] = []
            for s in c.get("steps", ()):
                if isinstance(s, Mapping):
                    sbad = set(s.keys()) & _BPIC19_FORBIDDEN_KEYS
                    if sbad:
                        raise TheiaRefusal(f"[TELEMETRY-LABEL-QUARANTINE] BPIC19 step refuses {sorted(sbad)}")
                    et = str(s["event_type"]).strip()
                    if et.upper() in _BPIC19_QUARANTINED_EVENTS:
                        raise TheiaRefusal(f"[TELEMETRY-LABEL-QUARANTINE] Settlement/block event {et!r} forbidden")
                    st_list.append(
                        Bpic19P2PStep(
                            ts=int(s["ts"]),
                            event_type=et,
                            actor_id=str(s.get("actor_id", "buyer_1")),
                            spend_group=str(s.get("spend_group", "p2p_0")),
                            layer_rank=int(s.get("layer_rank", 1)),
                        )
                    )
                else:
                    if s.event_type.upper() in _BPIC19_QUARANTINED_EVENTS:
                        raise TheiaRefusal(f"[TELEMETRY-LABEL-QUARANTINE] Settlement/block event {s.event_type!r} forbidden")
                    st_list.append(s)
            norm.append(
                Bpic19P2PCase(
                    case_id=str(c["case_id"]),
                    requires_3way_gr=bool(c.get("requires_3way_gr", True)),
                    steps=tuple(st_list),
                )
            )
        else:
            norm.append(c)

    b = _EventBuilder()
    stats: dict[str, int] = defaultdict(int)
    seen_actors: set[str] = set()

    for c in sorted(norm, key=lambda x: (x.steps[0].ts if x.steps else 0, x.case_id)):
        if not c.steps:
            continue
        ch = f"po:{c.case_id}"
        s0 = c.steps[0]
        et0 = s0.event_type.upper()
        if et0 in _BPIC19_QUARANTINED_EVENTS:
            raise TheiaRefusal(f"[TELEMETRY-LABEL-QUARANTINE] Settlement/block event {s0.event_type!r} forbidden")
        if s0.actor_id not in seen_actors:
            b.add(s0.ts, s0.actor_id, s0.spend_group, f"life:{s0.actor_id}", "JOIN", layer=s0.layer_rank)
            seen_actors.add(s0.actor_id)

        seen_po = et0 in ("CREATE PURCHASE ORDER ITEM", "SRM: ORDERED")
        seen_gr = et0 in ("RECORD GOODS RECEIPT", "RECORD SERVICE ENTRY SHEET")
        seen_inv = et0 in ("VENDOR CREATES INVOICE", "RECORD INVOICE RECEIPT", "VENDOR CREATES DEBIT MEMO")
        change_cnt = 0

        if seen_inv and not seen_po:
            # Maverick retroactive invoice arriving before PO creation!
            last_key = b.add(
                s0.ts, s0.actor_id, s0.spend_group, ch, "REVERT_CONTEST",
                layer=s0.layer_rank, horizon=1, hops=1, knob=-1,
            )
            stats["maverick_invoices_before_po"] += 1
        else:
            last_key = b.add(s0.ts, s0.actor_id, s0.spend_group, ch, "REQUEST", layer=s0.layer_rank, horizon=1)
        last_ts = s0.ts
        last_actor = s0.actor_id
        stats["po_items"] += 1

        for st in c.steps[1:]:
            et_up = st.event_type.upper()
            if et_up in _BPIC19_QUARANTINED_EVENTS:
                raise TheiaRefusal(f"[TELEMETRY-LABEL-QUARANTINE] Settlement/block event {st.event_type!r} forbidden")
            if st.actor_id not in seen_actors:
                b.add(st.ts, st.actor_id, st.spend_group, f"life:{st.actor_id}", "JOIN", layer=st.layer_rank)
                seen_actors.add(st.actor_id)
            gap = max(0, st.ts - last_ts)

            if et_up in ("CREATE PURCHASE ORDER ITEM", "SRM: ORDERED"):
                seen_po = True
            elif et_up in ("RECORD GOODS RECEIPT", "RECORD SERVICE ENTRY SHEET"):
                seen_gr = True

            is_inv = et_up in ("VENDOR CREATES INVOICE", "RECORD INVOICE RECEIPT", "VENDOR CREATES DEBIT MEMO")
            if is_inv:
                seen_inv = True

            if et_up.startswith(_BPIC19_CHANGE_REWORK_PREFIXES):
                change_cnt += 1
                last_key = b.add(
                    st.ts, st.actor_id, st.spend_group, ch, "REVERT_CONTEST",
                    target=last_actor if st.actor_id != last_actor else None,
                    layer=st.layer_rank, ref=last_key, latency=gap if gap > 0 else None,
                    horizon=1, hops=min(4, change_cnt), knob=-1,
                )
                stats["bullwhip_change_reworks"] += 1
                if change_cnt >= 2:
                    b.add(
                        st.ts, st.actor_id, st.spend_group, ch, "ESCALATE",
                        target=last_actor if st.actor_id != last_actor else None,
                        layer=2, ref=last_key, hops=min(4, change_cnt), horizon=1,
                    )
            elif is_inv and (not seen_po or (c.requires_3way_gr and not seen_gr)):
                last_key = b.add(
                    st.ts, st.actor_id, st.spend_group, ch, "REVERT_CONTEST",
                    target=last_actor if st.actor_id != last_actor else None,
                    layer=st.layer_rank, ref=last_key, latency=gap if gap > 0 else None,
                    horizon=1, hops=1, knob=-1,
                )
                if not seen_po:
                    stats["maverick_invoices_before_po"] += 1
                else:
                    stats["premature_invoices_before_gr"] += 1
            elif gap >= 45 * 86_400:
                last_key = b.add(
                    st.ts, st.actor_id, st.spend_group, ch, "SILENCE_TIMEOUT",
                    target=last_actor if st.actor_id != last_actor else None,
                    layer=st.layer_rank, ref=last_key, latency=gap,
                )
                stats["supply_delivery_stalls"] += 1
            else:
                all_3 = seen_po and (seen_gr or not c.requires_3way_gr) and seen_inv
                reclag = b.reciprocity(st.actor_id, last_actor, st.ts) if st.actor_id != last_actor else None
                hor = 3 if all_3 else 2
                if st.actor_id != last_actor:
                    last_key = b.add(
                        st.ts, st.actor_id, st.spend_group, ch, "RESPONSE",
                        target=last_actor, layer=st.layer_rank, ref=last_key,
                        latency=gap if gap > 0 else None, horizon=hor, reclag=reclag, knob=1,
                    )
                else:
                    last_key = b.add(
                        st.ts, st.actor_id, st.spend_group, ch, "CONTRIBUTE",
                        layer=st.layer_rank, ref=last_key, horizon=hor, knob=1,
                    )
                if all_3:
                    stats["synchronized_3way_matches"] += 1

            last_ts = st.ts
            last_actor = st.actor_id

    obs = _observed("group_id", "layer_rank", "response_latency", "reciprocity_lag", "escalation_hops", "knob_direction")
    return _finish(stream_id, b, obs, stats=stats)

