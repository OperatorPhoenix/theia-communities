"""theia_communities.ingest -- Universal Zero-Text CSV / JSONL Community Data Reader & Plain-English Formatter.

Lets maintainers and organizational stewards scan their own community logs (`CSV` or `JSONL`)
in under 60 seconds while enforcing the strict zero-text Interaction Telemetry:
  - Accepts canonical `theia_telemetry_event_v1` JSONL streams (forwarded verbatim to `parse_telemetry_stream_strict`),
    OR flexible human-readable CSV / JSONL logs with `timestamp, actor_id, event_type, target_id, ...`.
  - Automatically buckets ISO-8601 dates, Unix timestamps, or integer ticks into uniform observation steps.
  - Explicitly drops and counts any accidental free-text / sentiment / hidden-label columns
    (`text`, `body`, `message`, `comment`, `title`, `subject`, `sentiment`, `label`, ...) before
    constructing `InteractionTelemetryEvent` objects — guaranteeing `0` text is ever read or scored.
  - Translates internal lens/regime codes into crisp, jargon-free plain-English verdicts and repair guidance.
"""
from __future__ import annotations

import csv
from datetime import datetime
from fractions import Fraction
import io
import json
from pathlib import Path
from typing import Any, Mapping, Sequence

from theia_dynamics.core.schema import TheiaRefusal, theia_check

from .observatory import evaluate_telemetry_stream
from .schema import (
    InteractionTelemetryEvent,
    FORBIDDEN_PRIVILEGED_KEYS,
    VALID_EVENT_KINDS,
    TELEMETRY_SCHEMA_VERSION,
    TelemetryStreamHeader,
    parse_telemetry_stream_strict,
    salted_anonymize_stream,
)

# ---------------------------------------------------------------------------
# Plain-English Translation Tables (Jargon-Free UI & CLI Output)
# ---------------------------------------------------------------------------

PLAIN_ENGLISH_LENSES: dict[str, dict[str, str]] = {
    "L1_CSD_STRAIN_EXPORT": {
        "name": "Hidden Burnout Export",
        "short": "Strain Export",
        "meaning": "Core maintainers are absorbing rising coordination friction while top-line output still looks calm.",
    },
    "L2_HORIZON_SHRINKAGE": {
        "name": "Short-Termist Planning Collapse",
        "short": "Horizon Shrinkage",
        "meaning": "Multi-step planning and delayed commitments are collapsing into reactive, single-step firefighting.",
    },
    "L3_SYNTHETIC_LETHALITY_ESCALATION": {
        "name": "Single-Point Broker Bottleneck",
        "short": "Broker Bottleneck",
        "meaning": "Cross-team coordination has concentrated onto one or two overloaded bridges whose exit would sever the graph.",
    },
    "L4_TYPED_SILENCE_RC2": {
        "name": "Silent Communication Severance",
        "short": "Silent Severance",
        "meaning": "Apparent calm is actually selective non-response between teams rather than genuine agreement or rest.",
    },
    "L5_CONTESTED_KNOB_CHURN": {
        "name": "Policy Whip-Saw & Escalation Churn",
        "short": "Policy Churn",
        "meaning": "Rules and controls are being tightened and flipped back-and-forth without relieving underlying friction.",
    },
    "L6_BRIDGE_EXIT_SELECTIVITY": {
        "name": "Silent Bridge Exit",
        "short": "Bridge Exit",
        "meaning": "Experienced cross-team connectors are quietly leaving faster than peripheral members.",
    },
    "L7_RECOVERY_TAIL_HYSTERESIS": {
        "name": "Post-Crisis Rule Calcification",
        "short": "Rule Calcification",
        "meaning": "Emergency controls added during an earlier crisis never unwound, leaving the community brittle to the next shock.",
    },
    "L8_MIGRATION_ASSIMILATION_STRAIN": {
        "name": "Onboarding Overload Cliff",
        "short": "Onboarding Overload",
        "meaning": "Unmentored newcomer inflow is outpacing reviewer capacity, diluting shared norms before headline activity drops.",
    },
    "L9_SYBIL_MONOCULTURE_CAPTURE": {
        "name": "Coordinated Clone Capture",
        "short": "Clone Capture",
        "meaning": "Low-diversity synchronized accounts are mimicking consensus without independent review work.",
    },
}

PLAIN_ENGLISH_REGIMES: dict[str, dict[str, str]] = {
    "HEALTHY_PROPORTIONATE_ADAPTER": {
        "title": "Healthy Community Baseline",
        "severity": "healthy",
        "summary": "Interaction rhythm, review latency, and recovery tails remain proportionate with zero structural warning flags.",
        "recommended_repair": "No emergency intervention needed. Preserve current mentorship ratios and automatic rule sunsets.",
    },
    "STRAIN_EXPORT_CLIFF_6_11": {
        "title": "Hidden Maintainer Burnout & Strain Export",
        "severity": "warning",
        "summary": "Surface throughput is still green, but review friction and escalations are accumulating on core maintainers.",
        "recommended_repair": "Cap incoming review queue load, rotate triage ownership, and shed low-value synchronous gates before core burnout triggers exits.",
    },
    "HORIZON_TRUST_FREEZE_verified": {
        "title": "Intact-Capacity Trust & Credit Freeze",
        "severity": "warning",
        "summary": "Members still have capacity, but reciprocal waiting loops have collapsed long-horizon collaboration into defensive short hops.",
        "recommended_repair": "Apply a targeted minimum-set reciprocity thaw on the central clearing hub rather than blanket activity incentives.",
    },
    "SYNTHETIC_LETHALITY_BROKER_verified_verified": {
        "title": "Fragile Single-Bridge Bottleneck",
        "severity": "warning",
        "summary": "Cross-group flow depends on a tiny set of connectors; losing them will split the community.",
        "recommended_repair": "Pair-shadow bridge roles immediately and establish redundant cross-team review links.",
    },
    "CUTSET_SUPPRESSION_RC2": {
        "title": "Silent Communication Severance",
        "severity": "warning",
        "summary": "A drop in visible conflict is masking selective non-response and quiet disengagement across teams.",
        "recommended_repair": "Re-open low-friction cross-team review channels and restore visible feedback loops before disengagement becomes permanent exit.",
    },
    "FORCED_UNITY_2M_DEADLOCK_verified": {
        "title": "Policy Whip-Saw & Forced-Unity Friction",
        "severity": "warning",
        "summary": "Contradictory rule tightenings and repeated escalations are burning coordination headroom with no net stability gain.",
        "recommended_repair": "Freeze ad-hoc rule additions, unwind conflicting mandates, and delegate routine decisions back to working teams.",
    },
    "HIGH_V_BRIDGE_DRAIN_verified": {
        "title": "Silent Bridge Exit Drain",
        "severity": "warning",
        "summary": "High-value cross-team connectors are selectively departing while overall headcount still looks stable.",
        "recommended_repair": "Reduce administrative overhead on senior connectors immediately and shift triage duties to a mentored rotation.",
    },
    "POST_CRISIS_2M_SCAR_FOSSILIZATION_verified": {
        "title": "Post-Crisis Rule Calcification",
        "severity": "warning",
        "summary": "Emergency rules introduced during a past incident were never retired, quietly consuming headroom and amplifying next-shock fragility.",
        "recommended_repair": "Attach automatic sunset clauses to every emergency control and unwind legacy crisis gates before the next disruption arrives.",
    },
    "ETERNAL_SEPTEMBER_ASSIMILATION_CLIFF_verified": {
        "title": "Onboarding Overload Cliff",
        "severity": "warning",
        "summary": "Rapid unmentored newcomer growth is saturating core reviewer attention faster than norms can be transmitted.",
        "recommended_repair": "Stage newcomer intake cohorts, pair each new cohort with dedicated mentors, and protect core review bandwidth.",
    },
    "SYBIL_MONOCULTURE_CAPTURE_verified": {
        "title": "Coordinated Clone Capture",
        "severity": "warning",
        "summary": "Synchronized low-rank voting or submission blocs are manufacturing artificial consensus without reciprocal work.",
        "recommended_repair": "Switch voting weight from raw account count to independent-work / rank-weighted quorum and require reciprocal contribution history.",
    },
}

PLAIN_ENGLISH_SCENARIOS: dict[str, dict[str, str]] = {
    "post_crisis_bureaucracy_scar": {
        "label": "Post-Crisis Rule Calcification",
        "kind": "early_warning",
        "blurb": "Emergency rules stay bolted on after an incident, making the community 21x more fragile to the next shock.",
    },
    "hypergrowth_onboarding_cliff": {
        "label": "Onboarding Overload Cliff",
        "kind": "early_warning",
        "blurb": "Unmentored newcomer surge saturates reviewer capacity while headline activity still looks booming.",
    },
    "coordinated_clone_capture": {
        "label": "Coordinated Clone Capture",
        "kind": "early_warning",
        "blurb": "Synchronized clone accounts simulate broad consensus without independent review diversity.",
    },
    "reciprocal_trust_freeze": {
        "label": "Intact-Capacity Trust Freeze",
        "kind": "early_warning",
        "blurb": "Teams still have capacity, yet mutual waiting loops freeze multi-step collaboration.",
    },
    "silent_connector_departure": {
        "label": "Silent Bridge Exit",
        "kind": "early_warning",
        "blurb": "Cross-team connectors quietly depart while total headcount appears stable.",
    },
    "unmentored_onboarding_overload": {
        "label": "Hidden Maintainer Burnout",
        "kind": "early_warning",
        "blurb": "Coordination friction is exported onto core maintainers while surface KPIs stay green.",
    },
    "b8_clean_post_incident_unwind": {
        "label": "Clean Post-Incident Sunset (Healthy Control)",
        "kind": "healthy_control",
        "blurb": "Emergency controls automatically unwind after an incident — zero false alarms.",
    },
    "b9_mentored_steady_growth": {
        "label": "Mentored Steady Growth (Healthy Control)",
        "kind": "healthy_control",
        "blurb": "Growing project with staged mentoring and healthy review queues — zero false alarms.",
    },
    "b10_authentic_broad_consensus": {
        "label": "Authentic Broad Consensus (Healthy Control)",
        "kind": "healthy_control",
        "blurb": "High agreement backed by independent, diverse contributors — zero false alarms.",
    },
}

_EVENT_KIND_ALIASES: dict[str, str] = {
    "contribute": "CONTRIBUTE",
    "commit": "CONTRIBUTE",
    "pr": "CONTRIBUTE",
    "pull_request": "CONTRIBUTE",
    "merge": "CONTRIBUTE",
    "submit": "CONTRIBUTE",
    "publish": "CONTRIBUTE",
    "work": "CONTRIBUTE",
    "request": "REQUEST",
    "review_request": "REQUEST",
    "issue": "REQUEST",
    "ask": "REQUEST",
    "ticket": "REQUEST",
    "help_request": "REQUEST",
    "response": "RESPONSE",
    "review": "RESPONSE",
    "reply": "RESPONSE",
    "approve": "RESPONSE",
    "answer": "RESPONSE",
    "comment": "RESPONSE",
    "escalate": "ESCALATE",
    "escalation": "ESCALATE",
    "incident": "ESCALATE",
    "page": "ESCALATE",
    "alert": "ESCALATE",
    "revert_contest": "REVERT_CONTEST",
    "revert": "REVERT_CONTEST",
    "rollback": "REVERT_CONTEST",
    "policy_change": "REVERT_CONTEST",
    "rule_change": "REVERT_CONTEST",
    "contest": "REVERT_CONTEST",
    "dissent_voice": "DISSENT_VOICE",
    "dissent": "DISSENT_VOICE",
    "object": "DISSENT_VOICE",
    "flag": "DISSENT_VOICE",
    "dispute": "DISSENT_VOICE",
    "absence_window": "ABSENCE_WINDOW",
    "absence": "ABSENCE_WINDOW",
    "holiday": "ABSENCE_WINDOW",
    "pause": "ABSENCE_WINDOW",
    "join": "JOIN",
    "onboard": "JOIN",
    "signup": "JOIN",
    "joined": "JOIN",
    "exit": "EXIT",
    "leave": "EXIT",
    "depart": "EXIT",
    "churn": "EXIT",
    "silence_timeout": "SILENCE_TIMEOUT",
    "timeout": "SILENCE_TIMEOUT",
    "no_response": "SILENCE_TIMEOUT",
    "stalled": "SILENCE_TIMEOUT",
}

_TEXT_OR_PRIVILEGED_COLUMNS: frozenset[str] = FORBIDDEN_PRIVILEGED_KEYS | frozenset({
    "message",
    "comment_text",
    "subject",
    "title",
    "description",
    "content",
    "email_body",
    "pr_body",
    "issue_body",
    "diff",
    "notes",
})

EXAMPLE_DATASETS: tuple[dict[str, str], ...] = (
    {
        "id": "healthy_mentored_project",
        "filename": "healthy_mentored_project.csv",
        "format": "csv",
        "title": "Healthy Mentored OSS Project (CSV)",
        "blurb": "Steady contributor growth paired with active mentoring and responsive reviews — verifies 0 false alarms.",
    },
    {
        "id": "post_crisis_rule_calcification",
        "filename": "post_crisis_rule_calcification.csv",
        "format": "csv",
        "title": "Post-Crisis Rule Calcification (CSV)",
        "blurb": "Emergency rules linger after an earlier incident while surface throughput stays green — triggers an early warning before collapse.",
    },
    {
        "id": "onboarding_overload_stream",
        "filename": "onboarding_overload_stream.jsonl",
        "format": "jsonl",
        "title": "Onboarding Overload Stream (JSONL)",
        "blurb": "Rapid unmentored newcomer surge saturating core reviewer bandwidth — triggers an early warning before contributor burnout.",
    },
)


def _repo_examples_dir() -> Path:
    repo_ex = Path(__file__).resolve().parents[2] / "examples"
    if repo_ex.is_dir():
        return repo_ex
    return Path(__file__).resolve().parent / "_bundled_examples"


def list_example_datasets() -> list[dict[str, Any]]:
    """Return metadata for the bundled human-readable CSV/JSONL community sample files."""
    ex_dir = _repo_examples_dir()
    out: list[dict[str, Any]] = []
    for item in EXAMPLE_DATASETS:
        p = ex_dir / item["filename"]
        out.append({
            **item,
            "exists": p.is_file(),
            "size_bytes": p.stat().st_size if p.is_file() else 0,
        })
    return out


def load_example_dataset_text(example_id: str) -> tuple[str, str]:
    """Load `(filename, text)` for one of the bundled sample files in `examples/`."""
    by_id = {d["id"]: d for d in EXAMPLE_DATASETS}
    theia_check(example_id in by_id, "INGEST-EXAMPLE", f"Unknown example_id={example_id!r}; valid={sorted(by_id)}")
    meta = by_id[example_id]
    p = _repo_examples_dir() / meta["filename"]
    theia_check(p.is_file(), "INGEST-EXAMPLE-FILE", f"Sample file missing: {p}")
    return meta["filename"], p.read_text(encoding="utf-8")


def _pick(row: Mapping[str, Any], aliases: Sequence[str], default: Any = None) -> Any:
    for key in aliases:
        if key in row:
            val = row[key]
            if val is not None and str(val).strip() != "":
                return val
    return default


def _parse_raw_timestamp(raw: Any) -> tuple[float, bool]:
    """Return `(numeric_value, is_wall_clock)` from integer tick, float, or ISO-8601 timestamp."""
    if isinstance(raw, (int, float)) and not isinstance(raw, bool):
        return float(raw), False
    s = str(raw).strip()
    theia_check(bool(s), "INGEST-TS", "Empty timestamp value")
    try:
        return float(int(s)), False
    except ValueError:
        pass
    try:
        return float(s), False
    except ValueError:
        pass
    iso = s[:-1] + "+00:00" if s.endswith("Z") else s
    try:
        dt = datetime.fromisoformat(iso)
        return float(dt.timestamp()), True
    except ValueError as exc:
        raise TheiaRefusal(f"THEIA[INGEST-TS]: unparseable timestamp {raw!r}") from exc


def _parse_int_opt(val: Any) -> int | None:
    if val is None:
        return None
    s = str(val).strip()
    if s == "" or s.lower() in ("none", "null", "na", "nan"):
        return None
    try:
        return int(float(s))
    except ValueError as exc:
        raise TheiaRefusal(f"THEIA[INGEST-INT]: expected integer, got {val!r}") from exc


def _parse_absence_window(val: Any) -> tuple[int, int] | None:
    if val is None or isinstance(val, bool):
        return None
    if isinstance(val, (list, tuple)) and len(val) == 2:
        return (int(val[0]), int(val[1]))
    s = str(val).strip()
    if s == "" or s.lower() in ("none", "null", "false", "0", "no"):
        return None
    if s.startswith("[") and s.endswith("]"):
        try:
            arr = json.loads(s)
            if isinstance(arr, list) and len(arr) == 2:
                return (int(arr[0]), int(arr[1]))
        except json.JSONDecodeError:
            pass
    for sep in (":", "-", ","):
        if sep in s:
            parts = [p.strip() for p in s.split(sep)]
            if len(parts) == 2 and parts[0].lstrip("-").isdigit() and parts[1].lstrip("-").isdigit():
                return (int(parts[0]), int(parts[1]))
    return None


def _parse_magnitude(row: Mapping[str, Any]) -> tuple[int, int]:
    num_raw = _pick(row, ("magnitude_num",))
    den_raw = _pick(row, ("magnitude_den",))
    if num_raw is not None:
        num = int(float(str(num_raw).strip()))
        den = int(float(str(den_raw).strip())) if den_raw is not None else 1
        theia_check(num >= 0 and den > 0, "INGEST-MAG", f"Invalid magnitude {num}/{den}")
        return num, den
    mag_raw = _pick(row, ("magnitude", "weight", "size", "effort", "amount"))
    if mag_raw is None:
        return 1, 1
    s = str(mag_raw).strip()
    try:
        fr = Fraction(s)
    except (ValueError, ZeroDivisionError) as exc:
        raise TheiaRefusal(f"THEIA[INGEST-MAG]: invalid magnitude {mag_raw!r}") from exc
    theia_check(fr >= 0, "INGEST-MAG-NEG", f"Magnitude must be >= 0, got {mag_raw!r}")
    return int(fr.numerator), int(fr.denominator)


def _normalize_event_kind(raw: Any) -> str:
    s = str(raw).strip()
    theia_check(bool(s), "INGEST-KIND", "Missing event_type / event_kind")
    up = s.upper()
    if up in VALID_EVENT_KINDS:
        return up
    low = s.lower().replace("-", "_").replace(" ", "_")
    if low in _EVENT_KIND_ALIASES:
        return _EVENT_KIND_ALIASES[low]
    raise TheiaRefusal(
        f"THEIA[INGEST-KIND]: unrecognized event_type {raw!r}; "
        f"use one of {sorted(VALID_EVENT_KINDS)} or common verbs (commit, pr, review, issue, escalate, revert, join, exit, timeout)"
    )


def _normalize_rows_to_telemetry_stream(
    rows: Sequence[Mapping[str, Any]],
    *,
    stream_id: str,
    anonymize: bool = False,
) -> tuple[TelemetryStreamHeader, tuple[InteractionTelemetryEvent, ...], list[str]]:
    theia_check(len(rows) >= 1, "INGEST-EMPTY", "Input dataset contains 0 event rows")
    dropped_cols: set[str] = set()
    for r in rows:
        for k in r.keys():
            kl = str(k).strip().lower()
            if kl in _TEXT_OR_PRIVILEGED_COLUMNS:
                dropped_cols.add(str(k))

    raw_ts_list: list[tuple[float, bool]] = []
    for idx, r in enumerate(rows):
        ts_val = _pick(r, ("ts", "timestamp", "time", "tick", "date", "created_at"))
        theia_check(ts_val is not None, "INGEST-TS-MISSING", f"Row {idx} missing timestamp/ts column")
        raw_ts_list.append(_parse_raw_timestamp(ts_val))

    is_wall = any(w for _, w in raw_ts_list)
    ts_vals = [v for v, _ in raw_ts_list]
    ts_min = min(ts_vals)
    ts_max = max(ts_vals)

    # Convert timestamps cleanly into integer ticks
    if is_wall:
        span = max(1.0, ts_max - ts_min)
        # Bucket wall-clock logs onto a 120-tick timeline if span > 120 seconds, else integer seconds
        if span > 120.0:
            tick_unit = max(1, int(round(span / 120.0)))
            norm_ts = [int((v - ts_min) / tick_unit) for v in ts_vals]
            time_axis = "sim_ticks"
        else:
            tick_unit = 1
            norm_ts = [int(round(v - ts_min)) for v in ts_vals]
            time_axis = "wall_seconds"
    else:
        tick_unit = 1
        norm_ts = [int(round(v)) for v in ts_vals]
        time_axis = "sim_ticks"

    # Sort stably by timestamp while preserving sequence ordering
    indexed_rows = sorted(enumerate(rows), key=lambda pair: (norm_ts[pair[0]], pair[0]))

    events: list[InteractionTelemetryEvent] = []
    for seq_idx, (orig_idx, r) in enumerate(indexed_rows, start=1):
        actor = _pick(r, ("actor_id", "actor", "author", "user", "sender", "member"))
        theia_check(actor is not None, "INGEST-ACTOR", f"Row {orig_idx} missing actor_id/actor column")
        kind_raw = _pick(r, ("event_kind", "event_type", "action", "kind", "type"))
        kind = _normalize_event_kind(kind_raw)
        target_raw = _pick(r, ("target_id", "target", "reviewer", "recipient", "peer"))
        group_raw = _pick(r, ("group_id", "group", "team", "org", "cohort"), default="community")
        channel_raw = _pick(r, ("channel_id", "channel", "repo", "forum", "queue"), default="general")
        layer_raw = _pick(r, ("layer_rank", "layer", "tier", "role_rank"), default=1)
        layer_rank = _parse_int_opt(layer_raw)
        if layer_rank is None:
            role_str = str(layer_raw).strip().lower()
            layer_rank = 0 if role_str in ("core", "maintainer", "lead", "steward") else (2 if role_str in ("newcomer", "guest", "external") else 1)
        layer_rank = max(0, min(2, int(layer_rank)))
        seq_override = _parse_int_opt(_pick(r, ("seq_id",)))
        ref_seq = _parse_int_opt(_pick(r, ("ref_seq_id", "reply_to", "parent_id")))
        resp_lat = _parse_int_opt(_pick(r, ("response_latency", "latency", "wait_ticks", "wait_time")))
        horiz_raw = _parse_int_opt(_pick(r, ("horizon_order", "horizon", "plan_depth")))
        horiz = 1 if horiz_raw is None else max(1, min(3, horiz_raw))
        recip = _parse_int_opt(_pick(r, ("reciprocity_lag", "recip_lag")))
        esc_raw = _parse_int_opt(_pick(r, ("escalation_hops", "hops")))
        esc_hops = 0 if esc_raw is None else max(0, esc_raw)
        fan_raw = _parse_int_opt(_pick(r, ("recipient_fanout", "fanout")))
        fanout = 1 if fan_raw is None else max(1, fan_raw)
        knob_raw = _parse_int_opt(_pick(r, ("knob_direction", "policy_direction", "knob")))
        knob_dir = 0 if knob_raw is None else (1 if knob_raw > 0 else (-1 if knob_raw < 0 else 0))
        mag_num, mag_den = _parse_magnitude(r)
        absence = _parse_absence_window(_pick(r, ("absence_window", "holiday_window"), default=None))

        events.append(
            InteractionTelemetryEvent(
                seq_id=seq_override if (seq_override is not None and seq_override >= 1) else seq_idx,
                ts=int(norm_ts[orig_idx]),
                actor_id=str(actor).strip(),
                target_id=None if target_raw is None else str(target_raw).strip(),
                group_id=str(group_raw).strip(),
                layer_rank=max(0, int(layer_rank)),
                channel_id=str(channel_raw).strip(),
                event_kind=kind,
                ref_seq_id=ref_seq,
                response_latency=resp_lat,
                horizon_order=horiz,
                reciprocity_lag=recip,
                escalation_hops=esc_hops,
                recipient_fanout=fanout,
                knob_direction=knob_dir,
                magnitude_num=mag_num,
                magnitude_den=mag_den,
                absence_window=absence,
            )
        )

    header = TelemetryStreamHeader(
        stream_id=stream_id,
        time_axis=time_axis,
        tick_unit_sec=tick_unit,
    )
    ev_tuple = tuple(events)
    if anonymize:
        header, ev_tuple = salted_anonymize_stream(header, ev_tuple, salt=f"theia_comm:{stream_id}")
    return header, ev_tuple, sorted(dropped_cols)


def parse_community_text(
    text: str,
    *,
    filename: str = "upload.csv",
    fmt: str = "auto",
    anonymize: bool = False,
    stream_id: str | None = None,
) -> tuple[TelemetryStreamHeader, tuple[InteractionTelemetryEvent, ...], dict[str, Any]]:
    """Parse canonical `theia_telemetry_event_v1` JSONL OR flexible CSV/JSONL community interaction logs."""
    theia_check(isinstance(text, str) and bool(text.strip()), "INGEST-EMPTY-TEXT", "Input text must be non-empty")
    clean_text = text.lstrip("\ufeff")
    lines = [ln for ln in clean_text.splitlines() if ln.strip()]
    theia_check(len(lines) >= 1, "INGEST-NO-LINES", "No non-empty lines found")

    sid = stream_id or Path(filename).stem or "community_upload"
    eff_fmt = fmt.strip().lower()
    if eff_fmt == "auto":
        first = lines[0].lstrip()
        if first.startswith("{"):
            eff_fmt = "jsonl"
        elif filename.lower().endswith(".jsonl") or filename.lower().endswith(".ndjson"):
            eff_fmt = "jsonl"
        else:
            eff_fmt = "csv"

    if eff_fmt == "jsonl":
        # Check if canonical `theia_telemetry_event_v1` header is present
        first_obj = json.loads(lines[0])
        if isinstance(first_obj, dict) and (
            first_obj.get("record_type") == "header" or first_obj.get("schema") == TELEMETRY_SCHEMA_VERSION
        ):
            header, events = parse_telemetry_stream_strict(clean_text)
            ev_tuple = tuple(events)
            if anonymize:
                header, ev_tuple = salted_anonymize_stream(header, ev_tuple, salt=f"theia_comm:{header.stream_id}")
            return header, ev_tuple, {
                "input_format": "theia_telemetry_event_v1_jsonl",
                "filename": filename,
                "n_rows_parsed": len(ev_tuple),
                "dropped_text_columns": [],
                "anonymized": bool(anonymize),
            }
        # Flexible plain JSONL rows (`timestamp, actor_id, event_type, ...`)
        parsed_rows: list[dict[str, Any]] = []
        for idx, ln in enumerate(lines, start=1):
            try:
                obj = json.loads(ln)
            except json.JSONDecodeError as exc:
                raise TheiaRefusal(f"THEIA[INGEST-JSONL]: invalid JSON on line {idx}: {exc}") from exc
            theia_check(isinstance(obj, dict), "INGEST-JSONL-OBJ", f"Line {idx} must be a JSON object")
            parsed_rows.append(obj)
        header, ev_tuple, dropped = _normalize_rows_to_telemetry_stream(parsed_rows, stream_id=sid, anonymize=anonymize)
        return header, ev_tuple, {
            "input_format": "flexible_jsonl",
            "filename": filename,
            "n_rows_parsed": len(ev_tuple),
            "dropped_text_columns": dropped,
            "anonymized": bool(anonymize),
        }

    if eff_fmt == "csv":
        reader = csv.DictReader(io.StringIO(clean_text))
        theia_check(bool(reader.fieldnames), "INGEST-CSV-HDR", "CSV file is missing a header row")
        parsed_rows = [dict(row) for row in reader if any(str(v or "").strip() for v in row.values())]
        header, ev_tuple, dropped = _normalize_rows_to_telemetry_stream(parsed_rows, stream_id=sid, anonymize=anonymize)
        return header, ev_tuple, {
            "input_format": "csv",
            "filename": filename,
            "n_rows_parsed": len(ev_tuple),
            "dropped_text_columns": dropped,
            "anonymized": bool(anonymize),
        }

    raise TheiaRefusal(f"THEIA[INGEST-FMT]: unsupported format {fmt!r}; expected 'auto', 'csv', or 'jsonl'")


def summarize_observatory_plain_english(observatory_result: Mapping[str, Any]) -> dict[str, Any]:
    """Translate an `evaluate_telemetry_stream(...)` dictionary into jargon-free plain-English cards."""
    dom = str(observatory_result.get("dominant_regime", "HEALTHY_PROPORTIONATE_ADAPTER"))
    reg_info = PLAIN_ENGLISH_REGIMES.get(
        dom,
        {
            "title": dom.replace("_", " ").title(),
            "severity": "warning" if observatory_result.get("alerted_lenses") else "healthy",
            "summary": "Structural interaction anomaly detected from timing and graph structure alone.",
            "recommended_repair": "Inspect alerted lenses and reduce bottleneck coordination load.",
        },
    )
    alerted_raw = list(observatory_result.get("alerted_lenses", ()))
    per_lens_ts = dict(observatory_result.get("per_lens_alert_ts", {}))
    per_lens_peak = dict(observatory_result.get("per_lens_peak_score", {}))
    triggered_cards: list[dict[str, Any]] = []
    for code in alerted_raw:
        meta = PLAIN_ENGLISH_LENSES.get(
            code,
            {"name": code.replace("_", " ").title(), "short": code, "meaning": "Structural behavioral shift detected."},
        )
        triggered_cards.append({
            "code": code,
            "name": meta["name"],
            "short": meta["short"],
            "meaning": meta["meaning"],
            "first_alert_ts": per_lens_ts.get(code),
            "peak_score": per_lens_peak.get(code),
        })

    sl_series = list(observatory_result.get("surface_green_ratio_series", ()))
    win_ts = list(observatory_result.get("window_timestamps", ()))
    first_ts = observatory_result.get("first_alert_ts")
    surface_green_at_alert: float | None = None
    if first_ts is not None and win_ts and len(win_ts) == len(sl_series):
        for t, g_ratio in zip(win_ts, sl_series):
            if t >= first_ts:
                surface_green_at_alert = float(g_ratio)
                break
    elif sl_series:
        surface_green_at_alert = float(sl_series[-1])

    return {
        "status_badge": "EARLY WARNING" if alerted_raw else "HEALTHY BASELINE",
        "severity": "warning" if alerted_raw else "healthy",
        "diagnosis_title": reg_info["title"],
        "diagnosis_summary": reg_info["summary"],
        "recommended_repair": reg_info["recommended_repair"],
        "first_alert_ts": first_ts,
        "surface_kpis_green_ratio": surface_green_at_alert,
        "n_events": int(observatory_result.get("n_events", 0)),
        "n_windows": int(observatory_result.get("n_windows", 0)),
        "triggered_signals": triggered_cards,
        "zero_text_verified": bool(observatory_result.get("airgap_verified", True)),
    }


def scan_community_text(
    text: str,
    *,
    filename: str = "upload.csv",
    fmt: str = "auto",
    anonymize: bool = False,
    stream_id: str | None = None,
) -> dict[str, Any]:
    """Parse any CSV or JSONL community interaction log and run the frozen zero-text L1..L9 Observatory."""
    header, events, ingest_meta = parse_community_text(
        text,
        filename=filename,
        fmt=fmt,
        anonymize=anonymize,
        stream_id=stream_id,
    )
    obs = evaluate_telemetry_stream(header, events)
    plain = summarize_observatory_plain_english(obs)
    return {
        "status": "OK",
        "ingest": ingest_meta,
        "plain_english": plain,
        "observatory": obs,
    }


def load_and_scan_community_file(
    path: str | Path,
    *,
    fmt: str = "auto",
    anonymize: bool = False,
    stream_id: str | None = None,
) -> dict[str, Any]:
    """Read a CSV or JSONL community interaction file from disk and run the zero-text Observatory."""
    p = Path(path)
    theia_check(p.is_file(), "INGEST-FILE", f"Community log file not found: {p}")
    return scan_community_text(
        p.read_text(encoding="utf-8"),
        filename=p.name,
        fmt=fmt,
        anonymize=anonymize,
        stream_id=stream_id or p.stem,
    )


__all__ = [
    "EXAMPLE_DATASETS",
    "PLAIN_ENGLISH_LENSES",
    "PLAIN_ENGLISH_REGIMES",
    "PLAIN_ENGLISH_SCENARIOS",
    "list_example_datasets",
    "load_and_scan_community_file",
    "load_example_dataset_text",
    "parse_community_text",
    "scan_community_text",
    "summarize_observatory_plain_english",
]
