"""theia_communities.schema -- Canonical Content-Free Interaction Telemetry Event Contract (`theia_telemetry_event_v1`).

Standalone pure-stdlib contract: pure Python stdlib only,
`-O`-safe (`0` bare `assert`s; uses `theia_check` / `TheiaRefusal`).

Enforces the mechanical air-gap between internal generative dynamics (or external ground-truth
rupture manifests) and the non-invasive Interaction Telemetry Observatory (`theia_communities.observatory`):
  1. Closed 17-field structural event row (`InteractionTelemetryEvent`) with exact rational magnitudes
     (`magnitude_num / magnitude_den`), zero hidden coordinates, zero internal push-pull friction power, and
     zero NLP/sentiment fields.
  2. Strict key-whitelist parser (`parse_telemetry_stream_strict`) that raises `TheiaRefusal` on any
     unknown or privileged hidden-state / ground-truth key.
  3. Salted SHA-256 actor/group/channel pseudonymizer (`salted_anonymize_stream`) ensuring
     exact `S_N` relabeling invariance.
  4. Cryptographic code-and-threshold freeze receipt (`TelemetryFrozenReceipt`) computed BEFORE
     evaluating any real-world public longitudinal dataset.
"""
from __future__ import annotations

from dataclasses import dataclass
from fractions import Fraction
import hashlib
import json
from pathlib import Path
from typing import Any, Iterable, Mapping, Sequence

from theia_dynamics.core.schema import TheiaRefusal, theia_check

TELEMETRY_SCHEMA_VERSION: str = "theia_telemetry_event_v1"

VALID_TIME_AXES: frozenset[str] = frozenset({
    "sim_ticks",
    "wall_seconds",
    "discrete_round",
})

VALID_EVENT_KINDS: frozenset[str] = frozenset({
    "CONTRIBUTE",
    "REQUEST",
    "RESPONSE",
    "ESCALATE",
    "REVERT_CONTEST",
    "DISSENT_VOICE",
    "ABSENCE_WINDOW",
    "JOIN",
    "EXIT",
    "SILENCE_TIMEOUT",
})

TYPED_SILENCE_CLASSES: tuple[str, ...] = (
    "SYNCHRONIZED_REST",
    "CAPACITY_CONGESTION",
    "SELECTIVE_SEVERANCE",
    "TERMINAL_EXIT",
)

OBSERVABLE_EVENT_FIELDS: frozenset[str] = frozenset({
    "seq_id",
    "ts",
    "actor_id",
    "target_id",
    "group_id",
    "layer_rank",
    "channel_id",
    "event_kind",
    "ref_seq_id",
    "response_latency",
    "horizon_order",
    "reciprocity_lag",
    "escalation_hops",
    "recipient_fanout",
    "knob_direction",
    "magnitude_num",
    "magnitude_den",
    "absence_window",
})

ALLOWED_HEADER_FIELDS: frozenset[str] = frozenset({
    "record_type",
    "schema",
    "stream_id",
    "time_axis",
    "tick_unit_sec",
    "calendar_period_ticks",
    "public_holiday_windows",
    "observed_fields",
    "surface_metric_names",
})

ALLOWED_EVENT_RECORD_FIELDS: frozenset[str] = OBSERVABLE_EVENT_FIELDS | frozenset({"record_type"})

FORBIDDEN_PRIVILEGED_KEYS: frozenset[str] = frozenset({
    "z",
    "z_vec",
    "z_latch",
    "u",
    "u_vec",
    "friction_burn",
    "kirchhoff_watts",
    "d_load",
    "headroom_6_11",
    "weights",
    "incoming",
    "csr",
    "t_rupture",
    "ruptured",
    "is_ruptured",
    "ground_truth",
    "label",
    "target_label",
    "sentiment",
    "text",
    "raw_text",
    "body",
})


@dataclass(frozen=True)
class TelemetryStreamHeader:
    """Metadata header for a `theia_telemetry_event_v1` behavioral interaction stream."""

    stream_id: str
    time_axis: str = "sim_ticks"
    tick_unit_sec: int = 1
    calendar_period_ticks: int | None = None
    public_holiday_windows: tuple[tuple[int, int], ...] = ()
    observed_fields: tuple[str, ...] = tuple(sorted(OBSERVABLE_EVENT_FIELDS))
    surface_metric_names: tuple[str, ...] = (
        "SURF1_THROUGHPUT",
        "SURF2_GROSS_VOLUME",
        "SURF3_CALM_EFFICIENCY_PER_HEAD",
        "SURF4_SURFACE_HARMONY",
        "SURF5_NET_POLICY_STABILITY",
        "SURF6_ACTIVE_HEADCOUNT",
    )
    schema: str = TELEMETRY_SCHEMA_VERSION

    def __post_init__(self) -> None:
        theia_check(
            self.schema == TELEMETRY_SCHEMA_VERSION,
            "TELEMETRY-HDR-SCHEMA",
            f"Unsupported telemetry schema {self.schema!r} (expected {TELEMETRY_SCHEMA_VERSION!r})",
        )
        theia_check(
            bool(self.stream_id),
            "TELEMETRY-HDR-ID",
            "stream_id must be non-empty",
        )
        theia_check(
            self.time_axis in VALID_TIME_AXES,
            "TELEMETRY-HDR-AXIS",
            f"Invalid time_axis {self.time_axis!r}; allowed={sorted(VALID_TIME_AXES)}",
        )
        theia_check(
            int(self.tick_unit_sec) >= 0,
            "TELEMETRY-HDR-TICK",
            f"tick_unit_sec must be >= 0, got {self.tick_unit_sec}",
        )
        if self.time_axis != "discrete_round":
            theia_check(
                int(self.tick_unit_sec) >= 1,
                "TELEMETRY-HDR-TICK-POS",
                f"tick_unit_sec must be >= 1 for {self.time_axis!r}",
            )
        if self.calendar_period_ticks is not None:
            theia_check(
                int(self.calendar_period_ticks) >= 1,
                "TELEMETRY-HDR-CAL",
                f"calendar_period_ticks must be >= 1, got {self.calendar_period_ticks}",
            )
        for lo, hi in self.public_holiday_windows:
            theia_check(
                int(lo) <= int(hi),
                "TELEMETRY-HDR-HOLIDAY",
                f"Invalid holiday window ({lo}, {hi})",
            )
        unknown_obs = set(self.observed_fields) - OBSERVABLE_EVENT_FIELDS
        theia_check(
            not unknown_obs,
            "TELEMETRY-HDR-OBS-UNKNOWN",
            f"Unknown observed_fields in header: {sorted(unknown_obs)}",
        )

    def to_dict(self) -> dict[str, Any]:
        return {
            "record_type": "header",
            "schema": self.schema,
            "stream_id": self.stream_id,
            "time_axis": self.time_axis,
            "tick_unit_sec": int(self.tick_unit_sec),
            "calendar_period_ticks": (
                int(self.calendar_period_ticks)
                if self.calendar_period_ticks is not None
                else None
            ),
            "public_holiday_windows": [[int(a), int(b)] for a, b in self.public_holiday_windows],
            "observed_fields": list(self.observed_fields),
            "surface_metric_names": list(self.surface_metric_names),
        }


@dataclass(frozen=True)
class InteractionTelemetryEvent:
    """Single air-gapped 17-field observable micro-interaction event (`theia_telemetry_event_v1`)."""

    seq_id: int
    ts: int
    actor_id: str
    target_id: str | None
    group_id: str
    layer_rank: int
    channel_id: str
    event_kind: str
    ref_seq_id: int | None = None
    response_latency: int | None = None
    horizon_order: int = 1
    reciprocity_lag: int | None = None
    escalation_hops: int = 0
    recipient_fanout: int = 1
    knob_direction: int = 0
    magnitude_num: int = 1
    magnitude_den: int = 1
    absence_window: tuple[int, int] | None = None

    def __post_init__(self) -> None:
        theia_check(int(self.seq_id) >= 0, "TELEMETRY-EV-SEQ", f"seq_id must be >= 0, got {self.seq_id}")
        theia_check(bool(self.actor_id), "TELEMETRY-EV-ACTOR", "actor_id must be non-empty")
        theia_check(bool(self.group_id), "TELEMETRY-EV-GROUP", "group_id must be non-empty")
        theia_check(bool(self.channel_id), "TELEMETRY-EV-CHAN", "channel_id must be non-empty")
        theia_check(
            int(self.layer_rank) in (0, 1, 2),
            "TELEMETRY-EV-LAYER",
            f"layer_rank must be in {{0, 1, 2}}, got {self.layer_rank}",
        )
        theia_check(
            self.event_kind in VALID_EVENT_KINDS,
            "TELEMETRY-EV-KIND",
            f"Invalid event_kind {self.event_kind!r}; allowed={sorted(VALID_EVENT_KINDS)}",
        )
        if self.response_latency is not None:
            theia_check(
                int(self.response_latency) >= 0,
                "TELEMETRY-EV-LAT",
                f"response_latency must be >= 0, got {self.response_latency}",
            )
        theia_check(
            int(self.horizon_order) in (1, 2, 3),
            "TELEMETRY-EV-HORIZON",
            f"horizon_order must be in {{1, 2, 3}}, got {self.horizon_order}",
        )
        if self.reciprocity_lag is not None:
            theia_check(
                int(self.reciprocity_lag) >= 0,
                "TELEMETRY-EV-RECLAG",
                f"reciprocity_lag must be >= 0, got {self.reciprocity_lag}",
            )
        theia_check(
            int(self.escalation_hops) >= 0,
            "TELEMETRY-EV-HOPS",
            f"escalation_hops must be >= 0, got {self.escalation_hops}",
        )
        theia_check(
            int(self.recipient_fanout) >= 1,
            "TELEMETRY-EV-FANOUT",
            f"recipient_fanout must be >= 1, got {self.recipient_fanout}",
        )
        theia_check(
            int(self.knob_direction) in (-1, 0, 1),
            "TELEMETRY-EV-KNOB",
            f"knob_direction must be in {{-1, 0, +1}}, got {self.knob_direction}",
        )
        theia_check(
            int(self.magnitude_num) >= 0 and int(self.magnitude_den) >= 1,
            "TELEMETRY-EV-MAG",
            f"Invalid rational magnitude {self.magnitude_num}/{self.magnitude_den}",
        )
        if self.absence_window is not None:
            a0, a1 = self.absence_window
            theia_check(
                int(a0) <= int(a1),
                "TELEMETRY-EV-ABSENCE",
                f"Invalid absence_window ({a0}, {a1})",
            )

    @property
    def magnitude_exact(self) -> Fraction:
        return Fraction(int(self.magnitude_num), int(self.magnitude_den))

    def to_dict(self) -> dict[str, Any]:
        return {
            "record_type": "event",
            "seq_id": int(self.seq_id),
            "ts": int(self.ts),
            "actor_id": str(self.actor_id),
            "target_id": str(self.target_id) if self.target_id is not None else None,
            "group_id": str(self.group_id),
            "layer_rank": int(self.layer_rank),
            "channel_id": str(self.channel_id),
            "event_kind": str(self.event_kind),
            "ref_seq_id": int(self.ref_seq_id) if self.ref_seq_id is not None else None,
            "response_latency": (
                int(self.response_latency) if self.response_latency is not None else None
            ),
            "horizon_order": int(self.horizon_order),
            "reciprocity_lag": (
                int(self.reciprocity_lag) if self.reciprocity_lag is not None else None
            ),
            "escalation_hops": int(self.escalation_hops),
            "recipient_fanout": int(self.recipient_fanout),
            "knob_direction": int(self.knob_direction),
            "magnitude_num": int(self.magnitude_num),
            "magnitude_den": int(self.magnitude_den),
            "absence_window": (
                [int(self.absence_window[0]), int(self.absence_window[1])]
                if self.absence_window is not None
                else None
            ),
        }


def _check_no_leaked_keys(
    raw: Mapping[str, Any],
    allowed: frozenset[str],
    context: str,
) -> None:
    keys = set(str(k) for k in raw.keys())
    leaked_priv = keys & FORBIDDEN_PRIVILEGED_KEYS
    if leaked_priv:
        raise TheiaRefusal(
            f"[TELEMETRY-LEAK-KEY] Privileged hidden/label key(s) {sorted(leaked_priv)} prohibited across Interaction Telemetry in {context}"
        )
    unknown = keys - allowed
    if unknown:
        raise TheiaRefusal(
            f"[TELEMETRY-LEAK-KEY] Unknown non-whitelisted key(s) {sorted(unknown)} prohibited across Interaction Telemetry in {context}"
        )


def parse_telemetry_header_dict(raw: Mapping[str, Any]) -> TelemetryStreamHeader:
    """Strictly validate and parse a `TelemetryStreamHeader` mapping (refusing any leaked keys)."""
    theia_check(isinstance(raw, Mapping), "TELEMETRY-HDR-TYPE", "Header record must be a dict/mapping")
    _check_no_leaked_keys(raw, ALLOWED_HEADER_FIELDS, "header")
    holidays_raw = raw.get("public_holiday_windows", ()) or ()
    holidays = tuple((int(pair[0]), int(pair[1])) for pair in holidays_raw)
    obs_raw = raw.get("observed_fields")
    obs = (
        tuple(str(x) for x in obs_raw)
        if obs_raw is not None
        else tuple(sorted(OBSERVABLE_EVENT_FIELDS))
    )
    kpis_raw = raw.get("surface_metric_names")
    kpis = (
        tuple(str(x) for x in kpis_raw)
        if kpis_raw is not None
        else TelemetryStreamHeader.surface_metric_names
    )
    cal = raw.get("calendar_period_ticks")
    return TelemetryStreamHeader(
        stream_id=str(raw["stream_id"]),
        time_axis=str(raw.get("time_axis", "sim_ticks")),
        tick_unit_sec=int(raw.get("tick_unit_sec", 1)),
        calendar_period_ticks=int(cal) if cal is not None else None,
        public_holiday_windows=holidays,
        observed_fields=obs,
        surface_metric_names=kpis,
        schema=str(raw.get("schema", TELEMETRY_SCHEMA_VERSION)),
    )


def parse_telemetry_event_dict(raw: Mapping[str, Any]) -> InteractionTelemetryEvent:
    """Strictly validate and parse a `InteractionTelemetryEvent` mapping (refusing any leaked keys)."""
    theia_check(isinstance(raw, Mapping), "TELEMETRY-EV-TYPE", "Event record must be a dict/mapping")
    _check_no_leaked_keys(raw, ALLOWED_EVENT_RECORD_FIELDS, "event")
    abs_raw = raw.get("absence_window")
    abs_win: tuple[int, int] | None = None
    if abs_raw is not None:
        theia_check(
            isinstance(abs_raw, (list, tuple)) and len(abs_raw) == 2,
            "TELEMETRY-EV-ABS-FMT",
            f"absence_window must be a 2-element list/tuple, got {abs_raw!r}",
        )
        abs_win = (int(abs_raw[0]), int(abs_raw[1]))
    tgt = raw.get("target_id")
    ref_id = raw.get("ref_seq_id")
    lat = raw.get("response_latency")
    rec_lag = raw.get("reciprocity_lag")
    return InteractionTelemetryEvent(
        seq_id=int(raw["seq_id"]),
        ts=int(raw["ts"]),
        actor_id=str(raw["actor_id"]),
        target_id=str(tgt) if tgt is not None else None,
        group_id=str(raw["group_id"]),
        layer_rank=int(raw.get("layer_rank", 0)),
        channel_id=str(raw["channel_id"]),
        event_kind=str(raw["event_kind"]),
        ref_seq_id=int(ref_id) if ref_id is not None else None,
        response_latency=int(lat) if lat is not None else None,
        horizon_order=int(raw.get("horizon_order", 1)),
        reciprocity_lag=int(rec_lag) if rec_lag is not None else None,
        escalation_hops=int(raw.get("escalation_hops", 0)),
        recipient_fanout=int(raw.get("recipient_fanout", 1)),
        knob_direction=int(raw.get("knob_direction", 0)),
        magnitude_num=int(raw.get("magnitude_num", 1)),
        magnitude_den=int(raw.get("magnitude_den", 1)),
        absence_window=abs_win,
    )


def serialize_telemetry_stream_jsonl(
    header: TelemetryStreamHeader,
    events: Sequence[InteractionTelemetryEvent],
) -> str:
    """Serialize `(header, events)` across the Interaction Telemetry air-gap to deterministic JSONL."""
    lines: list[str] = [json.dumps(header.to_dict(), sort_keys=True, separators=(",", ":"))]
    prev_ts: int | None = None
    prev_seq: int | None = None
    for ev in events:
        if prev_ts is not None:
            theia_check(
                ev.ts >= prev_ts,
                "TELEMETRY-ORDER-TS",
                f"Events must be non-decreasing in ts ({ev.ts} < {prev_ts})",
            )
        if prev_seq is not None:
            theia_check(
                ev.seq_id > prev_seq,
                "TELEMETRY-ORDER-SEQ",
                f"Events must have strictly increasing seq_id ({ev.seq_id} <= {prev_seq})",
            )
        prev_ts = ev.ts
        prev_seq = ev.seq_id
        lines.append(json.dumps(ev.to_dict(), sort_keys=True, separators=(",", ":")))
    return "\n".join(lines) + "\n"


def parse_telemetry_stream_strict(
    jsonl_or_records: str | Iterable[Mapping[str, Any]],
) -> tuple[TelemetryStreamHeader, tuple[InteractionTelemetryEvent, ...]]:
    """Fail-closed parser enforcing `theia_telemetry_event_v1` key whitelist and ordering."""
    raw_records: list[Mapping[str, Any]] = []
    if isinstance(jsonl_or_records, str):
        for ln_no, line in enumerate(jsonl_or_records.splitlines(), start=1):
            s = line.strip()
            if not s:
                continue
            try:
                obj = json.loads(s)
            except json.JSONDecodeError as exc:
                raise TheiaRefusal(f"[TELEMETRY-JSON-ERR] Invalid JSON on line {ln_no}: {exc}") from exc
            theia_check(
                isinstance(obj, Mapping),
                "TELEMETRY-REC-OBJ",
                f"Line {ln_no} must be a JSON object",
            )
            raw_records.append(obj)
    else:
        for obj in jsonl_or_records:
            theia_check(isinstance(obj, Mapping), "TELEMETRY-REC-OBJ", "Record must be a mapping")
            raw_records.append(obj)

    theia_check(len(raw_records) >= 1, "TELEMETRY-EMPTY", "telemetry stream must contain at least a header record")
    first = raw_records[0]
    theia_check(
        first.get("record_type", "header") == "header" and "stream_id" in first,
        "TELEMETRY-NO-HEADER",
        "First record in telemetry stream must be TelemetryStreamHeader",
    )
    header = parse_telemetry_header_dict(first)
    events: list[InteractionTelemetryEvent] = []
    prev_ts: int | None = None
    prev_seq: int | None = None
    for idx, rec in enumerate(raw_records[1:], start=1):
        theia_check(
            rec.get("record_type", "event") == "event",
            "TELEMETRY-DUP-HEADER",
            f"Unexpected record_type {rec.get('record_type')!r} at event index {idx}",
        )
        ev = parse_telemetry_event_dict(rec)
        if prev_ts is not None:
            theia_check(
                ev.ts >= prev_ts,
                "TELEMETRY-ORDER-TS",
                f"Out-of-order ts at event index {idx}: {ev.ts} < {prev_ts}",
            )
        if prev_seq is not None:
            theia_check(
                ev.seq_id > prev_seq,
                "TELEMETRY-ORDER-SEQ",
                f"Non-increasing seq_id at event index {idx}: {ev.seq_id} <= {prev_seq}",
            )
        prev_ts = ev.ts
        prev_seq = ev.seq_id
        events.append(ev)
    return header, tuple(events)


def _salted_token(prefix: str, salt: str, raw_id: str) -> str:
    digest = hashlib.sha256(f"{salt}:{prefix}:{raw_id}".encode("utf-8")).hexdigest()[:16]
    return f"{prefix}_{digest}"


def salted_anonymize_stream(
    header: TelemetryStreamHeader,
    events: Sequence[InteractionTelemetryEvent],
    *,
    salt: str = "theia_veil_v1",
) -> tuple[TelemetryStreamHeader, tuple[InteractionTelemetryEvent, ...]]:
    """Return a copy of `(header, events)` with all actor, group, and channel IDs pseudonymized."""
    anon_events: list[InteractionTelemetryEvent] = []
    for ev in events:
        anon_events.append(
            InteractionTelemetryEvent(
                seq_id=ev.seq_id,
                ts=ev.ts,
                actor_id=_salted_token("act", salt, ev.actor_id),
                target_id=(
                    _salted_token("act", salt, ev.target_id)
                    if ev.target_id is not None
                    else None
                ),
                group_id=_salted_token("grp", salt, ev.group_id),
                layer_rank=ev.layer_rank,
                channel_id=_salted_token("chn", salt, ev.channel_id),
                event_kind=ev.event_kind,
                ref_seq_id=ev.ref_seq_id,
                response_latency=ev.response_latency,
                horizon_order=ev.horizon_order,
                reciprocity_lag=ev.reciprocity_lag,
                escalation_hops=ev.escalation_hops,
                recipient_fanout=ev.recipient_fanout,
                knob_direction=ev.knob_direction,
                magnitude_num=ev.magnitude_num,
                magnitude_den=ev.magnitude_den,
                absence_window=ev.absence_window,
            )
        )
    return header, tuple(anon_events)


@dataclass(frozen=True)
class TelemetryFrozenReceipt:
    """Pre-registration cryptographic lock of `theia_communities.observatory`, `theia_communities.schema`, and frozen thresholds."""

    schema: str
    telemetry_schema_sha256: str
    community_observatory_sha256: str
    thresholds_canonical_json: str
    thresholds_sha256: str
    combined_lock_sha256: str
    synthetic_core_ruptures_passed: int
    benign_b1_b6_false_alarms: int

    def to_dict(self) -> dict[str, Any]:
        return {
            "schema": self.schema,
            "telemetry_schema_sha256": self.telemetry_schema_sha256,
            "community_observatory_sha256": self.community_observatory_sha256,
            "thresholds": json.loads(self.thresholds_canonical_json),
            "thresholds_sha256": self.thresholds_sha256,
            "combined_lock_sha256": self.combined_lock_sha256,
            "synthetic_core_ruptures_passed": int(self.synthetic_core_ruptures_passed),
            "benign_b1_b6_false_alarms": int(self.benign_b1_b6_false_alarms),
        }


def build_telemetry_frozen_receipt(
    *,
    observatory_file: str | Path,
    frozen_thresholds: Mapping[str, Any],
    synthetic_core_ruptures_passed: int,
    benign_b1_b6_false_alarms: int,
) -> TelemetryFrozenReceipt:
    """Compute deterministic SHA-256 pre-registration receipt over code + thresholds."""
    schema_bytes = Path(__file__).read_bytes().replace(b"\r\n", b"\n")
    obs_bytes = Path(observatory_file).read_bytes().replace(b"\r\n", b"\n")
    schema_sha = hashlib.sha256(schema_bytes).hexdigest()
    obs_sha = hashlib.sha256(obs_bytes).hexdigest()
    thresh_json = json.dumps(dict(frozen_thresholds), sort_keys=True, separators=(",", ":"))
    thresh_sha = hashlib.sha256(thresh_json.encode("utf-8")).hexdigest()
    combined = hashlib.sha256(
        f"{TELEMETRY_SCHEMA_VERSION}:{schema_sha}:{obs_sha}:{thresh_sha}".encode("utf-8")
    ).hexdigest()
    return TelemetryFrozenReceipt(
        schema=TELEMETRY_SCHEMA_VERSION,
        telemetry_schema_sha256=schema_sha,
        community_observatory_sha256=obs_sha,
        thresholds_canonical_json=thresh_json,
        thresholds_sha256=thresh_sha,
        combined_lock_sha256=combined,
        synthetic_core_ruptures_passed=int(synthetic_core_ruptures_passed),
        benign_b1_b6_false_alarms=int(benign_b1_b6_false_alarms),
    )


@dataclass(frozen=True)
class ObservatoryReleaseReceipt:
    """Clean v1 standalone cryptographic lock over `theia_communities` engine modules & thresholds."""

    release_schema: str
    package_version: str
    schema_sha256: str
    observatory_sha256: str
    migration_and_repair_sha256: str
    default_thresholds_sha256: str
    micro_thresholds_sha256: str
    combined_release_sha256: str

    def to_dict(self) -> dict[str, Any]:
        return {
            "release_schema": self.release_schema,
            "package_version": self.package_version,
            "schema_sha256": self.schema_sha256,
            "observatory_sha256": self.observatory_sha256,
            "migration_and_repair_sha256": self.migration_and_repair_sha256,
            "default_thresholds_sha256": self.default_thresholds_sha256,
            "micro_thresholds_sha256": self.micro_thresholds_sha256,
            "combined_release_sha256": self.combined_release_sha256,
        }


def _sha256_lf(path: str | Path) -> str:
    return hashlib.sha256(Path(path).read_bytes().replace(b"\r\n", b"\n")).hexdigest()


def build_observatory_release_receipt(
    *,
    observatory_file: str | Path,
    migration_and_repair_file: str | Path,
    default_thresholds: Mapping[str, Any],
    micro_thresholds: Mapping[str, Any],
    package_version: str = "1.0.0",
) -> ObservatoryReleaseReceipt:
    """Compute deterministic v1 release SHA-256 lock across consolidated `theia_communities` modules."""
    schema_sha = _sha256_lf(Path(__file__))
    obs_sha = _sha256_lf(observatory_file)
    mig_sha = _sha256_lf(migration_and_repair_file)
    def_json = json.dumps(dict(default_thresholds), sort_keys=True, separators=(",", ":"))
    mic_json = json.dumps(dict(micro_thresholds), sort_keys=True, separators=(",", ":"))
    def_sha = hashlib.sha256(def_json.encode("utf-8")).hexdigest()
    mic_sha = hashlib.sha256(mic_json.encode("utf-8")).hexdigest()
    combined = hashlib.sha256(
        f"theia_communities_release_v1:{package_version}:{schema_sha}:{obs_sha}:{mig_sha}:{def_sha}:{mic_sha}".encode("utf-8")
    ).hexdigest()
    return ObservatoryReleaseReceipt(
        release_schema="theia_communities_release_v1",
        package_version=package_version,
        schema_sha256=schema_sha,
        observatory_sha256=obs_sha,
        migration_and_repair_sha256=mig_sha,
        default_thresholds_sha256=def_sha,
        micro_thresholds_sha256=mic_sha,
        combined_release_sha256=combined,
    )
