"""theia_communities.adapters._common -- Shared air-gap stream builder & timestamp helpers."""
from __future__ import annotations

from collections import Counter, defaultdict
from dataclasses import dataclass
from datetime import datetime, timezone
from fractions import Fraction
import re
from typing import Any, Iterable, Mapping, Sequence

from theia_dynamics.core.schema import TheiaRefusal, theia_check
from ..schema import (
    InteractionTelemetryEvent,
    OBSERVABLE_EVENT_FIELDS,
    TELEMETRY_SCHEMA_VERSION,
    TelemetryStreamHeader,
    serialize_telemetry_stream_jsonl,
)

TELEMETRY_ADAPTERS_VERSION: str = "theia_veil_adapters_v1_1"

DAY: int = 86_400
WEEK: int = 7 * DAY

# Pre-registered structural constants (frozen before any real-data evaluation; documented in the report).
GITHUB_SILENCE_TIMEOUT_SEC: int = 30 * DAY
EMAIL_REPLY_WINDOW_SEC: int = 7 * DAY
EMAIL_SILENCE_TIMEOUT_SEC: int = 14 * DAY
EMAIL_BROADCAST_FANOUT: int = 4
EMAIL_MAX_FANOUT: int = 100
ABSENCE_GAP_SEC: int = 21 * DAY
EXIT_GAP_SEC: int = 120 * DAY
LIFECYCLE_MIN_EVENTS: int = 20
CGA_VOLLEY_SEC: int = 3_600
HTG_MAX_PERIOD: int = 8

ENRON_WINDOW: tuple[int, int] = (
    int(datetime(1999, 1, 1, tzinfo=timezone.utc).timestamp()),
    int(datetime(2002, 1, 1, tzinfo=timezone.utc).timestamp()),
)

_BOT_RE = re.compile(r"(\[bot\]$)|((^|[-_])bot$)", re.IGNORECASE)
_ASFI_BOT_RE = re.compile(
    r"(jira|git|hudson|jenkins|buildbot|continuum|noreply|gerrit|travis|codecov|sonar|dependabot)",
    re.IGNORECASE,
)

_GH_TIER: dict[str, int] = {
    "OWNER": 2,
    "MEMBER": 2,
    "COLLABORATOR": 1,
    "CONTRIBUTOR": 1,
}

# Fields every adapter emits from a real record (anything else must be declared per adapter).
_CORE_FIELDS: frozenset[str] = frozenset({
    "seq_id", "ts", "actor_id", "target_id", "channel_id", "event_kind", "ref_seq_id",
    "horizon_order", "magnitude_num", "magnitude_den",
})


def _observed(*extra: str, drop: Iterable[str] = ()) -> tuple[str, ...]:
    obs = set(_CORE_FIELDS) | set(extra)
    obs -= set(drop)
    unknown = obs - OBSERVABLE_EVENT_FIELDS
    theia_check(not unknown, "TELEMETRY-ADAPT-OBS", f"Unknown observed fields {sorted(unknown)}")
    return tuple(sorted(obs))


def _utc_ts(y: int, m: int, d: int) -> int:
    return int(datetime(y, m, d, tzinfo=timezone.utc).timestamp())


def _holiday_windows(start_ts: int, end_ts: int) -> tuple[tuple[int, int], ...]:
    """Strictly exogenous public-calendar off-period: Dec 24 00:00 UTC -> Jan 2 00:00 UTC of every covered year."""
    if end_ts < start_ts:
        return ()
    y0 = datetime.fromtimestamp(start_ts, tz=timezone.utc).year - 1
    y1 = datetime.fromtimestamp(end_ts, tz=timezone.utc).year
    out = []
    for y in range(y0, y1 + 1):
        lo, hi = _utc_ts(y, 12, 24), _utc_ts(y + 1, 1, 2)
        if hi >= start_ts and lo <= end_ts:
            out.append((lo, hi))
    return tuple(out)


def _iso_to_ts(s: str | None) -> int | None:
    if not s:
        return None
    return int(datetime.strptime(s, "%Y-%m-%dT%H:%M:%SZ").replace(tzinfo=timezone.utc).timestamp())


# ---------------------------------------------------------------------------------------------------------------------
# Deterministic event builder (stable global ordering, key -> seq_id resolution, dyadic reciprocity tracking)
# ---------------------------------------------------------------------------------------------------------------------


class _EventBuilder:
    """Accumulates structural rows, then emits a strictly ordered `InteractionTelemetryEvent` tuple."""

    def __init__(self) -> None:
        self._rows: list[dict[str, Any]] = []
        self._last_dir: dict[tuple[str, str], int] = {}

    def reciprocity(self, actor: str, target: str | None, ts: int) -> int | None:
        """Return lag since `target -> actor` last directed action (order-2 reciprocity), then record `actor -> target`."""
        if target is None or target == actor:
            return None
        back = self._last_dir.get((target, actor))
        self._last_dir[(actor, target)] = ts
        if back is None or back > ts:
            return None
        return ts - back

    def add(
        self,
        ts: int,
        actor: str,
        group: str,
        channel: str,
        kind: str,
        *,
        target: str | None = None,
        layer: int = 0,
        ref: int | None = None,
        latency: int | None = None,
        horizon: int = 1,
        reclag: int | None = None,
        hops: int = 0,
        fanout: int = 1,
        knob: int = 0,
        mag: Fraction = Fraction(1, 1),
        absence: tuple[int, int] | None = None,
    ) -> int:
        key = len(self._rows)
        self._rows.append({
            "ts": int(ts), "actor": str(actor), "group": str(group), "channel": str(channel), "kind": kind,
            "target": None if target is None else str(target), "layer": int(layer), "ref": ref,
            "latency": None if latency is None else max(0, int(latency)), "horizon": int(horizon),
            "reclag": None if reclag is None else max(0, int(reclag)), "hops": int(hops), "fanout": int(fanout),
            "knob": int(knob), "mag": Fraction(mag), "absence": absence,
        })
        return key

    def __len__(self) -> int:
        return len(self._rows)

    def build(self) -> tuple[InteractionTelemetryEvent, ...]:
        order = sorted(range(len(self._rows)), key=lambda k: (self._rows[k]["ts"], k))
        seq_of: dict[int, int] = {k: i for i, k in enumerate(order)}
        out: list[InteractionTelemetryEvent] = []
        for i, k in enumerate(order):
            r = self._rows[k]
            ref = r["ref"]
            ref_seq = seq_of.get(ref) if ref is not None else None
            if ref_seq is not None and ref_seq >= i:
                ref_seq = None
            m: Fraction = r["mag"]
            out.append(InteractionTelemetryEvent(
                seq_id=i, ts=r["ts"], actor_id=r["actor"], target_id=r["target"], group_id=r["group"],
                layer_rank=r["layer"], channel_id=r["channel"], event_kind=r["kind"], ref_seq_id=ref_seq,
                response_latency=r["latency"], horizon_order=r["horizon"], reciprocity_lag=r["reclag"],
                escalation_hops=r["hops"], recipient_fanout=r["fanout"], knob_direction=r["knob"],
                magnitude_num=m.numerator, magnitude_den=m.denominator, absence_window=r["absence"],
            ))
        return tuple(out)


def _add_lifecycle(
    b: _EventBuilder,
    activity: Mapping[str, Sequence[tuple[int, int, str]]],
    *,
    end_ts: int,
    join: bool = True,
    absence: bool = True,
    exit_: bool = True,
    min_events: int = LIFECYCLE_MIN_EVENTS,
    absence_gap: int = ABSENCE_GAP_SEC,
    exit_gap: int = EXIT_GAP_SEC,
    tiered: bool = False,
) -> None:
    """JOIN at first activity; causal ABSENCE_WINDOW at return after a `> absence_gap` hiatus; EXIT after `exit_gap`
    of silence (emitted only if the exit time lies inside the record horizon). Absence/exit only for actors with
    `>= min_events` actions and, when the source publishes tiers (`tiered=True`), public tier `>= 1`."""
    for actor in sorted(activity):
        acts = sorted(activity[actor])
        if not acts:
            continue
        t0, l0, g0 = acts[0]
        if join:
            b.add(t0, actor, g0, f"life:{actor}", "JOIN", layer=l0, horizon=1)
        top = max(a[1] for a in acts)
        if len(acts) < min_events or (tiered and top < 1):
            continue
        if absence:
            for (ta, la, ga), (tb, lb, gb) in zip(acts, acts[1:]):
                if tb - ta > absence_gap:
                    b.add(tb, actor, gb, f"life:{actor}", "ABSENCE_WINDOW", layer=lb, absence=(ta, tb))
        if exit_:
            tl, ll, gl = acts[-1]
            if tl + exit_gap <= end_ts:
                b.add(tl + exit_gap, actor, gl, f"life:{actor}", "EXIT", layer=ll)


def _parse_flexible_date_ts(s: str | None) -> int | None:
    if not s:
        return None
    st = s.strip()
    if not st or not st[0].isdigit() or st in ("NA", "U", "Unknown", "NOT_REPORTED"):
        return None
    norm = st.replace("/", "-")
    if len(norm) == 10 and norm[4] == "-" and norm[7] == "-":
        try:
            return _iso_to_ts(norm + "T00:00:00Z")
        except ValueError:
            return None
    iso_cand = norm.replace(" ", "T")
    if iso_cand.endswith("Z"):
        iso_cand = iso_cand[:-1] + "+00:00"
    elif "+" not in iso_cand[10:] and "-" not in iso_cand[11:]:
        iso_cand = iso_cand + "+00:00"
    try:
        return int(datetime.fromisoformat(iso_cand).timestamp())
    except ValueError:
        try:
            return _iso_to_ts(norm[:10] + "T00:00:00Z")
        except ValueError:
            return None


@dataclass(frozen=True)
class AdaptedStream:
    """A label-free Interaction Telemetry stream emitted by an adapter, plus adapter-side ingestion counters."""

    header: TelemetryStreamHeader
    events: tuple[InteractionTelemetryEvent, ...]
    stats: Mapping[str, int]

    def to_jsonl(self) -> str:
        return serialize_telemetry_stream_jsonl(self.header, self.events)


def _finish(stream_id: str, b: _EventBuilder, observed: tuple[str, ...], *, time_axis: str = "wall_seconds",
            tick_unit_sec: int = 1, calendar: int | None = WEEK, holidays: bool = True,
            stats: Mapping[str, int] | None = None) -> AdaptedStream:
    events = b.build()
    lo = events[0].ts if events else 0
    hi = events[-1].ts if events else 0
    header = TelemetryStreamHeader(
        stream_id=stream_id,
        time_axis=time_axis,
        tick_unit_sec=tick_unit_sec,
        calendar_period_ticks=calendar,
        public_holiday_windows=_holiday_windows(lo, hi) if (holidays and time_axis == "wall_seconds") else (),
        observed_fields=observed,
    )
    st = dict(stats or {})
    st["events"] = len(events)
    return AdaptedStream(header=header, events=events, stats=st)
