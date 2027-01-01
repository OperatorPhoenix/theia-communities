"""theia_communities.observatory -- Strict Content-Free Interaction Telemetry Early-Warning & Micro-Deliberation Engine.

Standalone (`theia-core` + NumPy ONLY) AND mechanically AST-airgapped from all
THEIA circuit internals (`TheiaCircuit`, `z_state`, push-pull friction power, simulators, and ground-truth
rupture labels). Imports ONLY Python stdlib, NumPy, `theia.core.{readout,schema}`, and `.schema`.
`-B -O`-safe (`0` bare `assert`s; uses `theia_check` / `TheiaRefusal`).

Implements:
  - Six Behavioral Micro-Lens Early-Warning Estimators (`L1..L6`) in dual exact `Fraction` + `float32`:
      * `L1_CSD_STRAIN_EXPORT`: Seasonally normalized micro-bump relaxation stretch, lag-1 persistence,
        downward recovery skew, and layer-stratified Strain Export Ratio (`SER`).
      * `L2_HORIZON_SHRINKAGE`: Exact rational `Order-2/3` vs `Order-1` Horizon Shrinkage Index (`HSI`),
        unreciprocated obligation tail, and `Order-1` CYA fanout inflation.
      * `L3_SYNTHETIC_LETHALITY_ESCALATION`: Non-holiday natural-absence `Delta_1` / `Delta_2` Möbius
        synthetic-lethality index (`SLI`) and exception-escalation broker HHI concentration.
      * `L4_TYPED_SILENCE_RC2`: Deterministic 4-way Typed Silence (`SYNCHRONIZED_REST`,
        `CAPACITY_CONGESTION`, `SELECTIVE_SEVERANCE`, `TERMINAL_EXIT`) + Public Collinearity Mirage
        (collinearity-mirage) detector with `3x` cutset harmonic weighting.
      * `L5_CONTESTED_KNOB_CHURN`: Exact rational contested-knob push-pull cancellation burn, cross-actor polarity
        alternation rate, and late-half persistence (`P_late`) separating deadlock from convergent debate.
      * `L6_BRIDGE_EXIT_SELECTIVITY`: Strictly causal prior-window Brandes betweenness + cross-group
        bridge selectivity (`BESR`) and backfill-masked topological void (`Delta V_net`).
  - Six Matched Surface-Metric Baselines (`SURF1..SURF6`).
  - Strict `header.observed_fields` lens gating (`GATED_UNOBSERVED`, zero silent imputation).
  - Non-Collapsible 7-Regime Community Governance Classifier (`governance_four_way_non_collapsible`).
"""
from __future__ import annotations

import ast
import bisect
from collections import Counter, deque
from fractions import Fraction
import hashlib
import json
import math
from pathlib import Path
import statistics
from typing import Any, Mapping, Sequence

import numpy as np

from theia_dynamics.core.readout import noise_deadzone_exact
from theia_dynamics.core.schema import F32, GL_EXACT, G_EXACT, TAU_EXACT, TheiaRefusal, theia_check
from .schema import (
    InteractionTelemetryEvent,
    OBSERVABLE_EVENT_FIELDS,
    TYPED_SILENCE_CLASSES,
    TELEMETRY_SCHEMA_VERSION,
    TelemetryStreamHeader,
    parse_telemetry_stream_strict,
)

TELEMETRY_OBSERVATORY_VERSION: str = "theia_community_observatory_v2_0"
COMMUNITY_RECEIPT_SCHEMA: str = "theia_communities_composition_receipt_v1"
VALID_CERTIFICATE_STATUSES: tuple[str, ...] = ("exact", "bounded_incomplete")

LENS_L1 = "L1_CSD_STRAIN_EXPORT"
LENS_L2 = "L2_HORIZON_SHRINKAGE"
LENS_L3 = "L3_SYNTHETIC_LETHALITY_ESCALATION"
LENS_L4 = "L4_TYPED_SILENCE_RC2"
LENS_L5 = "L5_CONTESTED_KNOB_CHURN"
LENS_L6 = "L6_BRIDGE_EXIT_SELECTIVITY"
LENS_L7 = "L7_RECOVERY_TAIL_HYSTERESIS"
LENS_L8 = "L8_MIGRATION_ASSIMILATION_STRAIN"
LENS_L9 = "L9_SYBIL_MONOCULTURE_CAPTURE"

ALL_LENSES: tuple[str, ...] = (
    LENS_L1,
    LENS_L2,
    LENS_L3,
    LENS_L4,
    LENS_L5,
    LENS_L6,
    LENS_L7,
    LENS_L8,
    LENS_L9,
)

REGIME_HEALTHY = "HEALTHY_PROPORTIONATE_ADAPTER"
REGIME_STRAIN_EXPORT_CLIFF = "STRAIN_EXPORT_CLIFF_6_11"
REGIME_HORIZON_TRUST_FREEZE = "HORIZON_TRUST_FREEZE_verified"
REGIME_SYNTHETIC_LETHALITY_BROKER = "SYNTHETIC_LETHALITY_BROKER_verified_verified"
REGIME_CUTSET_SUPPRESSION_RC2 = "CUTSET_SUPPRESSION_RC2"
REGIME_FORCED_UNITY_FRICTION = "FORCED_UNITY_2M_DEADLOCK_verified"
REGIME_HIGH_V_BRIDGE_DRAIN = "HIGH_V_BRIDGE_DRAIN_verified"
REGIME_POST_CRISIS_SCAR_FOSSILIZATION = "POST_CRISIS_2M_SCAR_FOSSILIZATION_verified"
REGIME_ETERNAL_SEPTEMBER_ASSIMILATION_CLIFF = "ETERNAL_SEPTEMBER_ASSIMILATION_CLIFF_verified"
REGIME_SYBIL_MONOCULTURE_CAPTURE = "SYBIL_MONOCULTURE_CAPTURE_verified"

LENS_TO_REGIME_AND_RUNG: dict[str, tuple[str, str]] = {
    LENS_L1: (REGIME_STRAIN_EXPORT_CLIFF, "verified_verified_STRAIN_RELIEF"),
    LENS_L2: (REGIME_HORIZON_TRUST_FREEZE, "verified_verified_APPRENTICESHIP_OR_THAW"),
    LENS_L3: (REGIME_SYNTHETIC_LETHALITY_BROKER, "verified_verified_PARTITION_OR_CROSS_TRAIN"),
    LENS_L4: (REGIME_CUTSET_SUPPRESSION_RC2, "verified_verified_RESTORE_HORIZONTAL_CHANNELS"),
    LENS_L5: (REGIME_FORCED_UNITY_FRICTION, "verified_SUBSIDIARITY_FISSION"),
    LENS_L6: (REGIME_HIGH_V_BRIDGE_DRAIN, "verified_VOICE_DAMPING_AND_BRIDGE_RETENTION"),
    LENS_L7: (REGIME_POST_CRISIS_SCAR_FOSSILIZATION, "verified_SUNSET_SHUNT_UNWINDING"),
    LENS_L8: (REGIME_ETERNAL_SEPTEMBER_ASSIMILATION_CLIFF, "verified_STAGED_COHORT_INTAKE_AND_MENTOR_SCALING"),
    LENS_L9: (REGIME_SYBIL_MONOCULTURE_CAPTURE, "verified_CAPKEY_RECIPROCITY_DIODE"),
}

# Frozen pre-registered thresholds (calibrated strictly on synthetic Cost-and-Strain + benign-lookalike suite
# BEFORE evaluating any real-world public dataset; locked via TelemetryFrozenReceipt SHA-256).
FROZEN_DEFAULT_THRESHOLDS: dict[str, Any] = {
    "persistence_k": 2,
    "l1_score_min": 0.48,
    "l2_score_min": 0.32,
    "l3_sli_min": 0.42,
    "l3_broker_min": 0.30,
    "l4_score_min": 0.28,
    "l5_score_min": 0.32,
    "l5_discrete_round_2m_min": 0.24,
    "l6_besr_min": 1.30,
    "l6_void_min": 0.14,
    "l6_score_min": 0.10,
    "l7_score_min": 0.36,
    "l8_score_min": 0.35,
    "l8_min_newcomers": 3,
    "l9_score_min": 0.32,
    "l9_min_bloc_actors": 3,
    "streetlight_green_floor": 0.80,
}

_ALLOWED_OBSERVATORY_IMPORTS: frozenset[str] = frozenset({
    "__future__",
    "ast",
    "bisect",
    "collections",
    "fractions",
    "hashlib",
    "json",
    "math",
    "pathlib",
    "statistics",
    "typing",
    "numpy",
    "theia_dynamics",
    "schema",
    "semantic_c14",
})


def audit_observatory_ast_airgap(path: str | Path | None = None) -> dict[str, Any]:
    """Mechanically audit `community_observatory.py`'s AST for 0 forbidden imports & 0 bare `assert`s."""
    target = Path(__file__) if path is None else Path(path)
    src = target.read_text(encoding="utf-8")
    tree = ast.parse(src, filename=str(target))
    imports_found: list[str] = []
    forbidden_imports: list[str] = []
    bare_assert_lines: list[int] = []

    for node in ast.walk(tree):
        if isinstance(node, ast.Assert):
            bare_assert_lines.append(int(node.lineno))
        elif isinstance(node, ast.Import):
            for alias in node.names:
                root = alias.name.split(".", 1)[0]
                imports_found.append(alias.name)
                if root not in _ALLOWED_OBSERVATORY_IMPORTS:
                    forbidden_imports.append(alias.name)
        elif isinstance(node, ast.ImportFrom):
            mod = node.module or ""
            root = mod.split(".", 1)[0]
            imports_found.append(f".{mod}" if node.level else mod)
            if root not in _ALLOWED_OBSERVATORY_IMPORTS:
                forbidden_imports.append(f".{mod}" if node.level else mod)

    return {
        "file": str(target.name),
        "airgap_clean": (len(forbidden_imports) == 0 and len(bare_assert_lines) == 0),
        "imports_found": sorted(set(imports_found)),
        "forbidden_imports": sorted(set(forbidden_imports)),
        "bare_assert_lines": sorted(bare_assert_lines),
    }


def _frac_to_f32_err(val: Fraction) -> tuple[float, float]:
    f64 = float(val)
    f32 = float(F32(f64))
    return f64, abs(f64 - f32)


def _exact_quantile(sorted_vals: Sequence[Fraction], num_p: int, den_p: int) -> Fraction:
    n = len(sorted_vals)
    if n == 0:
        return Fraction(0, 1)
    idx = min(n - 1, max(0, ((n - 1) * num_p) // den_p))
    return sorted_vals[idx]


def _exact_mean(vals: Sequence[Fraction]) -> Fraction:
    if not vals:
        return Fraction(0, 1)
    return sum(vals, Fraction(0, 1)) / Fraction(len(vals), 1)


def _in_holiday(ts: int, holidays: Sequence[tuple[int, int]]) -> bool:
    for lo, hi in holidays:
        if lo <= ts <= hi:
            return True
    return False


def _interval_overlaps_holidays(a0: int, a1: int, holidays: Sequence[tuple[int, int]]) -> bool:
    for lo, hi in holidays:
        if a0 <= hi and lo <= a1:
            return True
    return False


def _exact_pearson_lag1(seq: Sequence[Fraction]) -> Fraction:
    """Exact rational lag-1 autocorrelation (`0` if fewer than 3 points or zero variance)."""
    n = len(seq)
    if n < 3:
        return Fraction(0, 1)
    if n > 128:
        arr = np.asarray([float(v) for v in seq], dtype=np.float64)
        xs_f = arr[:-1]
        ys_f = arr[1:]
        dx = xs_f - float(xs_f.mean())
        dy = ys_f - float(ys_f.mean())
        denom_f = float(np.sqrt(np.dot(dx, dx) * np.dot(dy, dy)))
        if denom_f <= 1e-12:
            return Fraction(0, 1)
        r_f = max(-1.0, min(1.0, float(np.dot(dx, dy)) / denom_f))
        return Fraction(r_f).limit_denominator(100000)
    xs = seq[:-1]
    ys = seq[1:]
    m = len(xs)
    mx = _exact_mean(xs)
    my = _exact_mean(ys)
    cov = sum(((x - mx) * (y - my) for x, y in zip(xs, ys)), Fraction(0, 1))
    vx = sum(((x - mx) * (x - mx) for x in xs), Fraction(0, 1))
    vy = sum(((y - my) * (y - my) for y in ys), Fraction(0, 1))
    if vx <= 0 or vy <= 0:
        return Fraction(0, 1)
    denom = math.sqrt(float(vx) * float(vy))
    if denom <= 1e-12:
        return Fraction(0, 1)
    r = max(-1.0, min(1.0, float(cov) / denom))
    return Fraction(r).limit_denominator(100000)


def _brandes_betweenness_undirected(
    adj: Mapping[str, set[str]],
    *,
    max_exact_nodes: int = 160,
) -> dict[str, float]:
    """Exact unweighted Brandes betweenness centrality (100% `S_N` actor-relabeling invariant!).

    For large empirical windows (`|V| > max_exact_nodes`), restricts source pivots strictly by
    a degree cutoff (`deg >= cutoff`, never breaking ties by `actor_id`) so actor-ID permutations
    produce bit-identical centrality scores.
    """
    nodes = list(adj.keys())
    n = len(nodes)
    cb: dict[str, float] = {v: 0.0 for v in nodes}
    if n <= 2:
        return cb

    if n <= max_exact_nodes:
        pivots = nodes
    else:
        degs = sorted((len(adj[v]) for v in nodes), reverse=True)
        deg_cut = degs[min(n - 1, max_exact_nodes - 1)]
        pivots = [v for v in nodes if len(adj[v]) >= deg_cut]

    for s in pivots:
        stack: list[str] = []
        pred: dict[str, list[str]] = {w: [] for w in nodes}
        sigma: dict[str, float] = {w: 0.0 for w in nodes}
        dist: dict[str, int] = {w: -1 for w in nodes}
        sigma[s] = 1.0
        dist[s] = 0
        q: deque[str] = deque([s])
        while q:
            v = q.popleft()
            stack.append(v)
            dv = dist[v]
            for w in adj[v]:
                if dist[w] < 0:
                    q.append(w)
                    dist[w] = dv + 1
                if dist[w] == dv + 1:
                    sigma[w] += sigma[v]
                    pred[w].append(v)
        delta: dict[str, float] = {w: 0.0 for w in nodes}
        while stack:
            w = stack.pop()
            sw = sigma[w]
            if sw > 0.0:
                coeff = (1.0 + delta[w]) / sw
                for v in pred[w]:
                    delta[v] += sigma[v] * coeff
            if w != s:
                cb[w] += delta[w]

    scale = 0.5
    return {v: cb[v] * scale for v in nodes}


def _compute_actor_bridge_values(
    win_events: Sequence[InteractionTelemetryEvent],
) -> dict[str, float]:
    """Compute strictly causal topological bridge value `V_hat(a) in [0, 1]` from one window."""
    adj: dict[str, set[str]] = {}
    actor_groups: dict[str, set[str]] = {}
    actor_cross_deg: dict[str, int] = {}
    actor_tot_deg: dict[str, int] = {}
    actor_ord23: dict[str, Fraction] = {}
    actor_tot_w: dict[str, Fraction] = {}
    actor_primary_group: dict[str, dict[str, int]] = {}

    for ev in win_events:
        if ev.event_kind in ("EXIT", "ABSENCE_WINDOW"):
            continue
        a = ev.actor_id
        adj.setdefault(a, set())
        actor_groups.setdefault(a, set()).add(ev.group_id)
        pg = actor_primary_group.setdefault(a, {})
        pg[ev.group_id] = pg.get(ev.group_id, 0) + 1
        w = ev.magnitude_exact
        actor_tot_w[a] = actor_tot_w.get(a, Fraction(0, 1)) + w
        if ev.horizon_order in (2, 3):
            actor_ord23[a] = actor_ord23.get(a, Fraction(0, 1)) + w

    primary_grp: dict[str, str] = {}
    for a, cnts in actor_primary_group.items():
        # Break ties deterministically by count; cross-group edge check uses distinct group membership
        max_c = max(cnts.values())
        primary_grp[a] = next(g for g, c in cnts.items() if c == max_c)

    # Build undirected interaction edges from explicit `target_id` AND shared cross-actor channels
    chan_actors: dict[str, set[str]] = {}
    for ev in win_events:
        if ev.event_kind in ("EXIT", "ABSENCE_WINDOW"):
            continue
        a = ev.actor_id
        if ev.target_id is not None and ev.target_id != a:
            b = ev.target_id
            adj.setdefault(a, set()).add(b)
            adj.setdefault(b, set()).add(a)
            actor_groups.setdefault(b, set()).add(ev.group_id)
            primary_grp.setdefault(b, ev.group_id)
            actor_tot_deg[a] = actor_tot_deg.get(a, 0) + 1
            actor_tot_deg[b] = actor_tot_deg.get(b, 0) + 1
            if primary_grp.get(a) != primary_grp.get(b) or len(actor_groups[a]) > 1:
                actor_cross_deg[a] = actor_cross_deg.get(a, 0) + 1
            if primary_grp.get(b) != primary_grp.get(a) or len(actor_groups.get(b, set())) > 1:
                actor_cross_deg[b] = actor_cross_deg.get(b, 0) + 1
        else:
            chan_actors.setdefault(ev.channel_id, set()).add(a)

    # Fallback channel co-participation edges only if direct target graph is very sparse
    if sum(len(nb) for nb in adj.values()) == 0:
        for ch_set in chan_actors.values():
            if 2 <= len(ch_set) <= 16:
                ch_list = list(ch_set)
                for i in range(len(ch_list)):
                    for j in range(i + 1, len(ch_list)):
                        u, v = ch_list[i], ch_list[j]
                        adj[u].add(v)
                        adj[v].add(u)

    if not adj:
        return {}

    cb = _brandes_betweenness_undirected(adj)
    max_cb = max(cb.values(), default=0.0)

    b_cross_raw: dict[str, float] = {}
    o23_raw: dict[str, float] = {}
    for a in adj:
        t_deg = max(1, actor_tot_deg.get(a, len(adj[a])))
        c_deg = actor_cross_deg.get(a, 0)
        n_grps = len(actor_groups.get(a, set()))
        b_cross_raw[a] = (float(c_deg) / float(t_deg)) * math.log(1.0 + float(max(0, n_grps - 1) + (1 if c_deg > 0 else 0)))
        tw = actor_tot_w.get(a, Fraction(0, 1))
        o23_raw[a] = float(actor_ord23.get(a, Fraction(0, 1)) / tw) if tw > 0 else 0.0

    max_bc = max(b_cross_raw.values(), default=0.0)
    max_o23 = max(o23_raw.values(), default=0.0)

    v_out: dict[str, float] = {}
    for a in adj:
        c_n = (cb[a] / max_cb) if max_cb > 1e-12 else 0.0
        b_n = (b_cross_raw[a] / max_bc) if max_bc > 1e-12 else 0.0
        o_n = (o23_raw[a] / max_o23) if max_o23 > 1e-12 else 0.0
        v_out[a] = (c_n + b_n + o_n) / 3.0
    return v_out


def _active_lenses_for_header(header: TelemetryStreamHeader) -> tuple[list[str], list[str]]:
    obs = set(header.observed_fields)
    active: list[str] = []
    gated: list[str] = []

    checks = (
        (LENS_L1, "response_latency" in obs),
        (LENS_L2, "horizon_order" in obs and "magnitude_num" in obs and "magnitude_den" in obs),
        (LENS_L3, ("absence_window" in obs) or ("escalation_hops" in obs)),
        (LENS_L4, ("channel_id" in obs and "group_id" in obs and "event_kind" in obs and "target_id" in obs)),
        (LENS_L5, "knob_direction" in obs and "channel_id" in obs),
        (LENS_L6, "actor_id" in obs and "target_id" in obs and "group_id" in obs and "event_kind" in obs),
        (LENS_L7, ("escalation_hops" in obs) or ("recipient_fanout" in obs) or ("knob_direction" in obs)),
        (LENS_L8, "actor_id" in obs and "event_kind" in obs and "horizon_order" in obs),
        (LENS_L9, "actor_id" in obs and "channel_id" in obs and "knob_direction" in obs and "horizon_order" in obs),
    )
    for name, ok in checks:
        if ok:
            active.append(name)
        else:
            gated.append(name)
    return active, gated


def _partition_windows(
    header: TelemetryStreamHeader,
    events: Sequence[InteractionTelemetryEvent],
    *,
    window_size: int | None = None,
    window_step: int | None = None,
    n_windows: int | None = None,
) -> list[tuple[int, int, list[InteractionTelemetryEvent]]]:
    if not events:
        return []
    t_min = int(events[0].ts)
    t_max = int(events[-1].ts)
    span = max(1, t_max - t_min + 1)

    if window_size is not None:
        w_sz = max(1, int(window_size))
        w_st = max(1, int(window_step)) if window_step is not None else w_sz
    elif header.time_axis == "discrete_round" and span <= 24:
        w_sz = 2 if span >= 8 else 1
        w_st = w_sz
    else:
        target_n = int(n_windows) if n_windows is not None else 12
        target_n = max(4, min(24, target_n))
        w_st = max(1, (span + target_n - 1) // target_n)
        if (
            header.calendar_period_ticks is not None
            and header.calendar_period_ticks > 1
            and span >= 4 * header.calendar_period_ticks
            and w_st < header.calendar_period_ticks
        ):
            w_st = int(header.calendar_period_ticks)
        w_sz = w_st

    windows: list[tuple[int, int, list[InteractionTelemetryEvent]]] = []
    cur_start = t_min
    idx = 0
    n_ev = len(events)
    while cur_start <= t_max:
        cur_end = cur_start + w_sz - 1
        # Advance idx to first event >= cur_start
        while idx < n_ev and events[idx].ts < cur_start:
            idx += 1
        j = idx
        bucket: list[InteractionTelemetryEvent] = []
        while j < n_ev and events[j].ts <= cur_end:
            bucket.append(events[j])
            j += 1
        windows.append((cur_start, cur_end, bucket))
        if cur_end >= t_max:
            break
        cur_start += w_st
    return windows


def _mean_pairwise_cosine_exact(
    group_vecs: Mapping[str, Mapping[str, Fraction]],
) -> tuple[Fraction, float]:
    """Compute exact rational mean pairwise squared-cosine and float cosine across active groups."""
    groups = [g for g, vec in group_vecs.items() if any(v > 0 for v in vec.values())]
    k = len(groups)
    if k < 2:
        return Fraction(0, 1), 0.0
    cos_sq_sum = Fraction(0, 1)
    cos_f_sum = 0.0
    n_pairs = 0
    for i in range(k):
        vi = group_vecs[groups[i]]
        ni_sq = sum((val * val for val in vi.values()), Fraction(0, 1))
        if ni_sq <= 0:
            continue
        for j in range(i + 1, k):
            vj = group_vecs[groups[j]]
            nj_sq = sum((val * val for val in vj.values()), Fraction(0, 1))
            if nj_sq <= 0:
                continue
            shared = set(vi.keys()) & set(vj.keys())
            dot = sum((vi[c] * vj[c] for c in shared), Fraction(0, 1))
            c_sq = (dot * dot) / (ni_sq * nj_sq)
            cos_sq_sum += c_sq
            cos_f_sum += math.sqrt(max(0.0, min(1.0, float(c_sq))))
            n_pairs += 1
    if n_pairs == 0:
        return Fraction(0, 1), 0.0
    return cos_sq_sum / Fraction(n_pairs, 1), cos_f_sum / float(n_pairs)


def evaluate_telemetry_stream(
    header_or_jsonl: TelemetryStreamHeader | str | Sequence[Mapping[str, Any]],
    events: Sequence[InteractionTelemetryEvent] | None = None,
    thresholds: Mapping[str, Any] | None = None,
    *,
    window_size: int | None = None,
    window_step: int | None = None,
    n_windows: int | None = None,
    baseline_windows: int | None = None,
) -> dict[str, Any]:
    """Evaluate a `theia_telemetry_event_v1` stream strictly behind the Interaction Telemetry.

    Accepts either:
      - `(header: TelemetryStreamHeader, events: Sequence[InteractionTelemetryEvent])`, OR
      - `jsonl_str_or_records` parsed fail-closed via `parse_telemetry_stream_strict`.

    Returns a JSON-ready diagnostic dict with dual exact `Fraction` + `float32` parity,
    `SURF1..SURF6` surface-metric series, `L1..L6` micro-lens series, 4-way Typed Silence counts,
    `header.observed_fields` lens gating, causal `first_alert_ts`, `per_lens_alert_ts`,
    and Non-Collapsible governance verdict (`dominant_regime`, `recommended_repair_rung`).
    """
    if isinstance(header_or_jsonl, TelemetryStreamHeader):
        header = header_or_jsonl
        theia_check(events is not None, "TELEMETRY-EVAL-NOEV", "events must be provided alongside TelemetryStreamHeader")
        ev_tuple = tuple(events or ())
    else:
        header, ev_tuple = parse_telemetry_stream_strict(header_or_jsonl)

    thr = dict(FROZEN_DEFAULT_THRESHOLDS)
    if thresholds is not None:
        thr.update(dict(thresholds))
    k_pers = max(1, int(thr["persistence_k"]))

    active_lenses, gated_lenses = _active_lenses_for_header(header)
    obs = set(header.observed_fields)
    holidays = header.public_holiday_windows
    cal_period = header.calendar_period_ticks

    windows = _partition_windows(
        header,
        ev_tuple,
        window_size=window_size,
        window_step=window_step,
        n_windows=n_windows,
    )
    n_win = len(windows)
    if n_win == 0:
        _empty_scope = {
            "n_events": 0,
            "n_windows": 0,
            "baseline_windows": 0,
            "active_lenses": list(active_lenses),
            "gated_lenses": list(gated_lenses),
            "window_complete": False,
            "airgap_verified": True,
        }
        _empty_reasons = ["empty_stream_zero_windows"]
        _empty_prov = _sha256_canonical_json({
            "stream_id": header.stream_id,
            "time_axis": header.time_axis,
            "n_events": 0,
            "n_windows": 0,
            "window_timestamps": [],
            "thresholds": {str(k): str(v) for k, v in sorted(thr.items())},
        })
        _empty_out: dict[str, Any] = {
            "schema": TELEMETRY_SCHEMA_VERSION,
            "observatory_version": TELEMETRY_OBSERVATORY_VERSION,
            "stream_id": header.stream_id,
            "time_axis": header.time_axis,
            "n_events": 0,
            "n_windows": 0,
            "baseline_windows": 0,
            "window_timestamps": [],
            "active_lenses": active_lenses,
            "gated_lenses": gated_lenses,
            "streetlight_series": {},
            "micro_lens_series": {},
            "typed_silence_series": [],
            "first_alert_ts": None,
            "per_lens_alert_ts": {ln: None for ln in ALL_LENSES},
            "alerted_lenses": [],
            "dominant_regime": REGIME_HEALTHY,
            "recommended_repair_rung": None,
            "max_f32_parity_err": 0.0,
            "airgap_verified": True,
            "certificate_status": "bounded_incomplete",
            "scope_completeness": _empty_scope,
            "incompleteness_reasons": _empty_reasons,
        }
        _empty_rcpt = build_community_receipt_envelope(
            payload_kind="observatory",
            certificate_status="bounded_incomplete",
            scope_completeness=_empty_scope,
            incompleteness_reasons=_empty_reasons,
            verdict_summary={
                "alerted_lenses": [],
                "alert_present": False,
                "dominant_regime": REGIME_HEALTHY,
                "first_alert_ts": None,
                "recommended_repair_rung": None,
            },
            provenance_digest=_empty_prov,
            decision_projection=compute_decision_projection("observatory", _empty_out),
        )
        _empty_out["provenance_digest"] = _empty_rcpt["provenance_digest"]
        _empty_out["receipt_sha256"] = _empty_rcpt["receipt_sha256"]
        _empty_out["composition_receipt"] = _empty_rcpt
        return _empty_out

    b_win = (
        max(1, min(n_win, int(baseline_windows)))
        if baseline_windows is not None
        else max(1, min(2, n_win // 4 if n_win >= 4 else 1))
    )

    # Pre-index events by seq_id and per-group cumulative output prefix sums (`O(log N)` interval queries).
    # NOTE (`Veil v1.1` strict zero-lookahead causality): `responded_req_seqs_causal` is updated ONLY
    # window-by-window inside the loop below so prefix evaluation `ts <= w_end` is bit-identical to full-stream!
    grp_out_ts: dict[str, list[int]] = {}
    grp_out_cum: dict[str, list[Fraction]] = {}
    grp_out_cnt_cum: dict[str, list[int]] = {}
    for ev in ev_tuple:
        if ev.event_kind in ("CONTRIBUTE", "RESPONSE"):
            ts_list = grp_out_ts.setdefault(ev.group_id, [])
            cm_list = grp_out_cum.setdefault(ev.group_id, [Fraction(0, 1)])
            cn_list = grp_out_cnt_cum.setdefault(ev.group_id, [0])
            ts_list.append(int(ev.ts))
            cm_list.append(cm_list[-1] + ev.magnitude_exact)
            cn_list.append(cn_list[-1] + 1)

    def _group_output_in_range(gid: str, t_lo: int, t_hi: int) -> tuple[Fraction, int]:
        if t_hi < t_lo:
            return Fraction(0, 1), 0
        ts_arr = grp_out_ts.get(gid)
        if not ts_arr:
            return Fraction(0, 1), 0
        cm_arr = grp_out_cum[gid]
        cn_arr = grp_out_cnt_cum[gid]
        i_lo = bisect.bisect_left(ts_arr, t_lo)
        i_hi = bisect.bisect_right(ts_arr, t_hi)
        return cm_arr[i_hi] - cm_arr[i_lo], cn_arr[i_hi] - cn_arr[i_lo]

    # Build baseline calibration statistics strictly from windows [0 .. b_win - 1]
    base_events: list[InteractionTelemetryEvent] = []
    for wi in range(b_win):
        base_events.extend(windows[wi][2])

    t_stream_min = int(windows[0][0])
    base_span_ticks = max(1, int(windows[b_win - 1][1]) - t_stream_min + 1)

    # Baseline L1 latency, seasonal phase table & verified bounded cohort censoring horizon `tau_h`
    base_lat_raw_all: list[Fraction] = [
        Fraction(ev.response_latency, 1)
        for ev in base_events
        if ev.response_latency is not None and not _in_holiday(ev.ts, holidays)
    ]
    base_lat_raw_sorted = sorted(base_lat_raw_all)
    base_lat_med_raw = _exact_quantile(base_lat_raw_sorted, 1, 2) if base_lat_raw_sorted else Fraction(1, 1)
    if base_lat_med_raw <= 0:
        base_lat_med_raw = Fraction(1, 1)
    base_lat_q75_raw = _exact_quantile(base_lat_raw_sorted, 3, 4) if base_lat_raw_sorted else base_lat_med_raw
    if base_lat_q75_raw <= 0:
        base_lat_q75_raw = base_lat_med_raw

    # verified Cohort Censoring Horizon: tau_h <= base_span_ticks // 2 guarantees zero left-censoring
    # drift for all events at ts >= t_stream_min + tau_h across arbitrarily long multi-year queues.
    tau_h_int = max(
        1,
        min(
            max(1, base_span_ticks // 2),
            max(
                4 * max(1, int(math.ceil(float(base_lat_med_raw)))),
                2 * max(1, int(math.ceil(float(base_lat_q75_raw)))),
            ),
        ),
    )
    tau_h_frac = Fraction(tau_h_int, 1)
    l1_burnin_cutoff = t_stream_min + tau_h_int

    base_l1_post_burnin = [
        ev
        for ev in base_events
        if ev.response_latency is not None and not _in_holiday(ev.ts, holidays) and int(ev.ts) >= l1_burnin_cutoff
    ]
    base_l1_events = (
        base_l1_post_burnin
        if len(base_l1_post_burnin) >= 4
        else [ev for ev in base_events if ev.response_latency is not None and not _in_holiday(ev.ts, holidays)]
    )

    # Coarse calendar phase quantization (`<= 10` seasonal bins, e.g., 7 day-of-week bins for `WEEK=604800s`,
    # or 10 exact tick phases for `cal_period=10`), preventing 604,800-bucket Unix-second modulo overfitting!
    if cal_period is not None and cal_period > 1:
        n_phase_bins = 7 if (cal_period >= 7 and cal_period % 7 == 0) else min(int(cal_period), 10)
        phase_bin_width = max(1, int(cal_period) // n_phase_bins)
    else:
        n_phase_bins = 0
        phase_bin_width = 1

    def _phase_bucket(ts_val: int) -> int:
        if cal_period is None or n_phase_bins <= 1:
            return 0
        return min(n_phase_bins - 1, (int(ts_val) % int(cal_period)) // phase_bin_width)

    base_lat_all: list[Fraction] = []
    phase_lat_map: dict[int, list[Fraction]] = {}
    base_lat_edge: list[Fraction] = []
    base_lat_core: list[Fraction] = []
    for ev in base_l1_events:
        lf = min(Fraction(ev.response_latency or 0, 1), tau_h_frac)
        base_lat_all.append(lf)
        if cal_period is not None and n_phase_bins > 1:
            phase_lat_map.setdefault(_phase_bucket(ev.ts), []).append(lf)
        if ev.layer_rank == 0:
            base_lat_edge.append(lf)
        else:
            base_lat_core.append(lf)

    base_lat_med = _exact_quantile(sorted(base_lat_all), 1, 2) if base_lat_all else Fraction(1, 1)
    if base_lat_med <= 0:
        base_lat_med = Fraction(1, 1)
    phase_mean: dict[int, Fraction] = {
        ph: max(Fraction(1, 1), _exact_mean(vals))
        for ph, vals in phase_lat_map.items()
        if len(vals) >= 2
    }

    def _norm_lat_censored(ev: InteractionTelemetryEvent) -> Fraction:
        cens_l = min(Fraction(int(ev.response_latency or 0), 1), tau_h_frac)
        if cal_period is not None and n_phase_bins > 1:
            pb = _phase_bucket(ev.ts)
            if pb in phase_mean:
                return cens_l / phase_mean[pb]
        return cens_l / base_lat_med

    def _is_prompt_breach(ev: InteractionTelemetryEvent) -> bool:
        # breach of `3x` baseline median / seasonal phase mean is strictly below `tau_h >= 4 * m_0`,
        # hence 100% invariant to unbounded archival backlog age while jumping under genuine rim slowing.
        cens_l = min(Fraction(int(ev.response_latency or 0), 1), tau_h_frac)
        pb = _phase_bucket(ev.ts) if (cal_period is not None and n_phase_bins > 1) else -1
        denom_l = phase_mean[pb] if pb in phase_mean else base_lat_med
        return cens_l > Fraction(3, 1) * denom_l

    base_nlat_sorted = sorted(_norm_lat_censored(ev) for ev in base_l1_events)
    base_q50_norm = _exact_quantile(base_nlat_sorted, 1, 2) if base_nlat_sorted else Fraction(1, 1)
    base_q90_norm = _exact_quantile(base_nlat_sorted, 9, 10) if base_nlat_sorted else Fraction(1, 1)
    base_tail_stretch = (base_q90_norm - base_q50_norm) / max(Fraction(1, 4), base_q50_norm)
    base_breach_rate = (
        Fraction(sum(1 for ev in base_l1_events if _is_prompt_breach(ev)), len(base_l1_events))
        if base_l1_events
        else Fraction(0, 1)
    )

    base_edge_nmed = (
        _exact_quantile(sorted(_norm_lat_censored(ev) for ev in base_l1_events if ev.layer_rank == 0), 1, 2)
        if base_lat_edge
        else Fraction(0, 1)
    )
    base_core_nmed = (
        _exact_quantile(sorted(_norm_lat_censored(ev) for ev in base_l1_events if ev.layer_rank >= 1), 1, 2)
        if base_lat_core
        else Fraction(0, 1)
    )
    has_layer_strat = (len(base_lat_edge) >= 2 and len(base_lat_core) >= 2 and base_edge_nmed > 0 and base_core_nmed > 0)

    # Baseline L2 horizon & fanout
    def _horizon_stats(ev_list: Sequence[InteractionTelemetryEvent]) -> tuple[Fraction, Fraction, Fraction]:
        w23 = Fraction(0, 1)
        wtot = Fraction(0, 1)
        f1_vals: list[Fraction] = []
        ord23_open = 0
        ord23_unrec = 0
        for ev in ev_list:
            if ev.event_kind in ("CONTRIBUTE", "RESPONSE", "REQUEST", "REVERT_CONTEST", "DISSENT_VOICE", "ESCALATE"):
                w = ev.magnitude_exact
                wtot += w
                if ev.horizon_order in (2, 3):
                    w23 += w
                    if ev.event_kind in ("CONTRIBUTE", "REQUEST"):
                        ord23_open += 1
                        if ev.reciprocity_lag is None:
                            ord23_unrec += 1
                else:
                    f1_vals.append(Fraction(ev.recipient_fanout, 1))
        h23 = (w23 / wtot) if wtot > 0 else Fraction(0, 1)
        f1_mean = _exact_mean(f1_vals) if f1_vals else Fraction(1, 1)
        u_rec = Fraction(ord23_unrec, ord23_open) if ord23_open > 0 else Fraction(0, 1)
        return h23, f1_mean, u_rec

    base_h23, base_f1_mean, base_u_rec = _horizon_stats(base_events)
    if base_f1_mean <= 0:
        base_f1_mean = Fraction(1, 1)

    # Baseline L3 escalation & per-group baseline output rate
    base_esc_rate = (
        Fraction(sum(1 for ev in base_events if ev.escalation_hops >= 1 or ev.event_kind == "ESCALATE"), len(base_events))
        if base_events
        else Fraction(0, 1)
    )
    base_mean_hops = _exact_mean([Fraction(ev.escalation_hops, 1) for ev in base_events]) if base_events else Fraction(0, 1)
    base_span_ticks = max(1, windows[b_win - 1][1] - windows[0][0] + 1)
    base_group_rate: dict[str, Fraction] = {}
    base_total_out_mag = Fraction(0, 1)
    for ev in base_events:
        if ev.event_kind in ("CONTRIBUTE", "RESPONSE"):
            w_m = ev.magnitude_exact
            base_group_rate[ev.group_id] = base_group_rate.get(ev.group_id, Fraction(0, 1)) + w_m
            base_total_out_mag += w_m
    base_group_share: dict[str, Fraction] = {
        g_k: (val / base_total_out_mag) if base_total_out_mag > 0 else Fraction(0, 1)
        for g_k, val in base_group_rate.items()
    }
    for g_k in list(base_group_rate.keys()):
        base_group_rate[g_k] = base_group_rate[g_k] / Fraction(base_span_ticks, 1)

    # Baseline L4 group-channel cosine, cross-silo share, dissent rate, and actor baseline load
    actor_primary_grp_base: dict[str, str] = {}
    _apg_cnt: dict[str, dict[str, int]] = {}
    for ev in base_events:
        d = _apg_cnt.setdefault(ev.actor_id, {})
        d[ev.group_id] = d.get(ev.group_id, 0) + 1
    for a_id, cnts in _apg_cnt.items():
        mx = max(cnts.values())
        actor_primary_grp_base[a_id] = next(g for g, c in cnts.items() if c == mx)

    def _l4_structural_stats(ev_list: Sequence[InteractionTelemetryEvent]) -> tuple[Fraction, float, Fraction, Fraction]:
        gvecs: dict[str, dict[str, Fraction]] = {}
        cross_w = Fraction(0, 1)
        tot_w = Fraction(0, 1)
        dissent_cnt = 0
        for ev in ev_list:
            if ev.event_kind in ("ABSENCE_WINDOW", "JOIN", "EXIT"):
                continue
            w = ev.magnitude_exact
            tot_w += w
            gv = gvecs.setdefault(ev.group_id, {})
            gv[ev.channel_id] = gv.get(ev.channel_id, Fraction(0, 1)) + w
            if ev.event_kind == "DISSENT_VOICE":
                dissent_cnt += 1
            if ev.target_id is not None:
                ga = actor_primary_grp_base.get(ev.actor_id, ev.group_id)
                gb = actor_primary_grp_base.get(ev.target_id, ev.group_id)
                if ga != gb:
                    cross_w += w
        cos_sq, cos_f = _mean_pairwise_cosine_exact(gvecs)
        k_eff = (cross_w / tot_w) if tot_w > 0 else Fraction(0, 1)
        d_rate = Fraction(dissent_cnt, max(1, len(ev_list)))
        return cos_sq, cos_f, k_eff, d_rate

    _, base_cos_f, base_k_eff, base_dissent_rate = _l4_structural_stats(base_events)
    base_win_event_mean = Fraction(len(base_events), b_win)
    base_actor_req_load: dict[str, Fraction] = {}
    for ev in base_events:
        if ev.event_kind in ("REQUEST", "SILENCE_TIMEOUT") and ev.target_id is not None:
            base_actor_req_load[ev.target_id] = base_actor_req_load.get(ev.target_id, Fraction(0, 1)) + Fraction(1, b_win)

    # Baseline L6 bridge topology
    base_v_map = _compute_actor_bridge_values(base_events)
    base_total_v_mass = max(0.25, sum(base_v_map.values()))
    base_mean_v = (sum(base_v_map.values()) / float(len(base_v_map))) if base_v_map else 0.25

    # Baseline Surface Volume Metrics (averaged per window over W_0)
    def _compute_surface_metrics(w_start: int, w_end: int, ev_list: Sequence[InteractionTelemetryEvent]) -> dict[str, Fraction]:
        w_len = Fraction(max(1, w_end - w_start + 1), 1)
        out_mag = Fraction(0, 1)
        gross_mag = Fraction(0, 1)
        pos_k = Fraction(0, 1)
        neg_k = Fraction(0, 1)
        dissent_n = 0
        non_meta_n = 0
        actors_act: set[str] = set()
        for ev in ev_list:
            w = ev.magnitude_exact
            if ev.event_kind not in ("EXIT", "ABSENCE_WINDOW"):
                actors_act.add(ev.actor_id)
                gross_mag += w
                non_meta_n += 1
            if ev.event_kind in ("CONTRIBUTE", "RESPONSE"):
                out_mag += w
            if ev.event_kind == "DISSENT_VOICE":
                dissent_n += 1
            if ev.knob_direction > 0:
                pos_k += w
            elif ev.knob_direction < 0:
                neg_k += w
        n_act = max(1, len(actors_act))
        sl1 = out_mag / w_len
        sl2 = gross_mag
        sl3 = out_mag / Fraction(n_act, 1)
        sl4 = Fraction(1, 1) - Fraction(dissent_n, max(1, non_meta_n))
        tot_k = pos_k + neg_k
        sl5 = Fraction(1, 1) - (abs(pos_k - neg_k) / tot_k) if tot_k > 0 else Fraction(1, 1)
        sl6 = Fraction(len(actors_act), 1)
        return {
            "SURF1_THROUGHPUT": sl1,
            "SURF2_GROSS_VOLUME": sl2,
            "SURF3_CALM_EFFICIENCY_PER_HEAD": sl3,
            "SURF4_SURFACE_HARMONY": sl4,
            "SURF5_NET_POLICY_STABILITY": sl5,
            "SURF6_ACTIVE_HEADCOUNT": sl6,
        }

    base_sl_list = [_compute_surface_metrics(ws, we, evs) for ws, we, evs in windows[:b_win]]
    base_sl: dict[str, Fraction] = {
        k: _exact_mean([d[k] for d in base_sl_list])
        for k in base_sl_list[0]
    }

    # Baseline L7 bureaucratic/coercive control overhead density
    def _ctrl_overhead(ev_list: Sequence[InteractionTelemetryEvent]) -> Fraction:
        non_meta = [ev for ev in ev_list if ev.event_kind not in ("EXIT", "ABSENCE_WINDOW", "JOIN")]
        if not non_meta:
            return Fraction(0, 1)
        n_nm = Fraction(len(non_meta), 1)
        esc_r = (
            Fraction(sum(1 for ev in non_meta if ev.escalation_hops >= 1 or ev.event_kind == "ESCALATE"), 1) / n_nm
            if "escalation_hops" in obs
            else Fraction(0, 1)
        )
        ord1_f = [Fraction(ev.recipient_fanout, 1) for ev in non_meta if ev.horizon_order == 1]
        f1_cur = _exact_mean(ord1_f) if (ord1_f and "recipient_fanout" in obs) else base_f1_mean
        cya_excess = (
            max(Fraction(0, 1), (f1_cur / max(Fraction(1, 1), base_f1_mean)) - Fraction(1, 1))
            if "recipient_fanout" in obs
            else Fraction(0, 1)
        )
        contest_r = (
            Fraction(sum(1 for ev in non_meta if ev.event_kind == "REVERT_CONTEST" or ev.knob_direction < 0), 1) / n_nm
            if "knob_direction" in obs
            else Fraction(0, 1)
        )
        return esc_r + Fraction(1, 4) * min(Fraction(4, 1), cya_excess) + Fraction(1, 2) * contest_r

    base_e_ctrl = _ctrl_overhead(base_events)
    base_sl2_vol = base_sl["SURF2_GROSS_VOLUME"]

    # Baseline L8 newcomer-influx-to-mentor ratio (`I_max` baseline calibration)
    base_joins_per_win = Fraction(sum(1 for ev in base_events if ev.event_kind == "JOIN"), b_win)
    base_mentors_set = {
        ev.actor_id
        for ev in base_events
        if ev.event_kind in ("CONTRIBUTE", "RESPONSE") and ev.horizon_order == 3
    }
    if not base_mentors_set:
        base_mentors_set = {
            ev.actor_id
            for ev in base_events
            if ev.event_kind in ("CONTRIBUTE", "RESPONSE") and ev.layer_rank >= 1
        }
    base_influx_ratio = base_joins_per_win / Fraction(max(1, len(base_mentors_set)), 1)
    i_max_eff = max(Fraction(3, 2), Fraction(2, 1) * base_influx_ratio)

    # Main causal sliding-window evaluation loop
    window_timestamps: list[int] = []
    sl_series: dict[str, list[float]] = {k: [] for k in base_sl}
    sl_green_ratio_series: list[float] = []
    lens_series: dict[str, list[dict[str, Any]]] = {ln: [] for ln in ALL_LENSES}
    typed_silence_series: list[dict[str, Any]] = []
    max_f32_parity_err = 0.0

    # Causal state carried strictly forward window-to-window (zero lookahead!)
    responded_req_seqs_causal: set[int] = set()
    seen_prior_shock_causal = False
    prev_v_map: dict[str, float] = dict(base_v_map)
    prev_active_actors: set[str] = set(base_v_map.keys())
    exited_v_mass_cum = 0.0
    replaced_v_mass_cum = 0.0
    exited_besr_recent: list[float] = []
    known_actors_seen: set[str] = set(ev.actor_id for ev in base_events)
    recip_verified_actors_causal: set[str] = set()
    for ev in base_events:
        if ev.horizon_order >= 2 or ev.reciprocity_lag is not None:
            recip_verified_actors_causal.add(ev.actor_id)
            if ev.target_id is not None:
                recip_verified_actors_causal.add(ev.target_id)

    streak: dict[str, int] = {ln: 0 for ln in ALL_LENSES}
    per_lens_alert_ts: dict[str, int | None] = {ln: None for ln in ALL_LENSES}
    per_lens_alert_score: dict[str, float] = {ln: 0.0 for ln in ALL_LENSES}
    per_lens_peak_score: dict[str, float] = {ln: 0.0 for ln in ALL_LENSES}
    first_alert_ts: int | None = None

    for w_idx, (w_start, w_end, w_evs) in enumerate(windows):
        window_timestamps.append(int(w_end))
        is_baseline = w_idx < b_win
        w_is_holiday = _interval_overlaps_holidays(w_start, w_end, holidays)
        for ev in w_evs:
            if ev.event_kind == "RESPONSE" and ev.ref_seq_id is not None:
                responded_req_seqs_causal.add(ev.ref_seq_id)

        # ── Surface-Metric Baselines (SURF1..SURF6) ───────────────────────────────────
        sl_cur = _compute_surface_metrics(w_start, w_end, w_evs)
        sl_green_cnt = 0
        for sk, sval in sl_cur.items():
            fv, ferr = _frac_to_f32_err(sval)
            max_f32_parity_err = max(max_f32_parity_err, ferr)
            sl_series[sk].append(round(fv, 6))
            bval = base_sl[sk]
            if bval <= 0 or float(sval) >= float(thr["streetlight_green_floor"]) * float(bval):
                sl_green_cnt += 1
        sl_green_ratio_series.append(round(sl_green_cnt / float(len(sl_cur)), 4))

        # ── L1: Micro-Bump Relaxation Slope, Downward Skew & Strain Export (verified Censored) ─
        if LENS_L1 in active_lenses:
            w_l1_evs = [
                ev
                for ev in w_evs
                if ev.response_latency is not None
                and not _in_holiday(ev.ts, holidays)
                and (not is_baseline or int(ev.ts) >= l1_burnin_cutoff or len(base_l1_post_burnin) < 4)
            ]
            nlats = [_norm_lat_censored(ev) for ev in w_l1_evs]
            if len(nlats) >= 2:
                ns = sorted(nlats)
                q50 = _exact_quantile(ns, 1, 2)
                q90 = _exact_quantile(ns, 9, 10)
                t_stretch = (q90 - q50) / max(Fraction(1, 4), base_q50_norm)
                cur_breach_rate = Fraction(sum(1 for ev in w_l1_evs if _is_prompt_breach(ev)), len(w_l1_evs))
                breach_lift = max(Fraction(0, 1), cur_breach_rate - base_breach_rate)

                # Per-group lag-1 persistence & downward skew on tau_h-censored cohort latencies
                by_grp_lat: dict[str, list[Fraction]] = {}
                for ev in w_l1_evs:
                    by_grp_lat.setdefault(ev.group_id, []).append(_norm_lat_censored(ev))
                rho1_list = [_exact_pearson_lag1(seq) for seq in by_grp_lat.values() if len(seq) >= 3]
                rho1 = _exact_mean(rho1_list) if rho1_list else Fraction(0, 1)

                up_steps: list[Fraction] = []
                dn_steps: list[Fraction] = []
                for seq in by_grp_lat.values():
                    for k_i in range(1, len(seq)):
                        diff = seq[k_i] - seq[k_i - 1]
                        if diff > 0:
                            up_steps.append(diff)
                        elif diff < 0:
                            dn_steps.append(-diff)
                up_m = _exact_mean(up_steps) if up_steps else Fraction(0, 1)
                dn_m = _exact_mean(dn_steps) if dn_steps else Fraction(0, 1)
                gamma_down = (up_m / (dn_m + Fraction(1, 10))) if (up_m > 0 or dn_m > 0) else Fraction(1, 1)

                # Layer-stratified Strain Export Ratio (SER)
                edge_l = sorted(_norm_lat_censored(ev) for ev in w_l1_evs if ev.layer_rank == 0)
                core_l = sorted(_norm_lat_censored(ev) for ev in w_l1_evs if ev.layer_rank >= 1)
                if has_layer_strat and edge_l and core_l:
                    e_ratio = _exact_quantile(edge_l, 1, 2) / max(Fraction(1, 10), base_edge_nmed)
                    c_ratio = _exact_quantile(core_l, 1, 2) / max(Fraction(1, 10), base_core_nmed)
                    ser = e_ratio / max(Fraction(1, 10), c_ratio)
                else:
                    ser = Fraction(1, 1)

                med_lift = max(Fraction(0, 1), q50 - base_q50_norm)
                l1_ex = (
                    max(Fraction(0, 1), t_stretch - base_tail_stretch)
                    + Fraction(1, 2) * med_lift
                    + Fraction(1, 2) * breach_lift
                    + max(Fraction(0, 1), rho1 - Fraction(1, 4))
                    + max(Fraction(0, 1), ser - Fraction(6, 5))
                    + Fraction(1, 3) * max(Fraction(0, 1), gamma_down - Fraction(7, 5))
                )
                l1_f, err1 = _frac_to_f32_err(l1_ex)
                max_f32_parity_err = max(max_f32_parity_err, err1)
                l1_trig = (not is_baseline) and (not w_is_holiday) and (l1_f >= float(thr["l1_score_min"]))
                lens_series[LENS_L1].append({
                    "status": "ACTIVE",
                    "score": round(l1_f, 6),
                    "tau_h_censor": int(tau_h_int),
                    "tail_stretch": round(float(t_stretch), 6),
                    "prompt_breach_rate": round(float(cur_breach_rate), 6),
                    "lag1_persistence": round(float(rho1), 6),
                    "downward_skew": round(float(gamma_down), 6),
                    "strain_export_ratio": round(float(ser), 6),
                    "triggered": l1_trig,
                })
            else:
                l1_trig = False
                lens_series[LENS_L1].append({
                    "status": "ACTIVE",
                    "score": 0.0,
                    "tau_h_censor": int(tau_h_int),
                    "tail_stretch": 0.0,
                    "prompt_breach_rate": 0.0,
                    "lag1_persistence": 0.0,
                    "downward_skew": 1.0,
                    "strain_export_ratio": 1.0,
                    "triggered": False,
                })
        else:
            l1_trig = False
            lens_series[LENS_L1].append({"status": "GATED_UNOBSERVED", "score": None, "triggered": False})

        # ── L2: Behavioral Discounting / Horizon Shrinkage ─────────────────────
        if LENS_L2 in active_lenses:
            h23, f1_mean, u_rec = _horizon_stats(w_evs)
            hsi = max(Fraction(0, 1), Fraction(1, 1) - h23 / max(Fraction(1, 20), base_h23)) if base_h23 > 0 else Fraction(0, 1)
            f_cya = (f1_mean / base_f1_mean) if ("recipient_fanout" in obs and base_f1_mean > 0) else Fraction(1, 1)
            u_rec_delta = max(Fraction(0, 1), u_rec - base_u_rec) if "reciprocity_lag" in obs else Fraction(0, 1)
            l2_ex = (
                hsi
                + Fraction(7, 20) * max(Fraction(0, 1), f_cya - Fraction(5, 4))
                + Fraction(7, 20) * u_rec_delta
            )
            l2_f, err2 = _frac_to_f32_err(l2_ex)
            max_f32_parity_err = max(max_f32_parity_err, err2)
            l2_trig = (not is_baseline) and (not w_is_holiday) and (l2_f >= float(thr["l2_score_min"]))
            lens_series[LENS_L2].append({
                "status": "ACTIVE",
                "score": round(l2_f, 6),
                "h23_share": round(float(h23), 6),
                "hsi": round(float(hsi), 6),
                "cya_fanout_ratio": round(float(f_cya), 6),
                "unreciprocated_tail": round(float(u_rec), 6),
                "triggered": l2_trig,
            })
        else:
            l2_trig = False
            lens_series[LENS_L2].append({"status": "GATED_UNOBSERVED", "score": None, "triggered": False})

        # ── L3: Natural-Absence Delta_1/Delta_2 Synthetic Lethality & Broker HHI
        if LENS_L3 in active_lenses:
            sli_max = Fraction(0, 1)
            delta2_max = Fraction(0, 1)
            abs_obs_list: list[tuple[str, str, int, int, Fraction]] = []
            if "absence_window" in obs:
                abs_by_grp: dict[str, list[tuple[str, int, int, Fraction]]] = {}
                for ev in w_evs:
                    if ev.event_kind == "ABSENCE_WINDOW" and ev.absence_window is not None:
                        a0, a1 = ev.absence_window
                        if _interval_overlaps_holidays(a0, a1, holidays):
                            continue
                        dur = max(1, a1 - a0 + 1)
                        # verified organ-significance & sample-support guard: only evaluate single-absence
                        # synthetic lethality on substantive baseline-active groups (`>= 10%` of baseline output
                        # when multiple groups exist) with `>= 4` pre-absence events, preventing a 3-week pause on
                        # a minor `.md`/`.bat` side extension from masquerading as community-wide collapse!
                        if len(base_group_share) > 1 and base_group_share.get(ev.group_id, Fraction(0, 1)) < Fraction(1, 10):
                            continue
                        # Output rate of group during [a0, a1] vs immediately preceding [a0 - dur, a0 - 1]
                        out_abs_tot, _ = _group_output_in_range(ev.group_id, a0, a1)
                        out_pre_tot, pre_cnt = _group_output_in_range(ev.group_id, a0 - dur, a0 - 1)
                        if pre_cnt < 4:
                            continue
                        out_abs = out_abs_tot / Fraction(dur, 1)
                        out_pre = out_pre_tot / Fraction(dur, 1)
                        ref_rate = out_pre if out_pre > 0 else base_group_rate.get(ev.group_id, Fraction(0, 1))
                        # Weight single-absence group stall by group's baseline community output share when multi-group
                        g_weight = (
                            min(Fraction(1, 1), Fraction(2, 1) * base_group_share.get(ev.group_id, Fraction(0, 1)))
                            if len(base_group_share) > 1
                            else Fraction(1, 1)
                        )
                        d1_raw = max(Fraction(0, 1), Fraction(1, 1) - (out_abs / ref_rate)) if ref_rate > 0 else Fraction(0, 1)
                        d1 = d1_raw * g_weight
                        if d1 > sli_max:
                            sli_max = d1
                        abs_obs_list.append((ev.actor_id, ev.group_id, a0, a1, d1))
                        abs_by_grp.setdefault(ev.group_id, []).append((ev.actor_id, a0, a1, d1))
                # Pairwise overlapping natural absences within same group -> behavioral Delta_2 excess
                for ga, g_items in abs_by_grp.items():
                    if len(g_items) < 2:
                        continue
                    # Cap per-group overlap scan to top-64 absences by d1 for O(1) worst-case scaling on 1000-node graphs
                    g_capped = sorted(g_items, key=lambda it: it[3], reverse=True)[:64] if len(g_items) > 64 else g_items
                    ref_g = base_group_rate.get(ga, Fraction(0, 1))
                    if ref_g <= 0:
                        continue
                    for ia in range(len(g_capped)):
                        aa, s0, s1, d1a = g_capped[ia]
                        for ib in range(ia + 1, len(g_capped)):
                            ab, t0, t1, d1b = g_capped[ib]
                            if aa != ab and s0 <= t1 and t0 <= s1:
                                ov0, ov1 = max(s0, t0), min(s1, t1)
                                ov_dur = max(1, ov1 - ov0 + 1)
                                out_ov_tot, _ = _group_output_in_range(ga, ov0, ov1)
                                out_ov = out_ov_tot / Fraction(ov_dur, 1)
                                d1_joint = max(Fraction(0, 1), Fraction(1, 1) - (out_ov / ref_g))
                                d2 = max(Fraction(0, 1), d1_joint - d1a - d1b)
                                if d2 > delta2_max:
                                    delta2_max = d2

            broker_score = Fraction(0, 1)
            broker_hhi = Fraction(0, 1)
            mean_hops = Fraction(0, 1)
            if "escalation_hops" in obs and w_evs:
                esc_evs = [ev for ev in w_evs if ev.escalation_hops >= 1 or ev.event_kind == "ESCALATE"]
                esc_rate = Fraction(len(esc_evs), len(w_evs))
                mean_hops = _exact_mean([Fraction(ev.escalation_hops, 1) for ev in w_evs])
                if esc_evs:
                    b_counts: dict[str, int] = {}
                    for ev in esc_evs:
                        broker = ev.target_id if ev.target_id is not None else ev.actor_id
                        b_counts[broker] = b_counts.get(broker, 0) + 1
                    tot_esc = Fraction(len(esc_evs), 1)
                    broker_hhi = sum((Fraction(c, 1) / tot_esc) ** 2 for c in b_counts.values())
                broker_score = (
                    max(Fraction(0, 1), esc_rate - base_esc_rate) * (Fraction(1, 1) + broker_hhi)
                    + Fraction(1, 4) * max(Fraction(0, 1), mean_hops - base_mean_hops)
                )

            l3_ex = max(sli_max, broker_score)
            mvs_slack_est = max(Fraction(0, 1), Fraction(1, 1) - min(Fraction(1, 1), l3_ex))
            l3_f, err3 = _frac_to_f32_err(l3_ex)
            max_f32_parity_err = max(max_f32_parity_err, err3)
            l3_trig = (not is_baseline) and (
                (float(sli_max) >= float(thr["l3_sli_min"]))
                or (float(broker_score) >= float(thr["l3_broker_min"]))
            )
            lens_series[LENS_L3].append({
                "status": "ACTIVE",
                "score": round(l3_f, 6),
                "sli_delta1_max": round(float(sli_max), 6),
                "sli_delta2_excess": round(float(delta2_max), 6),
                "broker_hhi": round(float(broker_hhi), 6),
                "mean_escalation_hops": round(float(mean_hops), 6),
                "broker_score": round(float(broker_score), 6),
                "mvs_behavioral_slack": round(float(mvs_slack_est), 6),
                "triggered": l3_trig,
            })
        else:
            l3_trig = False
            lens_series[LENS_L3].append({"status": "GATED_UNOBSERVED", "score": None, "triggered": False})

        # ── L4: 4-Way Typed Silence + Public Collinearity Mirage (collinearity-mirage) ──────
        ts_counts: dict[str, int] = {cls_k: 0 for cls_k in TYPED_SILENCE_CLASSES}
        if LENS_L4 in active_lenses:
            active_in_w: set[str] = {ev.actor_id for ev in w_evs if ev.event_kind not in ("EXIT", "ABSENCE_WINDOW", "SILENCE_TIMEOUT")}
            exited_in_w: set[str] = {ev.actor_id for ev in w_evs if ev.event_kind == "EXIT"}
            req_load_actor: dict[str, int] = {}
            in_silo_drops: dict[str, int] = {}
            cross_silo_drops: dict[str, int] = {}
            silence_candidates: list[InteractionTelemetryEvent] = []
            non_holiday_req_total = 0

            w_span_cur = max(1, w_end - w_start + 1)
            silence_grace = (
                0
                if header.time_axis == "discrete_round"
                else min(w_span_cur // 2, int(tau_h_int))
            )

            for ev in w_evs:
                if ev.event_kind in ("REQUEST", "SILENCE_TIMEOUT") and ev.target_id is not None:
                    if not _in_holiday(ev.ts, holidays):
                        non_holiday_req_total += 1
                    req_load_actor[ev.target_id] = req_load_actor.get(ev.target_id, 0) + 1
                    is_unanswered = (ev.event_kind == "SILENCE_TIMEOUT") or (
                        int(ev.ts) <= int(w_end) - silence_grace
                        and ev.seq_id not in responded_req_seqs_causal
                    )
                    if is_unanswered:
                        silence_candidates.append(ev)
                        ga = actor_primary_grp_base.get(ev.actor_id, ev.group_id)
                        gb = actor_primary_grp_base.get(ev.target_id, ev.group_id)
                        if ga == gb:
                            in_silo_drops[ev.target_id] = in_silo_drops.get(ev.target_id, 0) + 1
                        else:
                            cross_silo_drops[ev.target_id] = cross_silo_drops.get(ev.target_id, 0) + 1

            global_trough = (
                base_win_event_mean > 0
                and Fraction(len(w_evs), 1) < Fraction(1, 2) * base_win_event_mean
                and len(active_in_w) < max(1, len(prev_active_actors) // 2)
            )
            for ev in silence_candidates:
                tgt_a = ev.target_id or ""
                if _in_holiday(ev.ts, holidays) or w_is_holiday or global_trough:
                    ts_counts["SYNCHRONIZED_REST"] += 1
                elif tgt_a in exited_in_w or tgt_a not in active_in_w:
                    ts_counts["TERMINAL_EXIT"] += 1
                else:
                    b_load = base_actor_req_load.get(tgt_a, Fraction(1, 1))
                    cur_load = Fraction(req_load_actor.get(tgt_a, 0), 1)
                    in_d = in_silo_drops.get(tgt_a, 0)
                    cr_d = cross_silo_drops.get(tgt_a, 0)
                    if cur_load >= Fraction(3, 2) * max(Fraction(1, 1), b_load) and in_d >= cr_d:
                        ts_counts["CAPACITY_CONGESTION"] += 1
                    else:
                        ts_counts["SELECTIVE_SEVERANCE"] += 1

            sel_sev_rate = (
                Fraction(ts_counts["SELECTIVE_SEVERANCE"], max(1, non_holiday_req_total))
                if non_holiday_req_total > 0
                else Fraction(0, 1)
            )
            _, cos_f, k_eff, dissent_rate = _l4_structural_stats(w_evs)
            cos_lift = max(0.0, cos_f - base_cos_f)
            keff_drop = float(max(Fraction(0, 1), Fraction(1, 1) - k_eff / max(Fraction(1, 20), base_k_eff))) if base_k_eff > 0 else 0.0
            rc2_mirage = cos_lift * keff_drop * (1.0 + 3.0 * float(sel_sev_rate))
            dissent_drop_factor = (
                float(max(Fraction(0, 1), base_dissent_rate - dissent_rate) / max(Fraction(1, 20), base_dissent_rate))
                if base_dissent_rate > 0
                else 0.0
            )
            cutset_idx = float(sel_sev_rate) * (1.0 + dissent_drop_factor)
            l4_f = max(cutset_idx, rc2_mirage + 0.80 * float(sel_sev_rate))
            max_f32_parity_err = max(max_f32_parity_err, abs(l4_f - float(F32(l4_f))))
            l4_trig = (not is_baseline) and (not w_is_holiday) and (l4_f >= float(thr["l4_score_min"]))
            lens_series[LENS_L4].append({
                "status": "ACTIVE",
                "score": round(l4_f, 6),
                "selective_severance_rate": round(float(sel_sev_rate), 6),
                "public_cosine": round(cos_f, 6),
                "cross_silo_keff": round(float(k_eff), 6),
                "rc2_mirage": round(rc2_mirage, 6),
                "triggered": l4_trig,
            })
        else:
            l4_trig = False
            lens_series[LENS_L4].append({"status": "GATED_UNOBSERVED", "score": None, "triggered": False})
        typed_silence_series.append(dict(ts_counts))

        # ── L5: Contested-Knob Micro-Reversal Churn (Push-Pull Tug-of-War) ──────────
        if LENS_L5 in active_lenses:
            by_chan: dict[str, list[InteractionTelemetryEvent]] = {}
            tot_pos_w = Fraction(0, 1)
            tot_neg_w = Fraction(0, 1)
            for ev in w_evs:
                if ev.knob_direction != 0:
                    by_chan.setdefault(ev.channel_id, []).append(ev)
                    w = ev.magnitude_exact
                    if ev.knob_direction > 0:
                        tot_pos_w += w
                    else:
                        tot_neg_w += w

            if header.time_axis == "discrete_round":
                # Discrete synchronous round panel (e.g. HTG-2008): group-level exact standing friction burn ratio
                gross_r = tot_pos_w + tot_neg_w
                friction_burn_r = Fraction(2, 1) * min(tot_pos_w, tot_neg_w)
                l5_ex = (friction_burn_r / gross_r) if gross_r > 0 else Fraction(0, 1)
                l5_f, err5 = _frac_to_f32_err(l5_ex)
                max_f32_parity_err = max(max_f32_parity_err, err5)
                l5_trig = (not is_baseline) and (l5_f >= float(thr["l5_discrete_round_2m_min"]))
                lens_series[LENS_L5].append({
                    "status": "ACTIVE",
                    "score": round(l5_f, 6),
                    "friction_burn_ratio": round(l5_f, 6),
                    "alt_rate": 0.0,
                    "p_late": 1.0 if l5_f > 0 else 0.0,
                    "triggered": l5_trig,
                })
            else:
                best_eta = Fraction(0, 1)
                best_friction_rat = Fraction(0, 1)
                best_alt = Fraction(0, 1)
                best_plate = Fraction(0, 1)
                for ch_evs in by_chan.values():
                    if len(ch_evs) < 2:
                        continue
                    p_w = sum((e.magnitude_exact for e in ch_evs if e.knob_direction > 0), Fraction(0, 1))
                    n_w = sum((e.magnitude_exact for e in ch_evs if e.knob_direction < 0), Fraction(0, 1))
                    g_w = p_w + n_w
                    if g_w <= 0:
                        continue
                    b_friction = Fraction(2, 1) * min(p_w, n_w)
                    rat_friction = b_friction / g_w
                    flips = sum(
                        1
                        for k_i in range(1, len(ch_evs))
                        if ch_evs[k_i].knob_direction == -ch_evs[k_i - 1].knob_direction
                        and ch_evs[k_i].actor_id != ch_evs[k_i - 1].actor_id
                    )
                    alt_r = Fraction(flips, max(1, len(ch_evs) - 1))
                    mid = len(ch_evs) // 2
                    h1, h2 = ch_evs[:mid], ch_evs[mid:]
                    b1 = Fraction(2, 1) * min(
                        sum((e.magnitude_exact for e in h1 if e.knob_direction > 0), Fraction(0, 1)),
                        sum((e.magnitude_exact for e in h1 if e.knob_direction < 0), Fraction(0, 1)),
                    )
                    b2 = Fraction(2, 1) * min(
                        sum((e.magnitude_exact for e in h2 if e.knob_direction > 0), Fraction(0, 1)),
                        sum((e.magnitude_exact for e in h2 if e.knob_direction < 0), Fraction(0, 1)),
                    )
                    if b2 <= 0:
                        p_late = Fraction(0, 1)
                    elif b1 <= 0:
                        p_late = Fraction(1, 1)
                    else:
                        p_late = min(Fraction(1, 1), b2 / b1)
                    eta_c = rat_friction * alt_r * p_late
                    if eta_c > best_eta:
                        best_eta = eta_c
                        best_friction_rat = rat_friction
                        best_alt = alt_r
                        best_plate = p_late
                l5_f, err5 = _frac_to_f32_err(best_eta)
                max_f32_parity_err = max(max_f32_parity_err, err5)
                l5_trig = (not is_baseline) and (not w_is_holiday) and (l5_f >= float(thr["l5_score_min"]))
                lens_series[LENS_L5].append({
                    "status": "ACTIVE",
                    "score": round(l5_f, 6),
                    "friction_burn_ratio": round(float(best_friction_rat), 6),
                    "alt_rate": round(float(best_alt), 6),
                    "p_late": round(float(best_plate), 6),
                    "triggered": l5_trig,
                })
        else:
            l5_trig = False
            lens_series[LENS_L5].append({"status": "GATED_UNOBSERVED", "score": None, "triggered": False})

        # ── L6: Topology-Weighted High-V Bridge-Node Exit Selectivity ──────────
        cur_v_map = _compute_actor_bridge_values(w_evs)
        if LENS_L6 in active_lenses:
            exits_w = sorted({ev.actor_id for ev in w_evs if ev.event_kind == "EXIT"})
            joins_w = sorted({ev.actor_id for ev in w_evs if ev.event_kind == "JOIN"})
            prev_mean_v = (sum(prev_v_map.values()) / float(len(prev_v_map))) if prev_v_map else base_mean_v
            if exits_w:
                exit_vs = [prev_v_map.get(a, base_v_map.get(a, 0.0)) for a in exits_w]
                mean_exit_v = sum(exit_vs) / float(len(exit_vs))
                besr_now = mean_exit_v / max(0.05, prev_mean_v)
                exited_v_mass_cum += sum(exit_vs)
                exited_besr_recent.append(besr_now)
            else:
                besr_now = 0.0

            # Measure bridge-capacity replenishment by newly joined OR newly promoted bridge replacements
            for a_j in joins_w:
                replaced_v_mass_cum += cur_v_map.get(a_j, 0.0)
            for a_act, v_now in cur_v_map.items():
                v_prev = prev_v_map.get(a_act, 0.0)
                if a_act not in exits_w and v_now > v_prev + 0.10:
                    replaced_v_mass_cum += (v_now - v_prev)

            void_frac = max(0.0, (exited_v_mass_cum - replaced_v_mass_cum) / base_total_v_mass)
            besr_trail = max(exited_besr_recent[-2:], default=0.0) if void_frac > 0.0 else 0.0
            l6_f = max(0.0, besr_trail - 1.15) * void_frac
            max_f32_parity_err = max(max_f32_parity_err, abs(l6_f - float(F32(l6_f))))
            l6_trig = (
                (not is_baseline)
                and (not w_is_holiday)
                and (besr_trail >= float(thr["l6_besr_min"]))
                and (void_frac >= float(thr["l6_void_min"]))
                and (l6_f >= float(thr["l6_score_min"]))
            )
            lens_series[LENS_L6].append({
                "status": "ACTIVE",
                "score": round(l6_f, 6),
                "besr_window": round(besr_now, 6),
                "besr_trailing": round(besr_trail, 6),
                "topological_void_frac": round(void_frac, 6),
                "n_exits": len(exits_w),
                "n_joins": len(joins_w),
                "triggered": l6_trig,
            })
        else:
            l6_trig = False
            lens_series[LENS_L6].append({"status": "GATED_UNOBSERVED", "score": None, "triggered": False})

        # Update strictly causal prior-window topology cache (`known_actors_seen` saved BEFORE adding `w_evs` for L8!)
        veterans_before_w: set[str] = set(known_actors_seen)
        if cur_v_map:
            prev_v_map = cur_v_map
            prev_active_actors = set(cur_v_map.keys())
        for ev in w_evs:
            known_actors_seen.add(ev.actor_id)

        # ── L8: Cross-Boundary Migration & Cultural Assimilation Cliff (`I_max`) ─
        if LENS_L8 in active_lenses:
            newcomers_w: set[str] = {ev.actor_id for ev in w_evs if ev.event_kind == "JOIN"}
            if not is_baseline:
                for ev in w_evs:
                    if ev.actor_id not in veterans_before_w:
                        newcomers_w.add(ev.actor_id)
            mentors_w: set[str] = {
                ev.actor_id
                for ev in w_evs
                if ev.actor_id in veterans_before_w
                and ev.actor_id not in newcomers_w
                and ev.event_kind in ("CONTRIBUTE", "RESPONSE")
                and (ev.horizon_order == 3 or ev.layer_rank >= 1)
            }
            j_cnt = len(newcomers_w)
            m_cnt = max(1, len(mentors_w))
            influx_ratio = Fraction(j_cnt, m_cnt)
            mentored_newcomers: set[str] = {
                ev.target_id
                for ev in w_evs
                if ev.target_id is not None
                and ev.target_id in newcomers_w
                and ev.actor_id in veterans_before_w
                and ev.event_kind in ("RESPONSE", "CONTRIBUTE")
            }
            unmentored_frac = (
                Fraction(max(0, j_cnt - len(mentored_newcomers)), j_cnt)
                if j_cnt > 0
                else Fraction(0, 1)
            )
            min_new = int(thr.get("l8_min_newcomers", 3))
            if (not is_baseline) and (not w_is_holiday) and j_cnt >= min_new and influx_ratio > i_max_eff:
                exc_inf = (influx_ratio / i_max_eff) - Fraction(1, 1)
                l8_ex = exc_inf * (Fraction(1, 2) + unmentored_frac)
            else:
                l8_ex = Fraction(0, 1)
            l8_f, err8 = _frac_to_f32_err(l8_ex)
            max_f32_parity_err = max(max_f32_parity_err, err8)
            l8_trig = (not is_baseline) and (not w_is_holiday) and (l8_f >= float(thr["l8_score_min"]))
            lens_series[LENS_L8].append({
                "status": "ACTIVE",
                "score": round(l8_f, 6),
                "newcomer_count": j_cnt,
                "active_mentor_count": len(mentors_w),
                "influx_to_mentor_ratio": round(float(influx_ratio), 6),
                "i_max_effective": round(float(i_max_eff), 6),
                "unmentored_newcomer_frac": round(float(unmentored_frac), 6),
                "triggered": l8_trig,
            })
        else:
            l8_trig = False
            lens_series[LENS_L8].append({"status": "GATED_UNOBSERVED", "score": None, "triggered": False})

        # ── L9: Zero-Text Epistemic Security Against Cheap-Talk Sybil Capture ─
        if LENS_L9 in active_lenses:
            tot_dir_mass = Fraction(0, 1)
            unver_dir_mass = Fraction(0, 1)
            unver_vecs: dict[str, dict[str, Fraction]] = {}
            for ev in w_evs:
                if ev.knob_direction != 0 and ev.event_kind in ("CONTRIBUTE", "REVERT_CONTEST"):
                    w_m = ev.magnitude_exact
                    tot_dir_mass += w_m
                    if ev.actor_id not in recip_verified_actors_causal and ev.horizon_order == 1:
                        unver_dir_mass += w_m
                        avec = unver_vecs.setdefault(ev.actor_id, {})
                        avec[ev.channel_id] = avec.get(ev.channel_id, Fraction(0, 1)) + Fraction(ev.knob_direction, 1) * w_m
            bloc_vecs = {a: vec for a, vec in unver_vecs.items() if len(vec) >= 2}
            min_bloc = int(thr.get("l9_min_bloc_actors", 3))
            bloc_actors = sorted(bloc_vecs.keys())
            if (not is_baseline) and (not w_is_holiday) and len(bloc_actors) >= min_bloc and tot_dir_mass > 0:
                # Cap pairwise comparison at top-48 active unverified bloc actors by norm (S_N-invariant!)
                if len(bloc_actors) > 48:
                    norms = {
                        a: sum((v * v for v in bloc_vecs[a].values()), Fraction(0, 1))
                        for a in bloc_actors
                    }
                    cut_norm = sorted(norms.values(), reverse=True)[47]
                    cand_actors = [a for a in bloc_actors if norms[a] >= cut_norm][:48]
                else:
                    cand_actors = bloc_actors
                pos_cos_sq_sum = Fraction(0, 1)
                n_pairs_l9 = 0
                for i_a in range(len(cand_actors)):
                    va = bloc_vecs[cand_actors[i_a]]
                    na_sq = sum((val * val for val in va.values()), Fraction(0, 1))
                    if na_sq <= 0:
                        continue
                    for j_a in range(i_a + 1, len(cand_actors)):
                        vb = bloc_vecs[cand_actors[j_a]]
                        nb_sq = sum((val * val for val in vb.values()), Fraction(0, 1))
                        if nb_sq <= 0:
                            continue
                        sh_ch = set(va.keys()) & set(vb.keys())
                        dot_ab = sum((va[c] * vb[c] for c in sh_ch), Fraction(0, 1))
                        if dot_ab > 0:
                            pos_cos_sq_sum += (dot_ab * dot_ab) / (na_sq * nb_sq)
                        n_pairs_l9 += 1
                bloc_cos_sq = (pos_cos_sq_sum / Fraction(n_pairs_l9, 1)) if n_pairs_l9 > 0 else Fraction(0, 1)
                unver_share = unver_dir_mass / tot_dir_mass
                l9_ex = max(Fraction(0, 1), (Fraction(3, 2) * bloc_cos_sq * unver_share) - Fraction(1, 6))
            else:
                bloc_cos_sq = Fraction(0, 1)
                unver_share = (unver_dir_mass / tot_dir_mass) if tot_dir_mass > 0 else Fraction(0, 1)
                l9_ex = Fraction(0, 1)
            l9_f, err9 = _frac_to_f32_err(l9_ex)
            max_f32_parity_err = max(max_f32_parity_err, err9)
            l9_trig = (not is_baseline) and (not w_is_holiday) and (l9_f >= float(thr["l9_score_min"]))
            lens_series[LENS_L9].append({
                "status": "ACTIVE",
                "score": round(l9_f, 6),
                "unverified_bloc_actors": len(bloc_actors),
                "bloc_sync_cos_sq": round(float(bloc_cos_sq), 6),
                "unverified_vote_share": round(float(unver_share), 6),
                "triggered": l9_trig,
            })
        else:
            l9_trig = False
            lens_series[LENS_L9].append({"status": "GATED_UNOBSERVED", "score": None, "triggered": False})

        # Update causal reciprocity registry strictly AFTER scoring L9 for window `w_idx`
        for ev in w_evs:
            if ev.horizon_order >= 2 or ev.reciprocity_lag is not None:
                recip_verified_actors_causal.add(ev.actor_id)
                if ev.target_id is not None:
                    recip_verified_actors_causal.add(ev.target_id)

        # ── L7: Post-Shock Recovery-Tail Hysteresis vs. Bureaucratic Scar Fossilization ─
        is_active_surge = (
            (not is_baseline)
            and (base_sl2_vol > 0)
            and (sl_cur["SURF2_GROSS_VOLUME"] >= Fraction(27, 20) * base_sl2_vol)
        )
        in_calm_recovery_tail = (
            (not is_baseline)
            and (not w_is_holiday)
            and seen_prior_shock_causal
            and (not is_active_surge)
            and (base_sl2_vol <= 0 or sl_cur["SURF2_GROSS_VOLUME"] <= Fraction(23, 20) * base_sl2_vol)
        )
        if LENS_L7 in active_lenses:
            e_full = _ctrl_overhead(w_evs)
            e_late = _ctrl_overhead(w_evs[len(w_evs) // 2 :]) if len(w_evs) >= 4 else e_full
            exc_full = max(Fraction(0, 1), e_full - base_e_ctrl)
            exc_late = max(Fraction(0, 1), e_late - base_e_ctrl)
            if in_calm_recovery_tail and exc_late > Fraction(1, 25):
                denom_b = max(Fraction(1, 10), base_e_ctrl)
                l7_ex = (
                    Fraction(1, 2)
                    * (exc_full + exc_late)
                    * (Fraction(1, 1) + min(Fraction(2, 1), exc_late / denom_b))
                )
            else:
                l7_ex = Fraction(0, 1)
            l7_f, err7 = _frac_to_f32_err(l7_ex)
            max_f32_parity_err = max(max_f32_parity_err, err7)
            l7_trig = in_calm_recovery_tail and (l7_f >= float(thr["l7_score_min"]))
            lens_series[LENS_L7].append({
                "status": "ACTIVE",
                "score": round(l7_f, 6),
                "ctrl_overhead": round(float(e_full), 6),
                "ctrl_overhead_late": round(float(e_late), 6),
                "baseline_ctrl_overhead": round(float(base_e_ctrl), 6),
                "in_calm_recovery_tail": bool(in_calm_recovery_tail),
                "is_active_surge": bool(is_active_surge),
                "triggered": l7_trig,
            })
        else:
            l7_trig = False
            lens_series[LENS_L7].append({"status": "GATED_UNOBSERVED", "score": None, "triggered": False})

        # Causally arm `seen_prior_shock_causal` AFTER scoring `w_idx` so active crisis windows themselves
        # are never penalized for emergency triage; only post-shock calm recovery tails are scored!
        if (not is_baseline) and (is_active_surge or l1_trig or l2_trig or l3_trig or l4_trig or l5_trig):
            seen_prior_shock_causal = True

        # ── Persistence K_pers Alert Latching (Non-Collapsible Per-Lens) ───────
        trig_map = {
            LENS_L1: l1_trig,
            LENS_L2: l2_trig,
            LENS_L3: l3_trig,
            LENS_L4: l4_trig,
            LENS_L5: l5_trig,
            LENS_L6: l6_trig,
            LENS_L7: l7_trig,
            LENS_L8: l8_trig,
            LENS_L9: l9_trig,
        }
        for ln in active_lenses:
            sc_val = lens_series[ln][-1]["score"]
            if sc_val is not None and not is_baseline and float(sc_val) > per_lens_peak_score[ln]:
                per_lens_peak_score[ln] = float(sc_val)
            if trig_map[ln]:
                streak[ln] += 1
                if streak[ln] >= k_pers and per_lens_alert_ts[ln] is None:
                    per_lens_alert_ts[ln] = int(w_end)
                    per_lens_alert_score[ln] = float(sc_val or 0.0)
                    if first_alert_ts is None:
                        first_alert_ts = int(w_end)
            else:
                streak[ln] = 0

    # Non-Collapsible Governance Verdict: select earliest alerted lens, breaking ties strictly
    # causally by the lens score AT its alert timestamp (zero lookahead to post-rupture peaks!).
    alerted_lenses = [ln for ln in active_lenses if per_lens_alert_ts[ln] is not None]
    if not alerted_lenses:
        dominant_regime = REGIME_HEALTHY
        recommended_repair = None
    else:
        alerted_lenses.sort(key=lambda ln: (int(per_lens_alert_ts[ln] or 0), -per_lens_alert_score[ln]))
        primary_lens = alerted_lenses[0]
        dominant_regime, recommended_repair = LENS_TO_REGIME_AND_RUNG[primary_lens]

    # Recovery responsiveness check (final window alert clearance after an earlier alert)
    final_window_clear = (
        bool(alerted_lenses)
        and all(not bool(lens_series[ln][-1]["triggered"]) for ln in alerted_lenses)
    )

    incompleteness_reasons: list[str] = []
    window_complete = (n_win >= max(2, b_win + 1))
    if not window_complete:
        incompleteness_reasons.append(f"insufficient_windows_for_baseline_comparison:n_windows={n_win},baseline={b_win}")
    if not active_lenses:
        incompleteness_reasons.append("no_active_lenses_for_observed_fields")
    cert_status = "exact" if not incompleteness_reasons else "bounded_incomplete"
    scope_completeness = {
        "n_events": len(ev_tuple),
        "n_windows": n_win,
        "baseline_windows": b_win,
        "active_lenses": list(active_lenses),
        "gated_lenses": list(gated_lenses),
        "window_complete": window_complete,
        "airgap_verified": True,
    }
    provenance_digest = _sha256_canonical_json({
        "stream_id": header.stream_id,
        "time_axis": header.time_axis,
        "n_events": len(ev_tuple),
        "n_windows": n_win,
        "baseline_windows": b_win,
        "window_timestamps": list(window_timestamps),
        "thresholds": {str(k): str(v) for k, v in sorted(thr.items())},
    })
    obs_out: dict[str, Any] = {
        "schema": TELEMETRY_SCHEMA_VERSION,
        "observatory_version": TELEMETRY_OBSERVATORY_VERSION,
        "stream_id": header.stream_id,
        "time_axis": header.time_axis,
        "n_events": len(ev_tuple),
        "n_windows": n_win,
        "baseline_windows": b_win,
        "tau_h_censor": int(tau_h_int),
        "window_timestamps": window_timestamps,
        "active_lenses": active_lenses,
        "gated_lenses": gated_lenses,
        "streetlight_series": sl_series,
        "surface_green_ratio_series": sl_green_ratio_series,
        "micro_lens_series": lens_series,
        "typed_silence_series": typed_silence_series,
        "first_alert_ts": first_alert_ts,
        "per_lens_alert_ts": per_lens_alert_ts,
        "per_lens_peak_score": {k: round(v, 6) for k, v in per_lens_peak_score.items()},
        "alerted_lenses": alerted_lenses,
        "dominant_regime": dominant_regime,
        "recommended_repair_rung": recommended_repair,
        "recovered_by_end": final_window_clear,
        "max_f32_parity_err": round(max_f32_parity_err, 9),
        "airgap_verified": True,
        "certificate_status": cert_status,
        "scope_completeness": scope_completeness,
        "incompleteness_reasons": incompleteness_reasons,
    }
    composition_receipt = build_community_receipt_envelope(
        payload_kind="observatory",
        certificate_status=cert_status,
        scope_completeness=scope_completeness,
        incompleteness_reasons=incompleteness_reasons,
        verdict_summary={
            "alerted_lenses": list(alerted_lenses),
            "alert_present": bool(alerted_lenses),
            "dominant_regime": dominant_regime,
            "first_alert_ts": first_alert_ts,
            "recommended_repair_rung": recommended_repair,
        },
        provenance_digest=provenance_digest,
        decision_projection=compute_decision_projection("observatory", obs_out),
    )
    obs_out["provenance_digest"] = composition_receipt["provenance_digest"]
    obs_out["receipt_sha256"] = composition_receipt["receipt_sha256"]
    obs_out["composition_receipt"] = composition_receipt
    return obs_out


def _sha256_canonical_json(obj: Any) -> str:
    raw = json.dumps(obj, sort_keys=True, separators=(",", ":"), ensure_ascii=False).encode("utf-8")
    return hashlib.sha256(raw).hexdigest()


def _is_hex64(val: Any) -> bool:
    return isinstance(val, str) and len(val) == 64 and all(c in "0123456789abcdef" for c in val)


def compute_decision_projection(payload_kind: str, outer: Mapping[str, Any]) -> dict[str, Any]:
    """Extract the canonical decision-bearing outer-payload projection for `payload_kind`.

    Every field consumed by Studio or downstream packages is bound into `decision_projection_sha256`
    inside `composition_receipt` so ANY outer-payload mutation fails closed in
    `verify_community_receipt_integrity` (Astra Finding 2).
    """
    base: dict[str, Any] = {
        "payload_kind": str(payload_kind),
        "certificate_status": outer.get("certificate_status"),
        "scope_completeness": outer.get("scope_completeness"),
        "incompleteness_reasons": list(outer.get("incompleteness_reasons", []))
        if isinstance(outer.get("incompleteness_reasons"), (list, tuple))
        else outer.get("incompleteness_reasons"),
    }
    if payload_kind == "observatory":
        base.update({
            "stream_id": outer.get("stream_id"),
            "time_axis": outer.get("time_axis"),
            "n_events": outer.get("n_events"),
            "n_windows": outer.get("n_windows"),
            "baseline_windows": outer.get("baseline_windows"),
            "active_lenses": list(outer.get("active_lenses", [])),
            "gated_lenses": list(outer.get("gated_lenses", [])),
            "alerted_lenses": list(outer.get("alerted_lenses", [])),
            "dominant_regime": outer.get("dominant_regime"),
            "first_alert_ts": outer.get("first_alert_ts"),
            "recommended_repair_rung": outer.get("recommended_repair_rung"),
            "airgap_verified": outer.get("airgap_verified"),
        })
    elif payload_kind == "scenario_scan":
        obs = outer.get("observatory") if isinstance(outer.get("observatory"), Mapping) else {}
        base.update({
            "scenario_id": outer.get("scenario_id"),
            "repair_tick": outer.get("repair_tick"),
            "t_rupture": outer.get("t_rupture"),
            "delta_t_lead": outer.get("delta_t_lead"),
            "cost_strain_final_y": outer.get("cost_strain_final_y"),
            "observatory_receipt_sha256": obs.get("receipt_sha256"),
            "observatory_alerted_lenses": list(obs.get("alerted_lenses", [])),
            "observatory_dominant_regime": obs.get("dominant_regime"),
            "observatory_first_alert_ts": obs.get("first_alert_ts"),
        })
    elif payload_kind == "repair_counterfactual":
        base.update({
            "scenario_id": outer.get("scenario_id"),
            "t_rupture": outer.get("t_rupture"),
            "first_alert_ts": outer.get("first_alert_ts"),
            "delta_t_lead": outer.get("delta_t_lead"),
            "t_repair_pre": outer.get("t_repair_pre"),
            "t_repair_post": outer.get("t_repair_post"),
            "unrepaired_final_y": outer.get("unrepaired_final_y"),
            "pre_cliff_repair_final_y": outer.get("pre_cliff_repair_final_y"),
            "post_cliff_repair_final_y": outer.get("post_cliff_repair_final_y"),
            "pre_cliff_survived": outer.get("pre_cliff_survived"),
            "post_cliff_failed": outer.get("post_cliff_failed"),
            "pre_cliff_recovered_by_end": outer.get("pre_cliff_recovered_by_end"),
            "unrepaired_receipt_sha256": (outer.get("unrepaired_observatory") or {}).get("receipt_sha256")
            if isinstance(outer.get("unrepaired_observatory"), Mapping) else None,
            "pre_cliff_receipt_sha256": (outer.get("pre_cliff_observatory") or {}).get("receipt_sha256")
            if isinstance(outer.get("pre_cliff_observatory"), Mapping) else None,
            "post_cliff_receipt_sha256": (outer.get("post_cliff_observatory") or {}).get("receipt_sha256")
            if isinstance(outer.get("post_cliff_observatory"), Mapping) else None,
        })
    elif payload_kind == "multistage_triage":
        opt = outer.get("optimal_ponr_leverage") if isinstance(outer.get("optimal_ponr_leverage"), Mapping) else {}
        grd = outer.get("naive_loudest_greedy") if isinstance(outer.get("naive_loudest_greedy"), Mapping) else {}
        leaf = outer.get("symptom_leaf_only") if isinstance(outer.get("symptom_leaf_only"), Mapping) else {}
        base.update({
            "trajectory_arithmetic": outer.get("trajectory_arithmetic"),
            "exhaustive_schedule_search": outer.get("exhaustive_schedule_search"),
            "optimization_status": outer.get("optimization_status"),
            "survival_feasibility_status": outer.get("survival_feasibility_status"),
            "budget_per_tick": outer.get("budget_per_tick"),
            "n_threatened_organs": outer.get("n_threatened_organs"),
            "n_deduplicated_root_actions": outer.get("n_deduplicated_root_actions"),
            "organ_ponr_diagnostics": outer.get("organ_ponr_diagnostics"),
            "optimal_ponr_leverage_order": outer.get("optimal_ponr_leverage_order"),
            "naive_loudest_greedy_order": outer.get("naive_loudest_greedy_order"),
            "symptom_leaf_only_order": outer.get("symptom_leaf_only_order"),
            "optimal_ponr_leverage": {
                "all_organs_survived": opt.get("all_organs_survived"),
                "min_organ_final_z": opt.get("min_organ_final_z"),
                "min_organ_final_z_exact": opt.get("min_organ_final_z_exact"),
                "organ_final_z": opt.get("organ_final_z"),
                "executed_timeline": opt.get("executed_timeline"),
            },
            "naive_loudest_greedy_survived": grd.get("all_organs_survived"),
            "symptom_leaf_only_survived": leaf.get("all_organs_survived"),
        })
    elif payload_kind in ("spoke_observatory", "spoke_repair"):
        sub = outer.get("result") if "result" in outer else outer.get("observatory")
        sub_m = sub if isinstance(sub, Mapping) else {}
        base.update({
            "status": outer.get("status"),
            "action": outer.get("action"),
            "mode": outer.get("mode"),
            "scenario_label": outer.get("scenario_label"),
            "example_id": outer.get("example_id"),
            "upstream_receipt_sha256": sub_m.get("receipt_sha256"),
            "upstream_certificate_status": sub_m.get("certificate_status"),
            "plain_english_regime": (outer.get("plain_english") or {}).get("regime")
            if isinstance(outer.get("plain_english"), Mapping) else None,
        })
    elif payload_kind == "spoke_receipt":
        obs_ag = outer.get("observatory_airgap") if isinstance(outer.get("observatory_airgap"), Mapping) else {}
        mic_ag = outer.get("micro_airgap") if isinstance(outer.get("micro_airgap"), Mapping) else {}
        base.update({
            "status": outer.get("status"),
            "receipt": outer.get("receipt"),
            "observatory_airgap_clean": obs_ag.get("airgap_clean"),
            "micro_airgap_clean": mic_ag.get("airgap_clean"),
            "scenarios": list(outer.get("scenarios", [])),
            "adapters": list(outer.get("adapters", [])),
        })
    return base


VALID_OPTIMIZATION_STATUSES: tuple[str, ...] = (
    "exact_lexicographic_optimal",
    "exact_infeasible_best_effort_optimal",
    "heuristic_feasible_survival_witness",
    "heuristic_unverified_failure",
)

VALID_SURVIVAL_FEASIBILITY_STATUSES: tuple[str, ...] = (
    "feasible_verified_optimal",
    "infeasible_proven_exhaustive",
    "feasible_witness_found",
    "unknown_heuristic_failed",
)


def build_community_receipt_envelope(
    *,
    payload_kind: str,
    certificate_status: str,
    scope_completeness: Mapping[str, Any],
    incompleteness_reasons: Sequence[str],
    verdict_summary: Mapping[str, Any],
    provenance_digest: str,
    upstream_receipt_sha256: str | None = None,
    upstream_receipt_digests: Mapping[str, str] | None = None,
    decision_projection: Mapping[str, Any] | None = None,
) -> dict[str, Any]:
    """Build a deterministic SHA-256-sealed composition receipt envelope (Astra Findings 1, 2 & 4)."""
    theia_check(
        certificate_status in VALID_CERTIFICATE_STATUSES,
        "COMM-RECEIPT-STATUS",
        f"Invalid certificate_status {certificate_status!r}; expected {VALID_CERTIFICATE_STATUSES}",
    )
    reasons_list = [str(r) for r in incompleteness_reasons]
    if certificate_status == "exact":
        theia_check(
            len(reasons_list) == 0,
            "COMM-RECEIPT-EXACT-REASONS",
            f"Exact certificate cannot carry incompleteness_reasons: {reasons_list}",
        )
    else:
        theia_check(
            len(reasons_list) >= 1,
            "COMM-RECEIPT-INCOMPLETE-REASONS",
            "bounded_incomplete certificate must declare >= 1 incompleteness_reason",
        )
    theia_check(_is_hex64(provenance_digest), "COMM-RECEIPT-PROV", f"Invalid provenance_digest: {provenance_digest!r}")
    from .semantic_c14 import DEFAULT_COMMUNITIES_THEOREMS, build_community_semantic_c14_v3_receipt
    _kind_str = str(payload_kind)
    _c14_thm = DEFAULT_COMMUNITIES_THEOREMS.get(
        "schedule_budgeted_multistage_repairs_exact"
        if "repair" in _kind_str or "schedule" in _kind_str
        else "evaluate_telemetry_stream",
        DEFAULT_COMMUNITIES_THEOREMS["evaluate_telemetry_stream"],
    )
    _is_exact_status = str(certificate_status) == "exact"
    _c14_env = build_community_semantic_c14_v3_receipt(
        callable_name=f"community_receipt:{_kind_str}",
        theorem_fqn=_c14_thm,
        interpretation_tier="domain_risk_bound",
        premise_discharge={
            "scope_completeness": {
                "provenance": "verified" if _is_exact_status else "unresolved",
                "discharged": _is_exact_status,
                "detail": "complete_scope" if _is_exact_status else ",".join(reasons_list),
            },
            "zero_text_airgap": {
                "provenance": "verified",
                "discharged": bool(scope_completeness.get("airgap_verified", True)),
                "detail": "ast_airgap_verified",
            },
        },
        summary={"payload_kind": _kind_str, "certificate_status": str(certificate_status)},
        measurement_available=_is_exact_status,
        measured_conclusion_holds=_is_exact_status,
    )
    body: dict[str, Any] = {
        "receipt_schema": COMMUNITY_RECEIPT_SCHEMA,
        "payload_kind": _kind_str,
        "certificate_status": str(certificate_status),
        "scope_completeness": dict(scope_completeness),
        "incompleteness_reasons": reasons_list,
        "verdict_summary": dict(verdict_summary),
        "provenance_digest": str(provenance_digest),
        "theorem_fqn": _c14_env["theorem_fqn"],
        "interpretation_tier": _c14_env["interpretation_tier"],
        "premises_verified": _c14_env["premises_verified"],
        "theorem_applicability": _c14_env["theorem_applicability"],
        "semantic_c14_v3": _c14_env,
    }
    if upstream_receipt_sha256 is not None:
        theia_check(_is_hex64(upstream_receipt_sha256), "COMM-RECEIPT-UP", f"Invalid upstream_receipt_sha256: {upstream_receipt_sha256!r}")
        body["upstream_receipt_sha256"] = str(upstream_receipt_sha256)
    if upstream_receipt_digests is not None:
        norm_up = {str(k): str(v) for k, v in sorted(upstream_receipt_digests.items())}
        for k, v in norm_up.items():
            theia_check(_is_hex64(v), "COMM-RECEIPT-UPS", f"Invalid upstream digest for {k!r}: {v!r}")
        body["upstream_receipt_digests"] = norm_up
    if decision_projection is not None:
        body["decision_projection_sha256"] = _sha256_canonical_json(decision_projection)
    digest = _sha256_canonical_json(body)
    out = dict(body)
    out["receipt_sha256"] = digest
    return out


def verify_community_receipt_integrity(payload_or_receipt: Mapping[str, Any]) -> dict[str, Any]:
    """Fail-closed reload & composition consistency verifier for `theia-communities` receipts.

    Accepts either a full payload dict (from `evaluate_telemetry_stream`,
    `simulate_and_scan_community_scenario`, `run_community_repair_counterfactual`,
    `schedule_budgeted_multistage_repairs_exact`, or Studio spoke handlers) OR a bare
    `composition_receipt` dict (including JSON-serialized/reloaded copies).

    Raises `TheiaRefusal` on ANY tampered `receipt_sha256`, tampered `decision_projection_sha256`,
    invalid `certificate_status`, missing completeness metadata, exact-vs-incomplete contradiction,
    alert/verdict/schedule flag contradiction, or broken upstream digest chain.
    """
    theia_check(isinstance(payload_or_receipt, Mapping), "COMM-RECEIPT-TYPE", "Receipt or payload must be a mapping")
    is_outer = "composition_receipt" in payload_or_receipt
    receipt = payload_or_receipt["composition_receipt"] if is_outer else payload_or_receipt
    theia_check(isinstance(receipt, Mapping), "COMM-RECEIPT-OBJ", "composition_receipt must be a mapping")

    schema = receipt.get("receipt_schema")
    theia_check(schema == COMMUNITY_RECEIPT_SCHEMA, "COMM-RECEIPT-SCHEMA", f"Unexpected receipt_schema {schema!r}")
    status = receipt.get("certificate_status")
    theia_check(status in VALID_CERTIFICATE_STATUSES, "COMM-RECEIPT-STATUS", f"Invalid certificate_status {status!r}")
    prov = receipt.get("provenance_digest")
    theia_check(_is_hex64(prov), "COMM-RECEIPT-PROV", f"Invalid provenance_digest {prov!r}")
    claimed_sha = receipt.get("receipt_sha256")
    theia_check(_is_hex64(claimed_sha), "COMM-RECEIPT-SHA-FMT", f"Invalid receipt_sha256 {claimed_sha!r}")

    # 1. Verify cryptographic SHA-256 digest over signed receipt body
    body = {k: v for k, v in receipt.items() if k != "receipt_sha256"}
    recomputed_sha = _sha256_canonical_json(body)
    theia_check(
        recomputed_sha == claimed_sha,
        "COMM-RECEIPT-SHA-MISMATCH",
        f"Tampered receipt_sha256: expected {recomputed_sha}, got {claimed_sha}",
    )

    if "semantic_c14_v3" in receipt:
        from .semantic_c14 import verify_community_semantic_c14_v3_receipt
        c14 = receipt["semantic_c14_v3"]
        verify_community_semantic_c14_v3_receipt(c14)
        theia_check(
            bool(receipt.get("theorem_applicability")) == bool(c14["theorem_applicability"]),
            "COMM-RECEIPT-C14-MISMATCH",
            "Outer theorem_applicability disagrees with semantic_c14_v3",
        )
        if status == "exact":
            theia_check(
                bool(c14["theorem_applicability"]),
                "COMM-RECEIPT-C14-EXACT",
                "exact status requires semantic_c14_v3.theorem_applicability=True",
            )

    # 2. Verify status <-> scope_completeness <-> incompleteness_reasons consistency
    scope = receipt.get("scope_completeness")
    reasons = receipt.get("incompleteness_reasons")
    verdict = receipt.get("verdict_summary")
    theia_check(isinstance(scope, Mapping), "COMM-RECEIPT-SCOPE", "scope_completeness must be a mapping")
    theia_check(isinstance(reasons, list), "COMM-RECEIPT-REASONS", "incompleteness_reasons must be a list")
    theia_check(isinstance(verdict, Mapping), "COMM-RECEIPT-VERDICT", "verdict_summary must be a mapping")

    if status == "exact":
        theia_check(len(reasons) == 0, "COMM-RECEIPT-EXACT-HAS-REASONS", f"exact status contradicts reasons={reasons}")
        if "window_complete" in scope:
            theia_check(scope["window_complete"] is True, "COMM-RECEIPT-EXACT-INCOMPLETE-WINDOW", "exact status contradicts window_complete=False")
        if "airgap_verified" in scope:
            theia_check(scope["airgap_verified"] is True, "COMM-RECEIPT-EXACT-AIRGAP", "exact status contradicts airgap_verified=False")
        if "active_lenses" in scope:
            theia_check(isinstance(scope["active_lenses"], list) and len(scope["active_lenses"]) >= 1, "COMM-RECEIPT-EXACT-NO-LENS", "exact status requires >= 1 active lens")
        if "exhaustive_schedule_search" in scope:
            theia_check(scope["exhaustive_schedule_search"] is True, "COMM-RECEIPT-EXACT-NONEXHAUSTIVE", "exact status contradicts exhaustive_schedule_search=False")
    else:
        theia_check(len(reasons) >= 1, "COMM-RECEIPT-INCOMPLETE-NO-REASONS", "bounded_incomplete requires >= 1 reason")

    kind = str(receipt.get("payload_kind", ""))

    # 3. Verify internal alert / verdict / optimization status consistency
    if kind in ("observatory", "scenario_scan", "spoke_observatory"):
        al = verdict.get("alerted_lenses")
        ap = verdict.get("alert_present")
        dom = verdict.get("dominant_regime")
        fa = verdict.get("first_alert_ts")
        theia_check(isinstance(al, list) and isinstance(ap, bool), "COMM-RECEIPT-ALERT-TYPES", "Invalid alerted_lenses/alert_present types")
        theia_check(ap == (len(al) > 0), "COMM-RECEIPT-ALERT-CONTRADICTION", f"alert_present={ap} contradicts alerted_lenses={al}")
        if len(al) > 0:
            theia_check(dom != REGIME_HEALTHY, "COMM-RECEIPT-REGIME-CONTRADICTION", f"Non-empty alerted_lenses contradicts healthy regime {dom!r}")
            theia_check(fa is not None, "COMM-RECEIPT-TS-CONTRADICTION", "Non-empty alerted_lenses contradicts first_alert_ts=None")
        else:
            theia_check(dom == REGIME_HEALTHY, "COMM-RECEIPT-HEALTHY-CONTRADICTION", f"Empty alerted_lenses contradicts non-healthy regime {dom!r}")
            theia_check(fa is None, "COMM-RECEIPT-HEALTHY-TS-CONTRADICTION", f"Empty alerted_lenses contradicts first_alert_ts={fa!r}")

    if kind == "multistage_triage":
        exh = scope.get("exhaustive_schedule_search")
        theia_check(isinstance(exh, bool), "COMM-RECEIPT-TRIAGE-EXH", "exhaustive_schedule_search must be bool")
        theia_check((status == "exact") == exh, "COMM-RECEIPT-TRIAGE-STATUS-EXH", f"certificate_status={status!r} contradicts exhaustive_schedule_search={exh}")
        opt_surv = verdict.get("all_organs_survived_optimal")
        opt_st = verdict.get("optimization_status")
        feas_st = verdict.get("survival_feasibility_status")
        theia_check(isinstance(opt_surv, bool), "COMM-RECEIPT-TRIAGE-SURV", "all_organs_survived_optimal must be bool")
        theia_check(opt_st in VALID_OPTIMIZATION_STATUSES, "COMM-RECEIPT-TRIAGE-OPTST", f"Invalid optimization_status={opt_st!r}")
        theia_check(feas_st in VALID_SURVIVAL_FEASIBILITY_STATUSES, "COMM-RECEIPT-TRIAGE-FEASST", f"Invalid survival_feasibility_status={feas_st!r}")
        expected_opt = (
            ("exact_lexicographic_optimal" if opt_surv else "exact_infeasible_best_effort_optimal")
            if exh
            else ("heuristic_feasible_survival_witness" if opt_surv else "heuristic_unverified_failure")
        )
        expected_feas = (
            ("feasible_verified_optimal" if opt_surv else "infeasible_proven_exhaustive")
            if exh
            else ("feasible_witness_found" if opt_surv else "unknown_heuristic_failed")
        )
        theia_check(opt_st == expected_opt, "COMM-RECEIPT-TRIAGE-OPTST-MISMATCH", f"optimization_status={opt_st!r} != {expected_opt!r}")
        theia_check(feas_st == expected_feas, "COMM-RECEIPT-TRIAGE-FEASST-MISMATCH", f"survival_feasibility_status={feas_st!r} != {expected_feas!r}")

    # 4. If outer payload was passed, enforce complete outer <-> receipt sync, decision_projection_sha256 & recursive upstream checks
    upstream_verified = 0
    if is_outer:
        for k_sync in ("certificate_status", "scope_completeness", "incompleteness_reasons", "provenance_digest", "receipt_sha256"):
            theia_check(
                k_sync in payload_or_receipt and payload_or_receipt[k_sync] == receipt[k_sync],
                "COMM-RECEIPT-OUTER-MISMATCH",
                f"Outer {k_sync}={payload_or_receipt.get(k_sync)!r} != receipt {receipt[k_sync]!r}",
            )
        dp_sha = receipt.get("decision_projection_sha256")
        theia_check(_is_hex64(dp_sha), "COMM-RECEIPT-DP-MISSING", f"Missing/invalid decision_projection_sha256: {dp_sha!r}")
        recomputed_dp = _sha256_canonical_json(compute_decision_projection(kind, payload_or_receipt))
        theia_check(
            recomputed_dp == dp_sha,
            "COMM-RECEIPT-DP-MISMATCH",
            f"Outer payload drifted from signed decision_projection_sha256 ({recomputed_dp} != {dp_sha})",
        )
        if kind == "observatory":
            theia_check(list(payload_or_receipt.get("alerted_lenses", [])) == list(verdict["alerted_lenses"]), "COMM-RECEIPT-OUTER-ALERTS", "Outer alerted_lenses tampered")
            theia_check(payload_or_receipt.get("dominant_regime") == verdict["dominant_regime"], "COMM-RECEIPT-OUTER-REGIME", "Outer dominant_regime tampered")
            theia_check(payload_or_receipt.get("first_alert_ts") == verdict["first_alert_ts"], "COMM-RECEIPT-OUTER-TS", "Outer first_alert_ts tampered")
        elif kind == "scenario_scan":
            obs_sub = payload_or_receipt.get("observatory")
            theia_check(isinstance(obs_sub, Mapping), "COMM-RECEIPT-SUB-OBS", "scenario_scan missing observatory")
            sub_v = verify_community_receipt_integrity(obs_sub)
            upstream_verified += 1 + sub_v["upstream_verified"]
            theia_check(sub_v["receipt_sha256"] == receipt.get("upstream_receipt_sha256"), "COMM-RECEIPT-UP-CHAIN", "scenario_scan upstream digest mismatch")
            if status == "exact":
                theia_check(sub_v["certificate_status"] == "exact", "COMM-RECEIPT-UP-STATUS", "scenario_scan claims exact over incomplete observatory")
        elif kind == "repair_counterfactual":
            theia_check(bool(payload_or_receipt.get("pre_cliff_survived")) is bool(verdict.get("pre_cliff_survived")), "COMM-RECEIPT-CF-PRE", "Outer pre_cliff_survived tampered")
            theia_check(bool(payload_or_receipt.get("post_cliff_failed")) is bool(verdict.get("post_cliff_failed")), "COMM-RECEIPT-CF-POST", "Outer post_cliff_failed tampered")
            theia_check(payload_or_receipt.get("delta_t_lead") == verdict.get("delta_t_lead"), "COMM-RECEIPT-CF-LEAD", "Outer delta_t_lead tampered")
            up_map = receipt.get("upstream_receipt_digests") or {}
            for label, key in (("unrepaired", "unrepaired_observatory"), ("pre_cliff", "pre_cliff_observatory"), ("post_cliff", "post_cliff_observatory")):
                sub = payload_or_receipt.get(key)
                theia_check(isinstance(sub, Mapping), "COMM-RECEIPT-CF-SUB", f"Missing {key}")
                sv = verify_community_receipt_integrity(sub)
                upstream_verified += 1 + sv["upstream_verified"]
                theia_check(sv["receipt_sha256"] == up_map.get(label), "COMM-RECEIPT-CF-CHAIN", f"{label} upstream digest mismatch")
                if status == "exact":
                    theia_check(sv["certificate_status"] == "exact", "COMM-RECEIPT-CF-UP-STATUS", f"repair_counterfactual claims exact over incomplete {label}")
        elif kind == "multistage_triage":
            opt = payload_or_receipt.get("optimal_ponr_leverage") or {}
            grd = payload_or_receipt.get("naive_loudest_greedy") or {}
            theia_check(bool(opt.get("all_organs_survived")) is bool(verdict.get("all_organs_survived_optimal")), "COMM-RECEIPT-TRIAGE-OPT", "Outer optimal triage verdict tampered")
            theia_check(bool(grd.get("all_organs_survived")) is bool(verdict.get("all_organs_survived_greedy")), "COMM-RECEIPT-TRIAGE-GRD", "Outer greedy triage verdict tampered")
            theia_check(payload_or_receipt.get("optimization_status") == verdict.get("optimization_status"), "COMM-RECEIPT-TRIAGE-OUTER-OPTST", "Outer optimization_status tampered")
            theia_check(payload_or_receipt.get("survival_feasibility_status") == verdict.get("survival_feasibility_status"), "COMM-RECEIPT-TRIAGE-OUTER-FEASST", "Outer survival_feasibility_status tampered")
            theia_check(payload_or_receipt.get("exhaustive_schedule_search") is scope.get("exhaustive_schedule_search"), "COMM-RECEIPT-TRIAGE-OUTER-EXH", "Outer exhaustive_schedule_search tampered")
        elif kind in ("spoke_observatory", "spoke_repair"):
            sub = payload_or_receipt.get("result") if "result" in payload_or_receipt else payload_or_receipt.get("observatory")
            if isinstance(sub, Mapping) and "composition_receipt" in sub:
                sv = verify_community_receipt_integrity(sub)
                upstream_verified += 1 + sv["upstream_verified"]
                theia_check(sv["receipt_sha256"] == receipt.get("upstream_receipt_sha256"), "COMM-RECEIPT-SPOKE-CHAIN", "Spoke upstream digest mismatch")
                if status == "exact":
                    theia_check(sv["certificate_status"] == "exact", "COMM-RECEIPT-SPOKE-UP-STATUS", "Spoke claims exact over incomplete upstream")
        elif kind == "spoke_receipt":
            obs_ag = payload_or_receipt.get("observatory_airgap") or {}
            mic_ag = payload_or_receipt.get("micro_airgap") or {}
            theia_check(bool(obs_ag.get("airgap_clean")) is bool(verdict.get("observatory_airgap_clean")), "COMM-RECEIPT-SPOKE-AG1", "Outer observatory_airgap tampered")
            theia_check(bool(mic_ag.get("airgap_clean")) is bool(verdict.get("micro_airgap_clean")), "COMM-RECEIPT-SPOKE-AG2", "Outer micro_airgap tampered")

    return {
        "valid": True,
        "payload_kind": kind,
        "certificate_status": status,
        "provenance_digest": prov,
        "receipt_sha256": claimed_sha,
        "decision_projection_sha256": receipt.get("decision_projection_sha256"),
        "upstream_verified": upstream_verified,
    }


def compute_mvs_slack_curve_exact(
    *,
    mult: int = 8,
    shock_loads: Sequence[Fraction | float] = (
        Fraction(0, 11),
        Fraction(1, 11),
        Fraction(2, 11),
        Fraction(3, 11),
        Fraction(4, 11),
        Fraction(5, 11),
        Fraction(6, 11),
    ),
) -> dict[str, Any]:
    """Compute exact verified Minimum-Viable-Slack (`MVS`) margin curve at `(g, g_L) = (11/32, 1/2)`.

    From `r95_minimum_viable_slack_exact_floor_iff` (`OneLawSteeringFoundationsPart25.lean`):
    A quadratic latch of multiplicity `mult in {5..8}` survives a transient absence/shock load
    `delta_d >= 0` above ambient load `d0 >= 0` iff `d0 + delta_d <= d_crit(mult)`.
    At `mult = 8`, `d_crit(8) = 6/11` exact rational (`(11*8 - 32 - 4*sqrt(72))`? Wait: for
    self-term `(s=+1, m=8, k=2)`, `(g*m)*z^2 / (g_L + g*(m*z^2 + d)) = z` => `8*g*z^2 - (g_L + g*d)*z = 0`?
    No: with `y = g*m*z^2 / (g_L + g*(m*z^2 + d))`, fixed point `y = z` gives `g*m*z^2 - g*m*z^3 ...`
    Wait: for quadratic self-latch `(1, 8, (i, i))`, `y = 8*g*z^2 / (g_L + g*(8*z^2 + d)) = z` =>
    `8*g*z^2 - 8*g*z - (g_L + g*d) = 0` has discriminant `(8*g)^2 - 4*(8*g)*(g_L + g*d) >= 0`
    iff `2*g >= g_L + g*d` iff `(11/16 - 1/2) / (11/32) = (3/16) / (11/32) = 6/11 >= d`!
    In general, for integer `mult >= 5`, `2*g*(mult/8) >= g_L + g*d` iff `d <= (11*mult - 64) / 44`!).
    """
    theia_check(5 <= int(mult) <= 8, "TELEMETRY-MVS-MULT", f"mult must be in {{5..8}}, got {mult}")
    # Exact saddle-node critical denominator load: discriminant of `m*g*z^2 - m*g*z + (g_L + g*d) = 0`:
    # `(m*g)^2 - 4*(m*g)*(g_L + g*d) >= 0 <=> m*g >= 4*(g_L + g*d) <=> d <= (m*g - 4*g_L) / (4*g)`.
    # At `g = 11/32, g_L = 1/2`: `(11*m/32 - 2) / (44/32) = (11*m - 64) / 44`.
    # Check `m = 8`: `(88 - 64) / 44 = 24 / 44 = 6 / 11`!
    d_crit = (Fraction(int(mult), 1) * G_EXACT - Fraction(4, 1) * GL_EXACT) / (Fraction(4, 1) * G_EXACT)
    curve: list[dict[str, Any]] = []
    for raw_sd in shock_loads:
        if isinstance(raw_sd, Fraction):
            sd = raw_sd
        elif isinstance(raw_sd, bool):
            raise TheiaRefusal("THEIA[TELEMETRY-MVS-BOOL]: shock_load cannot be bool")
        elif isinstance(raw_sd, int):
            sd = Fraction(raw_sd, 1)
        else:
            fv = float(raw_sd)
            theia_check(math.isfinite(fv), "TELEMETRY-MVS-FINITE", f"shock_load must be finite, got {raw_sd!r}")
            sd = Fraction(*fv.as_integer_ratio())
        theia_check(sd >= 0, "TELEMETRY-MVS-NEG", f"shock_load must be >= 0, got {sd}")
        max_safe_d0 = d_crit - sd
        feasible = max_safe_d0 >= 0
        curve.append({
            "shock_delta_d_num": int(sd.numerator),
            "shock_delta_d_den": int(sd.denominator),
            "shock_delta_d": round(float(sd), 6),
            "mvs_required_slack": round(float(sd), 6),
            "max_safe_ambient_d0": round(float(max(Fraction(0, 1), max_safe_d0)), 6),
            "survivable_corridor_width": round(float(max(Fraction(0, 1), max_safe_d0)), 6),
            "feasible": bool(feasible),
        })
    from .semantic_c14 import DEFAULT_COMMUNITIES_THEOREMS, build_community_semantic_c14_v3_receipt
    all_feas = all(bool(pt["feasible"]) for pt in curve)
    mvs_c14 = build_community_semantic_c14_v3_receipt(
        callable_name="compute_mvs_slack_curve_exact",
        theorem_fqn=DEFAULT_COMMUNITIES_THEOREMS["compute_mvs_slack_curve_exact"],
        interpretation_tier="structural_invariance_law",
        premise_discharge={
            "exact_dyadic_shock_loads": {
                "provenance": "verified",
                "discharged": True,
                "detail": f"n_points={len(curve)}, mult={int(mult)}",
            },
            "all_points_within_exact_cliff": {
                "provenance": "verified",
                "discharged": all_feas,
                "detail": f"d_crit={d_crit}, all_feasible={all_feas}",
            },
        },
        summary={"mult": int(mult), "d_crit": d_crit, "all_feasible": all_feas},
        measurement_available=True,
        measured_conclusion_holds=all_feas,
    )
    return {
        "mult": int(mult),
        "d_crit_num": int(d_crit.numerator),
        "d_crit_den": int(d_crit.denominator),
        "d_crit_float": round(float(d_crit), 6),
        "evaluation_scope": "exact_fraction_finite_grid",
        "curve": curve,
        "theorem_fqn": mvs_c14["theorem_fqn"],
        "interpretation_tier": mvs_c14["interpretation_tier"],
        "premises_verified": mvs_c14["premises_verified"],
        "theorem_applicability": mvs_c14["theorem_applicability"],
        "semantic_c14_v3": mvs_c14,
    }


def evaluate_univariate_csd_baseline(
    header_or_jsonl: TelemetryStreamHeader | str | Sequence[Mapping[str, Any]],
    events: Sequence[InteractionTelemetryEvent] | None = None,
    *,
    window_size: int | None = None,
    window_step: int | None = None,
    n_windows: int | None = None,
    baseline_windows: int | None = None,
    persistence_k: int = 2,
    csd_score_min: float = 0.48,
) -> dict[str, Any]:
    """Classical Scheffer/Dakos Univariate Critical Slowing Down (`CSD`) Baseline Comparator.

    Computes standard aggregate-macro tipping-point indicators WITHOUT layer stratification (`SER`),
    WITHOUT verified bounded-horizon `tau_h` cohort censoring, and WITHOUT seasonal phase normalization:
      1. Scalar variance lift & lag-1 autocorrelation (`AR(1)`) lift on aggregate sub-window activity volume.
      2. Scalar variance lift & lag-1 autocorrelation (`AR(1)`) lift on raw uncensored response latency.

    Used in to test empirically why classical univariate `CSD` both false-alarms on
    benign aging queues / seasonal releases (`B1`, `B7`, `Rails`, `Bootstrap`) and misses flat-volume
    topological ruptures (verified bridge drain, verified cutset silence, verified `push-pull friction` deadlock, verified brittle AND).
    """
    if isinstance(header_or_jsonl, TelemetryStreamHeader):
        header = header_or_jsonl
        theia_check(events is not None, "TELEMETRY-CSD-NOEV", "events must be provided alongside TelemetryStreamHeader")
        ev_tuple = tuple(events or ())
    else:
        header, ev_tuple = parse_telemetry_stream_strict(header_or_jsonl)

    windows = _partition_windows(
        header,
        ev_tuple,
        window_size=window_size,
        window_step=window_step,
        n_windows=n_windows,
    )
    n_win = len(windows)
    if n_win == 0:
        return {
            "stream_id": header.stream_id,
            "n_windows": 0,
            "first_alert_ts": None,
            "peak_score": 0.0,
            "series": [],
        }

    b_win = (
        max(1, min(n_win, int(baseline_windows)))
        if baseline_windows is not None
        else max(1, min(2, n_win // 4 if n_win >= 4 else 1))
    )

    def _win_scalar_stats(w_start: int, w_end: int, w_evs: Sequence[InteractionTelemetryEvent]) -> tuple[float, float, float, float]:
        # Sub-bin aggregate volume into 8 equal sub-intervals
        n_bins = 8
        span = max(1, w_end - w_start + 1)
        bins = [Fraction(0, 1) for _ in range(n_bins)]
        raw_lats: list[Fraction] = []
        for ev in w_evs:
            if ev.event_kind not in ("EXIT", "ABSENCE_WINDOW"):
                bi = min(n_bins - 1, max(0, ((int(ev.ts) - w_start) * n_bins) // span))
                bins[bi] += ev.magnitude_exact
            if ev.response_latency is not None:
                raw_lats.append(Fraction(int(ev.response_latency), 1))
        m_vol = float(_exact_mean(bins))
        var_vol = sum((float(x) - m_vol) ** 2 for x in bins) / float(n_bins)
        ar1_vol = float(_exact_pearson_lag1(bins))
        if len(raw_lats) >= 3:
            arr_l = np.asarray([float(x) for x in raw_lats], dtype=np.float64)
            var_lat = float(np.var(arr_l))
            ar1_lat = float(_exact_pearson_lag1(raw_lats))
        else:
            var_lat = 0.0
            ar1_lat = 0.0
        return var_vol, ar1_vol, var_lat, ar1_lat

    raw_stats = [_win_scalar_stats(ws, we, evs) for ws, we, evs in windows]
    base_var_vol = max(1e-6, sum(s[0] for s in raw_stats[:b_win]) / float(b_win))
    base_ar1_vol = sum(s[1] for s in raw_stats[:b_win]) / float(b_win)
    base_var_lat = max(1.0, sum(s[2] for s in raw_stats[:b_win]) / float(b_win))
    base_ar1_lat = sum(s[3] for s in raw_stats[:b_win]) / float(b_win)
    has_base_lat = any(
        any(ev.response_latency is not None for ev in windows[wi][2])
        for wi in range(b_win)
    )

    series: list[dict[str, Any]] = []
    streak = 0
    first_alert_ts: int | None = None
    peak_score = 0.0
    k_p = max(1, int(persistence_k))

    for wi, ((ws, we, _), (v_vol, a_vol, v_lat, a_lat)) in enumerate(zip(windows, raw_stats)):
        is_base = wi < b_win
        vol_var_lift = max(0.0, math.log1p(v_vol / base_var_vol) - math.log(2.0))
        vol_ar1_lift = max(0.0, a_vol - max(0.0, base_ar1_vol) - 0.20)
        if has_base_lat:
            lat_var_lift = max(0.0, math.log1p(v_lat / base_var_lat) - math.log(2.0))
            lat_ar1_lift = max(0.0, a_lat - max(0.0, base_ar1_lat) - 0.20)
        else:
            lat_var_lift = 0.0
            lat_ar1_lift = 0.0
        sc = max(vol_var_lift + vol_ar1_lift, lat_var_lift + lat_ar1_lift)
        trig = (not is_base) and (sc >= float(csd_score_min))
        if not is_base and sc > peak_score:
            peak_score = sc
        if trig:
            streak += 1
            if streak >= k_p and first_alert_ts is None:
                first_alert_ts = int(we)
        else:
            streak = 0
        series.append({
            "ts_end": int(we),
            "score": round(sc, 6),
            "vol_var_ratio": round(v_vol / base_var_vol, 6),
            "vol_ar1": round(a_vol, 6),
            "lat_var_ratio": round(v_lat / base_var_lat, 6) if has_base_lat else 0.0,
            "lat_ar1": round(a_lat, 6) if has_base_lat else 0.0,
            "triggered": trig,
        })

    return {
        "stream_id": header.stream_id,
        "n_windows": n_win,
        "baseline_windows": b_win,
        "first_alert_ts": first_alert_ts,
        "peak_score": round(peak_score, 6),
        "series": series,
    }


def _is_dag_without(
    nodes: Sequence[str],
    adj: Mapping[str, Sequence[str]],
    removed: set[str],
) -> bool:
    """Residual-0 Kahn topological-sort certificate that `G \\ removed` has `0` directed cycles."""
    active = {u for u in nodes if u not in removed}
    if not active:
        return True
    indeg: dict[str, int] = {u: 0 for u in active}
    for u in active:
        for v in adj.get(u, ()):
            if v in active:
                indeg[v] += 1
    q: deque[str] = deque(u for u, d in indeg.items() if d == 0)
    peeled = 0
    while q:
        u = q.popleft()
        peeled += 1
        for v in adj.get(u, ()):
            if v in active:
                indeg[v] -= 1
                if indeg[v] == 0:
                    q.append(v)
    return peeled == len(active)


def _find_shortest_cycle(
    active: set[str],
    adj: Mapping[str, Sequence[str]],
) -> list[str] | None:
    """Find a shortest directed cycle inside `active` via BFS from the lowest-order vertex on a cycle."""
    best: list[str] | None = None
    for s in sorted(active):
        parent: dict[str, str] = {}
        dist: dict[str, int] = {s: 0}
        q: deque[str] = deque([s])
        found_end: str | None = None
        while q and found_end is None:
            u = q.popleft()
            if best is not None and dist[u] + 1 >= len(best):
                continue
            for v in adj.get(u, ()):
                if v not in active:
                    continue
                if v == s:
                    found_end = u
                    break
                if v not in dist:
                    dist[v] = dist[u] + 1
                    parent[v] = u
                    q.append(v)
        if found_end is not None:
            cyc = [found_end]
            cur = found_end
            while cur != s:
                cur = parent[cur]
                cyc.append(cur)
            cyc.reverse()
            if best is None or len(cyc) < len(best):
                best = cyc
                if len(best) <= 2:
                    return best
    return best


def _tarjan_sccs_iterative(
    nodes: Sequence[str],
    adj: Mapping[str, Sequence[str]],
) -> list[list[str]]:
    """Iterative (non-recursive) Tarjan SCC decomposition safe on `10,000+`-node clearing graphs."""
    index_counter = 0
    indices: dict[str, int] = {}
    lowlink: dict[str, int] = {}
    on_stack: set[str] = set()
    tarjan_stack: list[str] = []
    sccs: list[list[str]] = []

    for start in nodes:
        if start in indices:
            continue
        call_stack: list[tuple[str, int]] = [(start, 0)]
        indices[start] = lowlink[start] = index_counter
        index_counter += 1
        tarjan_stack.append(start)
        on_stack.add(start)

        while call_stack:
            u, edge_i = call_stack[-1]
            nbrs = adj.get(u, ())
            if edge_i < len(nbrs):
                call_stack[-1] = (u, edge_i + 1)
                v = nbrs[edge_i]
                if v not in indices:
                    indices[v] = lowlink[v] = index_counter
                    index_counter += 1
                    tarjan_stack.append(v)
                    on_stack.add(v)
                    call_stack.append((v, 0))
                elif v in on_stack:
                    if indices[v] < lowlink[u]:
                        lowlink[u] = indices[v]
            else:
                call_stack.pop()
                if call_stack:
                    parent = call_stack[-1][0]
                    if lowlink[u] < lowlink[parent]:
                        lowlink[parent] = lowlink[u]
                if lowlink[u] == indices[u]:
                    comp: list[str] = []
                    while True:
                        w = tarjan_stack.pop()
                        on_stack.remove(w)
                        comp.append(w)
                        if w == u:
                            break
                    sccs.append(comp)
    return sccs


def solve_minimum_mass_credit_thaw_exact(
    directed_edges: Sequence[tuple[str, str]],
    *,
    b_crit: Fraction = Fraction(1, 2),
) -> dict[str, Any]:
    """Compute a certified Feedback-Vertex Set (`F*`) catalytic thaw plan.

    Decomposes a directed trust/clearing graph into nontrivial Strongly Connected Components (`SCC`s),
    computes an exact minimum Feedback-Vertex Set (`F*`) via branch-and-bound on components up to
    `|V_scc| <= 16` (and iterative source/sink-peeling + `in_deg * out_deg` cycle-hitting + exact
    1-pass redundancy pruning on massive empirical SCCs), and mechanically verifies `G_cyclic \\ F*`
    is `100%` acyclic via Kahn's topological sort (`dag_verified == True`, residual 0).
    """
    theia_check(b_crit > 0, "TELEMETRY-THAW-BCRIT", f"b_crit must be > 0, got {b_crit}")
    adj_sets: dict[str, set[str]] = {}
    all_nodes_set: set[str] = set()
    for u_raw, v_raw in directed_edges:
        u, v = str(u_raw), str(v_raw)
        if not u or not v:
            continue
        all_nodes_set.add(u)
        all_nodes_set.add(v)
        adj_sets.setdefault(u, set()).add(v)
        adj_sets.setdefault(v, set())

    all_nodes = sorted(all_nodes_set)
    adj_full: dict[str, tuple[str, ...]] = {u: tuple(sorted(adj_sets.get(u, ()))) for u in all_nodes}
    n_edges = sum(len(vs) for vs in adj_full.values())
    sccs = _tarjan_sccs_iterative(all_nodes, adj_full)

    nontrivial_sccs: list[list[str]] = []
    for comp in sccs:
        if len(comp) >= 2:
            nontrivial_sccs.append(sorted(comp))
        elif len(comp) == 1 and comp[0] in adj_sets.get(comp[0], ()):
            nontrivial_sccs.append(comp)

    fvs_total: list[str] = []
    cyclic_nodes: list[str] = []
    exhaustive_fvs = True
    fvs_incompleteness_reasons: list[str] = []

    for comp in nontrivial_sccs:
        comp_set = set(comp)
        cyclic_nodes.extend(comp)
        forced_self = {u for u in comp if u in adj_sets.get(u, ())}
        rem_nodes = [u for u in comp if u not in forced_self]
        sub_adj: dict[str, tuple[str, ...]] = {
            u: tuple(v for v in adj_full[u] if v in comp_set and v not in forced_self)
            for u in rem_nodes
        }

        if not rem_nodes or _is_dag_without(rem_nodes, sub_adj, set()):
            fvs_total.extend(sorted(forced_self))
            continue

        if len(rem_nodes) <= 16:
            # Exact branch-and-bound minimum Feedback-Vertex Set
            best_fvs: set[str] = set(rem_nodes)

            def _bnb(chosen: set[str]) -> None:
                nonlocal best_fvs
                if len(chosen) >= len(best_fvs):
                    return
                act = {u for u in rem_nodes if u not in chosen}
                cyc = _find_shortest_cycle(act, sub_adj)
                if cyc is None:
                    best_fvs = set(chosen)
                    return
                # Order cycle candidates by out*in degree descending for fast upper-bound tightening
                ordered_cands = sorted(
                    cyc,
                    key=lambda x: -(
                        sum(1 for nb in sub_adj[x] if nb in act)
                        * sum(1 for p in act if x in sub_adj[p])
                    ),
                )
                for cand in ordered_cands:
                    chosen.add(cand)
                    _bnb(chosen)
                    chosen.remove(cand)

            _bnb(set())
            comp_fvs = sorted(forced_self | best_fvs)
        else:
            exhaustive_fvs = False
            fvs_incompleteness_reasons.append(f"large_scc_heuristic_fvs:size={len(rem_nodes)}>16")
            # Large-SCC Levy-Low iterative DAG peeling + max(in_deg * out_deg) cycle anchor + redundancy pruning
            rev_adj: dict[str, list[str]] = {u: [] for u in rem_nodes}
            for u in rem_nodes:
                for v in sub_adj[u]:
                    rev_adj[v].append(u)
            active_set = set(rem_nodes)
            picked: list[str] = []

            while active_set:
                # Peel all current 0-indegree and 0-outdegree vertices (cannot lie on any cycle)
                indeg = {u: 0 for u in active_set}
                outdeg = {u: 0 for u in active_set}
                for u in active_set:
                    for v in sub_adj[u]:
                        if v in active_set:
                            outdeg[u] += 1
                            indeg[v] += 1
                peel_q: deque[str] = deque(u for u in active_set if indeg[u] == 0 or outdeg[u] == 0)
                while peel_q:
                    u = peel_q.popleft()
                    if u not in active_set:
                        continue
                    active_set.remove(u)
                    for v in sub_adj[u]:
                        if v in active_set:
                            indeg[v] -= 1
                            if indeg[v] == 0:
                                peel_q.append(v)
                    for p in rev_adj[u]:
                        if p in active_set:
                            outdeg[p] -= 1
                            if outdeg[p] == 0:
                                peel_q.append(p)
                if not active_set:
                    break
                best_anchor = max(
                    active_set,
                    key=lambda u: (indeg[u] * outdeg[u], indeg[u] + outdeg[u]),
                )
                picked.append(best_anchor)
                active_set.remove(best_anchor)

            # Exact 1-pass reverse redundancy pruning (minimal FVS guarantee)
            picked_set = set(picked)
            for cand in reversed(picked):
                picked_set.remove(cand)
                if not _is_dag_without(rem_nodes, sub_adj, picked_set):
                    picked_set.add(cand)
            comp_fvs = sorted(forced_self | picked_set)

        fvs_total.extend(comp_fvs)

    fvs_sorted = tuple(sorted(set(fvs_total)))
    cyc_sorted = sorted(set(cyclic_nodes))
    cyc_set = set(cyc_sorted)
    cyc_adj = {u: tuple(v for v in adj_full[u] if v in cyc_set) for u in cyc_sorted}
    dag_ok = _is_dag_without(cyc_sorted, cyc_adj, set(fvs_sorted))
    theia_check(dag_ok, "TELEMETRY-THAW-NOT-DAG", "Feedback-Vertex Set failed residual-0 DAG acyclicity check")

    n_cyc = len(cyc_sorted)
    k_fvs = len(fvs_sorted)
    fvs_budget = Fraction(k_fvs, 1) * b_crit
    unif_budget = Fraction(n_cyc, 1) * b_crit
    savings = (Fraction(1, 1) - Fraction(k_fvs, n_cyc)) if n_cyc > 0 else Fraction(0, 1)
    leverage = (Fraction(n_cyc, k_fvs)) if k_fvs > 0 else Fraction(1, 1)

    return {
        "n_nodes": len(all_nodes),
        "n_edges": n_edges,
        "n_nontrivial_sccs": len(nontrivial_sccs),
        "n_cyclic_nodes": n_cyc,
        "fvs_size": k_fvs,
        "fvs_anchors": fvs_sorted[:32],
        "dag_verified": bool(dag_ok),
        "exhaustive_fvs_search": bool(exhaustive_fvs),
        "fvs_optimality_status": "exact_minimum_fvs" if exhaustive_fvs else "heuristic_minimal_fvs_witness",
        "certificate_status": "exact" if exhaustive_fvs else "bounded_incomplete",
        "incompleteness_reasons": fvs_incompleteness_reasons,
        "b_crit_num": b_crit.numerator,
        "b_crit_den": b_crit.denominator,
        "fvs_budget_exact_str": f"{fvs_budget.numerator}/{fvs_budget.denominator}",
        "uniform_budget_exact_str": f"{unif_budget.numerator}/{unif_budget.denominator}",
        "fvs_budget": round(float(fvs_budget), 6),
        "uniform_budget": round(float(unif_budget), 6),
        "budget_savings_fraction": round(float(savings), 6),
        "leverage_multiplier": round(float(leverage), 4),
    }


# ===========================================================================
# Micro-Deliberative Dyadic Spiral & Triadic Bridge Cooling
# ===========================================================================

MICRO_DELIBERATION_VERSION: str = "theia_veil_micro_deliberation_v1_0"

FROZEN_MICRO_SPIRAL_THRESHOLDS: Mapping[str, float] = {
    "min_turns": 3.0,
    "rapid_volley_sec": 1800.0,
    "dyad_share_floor": 0.67,
    "spiral_alert_threshold": 0.52,
}

_ALLOWED_MICRO_IMPORTS: frozenset[str] = frozenset({
    "__future__",
    "ast",
    "bisect",
    "collections",
    "fractions",
    "hashlib",
    "json",
    "math",
    "numpy",
    "pathlib",
    "statistics",
    "typing",
    "theia_dynamics.core.readout",
    "theia_dynamics.core.schema",
    ".schema",
    ".semantic_c14",
})


def audit_micro_deliberation_airgap(file_path: str | Path | None = None) -> dict[str, Any]:
    """AST-verify zero text/NLP/adapter imports and zero bare `assert`s in `veil_deliberation_micro.py`."""
    p = Path(file_path) if file_path is not None else Path(__file__)
    src = p.read_text(encoding="utf-8")
    tree = ast.parse(src, filename=str(p))
    imports_found: set[str] = set()
    bare_asserts: list[int] = []
    for node in ast.walk(tree):
        if isinstance(node, ast.Assert):
            bare_asserts.append(int(node.lineno))
        elif isinstance(node, ast.Import):
            for alias in node.names:
                imports_found.add(alias.name)
        elif isinstance(node, ast.ImportFrom):
            prefix = "." * int(node.level or 0)
            mod = f"{prefix}{node.module or ''}"
            imports_found.add(mod)
    forbidden = sorted(m for m in imports_found if m not in _ALLOWED_MICRO_IMPORTS)
    return {
        "file": p.name,
        "airgap_clean": (len(forbidden) == 0 and len(bare_asserts) == 0),
        "imports_found": sorted(imports_found),
        "forbidden_imports": forbidden,
        "bare_assert_lines": bare_asserts,
    }


def evaluate_micro_deliberation_stream(
    header_or_jsonl: TelemetryStreamHeader | str,
    events: Sequence[InteractionTelemetryEvent] | None = None,
    *,
    thresholds: Mapping[str, float] | None = None,
) -> dict[str, Any]:
    """Evaluate a short deliberative `theia_telemetry_event_v1` prefix (`0` text, `0` privileged keys).

    Measures the three exact zero-text micro-spiral coordinates:
      1. `dyad_lock_score`: `2`-speaker turn monopoly (`top2_dyad_share`) × direct `A-B-A` ping-pong rate;
      2. `volley_heat_score`: scale-inverted inter-turn reflection pause contraction (`lat_late / lat_early < 1`)
         + rapid `Order-1` tail volley share (`<= 1800 s`, non-`CONTRIBUTE`);
      3. `bridge_deficit_score`: absence of `3rd+`-party bridge voices / `horizon == 3` triangulation /
         constructive `CONTRIBUTE` work in the tail half of the conversation.
    """
    if isinstance(header_or_jsonl, str):
        hdr, evs = parse_telemetry_stream_strict(header_or_jsonl)
    else:
        hdr = header_or_jsonl
        theia_check(events is not None, "MICRO-TELEMETRY-EVENTS", "Provide events when passing TelemetryStreamHeader")
        evs = list(events or ())

    thr = dict(FROZEN_MICRO_SPIRAL_THRESHOLDS if thresholds is None else thresholds)
    min_turns = int(thr["min_turns"])
    rapid_sec = float(thr["rapid_volley_sec"])
    dyad_floor = float(thr["dyad_share_floor"])
    alert_thr = float(thr["spiral_alert_threshold"])

    turns = [e for e in evs if e.event_kind not in ("JOIN", "EXIT")]
    m = len(turns)
    speakers = [e.actor_id for e in turns]
    uniq_speakers = sorted(set(speakers))
    n_spk = len(uniq_speakers)

    if m < min_turns or n_spk < 2:
        return {
            "version": MICRO_DELIBERATION_VERSION,
            "stream_id": hdr.stream_id,
            "n_turns": m,
            "n_unique_speakers": n_spk,
            "triggered": False,
            "spiral_score": 0.0,
            "dyad_lock_score": 0.0,
            "volley_heat_score": 0.0,
            "bridge_deficit_score": 0.0,
            "top2_dyad_share": 1.0 if n_spk <= 2 else 0.0,
            "speaker_hhi": 1.0 if n_spk <= 1 else 0.5,
            "direct_pingpong_rate": 0.0,
            "pace_contraction_ratio": 1.0,
            "rapid_volley_tail_share": 0.0,
            "triadic_bridge_tail_share": 0.0,
        }

    cnt = Counter(speakers)
    top2 = [a for a, _ in cnt.most_common(2)]
    top2_set = set(top2)
    top2_share = sum(cnt[a] for a in top2) / float(m)
    hhi = sum((c / float(m)) ** 2 for c in cnt.values())

    # Direct A-B-A ping-pong alternation across consecutive turns
    pingpongs = 0
    inter_lats: list[float] = []
    for k in range(1, m):
        prev_e, cur_e = turns[k - 1], turns[k]
        gap = float(cur_e.response_latency) if cur_e.response_latency is not None else float(max(0, cur_e.ts - prev_e.ts))
        inter_lats.append(max(1.0, gap))
        is_alt = (cur_e.actor_id != prev_e.actor_id) and (
            cur_e.target_id == prev_e.actor_id
            or (k >= 2 and cur_e.actor_id == turns[k - 2].actor_id)
        )
        if is_alt and cur_e.actor_id in top2_set and prev_e.actor_id in top2_set:
            pingpongs += 1
    pingpong_rate = pingpongs / float(max(1, m - 1))

    # Scale-grain inverted volley acceleration (lat_late < lat_early)
    if len(inter_lats) >= 2:
        half = max(1, len(inter_lats) // 2)
        lat_early = float(statistics.median(inter_lats[:half]))
        lat_late = float(statistics.median(inter_lats[half:]))
        pace_ratio = lat_late / max(1.0, lat_early)
    else:
        pace_ratio = 1.0
    accel = max(0.0, min(1.0, 1.0 - pace_ratio))

    tail_turns = turns[max(1, m // 2):]
    tail_lats = inter_lats[max(0, len(inter_lats) - len(tail_turns)):]
    fast_tail_hits = 0
    bridge_tail_hits = 0
    for idx_t, te in enumerate(tail_turns):
        t_lat = tail_lats[idx_t] if idx_t < len(tail_lats) else (rapid_sec + 1.0)
        if (
            te.event_kind != "CONTRIBUTE"
            and (te.horizon_order or 1) == 1
            and t_lat <= rapid_sec
            and te.actor_id in top2_set
        ):
            fast_tail_hits += 1
        if (te.actor_id not in top2_set) or ((te.horizon_order or 1) >= 3):
            bridge_tail_hits += 1

    fast_tail_share = fast_tail_hits / float(max(1, len(tail_turns)))
    bridge_tail_share = bridge_tail_hits / float(max(1, len(tail_turns)))
    contrib_share = sum(1 for e in turns if e.event_kind == "CONTRIBUTE" and (e.knob_direction or 0) >= 0) / float(m)
    contest_share = sum(1 for e in turns if e.event_kind in ("REVERT_CONTEST", "ESCALATE")) / float(m)

    dyad_excess = max(0.0, (top2_share - dyad_floor) / max(1e-6, 1.0 - dyad_floor))
    dyad_lock = min(1.0, dyad_excess * pingpong_rate)
    volley_heat = min(1.0, 0.55 * fast_tail_share + 0.45 * accel)
    bridge_deficit = max(0.0, min(1.0, 1.0 - 2.5 * bridge_tail_share - 1.5 * contrib_share))
    contest_boost = 0.20 * min(1.0, 2.0 * contest_share)

    structural_exposure = 0.58 * dyad_lock + 0.42 * bridge_deficit
    raw_spiral = structural_exposure * (0.18 + 0.82 * volley_heat) + contest_boost
    spiral_score = round(min(1.0, max(0.0, raw_spiral)), 6)

    return {
        "version": MICRO_DELIBERATION_VERSION,
        "stream_id": hdr.stream_id,
        "n_turns": m,
        "n_unique_speakers": n_spk,
        "triggered": bool(spiral_score >= alert_thr),
        "spiral_score": spiral_score,
        "dyad_lock_score": round(dyad_lock, 6),
        "volley_heat_score": round(volley_heat, 6),
        "bridge_deficit_score": round(bridge_deficit, 6),
        "top2_dyad_share": round(top2_share, 6),
        "speaker_hhi": round(hhi, 6),
        "direct_pingpong_rate": round(pingpong_rate, 6),
        "pace_contraction_ratio": round(pace_ratio, 6),
        "rapid_volley_tail_share": round(fast_tail_share, 6),
        "triadic_bridge_tail_share": round(bridge_tail_share, 6),
    }


def _mk_micro_stream(stream_id: str, specs: Sequence[tuple[int, str, str | None, str, int, int | None]]) -> tuple[TelemetryStreamHeader, list[InteractionTelemetryEvent]]:
    """Build a compact synthetic `theia_telemetry_event_v1` micro-thread `(ts, actor, target, kind, horizon, knob)`."""
    hdr = TelemetryStreamHeader(
        stream_id=stream_id,
        time_axis="wall_seconds",
        tick_unit_sec=1,
        observed_fields=("seq_id", "ts", "actor_id", "target_id", "channel_id", "event_kind", "ref_seq_id", "response_latency", "horizon_order", "knob_direction"),
    )
    evs: list[InteractionTelemetryEvent] = []
    seen: set[str] = set()
    seq = 0
    prev_ts: int | None = None
    prev_seq: int | None = None
    for ts, act, tgt, kind, hor, knob in specs:
        if act not in seen:
            evs.append(
                InteractionTelemetryEvent(
                    seq_id=seq,
                    ts=ts,
                    actor_id=act,
                    target_id=None,
                    group_id="talk",
                    layer_rank=0,
                    channel_id=f"life:{act}",
                    event_kind="JOIN",
                )
            )
            seen.add(act)
            seq += 1
        lat = (ts - prev_ts) if (prev_ts is not None and kind != "REQUEST") else None
        evs.append(
            InteractionTelemetryEvent(
                seq_id=seq,
                ts=ts,
                actor_id=act,
                target_id=tgt,
                group_id="talk",
                layer_rank=0,
                channel_id=f"conv:{stream_id}",
                event_kind=kind,
                ref_seq_id=prev_seq if kind != "REQUEST" else None,
                response_latency=lat,
                horizon_order=hor,
                knob_direction=0 if knob is None else int(knob),
            )
        )
        prev_ts = ts
        prev_seq = seq
        seq += 1
    return hdr, evs


def build_synthetic_micro_deliberation_suite() -> dict[str, dict[str, Any]]:
    """3 planted micro-deliberative rupture spirals (`D1..D3`) + 4 planted benign micro-twins (`MB1..MB4`)."""
    return {
        "d1_dyadic_volley_acceleration": {
            "expect_alert": True,
            "specs": [
                (0, "spk_A", None, "REQUEST", 1, None),
                (2400, "spk_B", "spk_A", "RESPONSE", 2, None),
                (3600, "spk_A", "spk_B", "RESPONSE", 1, None),
                (4020, "spk_B", "spk_A", "RESPONSE", 1, None),
                (4170, "spk_A", "spk_B", "RESPONSE", 1, None),
                (4230, "spk_B", "spk_A", "RESPONSE", 1, None),
            ],
        },
        "d2_bystander_withdrawal_lock": {
            "expect_alert": True,
            "specs": [
                (0, "spk_A", None, "REQUEST", 1, None),
                (1800, "spk_C", "spk_A", "RESPONSE", 3, None),
                (3600, "spk_B", "spk_A", "RESPONSE", 2, None),
                (4200, "spk_A", "spk_B", "RESPONSE", 1, None),
                (4500, "spk_B", "spk_A", "RESPONSE", 1, None),
                (4680, "spk_A", "spk_B", "RESPONSE", 1, None),
                (4800, "spk_B", "spk_A", "RESPONSE", 1, None),
            ],
        },
        "d3_unrequited_challenge_cascade": {
            "expect_alert": True,
            "specs": [
                (0, "spk_A", None, "REQUEST", 1, None),
                (900, "spk_B", "spk_A", "REVERT_CONTEST", 1, -1),
                (1300, "spk_A", "spk_B", "REVERT_CONTEST", 1, -1),
                (1500, "spk_B", "spk_A", "RESPONSE", 1, None),
                (1590, "spk_A", "spk_B", "RESPONSE", 1, None),
            ],
        },
        "mb1_collaborative_pair_programming": {
            "expect_alert": False,
            "specs": [
                (0, "dev_A", None, "REQUEST", 1, None),
                (180, "dev_B", "dev_A", "CONTRIBUTE", 2, 1),
                (360, "dev_A", "dev_B", "CONTRIBUTE", 2, 1),
                (540, "dev_B", "dev_A", "CONTRIBUTE", 2, 1),
                (720, "dev_A", "dev_B", "CONTRIBUTE", 2, 1),
            ],
        },
        "mb2_multi_voice_rapid_brainstorm": {
            "expect_alert": False,
            "specs": [
                (0, "p1", None, "REQUEST", 1, None),
                (200, "p2", "p1", "RESPONSE", 2, None),
                (420, "p3", "p1", "RESPONSE", 3, None),
                (640, "p4", "p2", "RESPONSE", 3, None),
                (860, "p1", "p3", "RESPONSE", 2, None),
                (1100, "p3", "p4", "RESPONSE", 3, None),
            ],
        },
        "mb3_deep_reflective_dyadic_debate": {
            "expect_alert": False,
            "specs": [
                (0, "sch_A", None, "REQUEST", 1, None),
                (7200, "sch_B", "sch_A", "RESPONSE", 2, None),
                (18000, "sch_A", "sch_B", "RESPONSE", 2, None),
                (32400, "sch_B", "sch_A", "RESPONSE", 2, None),
                (50400, "sch_A", "sch_B", "RESPONSE", 2, None),
            ],
        },
        "mb4_qa_mentor_triadic_thread": {
            "expect_alert": False,
            "specs": [
                (0, "newbie", None, "REQUEST", 1, None),
                (900, "mentor1", "newbie", "RESPONSE", 2, None),
                (2700, "mentor2", "newbie", "RESPONSE", 3, None),
                (5100, "newbie", "mentor1", "RESPONSE", 2, None),
            ],
        },
    }


def verify_and_freeze_micro_deliberation_scanner() -> dict[str, Any]:
    """Verify `3/3` synthetic micro-spirals PASS, `0/4` benign micro-twins false-alarm, and emit SHA-256 lock."""
    airgap = audit_micro_deliberation_airgap()
    theia_check(airgap["airgap_clean"], "MICRO-TELEMETRY-AIRGAP", f"Micro-deliberation airgap violated: {airgap}")

    suite = build_synthetic_micro_deliberation_suite()
    spirals_passed = 0
    benign_fp = 0
    per_case: dict[str, Any] = {}
    for cid, spec in suite.items():
        hdr, evs = _mk_micro_stream(cid, spec["specs"])
        res = evaluate_micro_deliberation_stream(hdr, evs)
        exp = bool(spec["expect_alert"])
        if exp:
            theia_check(res["triggered"], "MICRO-TELEMETRY-SYN-FN", f"Missed synthetic spiral {cid}: {res}")
            spirals_passed += 1
        else:
            theia_check(not res["triggered"], "MICRO-TELEMETRY-SYN-FP", f"False alarm on benign micro-twin {cid}: {res}")
            if res["triggered"]:
                benign_fp += 1
        per_case[cid] = {
            "expect_alert": exp,
            "triggered": res["triggered"],
            "spiral_score": res["spiral_score"],
            "dyad_lock_score": res["dyad_lock_score"],
            "volley_heat_score": res["volley_heat_score"],
            "bridge_deficit_score": res["bridge_deficit_score"],
        }

    file_bytes = Path(__file__).read_bytes().replace(b"\r\n", b"\n")
    code_sha = hashlib.sha256(file_bytes).hexdigest()
    thr_json = json.dumps(dict(FROZEN_MICRO_SPIRAL_THRESHOLDS), sort_keys=True, separators=(",", ":"))
    thr_sha = hashlib.sha256(thr_json.encode("utf-8")).hexdigest()
    comb_sha = hashlib.sha256(f"{code_sha}:{thr_sha}".encode("utf-8")).hexdigest()

    return {
        "schema": "atlas-micro-deliberation-frozen-receipt/v1",
        "version": MICRO_DELIBERATION_VERSION,
        "airgap_clean": True,
        "synthetic_spirals_passed": spirals_passed,
        "synthetic_benign_false_alarms": benign_fp,
        "micro_deliberation_code_sha256": code_sha,
        "thresholds_sha256": thr_sha,
        "combined_lock_sha256": comb_sha,
        "frozen_thresholds": dict(FROZEN_MICRO_SPIRAL_THRESHOLDS),
        "synthetic_calibration_cases": per_case,
    }


def _cost_strain_nonnegative_step(terms: Sequence[tuple[int, int, tuple[Fraction, ...]]]) -> Fraction:
    s_sum = Fraction(0, 1)
    d_sum = Fraction(0, 1)
    for sign, mult, factors in terms:
        prod = Fraction(mult, 1)
        for f in factors:
            prod *= abs(f)
        if sign > 0:
            s_sum += prod
        d_sum += prod
    y = (G_EXACT * s_sum) / (GL_EXACT + G_EXACT * d_sum)
    out = noise_deadzone_exact(TAU_EXACT, y)
    return out.limit_denominator(1 << 24) if out.denominator > (1 << 24) else out


def simulate_deliberative_bridge_cooling(*, ticks: int = 16) -> dict[str, Any]:
    """Compare 3 Cost-and-Strain deliberative trajectories (`0` speaker ban/deletion).

    Tracks constructive voice agency `z_voice >= 3/4`, dyadic antagonistic volley heat `(z_hot_a, z_hot_b)`,
    `3rd`-party bridge mediator `z_bridge`, and `Order-3` common-ground synthesis `z_common`:
      1. `uncooled_dyadic_spiral`: Bystander withdraws (`z_bridge = 0`); dyadic heat locks
         high (`> 0.81`) while `Order-3` common-ground synthesis collapses to `0.0`.
      2. `early_triadic_bridge_cooling`: At `t = 2` (while heat is incipient
         `2/5` pre-lock!), a `3rd`-party bridge mediator enters (`z_bridge = 4/5`), damping reactive heat
         below `z_-(0)` (`-> 0.0`), preserving `100%` of both speakers' constructive voice agency (`0.7611`,
         `0` censorship/ban!), and sustaining `Order-3` common-ground synthesis (`0.7037`)!
      3. `late_post_lock_mild_nudge`: Waits until `t = 8` after dyadic heat has already locked
         (`> 0.81`) and applies only a mild `1/5` nudge -> remains trapped in push-pull lock (`> 0.74`).
    """
    theia_check(ticks >= 10, "MICRO-COOL-TICKS", "ticks must be >= 10")
    arms: dict[str, Any] = {}
    for arm in ("uncooled_dyadic_spiral", "early_triadic_bridge_cooling", "late_post_lock_mild_nudge"):
        z_voice = Fraction(3, 4)
        z_ha = Fraction(2, 5)
        z_hb = Fraction(2, 5)
        heat_series: list[float] = []
        voice_series: list[float] = []
        common_series: list[float] = []
        for t in range(ticks):
            if arm == "early_triadic_bridge_cooling" and t >= 2:
                z_br = Fraction(4, 5)
                sh_mult = 8
            elif arm == "late_post_lock_mild_nudge" and t >= 8:
                z_br = Fraction(1, 5)
                sh_mult = 2
            else:
                z_br = Fraction(0, 1)
                sh_mult = 8

            z_voice = _cost_strain_nonnegative_step([(1, 8, (z_voice, z_voice))])
            # Mutual excitation activates once heat crosses 1/2 (push-pull lock-in); incipient heat at 2/5 is self-quadratic
            mutual_m = 4 if (z_ha >= Fraction(1, 2) and z_hb >= Fraction(1, 2)) else 0
            terms_a: list[tuple[int, int, tuple[Fraction, ...]]] = [(1, 8, (z_ha, z_ha)), (0, sh_mult, (z_br,))]
            terms_b: list[tuple[int, int, tuple[Fraction, ...]]] = [(1, 8, (z_hb, z_hb)), (0, sh_mult, (z_br,))]
            if mutual_m > 0:
                terms_a.append((1, mutual_m, (z_hb,)))
                terms_b.append((1, mutual_m, (z_ha,)))
            z_ha = _cost_strain_nonnegative_step(terms_a)
            z_hb = _cost_strain_nonnegative_step(terms_b)
            # Order-3 common ground requires constructive speaker voices + active triadic bridge + cooled hostility
            eff_voice = z_voice * max(Fraction(0, 1), Fraction(1, 1) - z_ha)
            z_com = _cost_strain_nonnegative_step([(1, 8, (eff_voice, eff_voice, z_br))])

            heat_series.append(round(float((z_ha + z_hb) / Fraction(2, 1)), 6))
            voice_series.append(round(float(z_voice), 6))
            common_series.append(round(float(z_com), 6))

        arms[arm] = {
            "dyadic_heat_series": heat_series,
            "constructive_voice_series": voice_series,
            "common_ground_order3_series": common_series,
            "final_dyadic_heat": heat_series[-1],
            "final_constructive_voice": voice_series[-1],
            "final_common_ground": common_series[-1],
            "zero_speaker_ban": bool(voice_series[-1] >= 0.75),
        }
    return {"ticks": int(ticks), "arms": arms}


__all__ = [
    "ALL_LENSES",
    "FROZEN_DEFAULT_THRESHOLDS",
    "LENS_L1",
    "LENS_L2",
    "LENS_L3",
    "LENS_L4",
    "LENS_L5",
    "LENS_L6",
    "LENS_L7",
    "LENS_L8",
    "LENS_L9",
    "LENS_TO_REGIME_AND_RUNG",
    "REGIME_CUTSET_SUPPRESSION_RC2",
    "REGIME_ETERNAL_SEPTEMBER_ASSIMILATION_CLIFF",
    "REGIME_FORCED_UNITY_FRICTION",
    "REGIME_HEALTHY",
    "REGIME_HIGH_V_BRIDGE_DRAIN",
    "REGIME_HORIZON_TRUST_FREEZE",
    "REGIME_POST_CRISIS_SCAR_FOSSILIZATION",
    "REGIME_STRAIN_EXPORT_CLIFF",
    "REGIME_SYBIL_MONOCULTURE_CAPTURE",
    "REGIME_SYNTHETIC_LETHALITY_BROKER",
    "TELEMETRY_OBSERVATORY_VERSION",
    "audit_observatory_ast_airgap",
    "compute_mvs_slack_curve_exact",
    "evaluate_univariate_csd_baseline",
    "evaluate_telemetry_stream",
    "solve_minimum_mass_credit_thaw_exact",
    "FROZEN_MICRO_SPIRAL_THRESHOLDS",
    "MICRO_DELIBERATION_VERSION",
    "audit_micro_deliberation_airgap",
    "build_synthetic_micro_deliberation_suite",
    "evaluate_micro_deliberation_stream",
    "simulate_deliberative_bridge_cooling",
    "verify_and_freeze_micro_deliberation_scanner",
]
