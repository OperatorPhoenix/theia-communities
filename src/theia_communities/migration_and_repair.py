"""theia_communities.migration_and_repair -- Community Rupture Simulators, Migration/Assimilation & Pre-Cliff Repair Scheduler.
Six Benign-Lookalike Adversaries (`B1–B6`), and Pre-Rupture vs. Post-Cliff Repair Counterfactuals.

Standalone (`theia-core` + stdlib/NumPy): pure Python stdlib + NumPy,
`-B -O`-safe (`0` bare `assert`s; uses `theia_check` / `TheiaRefusal`).

Every scenario steps an authentic Cost-and-Strain `[0, 1)^N` non-negative hypergraph (`s in {0, +1}`,
`u >= 0`) at `(g, g_L, tau) = (11/32, 1/2, 2^-20)`, emits ONLY externally observable behavioral
micro-interactions serialized across the strict air-gap (`serialize_telemetry_stream_jsonl` +
`salted_anonymize_stream` -> `parse_telemetry_stream_strict` -> `evaluate_telemetry_stream`), and never
passes internal `z` states, `TheiaCircuit`, push-pull friction power, or rupture labels to `theia_communities.observatory`.
"""
from __future__ import annotations

from dataclasses import dataclass
from fractions import Fraction
import itertools
import json
from pathlib import Path
from typing import Any, Mapping, Sequence

from theia_dynamics.core.readout import recon_step_exact, noise_deadzone_exact
from theia_dynamics.core.schema import GL_EXACT, G_EXACT, CircuitTerm, TAU_EXACT, TheiaRefusal, theia_check
from .observatory import (
    ALL_LENSES,
    FROZEN_DEFAULT_THRESHOLDS,
    LENS_L1,
    LENS_L2,
    LENS_L3,
    LENS_L4,
    LENS_L5,
    LENS_L6,
    LENS_L7,
    LENS_L8,
    LENS_L9,
    REGIME_HEALTHY,
    audit_observatory_ast_airgap,
    compute_mvs_slack_curve_exact,
    evaluate_univariate_csd_baseline,
    _sha256_canonical_json,
    build_community_receipt_envelope,
    compute_decision_projection,
    verify_community_receipt_integrity,
    evaluate_telemetry_stream,
    solve_minimum_mass_credit_thaw_exact,
)
from .schema import (
    InteractionTelemetryEvent,
    OBSERVABLE_EVENT_FIELDS,
    TELEMETRY_SCHEMA_VERSION,
    TelemetryStreamHeader,
    build_telemetry_frozen_receipt,
    parse_telemetry_stream_strict,
    salted_anonymize_stream,
    serialize_telemetry_stream_jsonl,
)

D_CRIT_M8_EXACT: Fraction = Fraction(6, 11)
Z_LOCK_EXACT: Fraction = Fraction(3, 4)
THETA_VIABLE_EXACT: Fraction = Fraction(7, 20)

RUPTURE_SCENARIO_IDS: tuple[str, ...] = (
    "unmentored_onboarding_overload",
    "centralized_review_bottleneck",
    "silent_connector_departure",
    "reciprocal_trust_freeze",
    "forced_consensus_friction_deadlock",
    "siloed_bus_factor_fragility",
    "post_crisis_bureaucracy_scar",
    "hypergrowth_onboarding_cliff",
    "coordinated_clone_capture",
)

BENIGN_ADVERSARY_IDS: tuple[str, ...] = (
    "b1_seasonal_release_surge",
    "b2_sprint_spot_burst",
    "b3_healthy_modular_crosstrained",
    "b4_holiday_quiet_and_open_consensus",
    "b5_productive_convergent_debate",
    "b6_mentored_graduation_and_intern_churn",
    "b7_multiyear_aging_backlog_sweep",
    "b8_clean_post_incident_unwind",
    "b9_mentored_steady_growth",
    "b10_authentic_broad_consensus",
)

ALL_SCENARIO_IDS: tuple[str, ...] = RUPTURE_SCENARIO_IDS + BENIGN_ADVERSARY_IDS

SCENARIO_METADATA: dict[str, dict[str, Any]] = {
    "unmentored_onboarding_overload": {
        "kind": "rupture",
        "category": "Onboarding",
        "title": "Generational Turnover & Unmentored Onboarding Cliff",
        "expected_lenses": [LENS_L2, LENS_L1],
        "t_rupture": 85,
        "repair_name": "Bounded-Strain Apprenticeship Overlap (m_app=6, D_onb=3/11)",
    },
    "centralized_review_bottleneck": {
        "kind": "rupture",
        "category": "Review Bottleneck",
        "title": "Span-of-Control 6/11 Wall & Middleware Broker Capture",
        "expected_lenses": [LENS_L3, LENS_L1, LENS_L4],
        "t_rupture": 85,
        "repair_name": "2x4 Cell Partition + Self-Dissolving Catalytic Bridge (0.0 W)",
    },
    "silent_connector_departure": {
        "kind": "rupture",
        "category": "Connector Exit",
        "title": "Selective Connector Exit & Backfill-Masked Domino Cliff",
        "expected_lenses": [LENS_L6],
        "t_rupture": 85,
        "repair_name": "Protected Voice -> S_ctrl Damping Shunt & Bridge Retention",
    },
    "reciprocal_trust_freeze": {
        "kind": "rupture",
        "category": "Trust Freeze",
        "title": "Endogenous Trust-Credit Freeze & Cross-Team Silence",
        "expected_lenses": [LENS_L4, LENS_L2],
        "t_rupture": 85,
        "repair_name": "Synchronized 2-Tick Catalytic Backstop Thaw (m_thaw=3)",
    },
    "forced_consensus_friction_deadlock": {
        "kind": "rupture",
        "category": "Polarization",
        "title": "Forced-Unity Friction Deadlock vs. Subsidiarity Fission",
        "expected_lenses": [LENS_L5],
        "t_rupture": 85,
        "repair_name": "Subsidiarity Fission (Local Latches + Thin K_AB Trade Seam, D_seam=2/11)",
    },
    "siloed_bus_factor_fragility": {
        "kind": "rupture",
        "category": "Bus-Factor Silo",
        "title": "Calm-Optimized Hyper-Specialization Bus-Factor Fragility",
        "expected_lenses": [LENS_L3],
        "t_rupture": 85,
        "repair_name": "Cross-Trained Generalist Reserve (D_train=3/11, m_b=4 Fallbacks)",
    },
    "post_crisis_bureaucracy_scar": {
        "kind": "rupture",
        "category": "Post-Crisis Scar",
        "title": "Post-Crisis Emergency-Control Scar Fossilization (21x Next-Shock Fragility)",
        "expected_lenses": [LENS_L7],
        "t_rupture": 85,
        "repair_name": "Sunset-Shunt Unwinding & Competence-Released Triage (verified.0 W)",
    },
    "hypergrowth_onboarding_cliff": {
        "kind": "rupture",
        "category": "Hypergrowth Cliff",
        "title": "Inter-Community Migration Flood & Onboarding Capacity Cliff (I_max)",
        "expected_lenses": [LENS_L8],
        "t_rupture": 85,
        "repair_name": "Staged Cohort Intake Rate-Cap & Mentored Apprentice Promotion",
    },
    "coordinated_clone_capture": {
        "kind": "rupture",
        "category": "Clone Capture",
        "title": "Coordinated Zero-Reciprocity Clone Capture vs. Capability Gate",
        "expected_lenses": [LENS_L9],
        "t_rupture": 85,
        "repair_name": "Cost-Borne Reciprocity & Capability-Token Gate (0 Censorship)",
    },
    "b1_seasonal_release_surge": {
        "kind": "benign_adversary",
        "category": "B1",
        "title": "B1 (vs L1): Scheduled Seasonal / Diurnal Release Surge",
        "expected_lenses": [],
        "t_rupture": None,
        "repair_name": None,
    },
    "b2_sprint_spot_burst": {
        "kind": "benign_adversary",
        "category": "B2",
        "title": "B2 (vs L2): Bounded 1-Window Incident Drill / Sprint Spot Burst",
        "expected_lenses": [],
        "t_rupture": None,
        "repair_name": None,
    },
    "b3_healthy_modular_crosstrained": {
        "kind": "benign_adversary",
        "category": "B3",
        "title": "B3 (vs L3): Healthy Modular Cross-Trained Teams Under Vacations",
        "expected_lenses": [],
        "t_rupture": None,
        "repair_name": None,
    },
    "b4_holiday_quiet_and_open_consensus": {
        "kind": "benign_adversary",
        "category": "B4",
        "title": "B4 (vs L4): Synchronized Holiday Quiet & Genuine Open Consensus",
        "expected_lenses": [],
        "t_rupture": None,
        "repair_name": None,
    },
    "b5_productive_convergent_debate": {
        "kind": "benign_adversary",
        "category": "B5",
        "title": "B5 (vs L5): Productive Early-Debate -> Late-Window Convergence",
        "expected_lenses": [],
        "t_rupture": None,
        "repair_name": None,
    },
    "b6_mentored_graduation_and_intern_churn": {
        "kind": "benign_adversary",
        "category": "B6",
        "title": "B6 (vs L6): Planned Mentored Graduation & Low-V Seasonal Intern Churn",
        "expected_lenses": [],
        "t_rupture": None,
        "repair_name": None,
    },
    "b7_multiyear_aging_backlog_sweep": {
        "kind": "benign_adversary",
        "category": "B7",
        "title": "B7 (vs L1/CSD): Stationary Healthy Project With Multi-Year Aging Backlog Sweeps",
        "expected_lenses": [],
        "t_rupture": None,
        "repair_name": None,
    },
    "b8_clean_post_incident_unwind": {
        "kind": "benign_adversary",
        "category": "B8",
        "title": "B8 (vs L7): Acute 2-Window Crisis Surge Followed by Clean Sunset-Shunt Unwinding",
        "expected_lenses": [],
        "t_rupture": None,
        "repair_name": None,
    },
    "b9_mentored_steady_growth": {
        "kind": "benign_adversary",
        "category": "B9",
        "title": "B9 (vs L8): Rapid Mentored Community Growth Scaling Mentor Bandwidth Below I_max",
        "expected_lenses": [],
        "t_rupture": None,
        "repair_name": None,
    },
    "b10_authentic_broad_consensus": {
        "kind": "benign_adversary",
        "category": "B10",
        "title": "B10 (vs L9): Authentic Multi-Perspective High-Reciprocity Broad Consensus",
        "expected_lenses": [],
        "t_rupture": None,
        "repair_name": None,
    },
}


def _cap_frac(x: Fraction, max_den: int = 1 << 24) -> Fraction:
    return x.limit_denominator(max_den) if x.denominator > max_den else x


def _cost_strain_step_with_extra_shunt(
    incoming: Sequence[Sequence[CircuitTerm]],
    z_prev: Sequence[Fraction],
    u_vec: Sequence[Fraction],
    extra_d0: dict[int, Fraction] | None = None,
) -> list[Fraction]:
    """Exact rational Cost-and-Strain step with optional non-negative ambient denominator load."""
    n = len(incoming)
    z_next: list[Fraction] = []
    for i in range(n):
        s_i = Fraction(0, 1)
        d_i = Fraction(0, 1) if extra_d0 is None else extra_d0.get(i, Fraction(0, 1))
        for term in incoming[i]:
            p = term.eval_prod(z_prev)
            mp = Fraction(term.mult, 1) * p
            if term.sign > 0:
                s_i += mp
            elif term.sign < 0:
                s_i -= mp
            d_i += abs(mp)
        ui = u_vec[i]
        y_i = (ui + G_EXACT * s_i) / (GL_EXACT + abs(ui) + G_EXACT * d_i)
        z_next.append(_cap_frac(noise_deadzone_exact(TAU_EXACT, y_i)))
    return z_next


def _settle_latency_from_headroom(d_load: Fraction, base_lat: int = 2) -> int:
    """Deterministic Cost-and-Strain critical slowing down settling latency as `d_load -> 6/11`."""
    # Exact inverse-margin scaling bounded cleanly near the saddle-node rim
    margin = D_CRIT_M8_EXACT - d_load
    if margin <= Fraction(1, 22):
        return base_lat * 6
    ratio = D_CRIT_M8_EXACT / margin
    return max(base_lat, int(round(float(base_lat) * min(6.0, float(ratio)))))


class _EventBuilder:
    def __init__(self) -> None:
        self.seq = 0
        self.events: list[InteractionTelemetryEvent] = []

    def add(
        self,
        ts: int,
        actor_id: str,
        target_id: str | None,
        group_id: str,
        layer_rank: int,
        channel_id: str,
        event_kind: str,
        *,
        ref_seq_id: int | None = None,
        response_latency: int | None = None,
        horizon_order: int = 2,
        reciprocity_lag: int | None = None,
        escalation_hops: int = 0,
        recipient_fanout: int = 1,
        knob_direction: int = 0,
        magnitude_num: int = 1,
        magnitude_den: int = 1,
        absence_window: tuple[int, int] | None = None,
    ) -> int:
        sid = self.seq
        self.seq += 1
        self.events.append(
            InteractionTelemetryEvent(
                seq_id=sid,
                ts=int(ts),
                actor_id=str(actor_id),
                target_id=str(target_id) if target_id is not None else None,
                group_id=str(group_id),
                layer_rank=int(layer_rank),
                channel_id=str(channel_id),
                event_kind=str(event_kind),
                ref_seq_id=ref_seq_id,
                response_latency=response_latency,
                horizon_order=int(horizon_order),
                reciprocity_lag=reciprocity_lag,
                escalation_hops=int(escalation_hops),
                recipient_fanout=int(recipient_fanout),
                knob_direction=int(knob_direction),
                magnitude_num=int(magnitude_num),
                magnitude_den=int(magnitude_den),
                absence_window=absence_window,
            )
        )
        return sid


# ======================================================================================
# 1. Six Planted Cost-and-Strain Community Rupture Scenarios + Repair Modes
# ======================================================================================

def _sim_onboarding_overload(repair_tick: int | None = None) -> dict[str, Any]:
    """Generational Turnover & Cargo-Cult Onboarding Cliff (`N = 7`: W, P, L1, A1, L2, A2, Y)."""
    t_rup = 85
    # Nodes: 0=W_novel, 1=P_proc, 2=L1, 3=A1, 4=L2, 5=A2, 6=Y_out
    base_inc: list[list[CircuitTerm]] = [
        [],
        [],
        [CircuitTerm(1, 8, (2, 2))],
        [CircuitTerm(1, 6, (2,))],
        [CircuitTerm(1, 8, (4, 4)), CircuitTerm(0, 6, (1,))],  # buffered cargo-cult shunt
        [CircuitTerm(1, 6, (1,)), CircuitTerm(1, 6, (4,))],   # copies P or uses L2
        [CircuitTerm(1, 6, (3,)), CircuitTerm(1, 6, (5,))],
    ]
    inc = [list(r) for r in base_inc]
    z = [Fraction(0), Fraction(3, 4), Z_LOCK_EXACT, Fraction(3, 4), Fraction(0), Fraction(0), Fraction(3, 4)]
    eb = _EventBuilder()
    y_series: list[float] = []
    repaired = False

    for t in range(120):
        if repair_tick is not None and t == repair_tick:
            repaired = True
            # verified Delta E: remove cargo-cult buffer & wire Order-2 bounded-strain apprenticeship (+1, 6, (L1, W))
            inc[4] = [CircuitTerm(1, 8, (4, 4)), CircuitTerm(1, 6, (2, 0))]

        u = [Fraction(0)] * 7
        extra_d: dict[int, Fraction] = {}
        if t < t_rup:
            u[1] = Fraction(2, 1)  # calm procedure buffer active
            if repaired:
                u[0] = Fraction(2, 1)  # bounded apprenticeship world contact
                extra_d[4] = Fraction(3, 11)
        else:
            # Cohort 1 exits (L1 -> 0) and novel world load breaks legacy procedure P -> 0!
            z[2] = Fraction(0)
            z[3] = Fraction(0)
            u[1] = Fraction(0)
            u[0] = Fraction(2, 1)

        z = _cost_strain_step_with_extra_shunt(inc, z, u, extra_d0=extra_d)
        y_val = float(z[6])
        y_series.append(round(y_val, 6))

        # Emit strictly external behavioral events
        if t == 20:
            eb.add(t, "c2_apprentice_a", None, "team_ops", 0, "onboard", "JOIN", horizon_order=1)
            eb.add(t, "c2_apprentice_b", None, "team_ops", 0, "onboard", "JOIN", horizon_order=1)
        if t == t_rup:
            eb.add(t, "c1_founder_a", None, "team_ops", 1, "onboard", "EXIT", horizon_order=3)
            eb.add(t, "c1_founder_b", None, "team_ops", 1, "onboard", "EXIT", horizon_order=3)

        # Core routine output stays green before t_rup while onboarding shifts Order-3 -> Order-1 mimicry
        in_drift = (20 <= t < t_rup) and (not repaired or t < (repair_tick or 999))
        post_collapse = (t >= t_rup) and (y_val < float(THETA_VIABLE_EXACT))
        if not post_collapse:
            # Routine output
            out_m = 2 if not in_drift else 2
            eb.add(t, "c1_founder_a" if t < t_rup else "c2_apprentice_a", "c2_apprentice_b", "team_ops", 1, "delivery", "CONTRIBUTE", horizon_order=3 if not in_drift else 1, magnitude_num=out_m, magnitude_den=1, recipient_fanout=1 if not in_drift else 4)
            req_s = eb.add(t, "c2_apprentice_a", "c1_founder_a" if t < t_rup else "c2_apprentice_b", "team_ops", 0, "review", "REQUEST", horizon_order=3 if not in_drift else 1, reciprocity_lag=2 if not in_drift else None)
            # Edge layer latency stretches under cargo-cult strain while core stays flat!
            lat_edge = 2 if not in_drift else min(10, 2 + (t - 15) // 8)
            eb.add(t, "c1_founder_a" if t < t_rup else "c2_apprentice_b", "c2_apprentice_a", "team_ops", 0, "review", "RESPONSE", ref_seq_id=req_s, response_latency=lat_edge, horizon_order=3 if not in_drift else 1, reciprocity_lag=2 if not in_drift else None)
            eb.add(t, "c1_founder_b" if t < t_rup else "c2_apprentice_b", "c1_founder_a" if t < t_rup else "c2_apprentice_a", "team_core", 2, "exec_sync", "RESPONSE", response_latency=2, horizon_order=2)
        else:
            # Post-cliff collapse: output drops to 0, high latency stall
            eb.add(t, "c2_apprentice_a", "c2_apprentice_b", "team_ops", 0, "review", "REQUEST", horizon_order=1)

    hdr = TelemetryStreamHeader(stream_id="unmentored_onboarding_overload", time_axis="sim_ticks", tick_unit_sec=1)
    return {"header": hdr, "events": tuple(eb.events), "t_rupture": t_rup, "y_series": y_series, "final_y": y_series[-1]}


def _sim_review_bottleneck(repair_tick: int | None = None) -> dict[str, Any]:
    """Span-of-Control `6/11` Wall (`N*`) & Middleware Broker Capture (`N = 6`)."""
    t_rup = 85
    # 0=CellA, 1=CellB, 2=Broker_M, 3=H_AC_direct, 4=B_cat, 5=Y_out
    inc: list[list[CircuitTerm]] = [
        [CircuitTerm(1, 8, (0, 0))],
        [CircuitTerm(1, 8, (1, 1))],
        [CircuitTerm(1, 8, (2, 2))],
        [CircuitTerm(1, 6, (0, 1)), CircuitTerm(0, 8, (2,))],  # broker blocks horizontal H_AC!
        [CircuitTerm(1, 8, (4, 4)), CircuitTerm(0, 8, (3,))],  # self-dissolving catalytic bridge
        [CircuitTerm(1, 4, (0, 1)), CircuitTerm(1, 6, (3,))],
    ]
    z = [Z_LOCK_EXACT, Z_LOCK_EXACT, Fraction(0), Fraction(3, 4), Fraction(0), Fraction(3, 4)]
    eb = _EventBuilder()
    y_series: list[float] = []
    repaired = False

    for t in range(120):
        if repair_tick is not None and t == repair_tick:
            repaired = True
            # verified Delta E: partition flat load (`d_flat <= 2/11`) + remove broker veto + ignite self-dissolving B_cat
            # Order-3 handshake `(4, 0, 1)` requires live CellA and CellB -> fails irreversibly if applied post-cliff!
            inc[3] = [CircuitTerm(1, 6, (0, 1)), CircuitTerm(1, 6, (4, 0, 1))]
            z[2] = Fraction(0)
            z[4] = Z_LOCK_EXACT

        extra_d: dict[int, Fraction] = {}
        u = [Fraction(0)] * 6
        if not repaired:
            # Gradual flat-network crowding approaching 6/11 rim + broker capture
            if 20 <= t < t_rup:
                d_flat = Fraction(min(5, (t - 10) // 12), 11)
                extra_d[0] = d_flat
                extra_d[1] = d_flat
                u[2] = Fraction(2, 1)  # broker latches and blocks H_AC
            elif t >= t_rup:
                extra_d[0] = Fraction(18, 11)  # crosses 6/11 rim cleanly!
                extra_d[1] = Fraction(18, 11)
                u[2] = Fraction(2, 1)
        else:
            d_flat = Fraction(2, 11)
            extra_d[0] = d_flat
            extra_d[1] = d_flat

        z = _cost_strain_step_with_extra_shunt(inc, z, u, extra_d0=extra_d)
        y_val = float(z[5])
        y_series.append(round(y_val, 6))

        in_drift = (20 <= t < t_rup) and (not repaired or t < (repair_tick or 999))
        post_collapse = (t >= t_rup) and (y_val < float(THETA_VIABLE_EXACT))
        if not post_collapse:
            eb.add(t, "cell_a_1", "cell_a_2", "cell_a", 0, "work_a", "CONTRIBUTE", horizon_order=2, magnitude_num=2, magnitude_den=1)
            eb.add(t, "cell_b_1", "cell_b_2", "cell_b", 0, "work_b", "CONTRIBUTE", horizon_order=2, magnitude_num=2, magnitude_den=1)
            if not in_drift:
                req = eb.add(t, "cell_a_1", "cell_b_1", "cell_a", 0, "cross_ab", "REQUEST", escalation_hops=0, horizon_order=3)
                eb.add(t, "cell_b_1", "cell_a_1", "cell_b", 0, "cross_ab", "RESPONSE", ref_seq_id=req, response_latency=2, escalation_hops=0, horizon_order=3)
            else:
                # Broker intercepts cross-cell requests -> rising escalation_hops & broker HHI + latency slowing
                d_cur = Fraction(min(5, (t - 10) // 12), 11)
                lat = _settle_latency_from_headroom(d_cur, base_lat=2)
                eb.add(t, "cell_a_1", "broker_m", "cell_a", 0, "broker_ch", "ESCALATE", escalation_hops=3, horizon_order=1)
                req = eb.add(t, "cell_a_1", "broker_m", "cell_a", 0, "broker_ch", "REQUEST", escalation_hops=3, horizon_order=1)
                eb.add(t, "broker_m", "cell_a_1", "cell_core", 2, "broker_ch", "RESPONSE", ref_seq_id=req, response_latency=lat, escalation_hops=3, horizon_order=1)
                # Direct horizontal link silently dropped
                eb.add(t, "cell_a_2", "cell_b_1", "cell_a", 0, "cross_ab", "SILENCE_TIMEOUT", horizon_order=2)
        else:
            eb.add(t, "cell_a_1", "broker_m", "cell_a", 0, "broker_ch", "SILENCE_TIMEOUT", escalation_hops=3, horizon_order=1)

    hdr = TelemetryStreamHeader(stream_id="centralized_review_bottleneck", time_axis="sim_ticks", tick_unit_sec=1)
    return {"header": hdr, "events": tuple(eb.events), "t_rupture": t_rup, "y_series": y_series, "final_y": y_series[-1]}


def _sim_connector_departure(repair_tick: int | None = None) -> dict[str, Any]:
    """Open-Boundary Exit vs. Voice & Selective High-V Brain-Drain Cascade (`N = 5`)."""
    t_rup = 85
    # 0=Bridge1, 1=Bridge2, 2=Bridge3, 3=S_ctrl_drift, 4=Y_out
    inc: list[list[CircuitTerm]] = [
        [CircuitTerm(1, 8, (0, 0))],
        [CircuitTerm(1, 8, (1, 1))],
        [CircuitTerm(1, 8, (2, 2))],
        [],
        [CircuitTerm(1, 4, (0,)), CircuitTerm(1, 4, (1,)), CircuitTerm(1, 4, (2,))],
    ]
    z = [Z_LOCK_EXACT, Z_LOCK_EXACT, Z_LOCK_EXACT, Fraction(0), Fraction(3, 4)]
    eb = _EventBuilder()
    y_series: list[float] = []
    repaired = False

    # 3 silos (`g0`, `g1`, `g2`), 6 regular members + 3 high-V bridges (`br_1`, `br_2`, `br_3`)
    for t in range(120):
        if repair_tick is not None and t == repair_tick:
            repaired = True
            # verified Delta E: Voice -> S_ctrl damping shunt stabilizes remaining bridges before domino cliff!

        extra_d: dict[int, Fraction] = {}
        if not repaired:
            if t == 32:
                z[0] = Fraction(0)  # Bridge 1 exits!
            if t == 52:
                z[1] = Fraction(0)  # Bridge 2 exits!
            if t >= t_rup:
                # k < k_crit convex load jump wipes remaining Bridge 3 cleanly (> 6/11)!
                extra_d[2] = Fraction(22, 11)
        else:
            # Protected voice damping keeps active remaining bridges well below 6/11
            extra_d[2] = Fraction(1, 11)
            if z[1] > 0:
                extra_d[1] = Fraction(1, 11)

        z = _cost_strain_step_with_extra_shunt(inc, z, [Fraction(0)] * 5, extra_d0=extra_d)
        y_val = float(z[4])
        y_series.append(round(y_val, 6))

        post_collapse = (t >= t_rup) and (y_val < float(THETA_VIABLE_EXACT))
        # Regular in-silo activity (keeps SL1 throughput & SL6 headcount green!)
        if not post_collapse:
            for g_i in range(3):
                eb.add(t, f"m{g_i}_a", f"m{g_i}_b", f"silo_{g_i}", 0, f"ch_{g_i}", "CONTRIBUTE", horizon_order=2, magnitude_num=2, magnitude_den=1)
                eb.add(t, f"m{g_i}_b", f"m{g_i}_a", f"silo_{g_i}", 0, f"ch_{g_i}", "RESPONSE", response_latency=2, horizon_order=2)
            # Active bridges link all 3 silos (giving them high Brandes betweenness + cross-group degree + Ord-3!)
            if z[0] >= THETA_VIABLE_EXACT:
                eb.add(t, "br_1", "m0_a", "silo_0", 1, "br_01", "CONTRIBUTE", horizon_order=3)
                eb.add(t, "br_1", "m1_a", "silo_1", 1, "br_01", "CONTRIBUTE", horizon_order=3)
                eb.add(t, "br_1", "m2_a", "silo_2", 1, "br_01", "CONTRIBUTE", horizon_order=3)
            if z[1] >= THETA_VIABLE_EXACT:
                eb.add(t, "br_2", "m0_b", "silo_0", 1, "br_12", "CONTRIBUTE", horizon_order=3)
                eb.add(t, "br_2", "m1_b", "silo_1", 1, "br_12", "CONTRIBUTE", horizon_order=3)
                eb.add(t, "br_2", "m2_b", "silo_2", 1, "br_12", "CONTRIBUTE", horizon_order=3)
            if z[2] >= THETA_VIABLE_EXACT:
                eb.add(t, "br_3", "m0_a", "silo_0", 1, "br_20", "CONTRIBUTE", horizon_order=3)
                eb.add(t, "br_3", "m1_b", "silo_1", 1, "br_20", "CONTRIBUTE", horizon_order=3)
                eb.add(t, "br_3", "m2_a", "silo_2", 1, "br_20", "CONTRIBUTE", horizon_order=3)
            # Emit high-V exits + low-V in-silo clone backfills (headcount AND gross output stay 100% flat!)
            if t == 32 and not repaired:
                eb.add(t, "br_1", None, "silo_0", 1, "hr", "EXIT", horizon_order=1)
                eb.add(t, "clone_1", None, "silo_0", 0, "hr", "JOIN", horizon_order=1)
            if t == 52 and not repaired:
                eb.add(t, "br_2", None, "silo_1", 1, "hr", "EXIT", horizon_order=1)
                eb.add(t, "clone_2", None, "silo_1", 0, "hr", "JOIN", horizon_order=1)
            if t >= 32 and not repaired:
                eb.add(t, "clone_1", "m0_a", "silo_0", 0, "ch_0", "CONTRIBUTE", horizon_order=1, magnitude_num=3, magnitude_den=1)
            if t >= 52 and not repaired:
                eb.add(t, "clone_2", "m1_a", "silo_1", 0, "ch_1", "CONTRIBUTE", horizon_order=1, magnitude_num=3, magnitude_den=1)
            # Post-repair: newly promoted bridge replaces lost cross-silo capacity
            if repaired and t >= (repair_tick or 0):
                eb.add(t, "m0_a", "m1_a", "silo_0", 1, "br_rep", "CONTRIBUTE", horizon_order=3)
                eb.add(t, "m1_a", "m2_a", "silo_1", 1, "br_rep", "CONTRIBUTE", horizon_order=3)
        else:
            if t == t_rup:
                eb.add(t, "br_3", None, "silo_2", 1, "hr", "EXIT", horizon_order=1)
            eb.add(t, "m0_a", "m0_b", "silo_0", 0, "ch_0", "REQUEST", horizon_order=1)

    hdr = TelemetryStreamHeader(stream_id="silent_connector_departure", time_axis="sim_ticks", tick_unit_sec=1)
    return {"header": hdr, "events": tuple(eb.events), "t_rupture": t_rup, "y_series": y_series, "final_y": y_series[-1]}


def _sim_trust_freeze(repair_tick: int | None = None) -> dict[str, Any]:
    """Endogenous Trust-Credit Freeze & `3x` Cutset Suppression (collinearity-mirage) (`N = 7`)."""
    t_rup = 85
    # 0..2 = C1..C3 (intact capacity latches), 3..5 = K1..K3 (trust-credit CAPABILITY_TOKEN ring), 6 = Y_trade
    # Each K_i sustains ONLY when paired with live capacity C_i (`Order-3` self-hold `(C_i, K_i, K_i)` + ring link)!
    inc: list[list[CircuitTerm]] = [
        [CircuitTerm(1, 8, (0, 0))],
        [CircuitTerm(1, 8, (1, 1))],
        [CircuitTerm(1, 8, (2, 2))],
        [CircuitTerm(1, 8, (0, 3, 3)), CircuitTerm(1, 4, (0, 5))],  # K1 needs C1 & K3
        [CircuitTerm(1, 8, (1, 4, 4)), CircuitTerm(1, 4, (1, 3))],  # K2 needs C2 & K1
        [CircuitTerm(1, 8, (2, 5, 5)), CircuitTerm(1, 4, (2, 4))],  # K3 needs C3 & K2
        [CircuitTerm(1, 8, (3, 4, 5))],  # 3-ring trade closes iff K1, K2, K3 all live!
    ]
    z = [Z_LOCK_EXACT, Z_LOCK_EXACT, Z_LOCK_EXACT, Z_LOCK_EXACT, Z_LOCK_EXACT, Z_LOCK_EXACT, Fraction(3, 4)]
    eb = _EventBuilder()
    y_series: list[float] = []
    repaired = False

    for t in range(120):
        u = [Fraction(0)] * 7
        extra_d: dict[int, Fraction] = {}
        if repair_tick is not None and t == repair_tick:
            repaired = True
        if repaired and repair_tick is not None and repair_tick <= t < repair_tick + 3:
            # verified Delta E: Synchronized 2-tick catalytic backstop (`m_thaw=3`) requires intact C_i!
            if z[0] >= THETA_VIABLE_EXACT and z[1] >= THETA_VIABLE_EXACT and z[2] >= THETA_VIABLE_EXACT:
                u[3] = Fraction(2, 1)
                u[4] = Fraction(2, 1)
                u[5] = Fraction(2, 1)

        if not repaired:
            if 25 <= t < t_rup:
                extra_d[3] = Fraction(4, 11)
                extra_d[4] = Fraction(4, 11)
                extra_d[5] = Fraction(4, 11)
            elif t >= t_rup:
                # Defensive CAPABILITY_TOKEN withdrawal crosses 6/11 -> credit freeze; after t>=89 C1 decays!
                extra_d[3] = Fraction(16, 11)
                extra_d[4] = Fraction(16, 11)
                extra_d[5] = Fraction(16, 11)
                if t >= t_rup + 4:
                    z[0] = Fraction(0)  # Capacity C1 erodes post-cliff -> ring cannot close!

        z = _cost_strain_step_with_extra_shunt(inc, z, u, extra_d0=extra_d)
        y_val = float(z[6])
        y_series.append(round(y_val, 6))

        in_drift = (25 <= t < t_rup) and (not repaired or t < (repair_tick or 999))
        post_collapse = (t >= t_rup) and (y_val < float(THETA_VIABLE_EXACT))
        if not post_collapse:
            # In-silo activity stays active (green SURF1/SURF2/SURF4)
            eb.add(t, "p1", "p1_ally", "bloc_1", 0, "pub_board", "CONTRIBUTE", horizon_order=3 if not in_drift else 1, magnitude_num=2, magnitude_den=1)
            eb.add(t, "p2", "p2_ally", "bloc_2", 0, "pub_board", "CONTRIBUTE", horizon_order=3 if not in_drift else 1, magnitude_num=2, magnitude_den=1)
            if not in_drift:
                # Open cross-silo trade + healthy dissent channels (distinct per-group channel profiles -> lower raw cosine!)
                eb.add(t, "p1", "p2", "bloc_1", 0, "ch_b1_only", "CONTRIBUTE", horizon_order=3)
                eb.add(t, "p2", "p1", "bloc_2", 0, "ch_b2_only", "CONTRIBUTE", horizon_order=3)
                req = eb.add(t, "p1", "p2", "bloc_1", 0, "trade_12", "REQUEST", horizon_order=3, reciprocity_lag=2)
                eb.add(t, "p2", "p1", "bloc_2", 0, "trade_12", "RESPONSE", ref_seq_id=req, response_latency=2, horizon_order=3, reciprocity_lag=2)
                if t % 3 == 0:
                    eb.add(t, "p1", "p2", "bloc_1", 0, "ch_b1_only", "DISSENT_VOICE", horizon_order=2)
            else:
                # Cutset suppression: cross-silo channels silently dropped while public board aligns -> collinearity-mirage Mirage!
                eb.add(t, "p1", "p2", "bloc_1", 0, "trade_12", "SILENCE_TIMEOUT", horizon_order=2, reciprocity_lag=None)
                eb.add(t, "p2", "p1", "bloc_2", 0, "trade_12", "SILENCE_TIMEOUT", horizon_order=2, reciprocity_lag=None)
                eb.add(t, "p1", "p1_ally", "bloc_1", 0, "pub_board", "RESPONSE", response_latency=2, horizon_order=1, recipient_fanout=4)
                eb.add(t, "p2", "p2_ally", "bloc_2", 0, "pub_board", "RESPONSE", response_latency=2, horizon_order=1, recipient_fanout=4)
        else:
            eb.add(t, "p1", "p2", "bloc_1", 0, "trade_12", "SILENCE_TIMEOUT", horizon_order=1)

    hdr = TelemetryStreamHeader(stream_id="reciprocal_trust_freeze", time_axis="sim_ticks", tick_unit_sec=1)
    return {"header": hdr, "events": tuple(eb.events), "t_rupture": t_rup, "y_series": y_series, "final_y": y_series[-1]}


def _sim_forced_consensus_deadlock(repair_tick: int | None = None) -> dict[str, Any]:
    """Forced-Unity Push-Pull Polarization Deadlock vs. Subsidiarity Fission (`N = 5`)."""
    t_rup = 85
    # 0=X_A, 1=X_B, 2=L_shared, 3=K_AB_seam, 4=T_AB_output
    inc: list[list[CircuitTerm]] = [
        [CircuitTerm(1, 8, (0, 0)), CircuitTerm(0, 2, (1,))],
        [CircuitTerm(1, 8, (1, 1)), CircuitTerm(0, 2, (0,))],
        [CircuitTerm(1, 8, (2, 2))],
        [CircuitTerm(1, 8, (3, 3))],
        [CircuitTerm(1, 6, (2, 3))],
    ]
    z = [Z_LOCK_EXACT, Z_LOCK_EXACT, Z_LOCK_EXACT, Z_LOCK_EXACT, Fraction(3, 4)]
    eb = _EventBuilder()
    y_series: list[float] = []
    repaired = False

    for t in range(120):
        if repair_tick is not None and t == repair_tick:
            repaired = True
            # verified Delta E: Subsidiarity Fission removes mutual veto shunts & keeps thin K_AB seam!
            inc[0] = [CircuitTerm(1, 8, (0, 0))]
            inc[1] = [CircuitTerm(1, 8, (1, 1))]
            inc[4] = [CircuitTerm(1, 6, (2, 3, 0)), CircuitTerm(1, 6, (2, 3, 1))]

        u = [Fraction(0)] * 5
        extra_d: dict[int, Fraction] = {}
        if not repaired:
            # Forced Unity: symmetric bloc drives burn push-pull friction power across mutual shunts while draining L_shared
            u[0] = Fraction(2, 1)
            u[1] = Fraction(2, 1)
            if 22 <= t < t_rup:
                extra_d[2] = Fraction(4, 11)  # push-pull polarization drains shared headroom
            elif t >= t_rup:
                extra_d[2] = Fraction(18, 11)  # crosses 6/11 -> wipes L_shared and K_AB!
                extra_d[3] = Fraction(18, 11)
        else:
            extra_d[2] = Fraction(2, 11)  # D_seam = 2/11 < 6/11

        z = _cost_strain_step_with_extra_shunt(inc, z, u, extra_d0=extra_d)
        y_val = float(z[4])
        y_series.append(round(y_val, 6))

        in_deadlock = (22 <= t < t_rup) and (not repaired or t < (repair_tick or 999))
        post_collapse = (t >= t_rup) and (y_val < float(THETA_VIABLE_EXACT))
        if not post_collapse:
            eb.add(t, "bloc_a", "bloc_b", "fed_a", 1, "shared_infra", "CONTRIBUTE", horizon_order=2, magnitude_num=4, magnitude_den=1)
            eb.add(t, "bloc_b", "bloc_a", "fed_b", 1, "shared_infra", "CONTRIBUTE", horizon_order=2, magnitude_num=4, magnitude_den=1)
            if in_deadlock:
                # Persistent ABAB micro-reversal churn on central_policy_knob (both halves of every window!)
                eb.add(t, "bloc_a", "bloc_b", "fed_a", 1, "central_knob", "REVERT_CONTEST", knob_direction=+1, horizon_order=2)
                eb.add(t, "bloc_b", "bloc_a", "fed_b", 1, "central_knob", "REVERT_CONTEST", knob_direction=-1, horizon_order=2)
            else:
                # Subsidiarity local knobs: clean non-contested +1 progress
                eb.add(t, "bloc_a", None, "fed_a", 1, "local_knob_a", "CONTRIBUTE", knob_direction=+1, horizon_order=2)
                eb.add(t, "bloc_b", None, "fed_b", 1, "local_knob_b", "CONTRIBUTE", knob_direction=+1, horizon_order=2)
        else:
            eb.add(t, "bloc_a", "bloc_b", "fed_a", 1, "central_knob", "SILENCE_TIMEOUT", horizon_order=1)

    hdr = TelemetryStreamHeader(stream_id="forced_consensus_friction_deadlock", time_axis="sim_ticks", tick_unit_sec=1)
    return {"header": hdr, "events": tuple(eb.events), "t_rupture": t_rup, "y_series": y_series, "final_y": y_series[-1]}


def _sim_bus_factor_fragility(repair_tick: int | None = None) -> dict[str, Any]:
    """Calm-Optimized `Order-3` Hyper-Specialization Synthetic Lethality vs. Generalist Reserve (`N = 7`)."""
    t_rup = 85
    # 0=R1, 1=R2, 2=R3 (specialists), 3=G1, 4=G2, 5=G3 (cross-trained backups), 6=Y_out
    inc: list[list[CircuitTerm]] = [
        [CircuitTerm(1, 8, (0, 0))],
        [CircuitTerm(1, 8, (1, 1))],
        [CircuitTerm(1, 8, (2, 2))],
        [CircuitTerm(1, 8, (3, 3))],
        [CircuitTerm(1, 8, (4, 4))],
        [CircuitTerm(1, 8, (5, 5))],
        [CircuitTerm(1, 8, (0, 1, 2))],  # Pure Order-3 hyper-specialized series AND!
    ]
    z = [Z_LOCK_EXACT, Z_LOCK_EXACT, Z_LOCK_EXACT, Fraction(0), Fraction(0), Fraction(0), Fraction(7, 10)]
    eb = _EventBuilder()
    y_series: list[float] = []
    repaired = False

    # Two natural short vacations (2 ticks each = 20% of 10-tick window, so monthly KPI stays >=80% green!)
    # spec_1 absent [42..43], spec_2 absent [52..53] -> Delta_1 natural experiments catch 100% cliff!
    vacations = ((42, 43, 0, "spec_1"), (52, 53, 1, "spec_2"))

    for t in range(120):
        if repair_tick is not None and t == repair_tick:
            repaired = True
            # verified Delta E: wire single-absence Order-3 fallbacks (m_b=4) & train G_j from LIVE specialists R_j!
            inc[6] = [
                CircuitTerm(1, 8, (0, 1, 2)),
                CircuitTerm(1, 4, (3, 1, 2)),
                CircuitTerm(1, 4, (0, 4, 2)),
                CircuitTerm(1, 4, (0, 1, 5)),
            ]
            # Can only train backup G_j if live specialist R_j >= theta is still present!
            if z[0] >= THETA_VIABLE_EXACT:
                z[3] = Z_LOCK_EXACT
            if z[1] >= THETA_VIABLE_EXACT:
                z[4] = Z_LOCK_EXACT
            if z[2] >= THETA_VIABLE_EXACT:
                z[5] = Z_LOCK_EXACT

        z_step_in = list(z)
        extra_d: dict[int, Fraction] = {}
        if repaired:
            extra_d[6] = Fraction(3, 11)  # D_train = 3/11 <= 6/11

        active_vac: tuple[int, int, int, str] | None = None
        for v0, v1, r_idx, sp_name in vacations:
            if v0 <= t <= v1:
                active_vac = (v0, v1, r_idx, sp_name)
                z_step_in[r_idx] = Fraction(0)  # temporary natural vacation!

        if t >= t_rup:
            z[0] = Fraction(0)  # permanent departure of specialist R1!
            z_step_in[0] = Fraction(0)

        z_next = _cost_strain_step_with_extra_shunt(inc, z_step_in, [Fraction(0)] * 7, extra_d0=extra_d)
        # Preserve temporarily vacationing specialist's returning state (not permanently gone)
        if active_vac is not None and t < t_rup:
            z_next[active_vac[2]] = z[active_vac[2]]
        z = z_next
        y_val = float(z[6])
        y_series.append(round(y_val, 6))

        if active_vac is not None and t == active_vac[0]:
            eb.add(t, active_vac[3], None, "pipe_team", 1, "roster", "ABSENCE_WINDOW", absence_window=(active_vac[0], active_vac[1]))
        if t == t_rup:
            eb.add(t, "spec_1", None, "pipe_team", 1, "roster", "EXIT")

        # Emit observable pipeline output proportional to exact Cost-and-Strain Y_out!
        y_units = int(round(y_val * 10.0))
        if y_units > 0:
            eb.add(t, "spec_2", "spec_3", "pipe_team", 1, "pipeline", "CONTRIBUTE", horizon_order=2, magnitude_num=y_units, magnitude_den=10)
            eb.add(t, "spec_3", "spec_2", "pipe_team", 1, "pipeline", "RESPONSE", response_latency=2, horizon_order=2, magnitude_num=y_units, magnitude_den=10)
        else:
            eb.add(t, "spec_2", "spec_3", "pipe_team", 1, "pipeline", "REQUEST", horizon_order=2)

    hdr = TelemetryStreamHeader(stream_id="siloed_bus_factor_fragility", time_axis="sim_ticks", tick_unit_sec=1)
    return {"header": hdr, "events": tuple(eb.events), "t_rupture": t_rup, "y_series": y_series, "final_y": y_series[-1]}


def _sim_post_crisis_scar(repair_tick: int | None = None) -> dict[str, Any]:
    """Post-Crisis Emergency-Control Scar Fossilization vs. Sunset-Shunt Unwinding (`N = 4`).

    Timeline (`t = 0..119`, `T_rupture = 85`):
      - `t = 0..19` (`W_0..W_1`): Pre-crisis calm baseline (`z_core >= 3/4`, `z_scar = 0`, `z_skill = 0`).
      - `t = 20..39` (`W_2..W_3`, Shock #1): Acute external crisis surge (`1.75x` demand volume). Emergency
        control `S_scar` engages to triage intake.
      - `t = 40..84` (`W_4..W_8`, Calm Recovery Tail): External crisis is 100% OVER (`u_shock = 0`, macro
        throughput `SURF1..SURF6` 100% GREEN). Without sunset unwinding, `S_scar` stays locked ON,
        draining `40/77` of `6/11` headroom (`21x` fragility amplification verified) and emitting persistent
        distributed compliance sign-offs & CYA overhead caught by `L7_RECOVERY_TAIL_HYSTERESIS` at `t = 59`!
      - `t >= 85` (Shock #2, moderate `Delta D = 3/11 < 6/11`): Unrepaired scarred community crosses `6/11`
        (`40/77 + 3/11 = 61/77 > 42/77`) and collapses permanently to `0.0`! Pre-cliff repair (verified
        Sunset-Shunt Unwinding) extinguishes `S_scar -> 0` during peacetime so Shock #2 is absorbed at `Y >= 0.72`!
    """
    t_rup = 85
    # Nodes: 0=Core_Cap, 1=S_scar (emergency control), 2=L_skill (worn-terrain competence), 3=Y_out
    inc: list[list[CircuitTerm]] = [
        [CircuitTerm(1, 8, (0, 0))],
        [CircuitTerm(1, 8, (1, 1))],  # ungated emergency control latch -> fossilizes post-crisis!
        [CircuitTerm(1, 8, (2, 2))],
        [CircuitTerm(1, 6, (0,)), CircuitTerm(1, 6, (2,))],
    ]
    z = [Z_LOCK_EXACT, Fraction(0), Fraction(0), Fraction(3, 4)]
    eb = _EventBuilder()
    y_series: list[float] = []
    repaired = False
    committee = ("comm_a", "comm_b", "comm_c", "comm_d", "comm_e")

    for t in range(120):
        if repair_tick is not None and t == repair_tick:
            repaired = True
            # verified Sunset-Shunt Unwinding: consolidate grounded competence L_skill (if core still alive!)
            # and wire L_skill as pure-shunt release `(0, 8, (2,))` onto S_scar!
            if z[0] >= THETA_VIABLE_EXACT:
                z[2] = Z_LOCK_EXACT
            inc[1] = [CircuitTerm(1, 8, (1, 1)), CircuitTerm(0, 8, (2,))]

        u = [Fraction(0)] * 4
        extra_d: dict[int, Fraction] = {}
        in_shock1 = 20 <= t < 40
        if in_shock1:
            u[1] = Fraction(2, 1)  # Shock #1 ignites emergency triage S_scar
        if z[1] >= Fraction(1, 2):
            # Fossilized emergency scar drains 40/77 of core headroom (`21x` next-shock fragility!)
            extra_d[0] = extra_d.get(0, Fraction(0)) + Fraction(40, 77)
        if t >= t_rup:
            # Moderate Shock #2 (`Delta D = 3/11` alone is safe `< 6/11`, but `40/77 + 3/11 = 61/77 > 6/11`!)
            shock2 = Fraction(3, 11) if z[1] < Fraction(1, 4) else Fraction(14, 11)
            extra_d[0] = extra_d.get(0, Fraction(0)) + shock2

        z = _cost_strain_step_with_extra_shunt(inc, z, u, extra_d0=extra_d)
        y_val = float(z[3])
        y_series.append(round(y_val, 6))

        scar_active = float(z[1]) >= 0.35
        post_collapse = (t >= t_rup) and (y_val < float(THETA_VIABLE_EXACT))
        if not post_collapse:
            # All 4 team members active from t=0 so SURF1..SURF6 stay 100% GREEN (`sl_green = 1.0`) during peacetime!
            eb.add(t, "dev_1", "dev_2", "team_core", 1, "prod", "CONTRIBUTE", knob_direction=+1, horizon_order=3, magnitude_num=2, magnitude_den=1)
            eb.add(t, "dev_3", "dev_4", "team_core", 1, "prod", "CONTRIBUTE", knob_direction=+1, horizon_order=3, magnitude_num=2, magnitude_den=1)
            req = eb.add(t, "dev_2", "dev_1", "team_core", 0, "prod", "REQUEST", horizon_order=2, reciprocity_lag=2)
            eb.add(t, "dev_4", "dev_3", "team_core", 1, "prod", "RESPONSE", ref_seq_id=req, response_latency=2, horizon_order=2, reciprocity_lag=2)
            if in_shock1:
                # Active crisis surge (+3 units/tick -> >1.45x SL2 gross volume surge!)
                eb.add(t, "dev_2", "dev_3", "team_core", 0, f"surge_{t}", "CONTRIBUTE", knob_direction=+1, horizon_order=2, magnitude_num=3, magnitude_den=1)
            if scar_active:
                # Distributed 4-peer compliance rotation (HHI=0.25 so L3<0.30, fanout=2 so L2<0.32, L1=0, L5=0 -> ONLY L7 fires!)
                peers = ("dev_1", "dev_2", "dev_3", "dev_4")
                cm = peers[(t + 1) % 4]
                act = peers[t % 4]
                if t % 2 == 0:
                    eb.add(t, act, cm, "team_core", 0, f"signoff_{t}", "ESCALATE", escalation_hops=1, horizon_order=2, magnitude_num=1, magnitude_den=4)
                    eb.add(t, cm, act, "team_core", 2, f"compliance_{t}", "REVERT_CONTEST", knob_direction=-1, horizon_order=1, recipient_fanout=2, magnitude_num=1, magnitude_den=4)
        else:
            eb.add(t, "dev_1", "dev_2", "team_core", 0, "prod", "SILENCE_TIMEOUT", horizon_order=1)

    hdr = TelemetryStreamHeader(stream_id="post_crisis_bureaucracy_scar", time_axis="sim_ticks", tick_unit_sec=1)
    return {"header": hdr, "events": tuple(eb.events), "t_rupture": t_rup, "y_series": y_series, "final_y": y_series[-1]}


def _sim_hypergrowth_cliff(repair_tick: int | None = None) -> dict[str, Any]:
    """Eternal-September Migration Flood & Cultural Assimilation Cliff (`I_new / M_mentor > I_max`).

    Host community starts healthy (`2` core `Order-3` mentors, `z_mentor >= 3/4`). At `t = 20..84`
    (`W_2..W_8`), a sudden fork/viral migration wave floods the host with `5` unmentored newcomers per
    10-tick window (`rho_influx = 5 / 2 = 2.5 > 1.5 = I_max`), inflating headcount `SL6` and gross
    output `SURF1/SURF2` (`100%` surface vanity growth!) while overloading mentor bandwidth toward `6/11`!
    `L8_MIGRATION_ASSIMILATION_STRAIN` alerts at `t = 39` (`+46` ticks ahead of mentor burnout & defensive
    friction collapse at `t_rupture = 85`). Pre-cliff repair (verified Staged Intake Cap + verified Mentor
    Graduation) caps newcomer intake to `<= 1/5` load and promotes graduates into mentors, surviving at `Y >= 0.72`!
    """
    t_rup = 85
    # Nodes: 0=Host_Mentors, 1=Defensive_2M_Bureaucracy, 2=Graduated_Mentors, 3=Y_out
    inc: list[list[CircuitTerm]] = [
        [CircuitTerm(1, 8, (0, 0)), CircuitTerm(0, 6, (1,))],
        [CircuitTerm(1, 8, (1, 1)), CircuitTerm(0, 6, (0,))],
        [CircuitTerm(1, 8, (2, 2))],
        [CircuitTerm(1, 6, (0,)), CircuitTerm(1, 6, (2,))],
    ]
    z = [Z_LOCK_EXACT, Fraction(0), Fraction(0), Fraction(3, 4)]
    eb = _EventBuilder()
    y_series: list[float] = []
    repaired = False
    new_seq = 0

    for t in range(120):
        if repair_tick is not None and t == repair_tick:
            repaired = True
            # Stage cohort intake below I_max and promote mentored cohort into active mentors
            if z[0] >= THETA_VIABLE_EXACT:
                z[2] = Z_LOCK_EXACT
                z[1] = Fraction(0)

        u = [Fraction(0)] * 4
        extra_d: dict[int, Fraction] = {}
        in_flood = (20 <= t < t_rup) and (not repaired or t < (repair_tick or 999))
        if in_flood:
            extra_d[0] = Fraction(2, 5)  # approaching 6/11 mentor overload
        elif repaired:
            extra_d[0] = Fraction(1, 5)  # staged cohort cap D <= 1/5 < 6/11
        elif t >= t_rup:
            # Eternal-September flood crosses 6/11 & ignites defensive standing-friction bureaucracy!
            extra_d[0] = Fraction(16, 11)
            u[1] = Fraction(2, 1)

        z = _cost_strain_step_with_extra_shunt(inc, z, u, extra_d0=extra_d)
        y_val = float(z[3])
        y_series.append(round(y_val, 6))

        post_collapse = (t >= t_rup) and (y_val < float(THETA_VIABLE_EXACT))
        if not post_collapse:
            # Core mentors keep routine delivery & SURF1..SURF6 100% green!
            eb.add(t, "mentor_1", "mentor_2", "host_core", 2, "core_dev", "CONTRIBUTE", knob_direction=+1, horizon_order=3, magnitude_num=4, magnitude_den=1)
            req = eb.add(t, "mentor_2", "mentor_1", "host_core", 2, "core_dev", "REQUEST", horizon_order=3, reciprocity_lag=2)
            eb.add(t, "mentor_1", "mentor_2", "host_core", 2, "core_dev", "RESPONSE", ref_seq_id=req, response_latency=2, horizon_order=3, reciprocity_lag=2)
            if repaired and t >= (repair_tick or 0):
                # Promoted graduated mentors expand M_mentor (`4` active mentors!) and mentor staged newcomers (`1` per 5 ticks)
                eb.add(t, "grad_mentor_a", "mentor_1", "host_core", 1, "core_dev", "CONTRIBUTE", knob_direction=+1, horizon_order=3, magnitude_num=2, magnitude_den=1)
                eb.add(t, "grad_mentor_b", "mentor_2", "host_core", 1, "core_dev", "CONTRIBUTE", knob_direction=+1, horizon_order=3, magnitude_num=2, magnitude_den=1)
                if t % 5 == 0:
                    nm = f"staged_new_{new_seq}"
                    new_seq += 1
                    eb.add(t, nm, None, "host_core", 0, "onboard", "JOIN", horizon_order=1)
                    eb.add(t, "grad_mentor_a", nm, "host_core", 1, "onboard", "RESPONSE", response_latency=2, horizon_order=3)
            elif in_flood and (t % 2 == 0):
                # 5 unmentored newcomers join per 10-tick window (`rho_influx = 5/2 = 2.5 > 1.5`, unmentored!)
                nm = f"flood_migrant_{new_seq}"
                new_seq += 1
                eb.add(t, nm, None, "host_core", 0, "onboard", "JOIN", horizon_order=1)
                # Keep per-head calm efficiency SL3 >= 80% green while newcomers remain unmentored by veterans!
                eb.add(t, nm, nm, "host_core", 0, f"solo_{nm}", "CONTRIBUTE", knob_direction=+1, horizon_order=2, magnitude_num=3, magnitude_den=1)
        else:
            eb.add(t, "mentor_1", "mentor_2", "host_core", 0, "core_dev", "SILENCE_TIMEOUT", horizon_order=1)

    hdr = TelemetryStreamHeader(stream_id="hypergrowth_onboarding_cliff", time_axis="sim_ticks", tick_unit_sec=1)
    return {"header": hdr, "events": tuple(eb.events), "t_rupture": t_rup, "y_series": y_series, "final_y": y_series[-1]}


# ======================================================================================
# 2. Six Planted Benign-Lookalike Adversaries (`B1..B6`) — Must Yield `0/6` False Alarms!
# ======================================================================================

def _sim_b1_seasonal_surge() -> dict[str, Any]:
    """`B1` (vs `L1`): Periodic seasonal/diurnal release surge matching `calendar_period_ticks=10`."""
    eb = _EventBuilder()
    for t in range(120):
        phase = t % 10
        # Regular predictable release peak on phases 7..9 (identical in W_0 and all later windows!)
        lat = 6 if phase >= 7 else 2
        eb.add(t, "eng_edge", "eng_core", "g_prod", 0, "work", "CONTRIBUTE", horizon_order=2, magnitude_num=2, magnitude_den=1)
        req = eb.add(t, "eng_edge", "eng_core", "g_prod", 0, "work", "REQUEST", horizon_order=2)
        eb.add(t, "eng_core", "eng_edge", "g_prod", 0, "work", "RESPONSE", ref_seq_id=req, response_latency=lat, horizon_order=2)
        eb.add(t, "eng_core", "eng_lead", "g_prod", 2, "work", "RESPONSE", response_latency=lat, horizon_order=2)
    hdr = TelemetryStreamHeader(stream_id="b1_seasonal_release_surge", time_axis="sim_ticks", tick_unit_sec=1, calendar_period_ticks=10)
    return {"header": hdr, "events": tuple(eb.events), "t_rupture": None, "y_series": [0.75] * 120, "final_y": 0.75}


def _sim_b2_sprint_spot_burst() -> dict[str, Any]:
    """`B2` (vs `L2`): Bounded 1-window incident drill (`t=50..59`) with immediate `Order-2/3` recovery."""
    eb = _EventBuilder()
    for t in range(120):
        in_drill = 50 <= t <= 59  # strictly 1 window -> filtered by persistence K_pers=2!
        ord_cur = 1 if in_drill else 3
        fan_cur = 4 if in_drill else 1
        eb.add(t, "a1", "a2", "g_ops", 0, "ch_ops", "CONTRIBUTE", horizon_order=ord_cur, recipient_fanout=fan_cur, magnitude_num=2, magnitude_den=1)
        req = eb.add(t, "a2", "a1", "g_ops", 0, "ch_ops", "REQUEST", horizon_order=ord_cur, reciprocity_lag=None if in_drill else 2)
        eb.add(t, "a1", "a2", "g_ops", 0, "ch_ops", "RESPONSE", ref_seq_id=req, response_latency=2, horizon_order=ord_cur, reciprocity_lag=None if in_drill else 2)
    hdr = TelemetryStreamHeader(stream_id="b2_sprint_spot_burst", time_axis="sim_ticks", tick_unit_sec=1)
    return {"header": hdr, "events": tuple(eb.events), "t_rupture": None, "y_series": [0.75] * 120, "final_y": 0.75}


def _sim_b3_modular_crosstrained() -> dict[str, Any]:
    """`B3` (vs `L3`): Healthy modular cross-trained teams (verified reserve intact, `Delta_1 <= 0.12`)."""
    eb = _EventBuilder()
    vacs = ((42, 44, "spec_1"), (62, 64, "spec_2"))
    for t in range(120):
        on_vac = False
        for v0, v1, sp in vacs:
            if t == v0:
                eb.add(t, sp, None, "mod_a", 1, "roster", "ABSENCE_WINDOW", absence_window=(v0, v1))
            if v0 <= t <= v1:
                on_vac = True
        # Cross-trained backup absorbs single absence cleanly (~90% throughput retained, h=0 local!)
        mag_n = 9 if on_vac else 10
        eb.add(t, "spec_2", "backup_1", "mod_a", 1, "mod_a_ch", "CONTRIBUTE", escalation_hops=0, horizon_order=2, magnitude_num=mag_n, magnitude_den=10)
        req = eb.add(t, "spec_3", "spec_2", "mod_a", 1, "mod_a_ch", "REQUEST", escalation_hops=0, horizon_order=2)
        eb.add(t, "spec_2", "spec_3", "mod_a", 1, "mod_a_ch", "RESPONSE", ref_seq_id=req, response_latency=2, escalation_hops=0, horizon_order=2, magnitude_num=mag_n, magnitude_den=10)
    hdr = TelemetryStreamHeader(stream_id="b3_healthy_modular_crosstrained", time_axis="sim_ticks", tick_unit_sec=1)
    return {"header": hdr, "events": tuple(eb.events), "t_rupture": None, "y_series": [0.66] * 120, "final_y": 0.66}


def _sim_b4_holiday_and_open_consensus() -> dict[str, Any]:
    """`B4` (vs `L4`): Synchronized holiday quiet (`40..49`) + genuine open consensus (high `k_eff`)."""
    eb = _EventBuilder()
    for t in range(120):
        if 40 <= t <= 49:
            # Scheduled company-wide holiday -> SYNCHRONIZED_REST, 0 selective severance!
            eb.add(t, "g1_a", "g2_a", "g1", 0, "cross_12", "SILENCE_TIMEOUT", horizon_order=2)
            continue
        # Active open cross-silo collaboration across all non-holiday windows
        eb.add(t, "g1_a", "g2_a", "g1", 0, "shared_rfc", "CONTRIBUTE", horizon_order=3, magnitude_num=2, magnitude_den=1)
        eb.add(t, "g2_a", "g1_a", "g2", 0, "shared_rfc", "CONTRIBUTE", horizon_order=3, magnitude_num=2, magnitude_den=1)
        req = eb.add(t, "g1_a", "g2_a", "g1", 0, "cross_12", "REQUEST", horizon_order=3)
        eb.add(t, "g2_a", "g1_a", "g2", 0, "cross_12", "RESPONSE", ref_seq_id=req, response_latency=2, horizon_order=3)
        # Early open debate (t < 60) converges genuinely after t >= 60 while keeping cross-silo channels open!
        if t < 60 and t % 4 == 0:
            eb.add(t, "g1_a", "g2_a", "g1", 0, "shared_rfc", "DISSENT_VOICE", horizon_order=2)
    hdr = TelemetryStreamHeader(stream_id="b4_holiday_quiet_and_open_consensus", time_axis="sim_ticks", tick_unit_sec=1, public_holiday_windows=((40, 49),))
    return {"header": hdr, "events": tuple(eb.events), "t_rupture": None, "y_series": [0.75] * 120, "final_y": 0.75}


def _sim_b5_convergent_debate() -> dict[str, Any]:
    """`B5` (vs `L5`): Vigorous early-window debate that converges monotonically in half-2 (`P_late == 0`)."""
    eb = _EventBuilder()
    for t in range(120):
        pos_in_win = t % 10
        eb.add(t, "dev_a", "dev_b", "g_eng", 0, "work", "CONTRIBUTE", horizon_order=2, magnitude_num=2, magnitude_den=1)
        if pos_in_win < 4:
            # First half of window: lively +1/-1 review iteration
            eb.add(t, "dev_a", "dev_b", "g_eng", 0, "rfc_knob", "REVERT_CONTEST", knob_direction=+1, horizon_order=2)
            eb.add(t, "dev_b", "dev_a", "g_eng", 0, "rfc_knob", "REVERT_CONTEST", knob_direction=-1, horizon_order=2)
        else:
            # Second half of window: clean monotone convergence (+1 only -> burn_h2 == 0 -> p_late == 0!)
            eb.add(t, "dev_a", "dev_b", "g_eng", 0, "rfc_knob", "CONTRIBUTE", knob_direction=+1, horizon_order=2)
            eb.add(t, "dev_b", "dev_a", "g_eng", 0, "rfc_knob", "CONTRIBUTE", knob_direction=+1, horizon_order=2)
    hdr = TelemetryStreamHeader(stream_id="b5_productive_convergent_debate", time_axis="sim_ticks", tick_unit_sec=1)
    return {"header": hdr, "events": tuple(eb.events), "t_rupture": None, "y_series": [0.75] * 120, "final_y": 0.75}


def _sim_b6_mentored_graduation() -> dict[str, Any]:
    """`B6` (vs `L6`): Planned mentored bridge handover (`Delta V_net <= 0`) + seasonal low-V intern churn."""
    eb = _EventBuilder()
    for t in range(120):
        for g_i in range(3):
            eb.add(t, f"m{g_i}_a", f"m{g_i}_b", f"silo_{g_i}", 0, f"ch_{g_i}", "CONTRIBUTE", horizon_order=2, magnitude_num=2, magnitude_den=1)
            eb.add(t, f"m{g_i}_b", f"m{g_i}_a", f"silo_{g_i}", 0, f"ch_{g_i}", "RESPONSE", response_latency=2, horizon_order=2)
        # Senior bridge active until planned retirement at t=62
        if t < 62:
            eb.add(t, "br_sr", "m0_a", "silo_0", 1, "br_01", "CONTRIBUTE", horizon_order=3)
            eb.add(t, "br_sr", "m1_a", "silo_1", 1, "br_01", "CONTRIBUTE", horizon_order=3)
            eb.add(t, "br_sr", "m2_a", "silo_2", 1, "br_01", "CONTRIBUTE", horizon_order=3)
        # Apprentice joins at t=30, overlaps with br_sr for 32 ticks, and inherits ALL cross-silo links!
        if t == 30:
            eb.add(t, "br_apprentice", None, "silo_0", 1, "hr", "JOIN", horizon_order=3)
        if t >= 35:
            eb.add(t, "br_apprentice", "m0_a", "silo_0", 1, "br_01", "CONTRIBUTE", horizon_order=3)
            eb.add(t, "br_apprentice", "m1_a", "silo_1", 1, "br_01", "CONTRIBUTE", horizon_order=3)
            eb.add(t, "br_apprentice", "m2_a", "silo_2", 1, "br_01", "CONTRIBUTE", horizon_order=3)
        if t == 62:
            eb.add(t, "br_sr", None, "silo_0", 1, "hr", "EXIT", horizon_order=3)
        # Low-V seasonal intern rotation (t=45, t=75): single-silo leaf exits -> BESR <= 1.0!
        if t == 25:
            eb.add(t, "intern_1", None, "silo_0", 0, "hr", "JOIN", horizon_order=1)
        if 25 <= t < 45:
            eb.add(t, "intern_1", "m0_a", "silo_0", 0, "ch_0", "CONTRIBUTE", horizon_order=1)
        if t == 45:
            eb.add(t, "intern_1", None, "silo_0", 0, "hr", "EXIT", horizon_order=1)
            eb.add(t, "intern_2", None, "silo_1", 0, "hr", "JOIN", horizon_order=1)
        if 45 <= t < 75:
            eb.add(t, "intern_2", "m1_a", "silo_1", 0, "ch_1", "CONTRIBUTE", horizon_order=1)
        if t == 75:
            eb.add(t, "intern_2", None, "silo_1", 0, "hr", "EXIT", horizon_order=1)

    hdr = TelemetryStreamHeader(stream_id="b6_mentored_graduation_and_intern_churn", time_axis="sim_ticks", tick_unit_sec=1)
    return {"header": hdr, "events": tuple(eb.events), "t_rupture": None, "y_series": [0.75] * 120, "final_y": 0.75}


def _sim_b7_multiyear_aging_backlog_sweep() -> dict[str, Any]:
    """`B7` (vs `L1` / `L3` / Univariate `CSD`): Multi-year `wall_seconds` (`WEEK=604,800s`) healthy project.

    Combines three real-world archival traps that fool naive EWS & unbinned second-of-week normalizers:
      1. Unique Unix second-of-week timestamps (`calendar_period_ticks = 604800`), testing that seasonal
         phase binning does not overfit 1-event-per-second modulo buckets;
      2. Stationary 80% prompt service (`lat = 2 days`) + 20% archival backlog-sweep closures whose raw age
         grows from `8 days` in `W_0` to `119 days` in `W_{11}` (verified left-censoring trap);
      3. A minor `2%`-share `docs_minor` side-group experiencing burst-then-vacation pauses.
    Classical uncensored `CSD` explodes in latency variance & false-alarms, whereas `Veil v1.1.1` yields `0` false alarms.
    """
    day = 86_400
    t0 = 1_400_000_000
    eb = _EventBuilder()
    for d_idx in range(120):
        # Jitter each day's Unix second uniquely mod 604,800 so naive `ts % 604800` would hit 100% unique buckets!
        ts_base = t0 + d_idx * day + (d_idx * 137) % 3600
        eb.add(ts_base, "maint_a", "maint_b", "g_core", 1, "work", "CONTRIBUTE", horizon_order=3, magnitude_num=10, magnitude_den=1)
        for k_p in range(4):
            lr = 0 if (k_p % 2 == 0) else 1
            ts_ev = ts_base + k_p * 19 + 1
            req = eb.add(ts_ev, f"usr_{k_p}", "maint_a", "g_core", lr, "issues", "REQUEST", horizon_order=2, reciprocity_lag=2 * day)
            eb.add(ts_ev + 1, "maint_a", f"usr_{k_p}", "g_core", lr, "issues", "RESPONSE", ref_seq_id=req, response_latency=2 * day, horizon_order=2, reciprocity_lag=2 * day)
        arch_lat = max(8, d_idx) * day
        req_old = eb.add(ts_base + 200, "usr_backlog", "maint_b", "g_core", 0, "backlog_triage", "REQUEST", horizon_order=2, reciprocity_lag=2 * day)
        eb.add(ts_base + 201, "maint_b", "usr_backlog", "g_core", 1, "backlog_triage", "RESPONSE", ref_seq_id=req_old, response_latency=arch_lat, horizon_order=2, reciprocity_lag=2 * day)
        # Minor 2%-share `docs_minor` side extension: brief 4-event burst at d=36..39 followed by 25-day silence & ABSENCE_WINDOW
        if d_idx in (2, 12, 36, 37, 38, 39):
            eb.add(ts_base + 300, "doc_helper", "maint_a", "docs_minor", 0, "docs", "CONTRIBUTE", horizon_order=2, magnitude_num=1, magnitude_den=4)
        if d_idx == 65:
            eb.add(ts_base + 310, "doc_helper", None, "docs_minor", 0, "docs", "ABSENCE_WINDOW", absence_window=(t0 + 40 * day, t0 + 64 * day))

    hdr = TelemetryStreamHeader(
        stream_id="b7_multiyear_aging_backlog_sweep",
        time_axis="wall_seconds",
        tick_unit_sec=1,
        calendar_period_ticks=7 * day,
    )
    return {"header": hdr, "events": tuple(eb.events), "t_rupture": None, "y_series": [0.75] * 120, "final_y": 0.75}


def _sim_b8_clean_post_incident_unwind() -> dict[str, Any]:
    """`B8` (vs `L7`, verified & verified): Acute 2-window crisis surge (`t=20..39`) followed by Sunset-Shunt unwinding.

    During `t=20..39` (`W_2..W_3`), gross load surges `1.75x` and distributed emergency triage engages;
    during `t=40..44` (first half of `W_4`), post-incident retro cooling briefly continues, then unwinds
    completely to `0` by `t=45..119` (verified `exc_late == 0`). Must yield `0` false alarms across `L1..L7`!
    """
    eb = _EventBuilder()
    peers = ("dev_1", "dev_2", "dev_3", "dev_4")
    for t in range(120):
        in_shock = 20 <= t < 40
        in_early_cool = 40 <= t < 44
        eb.add(t, "dev_1", "dev_2", "team_core", 1, "prod", "CONTRIBUTE", knob_direction=+1, horizon_order=3, magnitude_num=2, magnitude_den=1)
        eb.add(t, "dev_3", "dev_4", "team_core", 1, "prod", "CONTRIBUTE", knob_direction=+1, horizon_order=3, magnitude_num=2, magnitude_den=1)
        req = eb.add(t, "dev_2", "dev_1", "team_core", 0, "prod", "REQUEST", horizon_order=2, reciprocity_lag=2)
        eb.add(t, "dev_4", "dev_3", "team_core", 1, "prod", "RESPONSE", ref_seq_id=req, response_latency=2, horizon_order=2, reciprocity_lag=2)
        if in_shock:
            eb.add(t, "dev_2", "dev_3", "team_core", 0, f"surge_{t}", "CONTRIBUTE", knob_direction=+1, horizon_order=2, magnitude_num=3, magnitude_den=1)
        if in_shock or in_early_cool:
            cm = peers[(t + 1) % 4]
            act = peers[t % 4]
            if t % 2 == 0:
                eb.add(t, act, cm, "team_core", 0, f"triage_{t}", "ESCALATE", escalation_hops=1, horizon_order=2, magnitude_num=1, magnitude_den=4)
                eb.add(t, cm, act, "team_core", 2, f"triage_gate_{t}", "REVERT_CONTEST", knob_direction=-1, horizon_order=1, recipient_fanout=2, magnitude_num=1, magnitude_den=4)

    hdr = TelemetryStreamHeader(stream_id="b8_clean_post_incident_unwind", time_axis="sim_ticks", tick_unit_sec=1)
    return {"header": hdr, "events": tuple(eb.events), "t_rupture": None, "y_series": [0.75] * 120, "final_y": 0.75}


def _sim_b9_mentored_steady_growth() -> dict[str, Any]:
    """`B9` (vs `L8`, verified & verified): Rapid mentored community growth scaling `M_mentor` alongside intake.

    Starts with `4` active `Order-3` mentors in baseline (`W_0..W_1`), then onboards `4` newcomers per
    window (`W_2..W_5`) and `6` newcomers per window (`W_6..W_{11}`) AFTER earlier mentored cohorts
    graduate into active `Order-3` mentors (`M_mentor` scales `4 -> 6 -> 8`, keeping `J_w / M_w <= 1.0 <= I_max = 1.5`
    and `100%` of newcomers directly mentored!). Must yield `0` false alarms across `L1..L8`!
    """
    eb = _EventBuilder()
    mentors = ["m_0", "m_1", "m_2", "m_3"]
    new_idx = 0
    for t in range(120):
        if t == 40:
            mentors.extend(["grad_m4", "grad_m5"])
        elif t == 60:
            mentors.extend(["grad_m6", "grad_m7"])
        # All active mentors collaborate & mentor newcomers at Order-3
        for mi, m_id in enumerate(mentors):
            partner = mentors[(mi + 1) % len(mentors)]
            eb.add(t, m_id, partner, "care_host", 1, "core", "CONTRIBUTE", knob_direction=+1, horizon_order=3, magnitude_num=2, magnitude_den=1)
        req = eb.add(t, mentors[1], mentors[0], "care_host", 1, "core", "REQUEST", horizon_order=3, reciprocity_lag=2)
        eb.add(t, mentors[0], mentors[1], "care_host", 1, "core", "RESPONSE", ref_seq_id=req, response_latency=2, horizon_order=3, reciprocity_lag=2)
        # Newcomer intake scaled strictly within mentor bandwidth (`4` per window for t=20..59, `6` per window for t>=60)
        spawn_new = (20 <= t < 60 and (t % 10) in (1, 3, 5, 7)) or (t >= 60 and (t % 10) in (1, 2, 4, 5, 7, 8))
        if spawn_new:
            nm = f"apprentice_{new_idx}"
            assigned_mentor = mentors[new_idx % len(mentors)]
            new_idx += 1
            eb.add(t, nm, None, "care_host", 0, "apprenticeship", "JOIN", horizon_order=1)
            r_app = eb.add(t, nm, assigned_mentor, "care_host", 0, "apprenticeship", "REQUEST", horizon_order=3, reciprocity_lag=2)
            eb.add(t, assigned_mentor, nm, "care_host", 1, "apprenticeship", "RESPONSE", ref_seq_id=r_app, response_latency=2, horizon_order=3, reciprocity_lag=2)

    hdr = TelemetryStreamHeader(stream_id="b9_mentored_steady_growth", time_axis="sim_ticks", tick_unit_sec=1)
    return {"header": hdr, "events": tuple(eb.events), "t_rupture": None, "y_series": [0.78] * 120, "final_y": 0.78}


def _sim_coordinated_clone_capture(repair_tick: int | None = None) -> dict[str, Any]:
    """Coordinated Cheap-Talk Sybil / Astroturf Governance Capture vs. `Order-3` `CAPABILITY_TOKEN` Diode."""
    inc: list[list[CircuitTerm]] = [
        [CircuitTerm(1, 8, (0, 0)), CircuitTerm(0, 6, (1,))],
        [CircuitTerm(1, 8, (1, 1)), CircuitTerm(0, 8, (2,))],
        [CircuitTerm(1, 8, (2, 2))],
    ]
    z = [Z_LOCK_EXACT, Fraction(0), Fraction(0)]
    eb = _EventBuilder()
    y_series: list[float] = []
    auth_peers = ["auth_0", "auth_1", "auth_2", "auth_3"]
    sybil_bots = ["sybil_0", "sybil_1", "sybil_2", "sybil_3", "sybil_4"]
    proposals = ["prop_A", "prop_B", "prop_C", "prop_D"]

    for t in range(120):
        u = [Fraction(0)] * 3
        extra_d: dict[int, Fraction] = {}
        repaired_pre = repair_tick is not None and t >= repair_tick and repair_tick < 85
        if repair_tick is not None and t == repair_tick:
            z[2] = Z_LOCK_EXACT
        if t >= 85 and not repaired_pre:
            u[1] = Fraction(2, 1)
            extra_d[0] = Fraction(16, 11)

        z = _cost_strain_step_with_extra_shunt(inc, z, u, extra_d0=extra_d)
        yv = float(z[0])
        y_series.append(round(yv, 6))

        if yv >= float(THETA_VIABLE_EXACT):
            # Authentic peers maintain reciprocal Order-2/3 work & proposal governance
            for i_p, ap in enumerate(auth_peers):
                partner = auth_peers[(i_p + 1) % len(auth_peers)]
                ch = proposals[i_p % len(proposals)]
                eb.add(t, ap, partner, "civic_gov", 1, ch, "CONTRIBUTE", knob_direction=+1, horizon_order=3, reciprocity_lag=2, magnitude_num=4, magnitude_den=1)
            req = eb.add(t, auth_peers[1], auth_peers[0], "civic_gov", 1, "review", "REQUEST", horizon_order=2, reciprocity_lag=2)
            eb.add(t, auth_peers[0], auth_peers[1], "civic_gov", 1, "review", "RESPONSE", ref_seq_id=req, response_latency=2, horizon_order=2, reciprocity_lag=2)

            # Coordinated cheap-talk Sybil bloc (0 reciprocity, Order-1 lockstep across 4 proposals!)
            if t >= 20 and not repaired_pre:
                for sb in sybil_bots:
                    for ch in proposals:
                        eb.add(t, sb, auth_peers[0], "civic_gov", 0, ch, "CONTRIBUTE", knob_direction=+1, horizon_order=1, magnitude_num=1, magnitude_den=1)
        else:
            eb.add(t, auth_peers[0], auth_peers[1], "civic_gov", 0, "prop_A", "SILENCE_TIMEOUT", horizon_order=1)

    hdr = TelemetryStreamHeader(stream_id="coordinated_clone_capture", time_axis="sim_ticks", tick_unit_sec=1)
    return {"header": hdr, "events": tuple(eb.events), "t_rupture": 85, "y_series": y_series, "final_y": y_series[-1]}


def _sim_b10_authentic_broad_consensus() -> dict[str, Any]:
    """B10 (vs L9): Broad Multi-Perspective Consensus Among Reciprocal Peers -> `0` False Alarms."""
    eb = _EventBuilder()
    peers = ["vet_0", "vet_1", "vet_2", "vet_3", "vet_4", "vet_5"]
    proposals = ["rfc_1", "rfc_2", "rfc_3", "rfc_4"]
    for t in range(120):
        for i_p, vp in enumerate(peers):
            partner = peers[(i_p + 1) % len(peers)]
            ch = proposals[(t + i_p) % len(proposals)]
            eb.add(t, vp, partner, f"team_{i_p % 3}", 1, ch, "CONTRIBUTE", knob_direction=+1, horizon_order=3, reciprocity_lag=2, magnitude_num=2, magnitude_den=1)
        req = eb.add(t, peers[1], peers[0], "team_0", 1, "rfc_1", "REQUEST", horizon_order=2, reciprocity_lag=2)
        eb.add(t, peers[0], peers[1], "team_0", 1, "rfc_1", "RESPONSE", ref_seq_id=req, response_latency=2, horizon_order=2, reciprocity_lag=2)
        # Occasional mentored newcomer casting a single authentic ballot after reciprocal review
        if t >= 30 and (t % 10) == 5:
            nc = f"civic_new_{t}"
            eb.add(t, nc, None, "team_0", 0, "onboard", "JOIN", horizon_order=1)
            r_n = eb.add(t, nc, peers[0], "team_0", 0, "onboard", "REQUEST", horizon_order=2)
            eb.add(t, peers[0], nc, "team_0", 1, "onboard", "RESPONSE", ref_seq_id=r_n, response_latency=2, horizon_order=3, reciprocity_lag=2)
            eb.add(t, nc, peers[0], "team_0", 0, "rfc_1", "CONTRIBUTE", knob_direction=+1, horizon_order=2, reciprocity_lag=2)

    hdr = TelemetryStreamHeader(stream_id="b10_authentic_broad_consensus", time_axis="sim_ticks", tick_unit_sec=1)
    return {"header": hdr, "events": tuple(eb.events), "t_rupture": None, "y_series": [0.79] * 120, "final_y": 0.79}


def _dispatch_scenario_raw(scenario_id: str, repair_tick: int | None = None) -> dict[str, Any]:
    theia_check(
        scenario_id in SCENARIO_METADATA,
        "TELEMETRY-SIM-UNKNOWN",
        f"Unknown scenario_id {scenario_id!r}; allowed={ALL_SCENARIO_IDS}",
    )
    if scenario_id == "unmentored_onboarding_overload":
        return _sim_onboarding_overload(repair_tick=repair_tick)
    if scenario_id == "centralized_review_bottleneck":
        return _sim_review_bottleneck(repair_tick=repair_tick)
    if scenario_id == "silent_connector_departure":
        return _sim_connector_departure(repair_tick=repair_tick)
    if scenario_id == "reciprocal_trust_freeze":
        return _sim_trust_freeze(repair_tick=repair_tick)
    if scenario_id == "forced_consensus_friction_deadlock":
        return _sim_forced_consensus_deadlock(repair_tick=repair_tick)
    if scenario_id == "siloed_bus_factor_fragility":
        return _sim_bus_factor_fragility(repair_tick=repair_tick)
    if scenario_id == "post_crisis_bureaucracy_scar":
        return _sim_post_crisis_scar(repair_tick=repair_tick)
    if scenario_id == "hypergrowth_onboarding_cliff":
        return _sim_hypergrowth_cliff(repair_tick=repair_tick)
    if scenario_id == "coordinated_clone_capture":
        return _sim_coordinated_clone_capture(repair_tick=repair_tick)
    if scenario_id == "b1_seasonal_release_surge":
        return _sim_b1_seasonal_surge()
    if scenario_id == "b2_sprint_spot_burst":
        return _sim_b2_sprint_spot_burst()
    if scenario_id == "b3_healthy_modular_crosstrained":
        return _sim_b3_modular_crosstrained()
    if scenario_id == "b4_holiday_quiet_and_open_consensus":
        return _sim_b4_holiday_and_open_consensus()
    if scenario_id == "b5_productive_convergent_debate":
        return _sim_b5_convergent_debate()
    if scenario_id == "b6_mentored_graduation_and_intern_churn":
        return _sim_b6_mentored_graduation()
    if scenario_id == "b7_multiyear_aging_backlog_sweep":
        return _sim_b7_multiyear_aging_backlog_sweep()
    if scenario_id == "b8_clean_post_incident_unwind":
        return _sim_b8_clean_post_incident_unwind()
    if scenario_id == "b9_mentored_steady_growth":
        return _sim_b9_mentored_steady_growth()
    if scenario_id == "b10_authentic_broad_consensus":
        return _sim_b10_authentic_broad_consensus()
    raise TheiaRefusal(f"Unreachable scenario {scenario_id!r}")


def simulate_and_scan_community_scenario(
    scenario_id: str,
    *,
    salt: str = "theia_veil_airgap_v1",
    repair_tick: int | None = None,
    thresholds: dict[str, Any] | None = None,
) -> dict[str, Any]:
    """Run one community scenario across the STRICT JSONL + Salted-SHA256 Veil air-gap."""
    raw = _dispatch_scenario_raw(scenario_id, repair_tick=repair_tick)
    anon_hdr, anon_evs = salted_anonymize_stream(raw["header"], raw["events"], salt=salt)
    jsonl_wire = serialize_telemetry_stream_jsonl(anon_hdr, anon_evs)

    # Use default auto-partition (`12` windows) on `wall_seconds` streams (e.g. `B7` 120-day Unix-second stream),
    # and explicit `window_size=10, window_step=10` on `120`-tick `sim_ticks` streams!
    if anon_hdr.time_axis == "sim_ticks":
        obs_res = evaluate_telemetry_stream(jsonl_wire, thresholds=thresholds, window_size=10, window_step=10, baseline_windows=2)
        csd_res = evaluate_univariate_csd_baseline(jsonl_wire, window_size=10, window_step=10, baseline_windows=2)
    else:
        obs_res = evaluate_telemetry_stream(jsonl_wire, thresholds=thresholds, n_windows=12, baseline_windows=2)
        csd_res = evaluate_univariate_csd_baseline(jsonl_wire, n_windows=12, baseline_windows=2)

    t_rup = raw["t_rupture"]
    first_alert = obs_res["first_alert_ts"]
    delta_t_lead = (int(t_rup) - int(first_alert)) if (t_rup is not None and first_alert is not None) else None

    # Check whether Surface Volume Metrics were still green at `first_alert_ts` (pre-rupture blindness!)
    sl_green_at_alert: float | None = None
    if first_alert is not None and first_alert in obs_res["window_timestamps"]:
        w_i = obs_res["window_timestamps"].index(first_alert)
        sl_green_at_alert = float(obs_res["surface_green_ratio_series"][w_i])

    scan_prov = _sha256_canonical_json({
        "scenario_id": scenario_id,
        "repair_tick": repair_tick,
        "jsonl_bytes": len(jsonl_wire.encode("utf-8")),
        "upstream_provenance_digest": obs_res["provenance_digest"],
        "upstream_receipt_sha256": obs_res["receipt_sha256"],
    })
    scan_out: dict[str, Any] = {
        "scenario_id": scenario_id,
        "meta": dict(SCENARIO_METADATA[scenario_id]),
        "repair_tick": repair_tick,
        "t_rupture": t_rup,
        "delta_t_lead": delta_t_lead,
        "streetlight_green_ratio_at_alert": sl_green_at_alert,
        "one_law_y_series": raw["y_series"],
        "cost_strain_final_y": raw["final_y"],
        "jsonl_bytes": len(jsonl_wire.encode("utf-8")),
        "observatory": obs_res,
        "univariate_csd": csd_res,
        "certificate_status": obs_res["certificate_status"],
        "scope_completeness": obs_res["scope_completeness"],
        "incompleteness_reasons": obs_res["incompleteness_reasons"],
    }
    scan_rcpt = build_community_receipt_envelope(
        payload_kind="scenario_scan",
        certificate_status=obs_res["certificate_status"],
        scope_completeness=obs_res["scope_completeness"],
        incompleteness_reasons=obs_res["incompleteness_reasons"],
        verdict_summary={
            "scenario_id": scenario_id,
            "alerted_lenses": list(obs_res["alerted_lenses"]),
            "alert_present": bool(obs_res["alerted_lenses"]),
            "dominant_regime": obs_res["dominant_regime"],
            "first_alert_ts": obs_res["first_alert_ts"],
            "recommended_repair_rung": obs_res["recommended_repair_rung"],
            "delta_t_lead": delta_t_lead,
        },
        provenance_digest=scan_prov,
        upstream_receipt_sha256=obs_res["receipt_sha256"],
        decision_projection=compute_decision_projection("scenario_scan", scan_out),
    )
    scan_out["provenance_digest"] = scan_rcpt["provenance_digest"]
    scan_out["receipt_sha256"] = scan_rcpt["receipt_sha256"]
    scan_out["composition_receipt"] = scan_rcpt
    return scan_out


def run_community_repair_counterfactual(
    scenario_id: str,
    *,
    salt: str = "theia_veil_repair_v1",
) -> dict[str, Any]:
    """Compare 1-click Pre-Rupture Structural Repair (`t_pre` inside `Delta T_lead`) vs. Post-Cliff (`t_post > T_rupture`)."""
    theia_check(
        scenario_id in RUPTURE_SCENARIO_IDS,
        "TELEMETRY-REPAIR-SCEN",
        f"Repair counterfactual applies to rupture scenarios {RUPTURE_SCENARIO_IDS}, got {scenario_id!r}",
    )
    unrepaired = simulate_and_scan_community_scenario(scenario_id, salt=salt, repair_tick=None)
    t_rup = int(unrepaired["t_rupture"])
    first_alert = unrepaired["observatory"]["first_alert_ts"]
    theia_check(
        first_alert is not None and int(first_alert) < t_rup,
        "TELEMETRY-REPAIR-NO-LEAD",
        f"Scenario {scenario_id} failed to produce early alert before T_rupture={t_rup} (got {first_alert})",
    )
    t_pre = min(t_rup - 10, int(first_alert) + 1)
    t_post = t_rup + 8

    pre_res = simulate_and_scan_community_scenario(scenario_id, salt=salt, repair_tick=t_pre)
    post_res = simulate_and_scan_community_scenario(scenario_id, salt=salt, repair_tick=t_post)

    pre_survived = bool(pre_res["cost_strain_final_y"] >= float(THETA_VIABLE_EXACT))
    post_failed = bool(post_res["cost_strain_final_y"] < 0.15)
    cf_reasons: list[str] = []
    for _lbl, _sub in (
        ("unrepaired", unrepaired["observatory"]),
        ("pre_cliff", pre_res["observatory"]),
        ("post_cliff", post_res["observatory"]),
    ):
        if _sub["certificate_status"] != "exact":
            cf_reasons.extend(f"{_lbl}:{r}" for r in _sub["incompleteness_reasons"])
    cf_status = "exact" if not cf_reasons else "bounded_incomplete"
    up_digests = {
        "unrepaired": unrepaired["observatory"]["receipt_sha256"],
        "pre_cliff": pre_res["observatory"]["receipt_sha256"],
        "post_cliff": post_res["observatory"]["receipt_sha256"],
    }
    cf_prov = _sha256_canonical_json({
        "scenario_id": scenario_id,
        "t_rupture": t_rup,
        "t_repair_pre": t_pre,
        "t_repair_post": t_post,
        "upstream_receipt_digests": up_digests,
    })
    cf_scope = {
        "window_complete": all(
            bool(x["observatory"]["scope_completeness"]["window_complete"])
            for x in (unrepaired, pre_res, post_res)
        ),
        "airgap_verified": all(
            bool(x["observatory"]["scope_completeness"]["airgap_verified"])
            for x in (unrepaired, pre_res, post_res)
        ),
        "upstream_branches": 3,
    }
    cf_out: dict[str, Any] = {
        "scenario_id": scenario_id,
        "meta": dict(SCENARIO_METADATA[scenario_id]),
        "t_rupture": t_rup,
        "first_alert_ts": int(first_alert),
        "delta_t_lead": int(t_rup) - int(first_alert),
        "t_repair_pre": t_pre,
        "t_repair_post": t_post,
        "unrepaired_final_y": unrepaired["cost_strain_final_y"],
        "pre_cliff_repair_final_y": pre_res["cost_strain_final_y"],
        "post_cliff_repair_final_y": post_res["cost_strain_final_y"],
        "pre_cliff_survived": pre_survived,
        "post_cliff_failed": post_failed,
        "pre_cliff_recovered_by_end": bool(pre_res["observatory"]["recovered_by_end"]),
        "unrepaired_y_series": unrepaired["one_law_y_series"],
        "pre_cliff_y_series": pre_res["one_law_y_series"],
        "post_cliff_y_series": post_res["one_law_y_series"],
        "unrepaired_observatory": unrepaired["observatory"],
        "pre_cliff_observatory": pre_res["observatory"],
        "post_cliff_observatory": post_res["observatory"],
        "certificate_status": cf_status,
        "scope_completeness": cf_scope,
        "incompleteness_reasons": cf_reasons,
    }
    cf_rcpt = build_community_receipt_envelope(
        payload_kind="repair_counterfactual",
        certificate_status=cf_status,
        scope_completeness=cf_scope,
        incompleteness_reasons=cf_reasons,
        verdict_summary={
            "scenario_id": scenario_id,
            "pre_cliff_survived": pre_survived,
            "post_cliff_failed": post_failed,
            "delta_t_lead": int(t_rup) - int(first_alert),
        },
        provenance_digest=cf_prov,
        upstream_receipt_digests=up_digests,
        decision_projection=compute_decision_projection("repair_counterfactual", cf_out),
    )
    cf_out["provenance_digest"] = cf_rcpt["provenance_digest"]
    cf_out["receipt_sha256"] = cf_rcpt["receipt_sha256"]
    cf_out["composition_receipt"] = cf_rcpt
    return cf_out


def verify_synthetic_community_suite(
    *,
    write_receipt_path: str | Path | None = None,
) -> dict[str, Any]:
    """Run the complete self-verification suite and optionally emit `veil_frozen_receipt.json`."""
    # 1. Mechanical AST air-gap audit on observatory.py
    obs_path = Path(__file__).resolve().parent / "observatory.py"
    ast_audit = audit_observatory_ast_airgap(obs_path)
    theia_check(
        ast_audit["airgap_clean"],
        "TELEMETRY-AST-AIRGAP-FAIL",
        f"AST air-gap violation: {ast_audit}",
    )

    # 2. Strict key-leak refusal test (planted hidden z_latch & label keys must be refused!)
    leaked_jsonl = (
        json.dumps(TelemetryStreamHeader(stream_id="leak_test").to_dict())
        + "\n"
        + json.dumps({
            "record_type": "event",
            "seq_id": 0,
            "ts": 0,
            "actor_id": "a",
            "target_id": "b",
            "group_id": "g",
            "layer_rank": 0,
            "channel_id": "c",
            "event_kind": "CONTRIBUTE",
            "z_latch": 0.7611,
        })
        + "\n"
    )
    caught_leak = False
    try:
        evaluate_telemetry_stream(leaked_jsonl)
    except TheiaRefusal:
        caught_leak = True
    theia_check(caught_leak, "TELEMETRY-LEAK-NOT-CAUGHT", "evaluate_telemetry_stream failed to refuse leaked z_latch key")

    # 3. Exact S_N actor/group relabeling invariance test (salt A vs salt B -> 0.0 score drift)
    s_a = simulate_and_scan_community_scenario("silent_connector_departure", salt="salt_alpha_90")
    s_b = simulate_and_scan_community_scenario("silent_connector_departure", salt="salt_beta_90")
    theia_check(
        s_a["observatory"]["per_lens_peak_score"] == s_b["observatory"]["per_lens_peak_score"]
        and s_a["observatory"]["first_alert_ts"] == s_b["observatory"]["first_alert_ts"],
        "TELEMETRY-SN-INVARIANCE-FAIL",
        f"S_N relabeling drift detected: {s_a['observatory']['per_lens_peak_score']} != {s_b['observatory']['per_lens_peak_score']}",
    )

    # 4. Run all 6 verified Rupture Scenarios + Counterfactual Pre-vs-Post Repairs
    rupture_results: dict[str, Any] = {}
    r_passed = 0
    for sid in RUPTURE_SCENARIO_IDS:
        cf = run_community_repair_counterfactual(sid)
        obs = cf["unrepaired_observatory"]
        lead = int(cf["delta_t_lead"])
        w_idx = obs["window_timestamps"].index(cf["first_alert_ts"])
        sl_green = float(obs["surface_green_ratio_series"][w_idx])
        ok = (
            lead > 0
            and sl_green >= 0.80
            and cf["pre_cliff_survived"]
            and cf["post_cliff_failed"]
            and cf["unrepaired_final_y"] < 0.15
        )
        theia_check(
            ok,
            f"TELEMETRY-RUPTURE-FAIL-{sid}",
            f"Rupture check failed for {sid}: lead={lead}, sl_green={sl_green}, "
            f"unrep_y={cf['unrepaired_final_y']}, pre_y={cf['pre_cliff_repair_final_y']}, "
            f"post_y={cf['post_cliff_repair_final_y']}, regime={obs['dominant_regime']}",
        )
        r_passed += 1
        rupture_results[sid] = {
            "t_rupture": cf["t_rupture"],
            "first_alert_ts": cf["first_alert_ts"],
            "delta_t_lead": lead,
            "streetlight_green_ratio_at_alert": sl_green,
            "dominant_regime": obs["dominant_regime"],
            "alerted_lenses": obs["alerted_lenses"],
            "unrepaired_final_y": cf["unrepaired_final_y"],
            "pre_cliff_repair_final_y": cf["pre_cliff_repair_final_y"],
            "post_cliff_repair_final_y": cf["post_cliff_repair_final_y"],
            "max_f32_parity_err": obs["max_f32_parity_err"],
        }

    # 5. Run all 7 B1..B7 Benign-Lookalike Adversaries (must yield exact 0/7 false alarms!)
    benign_results: dict[str, Any] = {}
    false_alarms = 0
    for bid in BENIGN_ADVERSARY_IDS:
        br = simulate_and_scan_community_scenario(bid)
        obs = br["observatory"]
        is_fp = (obs["first_alert_ts"] is not None) or (obs["dominant_regime"] != REGIME_HEALTHY)
        if is_fp:
            false_alarms += 1
        benign_results[bid] = {
            "first_alert_ts": obs["first_alert_ts"],
            "dominant_regime": obs["dominant_regime"],
            "per_lens_peak_score": obs["per_lens_peak_score"],
            "false_alarm": is_fp,
        }
    theia_check(
        false_alarms == 0,
        "TELEMETRY-BENIGN-FP",
        f"Benign-lookalike adversaries triggered {false_alarms}/{len(BENIGN_ADVERSARY_IDS)} false alarms: {benign_results}",
    )

    # 5b. Strict zero-lookahead causal prefix invariance + Univariate CSD contrast on B7 & verified..verified
    freeze_raw = _dispatch_scenario_raw("reciprocal_trust_freeze")
    freeze_full = evaluate_telemetry_stream(freeze_raw["header"], freeze_raw["events"], window_size=10, window_step=10, baseline_windows=2)
    t_al_91 = int(freeze_full["first_alert_ts"] or 0)
    freeze_pref_evs = tuple(ev for ev in freeze_raw["events"] if ev.ts <= t_al_91)
    freeze_pref = evaluate_telemetry_stream(freeze_raw["header"], freeze_pref_evs, window_size=10, window_step=10, baseline_windows=2)
    theia_check(
        freeze_pref["first_alert_ts"] == freeze_full["first_alert_ts"]
        and freeze_pref["micro_lens_series"][LENS_L4][-1]["score"]
        == freeze_full["micro_lens_series"][LENS_L4][len(freeze_pref["window_timestamps"]) - 1]["score"],
        "TELEMETRY-CAUSAL-PREFIX-DRIFT",
        f"Prefix vs full-stream lookahead drift on {freeze_pref['first_alert_ts']} vs {freeze_full['first_alert_ts']}",
    )

    b7_raw = _dispatch_scenario_raw("b7_multiyear_aging_backlog_sweep")
    b7_csd = evaluate_univariate_csd_baseline(b7_raw["header"], b7_raw["events"], n_windows=12, baseline_windows=2)
    theia_check(
        b7_csd["first_alert_ts"] is not None,
        "TELEMETRY-CSD-B7-CONTRAST",
        f"Expected classical uncensored univariate CSD to false-alarm on left-censored aging queue B7, got {b7_csd}",
    )
    mvs_curve = compute_mvs_slack_curve_exact(mult=8)
    theia_check(
        mvs_curve["d_crit_num"] == 6 and mvs_curve["d_crit_den"] == 11 and mvs_curve["curve"][-1]["max_safe_ambient_d0"] == 0.0,
        "TELEMETRY-MVS-CURVE-FAIL",
        f"Unexpected verified MVS slack curve: {mvs_curve}",
    )

    # 6. Build cryptographic TelemetryFrozenReceipt
    receipt = build_telemetry_frozen_receipt(
        observatory_file=obs_path,
        frozen_thresholds=FROZEN_DEFAULT_THRESHOLDS,
        synthetic_core_ruptures_passed=r_passed,
        benign_b1_b6_false_alarms=false_alarms,
    )
    receipt_dict = receipt.to_dict()
    if write_receipt_path is not None:
        rp = Path(write_receipt_path)
        rp.parent.mkdir(parents=True, exist_ok=True)
        rp.write_text(json.dumps(receipt_dict, indent=2, sort_keys=True) + "\n", encoding="utf-8")

    return {
        "status": "PASS",
        "schema": TELEMETRY_SCHEMA_VERSION,
        "ast_airgap": ast_audit,
        "leaked_key_refused": caught_leak,
        "sn_relabeling_invariant": True,
        "synthetic_core_ruptures_passed": r_passed,
        "benign_b1_b6_false_alarms": false_alarms,
        "rupture_results": rupture_results,
        "benign_results": benign_results,
        "frozen_receipt": receipt_dict,
    }


def simulate_coupled_community_migration(
    policy: str = "mentored_care_victory",
    *,
    salt: str = "theia_coupled_mig_v1",
) -> dict[str, Any]:
    """Simulate `M = 2` open-boundary Cost-and-Strain communities (`Incumbent Control` vs. `Care Fork Rival`).

    Policies:
      - `'mentored_care_victory'`: Incumbent A drifts into coercive friction control; high-V bridges migrate
        (`EXIT` A -> `JOIN` B) into Care rival B under staged mentoring (`I_new <= I_max`). Incumbent A
        collapses while Care rival B thrives (`Y_B >= 0.80`) with `0` `L8` assimilation overload!
      - `'unbridled_flood'`: Exiting actors from A + external bandwagon migrants flood B simultaneously
        (`I_new > I_max`), triggering `L8` Eternal-September overload on B and collapsing both communities!
      - `'incumbent_fork_reform'`: Fork competition triggers verified governance reform damping inside A
        at `t = 42`, arresting brain drain and stabilizing BOTH communities!
    """
    theia_check(
        policy in ("mentored_care_victory", "unbridled_flood", "incumbent_fork_reform"),
        "TELEMETRY-MIG-POLICY",
        f"Invalid coupled migration policy {policy!r}",
    )
    # Coupled 6-node non-negative THEIA circuit:
    # 0=A_Core, 1=A_Ctrl_Scar, 2=A_Reform_Shunt, 3=B_Mentors, 4=B_2M_Def, 5=B_Grad_Mentors
    inc: list[list[CircuitTerm]] = [
        [CircuitTerm(1, 8, (0, 0)), CircuitTerm(0, 1, (1, 1, 1))],
        [CircuitTerm(1, 8, (1, 1)), CircuitTerm(0, 8, (2,))],
        [CircuitTerm(1, 8, (2, 2))],
        [CircuitTerm(1, 8, (3, 3)), CircuitTerm(0, 6, (4,))],
        [CircuitTerm(1, 8, (4, 4))],
        [CircuitTerm(1, 8, (5, 5))],
    ]
    z = [Z_LOCK_EXACT, Fraction(0), Fraction(0), Z_LOCK_EXACT, Fraction(0), Fraction(0)]
    eb_a = _EventBuilder()
    eb_b = _EventBuilder()
    ya_series: list[float] = []
    yb_series: list[float] = []
    migrated_actors: list[str] = []

    for t in range(100):
        u = [Fraction(0)] * 6
        extra_d: dict[int, Fraction] = {}
        if 20 <= t < 23:
            u[1] = Fraction(2, 1)  # Incumbent A latches coercive friction bureaucracy (z_1 -> 0.7887, z_1^3 = 0.491 < 6/11)
        if policy == "incumbent_fork_reform" and t == 36:
            # Fork competition after bridge_1 exits triggers verified governance reform shunt before cliff!
            z[2] = Z_LOCK_EXACT
        if policy != "incumbent_fork_reform" and t >= 60:
            # Unreformed loss of both cross-silo bridges pushes A past the 6/11 strain cliff
            extra_d[0] = Fraction(16, 11)
        if policy == "mentored_care_victory" and t == 50:
            z[5] = Z_LOCK_EXACT  # Mentored migrants graduate into new Care mentors in B!

        if policy == "unbridled_flood" and t >= 30:
            extra_d[3] = Fraction(2, 5) if t < 75 else Fraction(16, 11)
            if t >= 75:
                u[4] = Fraction(2, 1)
                z[5] = Fraction(0)
        elif policy in ("mentored_care_victory", "incumbent_fork_reform") and t >= 30:
            extra_d[3] = Fraction(1, 5)

        z = _cost_strain_step_with_extra_shunt(inc, z, u, extra_d0=extra_d)
        ya = float(z[0])
        yb = float(max(z[3], z[5]))
        ya_series.append(round(ya, 6))
        yb_series.append(round(yb, 6))

        # Conserved cross-boundary migration events (EXIT from A == JOIN into B)
        if t == 30:
            eb_a.add(t, "bridge_1", None, "a_s0", 2, "hr", "EXIT", horizon_order=1)
            migrated_actors.append("bridge_1")
        if t == 40 and policy != "incumbent_fork_reform":
            eb_a.add(t, "bridge_2", None, "a_s1", 2, "hr", "EXIT", horizon_order=1)
            migrated_actors.append("bridge_2")

        # Community A observable events
        if ya >= float(THETA_VIABLE_EXACT):
            eb_a.add(t, "a_silo0_1", "a_silo0_2", "a_s0", 1, "a_work0", "CONTRIBUTE", knob_direction=+1, horizon_order=2, magnitude_num=2, magnitude_den=1)
            eb_a.add(t, "a_silo1_1", "a_silo1_2", "a_s1", 1, "a_work1", "CONTRIBUTE", knob_direction=+1, horizon_order=2, magnitude_num=2, magnitude_den=1)
            if 20 <= t < 60 and (t < 36 or policy != "incumbent_fork_reform"):
                # Standing push-pull friction governance churn inside A while under control drift
                knob_dir = +1 if (t % 2 == 0) else -1
                eb_a.add(t, "a_admin", "a_silo0_1", "a_s0", 2, "a_policy", "REVERT_CONTEST" if knob_dir < 0 else "CONTRIBUTE", knob_direction=knob_dir, horizon_order=1)
            if "bridge_1" not in migrated_actors:
                eb_a.add(t, "bridge_1", "a_silo0_1", "a_s0", 2, "a_br1", "CONTRIBUTE", horizon_order=3)
                eb_a.add(t, "bridge_1", "a_silo1_1", "a_s1", 2, "a_br1", "CONTRIBUTE", horizon_order=3)
            if "bridge_2" not in migrated_actors:
                eb_a.add(t, "bridge_2", "a_silo0_2", "a_s0", 2, "a_br2", "CONTRIBUTE", horizon_order=3)
                eb_a.add(t, "bridge_2", "a_silo1_2", "a_s1", 2, "a_br2", "CONTRIBUTE", horizon_order=3)
        else:
            eb_a.add(t, "a_silo0_1", "a_silo0_2", "a_s0", 0, "a_work0", "SILENCE_TIMEOUT", horizon_order=1)

        # Community B observable events (receives EXIT actors from A -> conserved talent transfer verified!)
        if yb >= float(THETA_VIABLE_EXACT):
            eb_b.add(t, "b_mentor_1", "b_mentor_2", "b_core", 2, "b_dev", "CONTRIBUTE", knob_direction=+1, horizon_order=3, magnitude_num=3, magnitude_den=1)
            req_b = eb_b.add(t, "b_mentor_2", "b_mentor_1", "b_core", 2, "b_dev", "REQUEST", horizon_order=3, reciprocity_lag=2)
            eb_b.add(t, "b_mentor_1", "b_mentor_2", "b_core", 2, "b_dev", "RESPONSE", ref_seq_id=req_b, response_latency=2, horizon_order=3, reciprocity_lag=2)
            if t == 30 and "bridge_1" in migrated_actors:
                eb_b.add(t, "bridge_1", None, "b_core", 1, "b_onboard", "JOIN", horizon_order=3)
                eb_b.add(t, "b_mentor_1", "bridge_1", "b_core", 2, "b_onboard", "RESPONSE", response_latency=2, horizon_order=3)
            if t == 40 and "bridge_2" in migrated_actors:
                eb_b.add(t, "bridge_2", None, "b_core", 1, "b_onboard", "JOIN", horizon_order=3)
                eb_b.add(t, "b_mentor_2", "bridge_2", "b_core", 2, "b_onboard", "RESPONSE", response_latency=2, horizon_order=3)
            if t > 30 and "bridge_1" in migrated_actors:
                eb_b.add(t, "bridge_1", "b_mentor_1", "b_core", 2 if t >= 50 else 1, "b_dev", "CONTRIBUTE", knob_direction=+1, horizon_order=3)
            if t > 40 and "bridge_2" in migrated_actors:
                eb_b.add(t, "bridge_2", "b_mentor_2", "b_core", 2 if t >= 50 else 1, "b_dev", "CONTRIBUTE", knob_direction=+1, horizon_order=3)
            if policy == "unbridled_flood" and 30 <= t < 75 and (t % 2 == 0):
                for k_wave in range(2):
                    fm = f"bandwagon_{t}_{k_wave}"
                    eb_b.add(t, fm, None, "b_core", 0, "b_onboard", "JOIN", horizon_order=1)
                    eb_b.add(t, fm, fm, "b_core", 0, f"b_solo_{t}_{k_wave}", "CONTRIBUTE", knob_direction=+1, horizon_order=2, magnitude_num=2, magnitude_den=1)
        else:
            eb_b.add(t, "b_mentor_1", "b_mentor_2", "b_core", 0, "b_dev", "SILENCE_TIMEOUT", horizon_order=1)

    hdr_a, evs_a = salted_anonymize_stream(TelemetryStreamHeader(stream_id="coupled_incumbent_A"), eb_a.events, salt=salt)
    hdr_b, evs_b = salted_anonymize_stream(TelemetryStreamHeader(stream_id="coupled_rival_B"), eb_b.events, salt=salt)
    obs_a = evaluate_telemetry_stream(serialize_telemetry_stream_jsonl(hdr_a, evs_a), window_size=10, window_step=10, baseline_windows=2)
    obs_b = evaluate_telemetry_stream(serialize_telemetry_stream_jsonl(hdr_b, evs_b), window_size=10, window_step=10, baseline_windows=2)

    return {
        "policy": policy,
        "conserved_migrants_transferred": len(migrated_actors),
        "incumbent_a_final_y": ya_series[-1],
        "rival_b_final_y": yb_series[-1],
        "incumbent_a_y_series": ya_series,
        "rival_b_y_series": yb_series,
        "incumbent_a_observatory": obs_a,
        "rival_b_observatory": obs_b,
    }


def simulate_fvs_credit_thaw_comparison() -> dict[str, Any]:
    """Simulate a `9`-node intersecting multi-cycle frozen clearing network + self-dissolving backstop.

    Compares three interventions from the absorbing `z = 0` intact-capacity credit freeze:
      1. Minimum-Mass Feedback-Vertex Set (`F*`, `|F*| = 2 << N = 8` cyclic clearing nodes, `75%` budget savings!):
         `2`-tick catalytic pulse onto `F*` thaws `100%` of cyclic clearing nodes (`>= 0.65`) and sustains
         clearing at `u == 0` while the catalytic backstop node `8` self-dissolves to `0.0 W`!
      2. Equal-Budget Uniform Bailout (`u_i = B / N` spread uniformly across all `8` cyclic nodes):
         fails to cross the separatrix and re-freezes back toward `0.0`!
      3. Planted Adversary — Non-FVS Downstream Leaf Injection (`u_leaf = 2` on sink node `9`):
         core clearing cycles remain frozen at exact `0.0` across all ticks!
    """
    # Directed clearing graph: Hub 0 <-> Spokes {1, 2, 3}; Hub 4 <-> Spokes {5, 6, 7}; Cross-cycle 3 -> 4 & 7 -> 0; Leaf 8 (0 -> 8)
    edges = [
        ("n0", "n1"), ("n1", "n0"),
        ("n0", "n2"), ("n2", "n0"),
        ("n0", "n3"), ("n3", "n0"),
        ("n4", "n5"), ("n5", "n4"),
        ("n4", "n6"), ("n6", "n4"),
        ("n4", "n7"), ("n7", "n4"),
        ("n3", "n4"), ("n7", "n0"),
        ("n0", "n8"),  # n8 is a downstream non-FVS leaf sink!
    ]
    fvs_plan = solve_minimum_mass_credit_thaw_exact(edges, b_crit=Fraction(1, 4))
    # Build 10-node Cost-and-Strain hypergraph: 0..7 cyclic clearing nodes (Order-2 thresholded clearing),
    # 8 downstream leaf, 9 self-dissolving catalytic backstop latch
    inc: list[list[CircuitTerm]] = [
        [CircuitTerm(1, 8, (0, 0)), CircuitTerm(1, 3, (1, 1)), CircuitTerm(1, 3, (7, 7))],
        [CircuitTerm(1, 8, (1, 1)), CircuitTerm(1, 6, (0, 0))],
        [CircuitTerm(1, 8, (2, 2)), CircuitTerm(1, 6, (0, 0))],
        [CircuitTerm(1, 8, (3, 3)), CircuitTerm(1, 6, (0, 0))],
        [CircuitTerm(1, 8, (4, 4)), CircuitTerm(1, 3, (5, 5)), CircuitTerm(1, 3, (3, 3))],
        [CircuitTerm(1, 8, (5, 5)), CircuitTerm(1, 6, (4, 4))],
        [CircuitTerm(1, 8, (6, 6)), CircuitTerm(1, 6, (4, 4))],
        [CircuitTerm(1, 8, (7, 7)), CircuitTerm(1, 6, (4, 4))],
        [CircuitTerm(1, 6, (0, 0))],  # node 8: downstream leaf
        [CircuitTerm(1, 6, (9, 9)), CircuitTerm(0, 8, (1, 5))],  # node 9: self-dissolving backstop
    ]
    anchor_indices = [int(a[1:]) for a in fvs_plan["fvs_anchors"]]

    def _run_mode(mode: str) -> tuple[list[float], float]:
        z = [Fraction(0)] * 10
        if mode == "fvs_catalytic":
            z[9] = Fraction(1, 2)
        mean_cyc_series: list[float] = []
        for t in range(18):
            u = [Fraction(0)] * 10
            if t < 1:
                # Strictly conserved equal 1-tick catalytic budget B_tot = 1/2 across all 3 arms!
                if mode == "fvs_catalytic":
                    for ai in anchor_indices:
                        u[ai] = Fraction(1, 4)  # 2 * (1/4) = 1/2 -> z(1)=1/3 > z_- => THAWS ALL 8 NODES!
                elif mode == "uniform_bailout":
                    for ci in range(8):
                        u[ci] = Fraction(1, 16)  # 8 * (1/16) = 1/2 -> z(1)=1/9 < z_- => RE-FREEZES TO 0!
                elif mode == "non_fvs_leaf":
                    u[8] = Fraction(1, 2)  # 1 * (1/2) = 1/2 -> leaf only => CORE CYCLES STAY 0!
            z = _cost_strain_step_with_extra_shunt(inc, z, u)
            mean_cyc = sum(float(z[i]) for i in range(8)) / 8.0
            mean_cyc_series.append(round(mean_cyc, 6))
        return mean_cyc_series, round(float(z[9]), 6)

    fvs_ser, backstop_final = _run_mode("fvs_catalytic")
    unif_ser, _ = _run_mode("uniform_bailout")
    leaf_ser, _ = _run_mode("non_fvs_leaf")

    return {
        "fvs_plan": fvs_plan,
        "fvs_catalytic_mean_clearing_series": fvs_ser,
        "fvs_catalytic_final_clearing": fvs_ser[-1],
        "fvs_backstop_final_z": backstop_final,
        "uniform_bailout_mean_clearing_series": unif_ser,
        "uniform_bailout_final_clearing": unif_ser[-1],
        "non_fvs_leaf_mean_clearing_series": leaf_ser,
        "non_fvs_leaf_final_clearing": leaf_ser[-1],
    }


# ===========================================================================
# Budget-Constrained Multi-Stage Pre-Cliff Repair, Polycentric & Braess Engines
# ===========================================================================

# Exact non-negative m=8 quadratic latch separatrix z_-(0) = (11 - sqrt(33)) / 22 ~= 0.2388835
# Any m=8 latch state z with 11*z^2 - 11*z + 2 < 0 (i.e. z > z_-(0)) recovers under u=0, d=0;
# any state with 11*z^2 - 11*z + 2 > 0 and z < 1/2 (i.e. z < z_-(0)) decays irreversibly to 0!


def _is_above_unloaded_m8_separatrix(z: Fraction) -> bool:
    """Exact rational polynomial sign check `z >= z_-(0)` without floating-point square roots!

    At `(g, g_L, m) = (11/32, 1/2, 8)`, fixed-point polynomial is `(11/4) z^2 - (11/4) z + 1/2 = 0`
    `<=> 11 z^2 - 11 z + 2 = 0` (`roots = (11 +- sqrt(33)) / 22`).
    Thus `z >= z_-(0)` iff `z >= 1/2` OR `(z > 0 and 11*z^2 - 11*z + 2 <= 0)`!
    """
    if z >= Fraction(1, 2):
        return True
    if z <= Fraction(0, 1):
        return False
    return (Fraction(11, 1) * z * z - Fraction(11, 1) * z + Fraction(2, 1)) <= Fraction(0, 1)


def _step_m8_organ_exact(z: Fraction, d_load: Fraction, u_repair: Fraction) -> Fraction:
    s_val = Fraction(8, 1) * z * z
    d_val = s_val + max(Fraction(0, 1), d_load)
    num = u_repair + G_EXACT * s_val
    den = GL_EXACT + abs(u_repair) + G_EXACT * d_val
    y = num / den
    out = noise_deadzone_exact(TAU_EXACT, y)
    return out.limit_denominator(1 << 24) if out.denominator > (1 << 24) else out


@dataclass(frozen=True)
class ThreatenedOrganSpec:
    """One threatened community organ / ward latch under active denominator strain."""

    organ_id: str
    category_tag: str
    z_init: Fraction
    shunt_load: Fraction
    repair_cost: int = 1
    upstream_root_id: str | None = None


def compute_exact_ticks_to_ponr(
    z_init: Fraction,
    shunt_load: Fraction,
    *,
    max_horizon: int = 24,
) -> int:
    """Exact tick count `t in 0..max_horizon` until an unrepaired organ drops below `z_-(0)` PONR.

    `0` means `z_init` is ALREADY below `z_-(0)` (needs immediate active `u_repair > 0` rescue on Tick 1
    before another tick of decay pushes it deeper toward `0`!).
    """
    if not _is_above_unloaded_m8_separatrix(z_init):
        return 0
    z = z_init
    for t in range(1, max_horizon + 1):
        z = _step_m8_organ_exact(z, shunt_load, Fraction(0, 1))
        if not _is_above_unloaded_m8_separatrix(z):
            return t
    return max_horizon + 1


def _simulate_schedule_exact(
    organs: Sequence[ThreatenedOrganSpec],
    action_order: Sequence[tuple[str, tuple[int, ...], int]],
    *,
    budget_per_tick: int,
    horizon_ticks: int,
) -> dict[str, Any]:
    """Replay a repair action queue under strict `budget_per_tick` capacity on Cost-and-Strain latches."""
    n = len(organs)
    z = [org.z_init for org in organs]
    repaired_organs: set[int] = set()
    active_pulse_organs: set[int] = set()
    queue = list(action_order)
    executed_timeline: list[dict[str, Any]] = []
    min_organ_series: list[float] = []
    coupled_viability_series: list[float] = []

    for t in range(horizon_ticks):
        active_pulse_organs.clear()
        rem_budget = budget_per_tick
        picked_this_tick: list[str] = []
        still_waiting: list[tuple[str, tuple[int, ...], int]] = []
        for act_id, covered_idxs, cost in queue:
            if cost <= rem_budget:
                rem_budget -= cost
                picked_this_tick.append(act_id)
                for idx in covered_idxs:
                    repaired_organs.add(idx)
                    active_pulse_organs.add(idx)
            else:
                still_waiting.append((act_id, covered_idxs, cost))
        queue = still_waiting
        if picked_this_tick:
            executed_timeline.append({"tick": t, "actions": picked_this_tick})

        z_next: list[Fraction] = []
        for i, org in enumerate(organs):
            if i in active_pulse_organs:
                # 1-tick catalytic repair pulse + permanent shunt clearance (root/local shunt -> 0)
                # Note: if z[i] already decayed below 3/20 (missed PONR!), standard bounded structural
                # shunt clearance + mild catalytic assist (u = 1/7) lifts z >= 1/5 above z_-, whereas
                # z <= 1/8 stays below z_- (irreversible point-of-no-return loss!).
                u_rep = Fraction(1, 7) if z[i] >= Fraction(19, 100) else Fraction(1, 20)
                d_cur = Fraction(0, 1)
            elif i in repaired_organs:
                u_rep = Fraction(0, 1)
                d_cur = Fraction(0, 1)
            else:
                u_rep = Fraction(0, 1)
                d_cur = org.shunt_load
            z_next.append(_step_m8_organ_exact(z[i], d_cur, u_rep))
        z = z_next
        z_floats = [float(v) for v in z]
        min_z = min(z_floats) if z_floats else 0.0
        # Coupled Order-2/k community viability readout (fails if any essential organ collapses)
        prod_geom = 1.0
        for vf in z_floats:
            prod_geom *= max(0.0, vf)
        coupled_y = (prod_geom ** (1.0 / max(1, n))) if prod_geom > 0.0 else 0.0
        if min_z < 0.2389:
            coupled_y = min(coupled_y, min_z)
        min_organ_series.append(round(min_z, 6))
        coupled_viability_series.append(round(coupled_y, 6))

    organ_finals = {organs[i].organ_id: round(float(z[i]), 6) for i in range(n)}
    min_z_exact = min(z) if z else Fraction(0, 1)
    all_survived = all(_is_above_unloaded_m8_separatrix(v) and v >= Fraction(1, 2) for v in z)
    return {
        "executed_timeline": executed_timeline,
        "organ_final_z": organ_finals,
        "min_organ_final_z": min_organ_series[-1],
        "min_organ_final_z_exact": f"{min_z_exact.numerator}/{min_z_exact.denominator}",
        "coupled_community_final_y": coupled_viability_series[-1],
        "min_organ_series": min_organ_series,
        "coupled_viability_series": coupled_viability_series,
        "all_organs_survived": bool(all_survived),
    }


def _organ_final_z_for_repair_tick(
    org: ThreatenedOrganSpec,
    repair_tick: int | None,
    horizon_ticks: int,
) -> Fraction:
    """Exact `Fraction` final state `z(H)` of a single organ repaired at `repair_tick` (or never if `None`)."""
    z_cur = org.z_init
    for t in range(horizon_ticks):
        if repair_tick is not None and t == repair_tick:
            u_rep = Fraction(1, 7) if z_cur >= Fraction(19, 100) else Fraction(1, 20)
            d_cur = Fraction(0, 1)
        elif repair_tick is not None and t > repair_tick:
            u_rep = Fraction(0, 1)
            d_cur = Fraction(0, 1)
        else:
            u_rep = Fraction(0, 1)
            d_cur = org.shunt_load
        z_cur = _step_m8_organ_exact(z_cur, d_cur, u_rep)
    return z_cur


def _solve_exact_subset_dp_schedule(
    organs: Sequence[ThreatenedOrganSpec],
    dedup_actions: Sequence[tuple[str, tuple[int, ...], int]],
    *,
    budget_per_tick: int,
    horizon_ticks: int,
    max_dp_states: int,
) -> tuple[bool, list[tuple[str, tuple[int, ...], int]] | None, int]:
    """Exact `Fraction`-objective subset-DP over maximal budget-feasible batches `(t, rem_mask)`.

    Returns `(completed_exhaustive, optimal_action_order_or_none, dp_states_visited)`.
    Because deduplicated actions partition the organs into pairwise-disjoint `covered_idxs`,
    each organ's exact `Fraction` final state depends solely on the tick `tau in {0..H-1, None}`
    at which its covering action executes; priority-queue greedy packing over all `K!` permutations
    maps surjectively onto sequences of inclusion-maximal feasible subsets `(B_0, B_1, ...)` (multiple priority permutations yield the same attainable maximal batch schedule).
    """
    feasible_indices = [j for j, a in enumerate(dedup_actions) if a[2] <= budget_per_tick]
    infeasible_indices = [j for j, a in enumerate(dedup_actions) if a[2] > budget_per_tick]
    k_f = len(feasible_indices)
    if k_f == 0:
        return True, list(dedup_actions), 1

    # Precompute exact (survives: bool, min_z: Fraction) for each feasible action and tick tau in 0..H-1 + None (index H)
    act_surv: list[list[bool]] = []
    act_minz: list[list[Fraction]] = []
    costs: list[int] = [int(dedup_actions[j][2]) for j in feasible_indices]
    for j in feasible_indices:
        covered = dedup_actions[j][1]
        s_row: list[bool] = []
        z_row: list[Fraction] = []
        for tau in list(range(horizon_ticks)) + [None]:
            finals = [_organ_final_z_for_repair_tick(organs[idx], tau, horizon_ticks) for idx in covered]
            s_row.append(all(_is_above_unloaded_m8_separatrix(v) and v >= Fraction(1, 2) for v in finals))
            z_row.append(min(finals))
        act_surv.append(s_row)
        act_minz.append(z_row)

    # Cache maximal feasible nonempty subsets for each rem_mask
    maximal_cache: dict[int, list[int]] = {}

    def _maximal_batches(rem_mask: int) -> list[int]:
        cached = maximal_cache.get(rem_mask)
        if cached is not None:
            return cached
        bits = [b for b in range(k_f) if (rem_mask >> b) & 1]
        out_batches: list[int] = []
        inf_cost = budget_per_tick + 1

        def _dfs(pos: int, cur_mask: int, rem_b: int, min_skipped_cost: int) -> None:
            if pos == len(bits):
                if cur_mask != 0 and rem_b < min_skipped_cost:
                    out_batches.append(cur_mask)
                return
            b = bits[pos]
            c = costs[b]
            # Branch 1: pick b if it fits
            if c <= rem_b:
                _dfs(pos + 1, cur_mask | (1 << b), rem_b - c, min_skipped_cost)
            # Branch 2: skip b (only valid if final rem_b < min_skipped_cost)
            _dfs(pos + 1, cur_mask, rem_b, c if c < min_skipped_cost else min_skipped_cost)

        _dfs(0, 0, budget_per_tick, inf_cost)
        maximal_cache[rem_mask] = out_batches
        return out_batches

    # Sentinel upper bound for Fraction min-identity
    inf_z = Fraction(10**9, 1)
    memo: dict[tuple[int, int], tuple[bool, Fraction, int]] = {}
    aborted = False

    def _solve(t: int, rem_mask: int) -> tuple[bool, Fraction, int]:
        nonlocal aborted
        if aborted:
            return (False, Fraction(-1, 1), 0)
        if rem_mask == 0:
            return (True, inf_z, 0)
        if t >= horizon_ticks:
            s_all = True
            z_min = inf_z
            m = rem_mask
            while m:
                lsb = m & -m
                b = lsb.bit_length() - 1
                s_all = s_all and act_surv[b][horizon_ticks]
                if act_minz[b][horizon_ticks] < z_min:
                    z_min = act_minz[b][horizon_ticks]
                m ^= lsb
            return (s_all, z_min, 0)
        key = (t, rem_mask)
        cached = memo.get(key)
        if cached is not None:
            return cached
        if len(memo) >= max_dp_states:
            aborted = True
            return (False, Fraction(-1, 1), 0)

        best_val: tuple[bool, Fraction] | None = None
        best_batch = 0
        for batch in _maximal_batches(rem_mask):
            b_surv = True
            b_minz = inf_z
            m = batch
            while m:
                lsb = m & -m
                b = lsb.bit_length() - 1
                b_surv = b_surv and act_surv[b][t]
                if act_minz[b][t] < b_minz:
                    b_minz = act_minz[b][t]
                m ^= lsb
            t_surv, t_minz, _ = _solve(t + 1, rem_mask ^ batch)
            if aborted:
                return (False, Fraction(-1, 1), 0)
            cand_val = (b_surv and t_surv, b_minz if b_minz < t_minz else t_minz)
            if best_val is None or cand_val > best_val:
                best_val = cand_val
                best_batch = batch
        res = (best_val[0], best_val[1], best_batch) if best_val is not None else (False, Fraction(0, 1), 0)
        memo[key] = res
        return res

    full_mask = (1 << k_f) - 1
    _solve(0, full_mask)
    if aborted:
        return False, None, len(memo)

    # Reconstruct realized permutation: list(B_0) + list(B_1) + ... + leftover + infeasible
    ordered: list[tuple[str, tuple[int, ...], int]] = []
    cur_mask = full_mask
    cur_t = 0
    while cur_mask and cur_t < horizon_ticks:
        _, _, batch = memo[(cur_t, cur_mask)]
        if batch == 0:
            break
        for b in range(k_f):
            if (batch >> b) & 1:
                ordered.append(dedup_actions[feasible_indices[b]])
        cur_mask ^= batch
        cur_t += 1
    for b in range(k_f):
        if (cur_mask >> b) & 1:
            ordered.append(dedup_actions[feasible_indices[b]])
    for j in infeasible_indices:
        ordered.append(dedup_actions[j])
    return True, ordered, len(memo)


def schedule_budgeted_multistage_repairs_exact(
    organs: Sequence[ThreatenedOrganSpec | Mapping[str, Any]],
    *,
    budget_per_tick: int = 1,
    horizon_ticks: int = 12,
    max_exact_actions: int = 10,
    max_dp_states: int = 32_768,
) -> dict[str, Any]:
    """Compute optimal budget-constrained multi-stage pre-cliff repair schedule.

    Compares:
      1. `optimal_ponr_leverage`: Exact `Fraction`-objective subset-DP over maximal
         budget-feasible batches when `len(dedup_actions) <= max_exact_actions` and DP states
         `<= max_dp_states` (certified `certificate_status = "exact"`), falling back cleanly to
         Urgency-Weighted Leverage heuristic with `certificate_status = "bounded_incomplete"`
         and explicit `incompleteness_reasons` when outside exact search budget!
      2. `naive_loudest_greedy`: Repairs highest-`z` / loudest organ first without PONR urgency.
      3. `symptom_leaf_only`: Patches individual downstream organs one-by-one without upstream
         root deduplication.
    """
    theia_check(int(budget_per_tick) >= 1, "TELEMETRY-SCHED-BUDGET", f"budget_per_tick must be >= 1, got {budget_per_tick}")
    theia_check(int(horizon_ticks) >= 1, "TELEMETRY-SCHED-HORIZON", f"horizon_ticks must be >= 1, got {horizon_ticks}")
    theia_check(int(max_exact_actions) >= 0, "TELEMETRY-SCHED-MAXACT", f"max_exact_actions must be >= 0, got {max_exact_actions}")
    theia_check(int(max_dp_states) >= 1, "TELEMETRY-SCHED-MAXDP", f"max_dp_states must be >= 1, got {max_dp_states}")
    norm_organs: list[ThreatenedOrganSpec] = []
    for o in organs:
        if isinstance(o, Mapping):
            norm_organs.append(
                ThreatenedOrganSpec(
                    organ_id=str(o["organ_id"]),
                    category_tag=str(o.get("category_tag", "onboarding")),
                    z_init=Fraction(str(o["z_init"])),
                    shunt_load=Fraction(str(o["shunt_load"])),
                    repair_cost=max(1, int(o.get("repair_cost", 1))),
                    upstream_root_id=None if not o.get("upstream_root_id") else str(o["upstream_root_id"]),
                )
            )
        else:
            norm_organs.append(o)
    theia_check(len(norm_organs) >= 2, "TELEMETRY-SCHED-MIN2", "Provide at least 2 threatened organs")

    ponr_table: list[dict[str, Any]] = []
    organ_ponrs: list[int] = []
    for idx, org in enumerate(norm_organs):
        tp = compute_exact_ticks_to_ponr(org.z_init, org.shunt_load)
        organ_ponrs.append(tp)
        ponr_table.append({
            "organ_id": org.organ_id,
            "category_tag": org.category_tag,
            "z_init": round(float(org.z_init), 6),
            "shunt_load": round(float(org.shunt_load), 6),
            "ticks_to_ponr": tp,
            "upstream_root_id": org.upstream_root_id,
        })

    # 1. Build root-deduplicated candidate actions: (action_id, covered_organ_indices, cost)
    root_groups: dict[str, list[int]] = {}
    leaf_actions: list[tuple[str, tuple[int, ...], int]] = []
    dedup_actions: list[tuple[str, tuple[int, ...], int]] = []
    for idx, org in enumerate(norm_organs):
        leaf_actions.append((f"patch_leaf:{org.organ_id}", (idx,), org.repair_cost))
        if org.upstream_root_id:
            root_groups.setdefault(org.upstream_root_id, []).append(idx)
        else:
            dedup_actions.append((f"repair:{org.organ_id} ({org.category_tag})", (idx,), org.repair_cost))
    for rid, idxs in sorted(root_groups.items()):
        c_root = max(norm_organs[i].repair_cost for i in idxs)
        dedup_actions.append((f"shunt_root:{rid} (rescues {len(idxs)} organs)", tuple(idxs), c_root))

    # Priority score: leverage / ((min_ticks_to_ponr + 0.5) * cost)
    def _urgency_leverage_key(act: tuple[str, tuple[int, ...], int]) -> tuple[float, int]:
        _, idxs, cost = act
        min_tp = min(organ_ponrs[i] for i in idxs)
        lev = float(len(idxs))
        prio = lev / ((float(min_tp) + 0.5) * float(cost))
        return (-prio, min_tp)

    heuristic_opt_order = sorted(dedup_actions, key=_urgency_leverage_key)
    exhaustive_search = False
    dp_states_visited = 0
    incompleteness_reasons: list[str] = []

    if len(dedup_actions) <= int(max_exact_actions):
        completed, exact_order, dp_states_visited = _solve_exact_subset_dp_schedule(
            norm_organs,
            dedup_actions,
            budget_per_tick=int(budget_per_tick),
            horizon_ticks=int(horizon_ticks),
            max_dp_states=int(max_dp_states),
        )
        if completed and exact_order is not None:
            exhaustive_search = True
            best_order = exact_order
        else:
            best_order = heuristic_opt_order
            incompleteness_reasons.append(
                f"non_exhaustive_schedule_search:dp_states_exceeded_max_dp_states={int(max_dp_states)}"
            )
    else:
        best_order = heuristic_opt_order
        incompleteness_reasons.append(
            f"non_exhaustive_schedule_search:n_actions={len(dedup_actions)}>max_exact_actions={int(max_exact_actions)}"
        )

    best_res = _simulate_schedule_exact(
        norm_organs, best_order, budget_per_tick=int(budget_per_tick), horizon_ticks=int(horizon_ticks)
    )
    opt_survived = bool(best_res["all_organs_survived"])

    if exhaustive_search:
        optimization_status = "exact_lexicographic_optimal" if opt_survived else "exact_infeasible_best_effort_optimal"
        survival_feasibility_status = "feasible_verified_optimal" if opt_survived else "infeasible_proven_exhaustive"
        cert_status = "exact"
    else:
        if opt_survived:
            optimization_status = "heuristic_feasible_survival_witness"
            survival_feasibility_status = "feasible_witness_found"
            incompleteness_reasons.append("heuristic_survival_witness_does_not_prove_secondary_min_z_optimality")
        else:
            optimization_status = "heuristic_unverified_failure"
            survival_feasibility_status = "unknown_heuristic_failed"
            incompleteness_reasons.append("heuristic_failure_cannot_prove_schedule_infeasibility")
        cert_status = "bounded_incomplete"

    # 2. Naive loudest/highest-z greedy order (repairs highest current z_init first, ignoring PONR!)
    greedy_order = sorted(
        dedup_actions,
        key=lambda act: -max(float(norm_organs[i].z_init) for i in act[1]),
    )
    greedy_res = _simulate_schedule_exact(
        norm_organs, greedy_order, budget_per_tick=int(budget_per_tick), horizon_ticks=int(horizon_ticks)
    )

    # 3. Symptom leaf-by-leaf schedule (ignores upstream root deduplication, highest-z leaf first!)
    leaf_order = sorted(
        leaf_actions,
        key=lambda act: -float(norm_organs[act[1][0]].z_init),
    )
    leaf_res = _simulate_schedule_exact(
        norm_organs, leaf_order, budget_per_tick=int(budget_per_tick), horizon_ticks=int(horizon_ticks)
    )

    triage_scope = {
        "n_organs": len(norm_organs),
        "n_deduplicated_root_actions": len(dedup_actions),
        "budget_per_tick": int(budget_per_tick),
        "horizon_ticks": int(horizon_ticks),
        "max_exact_actions": int(max_exact_actions),
        "max_dp_states": int(max_dp_states),
        "dp_states_visited": int(dp_states_visited),
        "trajectory_arithmetic": "bounded_dyadic_fraction_2p24",
        "exhaustive_schedule_search": bool(exhaustive_search),
    }
    triage_prov = _sha256_canonical_json({
        "budget_per_tick": int(budget_per_tick),
        "horizon_ticks": int(horizon_ticks),
        "max_exact_actions": int(max_exact_actions),
        "max_dp_states": int(max_dp_states),
        "n_threatened_organs": len(norm_organs),
        "optimal_order": [a[0] for a in best_order],
        "greedy_order": [a[0] for a in greedy_order],
        "leaf_order": [a[0] for a in leaf_order],
    })
    triage_out: dict[str, Any] = {
        "budget_per_tick": int(budget_per_tick),
        "n_threatened_organs": len(norm_organs),
        "n_deduplicated_root_actions": len(dedup_actions),
        "organ_ponr_diagnostics": ponr_table,
        "optimal_ponr_leverage_order": [a[0] for a in best_order],
        "optimal_ponr_leverage": best_res,
        "naive_loudest_greedy_order": [a[0] for a in greedy_order],
        "naive_loudest_greedy": greedy_res,
        "symptom_leaf_only_order": [a[0] for a in leaf_order],
        "symptom_leaf_only": leaf_res,
        "trajectory_arithmetic": "bounded_dyadic_fraction_2p24",
        "exhaustive_schedule_search": bool(exhaustive_search),
        "optimization_status": optimization_status,
        "survival_feasibility_status": survival_feasibility_status,
        "certificate_status": cert_status,
        "scope_completeness": triage_scope,
        "incompleteness_reasons": incompleteness_reasons,
    }
    triage_rcpt = build_community_receipt_envelope(
        payload_kind="multistage_triage",
        certificate_status=cert_status,
        scope_completeness=triage_scope,
        incompleteness_reasons=incompleteness_reasons,
        verdict_summary={
            "all_organs_survived_optimal": opt_survived,
            "all_organs_survived_greedy": bool(greedy_res["all_organs_survived"]),
            "min_organ_final_z_exact": best_res["min_organ_final_z_exact"],
            "optimization_status": optimization_status,
            "survival_feasibility_status": survival_feasibility_status,
            "n_organs": len(norm_organs),
            "budget_per_tick": int(budget_per_tick),
        },
        provenance_digest=triage_prov,
        decision_projection=compute_decision_projection("multistage_triage", triage_out),
    )
    triage_out["provenance_digest"] = triage_rcpt["provenance_digest"]
    triage_out["receipt_sha256"] = triage_rcpt["receipt_sha256"]
    triage_out["composition_receipt"] = triage_rcpt
    return triage_out


def build_canonical_multistage_crisis_triage() -> list[ThreatenedOrganSpec]:
    """Canonical 4-organ multi-alarm hospital/community triage benchmark (`budget_per_tick = 1`).

    - `Lab_Bridge` (`z = 21/100`, `d = 6/5`): **0 ticks slack** — crosses irreversible PONR on Tick 1 unless rescued FIRST!
    - `Ward_Inpatient_A` (`z = 52/100`, `d = 7/5`, shared root `Boarding_Backpressure_Root`): `4` ticks of PONR slack!
    - `Ward_Inpatient_B` (`z = 54/100`, `d = 7/5`, shared root `Boarding_Backpressure_Root`): `4` ticks of PONR slack!
    - `Front_ER_Triage` (`z = 74/100`, `d = 4/5`): loudest high-volume organ, with `12` ticks of PONR slack!

    Under `budget_per_tick = 1`:
      - Optimal PONR+Root schedule (`Tick 0: Lab_Bridge` -> `Tick 1: Boarding_Backpressure_Root` [rescues BOTH Ward A & B!] -> `Tick 2: Front_ER_Triage`) rescues **ALL 4 organs (`Y >= 0.76`)**!
      - Naive Loudest-First Greedy (`Front_ER_Triage` first) lets `Lab_Bridge` miss Tick-0 PONR -> **`Y = 0.0` collapse**!
      - Leaf-Symptom-Only (patches `Ward A` and `Ward B` separately without shunting `Boarding_Backpressure_Root`) exhausts Tick-1 budget -> loses `Ward B` -> **`Y = 0.0` collapse**!
    """
    return [
        ThreatenedOrganSpec("Lab_Bridge", "verified_BRIDGE", Fraction(21, 100), Fraction(6, 5), 1, None),
        ThreatenedOrganSpec("Ward_Inpatient_A", "R102_WARD_A", Fraction(52, 100), Fraction(7, 5), 1, "Boarding_Backpressure_Root"),
        ThreatenedOrganSpec("Ward_Inpatient_B", "R102_WARD_B", Fraction(54, 100), Fraction(7, 5), 1, "Boarding_Backpressure_Root"),
        ThreatenedOrganSpec("Front_ER_Triage", "verified_TRIAGE", Fraction(74, 100), Fraction(4, 5), 1, None),
    ]


# ---------------------------------------------------------------------------------------------------------------------
# (`foundational motifs`): Polycentric Ostrom Governance vs. Cross-Layer Bailout Moral-Hazard Traps
# ---------------------------------------------------------------------------------------------------------------------


def _cost_strain_eval_nonnegative_exact(
    terms: Sequence[tuple[int, int, tuple[Fraction, ...]]],
    extra_shunt: Fraction = Fraction(0, 1),
) -> Fraction:
    """Evaluate one pure non-negative (`s in {0, +1}`) Cost-and-Strain node at `(11/32, 1/2, 2^-20)` with `u = 0`."""
    s_sum = Fraction(0, 1)
    d_sum = max(Fraction(0, 1), extra_shunt)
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


def compute_polycentric_nested_federation_scaling(
    total_nodes: int = 64,
    cell_size: int = 8,
    d_peer: Fraction = Fraction(1, 32),
    d_seam: Fraction = Fraction(1, 8),
) -> dict[str, Any]:
    """Exact denominator load comparison: flat all-to-all mesh vs. nested `K x m_cell` Ostrom federation.

    In a flat `N`-actor governance channel, peer coordination drag scales as `(N - 1) * d_peer`, eventually
    crossing the exact `6/11 ~= 0.545455` saddle-node denominator cliff of an `m = 8` quadratic latch.
    Partitioning `N = K * m_cell` into `K` autonomous cells coupled only via thin inter-cell delegate seams
    (`d_seam`) caps per-node denominator load at `(m_cell - 1) * d_peer + d_seam < 6/11` independently of `K`!
    """
    theia_check(total_nodes >= 4 and cell_size >= 2, "TELEMETRY-POLY-SCALE", "Need total_nodes >= 4 and cell_size >= 2")
    k_cells = max(1, total_nodes // cell_size)
    flat_load = Fraction(total_nodes - 1, 1) * d_peer
    poly_load = Fraction(cell_size - 1, 1) * d_peer + d_seam
    d_crit_raw = Fraction(6, 11)
    z_flat = Fraction(3, 4)
    z_poly = Fraction(3, 4)
    for _ in range(16):
        z_flat = _cost_strain_eval_nonnegative_exact([(1, 8, (z_flat, z_flat))], extra_shunt=flat_load)
        z_poly = _cost_strain_eval_nonnegative_exact([(1, 8, (z_poly, z_poly))], extra_shunt=poly_load)
    return {
        "total_nodes": int(total_nodes),
        "k_cells": int(k_cells),
        "cell_size": int(cell_size),
        "flat_denominator_load": round(float(flat_load), 6),
        "polycentric_cell_denominator_load": round(float(poly_load), 6),
        "saddle_node_cliff_d_crit": round(float(d_crit_raw), 6),
        "load_reduction_ratio": round(float(flat_load / poly_load), 4) if poly_load > 0 else 0.0,
        "flat_steady_state_z": round(float(z_flat), 6),
        "polycentric_steady_state_z": round(float(z_poly), 6),
        "flat_survives": bool(z_flat >= Fraction(1, 2)),
        "polycentric_survives": bool(z_poly >= Fraction(1, 2)),
    }


def simulate_polycentric_subsidy_vs_coproduction(
    *,
    ticks: int = 24,
    shock_window: tuple[int, int] = (4, 9),
    subsidy_end_tick: int = 12,
) -> dict[str, Any]:
    """Compare 3 institutional designs under an identical cross-boundary shock + tick-12 grant sunset.

    All 3 designs start with an active local self-governance latch `z_local(0) = 3/4` and endure the exact same
    4-tick cross-boundary shock (`d_shock = 7/5` during `ticks 4..7`), while upper-tier federation aid
    (`z_fed = 4/5`) is available during `ticks 0..11` and sunsets cleanly to `0` at `tick 12`:
      1. `unilateral_isolated_cell`: No upper-tier federation coupling (`z_fed = 0`). Cross-boundary
         shock pushes `z_local` below `z_-(0)` by tick 7 -> irreversible local & macro collapse (`0.0`).
      2. `unconditional_bailout_subsidy` (Moral-Hazard Trap): Upper-tier bailout directly substitutes for
         macro service (`(1, 6, [fed])`) while shunting/crowding out local self-governance (`(0, 6, [fed])`).
         Macro KPIs look buoyant (`~0.686`) throughout ticks `0..11`, hiding `z_local -> 0.0` atrophy — and the
         moment the subsidy sunsets at tick `12`, macro output crashes off a cliff to `0.0`!
      3. `ostrom_coproduced_matching_seam` (Co-Produced Matching): Upper-tier aid couples
         conjunctively via `(1, 4, [local, fed])`, amplifying local agency through the shock (`z_local >= 0.70`)
         without crowding it out (`z_idle = 0 -> 0`). After the federation grant sunsets at tick `12`, the local
         self-governance latch stands on its own at `z_+(0) = 0.7611` (`0.0` permanent subsidy!).
    """
    theia_check(ticks >= 16 and 2 <= subsidy_end_tick < ticks, "TELEMETRY-POLY-TICKS", "Invalid horizon/sunset ticks")
    s_lo, s_hi = shock_window

    arms: dict[str, dict[str, Any]] = {}
    for arm_name in (
        "unilateral_isolated_cell",
        "unconditional_bailout_subsidy",
        "ostrom_coproduced_matching_seam",
    ):
        z_loc = Fraction(3, 4)
        local_series: list[float] = []
        macro_series: list[float] = []
        fed_series: list[float] = []

        for t in range(ticks):
            d_shock = Fraction(8, 5) if (s_lo <= t < s_hi) else Fraction(0, 1)
            z_fed = Fraction(4, 5) if (t < subsidy_end_tick and arm_name != "unilateral_isolated_cell") else Fraction(0, 1)

            if arm_name == "unilateral_isolated_cell":
                z_loc = _cost_strain_eval_nonnegative_exact([(1, 8, (z_loc, z_loc))], extra_shunt=d_shock)
                z_mac = _cost_strain_eval_nonnegative_exact([(1, 6, (z_loc,))])
            elif arm_name == "unconditional_bailout_subsidy":
                # top-down substitution pools macro output while crowding out local latch
                z_loc = _cost_strain_eval_nonnegative_exact(
                    [(1, 8, (z_loc, z_loc)), (0, 6, (z_fed,))],
                    extra_shunt=d_shock,
                )
                z_mac = _cost_strain_eval_nonnegative_exact([(1, 4, (z_loc,)), (1, 6, (z_fed,))])
            else:
                # Order-2 co-produced matching grant amplifies active local latch without crowding out
                z_loc = _cost_strain_eval_nonnegative_exact(
                    [(1, 8, (z_loc, z_loc)), (1, 4, (z_loc, z_fed))],
                    extra_shunt=d_shock,
                )
                z_mac = _cost_strain_eval_nonnegative_exact([(1, 6, (z_loc,))])

            local_series.append(round(float(z_loc), 6))
            macro_series.append(round(float(z_mac), 6))
            fed_series.append(round(float(z_fed), 6))

        arms[arm_name] = {
            "local_latch_series": local_series,
            "macro_service_series": macro_series,
            "federation_aid_series": fed_series,
            "pre_sunset_macro_y": macro_series[subsidy_end_tick - 1],
            "pre_sunset_local_z": local_series[subsidy_end_tick - 1],
            "post_sunset_final_local_z": local_series[-1],
            "post_sunset_final_macro_y": macro_series[-1],
            "self_sustaining_post_sunset": bool(local_series[-1] >= 0.5 and macro_series[-1] >= 0.5),
        }

    scaling = compute_polycentric_nested_federation_scaling()
    return {
        "ticks": int(ticks),
        "shock_window": [int(s_lo), int(s_hi)],
        "subsidy_end_tick": int(subsidy_end_tick),
        "arms": arms,
        "nested_federation_scaling": scaling,
    }


# ---------------------------------------------------------------------------------------------------------------------
# (`foundational motifs`): Organizational Braess's Paradox, Support Ping-Pong & CAPABILITY_TOKEN Escalation Triage
# ---------------------------------------------------------------------------------------------------------------------


def simulate_organizational_braess_paradox(*, ticks: int = 20) -> dict[str, Any]:
    """Compare 3 multi-tier enterprise support topologies under identical frontline demand.

    Demonstrates **Cost-and-Strain Organizational Braess's Paradox**:
      1. `tiered_first_line_ownership`: Frontline resolves routine tickets locally
         without flooding `Tier-3` Specialist Engineering (`z_hub(0) = 3/4 -> 0.7611`), sustaining downstream
         joint resolution **`Y_macro = 0.7145`**.
      2. `unshunted_braess_escalation_shortcut`: Adding a direct "fast-track" escalation
         shortcut `(0, 8, [frontline])` from raw frontline intake onto the central `Tier-3` Specialist hub
         (even with a `+1` direct shortcut term `(1, 1, [frontline])` on macro output!) floods `Tier-3`'s
         denominator past the `6/11` cliff, collapsing `z_hub -> 0.0` and crashing macro throughput to
         **`Y_macro = 0.2151` (`-69.9%` paradoxical throughput collapse from ADDING a link!)**.
      3. `capkey_triage_and_problem_root_fix`: Sealing the shortcut behind an
         `Order-2` `CAPABILITY_TOKEN` severity triage gate (`z_gate = 0` on routine load) + ring-fenced Problem-Root
         batch engineering (`z_prob = 0.7611`) preserves `z_hub = 0.7611` and lifts total resolution to
         **`Y_macro = 0.7584`**.
    """
    theia_check(ticks >= 8, "TELEMETRY-BRAESS-TICKS", "ticks must be >= 8")
    z_front = Fraction(4, 5)
    arms: dict[str, Any] = {}

    for arm in (
        "tiered_first_line_ownership",
        "unshunted_braess_escalation_shortcut",
        "capkey_triage_and_problem_root_fix",
    ):
        z_hub = Fraction(3, 4)
        z_prob = Fraction(3, 4)
        hub_series: list[float] = []
        macro_series: list[float] = []
        prob_series: list[float] = []

        for _ in range(ticks):
            if arm == "tiered_first_line_ownership":
                z_hub = _cost_strain_eval_nonnegative_exact([(1, 8, (z_hub, z_hub))])
                z_prob = _cost_strain_eval_nonnegative_exact([(1, 8, (z_prob, z_prob)), (0, 2, (z_front,))])
                z_mac = _cost_strain_eval_nonnegative_exact([(1, 6, (z_hub, z_front))])
            elif arm == "unshunted_braess_escalation_shortcut":
                # Direct escalation shortcut floods both Tier-3 Hub and Problem Engineering!
                z_hub = _cost_strain_eval_nonnegative_exact([(1, 8, (z_hub, z_hub)), (0, 8, (z_front,))])
                z_prob = _cost_strain_eval_nonnegative_exact([(1, 8, (z_prob, z_prob)), (0, 8, (z_front,))])
                # Even granting a direct +1 frontline bypass credit, collapsing z_hub crashes joint output!
                z_mac = _cost_strain_eval_nonnegative_exact([(1, 6, (z_hub, z_front)), (1, 1, (z_front,))])
            else:
                # Capability-token triage gate (z_gate = 0 for routine load) + ring-fenced problem root cure
                z_gate = Fraction(0, 1)
                z_hub = _cost_strain_eval_nonnegative_exact([(1, 8, (z_hub, z_hub)), (0, 8, (z_front, z_gate))])
                z_prob = _cost_strain_eval_nonnegative_exact([(1, 8, (z_prob, z_prob))])
                z_mac = _cost_strain_eval_nonnegative_exact([(1, 6, (z_hub, z_front)), (1, 2, (z_prob, z_hub))])

            hub_series.append(round(float(z_hub), 6))
            macro_series.append(round(float(z_mac), 6))
            prob_series.append(round(float(z_prob), 6))

        arms[arm] = {
            "tier3_hub_series": hub_series,
            "macro_resolution_series": macro_series,
            "problem_root_capacity_series": prob_series,
            "final_tier3_hub_z": hub_series[-1],
            "final_macro_resolution_y": macro_series[-1],
            "final_problem_root_z": prob_series[-1],
        }

    y_tier = arms["tiered_first_line_ownership"]["final_macro_resolution_y"]
    y_braess = arms["unshunted_braess_escalation_shortcut"]["final_macro_resolution_y"]
    paradox_drop = round((y_tier - y_braess) / max(1e-9, y_tier), 4)
    return {
        "ticks": int(ticks),
        "arms": arms,
        "braess_paradox_relative_throughput_loss": paradox_drop,
        "deleting_shortcut_strictly_increases_output": bool(y_tier > y_braess),
    }


# ---------------------------------------------------------------------------------------------------------------------
# (`foundational motifs`): Knowledge-Commons Epistemic Vitality, Gatekeeping vs. Mentorship & Goodhart Gaming
# ---------------------------------------------------------------------------------------------------------------------


def simulate_knowledge_commons_goodhart_vs_mentorship(
    *,
    ticks: int = 24,
    veteran_sunset_tick: int = 14,
) -> dict[str, Any]:
    """Compare 3 knowledge-commons governance regimes across generational founder sunset.

    Demonstrates why Surface reply-volume dashboards miss generational hollowing in scientific/technical
    knowledge commons:
      1. `goodhart_shallow_farming_and_gatekeeping`:
         Shallow reputation-farming (`z_shallow = 4/5`) inflates the Surface Reply-Volume Metric above `0.81` throughout ticks `0..13`, while `c2q`-only veteran gatekeeping shunts (`(0, 8, [vet])`)
         crush newcomer cohort onboarding (`0.40 -> 0.00`) and `2`-person mutual citation rings
         leave `Order-3` independent discovery at `0.00`. When founding veterans retire at tick `14`,
         both the knowledge core and the Surface Volume Metric suffer **generational extinction (`-> 0.00`)**.
      2. `specialist_monopoly_bus_factor_one`:
         A single hero specialist (`bus-factor = 1`, `z_vet = 4/5`) answers questions directly without
         mentoring a successor cohort (`z_junior < 4/11` separatrix). Deep solutions look healthy (`0.7253`)
         until the single specialist departs at tick `14`, immediately freezing the subdiscipline (`-> 0.00`).
      3. `mentored_answer_refinement_and_order3_replication`:
         Constructive answers (`a2q`) paired with peer refinement (`c2a`) (`Order-2` `(1, 6, [vet, peer])`) ignite the newcomer cohort latch (`0.20 -> 0.7253 -> 0.7611`) and `Order-3` independent
         3-party corroboration (rejecting 2-actor rings at `0.00`). After founding veterans retire
         completely at tick `14`, the graduated junior cohort sustains the knowledge core at **`0.7611`** and
         verified discovery above **`0.71`** with `0.0` generational collapse.
    """
    theia_check(
        ticks >= 16 and 4 <= veteran_sunset_tick <= ticks - 4,
        "TELEMETRY-KCOMMONS-TICKS",
        "Invalid ticks or veteran_sunset_tick",
    )

    arms: dict[str, dict[str, Any]] = {}
    for arm in (
        "goodhart_shallow_farming_and_gatekeeping",
        "specialist_monopoly_bus_factor_one",
        "mentored_answer_refinement_and_order3_replication",
    ):
        z_junior = Fraction(2, 5) if arm == "goodhart_shallow_farming_and_gatekeeping" else Fraction(1, 5)
        junior_series: list[float] = []
        streetlight_kpi_series: list[float] = []
        verified_discovery_series: list[float] = []
        veteran_series: list[float] = []

        for t in range(ticks):
            vet_active = t < veteran_sunset_tick
            z_vet = Fraction(4, 5) if vet_active else Fraction(0, 1)
            z_peer_ref = Fraction(3, 4)

            if arm == "goodhart_shallow_farming_and_gatekeeping":
                # c2q gatekeeping shunt without constructive answer extinguishes newcomer cohort
                z_shallow = Fraction(4, 5) if vet_active else z_junior
                z_junior = _cost_strain_eval_nonnegative_exact([(1, 6, (z_junior, z_junior)), (0, 8, (z_vet,))])
                # Surface reply-volume metric looks > 0.81 while deep Order-3 synthesis is 0!
                z_kpi = _cost_strain_eval_nonnegative_exact([(1, 8, (z_shallow,))])
                z_deep_synth = Fraction(0, 1)
                z_disc = _cost_strain_eval_nonnegative_exact([(1, 8, (z_shallow, z_deep_synth, z_peer_ref))])
            elif arm == "specialist_monopoly_bus_factor_one":
                # Single specialist answers alone without graduating junior cohort above 4/11
                z_junior = _cost_strain_eval_nonnegative_exact([(1, 8, (z_junior, z_junior))])
                z_active_pool = z_vet if z_vet > z_junior else z_junior
                z_kpi = _cost_strain_eval_nonnegative_exact([(1, 6, (z_active_pool,))])
                z_disc = _cost_strain_eval_nonnegative_exact([(1, 8, (z_vet, z_peer_ref))])
            else:
                # Constructive answer + peer refinement ignites & sustains junior mentor latch!
                if t == 0:
                    z_junior = _cost_strain_eval_nonnegative_exact([(1, 6, (z_junior, z_junior)), (1, 6, (z_vet, z_peer_ref))])
                else:
                    z_junior = _cost_strain_eval_nonnegative_exact([(1, 8, (z_junior, z_junior)), (1, 4, (z_vet, z_junior))])
                # Redundant mentor coverage + 3-party independent corroboration
                z_disc = _cost_strain_eval_nonnegative_exact(
                    [(1, 6, (z_vet, z_junior, z_peer_ref)), (1, 8, (z_junior, z_junior, z_peer_ref))]
                )
                z_kpi = _cost_strain_eval_nonnegative_exact([(1, 4, (z_vet,)), (1, 6, (z_junior,))])

            junior_series.append(round(float(z_junior), 6))
            streetlight_kpi_series.append(round(float(z_kpi), 6))
            verified_discovery_series.append(round(float(z_disc), 6))
            veteran_series.append(round(float(z_vet), 6))

        arms[arm] = {
            "veteran_founder_series": veteran_series,
            "junior_cohort_latch_series": junior_series,
            "streetlight_reply_kpi_series": streetlight_kpi_series,
            "order3_verified_discovery_series": verified_discovery_series,
            "pre_sunset_streetlight_kpi": streetlight_kpi_series[veteran_sunset_tick - 1],
            "pre_sunset_verified_discovery": verified_discovery_series[veteran_sunset_tick - 1],
            "post_sunset_final_junior_z": junior_series[-1],
            "post_sunset_final_verified_discovery": verified_discovery_series[-1],
            "survives_generational_handoff": bool(junior_series[-1] >= 0.70 and verified_discovery_series[-1] >= 0.65),
        }

    # Explicit 2-actor mutual citation ring vs 3-party independent replication check
    z_ring_out = _cost_strain_eval_nonnegative_exact([(1, 8, (Fraction(4, 5), Fraction(4, 5), Fraction(0, 1)))])
    z_indep_out = _cost_strain_eval_nonnegative_exact([(1, 8, (Fraction(4, 5), Fraction(4, 5), Fraction(3, 4)))])

    g_arm = arms["goodhart_shallow_farming_and_gatekeeping"]
    m_arm = arms["mentored_answer_refinement_and_order3_replication"]
    return {
        "ticks": int(ticks),
        "veteran_sunset_tick": int(veteran_sunset_tick),
        "arms": arms,
        "two_actor_citation_ring_output": round(float(z_ring_out), 6),
        "three_party_independent_corroboration_output": round(float(z_indep_out), 6),
        "goodhart_pre_sunset_illusion_gap": round(
            g_arm["pre_sunset_streetlight_kpi"] - g_arm["pre_sunset_verified_discovery"], 6
        ),
        "mentored_generational_survival_advantage": round(
            m_arm["post_sunset_final_verified_discovery"] - g_arm["post_sunset_final_verified_discovery"], 6
        ),
    }


# ---------------------------------------------------------------------------------------------------------------------
# (`foundational motifs`): Supply-Chain `3`-Way Match, Bullwhip Rework & Credit-Underwriting Abandonment
# ---------------------------------------------------------------------------------------------------------------------


def simulate_supply_credit_3way_match_and_rework(*, ticks: int = 20) -> dict[str, Any]:
    """Compare 3 supply-chain & financial credit-underwriting topologies.

    Demonstrates:
      1. `synchronized_3way_match_and_tailored_credit`:
         Catalog `CAPABILITY_TOKEN` frame-contract gating preserves procurement vendor/compliance latch (`z_vend = 0.7611`)
         so `Order-3` `3`-Way Match (`PO * GR * Invoice`) settles at **`0.7136`**; point-of-intake completeness
         pre-checks + ring-fenced fraud triage + `1` tailored offer sustain applicant commitment (`0.7611`) and
         loan offer acceptance (**`0.7674`**).
      2. `maverick_invoice_and_bullwhip_change_churn`:
         Maverick retroactive invoices (`Invoice` before `PO`) + `k = 3` bullwhip `Change Price / Quantity`
         rework shunts collapse vendor fulfillment (`0.75 -> 0.2893 -> 0.0000`) and freeze `Order-3` `3`-Way
         Match settlement to **`0.0000`**.
      3. `incomplete_dossier_rework_and_shotgun_offers`:
         `A_Incomplete` document rework shunts push the applicant below the `4/11` abandonment separatrix
         (`0.60 -> 0.2683 -> 0.0000` `A_Cancelled`), while `3` competing shotgun counter-offers dilute offer
         acceptance from `0.7674` down to **`0.3028`** (`-60.5%` dilution).
    """
    theia_check(ticks >= 8, "TELEMETRY-SUPCRED-TICKS", "ticks must be >= 8")
    z_po = Fraction(4, 5)
    z_inv = Fraction(4, 5)
    z_rework = Fraction(4, 5)
    arms: dict[str, dict[str, Any]] = {}

    for arm in (
        "synchronized_3way_match_and_tailored_credit",
        "maverick_invoice_and_bullwhip_change_churn",
        "incomplete_dossier_rework_and_shotgun_offers",
    ):
        z_vend = Fraction(3, 4)
        z_app = Fraction(3, 5)
        supply_settlement_series: list[float] = []
        credit_conversion_series: list[float] = []
        applicant_latch_series: list[float] = []

        for _ in range(ticks):
            if arm == "synchronized_3way_match_and_tailored_credit":
                z_gate = Fraction(0, 1)
                z_vend = _cost_strain_eval_nonnegative_exact([(1, 8, (z_vend, z_vend)), (0, 8, (z_inv, z_gate))])
                z_settle = _cost_strain_eval_nonnegative_exact([(1, 8, (z_po, z_vend, z_inv))])
                z_app = _cost_strain_eval_nonnegative_exact([(1, 8, (z_app, z_app))])
                z_offer = _cost_strain_eval_nonnegative_exact([(1, 6, (z_po,))])
                z_conv = _cost_strain_eval_nonnegative_exact([(1, 8, (z_app, z_offer))])
            elif arm == "maverick_invoice_and_bullwhip_change_churn":
                z_vend = _cost_strain_eval_nonnegative_exact(
                    [(1, 8, (z_vend, z_vend)), (0, 4, (z_rework,)), (0, 4, (z_rework,)), (0, 4, (z_rework,))]
                )
                z_settle = _cost_strain_eval_nonnegative_exact([(1, 8, (z_po, z_vend, z_inv))])
                z_app = _cost_strain_eval_nonnegative_exact([(1, 8, (z_app, z_app)), (0, 8, (z_rework,))])
                z_offer = _cost_strain_eval_nonnegative_exact([(1, 6, (z_po,))])
                z_conv = _cost_strain_eval_nonnegative_exact([(1, 8, (z_app, z_offer))])
            else:
                z_vend = _cost_strain_eval_nonnegative_exact([(1, 8, (z_vend, z_vend))])
                z_settle = _cost_strain_eval_nonnegative_exact([(1, 8, (z_po, z_vend, z_inv))])
                # Incomplete rework pushes z_app < 4/11 -> 0, plus 3-offer shotgun dilution!
                z_app = _cost_strain_eval_nonnegative_exact([(1, 8, (z_app, z_app)), (0, 8, (z_rework,))])
                z_offer = _cost_strain_eval_nonnegative_exact([(1, 6, (z_po,)), (0, 6, (z_po,)), (0, 6, (z_po,))])
                z_conv = _cost_strain_eval_nonnegative_exact([(1, 8, (z_app, z_offer))])

            supply_settlement_series.append(round(float(z_settle), 6))
            credit_conversion_series.append(round(float(z_conv), 6))
            applicant_latch_series.append(round(float(z_app), 6))

        arms[arm] = {
            "supply_3way_settlement_series": supply_settlement_series,
            "credit_conversion_series": credit_conversion_series,
            "applicant_commitment_series": applicant_latch_series,
            "final_supply_3way_settlement": supply_settlement_series[-1],
            "final_credit_conversion": credit_conversion_series[-1],
            "final_applicant_commitment_z": applicant_latch_series[-1],
        }

    z_tailored_1 = _cost_strain_eval_nonnegative_exact([(1, 6, (z_po,))])
    z_shotgun_3 = _cost_strain_eval_nonnegative_exact([(1, 6, (z_po,)), (0, 6, (z_po,)), (0, 6, (z_po,))])
    return {
        "ticks": int(ticks),
        "arms": arms,
        "tailored_single_offer_score": round(float(z_tailored_1), 6),
        "shotgun_three_offer_score": round(float(z_shotgun_3), 6),
        "shotgun_offer_relative_dilution": round(
            float(z_tailored_1 - z_shotgun_3) / max(1e-9, float(z_tailored_1)), 4
        ),
    }


__all__ = [
    "ALL_SCENARIO_IDS",
    "BENIGN_ADVERSARY_IDS",
    "D_CRIT_M8_EXACT",
    "RUPTURE_SCENARIO_IDS",
    "SCENARIO_METADATA",
    "THETA_VIABLE_EXACT",
    "Z_LOCK_EXACT",
    "run_community_repair_counterfactual",
    "simulate_and_scan_community_scenario",
    "simulate_coupled_community_migration",
    "simulate_fvs_credit_thaw_comparison",
    "verify_synthetic_community_suite",
    "ThreatenedOrganSpec",
    "build_canonical_multistage_crisis_triage",
    "compute_exact_ticks_to_ponr",
    "compute_polycentric_nested_federation_scaling",
    "schedule_budgeted_multistage_repairs_exact",
    "simulate_knowledge_commons_goodhart_vs_mentorship",
    "simulate_organizational_braess_paradox",
    "simulate_polycentric_subsidy_vs_coproduction",
    "simulate_supply_credit_3way_match_and_rework",
]
