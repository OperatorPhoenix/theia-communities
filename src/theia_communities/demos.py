"""theia_communities.demos -- Theorem-Backed Interactive Demos (`D4..D6`), Presets & Plain-English Guides."""
from __future__ import annotations

from fractions import Fraction
from typing import Any

from theia_dynamics.core.spokes import SpokeDemoSpec

from .migration_and_repair import (
    ALL_SCENARIO_IDS,
    SCENARIO_METADATA,
    build_canonical_multistage_crisis_triage,
    compute_polycentric_nested_federation_scaling,
    run_community_repair_counterfactual,
    schedule_budgeted_multistage_repairs_exact,
    simulate_and_scan_community_scenario,
    simulate_organizational_braess_paradox,
)
from .observatory import (
    evaluate_micro_deliberation_stream,
    simulate_deliberative_bridge_cooling,
    solve_minimum_mass_credit_thaw_exact,
)

# ---------------------------------------------------------------------------
# Three Theorem-Backed Spoke Demos (D4..D6) with Mandatory Honest Limits
# ---------------------------------------------------------------------------

COMMUNITIES_DEMOS: tuple[SpokeDemoSpec, ...] = (
    SpokeDemoSpec(
        demo_id="D4_scar_ratchet_vs_sunset",
        title="21x Scar-Ratchet Fragility vs. Catalytic Sunset Unwinding",
        audience="OSS maintainers, civic stewards & organizational leaders",
        plain_english_pitch=(
            "Stack emergency bureaucratic patches after repeated crises and watch standing push-pull friction "
            "drag multiply next-shock fragility by 21x until the community crosses its 6/11 "
            "headroom rim; then toggle catalytic sunset unwinding to watch recovery headroom return."
        ),
        lean_theorem_anchors=(
            "AtlasTheory.Reflux.CoordinatorSynthesisPart24Laws.csl141_scar_ratchet_critical_mutation_count_iff_vs_infinite_horizon_sunset_unwinding",
            "AtlasTheory.OrganismDynamics.CommunityVeilWave2PostCrisisLaws.r96_twenty_one_fold_next_shock_fragility",
            "AtlasTheory.OrganismDynamics.CommunityVeilWave2PostCrisisLaws.r97_multi_step_sunset_unwinding",
        ),
        honest_limit=(
            "Exact 21x fragility and sunset unwinding hold for the non-negative m=8 quadratic latch "
            "with standing additive scar load; real institutions also face exogenous funding shocks "
            "and legal mandates outside the behavioral event veil."
        ),
        preset_id="communities_scar_ratchet_sunset",
        tour_steps=(
            {"step": 1, "action": "scan", "scenario_id": "post_crisis_bureaucracy_scar", "caption": "Scan post-crisis scar fossilization (L7) under zero-text interaction telemetry."},
            {"step": 2, "action": "scan", "scenario_id": "b8_clean_post_incident_unwind", "caption": "Compare against clean catalytic sunset unwinding (0 false alarms)."},
            {"step": 3, "action": "repair", "scenario_id": "post_crisis_bureaucracy_scar", "caption": "Compare pre-cliff sunset repair vs. post-cliff resuscitation."},
        ),
    ),
    SpokeDemoSpec(
        demo_id="D5_assimilation_cliff_and_fork",
        title="Eternal-September Assimilation Cliff I_max & High-V Maintainer Fork",
        audience="Community stewards, open-source foundations & platform designers",
        plain_english_pitch=(
            "Inject newcomer influx above the exact assimilation ceiling I_max to watch veteran "
            "mentorship collapse while vanity sign-up metrics stay green; then compare staged cohort "
            "intake and high-value bridge retention before an irreversible maintainer fork."
        ),
        lean_theorem_anchors=(
            "AtlasTheory.OrganismDynamics.CommunityVeilWave3MigrationLaws.r99_cultural_assimilation_cliff_bound",
            "AtlasTheory.OrganismDynamics.CommunityVeilWave3MigrationLaws.r99_staged_cohort_intake_cap_prevents_cliff",
            "AtlasTheory.OrganismDynamics.CommunityVeilWave3MigrationLaws.r98_open_exit_competition_threshold",
        ),
        honest_limit=(
            "I_max bounds hold when newcomer onboarding competes for veteran review bandwidth on a shared "
            "divisive pool; communities with automated self-onboarding or orthogonal sub-forums exhibit "
            "higher effective intake capacity."
        ),
        preset_id="communities_assimilation_cliff",
        tour_steps=(
            {"step": 1, "action": "scan", "scenario_id": "hypergrowth_onboarding_cliff", "caption": "Detect L8 assimilation overload while total activity volume looks booming."},
            {"step": 2, "action": "scan", "scenario_id": "silent_connector_departure", "caption": "Detect L6 bridge exit selectivity masked by backfill headcount."},
            {"step": 3, "action": "scan", "scenario_id": "b6_mentored_graduation_and_intern_churn", "caption": "Verify mentored cohort graduation stays green (0 false alarm)."},
        ),
    ),
    SpokeDemoSpec(
        demo_id="D6_sybil_block_and_fvs_thaw",
        title="Zero-Text Sybil Clone-Bloc Blocking, FVS 3.7x Credit Thaw & Pre-Cliff Triage",
        audience="Civic governance engineers, behavioral economists & supply-chain stewards",
        plain_english_pitch=(
            "Detect synchronized cheap-talk clone blocs purely from temporal reciprocity structure (L9), "
            "compute exact minimum-mass Feedback-Vertex-Set credit thaw beating uniform bailouts by 3.7x "
            ", and prioritize scarce pre-cliff repair budgets root-first before points of no return."
        ),
        lean_theorem_anchors=(
            "AtlasTheory.OrganismDynamics.CommunityVeilWave4CaptureThawLaws.w4_capkey_reciprocity_blocks_cheap_sybil",
            "AtlasTheory.OrganismDynamics.CommunityVeilWave4CaptureThawLaws.w4_fvs_targeted_thaw_beats_uniform",
            "AtlasTheory.OrganismDynamics.CommunityVeilWave6HandoffRepairLaws.w6_lexicographic_ponr_dominates_severity",
        ),
        honest_limit=(
            "FVS credit thaw assumes visible payment/obligation edges across the clearing graph, and "
            "Sybil detection assumes non-trivial temporal or structural correlation across clone accounts; "
            "slow, fully human-paced sockpuppets with genuine work history remain harder to separate."
        ),
        preset_id="communities_sybil_and_fvs_thaw",
        tour_steps=(
            {"step": 1, "action": "scan", "scenario_id": "coordinated_clone_capture", "caption": "Detect zero-text Sybil clone-bloc capture (L9) vs. authentic consensus."},
            {"step": 2, "action": "fvs_thaw", "caption": "Solve exact Feedback-Vertex-Set minimum-mass catalytic thaw vs. uniform bailout."},
            {"step": 3, "action": "triage", "caption": "Run exact Time-to-PONR lexicographic multi-stage crisis repair scheduling."},
        ),
    ),
)

# ---------------------------------------------------------------------------
# Pure Domain-Clean Presets & Guides for THEIA Studio
# ---------------------------------------------------------------------------

COMMUNITIES_PRESETS: dict[str, dict[str, Any]] = {
    "communities_scar_ratchet_sunset": {
        "preset_id": "communities_scar_ratchet_sunset",
        "spoke_id": "communities",
        "title": "Post-Crisis Rule Calcification vs. Sunset Clause",
        "summary": "Compares fossilized post-incident bureaucratic friction drag against clean catalytic sunset unwinding.",
        "scenario_id": "post_crisis_bureaucracy_scar",
        "benign_comparator_id": "b8_clean_post_incident_unwind",
        "n_coords": 4,
        "node_labels": ["core_steward", "backlog_queue", "scar_rule_load", "sunset_release"],
        "incoming": [
            [[1, 8, [0, 0]], [0, 2, [2]]],
            [[1, 4, [2]], [0, 3, [0]]],
            [[1, 4, [2, 2]], [0, 6, [3]]],
            [[1, 4, [0]]],
        ],
    },
    "communities_assimilation_cliff": {
        "preset_id": "communities_assimilation_cliff",
        "spoke_id": "communities",
        "title": "Onboarding Overload Cliff & Connector Departure",
        "summary": "Models veteran mentorship saturation under hypergrowth influx and high-value bridge exit.",
        "scenario_id": "hypergrowth_onboarding_cliff",
        "benign_comparator_id": "b6_mentored_graduation_and_intern_churn",
        "n_coords": 4,
        "node_labels": ["veteran_mentors", "cross_team_bridge", "newcomer_influx", "mentored_cohort"],
        "incoming": [
            [[1, 8, [0, 0]], [0, 4, [2]]],
            [[1, 6, [0, 1]], [0, 3, [2]]],
            [[1, 4, [2]]],
            [[1, 6, [0, 2]]],
        ],
    },
    "communities_sybil_and_fvs_thaw": {
        "preset_id": "communities_sybil_and_fvs_thaw",
        "spoke_id": "communities",
        "title": "Reciprocal Trust Freeze, Targeted Thaw & Pre-Cliff Triage",
        "summary": "Closed 3-cycle clearing deadlock thawed via single feedback-vertex injection vs. uniform subsidy.",
        "scenario_id": "coordinated_clone_capture",
        "benign_comparator_id": "b10_authentic_broad_consensus",
        "n_coords": 4,
        "node_labels": ["clearing_hub", "member_a", "member_b", "catalytic_thaw"],
        "incoming": [
            [[1, 8, [0, 2]], [1, 4, [3]]],
            [[1, 8, [1, 0]]],
            [[1, 8, [2, 1]]],
            [[1, 4, [3]]],
        ],
    },
}

COMMUNITIES_GUIDES: dict[str, dict[str, Any]] = {
    "communities_overview": {
        "guide_id": "communities_overview",
        "spoke_id": "communities",
        "title": "Zero-Text Interaction Telemetry Observatory (L1..L9)",
        "audience": "Community stewards, OSS maintainers & organizational leaders",
        "steps": [
            "1. Serialize only observable interaction timestamps, actors, groups, and event kinds (`theia_telemetry_event_v1`) — zero message text, zero sentiment NLP.",
            "2. Run the AST-airgapped observatory (`evaluate_telemetry_stream`) to measure all 9 structural early-warning lenses (`L1..L9`) and 6 matched surface-metric baselines.",
            "3. Inspect regime alerts alongside exact counterfactual repair schedules (`run_community_repair_counterfactual` / `schedule_budgeted_multistage_repairs_exact`) before the `6/11` headroom cliff.",
        ],
    },
}


# ---------------------------------------------------------------------------
# Runnable Demo Helpers
# ---------------------------------------------------------------------------

def run_demo_scar_ratchet_vs_sunset() -> dict[str, Any]:
    """Execute Demo D4: 21x scar-ratchet fragility vs. catalytic sunset unwinding."""
    scar = simulate_and_scan_community_scenario("post_crisis_bureaucracy_scar")
    clean = simulate_and_scan_community_scenario("b8_clean_post_incident_unwind")
    cf = run_community_repair_counterfactual("post_crisis_bureaucracy_scar")
    scar_obs = scar["observatory"]
    clean_obs = clean["observatory"]
    return {
        "demo_id": "D4_scar_ratchet_vs_sunset",
        "scar_regime": scar_obs["dominant_regime"],
        "scar_l7_alert": "L7_RECOVERY_TAIL_HYSTERESIS" in scar_obs["alerted_lenses"],
        "scar_alerted_lenses": list(scar_obs["alerted_lenses"]),
        "clean_unwind_regime": clean_obs["dominant_regime"],
        "clean_unwind_alerts": list(clean_obs["alerted_lenses"]),
        "counterfactual_pre_vs_post": {
            "t_rupture": cf["t_rupture"],
            "first_alert_ts": cf["first_alert_ts"],
            "delta_t_lead": cf["delta_t_lead"],
            "pre_cliff_survived": cf["pre_cliff_survived"],
            "pre_cliff_recovered_by_end": cf["pre_cliff_recovered_by_end"],
            "pre_cliff_repair_final_y": cf["pre_cliff_repair_final_y"],
            "post_cliff_failed": cf["post_cliff_failed"],
            "post_cliff_repair_final_y": cf["post_cliff_repair_final_y"],
        },
    }


def run_demo_assimilation_cliff_and_fork() -> dict[str, Any]:
    """Execute Demo D5: Eternal-September assimilation cliff I_max & bridge exit selectivity."""
    cliff = simulate_and_scan_community_scenario("hypergrowth_onboarding_cliff")
    bridge = simulate_and_scan_community_scenario("silent_connector_departure")
    mentored = simulate_and_scan_community_scenario("b9_mentored_steady_growth")
    cooling = simulate_deliberative_bridge_cooling()
    cliff_obs = cliff["observatory"]
    bridge_obs = bridge["observatory"]
    mentored_obs = mentored["observatory"]
    return {
        "demo_id": "D5_assimilation_cliff_and_fork",
        "assimilation_cliff_regime": cliff_obs["dominant_regime"],
        "assimilation_l8_alert": "L8_MIGRATION_ASSIMILATION_STRAIN" in cliff_obs["alerted_lenses"],
        "bridge_drain_regime": bridge_obs["dominant_regime"],
        "bridge_l6_alert": "L6_BRIDGE_EXIT_SELECTIVITY" in bridge_obs["alerted_lenses"],
        "mentored_graduation_regime": mentored_obs["dominant_regime"],
        "mentored_alerts": list(mentored_obs["alerted_lenses"]),
        "deliberative_bridge_cooling_arms": sorted(cooling["arms"].keys()),
    }


def run_demo_sybil_block_and_fvs_thaw() -> dict[str, Any]:
    """Execute Demo D6: Sybil clone-bloc blocking, FVS credit thaw, Braess & multi-stage pre-cliff triage."""
    sybil = simulate_and_scan_community_scenario("coordinated_clone_capture")
    authentic = simulate_and_scan_community_scenario("b10_authentic_broad_consensus")
    # 5-node 2-cycle clearing graph sharing hub node "hub" (exact feedback vertex set = ("hub",))
    fvs_edges = [
        ("hub", "m1"), ("m1", "m2"), ("m2", "hub"),
        ("hub", "m3"), ("m3", "m4"), ("m4", "hub"),
    ]
    thaw = solve_minimum_mass_credit_thaw_exact(fvs_edges)
    triage_specs = build_canonical_multistage_crisis_triage()
    sched = schedule_budgeted_multistage_repairs_exact(triage_specs)
    braess = simulate_organizational_braess_paradox()
    poly = compute_polycentric_nested_federation_scaling()
    return {
        "demo_id": "D6_sybil_block_and_fvs_thaw",
        "sybil_regime": sybil["observatory"]["dominant_regime"],
        "sybil_l9_alert": "L9_SYBIL_MONOCULTURE_CAPTURE" in sybil["observatory"]["alerted_lenses"],
        "authentic_consensus_alerts": list(authentic["observatory"]["alerted_lenses"]),
        "fvs_thaw": {
            "fvs_anchors": list(thaw["fvs_anchors"]),
            "fvs_size": thaw["fvs_size"],
            "n_cyclic_nodes": thaw["n_cyclic_nodes"],
            "leverage_multiplier": thaw["leverage_multiplier"],
            "budget_savings_fraction": thaw["budget_savings_fraction"],
        },
        "triage_optimal_all_survived": sched["optimal_ponr_leverage"]["all_organs_survived"],
        "triage_naive_all_survived": sched["naive_loudest_greedy"]["all_organs_survived"],
        "braess_keys": sorted(braess.keys()),
        "polycentric_keys": sorted(poly.keys()),
    }


__all__ = [
    "COMMUNITIES_DEMOS",
    "COMMUNITIES_PRESETS",
    "COMMUNITIES_GUIDES",
    "run_demo_scar_ratchet_vs_sunset",
    "run_demo_assimilation_cliff_and_fork",
    "run_demo_sybil_block_and_fvs_thaw",
]
