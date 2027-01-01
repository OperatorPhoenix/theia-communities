"""theia_communities -- Standalone Zero-Text Interaction Telemetry Observatory & Pre-Cliff Repair Spoke for THEIA."""
from __future__ import annotations

from importlib import import_module
from typing import Any

__version__ = "0.1.6"

_GROUPS: dict[str, tuple[str, ...]] = {
    "schema": (
        "TELEMETRY_SCHEMA_VERSION",
        "VALID_TIME_AXES",
        "VALID_EVENT_KINDS",
        "TYPED_SILENCE_CLASSES",
        "OBSERVABLE_EVENT_FIELDS",
        "ALLOWED_HEADER_FIELDS",
        "ALLOWED_EVENT_RECORD_FIELDS",
        "FORBIDDEN_PRIVILEGED_KEYS",
        "TelemetryStreamHeader",
        "InteractionTelemetryEvent",
        "parse_telemetry_header_dict",
        "parse_telemetry_event_dict",
        "serialize_telemetry_stream_jsonl",
        "parse_telemetry_stream_strict",
        "salted_anonymize_stream",
        "TelemetryFrozenReceipt",
        "build_telemetry_frozen_receipt",
        "ObservatoryReleaseReceipt",
        "build_observatory_release_receipt",
    ),
    "observatory": (
        "TELEMETRY_OBSERVATORY_VERSION",
        "COMMUNITY_RECEIPT_SCHEMA",
        "VALID_CERTIFICATE_STATUSES",
        "VALID_OPTIMIZATION_STATUSES",
        "VALID_SURVIVAL_FEASIBILITY_STATUSES",
        "compute_decision_projection",
        "build_community_receipt_envelope",
        "verify_community_receipt_integrity",
        "LENS_L1",
        "LENS_L2",
        "LENS_L3",
        "LENS_L4",
        "LENS_L5",
        "LENS_L6",
        "LENS_L7",
        "LENS_L8",
        "LENS_L9",
        "ALL_LENSES",
        "REGIME_HEALTHY",
        "REGIME_STRAIN_EXPORT_CLIFF",
        "REGIME_HORIZON_TRUST_FREEZE",
        "REGIME_SYNTHETIC_LETHALITY_BROKER",
        "REGIME_CUTSET_SUPPRESSION_RC2",
        "REGIME_FORCED_UNITY_FRICTION",
        "REGIME_HIGH_V_BRIDGE_DRAIN",
        "REGIME_POST_CRISIS_SCAR_FOSSILIZATION",
        "REGIME_ETERNAL_SEPTEMBER_ASSIMILATION_CLIFF",
        "REGIME_SYBIL_MONOCULTURE_CAPTURE",
        "LENS_TO_REGIME_AND_RUNG",
        "FROZEN_DEFAULT_THRESHOLDS",
        "audit_observatory_ast_airgap",
        "evaluate_telemetry_stream",
        "compute_mvs_slack_curve_exact",
        "evaluate_univariate_csd_baseline",
        "solve_minimum_mass_credit_thaw_exact",
        "MICRO_DELIBERATION_VERSION",
        "FROZEN_MICRO_SPIRAL_THRESHOLDS",
        "audit_micro_deliberation_airgap",
        "evaluate_micro_deliberation_stream",
        "build_synthetic_micro_deliberation_suite",
        "verify_and_freeze_micro_deliberation_scanner",
        "simulate_deliberative_bridge_cooling",
    ),
    "migration_and_repair": (
        "D_CRIT_M8_EXACT",
        "Z_LOCK_EXACT",
        "THETA_VIABLE_EXACT",
        "RUPTURE_SCENARIO_IDS",
        "BENIGN_ADVERSARY_IDS",
        "ALL_SCENARIO_IDS",
        "SCENARIO_METADATA",
        "simulate_telemetry_scenario",
        "simulate_and_scan_community_scenario",
        "run_community_repair_counterfactual",
        "ThreatenedOrganSpec",
        "compute_exact_ticks_to_ponr",
        "schedule_budgeted_multistage_repairs_exact",
        "build_canonical_multistage_crisis_triage",
        "compute_polycentric_nested_federation_scaling",
        "simulate_polycentric_subsidy_vs_coproduction",
        "simulate_organizational_braess_paradox",
        "simulate_knowledge_commons_goodhart_vs_mentorship",
        "simulate_supply_credit_3way_match_and_rework",
    ),
    "adapters": (
        "TELEMETRY_ADAPTERS_VERSION",
        "ADAPTER_REGISTRY",
        "AdaptedStream",
        "build_adapter_mini_fixtures",
        "run_adapter_on_fixture",
        "verify_adapter_mini_fixtures",
    ),
    "demos": (
        "COMMUNITIES_DEMOS",
        "COMMUNITIES_PRESETS",
        "COMMUNITIES_GUIDES",
        "run_demo_scar_ratchet_vs_sunset",
        "run_demo_assimilation_cliff_and_fork",
        "run_demo_sybil_block_and_fvs_thaw",
    ),
    "ingest": (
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
    ),
    "spoke": (
        "CommunitiesSpoke",
        "SPOKE",
        "get_spoke",
        "compute_release_receipt",
    ),
    "semantic_c14": (
        "SEMANTIC_C14_V3_SCHEMA",
        "DEFAULT_COMMUNITIES_THEOREMS",
        "build_community_semantic_c14_v3_receipt",
        "verify_community_semantic_c14_v3_receipt",
    ),
}

_OWNERS: dict[str, str] = {
    name: mod for mod, names in _GROUPS.items() for name in names
}

__all__ = ["__version__", *_OWNERS.keys()]


def __getattr__(name: str) -> Any:
    if name in _OWNERS:
        mod = import_module(f".{_OWNERS[name]}", __name__)
        val = getattr(mod, name)
        globals()[name] = val
        return val
    raise AttributeError(f"module {__name__!r} has no attribute {name!r}")


def __dir__() -> list[str]:
    return sorted(set(globals()) | set(__all__))
