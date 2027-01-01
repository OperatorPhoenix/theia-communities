"""theia_communities.cli -- Standalone CLI for `theia-communities` (`theia-communities <command>`)."""
from __future__ import annotations

import argparse
import json
from pathlib import Path
from typing import Any

from .adapters.fixtures import ADAPTER_REGISTRY, verify_adapter_mini_fixtures
from .demos import (
    COMMUNITIES_DEMOS,
    run_demo_assimilation_cliff_and_fork,
    run_demo_scar_ratchet_vs_sunset,
    run_demo_sybil_block_and_fvs_thaw,
)
from .ingest import (
    EXAMPLE_DATASETS,
    load_and_scan_community_file,
    load_example_dataset_text,
    scan_community_text,
)
from .migration_and_repair import (
    ALL_SCENARIO_IDS,
    build_canonical_multistage_crisis_triage,
    compute_polycentric_nested_federation_scaling,
    run_community_repair_counterfactual,
    schedule_budgeted_multistage_repairs_exact,
    simulate_and_scan_community_scenario,
    simulate_organizational_braess_paradox,
)
from .observatory import (
    audit_micro_deliberation_airgap,
    audit_observatory_ast_airgap,
    evaluate_micro_deliberation_stream,
    simulate_deliberative_bridge_cooling,
)
from .spoke import compute_release_receipt, get_spoke


def _print_json(obj: Any) -> None:
    print(json.dumps(obj, indent=2, sort_keys=True, default=str))


def _print_plain_scan_summary(res: dict[str, Any]) -> None:
    pe = res["plain_english"]
    ing = res["ingest"]
    print(f"[{pe['status_badge']}] {pe['diagnosis_title']}")
    print(f" File: {ing['filename']} ({ing['input_format']}, {ing['n_rows_parsed']} events across {pe['n_windows']} windows)")
    print(f" Privacy: Zero-text veil enforced (dropped text columns: {len(ing['dropped_text_columns'])}, anonymized: {ing['anonymized']})")
    if pe["first_alert_ts"] is not None:
        kpi_pct = "n/a" if pe["surface_kpis_green_ratio"] is None else f"{100.0 * float(pe['surface_kpis_green_ratio']):.0f}% green"
        print(f" Early Alert: tick {pe['first_alert_ts']} (surface KPIs at alert: {kpi_pct})")
    print(f" Summary: {pe['diagnosis_summary']}")
    print(f" Repair: {pe['recommended_repair']}")
    if pe["triggered_signals"]:
        print(" Signals:")
        for sig in pe["triggered_signals"]:
            print(f" - {sig['name']} (first tick {sig['first_alert_ts']}): {sig['meaning']}")


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(
        prog="theia-communities",
        description="Zero-Text Community Early-Warning Observatory, CSV/JSONL Scanner & Pre-Cliff Repair CLI.",
    )
    sub = parser.add_subparsers(dest="command", required=True)

    p_scan = sub.add_parser(
        "scan",
        help="Scan your own CSV or JSONL community interaction log (or a bundled sample dataset).",
    )
    p_scan.add_argument(
        "input_file",
        nargs="?",
        type=Path,
        default=None,
        help="Path to a .csv or .jsonl community interaction log.",
    )
    p_scan.add_argument(
        "--example",
        choices=[d["id"] for d in EXAMPLE_DATASETS],
        default=None,
        help="Scan one of the bundled human-readable example datasets instead of a file path.",
    )
    p_scan.add_argument(
        "--format",
        dest="fmt",
        choices=("auto", "csv", "jsonl"),
        default="auto",
        help="Force input format ('auto' detects CSV vs. JSONL automatically).",
    )
    p_scan.add_argument(
        "--anonymize",
        action="store_true",
        help="Pseudonymize actor/group/channel IDs with salted SHA-256 before scanning.",
    )
    p_scan.add_argument(
        "--plain",
        action="store_true",
        help="Print a concise plain-English verdict instead of full JSON.",
    )

    p_sim = sub.add_parser("simulate", help="Simulate & scan a built-in community scenario.")
    p_sim.add_argument("scenario_id", nargs="?", default="post_crisis_bureaucracy_scar", choices=list(ALL_SCENARIO_IDS))
    p_sim.add_argument("--counterfactual", action="store_true", help="Run pre-cliff vs. post-cliff repair counterfactual.")

    p_rep = sub.add_parser("repair", help="Run pre-cliff repair triage, Braess, or polycentric analysis.")
    p_rep.add_argument(
        "--mode",
        default="triage",
        choices=("triage", "braess", "polycentric"),
        help="Repair / governance simulation mode.",
    )

    p_del = sub.add_parser("deliberation", help="Run dyadic micro-spiral scan or bridge-cooling demo.")
    p_del.add_argument("--jsonl", type=Path, default=None, help="Optional JSONL file to scan.")

    sub.add_parser("receipt", help="Print clean v1 SHA-256 release lock receipt and AST air-gap status.")
    p_demos = sub.add_parser("demos", help="List or run theorem-backed interactive demos (D4..D6).")
    p_demos.add_argument("--run", choices=("all", "D4", "D5", "D6"), default=None)

    sub.add_parser("adapters", help="List and certify all 17 zero-NLP public-dataset adapters offline.")
    sub.add_parser("check", help="Run the full standalone spoke self-check (`-B -O`-safe).")

    args = parser.parse_args(argv)

    if args.command == "scan":
        if args.example is not None:
            fname, text = load_example_dataset_text(args.example)
            res = scan_community_text(text, filename=fname, fmt=args.fmt, anonymize=args.anonymize)
        else:
            if args.input_file is None:
                parser.error("scan requires either an input_file (.csv/.jsonl) or --example <id>")
            res = load_and_scan_community_file(args.input_file, fmt=args.fmt, anonymize=args.anonymize)
        if args.plain:
            _print_plain_scan_summary(res)
        else:
            _print_json(res)
        return 0

    if args.command == "simulate":
        if args.counterfactual:
            _print_json(run_community_repair_counterfactual(args.scenario_id))
        else:
            _print_json(simulate_and_scan_community_scenario(args.scenario_id))
        return 0

    if args.command == "repair":
        if args.mode == "triage":
            _print_json(schedule_budgeted_multistage_repairs_exact(build_canonical_multistage_crisis_triage()))
        elif args.mode == "braess":
            _print_json(simulate_organizational_braess_paradox())
        else:
            _print_json(compute_polycentric_nested_federation_scaling())
        return 0

    if args.command == "deliberation":
        if args.jsonl is not None:
            _print_json(evaluate_micro_deliberation_stream(args.jsonl.read_text(encoding="utf-8")))
        else:
            _print_json(simulate_deliberative_bridge_cooling())
        return 0

    if args.command == "receipt":
        _print_json({
            "receipt": compute_release_receipt().to_dict(),
            "observatory_airgap": audit_observatory_ast_airgap(),
            "micro_airgap": audit_micro_deliberation_airgap(),
        })
        return 0

    if args.command == "demos":
        if args.run is None:
            _print_json([d.to_json() for d in COMMUNITIES_DEMOS])
        elif args.run == "D4":
            _print_json(run_demo_scar_ratchet_vs_sunset())
        elif args.run == "D5":
            _print_json(run_demo_assimilation_cliff_and_fork())
        elif args.run == "D6":
            _print_json(run_demo_sybil_block_and_fvs_thaw())
        else:
            _print_json({
                "D4": run_demo_scar_ratchet_vs_sunset(),
                "D5": run_demo_assimilation_cliff_and_fork(),
                "D6": run_demo_sybil_block_and_fvs_thaw(),
            })
        return 0

    if args.command == "adapters":
        res = verify_adapter_mini_fixtures()
        _print_json({"adapters": list(ADAPTER_REGISTRY), "verified_count": len(res["fixtures"]), "ok": res["ok"]})
        return 0

    if args.command == "check":
        res = get_spoke().run_self_check()
        _print_json(res)
        return 0 if res.get("status") == "PASS" else 1

    return 1


if __name__ == "__main__":
    raise SystemExit(main())
