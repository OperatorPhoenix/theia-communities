#!/usr/bin/env python3
"""Standalone `-B -O`-safe verification suite for `releases/theia-communities/` (`0` bare `assert`s)."""
from __future__ import annotations

import ast
import base64
from fractions import Fraction
import itertools
import json
from pathlib import Path
import time
from typing import Any

from theia_dynamics.core.schema import TheiaRefusal, theia_check
from theia_dynamics.core.spokes import TheiaSpoke, discover_installed_spokes

import theia_communities as tc
from theia_communities.adapters import ADAPTER_REGISTRY, verify_adapter_mini_fixtures
from theia_communities.demos import (
    COMMUNITIES_DEMOS,
    run_demo_assimilation_cliff_and_fork,
    run_demo_scar_ratchet_vs_sunset,
    run_demo_sybil_block_and_fvs_thaw,
)
from theia_communities.migration_and_repair import (
    ALL_SCENARIO_IDS,
    BENIGN_ADVERSARY_IDS,
    RUPTURE_SCENARIO_IDS,
    ThreatenedOrganSpec,
    _simulate_schedule_exact,
    build_canonical_multistage_crisis_triage,
    compute_polycentric_nested_federation_scaling,
    run_community_repair_counterfactual,
    schedule_budgeted_multistage_repairs_exact,
    simulate_and_scan_community_scenario,
    simulate_knowledge_commons_goodhart_vs_mentorship,
    simulate_organizational_braess_paradox,
    simulate_polycentric_subsidy_vs_coproduction,
    simulate_supply_credit_3way_match_and_rework,
)
from theia_communities.observatory import (
    ALL_LENSES,
    _sha256_canonical_json,
    audit_micro_deliberation_airgap,
    audit_observatory_ast_airgap,
    compute_mvs_slack_curve_exact,
    evaluate_micro_deliberation_stream,
    evaluate_telemetry_stream,
    simulate_deliberative_bridge_cooling,
    solve_minimum_mass_credit_thaw_exact,
    verify_and_freeze_micro_deliberation_scanner,
    verify_community_receipt_integrity,
)
from theia_communities.cli import main as cli_main
from theia_communities.ingest import (
    list_example_datasets,
    load_and_scan_community_file,
    scan_community_text,
)
from theia_communities.schema import parse_telemetry_stream_strict, salted_anonymize_stream
from theia_communities.spoke import compute_release_receipt, get_spoke

REPO_ROOT = Path(__file__).resolve().parents[1]

# Encoded so no forbidden token appears literally anywhere in this repository (including tests).
_AIRGAP_TOKEN_B64: tuple[str, ...] = (
    "YnlybmVz",
    "dmNtcw==",
    "cGtodWQ=",
    "Y2hhcnRfYXRsYXM=",
    "cHlib3k=",
    "Z2FtZWJveQ==",
    "Z2FtZV9ib3k=",
    "c204Mw==",
    "a2FudG8=",
    "cG9rZW1vbg==",
    "cG9rw6ltb24=",
    "bnVyc2VyeQ==",
    "bW9ycGhvZ2VuZXNpcw==",
    "dGhlaWFfb3JnYW5pc20=",
)
_AIRGAP_TOKENS: tuple[str, ...] = tuple(
    base64.b64decode(b).decode("utf-8") for b in _AIRGAP_TOKEN_B64
)

_FORBIDDEN_IMPORT_ROOTS: frozenset[str] = frozenset({
    "tools",
    "atlas_tools",
    "platform",
    "consolidation",
    "relic",
})


def _check_hygiene_and_airgap() -> dict[str, Any]:
    py_files = sorted(REPO_ROOT.rglob("*.py"))
    all_text_files = sorted(
        p for p in REPO_ROOT.rglob("*")
        if p.is_file() and p.suffix.lower() in {".py", ".md", ".toml", ".html", ".css", ".js", ".json"}
    )
    bare_asserts: list[str] = []
    bad_imports: list[str] = []
    for p in py_files:
        raw = p.read_text(encoding="utf-8")
        tree = ast.parse(raw, filename=str(p))
        for node in ast.walk(tree):
            if isinstance(node, ast.Assert):
                bare_asserts.append(f"{p.relative_to(REPO_ROOT)}:{node.lineno}")
            elif isinstance(node, ast.Import):
                for alias in node.names:
                    root = alias.name.split(".", 1)[0]
                    if root in _FORBIDDEN_IMPORT_ROOTS:
                        bad_imports.append(f"{p.relative_to(REPO_ROOT)}:{node.lineno}:{alias.name}")
            elif isinstance(node, ast.ImportFrom) and node.level == 0 and node.module:
                root = node.module.split(".", 1)[0]
                if root in _FORBIDDEN_IMPORT_ROOTS:
                    bad_imports.append(f"{p.relative_to(REPO_ROOT)}:{node.lineno}:{node.module}")

    forb_hits: list[str] = []
    for p in all_text_files:
        low = p.read_text(encoding="utf-8", errors="replace").lower()
        for tok in _AIRGAP_TOKENS:
            if tok in low:
                forb_hits.append(f"{p.relative_to(REPO_ROOT)}:{tok}")

    theia_check(len(bare_asserts) == 0, "HYG-ASSERT", f"Bare asserts found: {bare_asserts}")
    theia_check(len(bad_imports) == 0, "HYG-IMPORT", f"Forbidden monorepo imports: {bad_imports}")
    theia_check(len(forb_hits) == 0, "HYG-AIRGAP", f"Forbidden air-gap tokens found: {forb_hits}")

    obs_ag = audit_observatory_ast_airgap()
    mic_ag = audit_micro_deliberation_airgap()
    theia_check(obs_ag["airgap_clean"], "OBS-AIRGAP", f"Observatory AST air-gap failed: {obs_ag}")
    theia_check(mic_ag["airgap_clean"], "MIC-AIRGAP", f"Micro-deliberation AST air-gap failed: {mic_ag}")
    return {"py_files": len(py_files), "text_files_scanned": len(all_text_files), "airgap_clean": True}


def _check_scenarios_and_lenses() -> dict[str, Any]:
    rupture_detected = 0
    benign_false_alarms = 0
    for sid in RUPTURE_SCENARIO_IDS:
        res = simulate_and_scan_community_scenario(sid)
        obs = res["observatory"]
        theia_check(len(obs["alerted_lenses"]) >= 1, "SCEN-RUPT", f"{sid} failed to alert: {obs['dominant_regime']}")
        rupture_detected += 1
    for sid in BENIGN_ADVERSARY_IDS:
        res = simulate_and_scan_community_scenario(sid)
        obs = res["observatory"]
        if obs["alerted_lenses"]:
            benign_false_alarms += 1
    theia_check(
        rupture_detected == len(RUPTURE_SCENARIO_IDS),
        "SCEN-RUPT-ALL",
        f"Rupture detection {rupture_detected}/{len(RUPTURE_SCENARIO_IDS)}",
    )
    theia_check(
        benign_false_alarms == 0,
        "SCEN-BENIGN-FP",
        f"Benign adversaries had {benign_false_alarms} false alarms",
    )
    # Test strict privileged-key refusal
    refused = False
    try:
        parse_telemetry_stream_strict('{"record_type":"header","schema_version":"theia_telemetry_event_v1","stream_id":"bad","time_axis":"sim_ticks","observed_fields":["actor_id"],"ground_truth_rupture":true}\n')
    except TheiaRefusal:
        refused = True
    theia_check(refused, "SCHEMA-REFUSE", "Privileged key was not refused")

    # Test counterfactual repair & MVS slack curve
    cf = run_community_repair_counterfactual("post_crisis_bureaucracy_scar")
    theia_check(
        bool(cf["pre_cliff_survived"]) and bool(cf["post_cliff_failed"]) and cf["delta_t_lead"] > 0,
        "CF-SUMMARY",
        f"Counterfactual failed: {cf}",
    )
    slack = compute_mvs_slack_curve_exact()
    theia_check(isinstance(slack, dict) and len(slack.get("curve", [])) == 7, "MVS-SLACK", "MVS slack curve failed")
    return {
        "rupture_detected": rupture_detected,
        "benign_checked": len(BENIGN_ADVERSARY_IDS),
        "benign_false_alarms": benign_false_alarms,
        "lenses": len(ALL_LENSES),
    }


def _check_repair_deliberation_and_adapters() -> dict[str, Any]:
    specs = build_canonical_multistage_crisis_triage()
    sched = schedule_budgeted_multistage_repairs_exact(specs)
    theia_check(
        bool(sched["optimal_ponr_leverage"]["all_organs_survived"])
        and not bool(sched["naive_loudest_greedy"]["all_organs_survived"]),
        "REP-TRIAGE",
        f"Triage failed: {sched['optimal_ponr_leverage']}",
    )
    poly = compute_polycentric_nested_federation_scaling()
    theia_check(isinstance(poly, dict), "REP-POLY", "Polycentric scaling failed")
    sub = simulate_polycentric_subsidy_vs_coproduction()
    theia_check(isinstance(sub, dict), "REP-SUB", "Subsidy vs coproduction failed")
    braess = simulate_organizational_braess_paradox()
    theia_check(isinstance(braess, dict), "REP-BRAESS", "Braess paradox failed")
    kc = simulate_knowledge_commons_goodhart_vs_mentorship()
    theia_check(isinstance(kc, dict), "REP-KC", "Knowledge commons failed")
    sc = simulate_supply_credit_3way_match_and_rework()
    theia_check(isinstance(sc, dict), "REP-SC", "Supply credit 3-way match failed")

    micro = verify_and_freeze_micro_deliberation_scanner()
    theia_check(
        bool(micro.get("airgap_clean"))
        and micro.get("synthetic_spirals_passed", 0) >= 3
        and micro.get("synthetic_benign_false_alarms", 1) == 0,
        "MICRO-VERIFY",
        f"Micro scanner failed: {micro}",
    )
    cool = simulate_deliberative_bridge_cooling()
    theia_check(isinstance(cool, dict) and "arms" in cool, "MICRO-COOL", "Bridge cooling failed")

    thaw = solve_minimum_mass_credit_thaw_exact(
        [("hub", "m1"), ("m1", "m2"), ("m2", "hub"), ("hub", "m3"), ("m3", "m4"), ("m4", "hub")]
    )
    theia_check(
        thaw["fvs_size"] == 1 and thaw["fvs_anchors"] == ("hub",) and thaw["dag_verified"],
        "FVS-THAW",
        f"Unexpected FVS thaw: {thaw}",
    )

    fx = verify_adapter_mini_fixtures()
    theia_check(bool(fx["ok"]) and len(fx["fixtures"]) == len(ADAPTER_REGISTRY) == 17, "ADAPT-17", "17-adapter check failed")
    return {"adapters_verified": len(fx["fixtures"]), "fvs_anchors": list(thaw["fvs_anchors"])}


def _check_spoke_plugin_routes_drawers_and_demos() -> dict[str, Any]:
    spoke = get_spoke()
    theia_check(isinstance(spoke, TheiaSpoke), "SPOKE-PROTO", "CommunitiesSpoke failed TheiaSpoke protocol")
    discovered = discover_installed_spokes()
    ids = [s.manifest.spoke_id for s in discovered]
    theia_check("communities" in ids, "SPOKE-DISCOVER", f"'communities' not in discovered spokes: {ids}")

    # Verify routes & legacy_alias
    routes = list(spoke.routes())
    by_path = {r.path: r for r in routes}
    theia_check("/api/spokes/communities/observatory" in by_path, "ROUTE-OBS", "Missing observatory route")
    theia_check(
        by_path["/api/spokes/communities/observatory"].legacy_alias == "/api/communities_observatory",
        "ROUTE-ALIAS",
        "Missing /api/communities_observatory legacy alias",
    )
    obs_resp = by_path["/api/spokes/communities/observatory"].handler({"action": "catalog"})
    theia_check(obs_resp["status"] == "OK" and len(obs_resp["lenses"]) == 9, "ROUTE-OBS-RUN", "Observatory route failed")
    rep_resp = by_path["/api/spokes/communities/repair"].handler({"mode": "triage"})
    theia_check(rep_resp["status"] == "OK", "ROUTE-REP-RUN", "Repair route failed")
    del_resp = by_path["/api/spokes/communities/deliberation"].handler({"action": "bridge_cooling"})
    theia_check(del_resp["status"] == "OK", "ROUTE-DEL-RUN", "Deliberation route failed")
    rec_resp = by_path["/api/spokes/communities/receipt"].handler({})
    theia_check(rec_resp["status"] == "OK" and rec_resp["observatory_airgap"]["airgap_clean"], "ROUTE-REC-RUN", "Receipt route failed")

    # Verify zero-CDN Studio drawer
    drawers = list(spoke.drawers())
    theia_check(len(drawers) == 1, "DRAWER-CNT", f"Expected 1 drawer, got {len(drawers)}")
    blob = drawers[0].html_fragment + "\n" + drawers[0].css_fragment + "\n" + drawers[0].js_fragment
    theia_check(
        "http://" not in blob.lower() and "https://" not in blob.lower() and "cdn" not in blob.lower(),
        "DRAWER-NOCDN",
        "External URL or CDN found in Studio drawer",
    )

    # Verify all 3 theorem-backed demos D4..D6 + honest_limit
    theia_check(len(COMMUNITIES_DEMOS) == 3, "DEMOS-CNT", "Expected 3 demos D4..D6")
    for d in COMMUNITIES_DEMOS:
        theia_check(bool(d.honest_limit.strip()) and len(d.lean_theorem_anchors) >= 2, "DEMO-SPEC", f"Incomplete demo {d.demo_id}")
    d4 = run_demo_scar_ratchet_vs_sunset()
    d5 = run_demo_assimilation_cliff_and_fork()
    d6 = run_demo_sybil_block_and_fvs_thaw()
    theia_check(d4["scar_l7_alert"] and not d4["clean_unwind_alerts"], "DEMO-D4", f"D4 failed: {d4}")
    theia_check(d5["assimilation_l8_alert"] and not d5["mentored_alerts"], "DEMO-D5", f"D5 failed: {d5}")
    theia_check(
        d6["sybil_l9_alert"]
        and not d6["authentic_consensus_alerts"]
        and d6["fvs_thaw"]["fvs_size"] == 1
        and d6["triage_optimal_all_survived"]
        and not d6["triage_naive_all_survived"],
        "DEMO-D6",
        f"D6 failed: {d6}",
    )

    # Verify clean v1 release lock receipt determinism
    r1 = compute_release_receipt()
    r2 = compute_release_receipt()
    theia_check(r1.combined_release_sha256 == r2.combined_release_sha256, "LOCK-DET", "Non-deterministic release SHA-256")

    # Verify lazy top-level exports
    theia_check(tc.__version__ == "0.1.6" and hasattr(tc, "evaluate_telemetry_stream"), "LAZY-INIT", "Lazy top-level init failed")
    sc_res = spoke.run_self_check()
    theia_check(sc_res["status"] == "PASS", "SPOKE-SELF-CHECK", f"Spoke self-check failed: {sc_res}")

    return {
        "discovered_spokes": ids,
        "routes": len(routes),
        "demos": len(COMMUNITIES_DEMOS),
        "combined_release_sha256": r1.combined_release_sha256,
    }


def _check_byo_ingest_examples_cli_and_assets() -> dict[str, Any]:
    # 1. Verify all 3 bundled human-readable example datasets
    ex_list = list_example_datasets()
    theia_check(len(ex_list) == 3 and all(e["exists"] and e["size_bytes"] > 0 for e in ex_list), "BYO-EX-LIST", f"Missing examples: {ex_list}")

    ex_dir = REPO_ROOT / "examples"
    res_healthy = load_and_scan_community_file(ex_dir / "healthy_mentored_project.csv")
    theia_check(
        res_healthy["plain_english"]["status_badge"] == "HEALTHY BASELINE"
        and len(res_healthy["observatory"]["alerted_lenses"]) == 0,
        "BYO-EX-HEALTHY",
        f"Healthy CSV false alarm: {res_healthy['plain_english']}",
    )
    res_scar = load_and_scan_community_file(ex_dir / "post_crisis_rule_calcification.csv")
    theia_check(
        res_scar["plain_english"]["status_badge"] == "EARLY WARNING"
        and res_scar["plain_english"]["diagnosis_title"] == "Post-Crisis Rule Calcification",
        "BYO-EX-SCAR",
        f"Rule calcification CSV failed: {res_scar['plain_english']}",
    )
    res_onboard = load_and_scan_community_file(ex_dir / "onboarding_overload_stream.jsonl")
    theia_check(
        res_onboard["plain_english"]["status_badge"] == "EARLY WARNING"
        and res_onboard["plain_english"]["diagnosis_title"] == "Onboarding Overload Cliff",
        "BYO-EX-ONBOARD",
        f"Onboarding overload JSONL failed: {res_onboard['plain_english']}",
    )

    # 2. Verify flexible BYO CSV with ISO-8601 timestamps, everyday verbs, and zero-text column quarantine
    byo_csv = "\n".join([
        "timestamp,actor_id,event_type,target_id,group_id,response_latency,message,sentiment",
        "2026-01-01T00:00:00Z,ada,request,lin,core,,secret text ignored,0.9",
        "2026-01-01T01:00:00Z,lin,review,ada,core,1,more text ignored,0.8",
        "2026-01-01T02:00:00Z,sam,pr,,newcomers,,pr body ignored,0.7",
        "2026-01-01T03:00:00Z,ada,merge,,core,,merge note ignored,0.9",
        "2026-01-01T04:00:00Z,lin,request,ada,core,,ping ignored,0.5",
        "2026-01-01T05:00:00Z,ada,response,lin,core,1,pong ignored,0.6",
    ])
    res_byo = scan_community_text(byo_csv, filename="custom_team.csv", anonymize=True)
    theia_check(
        res_byo["status"] == "OK"
        and res_byo["ingest"]["n_rows_parsed"] == 6
        and res_byo["ingest"]["anonymized"] is True
        and res_byo["ingest"]["dropped_text_columns"] == ["message", "sentiment"],
        "BYO-CSV-QUARANTINE",
        f"Zero-text quarantine failed: {res_byo['ingest']}",
    )

    # 3. Verify Studio spoke BYO routes (`list_examples`, `scan_example`, `scan_upload`, `counterfactual`) & visual UI
    spoke = get_spoke()
    obs_handler = {r.path: r.handler for r in spoke.routes()}["/api/spokes/communities/observatory"]
    ex_route = obs_handler({"action": "list_examples"})
    theia_check(ex_route["status"] == "OK" and len(ex_route["examples"]) == 3, "BYO-ROUTE-LIST", "list_examples route failed")
    scan_ex_route = obs_handler({"action": "scan_example", "example_id": "post_crisis_rule_calcification"})
    theia_check(scan_ex_route["plain_english"]["status_badge"] == "EARLY WARNING", "BYO-ROUTE-EX", "scan_example route failed")
    upload_route = obs_handler({"action": "scan_upload", "filename": "drop.csv", "text": byo_csv})
    theia_check(upload_route["status"] == "OK" and upload_route["ingest"]["n_rows_parsed"] == 6, "BYO-ROUTE-UP", "scan_upload route failed")
    cf_route = obs_handler({"action": "counterfactual", "scenario_id": "post_crisis_bureaucracy_scar"})
    theia_check("plain_english" in cf_route and cf_route["result"]["pre_cliff_survived"], "BYO-ROUTE-CF", "counterfactual plain_english missing")

    drawer = list(spoke.drawers())[0]
    theia_check(
        "comm-dropzone" in drawer.html_fragment
        and "buildTimelineSvg" in drawer.js_fragment
        and "buildCounterfactualSvg" in drawer.js_fragment
        and "Post-Crisis Rule Calcification" in drawer.html_fragment,
        "BYO-DRAWER-VISUAL",
        "Studio drawer missing drag-and-drop upload or visual SVG cards",
    )

    # 4. Verify CLI `scan` on CSV file & `--example`
    theia_check(cli_main(["scan", str(ex_dir / "healthy_mentored_project.csv"), "--plain"]) == 0, "BYO-CLI-CSV", "CLI scan CSV failed")
    theia_check(cli_main(["scan", "--example", "onboarding_overload_stream", "--anonymize", "--plain"]) == 0, "BYO-CLI-EX", "CLI scan --example failed")

    # 5. Verify local SVG diagram and one-click launchers
    svg_path = REPO_ROOT / "docs" / "assets" / "early_warning_lead_window.svg"
    bat_path = REPO_ROOT / "Launch_THEIA_Communities.bat"
    sh_path = REPO_ROOT / "launch_theia_communities.sh"
    theia_check(svg_path.is_file() and bat_path.is_file() and sh_path.is_file(), "BYO-ASSETS", "Missing SVG or launcher scripts")

    return {
        "examples_verified": 3,
        "dropped_text_columns_verified": res_byo["ingest"]["dropped_text_columns"],
        "svg_bytes": svg_path.stat().st_size,
        "launchers_present": True,
    }


def _expect_refusal(fn: Any, label: str) -> None:
    refused = False
    try:
        fn()
    except TheiaRefusal:
        refused = True
    theia_check(refused, "RECEIPT-TAMPER-REFUSE", f"Expected TheiaRefusal for {label}")


def _check_composition_receipt_integrity() -> dict[str, Any]:
    """Astra Finding 4: verify receipt propagation, JSON reload consistency & fail-closed tamper refusal."""
    # 1. Exact scenario scan + JSON round-trip reload
    scen = simulate_and_scan_community_scenario("post_crisis_bureaucracy_scar")
    scen_reloaded = json.loads(json.dumps(scen))
    v_scen = verify_community_receipt_integrity(scen_reloaded)
    theia_check(v_scen["valid"] and v_scen["certificate_status"] == "exact" and v_scen["upstream_verified"] >= 1, "RCPT-SCEN", f"Bad scenario receipt: {v_scen}")

    # 2. Empty stream -> bounded_incomplete observatory receipt
    empty_jsonl = '{"record_type":"header","schema":"theia_telemetry_event_v1","stream_id":"empty_s","time_axis":"sim_ticks","observed_fields":["actor_id","group_id","event_kind","magnitude_num","magnitude_den"]}\n'
    empty_obs = evaluate_telemetry_stream(empty_jsonl)
    v_empty = verify_community_receipt_integrity(json.loads(json.dumps(empty_obs)))
    theia_check(v_empty["valid"] and v_empty["certificate_status"] == "bounded_incomplete", "RCPT-EMPTY", f"Empty stream must be bounded_incomplete: {v_empty}")

    # 3. Repair counterfactual (3-branch upstream chain) & multistage triage
    cf = run_community_repair_counterfactual("post_crisis_bureaucracy_scar")
    v_cf = verify_community_receipt_integrity(json.loads(json.dumps(cf)))
    theia_check(v_cf["valid"] and v_cf["certificate_status"] == "exact" and v_cf["upstream_verified"] == 3, "RCPT-CF", f"Bad counterfactual receipt: {v_cf}")

    triage = schedule_budgeted_multistage_repairs_exact(build_canonical_multistage_crisis_triage())
    v_tr = verify_community_receipt_integrity(json.loads(json.dumps(triage)))
    theia_check(v_tr["valid"] and v_tr["certificate_status"] == "exact", "RCPT-TRIAGE", f"Bad triage receipt: {v_tr}")

    # 4. Studio spoke handlers preserve upstream completeness & pass recursive verification
    spoke = get_spoke()
    by_path = {r.path: r for r in spoke.routes()}
    spk_obs = by_path["/api/spokes/communities/observatory"].handler({"action": "scan_scenario", "scenario_id": "post_crisis_bureaucracy_scar"})
    spk_cf = by_path["/api/spokes/communities/observatory"].handler({"action": "counterfactual", "scenario_id": "post_crisis_bureaucracy_scar"})
    spk_tr = by_path["/api/spokes/communities/repair"].handler({"mode": "triage"})
    spk_rc = by_path["/api/spokes/communities/receipt"].handler({})
    for lbl, obj in (("spk_obs", spk_obs), ("spk_cf", spk_cf), ("spk_tr", spk_tr), ("spk_rc", spk_rc)):
        vr = verify_community_receipt_integrity(json.loads(json.dumps(obj)))
        theia_check(vr["valid"] and vr["certificate_status"] == "exact", f"RCPT-{lbl}", f"{lbl} receipt failed: {vr}")

    # 5. Six fail-closed tamper refusals (must raise TheiaRefusal!)
    # (a) Tampered receipt_sha256
    bad_sha = json.loads(json.dumps(scen))
    bad_sha["composition_receipt"]["receipt_sha256"] = "0" * 64
    _expect_refusal(lambda: verify_community_receipt_integrity(bad_sha), "tampered_receipt_sha256")

    # (b) Forged exact status on empty stream (even with recomputed SHA!)
    bad_exact = json.loads(json.dumps(empty_obs["composition_receipt"]))
    bad_exact["certificate_status"] = "exact"
    bad_exact["incompleteness_reasons"] = []
    bad_exact["receipt_sha256"] = _sha256_canonical_json({k: v for k, v in bad_exact.items() if k != "receipt_sha256"})
    _expect_refusal(lambda: verify_community_receipt_integrity(bad_exact), "forged_exact_on_incomplete_window")

    # (c) Contradicting alert_present=False with non-empty alerted_lenses (even with recomputed SHA!)
    bad_alert = json.loads(json.dumps(scen["observatory"]["composition_receipt"]))
    bad_alert["verdict_summary"]["alert_present"] = False
    bad_alert["receipt_sha256"] = _sha256_canonical_json({k: v for k, v in bad_alert.items() if k != "receipt_sha256"})
    _expect_refusal(lambda: verify_community_receipt_integrity(bad_alert), "contradicting_alert_present_flag")

    # (d) Outer dominant_regime mutated after receipt sealing
    bad_outer = json.loads(json.dumps(scen["observatory"]))
    bad_outer["dominant_regime"] = "HEALTHY_PROPORTIONATE_ADAPTER"
    _expect_refusal(lambda: verify_community_receipt_integrity(bad_outer), "outer_dominant_regime_tamper")

    # (e) Upstream observatory tampered inside repair_counterfactual
    bad_cf_up = json.loads(json.dumps(cf))
    bad_cf_up["unrepaired_observatory"]["receipt_sha256"] = "f" * 64
    _expect_refusal(lambda: verify_community_receipt_integrity(bad_cf_up), "counterfactual_broken_upstream_chain")

    # (f) Outer pre_cliff_survived flipped in repair_counterfactual
    bad_cf_flag = json.loads(json.dumps(cf))
    bad_cf_flag["pre_cliff_survived"] = not bad_cf_flag["pre_cliff_survived"]
    _expect_refusal(lambda: verify_community_receipt_integrity(bad_cf_flag), "counterfactual_outer_verdict_flip")

    # 6. Astra Finding 1: Exact 7-organ counterexample vs brute-force 7!=5040 & bounded_incomplete caps
    astra_7_organs = [
        ThreatenedOrganSpec("org_0", "core", Fraction(3, 10), Fraction(2, 1), repair_cost=2),
        ThreatenedOrganSpec("org_1", "core", Fraction(4, 10), Fraction(2, 1), repair_cost=1),
        ThreatenedOrganSpec("org_2", "leaf", Fraction(8, 10), Fraction(1, 1), repair_cost=1),
        ThreatenedOrganSpec("org_3", "leaf", Fraction(8, 10), Fraction(1, 1), repair_cost=1),
        ThreatenedOrganSpec("org_4", "leaf", Fraction(8, 10), Fraction(1, 1), repair_cost=1),
        ThreatenedOrganSpec("org_5", "leaf", Fraction(8, 10), Fraction(1, 1), repair_cost=1),
        ThreatenedOrganSpec("org_6", "leaf", Fraction(8, 10), Fraction(1, 1), repair_cost=1),
    ]
    res_7_exact = schedule_budgeted_multistage_repairs_exact(astra_7_organs, budget_per_tick=2, horizon_ticks=10)
    v_7_exact = verify_community_receipt_integrity(json.loads(json.dumps(res_7_exact)))
    theia_check(
        v_7_exact["valid"]
        and res_7_exact["optimal_ponr_leverage"]["all_organs_survived"] is True
        and res_7_exact["optimal_ponr_leverage"]["min_organ_final_z"] == 0.756319
        and res_7_exact["certificate_status"] == "exact"
        and res_7_exact["exhaustive_schedule_search"] is True
        and res_7_exact["trajectory_arithmetic"] == "bounded_dyadic_fraction_2p24"
        and res_7_exact["optimization_status"] == "exact_lexicographic_optimal"
        and res_7_exact["survival_feasibility_status"] == "feasible_verified_optimal"
        and res_7_exact["optimal_ponr_leverage_order"][0].startswith("repair:org_0"),
        "ASTRA-F1-7EXACT",
        f"7-organ exact subset-DP mismatch: {res_7_exact['optimal_ponr_leverage']['min_organ_final_z']}, {res_7_exact['optimization_status']}",
    )
    # Cross-check exact subset-DP against brute-force all 7! = 5,040 permutations in exact Fraction!
    actions_7 = [(f"repair:{o.organ_id} ({o.category_tag})", (i,), o.repair_cost) for i, o in enumerate(astra_7_organs)]
    bf_best = (False, Fraction(-1, 1))
    for perm in itertools.permutations(actions_7):
        cand = _simulate_schedule_exact(astra_7_organs, perm, budget_per_tick=2, horizon_ticks=10)
        key = (bool(cand["all_organs_survived"]), Fraction(cand["min_organ_final_z_exact"]))
        if key > bf_best:
            bf_best = key
    dp_key = (
        bool(res_7_exact["optimal_ponr_leverage"]["all_organs_survived"]),
        Fraction(res_7_exact["optimal_ponr_leverage"]["min_organ_final_z_exact"]),
    )
    theia_check(dp_key == bf_best, "ASTRA-F1-BF5040", f"DP optimum {dp_key} != brute-force 5040 optimum {bf_best}")

    # Forced heuristic cap (max_exact_actions=6) on same 7 organs -> bounded_incomplete + unverified failure
    res_7_heur = schedule_budgeted_multistage_repairs_exact(
        astra_7_organs, budget_per_tick=2, horizon_ticks=10, max_exact_actions=6
    )
    v_7_heur = verify_community_receipt_integrity(json.loads(json.dumps(res_7_heur)))
    theia_check(
        v_7_heur["valid"]
        and res_7_heur["optimal_ponr_leverage"]["all_organs_survived"] is False
        and res_7_heur["optimal_ponr_leverage"]["min_organ_final_z"] == 0.000002
        and res_7_heur["certificate_status"] == "bounded_incomplete"
        and res_7_heur["exhaustive_schedule_search"] is False
        and res_7_heur["optimization_status"] == "heuristic_unverified_failure"
        and res_7_heur["survival_feasibility_status"] == "unknown_heuristic_failed"
        and len(res_7_heur["incompleteness_reasons"]) >= 2,
        "ASTRA-F1-7HEUR",
        f"7-organ capped heuristic mismatch: {res_7_heur['certificate_status']}, {res_7_heur['optimization_status']}",
    )
    # Forging "exact" on capped heuristic receipt (even with recomputed SHA!) must fail closed
    forged_7 = json.loads(json.dumps(res_7_heur["composition_receipt"]))
    forged_7["certificate_status"] = "exact"
    forged_7["incompleteness_reasons"] = []
    forged_7["receipt_sha256"] = _sha256_canonical_json({k: v for k, v in forged_7.items() if k != "receipt_sha256"})
    _expect_refusal(lambda: verify_community_receipt_integrity(forged_7), "forged_exact_on_nonexhaustive_triage")

    # Survivable heuristic-only witness (max_exact_actions=2 on canonical 4-organ triage)
    res_4_wit = schedule_budgeted_multistage_repairs_exact(
        build_canonical_multistage_crisis_triage(), budget_per_tick=1, max_exact_actions=2
    )
    v_4_wit = verify_community_receipt_integrity(json.loads(json.dumps(res_4_wit)))
    theia_check(
        v_4_wit["valid"]
        and res_4_wit["optimal_ponr_leverage"]["all_organs_survived"] is True
        and res_4_wit["certificate_status"] == "bounded_incomplete"
        and res_4_wit["exhaustive_schedule_search"] is False
        and res_4_wit["optimization_status"] == "heuristic_feasible_survival_witness"
        and res_4_wit["survival_feasibility_status"] == "feasible_witness_found",
        "ASTRA-F1-4WIT",
        f"4-organ heuristic witness mismatch: {res_4_wit['optimization_status']}",
    )

    # Proven-infeasible exact exhaustive instance (two unrescuable already-collapsed organs)
    infeas_2 = [
        ThreatenedOrganSpec("dead_a", "core", Fraction(1, 20), Fraction(2, 1), repair_cost=1),
        ThreatenedOrganSpec("dead_b", "core", Fraction(1, 20), Fraction(2, 1), repair_cost=1),
    ]
    res_infeas = schedule_budgeted_multistage_repairs_exact(infeas_2, budget_per_tick=1, horizon_ticks=6)
    theia_check(
        verify_community_receipt_integrity(json.loads(json.dumps(res_infeas)))["valid"]
        and res_infeas["certificate_status"] == "exact"
        and res_infeas["exhaustive_schedule_search"] is True
        and res_infeas["optimization_status"] == "exact_infeasible_best_effort_optimal"
        and res_infeas["survival_feasibility_status"] == "infeasible_proven_exhaustive",
        "ASTRA-F1-INFEAS",
        f"Proven infeasible mismatch: {res_infeas['optimization_status']}",
    )

    # 7. Astra Finding 2: Outer-payload drift on decision-bearing fields MUST fail closed with TheiaRefusal!
    # (g) Reversing optimal_ponr_leverage_order
    bad_order = json.loads(json.dumps(res_7_exact))
    bad_order["optimal_ponr_leverage_order"] = list(reversed(bad_order["optimal_ponr_leverage_order"]))
    _expect_refusal(lambda: verify_community_receipt_integrity(bad_order), "triage_reversed_optimal_order")

    # (h) Mutating outer scope_completeness
    bad_scope = json.loads(json.dumps(res_7_exact))
    bad_scope["scope_completeness"]["budget_per_tick"] = 99
    _expect_refusal(lambda: verify_community_receipt_integrity(bad_scope), "triage_mutated_scope_completeness")

    # (i) Clearing outer incompleteness_reasons on bounded_incomplete triage
    bad_reasons = json.loads(json.dumps(res_7_heur))
    bad_reasons["incompleteness_reasons"] = []
    _expect_refusal(lambda: verify_community_receipt_integrity(bad_reasons), "triage_cleared_incompleteness_reasons")

    # (j) Mutating outer min_organ_final_z
    bad_minz = json.loads(json.dumps(res_7_exact))
    bad_minz["optimal_ponr_leverage"]["min_organ_final_z"] = 0.999999
    _expect_refusal(lambda: verify_community_receipt_integrity(bad_minz), "triage_mutated_min_organ_final_z")

    # (k) Mutating outer executed_timeline
    bad_tl = json.loads(json.dumps(res_7_exact))
    bad_tl["optimal_ponr_leverage"]["executed_timeline"] = []
    _expect_refusal(lambda: verify_community_receipt_integrity(bad_tl), "triage_mutated_executed_timeline")

    # (l) Mutating outer organ_ponr_diagnostics
    bad_ponr = json.loads(json.dumps(res_7_exact))
    bad_ponr["organ_ponr_diagnostics"][0]["ticks_to_ponr"] = 99
    _expect_refusal(lambda: verify_community_receipt_integrity(bad_ponr), "triage_mutated_organ_ponr_diagnostics")

    # (m) Mutating Studio spoke plain_english regime
    bad_spk = json.loads(json.dumps(spk_obs))
    bad_spk["plain_english"]["regime"] = "FORGED_HEALTHY"
    _expect_refusal(lambda: verify_community_receipt_integrity(bad_spk), "spoke_mutated_plain_english_regime")

    # 8. Whole-spoke "exact" audit on solve_minimum_mass_credit_thaw_exact (>16-node SCC -> bounded_incomplete)
    big_cycle = [(f"n{i}", f"n{(i + 1) % 18}") for i in range(18)]
    thaw_big = solve_minimum_mass_credit_thaw_exact(big_cycle)
    theia_check(
        thaw_big["dag_verified"] is True
        and thaw_big["exhaustive_fvs_search"] is False
        and thaw_big["certificate_status"] == "bounded_incomplete"
        and thaw_big["fvs_optimality_status"] == "heuristic_minimal_fvs_witness"
        and len(thaw_big["incompleteness_reasons"]) >= 1,
        "AUDIT-FVS-18",
        f"18-node SCC should be bounded_incomplete: {thaw_big}",
    )

    return {"receipts_verified": 12, "tamper_refusals_verified": 14, "brute_force_5040_verified": True}


def run_checks() -> dict[str, Any]:
    t0 = time.perf_counter()
    hyg = _check_hygiene_and_airgap()
    scen = _check_scenarios_and_lenses()
    rep = _check_repair_deliberation_and_adapters()
    spk = _check_spoke_plugin_routes_drawers_and_demos()
    byo = _check_byo_ingest_examples_cli_and_assets()
    rcpt = _check_composition_receipt_integrity()
    dt = round(time.perf_counter() - t0, 3)
    return {
        "status": "PASS",
        "package": "theia-communities",
        "seconds": dt,
        "hygiene": hyg,
        "scenarios": scen,
        "repair_and_adapters": rep,
        "spoke_and_demos": spk,
        "byo_and_presentation": byo,
        "composition_receipt_integrity": rcpt,
    }


def main() -> int:
    res = run_checks()
    print(json.dumps(res, indent=2, sort_keys=True))
    return 0 if res["status"] == "PASS" else 1


if __name__ == "__main__":
    raise SystemExit(main())
