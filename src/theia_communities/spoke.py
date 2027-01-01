"""theia_communities.spoke -- Dynamic `TheiaSpoke` Plugin Entrypoint, Routes & Warm-Tungsten Visual Studio Drawer."""
from __future__ import annotations

from pathlib import Path
from typing import Any, Mapping, Sequence

from theia_dynamics.core.schema import TheiaRefusal, theia_check
from theia_dynamics.core.spokes import (
    SpokeDemoSpec,
    SpokeDrawerSpec,
    SpokeManifest,
    SpokeRoute,
    TheiaSpoke,
)

from .adapters.fixtures import ADAPTER_REGISTRY, verify_adapter_mini_fixtures
from .demos import (
    COMMUNITIES_DEMOS,
    COMMUNITIES_GUIDES,
    COMMUNITIES_PRESETS,
    run_demo_assimilation_cliff_and_fork,
    run_demo_scar_ratchet_vs_sunset,
    run_demo_sybil_block_and_fvs_thaw,
)
from .ingest import (
    PLAIN_ENGLISH_SCENARIOS,
    list_example_datasets,
    load_example_dataset_text,
    scan_community_text,
    summarize_observatory_plain_english,
)
from .migration_and_repair import (
    ALL_SCENARIO_IDS,
    BENIGN_ADVERSARY_IDS,
    RUPTURE_SCENARIO_IDS,
    SCENARIO_METADATA,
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
from .observatory import (
    ALL_LENSES,
    FROZEN_DEFAULT_THRESHOLDS,
    FROZEN_MICRO_SPIRAL_THRESHOLDS,
    TELEMETRY_OBSERVATORY_VERSION,
    _sha256_canonical_json,
    audit_micro_deliberation_airgap,
    audit_observatory_ast_airgap,
    build_community_receipt_envelope,
    build_synthetic_micro_deliberation_suite,
    compute_decision_projection,
    evaluate_micro_deliberation_stream,
    evaluate_telemetry_stream,
    simulate_deliberative_bridge_cooling,
    solve_minimum_mass_credit_thaw_exact,
    verify_community_receipt_integrity,
)
from .schema import (
    TELEMETRY_SCHEMA_VERSION,
    ObservatoryReleaseReceipt,
    build_observatory_release_receipt,
    parse_telemetry_stream_strict,
)

_PKG_DIR = Path(__file__).resolve().parent


def compute_release_receipt() -> ObservatoryReleaseReceipt:
    """Compute the clean v1 standalone SHA-256 lock receipt over consolidated engine files & thresholds."""
    return build_observatory_release_receipt(
        observatory_file=_PKG_DIR / "observatory.py",
        migration_and_repair_file=_PKG_DIR / "migration_and_repair.py",
        default_thresholds=FROZEN_DEFAULT_THRESHOLDS,
        micro_thresholds=FROZEN_MICRO_SPIRAL_THRESHOLDS,
        package_version="0.1.6",
    )


def _attach_spoke_composition_receipt(
    payload: dict[str, Any],
    *,
    payload_kind: str,
    upstream_obj: dict[str, Any],
    action_label: str,
) -> dict[str, Any]:
    up_rcpt = upstream_obj["composition_receipt"]
    spoke_prov = _sha256_canonical_json({
        "spoke_id": "communities",
        "action": action_label,
        "upstream_provenance_digest": up_rcpt["provenance_digest"],
        "upstream_receipt_sha256": up_rcpt["receipt_sha256"],
    })
    payload["certificate_status"] = up_rcpt["certificate_status"]
    payload["scope_completeness"] = up_rcpt["scope_completeness"]
    payload["incompleteness_reasons"] = up_rcpt["incompleteness_reasons"]
    spoke_rcpt = build_community_receipt_envelope(
        payload_kind=payload_kind,
        certificate_status=up_rcpt["certificate_status"],
        scope_completeness=up_rcpt["scope_completeness"],
        incompleteness_reasons=up_rcpt["incompleteness_reasons"],
        verdict_summary=up_rcpt["verdict_summary"],
        provenance_digest=spoke_prov,
        upstream_receipt_sha256=up_rcpt["receipt_sha256"],
        decision_projection=compute_decision_projection(payload_kind, payload),
    )
    payload["provenance_digest"] = spoke_rcpt["provenance_digest"]
    payload["receipt_sha256"] = spoke_rcpt["receipt_sha256"]
    payload["composition_receipt"] = spoke_rcpt
    return payload


def _handle_observatory(payload: dict[str, Any]) -> dict[str, Any]:
    action = str(payload.get("action", "scan_scenario")).strip().lower()
    if action == "catalog":
        return {
            "status": "OK",
            "schema_version": TELEMETRY_SCHEMA_VERSION,
            "observatory_version": TELEMETRY_OBSERVATORY_VERSION,
            "lenses": list(ALL_LENSES),
            "rupture_scenarios": list(RUPTURE_SCENARIO_IDS),
            "benign_scenarios": list(BENIGN_ADVERSARY_IDS),
            "adapters": list(ADAPTER_REGISTRY),
            "scenario_metadata": dict(SCENARIO_METADATA),
            "plain_english_scenarios": dict(PLAIN_ENGLISH_SCENARIOS),
            "examples": list_example_datasets(),
        }
    if action == "list_examples":
        return {"status": "OK", "action": action, "examples": list_example_datasets()}
    if action == "scan_example":
        ex_id = str(payload.get("example_id", "post_crisis_rule_calcification")).strip()
        fname, text = load_example_dataset_text(ex_id)
        out = scan_community_text(
            text,
            filename=fname,
            anonymize=bool(payload.get("anonymize", False)),
        )
        out["action"] = action
        out["example_id"] = ex_id
        return _attach_spoke_composition_receipt(out, payload_kind="spoke_observatory", upstream_obj=out["observatory"], action_label=action)
    if action == "scan_upload":
        raw_text = payload.get("text", "")
        fname = str(payload.get("filename", "upload.csv"))
        fmt = str(payload.get("format", "auto"))
        out = scan_community_text(
            raw_text,
            filename=fname,
            fmt=fmt,
            anonymize=bool(payload.get("anonymize", False)),
        )
        out["action"] = action
        return _attach_spoke_composition_receipt(out, payload_kind="spoke_observatory", upstream_obj=out["observatory"], action_label=action)
    if action == "scan_jsonl":
        jsonl_text = payload.get("jsonl", "")
        theia_check(isinstance(jsonl_text, str) and bool(jsonl_text.strip()), "COMM-JSONL", "non-empty jsonl required")
        header, events = parse_telemetry_stream_strict(jsonl_text)
        res = evaluate_telemetry_stream(header, events)
        out = {
            "status": "OK",
            "action": action,
            "plain_english": summarize_observatory_plain_english(res),
            "observatory": res,
        }
        return _attach_spoke_composition_receipt(out, payload_kind="spoke_observatory", upstream_obj=res, action_label=action)
    if action == "counterfactual":
        sid = str(payload.get("scenario_id", "post_crisis_bureaucracy_scar"))
        theia_check(sid in ALL_SCENARIO_IDS, "COMM-SCENARIO", f"unknown scenario_id {sid!r}")
        cf = run_community_repair_counterfactual(sid)
        out = {
            "status": "OK",
            "action": action,
            "scenario_label": PLAIN_ENGLISH_SCENARIOS.get(sid, {}).get("label", sid),
            "plain_english": summarize_observatory_plain_english(cf["unrepaired_observatory"]),
            "result": cf,
        }
        return _attach_spoke_composition_receipt(out, payload_kind="spoke_repair", upstream_obj=cf, action_label=action)
    sid = str(payload.get("scenario_id", "unmentored_onboarding_overload"))
    theia_check(sid in ALL_SCENARIO_IDS, "COMM-SCENARIO", f"unknown scenario_id {sid!r}")
    res = simulate_and_scan_community_scenario(sid)
    out = {
        "status": "OK",
        "action": "scan_scenario",
        "scenario_label": PLAIN_ENGLISH_SCENARIOS.get(sid, {}).get("label", sid),
        "plain_english": summarize_observatory_plain_english(res["observatory"]),
        "result": res,
    }
    return _attach_spoke_composition_receipt(out, payload_kind="spoke_observatory", upstream_obj=res, action_label="scan_scenario")


def _handle_repair(payload: dict[str, Any]) -> dict[str, Any]:
    mode = str(payload.get("mode", "triage")).strip().lower()
    if mode == "triage":
        specs = build_canonical_multistage_crisis_triage()
        budget_per_tick = int(payload.get("budget_per_tick", 1))
        triage_res = schedule_budgeted_multistage_repairs_exact(specs, budget_per_tick=budget_per_tick)
        return _attach_spoke_composition_receipt(
            {"status": "OK", "mode": mode, "result": triage_res},
            payload_kind="spoke_repair",
            upstream_obj=triage_res,
            action_label=f"repair:{mode}",
        )
    if mode == "braess":
        return {"status": "OK", "mode": mode, "result": simulate_organizational_braess_paradox()}
    if mode == "polycentric":
        return {"status": "OK", "mode": mode, "result": compute_polycentric_nested_federation_scaling()}
    if mode == "subsidy_vs_coproduction":
        return {"status": "OK", "mode": mode, "result": simulate_polycentric_subsidy_vs_coproduction()}
    if mode == "knowledge_commons":
        return {"status": "OK", "mode": mode, "result": simulate_knowledge_commons_goodhart_vs_mentorship()}
    if mode == "supply_credit":
        return {"status": "OK", "mode": mode, "result": simulate_supply_credit_3way_match_and_rework()}
    if mode == "fvs_thaw":
        edges = payload.get("directed_edges") or [
            ("hub", "m1"), ("m1", "m2"), ("m2", "hub"),
            ("hub", "m3"), ("m3", "m4"), ("m4", "hub"),
        ]
        edge_pairs = [(str(u), str(v)) for u, v in edges]
        return {"status": "OK", "mode": mode, "result": solve_minimum_mass_credit_thaw_exact(edge_pairs)}
    raise TheiaRefusal(f"[COMM-REPAIR-MODE] unsupported repair mode {mode!r}")


def _handle_deliberation(payload: dict[str, Any]) -> dict[str, Any]:
    action = str(payload.get("action", "bridge_cooling")).strip().lower()
    if action == "scan_jsonl":
        jsonl_text = payload.get("jsonl", "")
        theia_check(isinstance(jsonl_text, str) and bool(jsonl_text.strip()), "COMM-DELIB-JSONL", "non-empty jsonl required")
        return {"status": "OK", "action": action, "result": evaluate_micro_deliberation_stream(jsonl_text)}
    if action == "suite":
        suite = build_synthetic_micro_deliberation_suite()
        scored = {k: evaluate_micro_deliberation_stream(v[0], v[1]) for k, v in suite.items()}
        return {"status": "OK", "action": action, "cases": scored}
    return {"status": "OK", "action": "bridge_cooling", "result": simulate_deliberative_bridge_cooling()}


def _handle_receipt(_payload: dict[str, Any]) -> dict[str, Any]:
    receipt = compute_release_receipt()
    obs_ag = audit_observatory_ast_airgap()
    mic_ag = audit_micro_deliberation_airgap()
    both_clean = bool(obs_ag.get("airgap_clean")) and bool(mic_ag.get("airgap_clean"))
    reasons = [] if both_clean else ["airgap_audit_failed"]
    prov = _sha256_canonical_json({
        "release_receipt": receipt.to_dict(),
        "scenarios": list(ALL_SCENARIO_IDS),
        "adapters": list(ADAPTER_REGISTRY),
    })
    rec_scope = {
        "airgap_verified": both_clean,
        "n_scenarios": len(ALL_SCENARIO_IDS),
        "n_adapters": len(ADAPTER_REGISTRY),
    }
    rec_status = "exact" if both_clean else "bounded_incomplete"
    rec_out: dict[str, Any] = {
        "status": "OK",
        "receipt": receipt.to_dict(),
        "observatory_airgap": obs_ag,
        "micro_airgap": mic_ag,
        "scenarios": list(ALL_SCENARIO_IDS),
        "adapters": list(ADAPTER_REGISTRY),
        "certificate_status": rec_status,
        "scope_completeness": rec_scope,
        "incompleteness_reasons": reasons,
    }
    comp_rcpt = build_community_receipt_envelope(
        payload_kind="spoke_receipt",
        certificate_status=rec_status,
        scope_completeness=rec_scope,
        incompleteness_reasons=reasons,
        verdict_summary={
            "observatory_airgap_clean": bool(obs_ag.get("airgap_clean")),
            "micro_airgap_clean": bool(mic_ag.get("airgap_clean")),
        },
        provenance_digest=prov,
        decision_projection=compute_decision_projection("spoke_receipt", rec_out),
    )
    rec_out["provenance_digest"] = comp_rcpt["provenance_digest"]
    rec_out["receipt_sha256"] = comp_rcpt["receipt_sha256"]
    rec_out["composition_receipt"] = comp_rcpt
    return rec_out


_DRAWER_CSS = """
.comm-drawer { font-family: inherit; color: #f3e9d2; padding: 10px 12px; }
.comm-drawer h3 { margin: 0 0 4px; font-size: 14px; color: #f7c873; letter-spacing: 0.02em; }
.comm-sub { margin: 0 0 10px; font-size: 12px; color: #cfc0a4; line-height: 1.45; }
.comm-section { background: #1e1914; border: 1px solid #3f3326; border-radius: 7px; padding: 9px 10px; margin-bottom: 9px; }
.comm-section-title { font-size: 11px; text-transform: uppercase; letter-spacing: 0.06em; color: #e2ad52; margin-bottom: 6px; font-weight: 600; }
.comm-row { display: flex; gap: 6px; flex-wrap: wrap; align-items: center; }
.comm-select, .comm-btn { background: #29221b; color: #f3e9d2; border: 1px solid #5c4b36; border-radius: 5px; padding: 5px 9px; font-size: 12px; }
.comm-btn { cursor: pointer; transition: background 0.15s, border-color 0.15s; }
.comm-btn:hover { background: #3b3024; border-color: #f0b354; }
.comm-btn-accent { background: #3d2c14; border-color: #d99738; color: #ffe3ae; font-weight: 600; }
.comm-btn-accent:hover { background: #4f391a; border-color: #f7c873; }
.comm-drop { border: 1.5px dashed #6b563c; border-radius: 6px; padding: 10px; text-align: center; background: #17130f; color: #d6c8ad; font-size: 12px; cursor: pointer; margin-bottom: 7px; }
.comm-drop.dragover { border-color: #f7c873; background: #261e14; color: #fff0cf; }
.comm-card { background: #17130f; border: 1px solid #443627; border-radius: 7px; padding: 11px 12px; }
.comm-card-head { display: flex; justify-content: space-between; align-items: center; gap: 8px; flex-wrap: wrap; margin-bottom: 6px; }
.comm-card-title { font-size: 14px; font-weight: 700; color: #f8e5bf; }
.comm-pill { display: inline-block; padding: 2px 8px; border-radius: 999px; font-size: 10px; font-weight: 700; letter-spacing: 0.05em; text-transform: uppercase; }
.comm-pill-ok { background: #183626; color: #7ee0a8; border: 1px solid #2d6a49; }
.comm-pill-warn { background: #442710; color: #ffbe6b; border: 1px solid #9e5c1f; }
.comm-pill-info { background: #252b34; color: #9ec5f8; border: 1px solid #42566e; }
.comm-metrics { display: grid; grid-template-columns: repeat(auto-fit, minmax(115px, 1fr)); gap: 6px; margin: 8px 0; }
.comm-metric { background: #211b15; border: 1px solid #3a2e22; border-radius: 5px; padding: 6px 8px; }
.comm-metric-lbl { font-size: 10px; color: #a9987d; text-transform: uppercase; letter-spacing: 0.04em; }
.comm-metric-val { font-size: 14px; font-weight: 700; color: #f6dcb0; margin-top: 2px; }
.comm-repair-box { background: #1e281d; border-left: 3px solid #69c98e; border-radius: 4px; padding: 7px 9px; margin: 8px 0; font-size: 12px; color: #dcf2e2; line-height: 1.45; }
.comm-signal-list { display: flex; flex-direction: column; gap: 5px; margin: 8px 0; }
.comm-signal { background: #261d14; border-left: 3px solid #eb9c3d; border-radius: 4px; padding: 6px 8px; font-size: 11.5px; color: #eadbc2; }
.comm-svg-wrap { background: #120f0c; border: 1px solid #34291e; border-radius: 6px; padding: 8px; margin: 8px 0; }
.comm-svg-cap { font-size: 11px; color: #bda98a; margin-bottom: 5px; }
.comm-table { width: 100%; border-collapse: collapse; font-size: 11.5px; margin: 6px 0; }
.comm-table th, .comm-table td { text-align: left; padding: 4px 6px; border-bottom: 1px solid #33291f; }
.comm-table th { color: #e2ad52; font-weight: 600; }
.comm-details { margin-top: 8px; font-size: 11px; }
.comm-details summary { cursor: pointer; color: #c7b28f; user-select: none; }
.comm-details pre { background: #100d0a; border: 1px solid #30261c; border-radius: 5px; padding: 7px; max-height: 220px; overflow: auto; white-space: pre-wrap; color: #d8cab0; margin-top: 5px; }
""".strip()

_DRAWER_HTML = """
<div class="comm-drawer" id="theia-comm-drawer">
  <h3>Communities &amp; Institutions — Early-Warning Observatory</h3>
  <p class="comm-sub">Spot hidden burnout, post-crisis rule calcification, onboarding cliffs, and clone capture strictly from interaction timing and graph structure — <strong>zero message text or sentiment is ever read</strong>.</p>

  <div class="comm-section">
    <div class="comm-section-title">1. Bring Your Own Community Log (CSV or JSONL)</div>
    <div class="comm-drop" id="comm-dropzone" onclick="document.getElementById('comm-file-input').click()">
      Drop a <code>.csv</code> or <code>.jsonl</code> interaction log here (<code>timestamp, actor_id, event_type, target_id, ...</code>) or click to browse.<br>
      <span style="font-size:11px;color:#a8967a;">Any text/body/sentiment columns are automatically discarded before scanning.</span>
    </div>
    <input type="file" id="comm-file-input" accept=".csv,.jsonl,.ndjson,.txt" style="display:none" onchange="window._theiaCommFileSelected(this)">
    <div class="comm-row">
      <span style="font-size:11px;color:#bcae94;">Or try a bundled sample:</span>
      <button class="comm-btn comm-btn-accent" type="button" onclick="window._theiaCommSample('post_crisis_rule_calcification')">Try Sample: Rule Calcification (CSV)</button>
      <button class="comm-btn" type="button" onclick="window._theiaCommSample('onboarding_overload_stream')">Onboarding Overload (JSONL)</button>
      <button class="comm-btn" type="button" onclick="window._theiaCommSample('healthy_mentored_project')">Healthy Project (CSV)</button>
    </div>
  </div>

  <div class="comm-section">
    <div class="comm-section-title">2. Compare Failure Modes &amp; Pre-Cliff Repairs</div>
    <div class="comm-row">
      <select class="comm-select" id="comm-scenario-select">
        <option value="post_crisis_bureaucracy_scar">Post-Crisis Rule Calcification</option>
        <option value="hypergrowth_onboarding_cliff">Onboarding Overload Cliff</option>
        <option value="coordinated_clone_capture">Coordinated Clone Capture</option>
        <option value="reciprocal_trust_freeze">Intact-Capacity Trust Freeze</option>
        <option value="silent_connector_departure">Silent Bridge Exit</option>
        <option value="unmentored_onboarding_overload">Hidden Maintainer Burnout</option>
        <option value="b8_clean_post_incident_unwind">Clean Post-Incident Sunset (Healthy Control)</option>
        <option value="b9_mentored_steady_growth">Mentored Steady Growth (Healthy Control)</option>
        <option value="b10_authentic_broad_consensus">Authentic Broad Consensus (Healthy Control)</option>
      </select>
      <button class="comm-btn comm-btn-accent" type="button" onclick="window._theiaCommRun('scan_scenario')">Scan Early Warnings</button>
      <button class="comm-btn" type="button" onclick="window._theiaCommRun('counterfactual')">Pre-Cliff vs. Post-Cliff Repair</button>
      <button class="comm-btn" type="button" onclick="window._theiaCommRepair('triage')">Crisis Triage Order</button>
      <button class="comm-btn" type="button" onclick="window._theiaCommDelib()">Bridge Cooling</button>
      <button class="comm-btn" type="button" onclick="window._theiaCommReceipt()">Privacy &amp; SHA-256 Lock</button>
    </div>
  </div>

  <div id="comm-drawer-out">
    <div class="comm-card">
      <div class="comm-card-head">
        <span class="comm-card-title">Ready to Scan</span>
        <span class="comm-pill comm-pill-ok">Zero-Text Veil Active</span>
      </div>
      <p class="comm-sub" style="margin:0;">Click <strong>Try Sample: Rule Calcification (CSV)</strong> or <strong>Pre-Cliff vs. Post-Cliff Repair</strong> above to see how structural warnings fire while headline dashboards still look green.</p>
    </div>
  </div>
</div>
""".strip()

_DRAWER_JS = """
(function() {
  function esc(s) {
    return String(s == null ? '' : s).replace(/[&<>"]/g, function(ch) {
      return {'&':'&amp;','<':'&lt;','>':'&gt;','"':'&quot;'}[ch];
    });
  }

  function renderReceipt(obj, label) {
    if (window.THEIA_STUDIO && typeof window.THEIA_STUDIO.renderReceiptDetails === 'function') {
      return window.THEIA_STUDIO.renderReceiptDetails(obj, label || 'Technical Details & JSON Receipt');
    }
    return '<details class="comm-details"><summary>' + esc(label || 'Technical Details & JSON Receipt') + '</summary><pre>' + esc(JSON.stringify(obj, null, 2).slice(0, 12000)) + '</pre></details>';
  }

  function buildTimelineSvg(obs, tRupture) {
    const ts = (obs && obs.window_timestamps) ? obs.window_timestamps : [];
    const green = (obs && obs.surface_green_ratio_series) ? obs.surface_green_ratio_series : [];
    const lensMap = (obs && obs.micro_lens_series) ? obs.micro_lens_series : {};
    if (!ts.length) return '';
    const W = 440, H = 132, padL = 34, padR = 14, padT = 18, padB = 22;
    const plotW = W - padL - padR, plotH = H - padT - padB;
    const tMin = ts[0], tMax = Math.max(ts[ts.length - 1], tMin + 1);
    const xOf = function(t) { return padL + ((t - tMin) / (tMax - tMin)) * plotW; };
    const yOf = function(v) { return padT + (1.0 - Math.max(0, Math.min(1, v))) * plotH; };

    const greenPts = ts.map(function(t, i) { return xOf(t).toFixed(1) + ',' + yOf(green[i] != null ? green[i] : 1).toFixed(1); }).join(' ');

    // Compute normalized peak behavioral signal curve across all lenses per window
    const lensKeys = Object.keys(lensMap);
    const strainVals = ts.map(function(_, i) {
      let mx = 0;
      for (let k = 0; k < lensKeys.length; k++) {
        const arr = lensMap[lensKeys[k]];
        if (arr && arr[i] != null && isFinite(arr[i])) {
          mx = Math.max(mx, Math.abs(Number(arr[i])));
        }
      }
      return Math.min(1.0, mx / 3.0);
    });
    const strainPts = ts.map(function(t, i) { return xOf(t).toFixed(1) + ',' + yOf(strainVals[i]).toFixed(1); }).join(' ');

    const firstAlert = obs.first_alert_ts;
    let leadRect = '';
    if (firstAlert != null) {
      const xA = xOf(firstAlert);
      const xEnd = (tRupture != null && tRupture > firstAlert) ? xOf(Math.min(tRupture, tMax)) : (padL + plotW);
      leadRect += '<rect x="' + xA.toFixed(1) + '" y="' + padT + '" width="' + Math.max(4, xEnd - xA).toFixed(1) + '" height="' + plotH + '" fill="#e89a3c" fill-opacity="0.16" />';
      leadRect += '<line x1="' + xA.toFixed(1) + '" y1="' + padT + '" x2="' + xA.toFixed(1) + '" y2="' + (padT + plotH) + '" stroke="#ffbe6b" stroke-width="1.5" stroke-dasharray="3,2" />';
      leadRect += '<text x="' + Math.min(W - 88, xA + 4).toFixed(1) + '" y="' + (padT + 11) + '" fill="#ffcf8a" font-size="9" font-weight="600">Early Warning (t=' + firstAlert + ')</text>';
    }
    if (tRupture != null && tRupture >= tMin && tRupture <= tMax) {
      const xR = xOf(tRupture);
      leadRect += '<line x1="' + xR.toFixed(1) + '" y1="' + padT + '" x2="' + xR.toFixed(1) + '" y2="' + (padT + plotH) + '" stroke="#e85d5d" stroke-width="1.5" />';
      leadRect += '<text x="' + Math.max(padL + 2, xR - 58).toFixed(1) + '" y="' + (padT + plotH - 4) + '" fill="#ff9494" font-size="9">Rupture (t=' + tRupture + ')</text>';
    }

    return '<div class="comm-svg-wrap">'
      + '<div class="comm-svg-cap"><strong>Surface KPIs (Green)</strong> vs. <strong>Behavioral Early-Warning Signal (Amber)</strong></div>'
      + '<svg viewBox="0 0 ' + W + ' ' + H + '" style="width:100%;height:auto;display:block;">'
      + '<line x1="' + padL + '" y1="' + padT + '" x2="' + padL + '" y2="' + (padT + plotH) + '" stroke="#473a2c" stroke-width="1"/>'
      + '<line x1="' + padL + '" y1="' + (padT + plotH) + '" x2="' + (W - padR) + '" y2="' + (padT + plotH) + '" stroke="#473a2c" stroke-width="1"/>'
      + leadRect
      + '<polyline fill="none" stroke="#69c98e" stroke-width="2" points="' + greenPts + '"/>'
      + '<polyline fill="none" stroke="#f0a846" stroke-width="2" points="' + strainPts + '"/>'
      + '<text x="4" y="' + (padT + 8) + '" fill="#9d8d75" font-size="9">100%</text>'
      + '<text x="12" y="' + (padT + plotH) + '" fill="#9d8d75" font-size="9">0%</text>'
      + '<text x="' + padL + '" y="' + (H - 5) + '" fill="#9d8d75" font-size="9">t=' + tMin + '</text>'
      + '<text x="' + (W - 44) + '" y="' + (H - 5) + '" fill="#9d8d75" font-size="9">t=' + tMax + '</text>'
      + '</svg></div>';
  }

  function buildCounterfactualSvg(cf) {
    const uArr = cf.unrepaired_y_series || [];
    const preArr = cf.pre_cliff_y_series || [];
    const postArr = cf.post_cliff_y_series || [];
    const n = Math.max(uArr.length, preArr.length, postArr.length);
    if (n < 2) return '';
    const W = 440, H = 148, padL = 34, padR = 14, padT = 18, padB = 24;
    const plotW = W - padL - padR, plotH = H - padT - padB;
    const xOf = function(i) { return padL + (i / (n - 1)) * plotW; };
    const yOf = function(v) { return padT + (1.0 - Math.max(0, Math.min(1, Number(v)))) * plotH; };
    const mkPts = function(arr) { return arr.map(function(v, i) { return xOf(i).toFixed(1) + ',' + yOf(v).toFixed(1); }).join(' '); };

    let markers = '';
    if (cf.t_repair_pre != null && cf.t_repair_pre < n) {
      const xp = xOf(cf.t_repair_pre);
      markers += '<line x1="' + xp.toFixed(1) + '" y1="' + padT + '" x2="' + xp.toFixed(1) + '" y2="' + (padT + plotH) + '" stroke="#69c98e" stroke-dasharray="3,2" stroke-width="1.3"/>';
      markers += '<text x="' + Math.min(W - 96, xp + 3).toFixed(1) + '" y="' + (padT + 10) + '" fill="#8be5ad" font-size="9">Pre-Cliff Repair (t=' + cf.t_repair_pre + ')</text>';
    }
    if (cf.t_rupture != null && cf.t_rupture < n) {
      const xr = xOf(cf.t_rupture);
      markers += '<line x1="' + xr.toFixed(1) + '" y1="' + padT + '" x2="' + xr.toFixed(1) + '" y2="' + (padT + plotH) + '" stroke="#e85d5d" stroke-dasharray="2,2" stroke-width="1.3"/>';
      markers += '<text x="' + Math.max(padL + 2, xr - 62).toFixed(1) + '" y="' + (padT + plotH - 5) + '" fill="#ff9494" font-size="9">Cliff (t=' + cf.t_rupture + ')</text>';
    }

    return '<div class="comm-svg-wrap">'
      + '<div class="comm-svg-cap"><strong>3-Curve Repair Counterfactual:</strong> <span style="color:#69c98e;">Pre-Cliff Repair (Survives)</span> · <span style="color:#f0a846;">Post-Cliff Repair (Too Late)</span> · <span style="color:#e85d5d;">Unrepaired</span></div>'
      + '<svg viewBox="0 0 ' + W + ' ' + H + '" style="width:100%;height:auto;display:block;">'
      + '<line x1="' + padL + '" y1="' + padT + '" x2="' + padL + '" y2="' + (padT + plotH) + '" stroke="#473a2c" stroke-width="1"/>'
      + '<line x1="' + padL + '" y1="' + (padT + plotH) + '" x2="' + (W - padR) + '" y2="' + (padT + plotH) + '" stroke="#473a2c" stroke-width="1"/>'
      + markers
      + '<polyline fill="none" stroke="#e85d5d" stroke-width="1.8" stroke-dasharray="4,2" points="' + mkPts(uArr) + '"/>'
      + '<polyline fill="none" stroke="#f0a846" stroke-width="2" points="' + mkPts(postArr) + '"/>'
      + '<polyline fill="none" stroke="#69c98e" stroke-width="2.4" points="' + mkPts(preArr) + '"/>'
      + '<text x="6" y="' + (padT + 8) + '" fill="#9d8d75" font-size="9">1.0</text>'
      + '<text x="6" y="' + (padT + plotH) + '" fill="#9d8d75" font-size="9">0.0</text>'
      + '<text x="' + padL + '" y="' + (H - 5) + '" fill="#9d8d75" font-size="9">t=0</text>'
      + '<text x="' + (W - 44) + '" y="' + (H - 5) + '" fill="#9d8d75" font-size="9">t=' + (n - 1) + '</text>'
      + '</svg></div>';
  }

  function renderObservatoryCard(data) {
    const pe = data.plain_english || {};
    const res = data.result || {};
    const obs = data.observatory || res.observatory || {};
    const ing = data.ingest || null;
    const isWarn = pe.severity === 'warning';
    const pillCls = isWarn ? 'comm-pill-warn' : 'comm-pill-ok';
    const kpiPct = pe.surface_kpis_green_ratio == null ? 'n/a' : Math.round(Number(pe.surface_kpis_green_ratio) * 100) + '% Green';
    const leadVal = (res.delta_t_lead != null) ? (res.delta_t_lead + ' ticks early') : (pe.first_alert_ts != null ? ('tick ' + pe.first_alert_ts) : 'None');

    let privacyNote = '<span class="comm-pill comm-pill-ok">Zero-Text Verified</span>';
    if (ing) {
      privacyNote = '<span class="comm-pill comm-pill-ok">Zero-Text Veil (' + (ing.dropped_text_columns ? ing.dropped_text_columns.length : 0) + ' text cols dropped)</span>';
    }

    let sigHtml = '';
    const sigs = pe.triggered_signals || [];
    if (sigs.length) {
      sigHtml = '<div class="comm-signal-list">' + sigs.map(function(s) {
        return '<div class="comm-signal"><strong>' + esc(s.name) + '</strong> (first tick ' + esc(s.first_alert_ts) + ') — ' + esc(s.meaning) + '</div>';
      }).join('') + '</div>';
    }

    return '<div class="comm-card">'
      + '<div class="comm-card-head">'
      + ' <span class="comm-card-title">' + esc(pe.diagnosis_title || data.scenario_label || 'Scan Complete') + '</span>'
      + ' <span><span class="comm-pill ' + pillCls + '">' + esc(pe.status_badge || 'SCANNED') + '</span> ' + privacyNote + '</span>'
      + '</div>'
      + '<p class="comm-sub">' + esc(pe.diagnosis_summary || '') + '</p>'
      + '<div class="comm-metrics">'
      + ' <div class="comm-metric"><div class="comm-metric-lbl">Surface KPIs at Alert</div><div class="comm-metric-val">' + esc(kpiPct) + '</div></div>'
      + ' <div class="comm-metric"><div class="comm-metric-lbl">Early-Warning Lead</div><div class="comm-metric-val">' + esc(leadVal) + '</div></div>'
      + ' <div class="comm-metric"><div class="comm-metric-lbl">Events Scanned</div><div class="comm-metric-val">' + esc(pe.n_events || obs.n_events || 0) + '</div></div>'
      + ' <div class="comm-metric"><div class="comm-metric-lbl">Time Windows</div><div class="comm-metric-val">' + esc(pe.n_windows || obs.n_windows || 0) + '</div></div>'
      + '</div>'
      + buildTimelineSvg(obs, res.t_rupture)
      + sigHtml
      + '<div class="comm-repair-box"><strong>Recommended Action:</strong> ' + esc(pe.recommended_repair || '') + '</div>'
      + renderReceipt(data, 'Technical Details & JSON Receipt')
      + '</div>';
  }

  function renderCounterfactualCard(data) {
    const cf = data.result || {};
    const pe = data.plain_english || {};
    return '<div class="comm-card">'
      + '<div class="comm-card-head">'
      + ' <span class="comm-card-title">Pre-Cliff vs. Post-Cliff Repair — ' + esc(data.scenario_label || cf.scenario_id) + '</span>'
      + ' <span class="comm-pill ' + (cf.pre_cliff_survived ? 'comm-pill-ok' : 'comm-pill-warn') + '">' + (cf.pre_cliff_survived ? 'Pre-Cliff Repair Saves Community' : 'Requires Earlier Intervention') + '</span>'
      + '</div>'
      + '<div class="comm-metrics">'
      + ' <div class="comm-metric"><div class="comm-metric-lbl">Warning Lead</div><div class="comm-metric-val">' + esc(cf.delta_t_lead) + ' ticks</div></div>'
      + ' <div class="comm-metric"><div class="comm-metric-lbl">Pre-Cliff Health</div><div class="comm-metric-val" style="color:#7ee0a8;">' + Number(cf.pre_cliff_repair_final_y || 0).toFixed(2) + '</div></div>'
      + ' <div class="comm-metric"><div class="comm-metric-lbl">Post-Cliff Health</div><div class="comm-metric-val" style="color:#ffbe6b;">' + Number(cf.post_cliff_repair_final_y || 0).toFixed(2) + '</div></div>'
      + ' <div class="comm-metric"><div class="comm-metric-lbl">Unrepaired Health</div><div class="comm-metric-val" style="color:#ff9494;">' + Number(cf.unrepaired_final_y || 0).toFixed(2) + '</div></div>'
      + '</div>'
      + buildCounterfactualSvg(cf)
      + '<div class="comm-repair-box"><strong>Why Timing Matters:</strong> Acting at tick ' + esc(cf.t_repair_pre) + ' (on the structural warning) restores stable health; applying the exact same fix after collapse (tick ' + esc(cf.t_repair_post) + ') arrives too late. ' + esc(pe.recommended_repair || '') + '</div>'
      + renderReceipt(data, 'Counterfactual Data & JSON Receipt')
      + '</div>';
  }

  function renderTriageCard(data) {
    const r = data.result || {};
    const opt = r.optimal_ponr_leverage || {};
    const naive = r.naive_loudest_greedy || {};
    const rows = (r.organ_ponr_diagnostics || []).map(function(o) {
      return '<tr><td>' + esc(o.organ_id || o.name) + '</td><td>' + esc(o.ticks_to_ponr) + ' ticks</td><td>' + esc(o.root_action_id || o.root_cause || '-') + '</td></tr>';
    }).join('');
    return '<div class="comm-card">'
      + '<div class="comm-card-head">'
      + ' <span class="comm-card-title">Multi-Subsystem Crisis Triage (Time-to-Cliff Priority)</span>'
      + ' <span class="comm-pill comm-pill-ok">Shortest Runway First Wins</span>'
      + '</div>'
      + '<p class="comm-sub">When repair bandwidth is scarce, fixing the subsystem closest to its point of no return saves every threatened group — while chasing the loudest symptom lets quiet cliffs collapse.</p>'
      + '<div class="comm-metrics">'
      + ' <div class="comm-metric"><div class="comm-metric-lbl">Optimal Survival</div><div class="comm-metric-val" style="color:#7ee0a8;">' + esc(opt.n_survived) + ' / ' + esc(r.n_threatened_organs) + '</div></div>'
      + ' <div class="comm-metric"><div class="comm-metric-lbl">Loudest-First Survival</div><div class="comm-metric-val" style="color:#ffbe6b;">' + esc(naive.n_survived) + ' / ' + esc(r.n_threatened_organs) + '</div></div>'
      + ' <div class="comm-metric"><div class="comm-metric-lbl">Shared Root Fixes</div><div class="comm-metric-val">' + esc(r.n_deduplicated_root_actions) + '</div></div>'
      + '</div>'
      + (rows ? '<table class="comm-table"><thead><tr><th>Subsystem</th><th>Time to Cliff</th><th>Root Action</th></tr></thead><tbody>' + rows + '</tbody></table>' : '')
      + renderReceipt(data, 'Triage Schedule & JSON Receipt')
      + '</div>';
  }

  function renderDelibCard(data) {
    const r = data.result || {};
    const arms = r.arms || {};
    const armKeys = Object.keys(arms);
    const cards = armKeys.map(function(k) {
      const a = arms[k] || {};
      return '<div class="comm-metric"><div class="comm-metric-lbl">' + esc(k.replace(/_/g, ' ')) + '</div><div class="comm-metric-val">' + esc(a.final_escalated != null ? (a.final_escalated ? 'Escalated' : 'Cooled') : (a.peak_ping_pong != null ? Number(a.peak_ping_pong).toFixed(2) : 'OK')) + '</div></div>';
    }).join('');
    return '<div class="comm-card">'
      + '<div class="comm-card-head">'
      + ' <span class="comm-card-title">Conversation Ping-Pong &amp; Bridge Cooling</span>'
      + ' <span class="comm-pill comm-pill-info">Zero-Text Turn Structure</span>'
      + '</div>'
      + '<p class="comm-sub">Adding a neutral third-party bridge breaks rapid two-person escalation spirals without reading a single word of the debate.</p>'
      + '<div class="comm-metrics">' + cards + '</div>'
      + renderReceipt(data, 'Bridge-Cooling Trace & JSON Receipt')
      + '</div>';
  }

  function renderReceiptCard(data) {
    const rc = data.receipt || {};
    const sha = String(rc.combined_release_sha256 || '');
    return '<div class="comm-card">'
      + '<div class="comm-card-head">'
      + ' <span class="comm-card-title">Zero-Text Privacy &amp; Cryptographic Release Lock</span>'
      + ' <span class="comm-pill comm-pill-ok">AST Air-Gap Verified</span>'
      + '</div>'
      + '<div class="comm-metrics">'
      + ' <div class="comm-metric"><div class="comm-metric-lbl">Observatory Air-Gap</div><div class="comm-metric-val" style="color:#7ee0a8;">' + (data.observatory_airgap && data.observatory_airgap.airgap_clean ? 'CLEAN' : 'CHECK') + '</div></div>'
      + ' <div class="comm-metric"><div class="comm-metric-lbl">Public Adapters</div><div class="comm-metric-val">' + esc((data.adapters || []).length) + ' verified</div></div>'
      + ' <div class="comm-metric"><div class="comm-metric-lbl">Release Lock SHA-256</div><div class="comm-metric-val" style="font-size:11px;font-family:monospace;">' + esc(sha.slice(0, 16)) + '...</div></div>'
      + '</div>'
      + renderReceipt(data, 'Full Cryptographic Release Receipt (JSON)')
      + '</div>';
  }

  async function postApi(url, body) {
    const out = document.getElementById('comm-drawer-out');
    if (!out) return null;
    out.innerHTML = '<div class="comm-card"><span class="comm-sub">Scanning interaction structure (zero text read)...</span></div>';
    try {
      let data;
      if (body && window.THEIA_STUDIO && typeof window.THEIA_STUDIO.postJson === 'function') {
        data = await window.THEIA_STUDIO.postJson(url, body);
      } else {
        const resp = await fetch(url, {
          method: body ? 'POST' : 'GET',
          headers: body ? {'Content-Type': 'application/json'} : {},
          body: body ? JSON.stringify(body) : undefined
        });
        data = await resp.json();
      }
      if (data && data.error) {
        out.innerHTML = '<div class="comm-card"><span class="comm-pill comm-pill-warn">Refused</span><p class="comm-sub" style="margin-top:6px;">' + esc(data.error) + '</p></div>';
        return data;
      }
      return data;
    } catch (err) {
      out.innerHTML = '<div class="comm-card"><span class="comm-pill comm-pill-warn">Error</span><p class="comm-sub" style="margin-top:6px;">' + esc(err) + '</p></div>';
      return null;
    }
  }

  window._theiaCommRun = async function(action) {
    const sel = document.getElementById('comm-scenario-select');
    const sid = sel ? sel.value : 'post_crisis_bureaucracy_scar';
    const data = await postApi('/api/spokes/communities/observatory', {action: action, scenario_id: sid});
    if (!data || data.error) return;
    const out = document.getElementById('comm-drawer-out');
    out.innerHTML = (action === 'counterfactual') ? renderCounterfactualCard(data) : renderObservatoryCard(data);
  };

  window._theiaCommSample = async function(exampleId) {
    const data = await postApi('/api/spokes/communities/observatory', {action: 'scan_example', example_id: exampleId});
    if (!data || data.error) return;
    document.getElementById('comm-drawer-out').innerHTML = renderObservatoryCard(data);
    if (window.THEIA_STUDIO && typeof window.THEIA_STUDIO.toast === 'function') {
      window.THEIA_STUDIO.toast('Scanned sample dataset: ' + exampleId);
    }
  };

  window._theiaCommUploadText = async function(text, filename) {
    const data = await postApi('/api/spokes/communities/observatory', {
      action: 'scan_upload',
      filename: filename || 'upload.csv',
      text: text,
      format: 'auto'
    });
    if (!data || data.error) return;
    document.getElementById('comm-drawer-out').innerHTML = renderObservatoryCard(data);
  };

  window._theiaCommFileSelected = function(inputEl) {
    const f = inputEl && inputEl.files && inputEl.files[0];
    if (!f) return;
    const reader = new FileReader();
    reader.onload = function(ev) { window._theiaCommUploadText(String(ev.target.result || ''), f.name); };
    reader.readAsText(f);
  };

  window._theiaCommRepair = async function(mode) {
    const data = await postApi('/api/spokes/communities/repair', {mode: mode});
    if (!data || data.error) return;
    document.getElementById('comm-drawer-out').innerHTML = renderTriageCard(data);
  };

  window._theiaCommDelib = async function() {
    const data = await postApi('/api/spokes/communities/deliberation', {action: 'bridge_cooling'});
    if (!data || data.error) return;
    document.getElementById('comm-drawer-out').innerHTML = renderDelibCard(data);
  };

  window._theiaCommReceipt = async function() {
    const data = await postApi('/api/spokes/communities/receipt', null);
    if (!data || data.error) return;
    document.getElementById('comm-drawer-out').innerHTML = renderReceiptCard(data);
  };

  // Wire drag-and-drop cleanly once the drawer is in DOM
  setTimeout(function() {
    const dz = document.getElementById('comm-dropzone');
    if (!dz || dz.dataset.wired) return;
    dz.dataset.wired = '1';
    dz.addEventListener('dragover', function(ev) { ev.preventDefault(); dz.classList.add('dragover'); });
    dz.addEventListener('dragleave', function() { dz.classList.remove('dragover'); });
    dz.addEventListener('drop', function(ev) {
      ev.preventDefault();
      dz.classList.remove('dragover');
      const f = ev.dataTransfer && ev.dataTransfer.files && ev.dataTransfer.files[0];
      if (!f) return;
      const reader = new FileReader();
      reader.onload = function(e) { window._theiaCommUploadText(String(e.target.result || ''), f.name); };
      reader.readAsText(f);
    });
  }, 50);
})();
""".strip()


class CommunitiesSpoke:
    """Official `TheiaSpoke` plugin for `theia-communities`."""

    def __init__(self) -> None:
        self._manifest = SpokeManifest(
            spoke_id="communities",
            package_name="theia_communities",
            repo_name="theia-communities",
            display_name="Communities & Institutions",
            audience="OSS maintainers, civic & commons stewards, organizational leaders, behavioral economists",
            summary=(
                "Zero-text early-warning observatory for open-source and organizational communities, "
                "bring-your-own CSV/JSONL log scanner, 17 zero-NLP public-dataset adapters, and pre-cliff repair scheduler."
            ),
            version="0.1.6",
        )
        self._manifest.validate()

    @property
    def manifest(self) -> SpokeManifest:
        return self._manifest

    def presets(self) -> Mapping[str, dict[str, Any]]:
        return COMMUNITIES_PRESETS

    def guides(self) -> Mapping[str, dict[str, Any]]:
        return COMMUNITIES_GUIDES

    def demos(self) -> Sequence[SpokeDemoSpec]:
        return COMMUNITIES_DEMOS

    def routes(self) -> Sequence[SpokeRoute]:
        return (
            SpokeRoute(
                path="/api/spokes/communities/observatory",
                method="POST",
                handler=_handle_observatory,
                legacy_alias="/api/communities_observatory",
                summary="Scan built-in community scenarios, bundled sample CSV/JSONL files, or user-uploaded CSV/JSONL logs.",
            ),
            SpokeRoute(
                path="/api/spokes/communities/repair",
                method="POST",
                handler=_handle_repair,
                legacy_alias="/api/communities_repair",
                summary="Run budgeted pre-cliff crisis triage, reciprocity credit thaw, Braess & polycentric simulations.",
            ),
            SpokeRoute(
                path="/api/spokes/communities/deliberation",
                method="POST",
                handler=_handle_deliberation,
                legacy_alias="/api/communities_deliberation",
                summary="Run zero-text dyadic ping-pong spiral detection and third-party bridge cooling.",
            ),
            SpokeRoute(
                path="/api/spokes/communities/receipt",
                method="GET",
                handler=_handle_receipt,
                legacy_alias="/api/communities_receipt",
                summary="Inspect clean v1 SHA-256 release lock receipt and AST air-gap verification.",
            ),
        )

    def drawers(self) -> Sequence[SpokeDrawerSpec]:
        return (
            SpokeDrawerSpec(
                drawer_id="communities_observatory",
                tab_label="Communities",
                audience_blurb="Scan CSV/JSONL logs with zero message text, inspect early-warning lead windows & compare pre-cliff repairs.",
                html_fragment=_DRAWER_HTML,
                js_fragment=_DRAWER_JS,
                css_fragment=_DRAWER_CSS,
                default_preset_id="communities_scar_ratchet_sunset",
            ),
        )

    def run_self_check(self) -> dict[str, Any]:
        obs_ag = audit_observatory_ast_airgap()
        mic_ag = audit_micro_deliberation_airgap()
        theia_check(obs_ag["airgap_clean"], "COMM-AIRGAP-OBS", f"Observatory air-gap failed: {obs_ag}")
        theia_check(mic_ag["airgap_clean"], "COMM-AIRGAP-MIC", f"Micro air-gap failed: {mic_ag}")
        receipt = compute_release_receipt()
        fx = verify_adapter_mini_fixtures()
        theia_check(bool(fx["ok"]), "COMM-ADAPTERS", "Adapter mini-fixtures failed")
        d4 = run_demo_scar_ratchet_vs_sunset()
        d5 = run_demo_assimilation_cliff_and_fork()
        d6 = run_demo_sybil_block_and_fvs_thaw()
        theia_check(d4["scar_l7_alert"] and not d4["clean_unwind_alerts"], "COMM-DEMO-D4", f"D4 failed: {d4}")
        theia_check(d5["assimilation_l8_alert"] and not d5["mentored_alerts"], "COMM-DEMO-D5", f"D5 failed: {d5}")
        theia_check(
            d6["sybil_l9_alert"]
            and not d6["authentic_consensus_alerts"]
            and d6["fvs_thaw"]["fvs_size"] == 1
            and d6["triage_optimal_all_survived"]
            and not d6["triage_naive_all_survived"],
            "COMM-DEMO-D6",
            f"D6 failed: {d6}",
        )
        return {
            "status": "PASS",
            "spoke_id": self._manifest.spoke_id,
            "version": self._manifest.version,
            "combined_release_sha256": receipt.combined_release_sha256,
            "adapters_verified": len(fx["fixtures"]),
            "demos_verified": 3,
            "airgap_clean": True,
        }


SPOKE: TheiaSpoke = CommunitiesSpoke()


def get_spoke() -> TheiaSpoke:
    """Entry-point factory registered under `[project.entry-points.\"theia.spokes\"]`."""
    return SPOKE


__all__ = ["CommunitiesSpoke", "SPOKE", "get_spoke", "compute_release_receipt"]
