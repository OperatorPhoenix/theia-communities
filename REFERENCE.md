# theia-communities: Technical Reference

This document contains the package coordinates, CLI and Python API surface, certificate status semantics, formal mathematical boundaries (`TCOM-B01..B03`), Lean 4 theorem catalog (`TheiaCommunities`), and extended verification scripts moved out of [README.md](README.md).

---

## 1. Package and Build Coordinates

| Field | Value |
| :--- | :--- |
| PyPI Distribution | `theia-communities` (`v0.1.6`) |
| Python Import | `import theia_communities as tc` |
| CLI Entry Point | `theia-communities` (`theia_communities.cli:main`) |
| THEIA Plugin Entry Point | `theia_dynamics.spokes` -> `communities = theia_communities.spoke:get_spoke` |
| GitHub Repository | `https://github.com/OperatorPhoenix/theia-communities` |
| Python Dependencies | `numpy>=1.24`, `arche-dynamics>=0.1.6,<0.2`, `theia-dynamics>=0.1.6,<0.2` (`0` PyTorch, `0` bare `assert`s) |
| Runtime Isolation | Python `>=3.10`; `-I -B -O`-safe on Python `3.10`, `-I -P -B -O`-safe on Python `3.11+` |
| Lean 4 Package / Target | `theia-communities` / `TheiaCommunities` (`lake build TheiaCommunities --wfail`) |
| Lean 4 Toolchain and Pins | `leanprover/lean4:v4.32.1`, `mathlib@v4.32.1`, `arche@0.1.6`, `theia@0.1.6` |
| License and Citation | `MITNC-1.1` (`LicenseRef-MITNC-1.1`; see `LICENSE`), `CITATION.cff` |

```bash
pip install arche-dynamics theia-dynamics theia-communities
lake build TheiaCommunities --wfail
```

---

## 2. Public CLI and Python API Reference

### 2.1 CLI Subcommands (`theia-communities <command>`)

- `theia-communities scan [<input_file> | --example <id>] [--format auto|csv|jsonl] [--anonymize] [--plain]`: Scans a CSV or JSONL community log. Bundled benchmark IDs in `examples/` are `healthy_mentored_project` (`healthy_mentored_project.csv`), `post_crisis_rule_calcification` (`post_crisis_rule_calcification.csv`), and `onboarding_overload_stream` (`onboarding_overload_stream.jsonl`). Drops and counts free-text, sentiment, and hidden-label columns (`text`, `body`, `message`, `comment_text`, `subject`, `title`, `description`, `content`, `email_body`, `pr_body`, `issue_body`, `diff`, `notes`, `sentiment`, `label`).
- `theia-communities simulate [<scenario_id>] [--counterfactual]`: Simulates and scans built-in structural rupture and benign-control scenarios (default `post_crisis_bureaucracy_scar`).
- `theia-communities repair --mode <triage|braess|polycentric>`: Runs bounded-exact multi-organ point-of-no-return (PONR) triage, organizational Braess paradox (`-50.39%` unshunted shortcut loss vs. `+7.36%` capability-gated triage), or nested polycentric federation scaling (`5.7273x` load reduction across `N = 64` nodes in `8` cells of `8`).
- `theia-communities deliberation [--jsonl <file>]`: Runs a dyadic micro-spiral scan or deliberative bridge-cooling demo.
- `theia-communities adapters`: Lists and verifies all `17` zero-NLP public-dataset adapters offline (`ADAPTER_REGISTRY`, `verify_adapter_mini_fixtures`).
- `theia-communities demos [--run all|D4|D5|D6]`: Lists or runs theorem-backed demos (`D4` scar ratchet vs. sunset, `D5` assimilation cliff and fork, `D6` Sybil block and feedback-vertex-set thaw).
- `theia-communities receipt`: Prints the SHA-256 release receipt and static AST air-gap checks (`audit_observatory_ast_airgap`, `audit_micro_deliberation_airgap`).
- `theia-communities check`: Runs the full standalone spoke self-check (`get_spoke().run_self_check()`).

### 2.2 Repair Scheduler Certificate and Arithmetic Semantics

`schedule_budgeted_multistage_repairs_exact(problem, *, max_exact_actions=10, max_dp_states=32_768)` separates exhaustive optimality from bounded heuristic witnesses:

| Regime | `certificate_status` | `optimization_status` | `survival_feasibility_status` |
| :--- | :--- | :--- | :--- |
| Exhaustive DP (`<= max_exact_actions`, `<= max_dp_states`), survival found | `"exact"` | `"exact_lexicographic_optimal"` | `"feasible_verified_optimal"` |
| Exhaustive DP, no survival schedule exists | `"exact"` | `"exact_infeasible_best_effort_optimal"` | `"infeasible_proven_exhaustive"` |
| Cap exceeded (`bounded_incomplete`), heuristic saves all organs | `"bounded_incomplete"` | `"heuristic_feasible_survival_witness"` | `"feasible_witness_found"` |
| Cap exceeded (`bounded_incomplete`), heuristic fails | `"bounded_incomplete"` | `"heuristic_unverified_failure"` | `"unknown_heuristic_failed"` |

Single-step threshold certifiers (such as `compute_mvs_slack_curve_exact`) use uncapped exact dyadic `fractions.Fraction(*fv.as_integer_ratio())` with zero `.limit_denominator` snapping. This separates `6/11` (`feasible = True` at smooth `tau = 0`) from `6/11 + 10^-13` (`feasible = False`). Multi-step quadratic rollouts (`_step_m8_organ_exact`, `_cost_strain_eval_nonnegative_exact`) bound denominator bit-growth via `.limit_denominator(1 << 24)` (`trajectory_arithmetic = "bounded_dyadic_fraction_2p24"`), and `_exact_pearson_lag1` snaps via `.limit_denominator(100000)`.

The dimensionless saddle-node rim `d_crit^0 = m/4 - g_L/g = 6/11` (for `m = 8, g = 11/32, g_L = 1/2`) holds at `tau = 0`. Under a positive deadzone (`tau = 2^-20`), the threshold shifts downward to `c*(m_s, tau) - g_L/g < 6/11`, and `d_tot = 6/11` extinguishes to `0.0` by tick `3,217`.

Reference benchmark values:
- Canonical 4-organ triage (`budget_per_tick = 1`, 12 ticks): optimal PONR-leverage (`t=0 Lab_Bridge -> t=1 Boarding_Backpressure_Root -> t=2 Front_ER_Triage`) gives `min z = 9424632/12403229` (`0.759853`), coupled macro `Y = 0.760669`, `all_organs_survived = True`. Loudest-first greedy (`t=0 Front_ER_Triage -> t=1 Boarding_Backpressure_Root -> t=2 Lab_Bridge`) drives `Lab_Bridge = 0.000000` and coupled `Y = 0.000000`.
- Polycentric 24-tick subsidy-sunset benchmark (`simulate_polycentric_subsidy_vs_coproduction`): unconditional bailout holds pre-sunset `Y = 0.767441` while local `z = 0.000000`, collapsing to `0.000000` at the tick 12 sunset. Co-produced matching keeps post-sunset `z = 0.761125` and `Y = 0.758432`.

---

## 3. Formal Mathematical Boundaries (`TCOM-B01..B03`)

- `TCOM-B01` (`scope_boundary`): Zero-Text Structural Signals vs. Semantic Content Attribution. The observatory ingests non-semantic interaction structure (timestamps, edges, queues, burden/backlog ratios) and refuses message text or ground-truth rupture labels. Structural early-warning alerts prove topological or rate-strain precursors, not semantic intent or individual culpability. Static AST air-gap checks do not provide information-theoretic anonymity against graph-topology re-identification of salted IDs, and any upstream NLP classifier populating structured `event_kind` fields (`DISSENT_VOICE`, etc.) sits outside the airgap.
- `TCOM-B02` (`sharp_wall`): Pre-Cliff Repair Lead Window vs. Irreversible Post-Cliff Scar Ratchet. Budgeted triage and sunset clauses prevent collapse when executed before the point-of-no-return (PONR) cliff. Once accumulated rule-calcification scars push effective capacity below the maintenance threshold, reactive post-cliff interventions cannot restore the pre-crisis equilibrium without targeted structural thaw (such as minimum feedback-vertex-set stimulation).
- `TCOM-B03` (`regime_condition`): Braess Paradox and Goodhart Metric Degradation Under Unconstrained Local Optimization. Adding unthrottled routing capacity (Braess ping-pong routing) or optimizing proxy throughput without mentorship or three-way-match checks can worsen equilibrium latency and rework. Safety guarantees hold under the bounded-load and feedback-vertex-set invariants.

---

## 4. Compiled Lean 4 Theorem Anchors and Manuscript Crosswalk

`TheiaCommunities` contains `10` compiled Lean 4 modules (`CommunityVeilWave1EwsLaws` through `CommunityVeilWave11SupplyCreditLaws`; Wave 5 lives in `theia-swarms`) with `120` primary source declarations (`120` primary theorems) and `8` compiler auxiliaries (`128` total entries in `public_theorem_index.json`), compiled with `0 sorry` and standard axioms `[Classical.choice, Quot.sound, propext]`.

| Module (`TheiaCommunities.*`) | Key Validated Theorem Anchors |
| :--- | :--- |
| `CommunityVeilWave1EwsLaws` | `r94_bounded_horizon_cohort_latency_age_invariance`, `r95_minimum_viable_slack_exact_floor_iff` |
| `CommunityVeilWave2PostCrisisLaws` | `r96_calm_pooling_vs_second_shock_hypergraph_rupture_bifurcation`, `r96_fossilized_emergency_scar_permanent_lockin_and_headroom_drain` |
| `CommunityVeilWave3MigrationLaws` | `r98_open_exit_competitive_selection_drains_control_to_care_community` |
| `CommunityVeilWave4EpistemicThawLaws` | `w4_feedback_vertex_hub_two_tick_catalytic_thaw_ignites_all_cycles` |
| `CommunityVeilWave6HandoffRepairLaws` | `w6_coupled_order2_community_fails_if_any_essential_organ_misses_ponr` |
| `CommunityVeilWave7PolycentricCascadeLaws` | `w7_unconditional_upper_tier_bailout_subsidy_erodes_local_self_governance_latch` |
| `CommunityVeilWave8DeliberativeSpiralLaws` | `w8_active_triadic_bridge_sustains_common_ground_synthesis` |
| `CommunityVeilWave9BraessPingPongLaws` | `w9_braess_hub_degradation_collapses_downstream_joint_resolution` |
| `CommunityVeilWave10KnowledgeCommonsLaws` | `w10_generational_cohort_handoff_survives_arbitrary_founder_sunset_all_time` |
| `CommunityVeilWave11SupplyCreditLaws` | `w11_three_way_match_settlement_clears_iff_all_three_procurement_legs_present` |

Companion manuscript: `P06` (*Zero-Text Community Behavioral Veils, Multi-Organ Exact Repair Scheduling, Cellular-Sheaf Incentive Diagnostics, and Constitutional Timelock Swarm Governance*, including Tier-A universal/all-time, Tier-B finite `Fin 2..5` separation, and Tier-C scalar depth stratification).

Provenance: Phoenix directed the research questions, mathematical architecture, and adversarial falsification standards. Lean 4 formalizations and executable Python verifiers were co-developed with AI research agents and checked independently by the Lean 4 kernel (`0 sorry`, three standard axioms) and exact-rational test suites.




### Citation and External Literature

Cite this repository via [`CITATION.cff`](CITATION.cff) (or GitHub's *Cite this repository* sidebar) as `Phoenix (2027), theia-communities, https://github.com/OperatorPhoenix/theia-communities`. Primary external literature engaged across this package and companion manuscript P06 includes Ostrom (1990, DOI `10.1017/CBO9780511807763`), Carandini and Heeger (2012, DOI `10.1038/nrn3136`), Golubitsky and Stewart (2005, DOI `10.1142/9789812702067_0002`), and public process/open-source archives including BPI Challenge 2017/2019 (van Dongen 2017, 2019) and ASFI (Yin et al. 2021). Full bibliographic records and BibTeX templates live in [`open-library/REFERENCES.md`](https://github.com/OperatorPhoenix/open-library/blob/main/REFERENCES.md).

---

## 5. Extended Verification Recipes (Verified Under `python -I -B -O`)

### 5.1 9-Lens Structural Early-Warning Observatory and Scenario Suite

```python
import theia_communities as tc
from theia_communities.migration_and_repair import (
    BENIGN_ADVERSARY_IDS,
    RUPTURE_SCENARIO_IDS,
    simulate_and_scan_community_scenario,
)

rupture_alerts = sum(
    1 for sid in RUPTURE_SCENARIO_IDS
    if len(simulate_and_scan_community_scenario(sid)["observatory"]["alerted_lenses"]) >= 1
)
benign_fps = sum(
    1 for sid in BENIGN_ADVERSARY_IDS
    if len(simulate_and_scan_community_scenario(sid)["observatory"]["alerted_lenses"]) >= 1
)
if rupture_alerts != len(RUPTURE_SCENARIO_IDS) or benign_fps != 0:
    raise RuntimeError(f"Unexpected observatory score: {rupture_alerts} / {benign_fps}")
print(f"Observatory PASS: {rupture_alerts}/{len(RUPTURE_SCENARIO_IDS)} ruptures alerted, {benign_fps} benign false alarms")
```

### 5.2 Pre-Cliff vs. Post-Cliff Repair, Budgeted PONR Triage, and Exact FVS Thaw

```python
from theia_communities.migration_and_repair import (
    build_canonical_multistage_crisis_triage,
    run_community_repair_counterfactual,
    schedule_budgeted_multistage_repairs_exact,
)
from theia_communities.observatory import solve_minimum_mass_credit_thaw_exact

cf = run_community_repair_counterfactual("post_crisis_bureaucracy_scar")
triage = schedule_budgeted_multistage_repairs_exact(build_canonical_multistage_crisis_triage())
thaw = solve_minimum_mass_credit_thaw_exact(
    [("hub", "m1"), ("m1", "m2"), ("m2", "hub"), ("hub", "m3"), ("m3", "m4"), ("m4", "hub")]
)
if not (cf["pre_cliff_survived"] and cf["post_cliff_failed"] and triage["optimal_ponr_leverage"]["all_organs_survived"] and thaw["fvs_anchors"] == ("hub",)):
    raise RuntimeError("Pre-cliff / triage / FVS invariant failed")
print(f"Repair PASS: lead={cf['delta_t_lead']}, PONR survived=True, FVS anchor={thaw['fvs_anchors']}")
```

### 5.3 All 17 Zero-NLP Public-Dataset Adapters, Bundled Sample Scan, and `TheiaSpoke` Plugin

```python
from theia_dynamics.core.spokes import TheiaSpoke, discover_installed_spokes
from theia_communities.adapters import ADAPTER_REGISTRY, verify_adapter_mini_fixtures
from theia_communities.ingest import list_example_datasets, load_example_dataset_text, scan_community_text
from theia_communities.spoke import get_spoke

fx = verify_adapter_mini_fixtures()
ex_id = list_example_datasets()[0]["id"]
fname, text = load_example_dataset_text(ex_id)
scan = scan_community_text(text, filename=fname, fmt="auto")
spoke = get_spoke()
discovered = [s.manifest.spoke_id for s in discover_installed_spokes()]
if not (fx["ok"] and len(fx["fixtures"]) == len(ADAPTER_REGISTRY) == 17 and isinstance(spoke, TheiaSpoke) and "communities" in discovered):
    raise RuntimeError("Adapter or spoke check failed")
print(f"Spoke PASS: 17/17 adapters ok, scanned {fname} ({scan['ingest']['n_rows_parsed']} rows), spokes={discovered}")
```
