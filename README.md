# theia-communities

**Diagnose organizational strain and schedule scarce repairs from interaction logs without reading messages.**

Pass `theia-communities` a CSV or JSONL log of timestamps, actor IDs, handoff edges, and review or triage actions. It screens for hidden bottlenecks, unmentored onboarding surges, and lingering crisis rules while top-line activity still looks healthy. Any message body, comment text, sentiment score, or label column is dropped before analysis.

> CLI flags, API schemas, boundary rules, and Lean 4 theorem tables are collected in [REFERENCE.md](REFERENCE.md).

---

## Why Fixing the Loudest Queue First Can Lose the Whole System

In a hospital or multi-stage engineering pipeline where overall service depends on every essential stage staying alive, scarce repair capacity creates a trap. Suppose you can execute **at most 1 repair per time step** across four strained stages:

| Operational Stage | Initial Health | Ticks to Point of No Return | Shared Upstream Cause |
| :--- | :---: | :---: | :--- |
| `Lab_Bridge` | `0.21` | `0` (immediate) | Standalone |
| `Ward_Inpatient_A` | `0.52` | `4` | `Boarding_Backpressure_Root` |
| `Ward_Inpatient_B` | `0.54` | `4` | `Boarding_Backpressure_Root` |
| `Front_ER_Triage` | `0.74` | `12` (busiest front door) | Standalone |

A loudest-first greedy triage fixes `Front_ER_Triage` at step `0`, clears `Boarding_Backpressure_Root` at step `1`, and reaches `Lab_Bridge` at step `2`. By step `2`, `Lab_Bridge` has already crossed its point of no return (`0.00`). Overall coupled viability collapses to `0.00`, even though the other three stages look healthy on their own.

Running those three interventions in urgency-and-shared-root order changes the outcome. Fixing `Lab_Bridge` at step `0`, clearing `Boarding_Backpressure_Root` at step `1` (which rescues both wards in one move), and repairing `Front_ER_Triage` at step `2` keeps every stage alive (minimum stage health `≈ 0.76`). Two related failure modes appear in the same benchmarks: emergency gates that never sunset leave a project looking calm until a modest second shock tips it into collapse, and adding an unthrottled direct escalation shortcut to senior specialists cuts macro resolution by `50.39%` (an organizational Braess paradox).

---

## Quickstart

```bash
pip install arche-dynamics theia-dynamics theia-communities
```

Scan a bundled benchmark log or your own CSV/JSONL activity log from the terminal:

```bash
theia-communities scan --example post_crisis_rule_calcification --plain
theia-communities scan path/to/events.csv --anonymize --plain
```

Or compare optimal urgency-and-leverage repair scheduling against loudest-first greedy triage in Python:

```python
from theia_communities.migration_and_repair import (
    build_canonical_multistage_crisis_triage,
    schedule_budgeted_multistage_repairs_exact,
)
from theia_communities.ingest import load_example_dataset_text, scan_community_text

fname, text = load_example_dataset_text("post_crisis_rule_calcification")
scan = scan_community_text(text, filename=fname, fmt="auto")
triage = schedule_budgeted_multistage_repairs_exact(build_canonical_multistage_crisis_triage())
print("Example:", fname, "->", scan["plain_english"]["diagnosis_title"])
print(
    "All stages survived — optimal:",
    triage["optimal_ponr_leverage"]["all_organs_survived"],
    "| greedy:",
    triage["naive_loudest_greedy"]["all_organs_survived"],
)
```

---

## Boundaries of Zero-Text Screening and Exact Triage

Static AST checks keep free-text message bodies out of the diagnostic core, and the scanner strips text columns before building events. That boundary is not information-theoretic anonymity against graph-topology or cadence re-identification of salted IDs. If an external ETL pipeline uses NLP to populate typed event labels, that upstream classifier sits outside the zero-text boundary.

For scarce-budget repair problems with up to 10 deduplicated actions (and 32,768 explored dynamic-programming states), the scheduler certifies exact optimality. Beyond those caps it falls back to a bounded urgency-leverage heuristic, reporting whether a survival schedule was found without claiming global optimality.

Machine-checked Lean 4 proofs cover the tipping thresholds, Braess throughput loss, generational mentorship handoffs, and three-way settlement invariants under their stated model assumptions. The `6/11` tipping rim holds in the smooth zero-deadzone limit and shifts downward for any positive deadzone; once rule calcification pushes capacity past the cliff, recovery requires targeted structural thaw.

Bundled datasets (`healthy_mentored_project`, `onboarding_overload_stream`, `post_crisis_rule_calcification`) and 17 offline adapters are controlled structural benchmarks. On live organizational or open-source logs, `theia-communities` acts as an observational screen; it does not prove internal causation or assign individual fault. See [REFERENCE.md](REFERENCE.md) for CLI subcommands, APIs, formal boundaries, and Lean 4 theorem anchors.

---

## Relation to Adjacent Packages

Human review queues and hospital handoffs obey the same divisive capacity limits, scar hysteresis, and bottleneck saturation that govern multi-agent AI oversight, biochemical signaling switches, and bounded-fan-in hardware circuits across the Open Library.

- Companion paper (`P06`): [Phoenix Open Library](https://github.com/OperatorPhoenix/open-library) (*Zero-Text Community Behavioral Veils, Multi-Organ Exact Repair Scheduling, Cellular-Sheaf Incentive Diagnostics, and Constitutional Timelock Swarm Governance*)
- Upstream foundation: [`arche-dynamics`](https://github.com/OperatorPhoenix/arche-dynamics) and [`theia`](https://github.com/OperatorPhoenix/theia)
- Adjacent repositories: [`theia-swarms`](https://github.com/OperatorPhoenix/theia-swarms), [`economic-networks`](https://github.com/OperatorPhoenix/economic-networks), [`relic`](https://github.com/OperatorPhoenix/relic)
- Technical reference and license: [REFERENCE.md](REFERENCE.md), `MITNC-1.1` (`LicenseRef-MITNC-1.1`; see `LICENSE` and `CITATION.cff`)
