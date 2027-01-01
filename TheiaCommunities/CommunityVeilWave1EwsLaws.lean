import Mathlib
import Theia.Steering.Part22
import Theia.Steering.Part23
import Theia.Steering.Part24

/-!
# Community Veil Wave 1 EWS Laws (Rungs 94–95: Left-Censored Queue-Age Inflation vs. Bounded-Horizon Cohort Survival, Strain-Export Univariate CSD Blindness, and the Minimum-Viable-Slack Law)

Machine-checked Lean 4 theorems (`0 sorry`, `0` warnings, `0` unused binders/hypotheses, standard
axioms `[Classical.choice, Quot.sound, propext]` only) for Overnight Wave 1:

1. **Rung 94 (`§1`):** Left-Censored Queue-Age Inflation, Bounded-Horizon (`τ_h`-Censored) Cohort
   Survival Invariance, and Layer-Stratified Strain Export vs. Univariate CSD Blindness
   (`r94_*`, `6` theorems: `2 A + 0 B + 4 C`).
2. **Rung 95 (`§2`):** Minimum-Viable-Slack (`MVS`) Exact Floor, Two-Sided `[s_MVS, 6/11]` Goldilocks
   Corridor, Coupled-vs-Modular Absence Dichotomy, and HHI Bus-Factor Lower Bounds
   (`r95_*`, `6` theorems: `4 A + 1 B + 1 C`; explicitly crediting
   `OneLawSteeringFoundationsPart22.r86_hoarding_self_damping_strictly_increases_newcomer_headroom`
   and `OneLawSteeringFoundationsPart23.r88_cargo_cult_turnover_subseparatrix_extinction`).
-/

set_option autoImplicit false

namespace TheiaCommunities.CommunityVeilWave1EwsLaws

open scoped BigOperators
open Real
open Arche.Core
open Arche.Calculus.SteeringFoundations1
open Arche.Calculus.SteeringFoundations3
open Theia.Steering.Part22
open Theia.Steering.Part23
open Theia.Steering.Part24

/-! ## §1. Rung 94 — Left-Censored Queue-Age Inflation & Bounded-Horizon Cohort Survival -/

/-- **R94_01 (Left-Censored Slice Unbounded Latency Inflation — Layer C).**
    In a stationary healthy queue where fraction `1 - eps` of items resolve promptly at `ell_fast ≤ L`
    and fraction `eps > 0` resolve from a slow backlog tail, slicing observation from `t_min`
    mechanically caps baseline-window `W_0` tail age at `L` (`mean ≤ L`) while allowing later
    windows `W_k` to close backlog items of age `A > L`, strictly inflating unbounded mean/tail
    latency without any change in underlying service rate. -/
theorem r94_left_censored_slice_unbounded_latency_inflation
    (eps ell_fast L A : ℝ)
    (heps0 : 0 < eps) (heps1 : eps ≤ 1) (hL : ell_fast ≤ L) (hA : L < A) :
    (1 - eps) * ell_fast + eps * L ≤ L ∧
    (1 - eps) * ell_fast + eps * L < (1 - eps) * ell_fast + eps * A := by
  have h1m : 0 ≤ 1 - eps := by linarith
  refine ⟨?_, ?_⟩
  · have hbound : (1 - eps) * ell_fast ≤ (1 - eps) * L :=
      mul_le_mul_of_nonneg_left hL h1m
    linarith
  · have hlt : eps * L < eps * A := mul_lt_mul_of_pos_left hA heps0
    linarith

/-- **R94_02 (Bounded-Horizon `τ_h`-Censored Cohort Latency Age-Invariance — Layer C).**
    Censoring per-item latency at horizon `tau_h ≤ L` (`min ell tau_h`) makes the expected censored
    latency of a stationary queue **identically invariant** (`0.0` drift) between baseline window
    `W_0` (max observable age `L`) and any arbitrarily old window `W_k` (max observable age `A ≥ L`). -/
theorem r94_bounded_horizon_cohort_latency_age_invariance
    (eps ell_fast tau_h L A : ℝ)
    (hfast : ell_fast ≤ tau_h) (htau : tau_h ≤ L) (hA : L ≤ A) :
    (1 - eps) * min ell_fast tau_h + eps * min L tau_h = (1 - eps) * ell_fast + eps * tau_h ∧
    (1 - eps) * min ell_fast tau_h + eps * min A tau_h = (1 - eps) * ell_fast + eps * tau_h := by
  have hmin1 : min ell_fast tau_h = ell_fast := min_eq_left hfast
  have hmin2 : min L tau_h = tau_h := min_eq_right htau
  have hmin3 : min A tau_h = tau_h := min_eq_right (le_trans htau hA)
  exact ⟨by rw [hmin1, hmin2], by rw [hmin1, hmin3]⟩

/-- **R94_03 (Hypergraph Load Increase Strictly Slows Single-Step Recovery Velocity — Layer A).**
    On a 3-node service-resolution `OneLawHypergraph 3` (`0 = cue`, `1 = ambient_load`, `2 = service_out`),
    raising ambient shunt multiplicity `d1 < d2` strictly decreases single-step recovery amplitude
    `ol1Step g gL tau G2 0 z 2 < ol1Step g gL tau G1 0 z 2` whenever `G1` clears deadzone `tau`. -/
theorem r94_hypergraph_load_increase_strictly_slows_recovery_step
    (g gL tau : ℝ) (m_drv d1 d2 : ℕ) (z_cue z_load : ℝ)
    (hg : 0 < g) (hgL : 0 < gL) (htau : 0 ≤ tau) (hm : 0 < m_drv)
    (hd : d1 < d2) (hcue : 0 < z_cue) (hload : 0 < z_load)
    (habove : tau < (g * (m_drv : ℝ) * z_cue) /
      (gL + g * ((m_drv : ℝ) * z_cue + (d1 : ℝ) * z_load))) :
    let G1 : OneLawHypergraph 3 :=
      ⟨fun k => if k = (2 : Fin 3) then [⟨.pos, m_drv, [0]⟩, ⟨.zero, d1, [1]⟩] else []⟩
    let G2 : OneLawHypergraph 3 :=
      ⟨fun k => if k = (2 : Fin 3) then [⟨.pos, m_drv, [0]⟩, ⟨.zero, d2, [1]⟩] else []⟩
    let z : Fin 3 → ℝ := fun k => if k = 0 then z_cue else if k = 1 then z_load else 0
    ol1Step g gL tau G2 (fun _ => 0) z 2 < ol1Step g gL tau G1 (fun _ => 0) z 2 := by
  dsimp only
  set G1 : OneLawHypergraph 3 :=
    ⟨fun k => if k = (2 : Fin 3) then [⟨.pos, m_drv, [0]⟩, ⟨.zero, d1, [1]⟩] else []⟩
  set G2 : OneLawHypergraph 3 :=
    ⟨fun k => if k = (2 : Fin 3) then [⟨.pos, m_drv, [0]⟩, ⟨.zero, d2, [1]⟩] else []⟩
  set z : Fin 3 → ℝ := fun k => if k = 0 then z_cue else if k = 1 then z_load else 0
  have ht1 : ol1Target g gL G1 (fun _ => 0) z 2 =
      (g * (m_drv : ℝ) * z_cue) / (gL + g * ((m_drv : ℝ) * z_cue + (d1 : ℝ) * z_load)) := by
    unfold ol1Target OneLawHypergraph.signedSum OneLawHypergraph.denomSum OneLawTerm.evalProd
    simp only [G1, z, ↓reduceIte, abs_zero, add_zero, zero_add, List.map_cons, List.map_nil,
      List.prod_cons, List.prod_nil, mul_one, List.sum_cons, List.sum_nil,
      show TermSign.pos.toReal = 1 from rfl, show TermSign.zero.toReal = 0 from rfl,
      one_mul, zero_mul, abs_of_pos hcue, abs_of_pos hload,
      show (1 : Fin 3) ≠ 0 by decide]
    ring
  have ht2 : ol1Target g gL G2 (fun _ => 0) z 2 =
      (g * (m_drv : ℝ) * z_cue) / (gL + g * ((m_drv : ℝ) * z_cue + (d2 : ℝ) * z_load)) := by
    unfold ol1Target OneLawHypergraph.signedSum OneLawHypergraph.denomSum OneLawTerm.evalProd
    simp only [G2, z, ↓reduceIte, abs_zero, add_zero, zero_add, List.map_cons, List.map_nil,
      List.prod_cons, List.prod_nil, mul_one, List.sum_cons, List.sum_nil,
      show TermSign.pos.toReal = 1 from rfl, show TermSign.zero.toReal = 0 from rfl,
      one_mul, zero_mul, abs_of_pos hcue, abs_of_pos hload,
      show (1 : Fin 3) ≠ 0 by decide]
    ring
  have hnum_pos : 0 < g * (m_drv : ℝ) * z_cue := by positivity
  have hden1_pos : 0 < gL + g * ((m_drv : ℝ) * z_cue + (d1 : ℝ) * z_load) := by positivity
  have hd_cast : (d1 : ℝ) < (d2 : ℝ) := Nat.cast_lt.mpr hd
  have hden_lt : gL + g * ((m_drv : ℝ) * z_cue + (d1 : ℝ) * z_load) <
      gL + g * ((m_drv : ℝ) * z_cue + (d2 : ℝ) * z_load) := by
    nlinarith [mul_lt_mul_of_pos_right hd_cast hload]
  have ht2_lt_t1 : ol1Target g gL G2 (fun _ => 0) z 2 < ol1Target g gL G1 (fun _ => 0) z 2 := by
    rw [ht1, ht2]
    exact div_lt_div_of_pos_left hnum_pos hden1_pos hden_lt
  have ht2_pos : 0 < ol1Target g gL G2 (fun _ => 0) z 2 := by
    rw [ht2]
    have hden2_pos : 0 < gL + g * ((m_drv : ℝ) * z_cue + (d2 : ℝ) * z_load) := by linarith
    exact div_pos hnum_pos hden2_pos
  unfold ol1Step
  have hab1 : tau < ol1Target g gL G1 (fun _ => 0) z 2 := by rwa [ht1]
  unfold shrinkTau
  rw [if_pos hab1]
  split_ifs with h_ab2 h_neg2
  · linarith
  · exfalso; linarith
  · linarith

/-- **R94_04 (Univariate Aggregate Mean Blindness to Strain Export vs. Layer-Stratified SER — Layer C).**
    When an executive layer reduces its latency by `delta` (`0 < delta < ell0`) by exporting equal
    delay `+delta` onto an equal-volume periphery layer, the univariate aggregate mean latency is
    **identically unchanged** (`== ell0`), whereas the layer-stratified Strain Export Ratio
    `SER = ((ell0 + delta)/ell0) / ((ell0 - delta)/ell0)` strictly exceeds `1`. -/
theorem r94_univariate_mean_blind_to_strain_export_while_ser_detects
    (ell0 delta : ℝ) (hdel0 : 0 < delta) (hdel1 : delta < ell0) :
    ((ell0 + delta) + (ell0 - delta)) / 2 = ell0 ∧
    1 < ((ell0 + delta) / ell0) / ((ell0 - delta) / ell0) := by
  have hell0 : 0 < ell0 := lt_trans hdel0 hdel1
  have hsub : 0 < ell0 - delta := by linarith
  have hden : 0 < (ell0 - delta) / ell0 := div_pos hsub hell0
  refine ⟨by ring, ?_⟩
  rw [one_lt_div hden]
  exact div_lt_div_of_pos_right (by linarith) hell0

/-- **R94_05 (Core-vs-Periphery Hypergraph Strain-Export Divergence From Identical Calm Baseline — Layer A).**
    On a 4-node `OneLawHypergraph 4` (`0 = task_cue`, `1 = exported_strain`, `2 = Core_HQ`,
    `3 = Periphery_Frontline` shunted by `⟨.zero, d_exp, [1]⟩`), Core and Periphery pool identically
    at `0` strain (`z_strain = 0`), whereas under positive strain (`z_strain > 0`) Periphery response
    strictly degrades below Core (`ol1Step ... 3 < ol1Step ... 2`) while Core stays completely unmoved! -/
theorem r94_hypergraph_strain_export_core_vs_periphery_divergence
    (g gL tau z_cue z_strain : ℝ) (m_drv d_exp : ℕ)
    (hg : 0 < g) (hgL : 0 < gL) (htau : 0 ≤ tau)
    (hm : 0 < m_drv) (hd : 0 < d_exp) (hcue : 0 < z_cue) (hstr : 0 < z_strain)
    (habove : tau < (g * (m_drv : ℝ) * z_cue) / (gL + g * (m_drv : ℝ) * z_cue)) :
    let G : OneLawHypergraph 4 :=
      ⟨fun k =>
        if k = (2 : Fin 4) then [⟨.pos, m_drv, [0]⟩]
        else if k = (3 : Fin 4) then [⟨.pos, m_drv, [0]⟩, ⟨.zero, d_exp, [1]⟩]
        else []⟩
    let z_calm : Fin 4 → ℝ := fun k => if k = 0 then z_cue else 0
    let z_exp : Fin 4 → ℝ := fun k => if k = 0 then z_cue else if k = 1 then z_strain else 0
    ol1Step g gL tau G (fun _ => 0) z_calm 3 = ol1Step g gL tau G (fun _ => 0) z_calm 2 ∧
    ol1Step g gL tau G (fun _ => 0) z_exp 2 = ol1Step g gL tau G (fun _ => 0) z_calm 2 ∧
    ol1Step g gL tau G (fun _ => 0) z_exp 3 < ol1Step g gL tau G (fun _ => 0) z_exp 2 := by
  dsimp only
  set G : OneLawHypergraph 4 :=
    ⟨fun k =>
      if k = (2 : Fin 4) then [⟨.pos, m_drv, [0]⟩]
      else if k = (3 : Fin 4) then [⟨.pos, m_drv, [0]⟩, ⟨.zero, d_exp, [1]⟩]
      else []⟩
  set z_calm : Fin 4 → ℝ := fun k => if k = 0 then z_cue else 0
  set z_exp : Fin 4 → ℝ := fun k => if k = 0 then z_cue else if k = 1 then z_strain else 0
  have hc2 : ol1Target g gL G (fun _ => 0) z_calm 2 =
      (g * (m_drv : ℝ) * z_cue) / (gL + g * (m_drv : ℝ) * z_cue) := by
    unfold ol1Target OneLawHypergraph.signedSum OneLawHypergraph.denomSum OneLawTerm.evalProd
    simp only [G, z_calm, ↓reduceIte, abs_zero, add_zero, zero_add, List.map_cons, List.map_nil,
      List.prod_cons, List.prod_nil, mul_one, List.sum_cons, List.sum_nil,
      show TermSign.pos.toReal = 1 from rfl, one_mul, abs_of_pos hcue]
    ring
  have hc3 : ol1Target g gL G (fun _ => 0) z_calm 3 =
      (g * (m_drv : ℝ) * z_cue) / (gL + g * (m_drv : ℝ) * z_cue) := by
    unfold ol1Target OneLawHypergraph.signedSum OneLawHypergraph.denomSum OneLawTerm.evalProd
    simp only [G, z_calm, show (3 : Fin 4) ≠ 2 by decide, show (1 : Fin 4) ≠ 0 by decide,
      ↓reduceIte, abs_zero, add_zero, zero_add, mul_zero, List.map_cons, List.map_nil,
      List.prod_cons, List.prod_nil, mul_one, List.sum_cons, List.sum_nil,
      show TermSign.pos.toReal = 1 from rfl, show TermSign.zero.toReal = 0 from rfl,
      one_mul, abs_of_pos hcue]
    ring
  have he2 : ol1Target g gL G (fun _ => 0) z_exp 2 =
      (g * (m_drv : ℝ) * z_cue) / (gL + g * (m_drv : ℝ) * z_cue) := by
    unfold ol1Target OneLawHypergraph.signedSum OneLawHypergraph.denomSum OneLawTerm.evalProd
    simp only [G, z_exp, ↓reduceIte, abs_zero, add_zero, zero_add, List.map_cons, List.map_nil,
      List.prod_cons, List.prod_nil, mul_one, List.sum_cons, List.sum_nil,
      show TermSign.pos.toReal = 1 from rfl, one_mul, abs_of_pos hcue]
    ring
  have he3 : ol1Target g gL G (fun _ => 0) z_exp 3 =
      (g * (m_drv : ℝ) * z_cue) / (gL + g * ((m_drv : ℝ) * z_cue + (d_exp : ℝ) * z_strain)) := by
    unfold ol1Target OneLawHypergraph.signedSum OneLawHypergraph.denomSum OneLawTerm.evalProd
    simp only [G, z_exp, show (3 : Fin 4) ≠ 2 by decide, show (1 : Fin 4) ≠ 0 by decide,
      ↓reduceIte, abs_zero, add_zero, zero_add, List.map_cons, List.map_nil,
      List.prod_cons, List.prod_nil, mul_one, List.sum_cons, List.sum_nil,
      show TermSign.pos.toReal = 1 from rfl, show TermSign.zero.toReal = 0 from rfl,
      one_mul, zero_mul, abs_of_pos hcue, abs_of_pos hstr]
    ring
  refine ⟨?_, ?_, ?_⟩
  · unfold ol1Step; rw [hc3, hc2]
  · unfold ol1Step; rw [he2, hc2]
  · have hnum : 0 < g * (m_drv : ℝ) * z_cue := by positivity
    have hden1 : 0 < gL + g * (m_drv : ℝ) * z_cue := by positivity
    have hd_pos : 0 < (d_exp : ℝ) * z_strain := mul_pos (Nat.cast_pos.mpr hd) hstr
    have hden_lt : gL + g * (m_drv : ℝ) * z_cue <
        gL + g * ((m_drv : ℝ) * z_cue + (d_exp : ℝ) * z_strain) := by nlinarith
    have ht_lt : ol1Target g gL G (fun _ => 0) z_exp 3 < ol1Target g gL G (fun _ => 0) z_exp 2 := by
      rw [he3, he2]
      exact div_lt_div_of_pos_left hnum hden1 hden_lt
    have ht3_pos : 0 < ol1Target g gL G (fun _ => 0) z_exp 3 := by
      rw [he3]
      have hden2 : 0 < gL + g * ((m_drv : ℝ) * z_cue + (d_exp : ℝ) * z_strain) := by linarith
      exact div_pos hnum hden2
    unfold ol1Step
    have hab2 : tau < ol1Target g gL G (fun _ => 0) z_exp 2 := by rwa [he2]
    unfold shrinkTau
    rw [if_pos hab2]
    split_ifs with h1 h2
    · linarith
    · exfalso; linarith
    · linarith

/-- **R94_06 (Censored Prompt-Resolution Rate Separates Stationary Aging Queues From Service Slowing — Layer C).**
    Under horizon censoring at `tau_h`, the prompt-breach deficit `(1 - p_now) - (1 - p_base)` is
    identically `0` on any stationary aging queue (`p_now = 1 - eps = p_base`, regardless of how old
    unresolved tail tickets grow), whereas genuine service slowing (`eps < eps_slow`, `p_slow = 1 - eps_slow`)
    produces strictly positive deficit `eps_slow - eps > 0`. -/
theorem r94_censored_prompt_survival_separates_aging_tail_from_rim_slowing
    (eps eps_slow : ℝ) (h_slow : eps < eps_slow) :
    let p_base := 1 - eps
    let p_aging := 1 - eps
    let p_strained := 1 - eps_slow
    (1 - p_aging) - (1 - p_base) = 0 ∧
    0 < (1 - p_strained) - (1 - p_base) := by
  dsimp only
  exact ⟨by ring, by linarith⟩

/-! ## §2. Rung 95 — The Minimum-Viable-Slack (`MVS`) Law & Natural-Absence Margin Curve -/

/-- **R95_01 (Exact Minimum-Viable-Slack `MVS` Floor Theorem — Layer B).**
    Across ambient denominator load `D_max ≥ 0`, single-absence team drive `s_gen ≥ 0` clears
    viability threshold `theta ≥ 0` (`theta + tau < 1`) after `shrinkTau` **if and only if** `s_gen`
    strictly exceeds the closed-form Minimum Viable Slack floor
    `s_MVS := ((gL + g * D_max) * (theta + tau)) / (g * (1 - (theta + tau)))`. -/
theorem r95_minimum_viable_slack_exact_floor_iff
    (g gL tau s_gen D_max theta : ℝ)
    (hg : 0 < g) (hgL : 0 < gL) (htau : 0 ≤ tau)
    (hs : 0 ≤ s_gen) (hD : 0 ≤ D_max) (hth0 : 0 ≤ theta) (hth1 : theta + tau < 1) :
    theta < shrinkTau tau ((g * s_gen) / (gL + g * (s_gen + D_max))) ↔
      ((gL + g * D_max) * (theta + tau)) / (g * (1 - (theta + tau))) < s_gen := by
  set y : ℝ := (g * s_gen) / (gL + g * (s_gen + D_max))
  have hden : 0 < gL + g * (s_gen + D_max) := by nlinarith
  have hy_nn : 0 ≤ y := div_nonneg (mul_nonneg hg.le hs) hden.le
  have hshrink : theta < shrinkTau tau y ↔ theta + tau < y := by
    unfold shrinkTau
    split_ifs with h1 h2
    · constructor <;> intro h <;> linarith
    · exfalso; linarith
    · constructor
      · intro h; exfalso; linarith
      · intro h; exfalso; linarith
  have h1m : 0 < 1 - (theta + tau) := by linarith
  have hg1m : 0 < g * (1 - (theta + tau)) := mul_pos hg h1m
  rw [hshrink, lt_div_iff₀ hden, div_lt_iff₀ hg1m]
  constructor <;> intro h <;> nlinarith

/-- **R95_02 (Calm-Day Output Green While Zero-Slack Single Absence Collapses to `0.0` — Layer A).**
    On a 4-node `Order-3` specialist `OneLawHypergraph 4` (`0, 1, 2 = R_1, R_2, R_3`, `3 = Y`)
    without cross-training slack, calm `0`-absence output clears `theta < ol1Step`, yet any routine
    1-person vacation (`R_1 = 0`) drops `ol1Step` to **exact `0.0`** in `1` tick! -/
theorem r95_calm_output_green_while_single_absence_collapses_without_slack
    (g gL tau z_hi theta : ℝ) (m_spec : ℕ)
    (htau : 0 ≤ tau) (hz : 0 ≤ z_hi)
    (hcalm : theta < shrinkTau tau ((g * (m_spec : ℝ) * z_hi ^ 3) / (gL + g * (m_spec : ℝ) * z_hi ^ 3))) :
    let G : OneLawHypergraph 4 :=
      ⟨fun k => if k = (3 : Fin 4) then [⟨.pos, m_spec, [0, 1, 2]⟩] else []⟩
    let z_full : Fin 4 → ℝ := fun k => if k = 0 ∨ k = 1 ∨ k = 2 then z_hi else 0
    let z_vac : Fin 4 → ℝ := fun k => if k = 1 ∨ k = 2 then z_hi else 0
    theta < ol1Step g gL tau G (fun _ => 0) z_full 3 ∧
    ol1Step g gL tau G (fun _ => 0) z_vac 3 = 0 := by
  dsimp only
  set G : OneLawHypergraph 4 :=
    ⟨fun k => if k = (3 : Fin 4) then [⟨.pos, m_spec, [0, 1, 2]⟩] else []⟩
  set z_full : Fin 4 → ℝ := fun k => if k = 0 ∨ k = 1 ∨ k = 2 then z_hi else 0
  set z_vac : Fin 4 → ℝ := fun k => if k = 1 ∨ k = 2 then z_hi else 0
  refine ⟨?_, ?_⟩
  · have ht : ol1Target g gL G (fun _ => 0) z_full 3 =
        (g * (m_spec : ℝ) * z_hi ^ 3) / (gL + g * (m_spec : ℝ) * z_hi ^ 3) := by
      unfold ol1Target OneLawHypergraph.signedSum OneLawHypergraph.denomSum OneLawTerm.evalProd
      have hcube : 0 ≤ z_hi * (z_hi * z_hi) := mul_nonneg hz (mul_nonneg hz hz)
      simp only [G, z_full, ↓reduceIte, true_or, or_true, abs_zero, add_zero, zero_add,
        List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
        List.sum_cons, List.sum_nil, show TermSign.pos.toReal = 1 from rfl, one_mul,
        abs_of_nonneg hcube]
      ring
    unfold ol1Step
    rwa [ht]
  · exact r93_order3_hyper_specialization_single_absence_synthetic_lethality
      g gL tau m_spec z_vac htau (Or.inl (by simp [z_vac]))

/-- **R95_03 (Hypergraph Single-Absence Output Strictly Drops With Rising Hidden Load — Layer A).**
    *(Credits `OneLawSteeringFoundationsPart22.r86_hoarding_self_damping_strictly_increases_newcomer_headroom`
    for scalar divisive load monotonicity.)* On a 6-node cross-trained `OneLawHypergraph 6`
    (`0 = R_1` on vacation `= 0`, `1, 2 = R_2, R_3` at `z_hi`, `3 = G_1` backup at `z_G`,
    `4 = hidden_load` at `z_load > 0`, `5 = Y`), raising hidden load shunt multiplicity `d1 < d2`
    strictly reduces single-absence output `ol1Step g gL tau G2 0 z 5 < ol1Step g gL tau G1 0 z 5`. -/
theorem r95_hypergraph_absence_output_strictly_drops_with_hidden_load
    (g gL tau z_hi z_G z_load : ℝ) (m_spec m_b d1 d2 : ℕ)
    (hg : 0 < g) (hgL : 0 < gL) (htau : 0 ≤ tau)
    (hmb : 0 < m_b) (hd : d1 < d2)
    (hzhi : 0 < z_hi) (hzG : 0 < z_G) (hzl : 0 < z_load)
    (habove : tau < (g * ((m_b : ℝ) * z_G * z_hi ^ 2)) /
      (gL + g * ((m_b : ℝ) * z_G * z_hi ^ 2 + (d1 : ℝ) * z_load))) :
    let G1 : OneLawHypergraph 6 :=
      ⟨fun k => if k = (5 : Fin 6) then
        [⟨.pos, m_spec, [0, 1, 2]⟩, ⟨.pos, m_b, [3, 1, 2]⟩, ⟨.zero, d1, [4]⟩] else []⟩
    let G2 : OneLawHypergraph 6 :=
      ⟨fun k => if k = (5 : Fin 6) then
        [⟨.pos, m_spec, [0, 1, 2]⟩, ⟨.pos, m_b, [3, 1, 2]⟩, ⟨.zero, d2, [4]⟩] else []⟩
    let z : Fin 6 → ℝ := fun k =>
      if k = 1 ∨ k = 2 then z_hi else if k = 3 then z_G else if k = 4 then z_load else 0
    ol1Step g gL tau G2 (fun _ => 0) z 5 < ol1Step g gL tau G1 (fun _ => 0) z 5 := by
  dsimp only
  set G1 : OneLawHypergraph 6 :=
    ⟨fun k => if k = (5 : Fin 6) then
      [⟨.pos, m_spec, [0, 1, 2]⟩, ⟨.pos, m_b, [3, 1, 2]⟩, ⟨.zero, d1, [4]⟩] else []⟩
  set G2 : OneLawHypergraph 6 :=
    ⟨fun k => if k = (5 : Fin 6) then
      [⟨.pos, m_spec, [0, 1, 2]⟩, ⟨.pos, m_b, [3, 1, 2]⟩, ⟨.zero, d2, [4]⟩] else []⟩
  set z : Fin 6 → ℝ := fun k =>
    if k = 1 ∨ k = 2 then z_hi else if k = 3 then z_G else if k = 4 then z_load else 0
  have hprod_pos : 0 < z_G * (z_hi * z_hi) := by positivity
  have ht1 : ol1Target g gL G1 (fun _ => 0) z 5 =
      (g * ((m_b : ℝ) * z_G * z_hi ^ 2)) /
        (gL + g * ((m_b : ℝ) * z_G * z_hi ^ 2 + (d1 : ℝ) * z_load)) := by
    unfold ol1Target OneLawHypergraph.signedSum OneLawHypergraph.denomSum OneLawTerm.evalProd
    simp only [G1, z, ↓reduceIte, true_or, or_true,
      show ¬((0 : Fin 6) = 1 ∨ (0 : Fin 6) = 2) by decide,
      show (0 : Fin 6) ≠ 3 by decide, show (0 : Fin 6) ≠ 4 by decide,
      show ¬((3 : Fin 6) = 1 ∨ (3 : Fin 6) = 2) by decide,
      show ¬((4 : Fin 6) = 1 ∨ (4 : Fin 6) = 2) by decide,
      show (4 : Fin 6) ≠ 3 by decide,
      abs_zero, add_zero, zero_add, zero_mul, mul_zero,
      List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
      List.sum_cons, List.sum_nil,
      show TermSign.pos.toReal = 1 from rfl, show TermSign.zero.toReal = 0 from rfl,
      one_mul, abs_of_pos hprod_pos, abs_of_pos hzl]
    ring
  have ht2 : ol1Target g gL G2 (fun _ => 0) z 5 =
      (g * ((m_b : ℝ) * z_G * z_hi ^ 2)) /
        (gL + g * ((m_b : ℝ) * z_G * z_hi ^ 2 + (d2 : ℝ) * z_load)) := by
    unfold ol1Target OneLawHypergraph.signedSum OneLawHypergraph.denomSum OneLawTerm.evalProd
    simp only [G2, z, ↓reduceIte, true_or, or_true,
      show ¬((0 : Fin 6) = 1 ∨ (0 : Fin 6) = 2) by decide,
      show (0 : Fin 6) ≠ 3 by decide, show (0 : Fin 6) ≠ 4 by decide,
      show ¬((3 : Fin 6) = 1 ∨ (3 : Fin 6) = 2) by decide,
      show ¬((4 : Fin 6) = 1 ∨ (4 : Fin 6) = 2) by decide,
      show (4 : Fin 6) ≠ 3 by decide,
      abs_zero, add_zero, zero_add, zero_mul, mul_zero,
      List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
      List.sum_cons, List.sum_nil,
      show TermSign.pos.toReal = 1 from rfl, show TermSign.zero.toReal = 0 from rfl,
      one_mul, abs_of_pos hprod_pos, abs_of_pos hzl]
    ring
  set s_gen : ℝ := (m_b : ℝ) * z_G * z_hi ^ 2
  have hs_pos : 0 < s_gen := by dsimp only [s_gen]; positivity
  have hD1_nn : 0 ≤ (d1 : ℝ) * z_load := by positivity
  have hD12 : (d1 : ℝ) * z_load < (d2 : ℝ) * z_load :=
    mul_lt_mul_of_pos_right (Nat.cast_lt.mpr hd) hzl
  have hscalar := (r86_hoarding_self_damping_strictly_increases_newcomer_headroom
    g gL s_gen ((d2 : ℝ) * z_load) ((d1 : ℝ) * z_load) hg hgL hs_pos hD1_nn hD12).1
  have ht_lt : ol1Target g gL G2 (fun _ => 0) z 5 < ol1Target g gL G1 (fun _ => 0) z 5 := by
    rw [ht1, ht2]
    exact hscalar
  have ht2_pos : 0 < ol1Target g gL G2 (fun _ => 0) z 5 := by
    rw [ht2]
    have hnum : 0 < g * s_gen := mul_pos hg hs_pos
    have hden2 : 0 < gL + g * (s_gen + (d2 : ℝ) * z_load) := by nlinarith
    exact div_pos hnum hden2
  unfold ol1Step
  have hab1 : tau < ol1Target g gL G1 (fun _ => 0) z 5 := by rwa [ht1]
  unfold shrinkTau
  rw [if_pos hab1]
  split_ifs with h_ab2 h_neg2
  · linarith
  · exfalso; linarith
  · linarith

/-- **R95_04 (Coupled `Order-2` Pipeline vs. Modular `Order-1` Team Single-Absence Dichotomy — Layer A).**
    Comparing a modular two-team architecture `G_mod` (`[0]` + `[1]`) against a tightly coupled
    `Order-2` serial architecture `G_ser` (`[0, 1]`), a single vacation (`z 0 = 0, z 1 = z_hi > 0`)
    preserves strictly positive output `0 < ol1Step` on `G_mod` while collapsing `G_ser` to `0.0`! -/
theorem r95_coupled_order2_vs_modular_order1_single_absence_dichotomy
    (g gL tau z_hi : ℝ) (m_mod m_ser : ℕ)
    (htau0 : 0 ≤ tau) (hz : 0 < z_hi)
    (hmod : tau < (g * (m_mod : ℝ) * z_hi) / (gL + g * (m_mod : ℝ) * z_hi)) :
    let G_mod : OneLawHypergraph 3 :=
      ⟨fun k => if k = (2 : Fin 3) then [⟨.pos, m_mod, [0]⟩, ⟨.pos, m_mod, [1]⟩] else []⟩
    let G_ser : OneLawHypergraph 3 :=
      ⟨fun k => if k = (2 : Fin 3) then [⟨.pos, m_ser, [0, 1]⟩] else []⟩
    let z_abs : Fin 3 → ℝ := fun k => if k = 1 then z_hi else 0
    0 < ol1Step g gL tau G_mod (fun _ => 0) z_abs 2 ∧
    ol1Step g gL tau G_ser (fun _ => 0) z_abs 2 = 0 := by
  dsimp only
  set G_mod : OneLawHypergraph 3 :=
    ⟨fun k => if k = (2 : Fin 3) then [⟨.pos, m_mod, [0]⟩, ⟨.pos, m_mod, [1]⟩] else []⟩
  set G_ser : OneLawHypergraph 3 :=
    ⟨fun k => if k = (2 : Fin 3) then [⟨.pos, m_ser, [0, 1]⟩] else []⟩
  set z_abs : Fin 3 → ℝ := fun k => if k = 1 then z_hi else 0
  refine ⟨?_, ?_⟩
  · have ht_mod : ol1Target g gL G_mod (fun _ => 0) z_abs 2 =
        (g * (m_mod : ℝ) * z_hi) / (gL + g * (m_mod : ℝ) * z_hi) := by
      unfold ol1Target OneLawHypergraph.signedSum OneLawHypergraph.denomSum OneLawTerm.evalProd
      simp only [G_mod, z_abs, ↓reduceIte, show (0 : Fin 3) ≠ 1 by decide,
        abs_zero, add_zero, zero_add, mul_zero, List.map_cons, List.map_nil,
        List.prod_cons, List.prod_nil, mul_one, List.sum_cons, List.sum_nil,
        show TermSign.pos.toReal = 1 from rfl, one_mul, abs_of_pos hz]
      ring
    unfold ol1Step
    rw [ht_mod]
    unfold shrinkTau
    rw [if_pos hmod]
    linarith
  · apply ol1Step_exactDarkRest_of_gatedTerms g gL tau htau0 G_ser (fun _ => 0) z_abs 2 rfl
    intro e he _
    simp only [G_ser, ↓reduceIte, List.mem_singleton] at he
    subst he
    exact ⟨0, by simp, by simp [z_abs]⟩

/-- **R95_05 (Two-Sided MVS Goldilocks Corridor on `OneLawHypergraph`: Under-Slack Collapse vs. Over-Training `6/11` Latch Collapse vs. Viable Band — Layer A).**
    *(Credits `OneLawSteeringFoundationsPart23.r88_cargo_cult_turnover_subseparatrix_extinction`
    and `r89_broker_horizontal_block_capture_trap`.)* On a 6-node team `OneLawHypergraph 6`
    (`0, 1, 2 = R_1, R_2, R_3` role self-latches `m_s` carrying cross-training overhead shunt `d_tr`
    from pin `3`; `4 = G_1` backup; `5 = Y` output), (a) inside the viable corridor (`m_b > 0`
    above MVS floor), single-absence `R_1 = 0` output clears `theta < ol1Step`, whereas (b) if
    cross-training overhead `d_over` exceeds the `6/11` saddle-node rim
    (`g * m_s < 4 * (gL + g * d_over * z_pin)`), the primary specialist latch `R_2` strictly
    contracts (`ol1Step ... 1 < z 1`)! -/
theorem r95_hypergraph_two_sided_mvs_goldilocks_corridor
    (g gL tau z_hi z_G z_pin theta : ℝ) (m_s m_spec m_b d_ok d_over : ℕ)
    (hg : 0 < g) (htau : 0 ≤ tau) (hms : 0 < m_s)
    (hzhi : 0 < z_hi) (hzG : 0 ≤ z_G) (hzp : 0 ≤ z_pin)
    (hmvs : theta < shrinkTau tau
      ((g * (m_b : ℝ) * z_hi ^ 2 * z_G) /
        (gL + g * ((m_b : ℝ) * z_hi ^ 2 * z_G + (d_ok : ℝ) * z_pin))))
    (hover : g * (m_s : ℝ) < 4 * (gL + g * ((d_over : ℝ) * z_pin))) :
    let G_ok : OneLawHypergraph 6 :=
      ⟨fun k =>
        if k = (1 : Fin 6) then [⟨.pos, m_s, [1, 1]⟩, ⟨.zero, d_ok, [3]⟩]
        else if k = (5 : Fin 6) then
          [⟨.pos, m_spec, [0, 1, 2]⟩, ⟨.pos, m_b, [4, 1, 2]⟩, ⟨.zero, d_ok, [3]⟩]
        else []⟩
    let G_over : OneLawHypergraph 6 :=
      ⟨fun k =>
        if k = (1 : Fin 6) then [⟨.pos, m_s, [1, 1]⟩, ⟨.zero, d_over, [3]⟩]
        else []⟩
    let z_vac : Fin 6 → ℝ := fun k =>
      if k = 1 ∨ k = 2 then z_hi else if k = 3 then z_pin else if k = 4 then z_G else 0
    theta < ol1Step g gL tau G_ok (fun _ => 0) z_vac 5 ∧
    ol1Step g gL tau G_over (fun _ => 0) z_vac 1 < z_vac 1 := by
  dsimp only
  set G_ok : OneLawHypergraph 6 :=
    ⟨fun k =>
      if k = (1 : Fin 6) then [⟨.pos, m_s, [1, 1]⟩, ⟨.zero, d_ok, [3]⟩]
      else if k = (5 : Fin 6) then
        [⟨.pos, m_spec, [0, 1, 2]⟩, ⟨.pos, m_b, [4, 1, 2]⟩, ⟨.zero, d_ok, [3]⟩]
      else []⟩
  set G_over : OneLawHypergraph 6 :=
    ⟨fun k =>
      if k = (1 : Fin 6) then [⟨.pos, m_s, [1, 1]⟩, ⟨.zero, d_over, [3]⟩]
      else []⟩
  set z_vac : Fin 6 → ℝ := fun k =>
    if k = 1 ∨ k = 2 then z_hi else if k = 3 then z_pin else if k = 4 then z_G else 0
  refine ⟨?_, ?_⟩
  · have hprod_nn : 0 ≤ z_G * (z_hi * z_hi) := mul_nonneg hzG (mul_nonneg hzhi.le hzhi.le)
    have ht_ok : ol1Target g gL G_ok (fun _ => 0) z_vac 5 =
        (g * (m_b : ℝ) * z_hi ^ 2 * z_G) /
          (gL + g * ((m_b : ℝ) * z_hi ^ 2 * z_G + (d_ok : ℝ) * z_pin)) := by
      unfold ol1Target OneLawHypergraph.signedSum OneLawHypergraph.denomSum OneLawTerm.evalProd
      simp only [G_ok, z_vac, show (5 : Fin 6) ≠ 1 by decide, ↓reduceIte, true_or, or_true,
        show ¬((0 : Fin 6) = 1 ∨ (0 : Fin 6) = 2) by decide,
        show (0 : Fin 6) ≠ 3 by decide, show (0 : Fin 6) ≠ 4 by decide,
        show ¬((3 : Fin 6) = 1 ∨ (3 : Fin 6) = 2) by decide,
        show ¬((4 : Fin 6) = 1 ∨ (4 : Fin 6) = 2) by decide,
        show (4 : Fin 6) ≠ 3 by decide,
        abs_zero, add_zero, zero_add, zero_mul, mul_zero,
        List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
        List.sum_cons, List.sum_nil,
        show TermSign.pos.toReal = 1 from rfl, show TermSign.zero.toReal = 0 from rfl,
        one_mul, abs_of_nonneg hprod_nn, abs_of_nonneg hzp]
      ring
    unfold ol1Step
    rwa [ht_ok]
  · have hz1 : z_vac 1 = z_hi := by simp [z_vac]
    have hz3 : z_vac 3 = z_pin := by simp [z_vac]
    exact r89_broker_horizontal_block_capture_trap G_over g gL tau m_s d_over 1 3
      (fun _ => 0) z_vac hg htau hms rfl (by rw [hz1]; exact hzhi) (by rw [hz3]; exact hzp)
      (by simp [G_over]) (by rw [hz3]; exact hover)

/-- **R95_06 (Bus-Factor Concentration HHI & Single-Actor Absence Collapse Theorem — Layer C).**
    For any `K`-actor team with contribution shares `p : Fin K → ℝ` summing to `1`,
    if a single bottleneck actor `a : Fin K` carries share `1 - theta_surv < p a` (`theta_surv < 1`),
    then (a) removing `a` drops remaining team output strictly below `theta_surv`, and
    (b) team Herfindahl–Hirschman Index `∑ i, (p i)^2` strictly exceeds `(1 - theta_surv)^2`. -/
theorem r95_single_actor_concentration_hhi_and_bus_factor_collapse
    {K : ℕ} (p : Fin K → ℝ) (a : Fin K) (theta_surv : ℝ)
    (hsum : ∑ i : Fin K, p i = 1)
    (hdom : 1 - theta_surv < p a) (hth1 : theta_surv < 1) :
    ∑ i ∈ Finset.univ.erase a, p i < theta_surv ∧
    (1 - theta_surv) ^ 2 < ∑ i : Fin K, (p i) ^ 2 := by
  have herase : ∑ i ∈ Finset.univ.erase a, p i + p a = 1 := by
    rw [Finset.sum_erase_add _ _ (Finset.mem_univ a), hsum]
  have h1m_pos : 0 < 1 - theta_surv := by linarith
  have hsq_lt : (1 - theta_surv) ^ 2 < (p a) ^ 2 :=
    sq_lt_sq' (by linarith) hdom
  have hrest_sq : 0 ≤ ∑ i ∈ Finset.univ.erase a, (p i) ^ 2 :=
    Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have hsplit_sq : ∑ i : Fin K, (p i) ^ 2 =
      ∑ i ∈ Finset.univ.erase a, (p i) ^ 2 + (p a) ^ 2 := by
    rw [← Finset.sum_erase_add _ (fun i => (p i) ^ 2) (Finset.mem_univ a)]
  exact ⟨by linarith, by linarith⟩

end TheiaCommunities.CommunityVeilWave1EwsLaws
