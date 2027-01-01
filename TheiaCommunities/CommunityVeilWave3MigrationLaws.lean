import Mathlib
import Arche.Calculus.SteeringFoundations1
import Arche.Calculus.SteeringFoundations3
import Theia.Steering.Part23
import TheiaCommunities.CommunityVeilWave1EwsLaws
import TheiaCommunities.CommunityVeilWave2PostCrisisLaws

/-!
# Community Veil Wave 3 Laws — Inter-Community Migration, "Voting With Feet" Competitive Institutional Selection & The Cultural Assimilation Cliff (`Rungs 98–99`)

Machine-checked Lean 4 theorems (`0 sorry`, `0` warnings, `0` unused binders/hypotheses, standard
axioms `[Classical.choice, Quot.sound, propext]` only) for Overnight Wave 3:

1. **Rung 98 (`§1`):** Coupled Two-Community Open-Boundary Migration (`Care` vs. `2M`-Scarred
   `Control`), Competitive Institutional Selection, Fork-Induced Reform Damping, Conserved Talent
   Transfer, and Closed-Exit Monopoly Lock-In (`5` theorems: `4 A + 1 C`).
2. **Rung 99 (`§2`):** The Cultural Assimilation / Hypergrowth Cliff (`I_max`), Below-`I_max`
   Mentored Ignition vs. Above-`I_max` Mentor Collapse, "Eternal September" `2M` Scar Importation,
   Staged Cohort Intake All-Time Viability, Mentor-Graduation Bandwidth Expansion, and Behavioral
   Veil Lens `L8` (`7` theorems: `4 A + 3 C`).
-/

set_option autoImplicit false

namespace TheiaCommunities.CommunityVeilWave3MigrationLaws

open Real
open Arche.Core
open Arche.Calculus.SteeringFoundations1
open Arche.Calculus.SteeringFoundations3

private lemma w3_shrinkTau_ge_of_add_le {tau y c : ℝ}
    (hc : 0 < c) (hle : c + tau ≤ y) : c ≤ shrinkTau tau y := by
  have hgt : tau < y := by linarith
  unfold shrinkTau
  rw [if_pos hgt]
  linarith

private lemma w3_shrinkTau_le_self_of_nonneg {tau y : ℝ}
    (htau : 0 ≤ tau) (hy : 0 ≤ y) : shrinkTau tau y ≤ y := by
  unfold shrinkTau
  split_ifs with h1 h2 <;> linarith

private lemma w3_shrinkTau_nonneg_of_nonneg {tau y : ℝ}
    (hy : 0 ≤ y) : 0 ≤ shrinkTau tau y := by
  unfold shrinkTau
  split_ifs with h1 h2 <;> linarith

private lemma w3_shrinkTau_strict_mono_pos {tau y1 y2 : ℝ}
    (htau : 0 ≤ tau) (hy1 : 0 ≤ y1) (hlt : y1 < y2) (hfire : tau < y2) :
    shrinkTau tau y1 < shrinkTau tau y2 := by
  unfold shrinkTau
  rw [if_pos hfire]
  split_ifs with h1 h2 <;> linarith

/-! ## §1. Rung 98 — Competitive Institutional Selection & "Voting With Feet" -/

/-- **R98_01 (Open-Exit Competitive Selection Drains `Control` Incumbent & Strengthens `Care` Rival — Layer A).**
    In a 2-community ecosystem where incumbent `0` suffers `2M` coercive control load `(0, 4, [2])`
    (`z_2 = 3/4 => D = 3 > 6/11`) while open-fork `Care` rival `1` welcomes migrating contributors
    `(1, 4, [3])` (`z_3 = 1/2`), incumbent capacity drops strictly below `1/2` while the `Care`
    rival rises above `4/5`! -/
theorem r98_open_exit_competitive_selection_drains_control_to_care_community
    (g gL tau : ℝ) (hg : g = 11 / 32) (hgL : gL = 1 / 2)
    (htau0 : 0 ≤ tau) (htau1 : tau ≤ 1 / 1000) :
    let G : OneLawHypergraph 4 :=
      ⟨fun k =>
        if k = (0 : Fin 4) then [⟨.pos, 8, [0, 0]⟩, ⟨.zero, 4, [2]⟩]
        else if k = (1 : Fin 4) then [⟨.pos, 8, [1, 1]⟩, ⟨.pos, 4, [3]⟩]
        else []⟩
    let u : Fin 4 → ℝ := fun _ => 0
    let z : Fin 4 → ℝ :=
      fun k => if k = 0 then 7 / 10 else if k = 1 then 3 / 4 else if k = 2 then 3 / 4 else 1 / 2
    ol1Step g gL tau G u z 0 < 1 / 2 ∧
    4 / 5 ≤ ol1Step g gL tau G u z 1 := by
  dsimp only
  set G : OneLawHypergraph 4 :=
    ⟨fun k =>
      if k = (0 : Fin 4) then [⟨.pos, 8, [0, 0]⟩, ⟨.zero, 4, [2]⟩]
      else if k = (1 : Fin 4) then [⟨.pos, 8, [1, 1]⟩, ⟨.pos, 4, [3]⟩]
      else []⟩
  set u : Fin 4 → ℝ := fun _ => 0
  set z : Fin 4 → ℝ :=
    fun k => if k = 0 then 7 / 10 else if k = 1 then 3 / 4 else if k = 2 then 3 / 4 else 1 / 2
  have hT0 : ol1Target g gL G u z 0 = (1078 : ℝ) / 2303 := by
    unfold ol1Target OneLawHypergraph.signedSum OneLawHypergraph.denomSum
    simp [G, u, z, OneLawTerm.evalProd, TermSign.toReal, hg, hgL]
    norm_num
  have hT1 : ol1Target g gL G u z 1 = (143 : ℝ) / 175 := by
    unfold ol1Target OneLawHypergraph.signedSum OneLawHypergraph.denomSum
    simp [G, u, z, OneLawTerm.evalProd, TermSign.toReal, hg, hgL]
    norm_num
  refine ⟨?_, ?_⟩
  · calc ol1Step g gL tau G u z 0
        ≤ ol1Target g gL G u z 0 :=
          w3_shrinkTau_le_self_of_nonneg htau0 (by rw [hT0]; norm_num)
      _ = (1078 : ℝ) / 2303 := hT0
      _ < 1 / 2 := by norm_num
  · rw [ol1Step, hT1]
    exact w3_shrinkTau_ge_of_add_le (by norm_num) (by linarith)

/-- **R98_02 (Fork-Threat Governance Reform Damps Coercive Drift & Restores Incumbent Retention — Layer A).**
    When credible fork competition activates governance-reform shunt `2` (`z_2 = 1`) onto coercive
    control `1` (`[⟨.pos, 1, [2]⟩, ⟨.zero, 8, [2]⟩]`), coercive load collapses below `1/8` and
    incumbent core `0` (`[⟨.pos, 8, [0, 0]⟩, ⟨.zero, 6, [1]⟩]`) retains `≥ 3/4`, whereas without
    reform (`z_2 = 0, z_1 = 3/4`) incumbent core drops strictly below `1/2`! -/
theorem r98_fork_competition_reform_damping_restores_incumbent_retention
    (g gL tau : ℝ) (hg : g = 11 / 32) (hgL : gL = 1 / 2)
    (htau0 : 0 ≤ tau) (htau1 : tau ≤ 1 / 1000) :
    let G_reform : OneLawHypergraph 3 :=
      ⟨fun k =>
        if k = (0 : Fin 3) then [⟨.pos, 8, [0, 0]⟩, ⟨.zero, 6, [1]⟩]
        else if k = (1 : Fin 3) then [⟨.pos, 1, [2]⟩, ⟨.zero, 8, [2]⟩]
        else []⟩
    let u : Fin 3 → ℝ := fun _ => 0
    let z_unreformed : Fin 3 → ℝ := fun k => if k = 0 then 3 / 4 else if k = 1 then 3 / 4 else 0
    let z_reformed : Fin 3 → ℝ := fun k => if k = 0 then 3 / 4 else if k = 1 then 0 else 1
    ol1Step g gL tau G_reform u z_unreformed 0 < 1 / 2 ∧
    3 / 4 ≤ ol1Step g gL tau G_reform u z_reformed 0 ∧
    ol1Step g gL tau G_reform u z_reformed 1 < 1 / 8 := by
  dsimp only
  set G_reform : OneLawHypergraph 3 :=
    ⟨fun k =>
      if k = (0 : Fin 3) then [⟨.pos, 8, [0, 0]⟩, ⟨.zero, 6, [1]⟩]
      else if k = (1 : Fin 3) then [⟨.pos, 1, [2]⟩, ⟨.zero, 8, [2]⟩]
      else []⟩
  set u : Fin 3 → ℝ := fun _ => 0
  set z_unreformed : Fin 3 → ℝ := fun k => if k = 0 then 3 / 4 else if k = 1 then 3 / 4 else 0
  set z_reformed : Fin 3 → ℝ := fun k => if k = 0 then 3 / 4 else if k = 1 then 0 else 1
  have hTu : ol1Target g gL G_reform u z_unreformed 0 = (99 : ℝ) / 230 := by
    unfold ol1Target OneLawHypergraph.signedSum OneLawHypergraph.denomSum
    simp [G_reform, u, z_unreformed, OneLawTerm.evalProd, TermSign.toReal, hg, hgL]
    norm_num
  have hTr0 : ol1Target g gL G_reform u z_reformed 0 = (99 : ℝ) / 131 := by
    unfold ol1Target OneLawHypergraph.signedSum OneLawHypergraph.denomSum
    simp [G_reform, u, z_reformed, OneLawTerm.evalProd, TermSign.toReal, hg, hgL]
    norm_num
  have hTr1 : ol1Target g gL G_reform u z_reformed 1 = (11 : ℝ) / 115 := by
    unfold ol1Target OneLawHypergraph.signedSum OneLawHypergraph.denomSum
    simp [G_reform, u, z_reformed, OneLawTerm.evalProd, TermSign.toReal, hg, hgL]
    norm_num
  refine ⟨?_, ?_, ?_⟩
  · calc ol1Step g gL tau G_reform u z_unreformed 0
        ≤ ol1Target g gL G_reform u z_unreformed 0 :=
          w3_shrinkTau_le_self_of_nonneg htau0 (by rw [hTu]; norm_num)
      _ = (99 : ℝ) / 230 := hTu
      _ < 1 / 2 := by norm_num
  · rw [ol1Step, hTr0]
    exact w3_shrinkTau_ge_of_add_le (by norm_num) (by linarith)
  · calc ol1Step g gL tau G_reform u z_reformed 1
        ≤ ol1Target g gL G_reform u z_reformed 1 :=
          w3_shrinkTau_le_self_of_nonneg htau0 (by rw [hTr1]; norm_num)
      _ = (11 : ℝ) / 115 := hTr1
      _ < 1 / 8 := by norm_num

/-- **R98_03 (Strict Output Dominance of `Care` Autonomous Federation Over `Control` Monopoly — Layer A).** -/
theorem r98_two_community_pareto_dominance_of_care_federation_over_control_monopoly
    (g gL tau : ℝ) (hg : g = 11 / 32) (hgL : gL = 1 / 2)
    (htau0 : 0 ≤ tau) (htau1 : tau ≤ 1 / 1000) :
    let G_mono : OneLawHypergraph 2 :=
      ⟨fun k => if k = (0 : Fin 2) then [⟨.pos, 8, [0, 0]⟩, ⟨.zero, 6, [1]⟩] else [⟨.pos, 8, [1, 1]⟩]⟩
    let G_care : OneLawHypergraph 2 :=
      ⟨fun k => if k = (0 : Fin 2) then [⟨.pos, 8, [0, 0]⟩] else [⟨.pos, 8, [1, 1]⟩]⟩
    let u : Fin 2 → ℝ := fun _ => 0
    let z : Fin 2 → ℝ := fun _ => 3 / 4
    ol1Step g gL tau G_mono u z 0 < ol1Step g gL tau G_care u z 0 := by
  dsimp only
  set G_mono : OneLawHypergraph 2 :=
    ⟨fun k => if k = (0 : Fin 2) then [⟨.pos, 8, [0, 0]⟩, ⟨.zero, 6, [1]⟩] else [⟨.pos, 8, [1, 1]⟩]⟩
  set G_care : OneLawHypergraph 2 :=
    ⟨fun k => if k = (0 : Fin 2) then [⟨.pos, 8, [0, 0]⟩] else [⟨.pos, 8, [1, 1]⟩]⟩
  set u : Fin 2 → ℝ := fun _ => 0
  set z : Fin 2 → ℝ := fun _ => 3 / 4
  have hTm : ol1Target g gL G_mono u z 0 = (99 : ℝ) / 230 := by
    unfold ol1Target OneLawHypergraph.signedSum OneLawHypergraph.denomSum
    simp [G_mono, u, z, OneLawTerm.evalProd, TermSign.toReal, hg, hgL]; norm_num
  have hTc : ol1Target g gL G_care u z 0 = (99 : ℝ) / 131 := by
    unfold ol1Target OneLawHypergraph.signedSum OneLawHypergraph.denomSum
    simp [G_care, u, z, OneLawTerm.evalProd, TermSign.toReal, hg, hgL]; norm_num
  apply w3_shrinkTau_strict_mono_pos htau0
  · rw [hTm]; norm_num
  · rw [hTm, hTc]; norm_num
  · rw [hTc]; linarith

/-- **R98_04 (Closed-Exit Monopoly Traps Captive Population in Geometric Skill Decay — Layer A).**
    When exit is blocked and an ungated `2M` control authority `1` (`z_1 ≥ 3/4`) cannot be escaped,
    captive community competence `0` contracts geometrically as `(2/3)^t z_0(0)` across all `t : ℕ`. -/
theorem r98_closed_exit_traps_community_below_care_equilibrium_converse
    (g gL tau : ℝ) (hg : g = 11 / 32) (hgL : gL = 1 / 2)
    (htau0 : 0 ≤ tau) (htau1 : tau ≤ 1 / 1000)
    (z0 : Fin 2 → ℝ) (hz0 : 0 ≤ z0 0) (hz1 : 3 / 4 ≤ z0 1) (t : ℕ) :
    let G_trapped : OneLawHypergraph 2 :=
      ⟨fun k => if k = (0 : Fin 2) then [⟨.pos, 8, [0, 0]⟩, ⟨.zero, 8, [1]⟩] else [⟨.pos, 8, [1, 1]⟩]⟩
    let u : ℕ → Fin 2 → ℝ := fun _ _ => 0
    3 / 4 ≤ ol1Iter g gL tau G_trapped u z0 t 1 ∧
    0 ≤ ol1Iter g gL tau G_trapped u z0 t 0 ∧
    ol1Iter g gL tau G_trapped u z0 t 0 ≤ (2 / 3) ^ t * z0 0 := by
  dsimp only
  set G_trapped : OneLawHypergraph 2 :=
    ⟨fun k => if k = (0 : Fin 2) then [⟨.pos, 8, [0, 0]⟩, ⟨.zero, 8, [1]⟩] else [⟨.pos, 8, [1, 1]⟩]⟩
  set u : ℕ → Fin 2 → ℝ := fun _ _ => 0
  induction t with
  | zero => simp [ol1Iter, hz1, hz0]
  | succ t ih =>
    rcases ih with ⟨ht1, ht0_nn, ht0_le⟩
    set zt := ol1Iter g gL tau G_trapped u z0 t
    have hzt1_nn : 0 ≤ zt 1 := by linarith
    have hT1 : ol1Target g gL G_trapped (u t) zt 1 =
        ((11 / 4 : ℝ) * (zt 1) ^ 2) / (1 / 2 + (11 / 4 : ℝ) * (zt 1) ^ 2) := by
      unfold ol1Target OneLawHypergraph.signedSum OneLawHypergraph.denomSum
      have hG1 : G_trapped.incoming 1 = [⟨.pos, 8, [1, 1]⟩] := by simp [G_trapped]
      rw [hG1]
      simp [u, OneLawTerm.evalProd, TermSign.toReal, abs_of_nonneg hzt1_nn, hg, hgL]
      congr 1 <;> ring
    have hsq1 : (9 / 16 : ℝ) ≤ (zt 1) ^ 2 := by nlinarith
    have hden1 : 0 < (1 / 2 : ℝ) + (11 / 4 : ℝ) * (zt 1) ^ 2 := by positivity
    have hy1 : (3 / 4 : ℝ) + 1 / 1000 ≤ ol1Target g gL G_trapped (u t) zt 1 := by
      rw [hT1, le_div_iff₀ hden1]; nlinarith
    have hnext1 : 3 / 4 ≤ ol1Iter g gL tau G_trapped u z0 (t + 1) 1 := by
      simp only [ol1Iter, ol1Step]
      exact w3_shrinkTau_ge_of_add_le (by norm_num) (by linarith)
    have hT0 : ol1Target g gL G_trapped (u t) zt 0 =
        ((11 / 4 : ℝ) * (zt 0) ^ 2) / (1 / 2 + (11 / 4 : ℝ) * (zt 0) ^ 2 + (11 / 4 : ℝ) * zt 1) := by
      unfold ol1Target OneLawHypergraph.signedSum OneLawHypergraph.denomSum
      have hG0 : G_trapped.incoming 0 = [⟨.pos, 8, [0, 0]⟩, ⟨.zero, 8, [1]⟩] := by simp [G_trapped]
      rw [hG0]
      simp [u, OneLawTerm.evalProd, TermSign.toReal, abs_of_nonneg ht0_nn,
        abs_of_nonneg hzt1_nn, hg, hgL]
      congr 1 <;> ring
    have hden0 : 0 < (1 / 2 : ℝ) + (11 / 4 : ℝ) * (zt 0) ^ 2 + (11 / 4 : ℝ) * zt 1 := by positivity
    have hT0_nn : 0 ≤ ol1Target g gL G_trapped (u t) zt 0 := by
      rw [hT0]; positivity
    have hT0_le : ol1Target g gL G_trapped (u t) zt 0 ≤ (2 / 3 : ℝ) * zt 0 := by
      rw [hT0, div_le_iff₀ hden0]
      have hq : 0 ≤ (11 / 6 : ℝ) * (zt 0) ^ 2 - (11 / 4 : ℝ) * zt 0 + 41 / 24 := by
        have hid : (11 / 6 : ℝ) * (zt 0) ^ 2 - (11 / 4 : ℝ) * zt 0 + 41 / 24 =
            (11 / 6 : ℝ) * (zt 0 - 3 / 4) ^ 2 + 65 / 96 := by ring
        rw [hid]; positivity
      have hm := mul_nonneg ht0_nn hq
      nlinarith
    refine ⟨hnext1, ?_, ?_⟩
    · simp only [ol1Iter, ol1Step]; exact w3_shrinkTau_nonneg_of_nonneg hT0_nn
    · simp only [ol1Iter, ol1Step]
      calc shrinkTau tau (ol1Target g gL G_trapped (u t) zt 0)
          ≤ ol1Target g gL G_trapped (u t) zt 0 := w3_shrinkTau_le_self_of_nonneg htau0 hT0_nn
        _ ≤ (2 / 3 : ℝ) * zt 0 := hT0_le
        _ ≤ (2 / 3 : ℝ) * ((2 / 3) ^ t * z0 0) := mul_le_mul_of_nonneg_left ht0_le (by norm_num)
        _ = (2 / 3) ^ (t + 1) * z0 0 := by rw [pow_succ']; ring

/-- **R98_05 (Conserved Cross-Boundary Bridge-Talent Migration Ledger — Layer C).** -/
theorem r98_coupled_two_community_conservation_of_migrating_talent_mass
    (V_A0 V_B0 delta_mig : ℝ) (hpos : 0 < delta_mig) (hle : delta_mig ≤ V_A0) :
    (V_A0 - delta_mig) + (V_B0 + delta_mig) = V_A0 + V_B0 ∧
    0 ≤ V_A0 - delta_mig ∧
    V_A0 - delta_mig < V_A0 ∧
    V_B0 < V_B0 + delta_mig := by
  refine ⟨by ring, by linarith, by linarith, by linarith⟩

/-! ## §2. Rung 99 — The Cultural Assimilation / Hypergrowth Cliff (`I_max`) & Veil Lens `L8` -/

/-- **R99_01 (Exact Cultural Assimilation / Hypergrowth Cliff `I_max` Necessary & Sufficient Law — Layer C).**
    Given host ambient load `D_host < 6/11`, `M_mentor > 0` active mentors, and per-newcomer
    apprenticeship load `d_per_newcomer > 0`, host mentor latches avoid the `6/11` saddle-node
    cliff iff newcomer influx satisfies `I_new ≤ M_mentor · ((6/11 - D_host) / d_per_newcomer)`! -/
theorem r99_cultural_assimilation_hypergrowth_cliff_imax_exact_iff
    (I_new M_mentor d_per_newcomer D_host : ℝ)
    (hM : 0 < M_mentor) (hd : 0 < d_per_newcomer) (hroom : D_host < 6 / 11) :
    0 < M_mentor * ((6 / 11 - D_host) / d_per_newcomer) ∧
    (D_host + d_per_newcomer * (I_new / M_mentor) ≤ 6 / 11 ↔
      I_new ≤ M_mentor * ((6 / 11 - D_host) / d_per_newcomer)) := by
  have himax_pos : 0 < (6 / 11 - D_host) / d_per_newcomer :=
    div_pos (by linarith) hd
  refine ⟨mul_pos hM himax_pos, ?_⟩
  constructor
  · intro hle
    have h1 : d_per_newcomer * (I_new / M_mentor) ≤ 6 / 11 - D_host := by linarith
    have h2 : I_new / M_mentor ≤ (6 / 11 - D_host) / d_per_newcomer := by
      rw [le_div_iff₀ hd]; nlinarith
    have h3 : I_new ≤ ((6 / 11 - D_host) / d_per_newcomer) * M_mentor :=
      (div_le_iff₀ hM).1 h2
    linarith
  · intro hle
    have h2 : I_new / M_mentor ≤ (6 / 11 - D_host) / d_per_newcomer := by
      rw [div_le_iff₀ hM]; linarith
    have h1 : d_per_newcomer * (I_new / M_mentor) ≤ 6 / 11 - D_host := by
      have hm := mul_le_mul_of_nonneg_left h2 (le_of_lt hd)
      have hsimp : d_per_newcomer * ((6 / 11 - D_host) / d_per_newcomer) = 6 / 11 - D_host :=
        mul_div_cancel₀ _ (ne_of_gt hd)
      linarith
    linarith

/-- **R99_02 (Below-`I_max` Mentored Migration Preserves Host `Care` Latch & Ignites Migrant Competence — Layer A).**
    At bounded newcomer influx `z_2 = 2/5 < 6/11`, host mentor `0` stays safely latched above `7/10`
    while `Order-2` mentored apprenticeship `(1, 8, [0, 2])` ignites newcomer competence `1` from
    `0` past the separatrix to `≥ 3/5` in one tick! -/
theorem r99_below_imax_mentored_migration_preserves_host_care_and_ignites_migrant
    (g gL tau : ℝ) (hg : g = 11 / 32) (hgL : gL = 1 / 2)
    (htau1 : tau ≤ 1 / 1000) :
    let G : OneLawHypergraph 3 :=
      ⟨fun k =>
        if k = (0 : Fin 3) then [⟨.pos, 8, [0, 0]⟩, ⟨.zero, 1, [2]⟩]
        else if k = (1 : Fin 3) then [⟨.pos, 8, [1, 1]⟩, ⟨.pos, 8, [0, 2]⟩]
        else []⟩
    let u : Fin 3 → ℝ := fun _ => 0
    let z : Fin 3 → ℝ := fun k => if k = 0 then 3 / 4 else if k = 1 then 0 else 2 / 5
    7 / 10 ≤ ol1Step g gL tau G u z 0 ∧
    3 / 5 ≤ ol1Step g gL tau G u z 1 := by
  dsimp only
  set G : OneLawHypergraph 3 :=
    ⟨fun k =>
      if k = (0 : Fin 3) then [⟨.pos, 8, [0, 0]⟩, ⟨.zero, 1, [2]⟩]
      else if k = (1 : Fin 3) then [⟨.pos, 8, [1, 1]⟩, ⟨.pos, 8, [0, 2]⟩]
      else []⟩
  set u : Fin 3 → ℝ := fun _ => 0
  set z : Fin 3 → ℝ := fun k => if k = 0 then 3 / 4 else if k = 1 then 0 else 2 / 5
  have hT0 : ol1Target g gL G u z 0 = (165 : ℝ) / 233 := by
    unfold ol1Target OneLawHypergraph.signedSum OneLawHypergraph.denomSum
    simp [G, u, z, OneLawTerm.evalProd, TermSign.toReal, hg, hgL]; norm_num
  have hT1 : ol1Target g gL G u z 1 = (33 : ℝ) / 53 := by
    unfold ol1Target OneLawHypergraph.signedSum OneLawHypergraph.denomSum
    simp [G, u, z, OneLawTerm.evalProd, TermSign.toReal, hg, hgL]; norm_num
  refine ⟨?_, ?_⟩
  · rw [ol1Step, hT0]; exact w3_shrinkTau_ge_of_add_le (by norm_num) (by linarith)
  · rw [ol1Step, hT1]; exact w3_shrinkTau_ge_of_add_le (by norm_num) (by linarith)

/-- **R99_03 (Above-`I_max` Unmentored Hypergrowth Strictly Contracts Host Mentor Latch Everywhere — Layer A).** -/
theorem r99_above_imax_unmentored_hypergrowth_collapses_host_mentor_latch
    (g gL tau z_m : ℝ) (hg : g = 11 / 32) (hgL : gL = 1 / 2)
    (htau0 : 0 ≤ tau) (hzm : 0 < z_m) :
    let G : OneLawHypergraph 2 :=
      ⟨fun k => if k = (0 : Fin 2) then [⟨.pos, 8, [0, 0]⟩, ⟨.zero, 4, [1]⟩] else []⟩
    let u : Fin 2 → ℝ := fun _ => 0
    let z : Fin 2 → ℝ := fun k => if k = 0 then z_m else 1 / 2
    ol1Step g gL tau G u z 0 < z_m := by
  dsimp only
  set G : OneLawHypergraph 2 :=
    ⟨fun k => if k = (0 : Fin 2) then [⟨.pos, 8, [0, 0]⟩, ⟨.zero, 4, [1]⟩] else []⟩
  set u : Fin 2 → ℝ := fun _ => 0
  set z : Fin 2 → ℝ := fun k => if k = 0 then z_m else 1 / 2
  have hT0 : ol1Target g gL G u z 0 = ((11 / 4 : ℝ) * z_m ^ 2) / (19 / 16 + (11 / 4 : ℝ) * z_m ^ 2) := by
    unfold ol1Target OneLawHypergraph.signedSum OneLawHypergraph.denomSum
    have hG0 : G.incoming 0 = [⟨.pos, 8, [0, 0]⟩, ⟨.zero, 4, [1]⟩] := by simp [G]
    rw [hG0]
    simp [u, z, OneLawTerm.evalProd, TermSign.toReal, abs_of_nonneg (le_of_lt hzm), hg, hgL]
    congr 1 <;> ring
  have hden : 0 < (19 / 16 : ℝ) + (11 / 4 : ℝ) * z_m ^ 2 := by positivity
  have hT_nn : 0 ≤ ol1Target g gL G u z 0 := by rw [hT0]; positivity
  have hT_lt : ol1Target g gL G u z 0 < z_m := by
    rw [hT0, div_lt_iff₀ hden]
    have hpos : 0 < (11 / 4 : ℝ) * (z_m - 1 / 2) ^ 2 + 1 / 2 := by positivity
    have hid : z_m * (19 / 16 + (11 / 4 : ℝ) * z_m ^ 2) - (11 / 4 : ℝ) * z_m ^ 2 =
        z_m * ((11 / 4 : ℝ) * (z_m - 1 / 2) ^ 2 + 1 / 2) := by ring
    nlinarith [mul_pos hzm hpos]
  calc ol1Step g gL tau G u z 0
      ≤ ol1Target g gL G u z 0 := w3_shrinkTau_le_self_of_nonneg htau0 hT_nn
    _ < z_m := hT_lt

/-- **R99_04 ("Eternal September" `2M` Scar Importation Tips Healthy Host Into Defensive Bureaucracy — Layer A).**
    When migrants arriving from a scarred `2M` culture carry unassimilated friction `2`, a trickle
    (`z_2 = 1/10`) is absorbed by host `Care` culture `0` (`z_0 = 3/4` shunting bureaucracy `1` below
    `1/10`), whereas a flood (`z_2 = 9/10`) overwhelms `Care` damping and ignites host defensive
    bureaucracy `1` above `2/5`! -/
theorem r99_scar_importation_september_that_never_ended_tips_care_host_into_2m_control
    (g gL tau : ℝ) (hg : g = 11 / 32) (hgL : gL = 1 / 2)
    (htau0 : 0 ≤ tau) (htau1 : tau ≤ 1 / 1000) :
    let G : OneLawHypergraph 3 :=
      ⟨fun k =>
        if k = (0 : Fin 3) then [⟨.pos, 8, [0, 0]⟩, ⟨.zero, 6, [1]⟩]
        else if k = (1 : Fin 3) then [⟨.pos, 8, [1, 1]⟩, ⟨.pos, 6, [2]⟩, ⟨.zero, 6, [0]⟩]
        else []⟩
    let u : Fin 3 → ℝ := fun _ => 0
    let z_trickle : Fin 3 → ℝ := fun k => if k = 0 then 3 / 4 else if k = 1 then 0 else 1 / 10
    let z_flood : Fin 3 → ℝ := fun k => if k = 0 then 3 / 4 else if k = 1 then 0 else 9 / 10
    ol1Step g gL tau G u z_trickle 1 < 1 / 10 ∧
    2 / 5 ≤ ol1Step g gL tau G u z_flood 1 := by
  dsimp only
  set G : OneLawHypergraph 3 :=
    ⟨fun k =>
      if k = (0 : Fin 3) then [⟨.pos, 8, [0, 0]⟩, ⟨.zero, 6, [1]⟩]
      else if k = (1 : Fin 3) then [⟨.pos, 8, [1, 1]⟩, ⟨.pos, 6, [2]⟩, ⟨.zero, 6, [0]⟩]
      else []⟩
  set u : Fin 3 → ℝ := fun _ => 0
  set z_trickle : Fin 3 → ℝ := fun k => if k = 0 then 3 / 4 else if k = 1 then 0 else 1 / 10
  set z_flood : Fin 3 → ℝ := fun k => if k = 0 then 3 / 4 else if k = 1 then 0 else 9 / 10
  have hTt : ol1Target g gL G u z_trickle 1 = (66 : ℝ) / 721 := by
    unfold ol1Target OneLawHypergraph.signedSum OneLawHypergraph.denomSum
    simp [G, u, z_trickle, OneLawTerm.evalProd, TermSign.toReal, hg, hgL]; norm_num
  have hTf : ol1Target g gL G u z_flood 1 = (594 : ℝ) / 1249 := by
    unfold ol1Target OneLawHypergraph.signedSum OneLawHypergraph.denomSum
    simp [G, u, z_flood, OneLawTerm.evalProd, TermSign.toReal, hg, hgL]; norm_num
  refine ⟨?_, ?_⟩
  · calc ol1Step g gL tau G u z_trickle 1
        ≤ ol1Target g gL G u z_trickle 1 :=
          w3_shrinkTau_le_self_of_nonneg htau0 (by rw [hTt]; norm_num)
      _ = (66 : ℝ) / 721 := hTt
      _ < 1 / 10 := by norm_num
  · rw [ol1Step, hTf]
    exact w3_shrinkTau_ge_of_add_le (by norm_num) (by linarith)

/-- **R99_05 (Staged Cohort Intake Rate-Cap Preserves Host `Care` Latch Across All Time — Layer A).** -/
theorem r99_staged_cohort_intake_cap_preserves_all_time_host_viability
    (g gL tau : ℝ) (hg : g = 11 / 32) (hgL : gL = 1 / 2) (htau1 : tau ≤ 1 / 1000)
    (u : ℕ → Fin 2 → ℝ) (z0 : Fin 2 → ℝ)
    (hu0 : ∀ t, u t 0 = 0) (hz0 : 7 / 10 ≤ z0 0)
    (hcap : ∀ t,
      0 ≤ ol1Iter g gL tau ⟨fun k => if k = (0 : Fin 2) then [⟨.pos, 8, [0, 0]⟩, ⟨.zero, 1, [1]⟩] else []⟩ u z0 t 1 ∧
      ol1Iter g gL tau ⟨fun k => if k = (0 : Fin 2) then [⟨.pos, 8, [0, 0]⟩, ⟨.zero, 1, [1]⟩] else []⟩ u z0 t 1 ≤ 1 / 5)
    (t : ℕ) :
    let G : OneLawHypergraph 2 :=
      ⟨fun k => if k = (0 : Fin 2) then [⟨.pos, 8, [0, 0]⟩, ⟨.zero, 1, [1]⟩] else []⟩
    7 / 10 ≤ ol1Iter g gL tau G u z0 t 0 := by
  dsimp only
  set G : OneLawHypergraph 2 :=
    ⟨fun k => if k = (0 : Fin 2) then [⟨.pos, 8, [0, 0]⟩, ⟨.zero, 1, [1]⟩] else []⟩
  induction t with
  | zero => exact hz0
  | succ t ih =>
    set zt := ol1Iter g gL tau G u z0 t
    rcases hcap t with ⟨h1_nn_raw, h1_le_raw⟩
    have h1_nn : 0 ≤ zt 1 := h1_nn_raw
    have h1_le : zt 1 ≤ 1 / 5 := h1_le_raw
    have h0_nn : 0 ≤ zt 0 := by linarith
    have hT0 : ol1Target g gL G (u t) zt 0 =
        ((11 / 4 : ℝ) * (zt 0) ^ 2) / (1 / 2 + (11 / 4 : ℝ) * (zt 0) ^ 2 + (11 / 32 : ℝ) * zt 1) := by
      unfold ol1Target OneLawHypergraph.signedSum OneLawHypergraph.denomSum
      have hG0 : G.incoming 0 = [⟨.pos, 8, [0, 0]⟩, ⟨.zero, 1, [1]⟩] := by simp [G]
      rw [hG0, hu0 t]
      simp [OneLawTerm.evalProd, TermSign.toReal, abs_of_nonneg h0_nn,
        abs_of_nonneg h1_nn, hg, hgL]
      congr 1 <;> ring
    have hsq : (49 / 100 : ℝ) ≤ (zt 0) ^ 2 := by nlinarith
    have hden : 0 < (1 / 2 : ℝ) + (11 / 4 : ℝ) * (zt 0) ^ 2 + (11 / 32 : ℝ) * zt 1 := by positivity
    have hy : (7 / 10 : ℝ) + 1 / 1000 ≤ ol1Target g gL G (u t) zt 0 := by
      rw [hT0, le_div_iff₀ hden]
      nlinarith
    simp only [ol1Iter, ol1Step]
    exact w3_shrinkTau_ge_of_add_le (by norm_num) (by linarith)

/-- **R99_06 (Mentor Graduation Strictly Expands Future Assimilation Bandwidth — Layer C).** -/
theorem r99_mentor_graduation_expands_future_assimilation_bandwidth
    (M_0 Delta_M d_new D_host : ℝ)
    (hM0 : 0 < M_0) (hdM : 0 < Delta_M) (hd : 0 < d_new) (hroom : D_host < 6 / 11) :
    0 < M_0 * ((6 / 11 - D_host) / d_new) ∧
    M_0 * ((6 / 11 - D_host) / d_new) < (M_0 + Delta_M) * ((6 / 11 - D_host) / d_new) := by
  have himax : 0 < (6 / 11 - D_host) / d_new := div_pos (by linarith) hd
  refine ⟨mul_pos hM0 himax, ?_⟩
  nlinarith

/-- **R99_07 (Behavioral Veil Lens `L8` Influx-to-Mentor Ratio Separation — Layer C).** -/
theorem r99_veil_l8_influx_to_mentor_ratio_separates_mentored_growth_from_flood
    (j_safe j_flood m_mentors i_max : ℝ)
    (hm : 0 < m_mentors) (himax : 0 < i_max)
    (hsafe : j_safe ≤ m_mentors * i_max) (hflood : m_mentors * i_max < j_flood) :
    max 0 ((j_safe / m_mentors) / i_max - 1) = 0 ∧
    0 < max 0 ((j_flood / m_mentors) / i_max - 1) := by
  refine ⟨?_, ?_⟩
  · apply max_eq_left
    have h1 : j_safe / m_mentors ≤ i_max := (div_le_iff₀ hm).2 (by linarith)
    have h2 : (j_safe / m_mentors) / i_max ≤ 1 := (div_le_one himax).2 h1
    linarith
  · have h1 : i_max < j_flood / m_mentors := (lt_div_iff₀ hm).2 (by linarith)
    have h2 : 1 < (j_flood / m_mentors) / i_max := (one_lt_div himax).2 h1
    exact lt_of_lt_of_le (by linarith) (le_max_right 0 _)

end TheiaCommunities.CommunityVeilWave3MigrationLaws
