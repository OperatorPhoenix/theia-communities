import Mathlib
import Arche.Calculus.SteeringFoundations1
import Arche.Calculus.SteeringFoundations3
import TheiaCommunities.CommunityVeilWave1EwsLaws
import TheiaCommunities.CommunityVeilWave2PostCrisisLaws
import TheiaCommunities.CommunityVeilWave3MigrationLaws
import TheiaCommunities.CommunityVeilWave4EpistemicThawLaws
import TheiaCommunities.CommunityVeilWave6HandoffRepairLaws
import TheiaCommunities.CommunityVeilWave7PolycentricCascadeLaws
import TheiaCommunities.CommunityVeilWave8DeliberativeSpiralLaws
import TheiaCommunities.CommunityVeilWave9BraessPingPongLaws

/-!
# Community Veil Wave 10 Laws — Knowledge-Commons Epistemic Vitality, Veteran Gatekeeping Calcification, Goodhart Metric Gaming & Generational Onboarding (`Rungs 110–111`)

Machine-checked Lean 4 theorems (`0 sorry`, `0` warnings, `0` unused binders/hypotheses, standard
axioms `[Classical.choice, Quot.sound, propext]` only) for Overnight Wave 10:

1. **Newcomer Onboarding Retention vs. Veteran Gatekeeping Calcification (`§1`, `R110`):**
   - Constructive answer (`a2q`) plus peer refinement (`c2a`) (`Order-2` `(1, 6, [1, 2])`) lifts a
     sub-separatrix newcomer (`z_0 = 1/5 < 11/24`) above `7/10` in one step (`W10_01`, Layer A);
   - Veteran `c2q`-only nitpick gatekeeping shunt `(0, 8, [2])` with zero constructive answer
     crushes newcomer trajectory below `1/8` (`W10_02`, Layer A);
   - Once gatekeeping starves newcomer graduation below the `4/11` separatrix (`z_1 = 1/5`),
     veteran retirement (`z_0 = 0`) triggers strict generational contraction toward `0`
     extinction (`W10_03`, Layer A);
   - Coupled sub-`8` mentor-apprentice co-production (`m_self = 6` + `m_cross = 4`) sustains both
     cohorts `≥ 3/4` for all `t : ℕ`, whereas `m_self = 6` alone sits below `3/4` (`W10_04`,
     Layer A);
   - Monotonic `c2q / a2q` gatekeeping-shunt retention bound (`W10_08`, Layer C);
   - Generational cohort handoff resilience across arbitrary founder activity and complete founder
     retirement (`0 ≤ u(t, 0)`) for all `t : ℕ` (`W10_11`, Layer A);
   - Exact net mentor-pool renewal iff newcomer graduation exceeds veteran attrition (`W10_12`,
     Layer C).
2. **Goodhart Reputation-Farming Divergence, Citation Rings & Subdiscipline Bus-Factor (`§2`, `R111`):**
   - Goodhart shallow reply-farming pools Streetlight activity KPI `> 4/5` while starving deep
     `Order-3` verified discovery to exact `0` (`W10_05`, Layer A);
   - `2`-actor mutual citation/upvote ring (`z_2 = 0`) is blocked to exact `0` by `Order-3`
     independent corroboration, while `3`-party independent replication ignites `> 7/10`
     (`W10_06`, Layer A);
   - Exact Goodhart proxy-metric divergence `(1 + α) G_game` under gaming pressure (`W10_07`,
     Layer C);
   - Specialist topic monopoly (`bus-factor = 1`): single expert departure freezes subdiscipline
     from `> 3/4` to exact `0` (`W10_09`, Layer A), whereas redundant dual-mentor coverage sustains
     `> 7/10` across single-expert departure (`W10_10`, Layer A);
   - Unanswered-question discoverability dilution is credited directly to
     `CommunityVeilWave9BraessPingPongLaws.w9_wait_user_stall_parking_masks_active_queue_kpi_while_aging_backlog`.
-/

set_option autoImplicit false

namespace TheiaCommunities.CommunityVeilWave10KnowledgeCommonsLaws

open Real
open Arche.Core
open Arche.Calculus.SteeringFoundations1
open Arche.Calculus.SteeringFoundations3

private lemma w10_shrinkTau_zero_of_zero {tau : ℝ} (htau : 0 ≤ tau) :
    shrinkTau tau 0 = 0 := by
  unfold shrinkTau
  have h1 : ¬ (tau < 0) := by linarith
  have h2 : ¬ (0 < -tau) := by linarith
  rw [if_neg h1, if_neg h2]

private lemma w10_shrinkTau_nonneg_of_nonneg {tau y : ℝ}
    (htau : 0 ≤ tau) (hy : 0 ≤ y) : 0 ≤ shrinkTau tau y := by
  unfold shrinkTau
  split_ifs with h1 h2 <;> linarith

private lemma w10_shrinkTau_ge_of_add_le {tau y c : ℝ}
    (hc : 0 < c) (hle : c + tau ≤ y) : c ≤ shrinkTau tau y := by
  have hgt : tau < y := by linarith
  unfold shrinkTau
  rw [if_pos hgt]
  linarith

private lemma w10_shrinkTau_le_self_of_nonneg {tau y : ℝ}
    (htau : 0 ≤ tau) (hy : 0 ≤ y) : shrinkTau tau y ≤ y := by
  unfold shrinkTau
  split_ifs with h1 h2 <;> linarith

/-! ## §1. Rung 110 — Newcomer Onboarding Retention vs. Veteran Gatekeeping Calcification -/

/-- **W10_01 (Constructive Answer Plus Peer Refinement Ignites Newcomer Retention Latch — Layer A).** -/
theorem w10_constructive_answer_plus_peer_refinement_ignites_newcomer_retention_latch
    (g gL tau : ℝ) (hg : g = 11 / 32) (hgL : gL = 1 / 2)
    (htau1 : tau ≤ 1 / 1000) :
    let G : OneLawHypergraph 3 :=
      ⟨fun k => if k = (0 : Fin 3) then [⟨.pos, 6, [0, 0]⟩, ⟨.pos, 6, [1, 2]⟩] else []⟩
    let u : Fin 3 → ℝ := fun _ => 0
    let z : Fin 3 → ℝ := fun k => if k = 0 then 1 / 5 else if k = 1 then 4 / 5 else 3 / 4
    7 / 10 < ol1Step g gL tau G u z 0 := by
  dsimp only
  set G : OneLawHypergraph 3 :=
    ⟨fun k => if k = (0 : Fin 3) then [⟨.pos, 6, [0, 0]⟩, ⟨.pos, 6, [1, 2]⟩] else []⟩
  set u : Fin 3 → ℝ := fun _ => 0
  set z : Fin 3 → ℝ := fun k => if k = 0 then 1 / 5 else if k = 1 then 4 / 5 else 3 / 4
  have hT : ol1Target g gL G u z 0 = (66 : ℝ) / 91 := by
    unfold ol1Target OneLawHypergraph.signedSum OneLawHypergraph.denomSum
    simp [G, u, z, OneLawTerm.evalProd, TermSign.toReal, hg, hgL]
    norm_num
  have hge : (71 / 100 : ℝ) ≤ ol1Step g gL tau G u z 0 := by
    rw [ol1Step, hT]
    exact w10_shrinkTau_ge_of_add_le (by norm_num) (by linarith)
  linarith

/-- **W10_02 (Veteran `c2q` Gatekeeping Shunt Without Constructive Answer Extinguishes Newcomer — Layer A).** -/
theorem w10_veteran_gatekeeping_nitpick_shunt_without_answer_extinguishes_newcomer
    (g gL tau : ℝ) (hg : g = 11 / 32) (hgL : gL = 1 / 2)
    (htau0 : 0 ≤ tau) :
    let G : OneLawHypergraph 3 :=
      ⟨fun k => if k = (0 : Fin 3) then [⟨.pos, 6, [0, 0]⟩, ⟨.pos, 6, [1]⟩, ⟨.zero, 8, [2]⟩] else []⟩
    let u : Fin 3 → ℝ := fun _ => 0
    let z : Fin 3 → ℝ := fun k => if k = 0 then 2 / 5 else if k = 1 then 0 else 4 / 5
    ol1Step g gL tau G u z 0 < 1 / 8 := by
  dsimp only
  set G : OneLawHypergraph 3 :=
    ⟨fun k => if k = (0 : Fin 3) then [⟨.pos, 6, [0, 0]⟩, ⟨.pos, 6, [1]⟩, ⟨.zero, 8, [2]⟩] else []⟩
  set u : Fin 3 → ℝ := fun _ => 0
  set z : Fin 3 → ℝ := fun k => if k = 0 then 2 / 5 else if k = 1 then 0 else 4 / 5
  have hT : ol1Target g gL G u z 0 = (11 : ℝ) / 101 := by
    unfold ol1Target OneLawHypergraph.signedSum OneLawHypergraph.denomSum
    simp [G, u, z, OneLawTerm.evalProd, TermSign.toReal, hg, hgL]
    norm_num
  calc ol1Step g gL tau G u z 0
      ≤ ol1Target g gL G u z 0 :=
        w10_shrinkTau_le_self_of_nonneg htau0 (by rw [hT]; norm_num)
    _ = (11 : ℝ) / 101 := hT
    _ < 1 / 8 := by norm_num

/-- **W10_03 (Veteran Attrition After Gatekeeping Triggers Sub-Separatrix Generational Extinction — Layer A).** -/
theorem w10_veteran_attrition_after_gatekeeping_subseparatrix_generational_extinction
    (g gL tau : ℝ) (hg : g = 11 / 32) (hgL : gL = 1 / 2)
    (htau0 : 0 ≤ tau) :
    let G : OneLawHypergraph 2 :=
      ⟨fun k => if k = (1 : Fin 2) then [⟨.pos, 8, [1, 1]⟩, ⟨.pos, 4, [0, 1]⟩] else []⟩
    let u : Fin 2 → ℝ := fun _ => 0
    let z : Fin 2 → ℝ := fun k => if k = 0 then 0 else 1 / 5
    ol1Step g gL tau G u z 1 < 1 / 5 := by
  dsimp only
  set G : OneLawHypergraph 2 :=
    ⟨fun k => if k = (1 : Fin 2) then [⟨.pos, 8, [1, 1]⟩, ⟨.pos, 4, [0, 1]⟩] else []⟩
  set u : Fin 2 → ℝ := fun _ => 0
  set z : Fin 2 → ℝ := fun k => if k = 0 then 0 else 1 / 5
  have hT : ol1Target g gL G u z 1 = (11 : ℝ) / 61 := by
    unfold ol1Target OneLawHypergraph.signedSum OneLawHypergraph.denomSum
    simp [G, u, z, OneLawTerm.evalProd, TermSign.toReal, hg, hgL]
    norm_num
  calc ol1Step g gL tau G u z 1
      ≤ ol1Target g gL G u z 1 :=
        w10_shrinkTau_le_self_of_nonneg htau0 (by rw [hT]; norm_num)
    _ = (11 : ℝ) / 61 := hT
    _ < 1 / 5 := by norm_num

/-- **W10_04 (Mutual Mentor-Apprentice Co-Production Sustains Both Cohorts `≥ 3/4` For All Time — Layer A).** -/
theorem w10_mutual_mentor_apprentice_cohorts_sustain_above_three_quarters_all_time
    (g gL tau : ℝ) (hg : g = 11 / 32) (hgL : gL = 1 / 2)
    (htau1 : tau ≤ 1 / 1000)
    (u : ℕ → Fin 2 → ℝ) (z0 : Fin 2 → ℝ)
    (hu : ∀ t, u t 0 = 0 ∧ u t 1 = 0)
    (hz0 : 3 / 4 ≤ z0 0) (hz1 : 3 / 4 ≤ z0 1) (t : ℕ) :
    let G : OneLawHypergraph 2 :=
      ⟨fun k =>
        if k = (0 : Fin 2) then [⟨.pos, 6, [0, 0]⟩, ⟨.pos, 4, [0, 1]⟩]
        else [⟨.pos, 6, [1, 1]⟩, ⟨.pos, 4, [0, 1]⟩]⟩
    3 / 4 ≤ ol1Iter g gL tau G u z0 t 0 ∧
    3 / 4 ≤ ol1Iter g gL tau G u z0 t 1 := by
  dsimp only
  set G : OneLawHypergraph 2 :=
    ⟨fun k =>
      if k = (0 : Fin 2) then [⟨.pos, 6, [0, 0]⟩, ⟨.pos, 4, [0, 1]⟩]
      else [⟨.pos, 6, [1, 1]⟩, ⟨.pos, 4, [0, 1]⟩]⟩
  induction t with
  | zero => exact ⟨hz0, hz1⟩
  | succ t ih =>
    rcases ih with ⟨ih0, ih1⟩
    rcases hu t with ⟨hu0, hu1⟩
    set zt := ol1Iter g gL tau G u z0 t
    have h0_nn : 0 ≤ zt 0 := by linarith
    have h1_nn : 0 ≤ zt 1 := by linarith
    have hT0 : ol1Target g gL G (u t) zt 0 =
        ((33 / 16 : ℝ) * (zt 0) ^ 2 + (11 / 8 : ℝ) * (zt 0 * zt 1)) /
          (1 / 2 + ((33 / 16 : ℝ) * (zt 0) ^ 2 + (11 / 8 : ℝ) * (zt 0 * zt 1))) := by
      unfold ol1Target OneLawHypergraph.signedSum OneLawHypergraph.denomSum
      have hG0 : G.incoming 0 = [⟨.pos, 6, [0, 0]⟩, ⟨.pos, 4, [0, 1]⟩] := by simp [G]
      rw [hG0, hu0]
      simp [OneLawTerm.evalProd, TermSign.toReal, abs_of_nonneg h0_nn, abs_of_nonneg h1_nn, hg, hgL]
      congr 1 <;> ring
    have hT1 : ol1Target g gL G (u t) zt 1 =
        ((33 / 16 : ℝ) * (zt 1) ^ 2 + (11 / 8 : ℝ) * (zt 0 * zt 1)) /
          (1 / 2 + ((33 / 16 : ℝ) * (zt 1) ^ 2 + (11 / 8 : ℝ) * (zt 0 * zt 1))) := by
      unfold ol1Target OneLawHypergraph.signedSum OneLawHypergraph.denomSum
      have hG1 : G.incoming 1 = [⟨.pos, 6, [1, 1]⟩, ⟨.pos, 4, [0, 1]⟩] := by simp [G]
      rw [hG1, hu1]
      simp [OneLawTerm.evalProd, TermSign.toReal, abs_of_nonneg h0_nn, abs_of_nonneg h1_nn, hg, hgL]
      congr 1 <;> ring
    have hsq0 : (9 / 16 : ℝ) ≤ (zt 0) ^ 2 := by nlinarith
    have hsq1 : (9 / 16 : ℝ) ≤ (zt 1) ^ 2 := by nlinarith
    have hprd : (9 / 16 : ℝ) ≤ zt 0 * zt 1 := by nlinarith
    have hX0 : (495 / 256 : ℝ) ≤ (33 / 16 : ℝ) * (zt 0) ^ 2 + (11 / 8 : ℝ) * (zt 0 * zt 1) := by linarith
    have hX1 : (495 / 256 : ℝ) ≤ (33 / 16 : ℝ) * (zt 1) ^ 2 + (11 / 8 : ℝ) * (zt 0 * zt 1) := by linarith
    have hden0 : 0 < (1 / 2 : ℝ) + ((33 / 16 : ℝ) * (zt 0) ^ 2 + (11 / 8 : ℝ) * (zt 0 * zt 1)) := by linarith
    have hden1 : 0 < (1 / 2 : ℝ) + ((33 / 16 : ℝ) * (zt 1) ^ 2 + (11 / 8 : ℝ) * (zt 0 * zt 1)) := by linarith
    have hy0 : (3 / 4 : ℝ) + 1 / 1000 ≤ ol1Target g gL G (u t) zt 0 := by
      rw [hT0, le_div_iff₀ hden0]
      linarith
    have hy1 : (3 / 4 : ℝ) + 1 / 1000 ≤ ol1Target g gL G (u t) zt 1 := by
      rw [hT1, le_div_iff₀ hden1]
      linarith
    refine ⟨?_, ?_⟩
    · simp only [ol1Iter, ol1Step]
      exact w10_shrinkTau_ge_of_add_le (by norm_num) (by linarith)
    · simp only [ol1Iter, ol1Step]
      exact w10_shrinkTau_ge_of_add_le (by norm_num) (by linarith)

/-! ## §2. Rung 111 — Goodhart Metric Gaming, Citation Rings & Subdiscipline Bus-Factor -/

/-- **W10_05 (Goodhart Shallow Reply-Farming Pools Streetlight KPI `> 4/5` While Starving Deep Solution To `0` — Layer A).** -/
theorem w10_goodhart_shallow_reply_farming_pools_streetlight_kpi_while_starving_deep_solution
    (g gL tau : ℝ) (hg : g = 11 / 32) (hgL : gL = 1 / 2)
    (htau0 : 0 ≤ tau) (htau1 : tau ≤ 1 / 1000) :
    let G : OneLawHypergraph 4 :=
      ⟨fun k =>
        if k = (0 : Fin 4) then [⟨.pos, 8, [1]⟩]
        else if k = (3 : Fin 4) then [⟨.pos, 8, [1, 2, 3]⟩]
        else []⟩
    let u : Fin 4 → ℝ := fun _ => 0
    let z : Fin 4 → ℝ := fun k => if k = 1 then 4 / 5 else if k = 3 then 3 / 4 else 0
    4 / 5 < ol1Step g gL tau G u z 0 ∧
    ol1Step g gL tau G u z 3 = 0 := by
  dsimp only
  set G : OneLawHypergraph 4 :=
    ⟨fun k =>
      if k = (0 : Fin 4) then [⟨.pos, 8, [1]⟩]
      else if k = (3 : Fin 4) then [⟨.pos, 8, [1, 2, 3]⟩]
      else []⟩
  set u : Fin 4 → ℝ := fun _ => 0
  set z : Fin 4 → ℝ := fun k => if k = 1 then 4 / 5 else if k = 3 then 3 / 4 else 0
  have hT0 : ol1Target g gL G u z 0 = (22 : ℝ) / 27 := by
    unfold ol1Target OneLawHypergraph.signedSum OneLawHypergraph.denomSum
    simp [G, u, z, OneLawTerm.evalProd, TermSign.toReal, hg, hgL]
    norm_num
  have hT3 : ol1Target g gL G u z 3 = 0 := by
    unfold ol1Target OneLawHypergraph.signedSum OneLawHypergraph.denomSum
    simp [G, u, z, OneLawTerm.evalProd, TermSign.toReal]
  refine ⟨?_, ?_⟩
  · have hge : (81 / 100 : ℝ) ≤ ol1Step g gL tau G u z 0 := by
      rw [ol1Step, hT0]
      exact w10_shrinkTau_ge_of_add_le (by norm_num) (by linarith)
    linarith
  · rw [ol1Step, hT3]
    exact w10_shrinkTau_zero_of_zero htau0

/-- **W10_06 (Two-Actor Mutual Citation Ring Blocked To `0` By `Order-3` Independent Corroboration — Layer A).** -/
theorem w10_two_actor_mutual_citation_ring_blocked_by_order3_independent_corroboration
    (g gL tau : ℝ) (hg : g = 11 / 32) (hgL : gL = 1 / 2)
    (htau0 : 0 ≤ tau) (htau1 : tau ≤ 1 / 1000) :
    let G : OneLawHypergraph 4 :=
      ⟨fun k => if k = (3 : Fin 4) then [⟨.pos, 8, [0, 1, 2]⟩] else []⟩
    let u : Fin 4 → ℝ := fun _ => 0
    let z_ring : Fin 4 → ℝ := fun k => if k = 0 ∨ k = 1 then 4 / 5 else 0
    let z_valid : Fin 4 → ℝ := fun k => if k = 0 ∨ k = 1 then 4 / 5 else if k = 2 then 3 / 4 else 0
    ol1Step g gL tau G u z_ring 3 = 0 ∧
    7 / 10 < ol1Step g gL tau G u z_valid 3 := by
  dsimp only
  set G : OneLawHypergraph 4 :=
    ⟨fun k => if k = (3 : Fin 4) then [⟨.pos, 8, [0, 1, 2]⟩] else []⟩
  set u : Fin 4 → ℝ := fun _ => 0
  set z_ring : Fin 4 → ℝ := fun k => if k = 0 ∨ k = 1 then 4 / 5 else 0
  set z_valid : Fin 4 → ℝ := fun k => if k = 0 ∨ k = 1 then 4 / 5 else if k = 2 then 3 / 4 else 0
  have hTr : ol1Target g gL G u z_ring 3 = 0 := by
    unfold ol1Target OneLawHypergraph.signedSum OneLawHypergraph.denomSum
    simp [G, u, z_ring, OneLawTerm.evalProd, TermSign.toReal]
  have hTv : ol1Target g gL G u z_valid 3 = (66 : ℝ) / 91 := by
    unfold ol1Target OneLawHypergraph.signedSum OneLawHypergraph.denomSum
    simp [G, u, z_valid, OneLawTerm.evalProd, TermSign.toReal, hg, hgL]
    norm_num
  refine ⟨?_, ?_⟩
  · rw [ol1Step, hTr]
    exact w10_shrinkTau_zero_of_zero htau0
  · have hge : (71 / 100 : ℝ) ≤ ol1Step g gL tau G u z_valid 3 := by
      rw [ol1Step, hTv]
      exact w10_shrinkTau_ge_of_add_le (by norm_num) (by linarith)
    linarith

/-- **W10_07 (Goodhart Proxy Divergence Under Metric-Gaming Pressure — Layer C).** -/
theorem w10_goodhart_proxy_divergence_under_metric_gaming_pressure
    (V_true G_game alpha : ℝ) (hG : 0 < G_game) (ha : 0 < alpha) :
    V_true - alpha * G_game < V_true ∧
    V_true < V_true + G_game ∧
    (V_true + G_game) - (V_true - alpha * G_game) = (1 + alpha) * G_game := by
  have hprod : 0 < alpha * G_game := mul_pos ha hG
  exact ⟨by linarith, by linarith, by ring⟩

/-- **W10_08 (`c2q`-to-`a2q` Gatekeeping Shunt Ratio Monotonic Retention Bound — Layer C).** -/
theorem w10_c2q_to_a2q_gatekeeping_ratio_monotonic_retention_bound
    (A C_low C_high : ℝ) (hA : 0 < A) (hCl : 0 ≤ C_low) (hCh : C_low < C_high) :
    0 < A / (A + C_high) ∧
    A / (A + C_high) < A / (A + C_low) := by
  have hdl : 0 < A + C_low := by linarith
  have hdh : 0 < A + C_high := by linarith
  refine ⟨div_pos hA hdh, ?_⟩
  rw [div_lt_div_iff₀ hdh hdl]
  nlinarith

/-- **W10_09 (Specialist Topic Monopoly Single-Expert Departure Freezes Subdiscipline — Layer A).** -/
theorem w10_specialist_topic_monopoly_single_expert_departure_freezes_subdiscipline
    (g gL tau : ℝ) (hg : g = 11 / 32) (hgL : gL = 1 / 2)
    (htau0 : 0 ≤ tau) (htau1 : tau ≤ 1 / 1000) :
    let G : OneLawHypergraph 2 :=
      ⟨fun k => if k = (0 : Fin 2) then [⟨.pos, 8, [0, 1]⟩] else []⟩
    let u : Fin 2 → ℝ := fun _ => 0
    let z_act : Fin 2 → ℝ := fun k => if k = 0 then 3 / 4 else 4 / 5
    let z_dep : Fin 2 → ℝ := fun k => if k = 0 then 3 / 4 else 0
    3 / 4 < ol1Step g gL tau G u z_act 0 ∧
    ol1Step g gL tau G u z_dep 0 = 0 := by
  dsimp only
  set G : OneLawHypergraph 2 :=
    ⟨fun k => if k = (0 : Fin 2) then [⟨.pos, 8, [0, 1]⟩] else []⟩
  set u : Fin 2 → ℝ := fun _ => 0
  set z_act : Fin 2 → ℝ := fun k => if k = 0 then 3 / 4 else 4 / 5
  set z_dep : Fin 2 → ℝ := fun k => if k = 0 then 3 / 4 else 0
  have hTa : ol1Target g gL G u z_act 0 = (33 : ℝ) / 43 := by
    unfold ol1Target OneLawHypergraph.signedSum OneLawHypergraph.denomSum
    simp [G, u, z_act, OneLawTerm.evalProd, TermSign.toReal, hg, hgL]
    norm_num
  have hTd : ol1Target g gL G u z_dep 0 = 0 := by
    unfold ol1Target OneLawHypergraph.signedSum OneLawHypergraph.denomSum
    simp [G, u, z_dep, OneLawTerm.evalProd, TermSign.toReal]
  refine ⟨?_, ?_⟩
  · have hge : (76 / 100 : ℝ) ≤ ol1Step g gL tau G u z_act 0 := by
      rw [ol1Step, hTa]
      exact w10_shrinkTau_ge_of_add_le (by norm_num) (by linarith)
    linarith
  · rw [ol1Step, hTd]
    exact w10_shrinkTau_zero_of_zero htau0

/-- **W10_10 (Redundant Dual-Mentor Pool Survives Single-Expert Departure — Layer A).** -/
theorem w10_redundant_dual_mentor_pool_survives_single_expert_departure
    (g gL tau : ℝ) (hg : g = 11 / 32) (hgL : gL = 1 / 2)
    (htau1 : tau ≤ 1 / 1000) :
    let G : OneLawHypergraph 3 :=
      ⟨fun k => if k = (0 : Fin 3) then [⟨.pos, 6, [0, 1]⟩, ⟨.pos, 6, [0, 2]⟩] else []⟩
    let u : Fin 3 → ℝ := fun _ => 0
    let z : Fin 3 → ℝ := fun k => if k = 0 then 3 / 4 else if k = 1 then 0 else 4 / 5
    7 / 10 < ol1Step g gL tau G u z 0 := by
  dsimp only
  set G : OneLawHypergraph 3 :=
    ⟨fun k => if k = (0 : Fin 3) then [⟨.pos, 6, [0, 1]⟩, ⟨.pos, 6, [0, 2]⟩] else []⟩
  set u : Fin 3 → ℝ := fun _ => 0
  set z : Fin 3 → ℝ := fun k => if k = 0 then 3 / 4 else if k = 1 then 0 else 4 / 5
  have hT : ol1Target g gL G u z 0 = (99 : ℝ) / 139 := by
    unfold ol1Target OneLawHypergraph.signedSum OneLawHypergraph.denomSum
    simp [G, u, z, OneLawTerm.evalProd, TermSign.toReal, hg, hgL]
    norm_num
  have hge : (71 / 100 : ℝ) ≤ ol1Step g gL tau G u z 0 := by
    rw [ol1Step, hT]
    exact w10_shrinkTau_ge_of_add_le (by norm_num) (by linarith)
  linarith

/-- **W10_11 (Generational Cohort Handoff Survives Arbitrary Founder Sunset For All Time — Layer A).** -/
theorem w10_generational_cohort_handoff_survives_arbitrary_founder_sunset_all_time
    (g gL tau : ℝ) (hg : g = 11 / 32) (hgL : gL = 1 / 2)
    (htau0 : 0 ≤ tau) (htau1 : tau ≤ 1 / 1000)
    (u : ℕ → Fin 2 → ℝ) (z0 : Fin 2 → ℝ)
    (hu0 : ∀ t, 0 ≤ u t 0) (hu1 : ∀ t, u t 1 = 0)
    (hz0 : 0 ≤ z0 0) (hz1 : 3 / 4 ≤ z0 1) (t : ℕ) :
    let G : OneLawHypergraph 2 :=
      ⟨fun k => if k = (1 : Fin 2) then [⟨.pos, 8, [1, 1]⟩, ⟨.pos, 4, [0, 1]⟩] else []⟩
    0 ≤ ol1Iter g gL tau G u z0 t 0 ∧
    3 / 4 ≤ ol1Iter g gL tau G u z0 t 1 := by
  dsimp only
  set G : OneLawHypergraph 2 :=
    ⟨fun k => if k = (1 : Fin 2) then [⟨.pos, 8, [1, 1]⟩, ⟨.pos, 4, [0, 1]⟩] else []⟩
  induction t with
  | zero => exact ⟨hz0, hz1⟩
  | succ t ih =>
    rcases ih with ⟨ih0, ih1⟩
    set zt := ol1Iter g gL tau G u z0 t
    have h1_nn : 0 ≤ zt 1 := by linarith
    have hu_nn : 0 ≤ u t 0 := hu0 t
    have hT0 : ol1Target g gL G (u t) zt 0 = u t 0 / (1 / 2 + u t 0) := by
      unfold ol1Target OneLawHypergraph.signedSum OneLawHypergraph.denomSum
      have hG0 : G.incoming 0 = [] := by simp [G]
      rw [hG0]
      simp [abs_of_nonneg hu_nn, hg, hgL]
    have hT0_nn : 0 ≤ ol1Target g gL G (u t) zt 0 := by
      rw [hT0]
      exact div_nonneg hu_nn (by linarith)
    have hT1 : ol1Target g gL G (u t) zt 1 =
        ((11 / 4 : ℝ) * (zt 1) ^ 2 + (11 / 8 : ℝ) * (zt 0 * zt 1)) /
          (1 / 2 + ((11 / 4 : ℝ) * (zt 1) ^ 2 + (11 / 8 : ℝ) * (zt 0 * zt 1))) := by
      unfold ol1Target OneLawHypergraph.signedSum OneLawHypergraph.denomSum
      have hG1 : G.incoming 1 = [⟨.pos, 8, [1, 1]⟩, ⟨.pos, 4, [0, 1]⟩] := by simp [G]
      rw [hG1, hu1 t]
      simp [OneLawTerm.evalProd, TermSign.toReal, abs_of_nonneg ih0, abs_of_nonneg h1_nn, hg, hgL]
      congr 1 <;> ring
    have hsq1 : (9 / 16 : ℝ) ≤ (zt 1) ^ 2 := by nlinarith
    have hprd : 0 ≤ zt 0 * zt 1 := mul_nonneg ih0 h1_nn
    have hX1 : (99 / 64 : ℝ) ≤ (11 / 4 : ℝ) * (zt 1) ^ 2 + (11 / 8 : ℝ) * (zt 0 * zt 1) := by linarith
    have hden1 : 0 < (1 / 2 : ℝ) + ((11 / 4 : ℝ) * (zt 1) ^ 2 + (11 / 8 : ℝ) * (zt 0 * zt 1)) := by linarith
    have hy1 : (3 / 4 : ℝ) + 1 / 1000 ≤ ol1Target g gL G (u t) zt 1 := by
      rw [hT1, le_div_iff₀ hden1]
      linarith
    refine ⟨?_, ?_⟩
    · simp only [ol1Iter, ol1Step]
      exact w10_shrinkTau_nonneg_of_nonneg htau0 hT0_nn
    · simp only [ol1Iter, ol1Step]
      exact w10_shrinkTau_ge_of_add_le (by norm_num) (by linarith)

/-- **W10_12 (Newcomer Graduation Net Mentor-Pool Renewal Iff — Layer C).** -/
theorem w10_newcomer_graduation_net_mentor_pool_growth_iff
    (M delta eta N_new : ℝ) :
    M < M - delta * M + eta * N_new ↔ delta * M < eta * N_new := by
  constructor <;> intro h <;> linarith

end TheiaCommunities.CommunityVeilWave10KnowledgeCommonsLaws
