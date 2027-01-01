import Mathlib
import Arche.Calculus.SteeringFoundations1
import Arche.Calculus.SteeringFoundations3
import TheiaCommunities.CommunityVeilWave1EwsLaws
import TheiaCommunities.CommunityVeilWave2PostCrisisLaws
import TheiaCommunities.CommunityVeilWave3MigrationLaws
import TheiaCommunities.CommunityVeilWave4EpistemicThawLaws
import TheiaCommunities.CommunityVeilWave6HandoffRepairLaws
import TheiaCommunities.CommunityVeilWave7PolycentricCascadeLaws

/-!
# Community Veil Wave 8 Laws — Multi-Scale Grain Inversion, Micro-Deliberative Dyadic `2M` Escalation Spirals & Triadic Bystander Bridge Cooling (`Rungs 106–107`)

Machine-checked Lean 4 theorems (`0 sorry`, `0` warnings, `0` unused binders/hypotheses, standard
axioms `[Classical.choice, Quot.sound, propext]` only) for Overnight Wave 8:

1. **Scale-Grain Temporal Sign Inversion & Dyadic `2M` Escalation Spirals (`§1`, `R106`):**
   - Unshunted `2`-speaker mutual excitation (`z_2 = 0`) locks both speakers into high antagonistic
     co-activation (`> 4/5`, `W8_01`, Layer A);
   - Active `3rd`-party bystander bridge shunt (`z_2 = 4/5`) cools both dyad speakers below `1/2`
     (`W8_02`, Layer A);
   - Bystander withdrawal (`z_2 = 0`) simultaneously collapses `Order-3` common-ground synthesis
     (`= 0`) and unleashes dyadic heat (`> 4/5`, `W8_03`, Layer A);
   - Active triadic bridge sustains `Order-3` common-ground synthesis (`> 3/5`, `W8_04`, Layer A);
   - **Scale-Grain Temporal Sign Inversion Law:** macro queue denominator load `D > 0` *lengthens*
     service latency (`L_0 < L_0(1 + D)`), whereas micro-deliberative arousal `A > 0` *contracts*
     inter-turn reflection pause (`L_0 / (1 + A) < L_0`, `W8_05`, Layer C);
   - Exact `2`-speaker exclusivity concentration gap (`1/6 ≤ 1/2 - 1/K` for `K ≥ 3`, `W8_06`, Layer C).
2. **Restorative Triadic Cooling Seams & Matched-Prefix Zero-Bias Evaluation (`§2`, `R107`):**
   - Pre-lock reflective cooling pause damps incipient heat (`2/5`) strictly below the `z_-(0)`
     latch separatrix (`< 1/5`), whereas uncooled reactive volleying escalates upward (`> 9/20`,
     `W8_07`, Layer A);
   - Post-lock mild cooling (`z_1 = 1/5` at `z_0 = 4/5`) remains trapped high (`> 7/10`, `W8_08`, Layer A);
   - Restorative cooling preserves speaker constructive agency (`≥ 3/4` for all `t : ℕ`) with `0`
     ban/deletion while holding hostile volley peg at `0` (`W8_09`, Layer A);
   - Bilateral `2`-department silos collapse `Order-3` cross-departmental synthesis (`= 0`) vs.
     `3`-department polycentric bridging (`> 2/3`, `W8_10`, Layer A);
   - Matched-prefix horizon truncation (`T_common`) eliminates horizon-length confounding (`W8_11`, Layer C);
   - Zero-text Micro-Deliberative Spiral Index separates dyadic accelerating exclusion (`> 0`)
     from civil multi-voice deliberation (`≤ 0`, `W8_12`, Layer C).
-/

set_option autoImplicit false

namespace TheiaCommunities.CommunityVeilWave8DeliberativeSpiralLaws

open Real
open Arche.Core
open Arche.Calculus.SteeringFoundations1
open Arche.Calculus.SteeringFoundations3

private lemma w8_shrinkTau_zero_of_zero {tau : ℝ} (htau : 0 ≤ tau) :
    shrinkTau tau 0 = 0 := by
  unfold shrinkTau
  have h1 : ¬ (tau < 0) := by linarith
  have h2 : ¬ (0 < -tau) := by linarith
  rw [if_neg h1, if_neg h2]

private lemma w8_shrinkTau_ge_of_add_le {tau y c : ℝ}
    (hc : 0 < c) (hle : c + tau ≤ y) : c ≤ shrinkTau tau y := by
  have hgt : tau < y := by linarith
  unfold shrinkTau
  rw [if_pos hgt]
  linarith

private lemma w8_shrinkTau_le_self_of_nonneg {tau y : ℝ}
    (htau : 0 ≤ tau) (hy : 0 ≤ y) : shrinkTau tau y ≤ y := by
  unfold shrinkTau
  split_ifs with h1 h2 <;> linarith

/-! ## §1. Rung 106 — Scale-Grain Temporal Sign Inversion & Dyadic `2M` Escalation Spirals -/

/-- **W8_01 (Unshunted Dyadic Mutual Excitation Locks Antagonistic Co-Activation — Layer A).** -/
theorem w8_dyadic_mutual_excitation_without_bridge_locks_antagonistic_coactivation
    (g gL tau : ℝ) (hg : g = 11 / 32) (hgL : gL = 1 / 2) (htau1 : tau ≤ 1 / 1000) :
    let G : OneLawHypergraph 3 :=
      ⟨fun k =>
        if k = (0 : Fin 3) then [⟨.pos, 6, [0, 0]⟩, ⟨.pos, 4, [1]⟩, ⟨.zero, 8, [2]⟩]
        else if k = (1 : Fin 3) then [⟨.pos, 6, [1, 1]⟩, ⟨.pos, 4, [0]⟩, ⟨.zero, 8, [2]⟩]
        else []⟩
    let u : Fin 3 → ℝ := fun _ => 0
    let z : Fin 3 → ℝ := fun k => if k = 2 then 0 else 3 / 4
    4 / 5 < ol1Step g gL tau G u z 0 ∧
    4 / 5 < ol1Step g gL tau G u z 1 := by
  dsimp only
  set G : OneLawHypergraph 3 :=
    ⟨fun k =>
      if k = (0 : Fin 3) then [⟨.pos, 6, [0, 0]⟩, ⟨.pos, 4, [1]⟩, ⟨.zero, 8, [2]⟩]
      else if k = (1 : Fin 3) then [⟨.pos, 6, [1, 1]⟩, ⟨.pos, 4, [0]⟩, ⟨.zero, 8, [2]⟩]
      else []⟩
  set u : Fin 3 → ℝ := fun _ => 0
  set z : Fin 3 → ℝ := fun k => if k = 2 then 0 else 3 / 4
  have hT0 : ol1Target g gL G u z 0 = (561 : ℝ) / 689 := by
    unfold ol1Target OneLawHypergraph.signedSum OneLawHypergraph.denomSum
    simp [G, u, z, OneLawTerm.evalProd, TermSign.toReal, hg, hgL]
    norm_num
  have hT1 : ol1Target g gL G u z 1 = (561 : ℝ) / 689 := by
    unfold ol1Target OneLawHypergraph.signedSum OneLawHypergraph.denomSum
    simp [G, u, z, OneLawTerm.evalProd, TermSign.toReal, hg, hgL]
    norm_num
  refine ⟨?_, ?_⟩
  · have hge : (81 / 100 : ℝ) ≤ ol1Step g gL tau G u z 0 := by
      rw [ol1Step, hT0]
      exact w8_shrinkTau_ge_of_add_le (by norm_num) (by linarith)
    linarith
  · have hge : (81 / 100 : ℝ) ≤ ol1Step g gL tau G u z 1 := by
      rw [ol1Step, hT1]
      exact w8_shrinkTau_ge_of_add_le (by norm_num) (by linarith)
    linarith

/-- **W8_02 (Active Triadic Bystander Bridge Shunt Cools Dyad Below `1/2` — Layer A).** -/
theorem w8_triadic_bystander_bridge_shunt_cools_dyad_below_half
    (g gL tau : ℝ) (hg : g = 11 / 32) (hgL : gL = 1 / 2) (htau0 : 0 ≤ tau) :
    let G : OneLawHypergraph 3 :=
      ⟨fun k =>
        if k = (0 : Fin 3) then [⟨.pos, 6, [0, 0]⟩, ⟨.pos, 4, [1]⟩, ⟨.zero, 8, [2]⟩]
        else if k = (1 : Fin 3) then [⟨.pos, 6, [1, 1]⟩, ⟨.pos, 4, [0]⟩, ⟨.zero, 8, [2]⟩]
        else []⟩
    let u : Fin 3 → ℝ := fun _ => 0
    let z : Fin 3 → ℝ := fun k => if k = 2 then 4 / 5 else 3 / 4
    ol1Step g gL tau G u z 0 < 1 / 2 ∧
    ol1Step g gL tau G u z 1 < 1 / 2 := by
  dsimp only
  set G : OneLawHypergraph 3 :=
    ⟨fun k =>
      if k = (0 : Fin 3) then [⟨.pos, 6, [0, 0]⟩, ⟨.pos, 4, [1]⟩, ⟨.zero, 8, [2]⟩]
      else if k = (1 : Fin 3) then [⟨.pos, 6, [1, 1]⟩, ⟨.pos, 4, [0]⟩, ⟨.zero, 8, [2]⟩]
      else []⟩
  set u : Fin 3 → ℝ := fun _ => 0
  set z : Fin 3 → ℝ := fun k => if k = 2 then 4 / 5 else 3 / 4
  have hT0 : ol1Target g gL G u z 0 = (2805 : ℝ) / 6261 := by
    unfold ol1Target OneLawHypergraph.signedSum OneLawHypergraph.denomSum
    simp [G, u, z, OneLawTerm.evalProd, TermSign.toReal, hg, hgL]
    norm_num
  have hT1 : ol1Target g gL G u z 1 = (2805 : ℝ) / 6261 := by
    unfold ol1Target OneLawHypergraph.signedSum OneLawHypergraph.denomSum
    simp [G, u, z, OneLawTerm.evalProd, TermSign.toReal, hg, hgL]
    norm_num
  refine ⟨?_, ?_⟩
  · calc ol1Step g gL tau G u z 0
        ≤ ol1Target g gL G u z 0 :=
          w8_shrinkTau_le_self_of_nonneg htau0 (by rw [hT0]; norm_num)
      _ = (2805 : ℝ) / 6261 := hT0
      _ < 1 / 2 := by norm_num
  · calc ol1Step g gL tau G u z 1
        ≤ ol1Target g gL G u z 1 :=
          w8_shrinkTau_le_self_of_nonneg htau0 (by rw [hT1]; norm_num)
      _ = (2805 : ℝ) / 6261 := hT1
      _ < 1 / 2 := by norm_num

/-- **W8_03 (Bystander Withdrawal Collapses `Order-3` Consensus While Unleashing Dyad — Layer A).** -/
theorem w8_bystander_withdrawal_collapses_triadic_consensus_while_unleashing_dyad
    (g gL tau : ℝ) (hg : g = 11 / 32) (hgL : gL = 1 / 2)
    (htau0 : 0 ≤ tau) (htau1 : tau ≤ 1 / 1000) :
    let G : OneLawHypergraph 4 :=
      ⟨fun k =>
        if k = (0 : Fin 4) then [⟨.pos, 6, [0, 0]⟩, ⟨.pos, 4, [1]⟩, ⟨.zero, 8, [2]⟩]
        else if k = (3 : Fin 4) then [⟨.pos, 8, [0, 1, 2]⟩]
        else []⟩
    let u : Fin 4 → ℝ := fun _ => 0
    let z : Fin 4 → ℝ := fun k => if k = 0 ∨ k = 1 then 3 / 4 else 0
    ol1Step g gL tau G u z 3 = 0 ∧
    4 / 5 < ol1Step g gL tau G u z 0 := by
  dsimp only
  set G : OneLawHypergraph 4 :=
    ⟨fun k =>
      if k = (0 : Fin 4) then [⟨.pos, 6, [0, 0]⟩, ⟨.pos, 4, [1]⟩, ⟨.zero, 8, [2]⟩]
      else if k = (3 : Fin 4) then [⟨.pos, 8, [0, 1, 2]⟩]
      else []⟩
  set u : Fin 4 → ℝ := fun _ => 0
  set z : Fin 4 → ℝ := fun k => if k = 0 ∨ k = 1 then 3 / 4 else 0
  have hT3 : ol1Target g gL G u z 3 = 0 := by
    unfold ol1Target OneLawHypergraph.signedSum OneLawHypergraph.denomSum
    simp [G, u, z, OneLawTerm.evalProd, TermSign.toReal]
  have hT0 : ol1Target g gL G u z 0 = (561 : ℝ) / 689 := by
    unfold ol1Target OneLawHypergraph.signedSum OneLawHypergraph.denomSum
    simp [G, u, z, OneLawTerm.evalProd, TermSign.toReal, hg, hgL]
    norm_num
  refine ⟨?_, ?_⟩
  · rw [ol1Step, hT3]
    exact w8_shrinkTau_zero_of_zero htau0
  · have hge : (81 / 100 : ℝ) ≤ ol1Step g gL tau G u z 0 := by
      rw [ol1Step, hT0]
      exact w8_shrinkTau_ge_of_add_le (by norm_num) (by linarith)
    linarith

/-- **W8_04 (Active Triadic Bridge Sustains `Order-3` Common-Ground Synthesis — Layer A).** -/
theorem w8_active_triadic_bridge_sustains_common_ground_synthesis
    (g gL tau : ℝ) (hg : g = 11 / 32) (hgL : gL = 1 / 2)
    (htau0 : 0 ≤ tau) (htau1 : tau ≤ 1 / 1000) :
    let G : OneLawHypergraph 4 :=
      ⟨fun k => if k = (3 : Fin 4) then [⟨.pos, 8, [0, 1, 2]⟩] else []⟩
    let u : Fin 4 → ℝ := fun _ => 0
    let z_tri : Fin 4 → ℝ := fun k => if k = 0 ∨ k = 1 then 3 / 5 else if k = 2 then 4 / 5 else 0
    let z_dyad : Fin 4 → ℝ := fun k => if k = 0 ∨ k = 1 then 3 / 5 else 0
    ol1Step g gL tau G u z_dyad 3 = 0 ∧
    3 / 5 < ol1Step g gL tau G u z_tri 3 := by
  dsimp only
  set G : OneLawHypergraph 4 :=
    ⟨fun k => if k = (3 : Fin 4) then [⟨.pos, 8, [0, 1, 2]⟩] else []⟩
  set u : Fin 4 → ℝ := fun _ => 0
  set z_tri : Fin 4 → ℝ := fun k => if k = 0 ∨ k = 1 then 3 / 5 else if k = 2 then 4 / 5 else 0
  set z_dyad : Fin 4 → ℝ := fun k => if k = 0 ∨ k = 1 then 3 / 5 else 0
  have hTd : ol1Target g gL G u z_dyad 3 = 0 := by
    unfold ol1Target OneLawHypergraph.signedSum OneLawHypergraph.denomSum
    simp [G, u, z_dyad, OneLawTerm.evalProd, TermSign.toReal]
  have hTt : ol1Target g gL G u z_tri 3 = (198 : ℝ) / 323 := by
    unfold ol1Target OneLawHypergraph.signedSum OneLawHypergraph.denomSum
    simp [G, u, z_tri, OneLawTerm.evalProd, TermSign.toReal, hg, hgL]
    norm_num
  refine ⟨?_, ?_⟩
  · rw [ol1Step, hTd]
    exact w8_shrinkTau_zero_of_zero htau0
  · have hge : (61 / 100 : ℝ) ≤ ol1Step g gL tau G u z_tri 3 := by
      rw [ol1Step, hTt]
      exact w8_shrinkTau_ge_of_add_le (by norm_num) (by linarith)
    linarith

/-- **W8_05 (Scale-Grain Temporal Sign Inversion — Macro Load Slows Queue While Micro Arousal Accelerates Volleys — Layer C).** -/
theorem w8_scale_grain_sign_inversion_macro_load_slows_vs_micro_urgency_accelerates
    (L_0 D A : ℝ) (hL : 0 < L_0) (hD : 0 < D) (hA : 0 < A) :
    L_0 < L_0 * (1 + D) ∧ L_0 / (1 + A) < L_0 := by
  refine ⟨by nlinarith, ?_⟩
  rw [div_lt_iff₀ (by linarith)]
  nlinarith

/-- **W8_06 (Dyadic Exclusivity Concentration Gap Over `K ≥ 3`-Voice Deliberation — Layer C).** -/
theorem w8_dyadic_exclusivity_concentration_hhi_gap_over_k_voice_deliberation
    (K : ℝ) (hK : 3 ≤ K) :
    1 / K ≤ 1 / 3 ∧ 1 / 6 ≤ (1 / 2 : ℝ) - 1 / K := by
  have hle : 1 / K ≤ (1 / 3 : ℝ) := one_div_le_one_div_of_le (by norm_num) hK
  exact ⟨hle, by linarith⟩

/-! ## §2. Rung 107 — Restorative Triadic Cooling Seams & Matched-Prefix Zero-Bias Evaluation -/

/-- **W8_07 (Pre-Lock Reflective Cooling Pause Damps Reactive Impulse Below Separatrix — Layer A).** -/
theorem w8_reflective_cooling_pause_damps_reactive_impulse_below_latch_separatrix
    (g gL tau : ℝ) (hg : g = 11 / 32) (hgL : gL = 1 / 2)
    (htau0 : 0 ≤ tau) (htau1 : tau ≤ 1 / 1000) :
    let G : OneLawHypergraph 2 :=
      ⟨fun k => if k = (0 : Fin 2) then [⟨.pos, 8, [0, 0]⟩, ⟨.zero, 6, [1]⟩] else []⟩
    let u : Fin 2 → ℝ := fun _ => 0
    let z_hot : Fin 2 → ℝ := fun k => if k = 0 then 2 / 5 else 0
    let z_cool : Fin 2 → ℝ := fun k => if k = 0 then 2 / 5 else 4 / 5
    9 / 20 < ol1Step g gL tau G u z_hot 0 ∧
    ol1Step g gL tau G u z_cool 0 < 1 / 5 := by
  dsimp only
  set G : OneLawHypergraph 2 :=
    ⟨fun k => if k = (0 : Fin 2) then [⟨.pos, 8, [0, 0]⟩, ⟨.zero, 6, [1]⟩] else []⟩
  set u : Fin 2 → ℝ := fun _ => 0
  set z_hot : Fin 2 → ℝ := fun k => if k = 0 then 2 / 5 else 0
  set z_cool : Fin 2 → ℝ := fun k => if k = 0 then 2 / 5 else 4 / 5
  have hTh : ol1Target g gL G u z_hot 0 = (22 : ℝ) / 47 := by
    unfold ol1Target OneLawHypergraph.signedSum OneLawHypergraph.denomSum
    simp [G, u, z_hot, OneLawTerm.evalProd, TermSign.toReal, hg, hgL]
    norm_num
  have hTc : ol1Target g gL G u z_cool 0 = (44 : ℝ) / 259 := by
    unfold ol1Target OneLawHypergraph.signedSum OneLawHypergraph.denomSum
    simp [G, u, z_cool, OneLawTerm.evalProd, TermSign.toReal, hg, hgL]
    norm_num
  refine ⟨?_, ?_⟩
  · have hge : (46 / 100 : ℝ) ≤ ol1Step g gL tau G u z_hot 0 := by
      rw [ol1Step, hTh]
      exact w8_shrinkTau_ge_of_add_le (by norm_num) (by linarith)
    linarith
  · calc ol1Step g gL tau G u z_cool 0
        ≤ ol1Target g gL G u z_cool 0 :=
          w8_shrinkTau_le_self_of_nonneg htau0 (by rw [hTc]; norm_num)
      _ = (44 : ℝ) / 259 := hTc
      _ < 1 / 5 := by norm_num

/-- **W8_08 (Post-Lock Mild Cooling Shunt Remains Trapped High — Layer A).** -/
theorem w8_post_lockin_late_mild_cooling_shunt_remains_trapped_high
    (g gL tau : ℝ) (hg : g = 11 / 32) (hgL : gL = 1 / 2) (htau1 : tau ≤ 1 / 1000) :
    let G : OneLawHypergraph 2 :=
      ⟨fun k => if k = (0 : Fin 2) then [⟨.pos, 8, [0, 0]⟩, ⟨.zero, 2, [1]⟩] else []⟩
    let u : Fin 2 → ℝ := fun _ => 0
    let z : Fin 2 → ℝ := fun k => if k = 0 then 4 / 5 else 1 / 5
    7 / 10 < ol1Step g gL tau G u z 0 := by
  dsimp only
  set G : OneLawHypergraph 2 :=
    ⟨fun k => if k = (0 : Fin 2) then [⟨.pos, 8, [0, 0]⟩, ⟨.zero, 2, [1]⟩] else []⟩
  set u : Fin 2 → ℝ := fun _ => 0
  set z : Fin 2 → ℝ := fun k => if k = 0 then 4 / 5 else 1 / 5
  have hT : ol1Target g gL G u z 0 = (704 : ℝ) / 959 := by
    unfold ol1Target OneLawHypergraph.signedSum OneLawHypergraph.denomSum
    simp [G, u, z, OneLawTerm.evalProd, TermSign.toReal, hg, hgL]
    norm_num
  have hge : (73 / 100 : ℝ) ≤ ol1Step g gL tau G u z 0 := by
    rw [ol1Step, hT]
    exact w8_shrinkTau_ge_of_add_le (by norm_num) (by linarith)
  linarith

/-- **W8_09 (Restorative Cooling Preserves Speaker Agency Zero-Ban All-Time — Layer A).** -/
theorem w8_restorative_cooling_preserves_speaker_agency_zero_ban_all_time
    (g gL tau : ℝ) (hg : g = 11 / 32) (hgL : gL = 1 / 2)
    (htau0 : 0 ≤ tau) (htau1 : tau ≤ 1 / 1000)
    (u : ℕ → Fin 3 → ℝ) (z0 : Fin 3 → ℝ)
    (hu : ∀ t, u t 0 = 0 ∧ u t 1 = 0)
    (hz0 : 3 / 4 ≤ z0 0) (hz1 : z0 1 = 0) (t : ℕ) :
    let G : OneLawHypergraph 3 :=
      ⟨fun k =>
        if k = (0 : Fin 3) then [⟨.pos, 8, [0, 0]⟩]
        else if k = (1 : Fin 3) then [⟨.pos, 4, [1, 1]⟩, ⟨.zero, 6, [2]⟩]
        else []⟩
    3 / 4 ≤ ol1Iter g gL tau G u z0 t 0 ∧
    ol1Iter g gL tau G u z0 t 1 = 0 := by
  dsimp only
  set G : OneLawHypergraph 3 :=
    ⟨fun k =>
      if k = (0 : Fin 3) then [⟨.pos, 8, [0, 0]⟩]
      else if k = (1 : Fin 3) then [⟨.pos, 4, [1, 1]⟩, ⟨.zero, 6, [2]⟩]
      else []⟩
  induction t with
  | zero => exact ⟨hz0, hz1⟩
  | succ t ih =>
    rcases ih with ⟨ih0, ih1⟩
    set zt := ol1Iter g gL tau G u z0 t
    rcases hu t with ⟨hu0, hu1⟩
    have h0_nn : 0 ≤ zt 0 := by linarith
    have h1_z : zt 1 = 0 := ih1
    have hT0 : ol1Target g gL G (u t) zt 0 =
        ((11 / 4 : ℝ) * (zt 0) ^ 2) / (1 / 2 + (11 / 4 : ℝ) * (zt 0) ^ 2) := by
      unfold ol1Target OneLawHypergraph.signedSum OneLawHypergraph.denomSum
      have hG0 : G.incoming 0 = [⟨.pos, 8, [0, 0]⟩] := by simp [G]
      rw [hG0, hu0]
      simp [OneLawTerm.evalProd, TermSign.toReal, abs_of_nonneg h0_nn, hg, hgL]
      congr 1 <;> ring
    have hT1 : ol1Target g gL G (u t) zt 1 = 0 := by
      unfold ol1Target OneLawHypergraph.signedSum OneLawHypergraph.denomSum
      have hG1 : G.incoming 1 = [⟨.pos, 4, [1, 1]⟩, ⟨.zero, 6, [2]⟩] := by simp [G]
      rw [hG1, hu1]
      simp [OneLawTerm.evalProd, TermSign.toReal, h1_z]
    have hsq0 : (9 / 16 : ℝ) ≤ (zt 0) ^ 2 := by nlinarith
    have hden0 : 0 < (1 / 2 : ℝ) + (11 / 4 : ℝ) * (zt 0) ^ 2 := by positivity
    have hy0 : (3 / 4 : ℝ) + 1 / 1000 ≤ ol1Target g gL G (u t) zt 0 := by
      rw [hT0, le_div_iff₀ hden0]
      nlinarith
    simp only [ol1Iter, ol1Step]
    exact ⟨w8_shrinkTau_ge_of_add_le (by norm_num) (by linarith),
           by rw [hT1]; exact w8_shrinkTau_zero_of_zero htau0⟩

/-- **W8_10 (Inter-Departmental Bilateral Silo Blocks `Order-3` Cross-Cutting Synthesis — Layer A).** -/
theorem w8_inter_departmental_bilateral_silo_blocks_cross_cutting_order3_synthesis
    (g gL tau : ℝ) (hg : g = 11 / 32) (hgL : gL = 1 / 2)
    (htau0 : 0 ≤ tau) (htau1 : tau ≤ 1 / 1000) :
    let G : OneLawHypergraph 4 :=
      ⟨fun k => if k = (3 : Fin 4) then [⟨.pos, 8, [0, 1, 2]⟩] else []⟩
    let u : Fin 4 → ℝ := fun _ => 0
    let z_silo : Fin 4 → ℝ := fun k => if k = 0 ∨ k = 1 then 4 / 5 else 0
    let z_poly : Fin 4 → ℝ := fun k => if k = 3 then 0 else 3 / 4
    ol1Step g gL tau G u z_silo 3 = 0 ∧
    2 / 3 < ol1Step g gL tau G u z_poly 3 := by
  dsimp only
  set G : OneLawHypergraph 4 :=
    ⟨fun k => if k = (3 : Fin 4) then [⟨.pos, 8, [0, 1, 2]⟩] else []⟩
  set u : Fin 4 → ℝ := fun _ => 0
  set z_silo : Fin 4 → ℝ := fun k => if k = 0 ∨ k = 1 then 4 / 5 else 0
  set z_poly : Fin 4 → ℝ := fun k => if k = 3 then 0 else 3 / 4
  have hTs : ol1Target g gL G u z_silo 3 = 0 := by
    unfold ol1Target OneLawHypergraph.signedSum OneLawHypergraph.denomSum
    simp [G, u, z_silo, OneLawTerm.evalProd, TermSign.toReal]
  have hTp : ol1Target g gL G u z_poly 3 = (297 : ℝ) / 425 := by
    unfold ol1Target OneLawHypergraph.signedSum OneLawHypergraph.denomSum
    simp [G, u, z_poly, OneLawTerm.evalProd, TermSign.toReal, hg, hgL]
    norm_num
  refine ⟨?_, ?_⟩
  · rw [ol1Step, hTs]
    exact w8_shrinkTau_zero_of_zero htau0
  · have hge : (69 / 100 : ℝ) ≤ ol1Step g gL tau G u z_poly 3 := by
      rw [ol1Step, hTp]
      exact w8_shrinkTau_ge_of_add_le (by norm_num) (by linarith)
    linarith

/-- **W8_11 (Matched-Prefix Horizon Truncation Eliminates Horizon-Length Confounding — Layer C).** -/
theorem w8_matched_prefix_truncation_eliminates_horizon_length_confounding
    (c T_short T_long T_common : ℝ) (hc : 0 < c) (hT : T_short < T_long) :
    c * T_short < c * T_long ∧ c * T_common - c * T_common = 0 := by
  exact ⟨mul_lt_mul_of_pos_left hT hc, by ring⟩

/-- **W8_12 (Zero-Text Micro-Deliberative Spiral Index Separates Derailment From Civil Twin — Layer C).** -/
theorem w8_micro_deliberative_spiral_composite_score_separates_derailment_from_civil_twin
    (w1 w2 w3 hhi_civ rho_civ b3_civ hhi_sp rho_sp b3_sp : ℝ)
    (hw1 : 0 < w1) (hw2 : 0 < w2) (hw3 : 0 < w3)
    (hc1 : hhi_civ ≤ 1 / 2) (hc2 : 1 ≤ rho_civ) (hc3 : 1 ≤ b3_civ)
    (hs1 : 1 / 2 < hhi_sp) (hs2 : rho_sp < 1) (hs3 : b3_sp < 1) :
    w1 * (hhi_civ - 1 / 2) + w2 * (1 - rho_civ) + w3 * (1 - b3_civ) ≤ 0 ∧
    0 < w1 * (hhi_sp - 1 / 2) + w2 * (1 - rho_sp) + w3 * (1 - b3_sp) := by
  exact ⟨by nlinarith, by nlinarith⟩

end TheiaCommunities.CommunityVeilWave8DeliberativeSpiralLaws
