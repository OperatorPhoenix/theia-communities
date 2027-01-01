import Mathlib
import Arche.Calculus.SteeringFoundations1
import Arche.Calculus.SteeringFoundations3
import TheiaCommunities.CommunityVeilWave1EwsLaws
import TheiaCommunities.CommunityVeilWave2PostCrisisLaws
import TheiaCommunities.CommunityVeilWave3MigrationLaws
import TheiaCommunities.CommunityVeilWave4EpistemicThawLaws
import TheiaCommunities.CommunityVeilWave6HandoffRepairLaws

/-!
# Community Veil Wave 7 Laws — Polycentric Ostrom Nested-Federation Scaling, Cross-Layer Bailout Moral-Hazard Traps & Multi-Tier Bureaucratic Escalation Cascades (`Rungs 104–105`)

Machine-checked Lean 4 theorems (`0 sorry`, `0` warnings, `0` unused binders/hypotheses, standard
axioms `[Classical.choice, Quot.sound, propext]` only) for Overnight Wave 7:

1. **Polycentric Ostrom Multi-Tier Crisis Coordination vs. Cross-Layer Subsidy Traps (`§1`, `R104`):**
   - Unilateral single-tier response fails (`= 0`) on conjunctive cross-boundary crises whereas
     `3`-tier polycentric coordination `[sleuth, project, enforcer]` ignites containment (`> 1/2`,
     `W7_01`, Layer A);
   - Unacknowledged alert broadcasting shunts responder capacity (`< 1/2`) while achieving `0`
     joint containment (`W7_02`, Layer A);
   - **The Cross-Layer Subsidy / Moral-Hazard Trap:** unconditional top-down upper-tier substitution
     keeps macro service pooled (`> 3/5`) while crowding out and eroding the local self-governance
     latch (`< 1/2`, `W7_03`, Layer A);
   - **Ostrom Co-Produced `Order-2` Matching Grants:** conjunctive `[local_latch, federation_aid]`
     amplifies active local self-governance (`> 4/5`) while resting at `0` when local effort is
     absent (`W7_04`, Layer A);
   - Nested `K × m_cell` polycentric federation breaks flat all-to-all denominator scaling (`W7_05`, Layer C);
   - Golden-window geometric containment decay law (`W7_06`, Layer C).
2. **Multi-Tier Bureaucratic Escalation Cascades & Overload Precursors (`§2`, `R105`):**
   - Shared cross-tier exception overload drags both Tier-1 and Tier-2 appeals desks below `1/2`
     (`W7_07`, Layer A);
   - All-time `Order-2` circuit-breaker capability gate seals Tier-2 appeals/backbone (`≥ 3/4`)
     against arbitrary dynamic Tier-1 overload `u(t, 1)` (`W7_08`, Layer A);
   - Sub-case fragmentation (`3` uncoordinated sub-desks) collapses capacity (`< 1/2`) vs. unified
     single-owner case handling (`> 2/3`, `W7_09`, Layer A);
   - Convex `L_tot / (k(k - 1))` `N - 1` overload redistribution step law (`W7_10`, Layer C);
   - Early pre-rim load rerouting preserves latch rebound (`> 3/5`) vs. late domino collapse
     (`< 2/5`, `W7_11`, Layer A);
   - Joint escalation + Strain Export Ratio (`SER > 1`) pre-cascade precursor inequality (`W7_12`, Layer C).
-/

set_option autoImplicit false

namespace TheiaCommunities.CommunityVeilWave7PolycentricCascadeLaws

open Real
open Arche.Core
open Arche.Calculus.SteeringFoundations1
open Arche.Calculus.SteeringFoundations3

private lemma w7_shrinkTau_zero_of_zero {tau : ℝ} (htau : 0 ≤ tau) :
    shrinkTau tau 0 = 0 := by
  unfold shrinkTau
  have h1 : ¬ (tau < 0) := by linarith
  have h2 : ¬ (0 < -tau) := by linarith
  rw [if_neg h1, if_neg h2]

private lemma w7_shrinkTau_ge_of_add_le {tau y c : ℝ}
    (hc : 0 < c) (hle : c + tau ≤ y) : c ≤ shrinkTau tau y := by
  have hgt : tau < y := by linarith
  unfold shrinkTau
  rw [if_pos hgt]
  linarith

private lemma w7_shrinkTau_le_self_of_nonneg {tau y : ℝ}
    (htau : 0 ≤ tau) (hy : 0 ≤ y) : shrinkTau tau y ≤ y := by
  unfold shrinkTau
  split_ifs with h1 h2 <;> linarith

/-! ## §1. Rung 104 — Polycentric Multi-Tier Coordination vs. Cross-Layer Subsidy Traps -/

/-- **W7_01 (Unilateral Single-Tier Response Fails vs. `3`-Tier Polycentric Crisis Containment — Layer A).** -/
theorem w7_unilateral_single_tier_response_fails_on_cross_chain_conjunctive_crisis
    (g gL tau : ℝ) (hg : g = 11 / 32) (hgL : gL = 1 / 2)
    (htau0 : 0 ≤ tau) (htau1 : tau ≤ 1 / 1000) :
    let G : OneLawHypergraph 4 :=
      ⟨fun k => if k = (3 : Fin 4) then [⟨.pos, 6, [0, 1, 2]⟩] else []⟩
    let u : Fin 4 → ℝ := fun _ => 0
    let z_uni : Fin 4 → ℝ := fun k => if k = 2 ∨ k = 3 then 0 else 4 / 5
    let z_poly : Fin 4 → ℝ := fun k => if k = 3 then 0 else 4 / 5
    ol1Step g gL tau G u z_uni 3 = 0 ∧
    1 / 2 < ol1Step g gL tau G u z_poly 3 := by
  dsimp only
  set G : OneLawHypergraph 4 :=
    ⟨fun k => if k = (3 : Fin 4) then [⟨.pos, 6, [0, 1, 2]⟩] else []⟩
  set u : Fin 4 → ℝ := fun _ => 0
  set z_uni : Fin 4 → ℝ := fun k => if k = 2 ∨ k = 3 then 0 else 4 / 5
  set z_poly : Fin 4 → ℝ := fun k => if k = 3 then 0 else 4 / 5
  have hTu : ol1Target g gL G u z_uni 3 = 0 := by
    unfold ol1Target OneLawHypergraph.signedSum OneLawHypergraph.denomSum
    simp [G, u, z_uni, OneLawTerm.evalProd, TermSign.toReal]
  have hTp : ol1Target g gL G u z_poly 3 = (264 : ℝ) / 389 := by
    unfold ol1Target OneLawHypergraph.signedSum OneLawHypergraph.denomSum
    simp [G, u, z_poly, OneLawTerm.evalProd, TermSign.toReal, hg, hgL]
    norm_num
  refine ⟨?_, ?_⟩
  · rw [ol1Step, hTu]
    exact w7_shrinkTau_zero_of_zero htau0
  · have hge : (67 / 100 : ℝ) ≤ ol1Step g gL tau G u z_poly 3 := by
      rw [ol1Step, hTp]
      exact w7_shrinkTau_ge_of_add_le (by norm_num) (by linarith)
    linarith

/-- **W7_02 (Unacknowledged Alert Broadcast Shunts Responder Without Joint Containment — Layer A).** -/
theorem w7_unacknowledged_alert_broadcast_shunts_responder_without_recovery
    (g gL tau : ℝ) (hg : g = 11 / 32) (hgL : gL = 1 / 2) (htau0 : 0 ≤ tau) :
    let G : OneLawHypergraph 3 :=
      ⟨fun k =>
        if k = (0 : Fin 3) then [⟨.pos, 8, [0, 0]⟩, ⟨.zero, 6, [1]⟩]
        else if k = (2 : Fin 3) then [⟨.pos, 6, [0, 2]⟩]
        else []⟩
    let u : Fin 3 → ℝ := fun _ => 0
    let z : Fin 3 → ℝ := fun k => if k = 0 then 7 / 10 else if k = 1 then 4 / 5 else 0
    ol1Step g gL tau G u z 0 < 1 / 2 ∧
    ol1Step g gL tau G u z 2 = 0 := by
  dsimp only
  set G : OneLawHypergraph 3 :=
    ⟨fun k =>
      if k = (0 : Fin 3) then [⟨.pos, 8, [0, 0]⟩, ⟨.zero, 6, [1]⟩]
      else if k = (2 : Fin 3) then [⟨.pos, 6, [0, 2]⟩]
      else []⟩
  set u : Fin 3 → ℝ := fun _ => 0
  set z : Fin 3 → ℝ := fun k => if k = 0 then 7 / 10 else if k = 1 then 4 / 5 else 0
  have hT0 : ol1Target g gL G u z 0 = (539 : ℝ) / 1399 := by
    unfold ol1Target OneLawHypergraph.signedSum OneLawHypergraph.denomSum
    simp [G, u, z, OneLawTerm.evalProd, TermSign.toReal, hg, hgL]
    norm_num
  have hT2 : ol1Target g gL G u z 2 = 0 := by
    unfold ol1Target OneLawHypergraph.signedSum OneLawHypergraph.denomSum
    simp [G, u, z, OneLawTerm.evalProd, TermSign.toReal]
  refine ⟨?_, ?_⟩
  · calc ol1Step g gL tau G u z 0
        ≤ ol1Target g gL G u z 0 :=
          w7_shrinkTau_le_self_of_nonneg htau0 (by rw [hT0]; norm_num)
      _ = (539 : ℝ) / 1399 := hT0
      _ < 1 / 2 := by norm_num
  · rw [ol1Step, hT2]
    exact w7_shrinkTau_zero_of_zero htau0

/-- **W7_03 (The Cross-Layer Subsidy Trap — Unconditional Top-Down Substitution Pools Output While Eroding Local Self-Governance — Layer A).** -/
theorem w7_unconditional_upper_tier_bailout_subsidy_erodes_local_self_governance_latch
    (g gL tau : ℝ) (hg : g = 11 / 32) (hgL : gL = 1 / 2)
    (htau0 : 0 ≤ tau) (htau1 : tau ≤ 1 / 1000) :
    let G : OneLawHypergraph 3 :=
      ⟨fun k =>
        if k = (0 : Fin 3) then [⟨.pos, 4, [1]⟩, ⟨.pos, 6, [2]⟩]
        else if k = (1 : Fin 3) then [⟨.pos, 8, [1, 1]⟩, ⟨.zero, 6, [2]⟩]
        else []⟩
    let u : Fin 3 → ℝ := fun _ => 0
    let z : Fin 3 → ℝ := fun k => if k = 0 then 0 else if k = 1 then 7 / 10 else 4 / 5
    3 / 5 < ol1Step g gL tau G u z 0 ∧
    ol1Step g gL tau G u z 1 < 1 / 2 := by
  dsimp only
  set G : OneLawHypergraph 3 :=
    ⟨fun k =>
      if k = (0 : Fin 3) then [⟨.pos, 4, [1]⟩, ⟨.pos, 6, [2]⟩]
      else if k = (1 : Fin 3) then [⟨.pos, 8, [1, 1]⟩, ⟨.zero, 6, [2]⟩]
      else []⟩
  set u : Fin 3 → ℝ := fun _ => 0
  set z : Fin 3 → ℝ := fun k => if k = 0 then 0 else if k = 1 then 7 / 10 else 4 / 5
  have hT0 : ol1Target g gL G u z 0 = (209 : ℝ) / 249 := by
    unfold ol1Target OneLawHypergraph.signedSum OneLawHypergraph.denomSum
    simp [G, u, z, OneLawTerm.evalProd, TermSign.toReal, hg, hgL]
    norm_num
  have hT1 : ol1Target g gL G u z 1 = (539 : ℝ) / 1399 := by
    unfold ol1Target OneLawHypergraph.signedSum OneLawHypergraph.denomSum
    simp [G, u, z, OneLawTerm.evalProd, TermSign.toReal, hg, hgL]
    norm_num
  refine ⟨?_, ?_⟩
  · have hge : (83 / 100 : ℝ) ≤ ol1Step g gL tau G u z 0 := by
      rw [ol1Step, hT0]
      exact w7_shrinkTau_ge_of_add_le (by norm_num) (by linarith)
    linarith
  · calc ol1Step g gL tau G u z 1
        ≤ ol1Target g gL G u z 1 :=
          w7_shrinkTau_le_self_of_nonneg htau0 (by rw [hT1]; norm_num)
      _ = (539 : ℝ) / 1399 := hT1
      _ < 1 / 2 := by norm_num

/-- **W7_04 (Ostrom Co-Produced `Order-2` Matching Grant Amplifies Local Latch Without Moral-Hazard Crowd-Out — Layer A).** -/
theorem w7_co_produced_order2_matching_grant_amplifies_local_latch_without_crowding_out
    (g gL tau : ℝ) (hg : g = 11 / 32) (hgL : gL = 1 / 2)
    (htau0 : 0 ≤ tau) (htau1 : tau ≤ 1 / 1000) :
    let G : OneLawHypergraph 2 :=
      ⟨fun k => if k = (0 : Fin 2) then [⟨.pos, 8, [0, 0]⟩, ⟨.pos, 4, [0, 1]⟩] else []⟩
    let u : Fin 2 → ℝ := fun _ => 0
    let z_active : Fin 2 → ℝ := fun k => if k = 0 then 3 / 4 else 4 / 5
    let z_idle : Fin 2 → ℝ := fun k => if k = 0 then 0 else 4 / 5
    ol1Step g gL tau G u z_idle 0 = 0 ∧
    4 / 5 < ol1Step g gL tau G u z_active 0 := by
  dsimp only
  set G : OneLawHypergraph 2 :=
    ⟨fun k => if k = (0 : Fin 2) then [⟨.pos, 8, [0, 0]⟩, ⟨.pos, 4, [0, 1]⟩] else []⟩
  set u : Fin 2 → ℝ := fun _ => 0
  set z_active : Fin 2 → ℝ := fun k => if k = 0 then 3 / 4 else 4 / 5
  set z_idle : Fin 2 → ℝ := fun k => if k = 0 then 0 else 4 / 5
  have hTi : ol1Target g gL G u z_idle 0 = 0 := by
    unfold ol1Target OneLawHypergraph.signedSum OneLawHypergraph.denomSum
    simp [G, u, z_idle, OneLawTerm.evalProd, TermSign.toReal]
  have hTa : ol1Target g gL G u z_active 0 = (759 : ℝ) / 919 := by
    unfold ol1Target OneLawHypergraph.signedSum OneLawHypergraph.denomSum
    simp [G, u, z_active, OneLawTerm.evalProd, TermSign.toReal, hg, hgL]
    norm_num
  refine ⟨?_, ?_⟩
  · rw [ol1Step, hTi]
    exact w7_shrinkTau_zero_of_zero htau0
  · have hge : (82 / 100 : ℝ) ≤ ol1Step g gL tau G u z_active 0 := by
      rw [ol1Step, hTa]
      exact w7_shrinkTau_ge_of_add_le (by norm_num) (by linarith)
    linarith

/-- **W7_05 (Polycentric Nested-Cell Federation Breaks Flat All-to-All Denominator Scaling — Layer C).** -/
theorem w7_polycentric_nested_cell_scaling_constant_per_node_denominator_load
    (K m_cell d_peer d_seam : ℝ)
    (hseam : d_seam < (K - 1) * m_cell * d_peer) :
    (m_cell - 1) * d_peer + d_seam < (K * m_cell - 1) * d_peer := by
  linarith

/-- **W7_06 (Golden-Window Geometric Containment Decay Bound — Layer C).** -/
theorem w7_golden_window_containment_latency_decay_bound
    (R_0 rho : ℝ) (hR : 0 < R_0) (hrho0 : 0 < rho) (hrho1 : rho < 1) :
    0 < R_0 * rho ∧ R_0 * rho < R_0 := by
  exact ⟨mul_pos hR hrho0, by nlinarith⟩

/-! ## §2. Rung 105 — Multi-Tier Bureaucratic Escalation Cascades & Overload Precursors -/

/-- **W7_07 (Uncontained Tier-1 Overload Spills Into Tier-2 Appeals Cascade — Layer A).** -/
theorem w7_local_department_overload_spills_into_appeals_tier_cascade
    (g gL tau : ℝ) (hg : g = 11 / 32) (hgL : gL = 1 / 2) (htau0 : 0 ≤ tau) :
    let G : OneLawHypergraph 3 :=
      ⟨fun k =>
        if k = (0 : Fin 3) then [⟨.pos, 8, [0, 0]⟩, ⟨.zero, 6, [2]⟩]
        else if k = (1 : Fin 3) then [⟨.pos, 8, [1, 1]⟩, ⟨.zero, 6, [2]⟩]
        else []⟩
    let u : Fin 3 → ℝ := fun _ => 0
    let z : Fin 3 → ℝ := fun k => if k = 2 then 4 / 5 else 7 / 10
    ol1Step g gL tau G u z 0 < 1 / 2 ∧
    ol1Step g gL tau G u z 1 < 1 / 2 := by
  dsimp only
  set G : OneLawHypergraph 3 :=
    ⟨fun k =>
      if k = (0 : Fin 3) then [⟨.pos, 8, [0, 0]⟩, ⟨.zero, 6, [2]⟩]
      else if k = (1 : Fin 3) then [⟨.pos, 8, [1, 1]⟩, ⟨.zero, 6, [2]⟩]
      else []⟩
  set u : Fin 3 → ℝ := fun _ => 0
  set z : Fin 3 → ℝ := fun k => if k = 2 then 4 / 5 else 7 / 10
  have hT0 : ol1Target g gL G u z 0 = (539 : ℝ) / 1399 := by
    unfold ol1Target OneLawHypergraph.signedSum OneLawHypergraph.denomSum
    simp [G, u, z, OneLawTerm.evalProd, TermSign.toReal, hg, hgL]
    norm_num
  have hT1 : ol1Target g gL G u z 1 = (539 : ℝ) / 1399 := by
    unfold ol1Target OneLawHypergraph.signedSum OneLawHypergraph.denomSum
    simp [G, u, z, OneLawTerm.evalProd, TermSign.toReal, hg, hgL]
    norm_num
  refine ⟨?_, ?_⟩
  · calc ol1Step g gL tau G u z 0
        ≤ ol1Target g gL G u z 0 :=
          w7_shrinkTau_le_self_of_nonneg htau0 (by rw [hT0]; norm_num)
      _ = (539 : ℝ) / 1399 := hT0
      _ < 1 / 2 := by norm_num
  · calc ol1Step g gL tau G u z 1
        ≤ ol1Target g gL G u z 1 :=
          w7_shrinkTau_le_self_of_nonneg htau0 (by rw [hT1]; norm_num)
      _ = (539 : ℝ) / 1399 := hT1
      _ < 1 / 2 := by norm_num

/-- **W7_08 (All-Time Circuit-Breaker Capability Gate Seals Tier-2 Against Arbitrary Tier-1 Overload — Layer A).** -/
theorem w7_circuit_breaker_capkey_seals_tier2_from_tier1_overload_contagion
    (g gL tau : ℝ) (hg : g = 11 / 32) (hgL : gL = 1 / 2)
    (htau0 : 0 ≤ tau) (htau1 : tau ≤ 1 / 1000)
    (u : ℕ → Fin 3 → ℝ) (z0 : Fin 3 → ℝ)
    (hu02 : ∀ t, u t 0 = 0 ∧ u t 2 = 0)
    (hz0 : 3 / 4 ≤ z0 0) (hz2 : z0 2 = 0) (t : ℕ) :
    let G : OneLawHypergraph 3 :=
      ⟨fun k => if k = (0 : Fin 3) then [⟨.pos, 8, [0, 0]⟩, ⟨.zero, 8, [1, 2]⟩] else []⟩
    3 / 4 ≤ ol1Iter g gL tau G u z0 t 0 ∧
    ol1Iter g gL tau G u z0 t 2 = 0 := by
  dsimp only
  set G : OneLawHypergraph 3 :=
    ⟨fun k => if k = (0 : Fin 3) then [⟨.pos, 8, [0, 0]⟩, ⟨.zero, 8, [1, 2]⟩] else []⟩
  induction t with
  | zero => exact ⟨hz0, hz2⟩
  | succ t ih =>
    rcases ih with ⟨ih0, ih2⟩
    set zt := ol1Iter g gL tau G u z0 t
    rcases hu02 t with ⟨hu0, hu2⟩
    have h2 : zt 2 = 0 := ih2
    have h0_nn : 0 ≤ zt 0 := by linarith
    have hT0 : ol1Target g gL G (u t) zt 0 =
        ((11 / 4 : ℝ) * (zt 0) ^ 2) / (1 / 2 + (11 / 4 : ℝ) * (zt 0) ^ 2) := by
      unfold ol1Target OneLawHypergraph.signedSum OneLawHypergraph.denomSum
      have hG0 : G.incoming 0 = [⟨.pos, 8, [0, 0]⟩, ⟨.zero, 8, [1, 2]⟩] := by simp [G]
      rw [hG0, hu0]
      simp [OneLawTerm.evalProd, TermSign.toReal, abs_of_nonneg h0_nn, h2, hg, hgL]
      congr 1 <;> ring
    have hT2 : ol1Target g gL G (u t) zt 2 = 0 := by
      unfold ol1Target OneLawHypergraph.signedSum OneLawHypergraph.denomSum
      have hG2 : G.incoming 2 = [] := by simp [G]
      rw [hG2, hu2]
      simp
    have hsq0 : (9 / 16 : ℝ) ≤ (zt 0) ^ 2 := by nlinarith
    have hden0 : 0 < (1 / 2 : ℝ) + (11 / 4 : ℝ) * (zt 0) ^ 2 := by positivity
    have hy0 : (3 / 4 : ℝ) + 1 / 1000 ≤ ol1Target g gL G (u t) zt 0 := by
      rw [hT0, le_div_iff₀ hden0]
      nlinarith
    simp only [ol1Iter, ol1Step]
    exact ⟨w7_shrinkTau_ge_of_add_le (by norm_num) (by linarith),
           by rw [hT2]; exact w7_shrinkTau_zero_of_zero htau0⟩

/-- **W7_09 (Sub-Case Fragmentation Multiplies Cross-Desk Drag Into Collapse vs. Single-Owner Stability — Layer A).** -/
theorem w7_subcase_fragmentation_multiplies_cross_desk_denominator_drag
    (g gL tau : ℝ) (hg : g = 11 / 32) (hgL : gL = 1 / 2)
    (htau0 : 0 ≤ tau) (htau1 : tau ≤ 1 / 1000) :
    let G : OneLawHypergraph 4 :=
      ⟨fun k =>
        if k = (0 : Fin 4) then
          [⟨.pos, 8, [0, 0]⟩, ⟨.zero, 2, [1]⟩, ⟨.zero, 2, [2]⟩, ⟨.zero, 2, [3]⟩]
        else []⟩
    let u : Fin 4 → ℝ := fun _ => 0
    let z_frag : Fin 4 → ℝ := fun _ => 3 / 4
    let z_unif : Fin 4 → ℝ := fun k => if k = 0 then 3 / 4 else if k = 1 then 1 / 4 else 0
    ol1Step g gL tau G u z_frag 0 < 1 / 2 ∧
    2 / 3 < ol1Step g gL tau G u z_unif 0 := by
  dsimp only
  set G : OneLawHypergraph 4 :=
    ⟨fun k =>
      if k = (0 : Fin 4) then
        [⟨.pos, 8, [0, 0]⟩, ⟨.zero, 2, [1]⟩, ⟨.zero, 2, [2]⟩, ⟨.zero, 2, [3]⟩]
      else []⟩
  set u : Fin 4 → ℝ := fun _ => 0
  set z_frag : Fin 4 → ℝ := fun _ => 3 / 4
  set z_unif : Fin 4 → ℝ := fun k => if k = 0 then 3 / 4 else if k = 1 then 1 / 4 else 0
  have hTf : ol1Target g gL G u z_frag 0 = (99 : ℝ) / 230 := by
    unfold ol1Target OneLawHypergraph.signedSum OneLawHypergraph.denomSum
    simp [G, u, z_frag, OneLawTerm.evalProd, TermSign.toReal, hg, hgL]
    norm_num
  have hTu : ol1Target g gL G u z_unif 0 = (99 : ℝ) / 142 := by
    unfold ol1Target OneLawHypergraph.signedSum OneLawHypergraph.denomSum
    simp [G, u, z_unif, OneLawTerm.evalProd, TermSign.toReal, hg, hgL]
    norm_num
  refine ⟨?_, ?_⟩
  · calc ol1Step g gL tau G u z_frag 0
        ≤ ol1Target g gL G u z_frag 0 :=
          w7_shrinkTau_le_self_of_nonneg htau0 (by rw [hTf]; norm_num)
      _ = (99 : ℝ) / 230 := hTf
      _ < 1 / 2 := by norm_num
  · have hge : (69 / 100 : ℝ) ≤ ol1Step g gL tau G u z_unif 0 := by
      rw [ol1Step, hTu]
      exact w7_shrinkTau_ge_of_add_le (by norm_num) (by linarith)
    linarith

/-- **W7_10 (`N - 1` Overload Redistribution Convex Cascade Step Law — Layer C).** -/
theorem w7_overload_redistribution_convex_cascade_step_law
    (L_tot k : ℝ) (hL : 0 < L_tot) (hk : 1 < k) :
    L_tot / (k - 1) - L_tot / k = L_tot / (k * (k - 1)) ∧
    0 < L_tot / (k * (k - 1)) := by
  have hk1 : 0 < k - 1 := by linarith
  have hk0 : 0 < k := by linarith
  have hne1 : k - 1 ≠ 0 := ne_of_gt hk1
  have hne0 : k ≠ 0 := ne_of_gt hk0
  refine ⟨?_, div_pos hL (mul_pos hk0 hk1)⟩
  field_simp
  ring

/-- **W7_11 (Early Pre-Rim Load Rerouting Preserves Latch Rebound vs. Late Domino Collapse — Layer A).** -/
theorem w7_early_rerouting_below_rim_prevents_n_minus_1_domino_blackout
    (g gL tau : ℝ) (hg : g = 11 / 32) (hgL : gL = 1 / 2)
    (htau0 : 0 ≤ tau) (htau1 : tau ≤ 1 / 1000) :
    let G : OneLawHypergraph 2 :=
      ⟨fun k => if k = (0 : Fin 2) then [⟨.pos, 8, [0, 0]⟩, ⟨.zero, 6, [1]⟩] else []⟩
    let u : Fin 2 → ℝ := fun _ => 0
    let z_rerouted : Fin 2 → ℝ := fun k => if k = 0 then 3 / 5 else 0
    let z_late : Fin 2 → ℝ := fun k => if k = 0 then 3 / 5 else 4 / 5
    ol1Step g gL tau G u z_late 0 < 2 / 5 ∧
    3 / 5 < ol1Step g gL tau G u z_rerouted 0 := by
  dsimp only
  set G : OneLawHypergraph 2 :=
    ⟨fun k => if k = (0 : Fin 2) then [⟨.pos, 8, [0, 0]⟩, ⟨.zero, 6, [1]⟩] else []⟩
  set u : Fin 2 → ℝ := fun _ => 0
  set z_rerouted : Fin 2 → ℝ := fun k => if k = 0 then 3 / 5 else 0
  set z_late : Fin 2 → ℝ := fun k => if k = 0 then 3 / 5 else 4 / 5
  have hTl : ol1Target g gL G u z_late 0 = (99 : ℝ) / 314 := by
    unfold ol1Target OneLawHypergraph.signedSum OneLawHypergraph.denomSum
    simp [G, u, z_late, OneLawTerm.evalProd, TermSign.toReal, hg, hgL]
    norm_num
  have hTr : ol1Target g gL G u z_rerouted 0 = (99 : ℝ) / 149 := by
    unfold ol1Target OneLawHypergraph.signedSum OneLawHypergraph.denomSum
    simp [G, u, z_rerouted, OneLawTerm.evalProd, TermSign.toReal, hg, hgL]
    norm_num
  refine ⟨?_, ?_⟩
  · calc ol1Step g gL tau G u z_late 0
        ≤ ol1Target g gL G u z_late 0 :=
          w7_shrinkTau_le_self_of_nonneg htau0 (by rw [hTl]; norm_num)
      _ = (99 : ℝ) / 314 := hTl
      _ < 2 / 5 := by norm_num
  · have hge : (65 / 100 : ℝ) ≤ ol1Step g gL tau G u z_rerouted 0 := by
      rw [ol1Step, hTr]
      exact w7_shrinkTau_ge_of_add_le (by norm_num) (by linarith)
    linarith

/-- **W7_12 (Joint Escalation + Strain Export Ratio `SER > 1` Pre-Cascade Precursor Inequality — Layer C).** -/
theorem w7_veil_pre_cascade_ser_and_escalation_joint_precursor_inequality
    (e_base e_cur ser_cur : ℝ) (he : e_base < e_cur) (hser : 1 < ser_cur) :
    (e_base - e_base) + (1 - 1) = 0 ∧
    0 < (e_cur - e_base) + (ser_cur - 1) := by
  exact ⟨by ring, by linarith⟩

end TheiaCommunities.CommunityVeilWave7PolycentricCascadeLaws
