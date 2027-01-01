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
import TheiaCommunities.CommunityVeilWave10KnowledgeCommonsLaws

/-!
# Community Veil Wave 11 Laws — Supply-Chain `3`-Way Match Synchronization, Bullwhip Change-Order Rework, Financial Credit-Underwriting Abandonment & Shotgun Offer Dilution (`Rungs 112–113`)

Machine-checked Lean 4 theorems (`0 sorry`, `0` warnings, `0` unused binders/hypotheses, standard
axioms `[Classical.choice, Quot.sound, propext]` only) for Overnight Wave 11:

1. **Supply-Chain `3`-Way Match Settlement, Maverick Invoice Bypass & Bullwhip Change-Order Rework (`§1`, `R112`):**
   - `Order-3` `3`-Way Match (`PO * GoodsReceipt * Invoice`) freezes at exact `0` when goods receipt
     is missing (`z_1 = 0`, payment block) and clears `> 7/10` when all three procurement legs
     coincide (`W11_01`, Layer A);
   - Maverick retroactive invoice bypass (`Invoice` arriving before `PO` approval) injects an
     unshunted compliance exception load `(0, 8, [1])` that collapses compliance hub capacity from
     `> 3/4` down to `< 2/5` (`W11_02`, Layer A);
   - Bullwhip mid-flight `Change Price` / `Change Quantity` rework shunts (`k = 3` shunts of `m = 4`)
     collapse vendor fulfillment from `> 3/4` down below `1/3` (`W11_03`, Layer A);
   - Pre-approved catalog frame-contract `Order-2` exception gating seals procurement hub capacity
     `≥ 3/4` for all `t : ℕ` (`W11_04`, Layer A, composing `W7_08`);
   - Bullwhip lead-time variance amplification `V_0 < V_0 (1 + L β)` (`W11_05`, Layer C);
   - Payment-block exception backlog settlement rate decay (`W11_06`, Layer C).
2. **Financial Credit-Underwriting Document Rework, Shotgun Offer Dilution & Fraud Ring-Fencing (`§2`, `R113`):**
   - `A_Incomplete` document rework shunt `(0, 8, [1])` pushes an active loan applicant (`z_0 = 3/5`)
     strictly below the `4/11` abandonment separatrix (`11/41 < 4/11` -> `A_Cancelled`), whereas
     complete intake (`z_1 = 0`) lifts commitment `> 3/5` (`W11_07`, Layer A);
   - Shotgun `3`-offer self-competition (`[0, 1, 2]` mutually shunting `(0, 6, [peer])`) dilutes
     every offer below `2/5` (`33/109 < 2/5`), whereas a single tailored offer clears `> 7/10`
     (`W11_08`, Layer A);
   - Coupled point-of-intake completeness + underwriting lane (`m_self = 7` + `m_cross = 3`) holds
     both stages `≥ 3/4` for all `t : ℕ` (`W11_09`, Layer A);
   - Ring-fencing manual fraud/credit exception checks onto a dedicated lane preserves standard
     credit throughput `> 3/4` vs `< 2/5` when pooled (`W11_10`, Layer A);
   - Monotonic applicant conversion decay in underwriting turnaround latency (`W11_11`, Layer C);
   - Geometric rework touch-count amplification `1 < 1 / (1 - r)` (`W11_12`, Layer C).
-/

set_option autoImplicit false

namespace TheiaCommunities.CommunityVeilWave11SupplyCreditLaws

open Real
open Arche.Core
open Arche.Calculus.SteeringFoundations1
open Arche.Calculus.SteeringFoundations3

private lemma w11_shrinkTau_zero_of_zero {tau : ℝ} (htau : 0 ≤ tau) :
    shrinkTau tau 0 = 0 := by
  unfold shrinkTau
  have h1 : ¬ (tau < 0) := by linarith
  have h2 : ¬ (0 < -tau) := by linarith
  rw [if_neg h1, if_neg h2]

private lemma w11_shrinkTau_ge_of_add_le {tau y c : ℝ}
    (hc : 0 < c) (hle : c + tau ≤ y) : c ≤ shrinkTau tau y := by
  have hgt : tau < y := by linarith
  unfold shrinkTau
  rw [if_pos hgt]
  linarith

private lemma w11_shrinkTau_le_self_of_nonneg {tau y : ℝ}
    (htau : 0 ≤ tau) (hy : 0 ≤ y) : shrinkTau tau y ≤ y := by
  unfold shrinkTau
  split_ifs with h1 h2 <;> linarith

/-! ## §1. Rung 112 — Supply-Chain `3`-Way Match Synchronization, Maverick Bypass & Bullwhip Rework -/

/-- **W11_01 (`3`-Way Match Settlement Clears Iff All Three Procurement Legs Present — Layer A).** -/
theorem w11_three_way_match_settlement_clears_iff_all_three_procurement_legs_present
    (g gL tau : ℝ) (hg : g = 11 / 32) (hgL : gL = 1 / 2)
    (htau0 : 0 ≤ tau) (htau1 : tau ≤ 1 / 1000) :
    let G : OneLawHypergraph 4 :=
      ⟨fun k => if k = (3 : Fin 4) then [⟨.pos, 8, [0, 1, 2]⟩] else []⟩
    let u : Fin 4 → ℝ := fun _ => 0
    let z_missing_gr : Fin 4 → ℝ := fun k => if k = 0 ∨ k = 2 then 4 / 5 else 0
    let z_matched : Fin 4 → ℝ := fun k => if k = 0 ∨ k = 1 then 4 / 5 else if k = 2 then 3 / 4 else 0
    ol1Step g gL tau G u z_missing_gr 3 = 0 ∧
    7 / 10 < ol1Step g gL tau G u z_matched 3 := by
  dsimp only
  set G : OneLawHypergraph 4 :=
    ⟨fun k => if k = (3 : Fin 4) then [⟨.pos, 8, [0, 1, 2]⟩] else []⟩
  set u : Fin 4 → ℝ := fun _ => 0
  set z_missing_gr : Fin 4 → ℝ := fun k => if k = 0 ∨ k = 2 then 4 / 5 else 0
  set z_matched : Fin 4 → ℝ := fun k => if k = 0 ∨ k = 1 then 4 / 5 else if k = 2 then 3 / 4 else 0
  have hTm : ol1Target g gL G u z_missing_gr 3 = 0 := by
    unfold ol1Target OneLawHypergraph.signedSum OneLawHypergraph.denomSum
    simp [G, u, z_missing_gr, OneLawTerm.evalProd, TermSign.toReal]
  have hTok : ol1Target g gL G u z_matched 3 = (66 : ℝ) / 91 := by
    unfold ol1Target OneLawHypergraph.signedSum OneLawHypergraph.denomSum
    simp [G, u, z_matched, OneLawTerm.evalProd, TermSign.toReal, hg, hgL]
    norm_num
  refine ⟨?_, ?_⟩
  · rw [ol1Step, hTm]
    exact w11_shrinkTau_zero_of_zero htau0
  · have hge : (71 / 100 : ℝ) ≤ ol1Step g gL tau G u z_matched 3 := by
      rw [ol1Step, hTok]
      exact w11_shrinkTau_ge_of_add_le (by norm_num) (by linarith)
    linarith

/-- **W11_02 (Maverick Retroactive Invoice Bypass Floods Procurement Compliance Hub — Layer A).** -/
theorem w11_maverick_retroactive_invoice_bypass_floods_procurement_compliance_hub
    (g gL tau : ℝ) (hg : g = 11 / 32) (hgL : gL = 1 / 2)
    (htau0 : 0 ≤ tau) (htau1 : tau ≤ 1 / 1000) :
    let G : OneLawHypergraph 2 :=
      ⟨fun k => if k = (0 : Fin 2) then [⟨.pos, 8, [0, 0]⟩, ⟨.zero, 8, [1]⟩] else []⟩
    let u : Fin 2 → ℝ := fun _ => 0
    let z_compliant : Fin 2 → ℝ := fun k => if k = 0 then 3 / 4 else 0
    let z_maverick : Fin 2 → ℝ := fun k => if k = 0 then 3 / 4 else 4 / 5
    3 / 4 < ol1Step g gL tau G u z_compliant 0 ∧
    ol1Step g gL tau G u z_maverick 0 < 2 / 5 := by
  dsimp only
  set G : OneLawHypergraph 2 :=
    ⟨fun k => if k = (0 : Fin 2) then [⟨.pos, 8, [0, 0]⟩, ⟨.zero, 8, [1]⟩] else []⟩
  set u : Fin 2 → ℝ := fun _ => 0
  set z_compliant : Fin 2 → ℝ := fun k => if k = 0 then 3 / 4 else 0
  set z_maverick : Fin 2 → ℝ := fun k => if k = 0 then 3 / 4 else 4 / 5
  have hTc : ol1Target g gL G u z_compliant 0 = (99 : ℝ) / 131 := by
    unfold ol1Target OneLawHypergraph.signedSum OneLawHypergraph.denomSum
    simp [G, u, z_compliant, OneLawTerm.evalProd, TermSign.toReal, hg, hgL]
    norm_num
  have hTm : ol1Target g gL G u z_maverick 0 = (55 : ℝ) / 151 := by
    unfold ol1Target OneLawHypergraph.signedSum OneLawHypergraph.denomSum
    simp [G, u, z_maverick, OneLawTerm.evalProd, TermSign.toReal, hg, hgL]
    norm_num
  refine ⟨?_, ?_⟩
  · have hge : (754 / 1000 : ℝ) ≤ ol1Step g gL tau G u z_compliant 0 := by
      rw [ol1Step, hTc]
      exact w11_shrinkTau_ge_of_add_le (by norm_num) (by linarith)
    linarith
  · calc ol1Step g gL tau G u z_maverick 0
        ≤ ol1Target g gL G u z_maverick 0 :=
          w11_shrinkTau_le_self_of_nonneg htau0 (by rw [hTm]; norm_num)
      _ = (55 : ℝ) / 151 := hTm
      _ < 2 / 5 := by norm_num

/-- **W11_03 (Bullwhip Change-Order Rework Shunts Collapse Vendor Fulfillment — Layer A).** -/
theorem w11_bullwhip_change_order_rework_shunts_collapse_vendor_fulfillment
    (g gL tau : ℝ) (hg : g = 11 / 32) (hgL : gL = 1 / 2)
    (htau0 : 0 ≤ tau) (htau1 : tau ≤ 1 / 1000) :
    let G : OneLawHypergraph 2 :=
      ⟨fun k =>
        if k = (0 : Fin 2) then [⟨.pos, 8, [0, 0]⟩, ⟨.zero, 4, [1]⟩, ⟨.zero, 4, [1]⟩, ⟨.zero, 4, [1]⟩]
        else []⟩
    let u : Fin 2 → ℝ := fun _ => 0
    let z_stable : Fin 2 → ℝ := fun k => if k = 0 then 3 / 4 else 0
    let z_churn : Fin 2 → ℝ := fun k => if k = 0 then 3 / 4 else 4 / 5
    3 / 4 < ol1Step g gL tau G u z_stable 0 ∧
    ol1Step g gL tau G u z_churn 0 < 1 / 3 := by
  dsimp only
  set G : OneLawHypergraph 2 :=
    ⟨fun k =>
      if k = (0 : Fin 2) then [⟨.pos, 8, [0, 0]⟩, ⟨.zero, 4, [1]⟩, ⟨.zero, 4, [1]⟩, ⟨.zero, 4, [1]⟩]
      else []⟩
  set u : Fin 2 → ℝ := fun _ => 0
  set z_stable : Fin 2 → ℝ := fun k => if k = 0 then 3 / 4 else 0
  set z_churn : Fin 2 → ℝ := fun k => if k = 0 then 3 / 4 else 4 / 5
  have hTs : ol1Target g gL G u z_stable 0 = (99 : ℝ) / 131 := by
    unfold ol1Target OneLawHypergraph.signedSum OneLawHypergraph.denomSum
    simp [G, u, z_stable, OneLawTerm.evalProd, TermSign.toReal, hg, hgL]
    norm_num
  have hTc : ol1Target g gL G u z_churn 0 = (495 : ℝ) / 1711 := by
    unfold ol1Target OneLawHypergraph.signedSum OneLawHypergraph.denomSum
    simp [G, u, z_churn, OneLawTerm.evalProd, TermSign.toReal, hg, hgL]
    norm_num
  refine ⟨?_, ?_⟩
  · have hge : (754 / 1000 : ℝ) ≤ ol1Step g gL tau G u z_stable 0 := by
      rw [ol1Step, hTs]
      exact w11_shrinkTau_ge_of_add_le (by norm_num) (by linarith)
    linarith
  · calc ol1Step g gL tau G u z_churn 0
        ≤ ol1Target g gL G u z_churn 0 :=
          w11_shrinkTau_le_self_of_nonneg htau0 (by rw [hTc]; norm_num)
      _ = (495 : ℝ) / 1711 := hTc
      _ < 1 / 3 := by norm_num

/-- **W11_04 (Catalog Frame-Contract `CAP_KEY` Gate Eliminates Maverick Shunt For All Time — Layer A).** -/
theorem w11_catalog_frame_contract_gate_eliminates_maverick_shunt_all_time
    (g gL tau : ℝ) (hg : g = 11 / 32) (hgL : gL = 1 / 2)
    (htau0 : 0 ≤ tau) (htau1 : tau ≤ 1 / 1000)
    (u : ℕ → Fin 3 → ℝ) (z0 : Fin 3 → ℝ)
    (hu02 : ∀ t, u t 0 = 0 ∧ u t 2 = 0)
    (hz0 : 3 / 4 ≤ z0 0) (hz2 : z0 2 = 0) (t : ℕ) :
    let G : OneLawHypergraph 3 :=
      ⟨fun k => if k = (0 : Fin 3) then [⟨.pos, 8, [0, 0]⟩, ⟨.zero, 8, [1, 2]⟩] else []⟩
    3 / 4 ≤ ol1Iter g gL tau G u z0 t 0 ∧
    ol1Iter g gL tau G u z0 t 2 = 0 := by
  exact
    TheiaCommunities.CommunityVeilWave7PolycentricCascadeLaws.w7_circuit_breaker_capkey_seals_tier2_from_tier1_overload_contagion
      g gL tau hg hgL htau0 htau1 u z0 hu02 hz0 hz2 t

/-- **W11_05 (Bullwhip Lead-Time Order-Variance Amplification Bound — Layer C).** -/
theorem w11_bullwhip_lead_time_order_variance_amplification_bound
    (V0 L beta : ℝ) (hV : 0 < V0) (hL : 0 < L) (hb : 0 < beta) :
    V0 < V0 * (1 + L * beta) ∧
    V0 * (1 + L * beta) - V0 = V0 * L * beta := by
  have hLb : 0 < L * beta := mul_pos hL hb
  have hprod : 0 < V0 * (L * beta) := mul_pos hV hLb
  exact ⟨by linarith, by ring⟩

/-- **W11_06 (Payment-Block Exception Backlog Settlement Rate Bound — Layer C).** -/
theorem w11_payment_block_exception_backlog_settlement_rate_bound
    (C B E_low E_high : ℝ) (hC : 0 < C) (hB : 0 < B) (hEl : 0 ≤ E_low) (hEh : E_low < E_high) :
    0 < C / (B + E_high) ∧
    C / (B + E_high) < C / (B + E_low) := by
  have hdl : 0 < B + E_low := by linarith
  have hdh : 0 < B + E_high := by linarith
  refine ⟨div_pos hC hdh, ?_⟩
  rw [div_lt_div_iff₀ hdh hdl]
  nlinarith

/-! ## §2. Rung 113 — Financial Credit-Underwriting Rework, Shotgun Offer Dilution & Fraud Ring-Fencing -/

/-- **W11_07 (`A_Incomplete` Dossier Rework Shunt Pushes Applicant Below `4/11` Abandonment Separatrix — Layer A).** -/
theorem w11_incomplete_dossier_rework_shunt_pushes_applicant_below_abandonment_separatrix
    (g gL tau : ℝ) (hg : g = 11 / 32) (hgL : gL = 1 / 2)
    (htau0 : 0 ≤ tau) (htau1 : tau ≤ 1 / 1000) :
    let G : OneLawHypergraph 2 :=
      ⟨fun k => if k = (0 : Fin 2) then [⟨.pos, 8, [0, 0]⟩, ⟨.zero, 8, [1]⟩] else []⟩
    let u : Fin 2 → ℝ := fun _ => 0
    let z_complete : Fin 2 → ℝ := fun k => if k = 0 then 3 / 5 else 0
    let z_rework : Fin 2 → ℝ := fun k => if k = 0 then 3 / 5 else 4 / 5
    3 / 5 < ol1Step g gL tau G u z_complete 0 ∧
    ol1Step g gL tau G u z_rework 0 < 4 / 11 := by
  dsimp only
  set G : OneLawHypergraph 2 :=
    ⟨fun k => if k = (0 : Fin 2) then [⟨.pos, 8, [0, 0]⟩, ⟨.zero, 8, [1]⟩] else []⟩
  set u : Fin 2 → ℝ := fun _ => 0
  set z_complete : Fin 2 → ℝ := fun k => if k = 0 then 3 / 5 else 0
  set z_rework : Fin 2 → ℝ := fun k => if k = 0 then 3 / 5 else 4 / 5
  have hTc : ol1Target g gL G u z_complete 0 = (99 : ℝ) / 149 := by
    unfold ol1Target OneLawHypergraph.signedSum OneLawHypergraph.denomSum
    simp [G, u, z_complete, OneLawTerm.evalProd, TermSign.toReal, hg, hgL]
    norm_num
  have hTr : ol1Target g gL G u z_rework 0 = (11 : ℝ) / 41 := by
    unfold ol1Target OneLawHypergraph.signedSum OneLawHypergraph.denomSum
    simp [G, u, z_rework, OneLawTerm.evalProd, TermSign.toReal, hg, hgL]
    norm_num
  refine ⟨?_, ?_⟩
  · have hge : (66 / 100 : ℝ) ≤ ol1Step g gL tau G u z_complete 0 := by
      rw [ol1Step, hTc]
      exact w11_shrinkTau_ge_of_add_le (by norm_num) (by linarith)
    linarith
  · calc ol1Step g gL tau G u z_rework 0
        ≤ ol1Target g gL G u z_rework 0 :=
          w11_shrinkTau_le_self_of_nonneg htau0 (by rw [hTr]; norm_num)
      _ = (11 : ℝ) / 41 := hTr
      _ < 4 / 11 := by norm_num

/-- **W11_08 (Shotgun Multi-Offer Self-Competition Dilutes Acceptance Below `2/5` — Layer A).** -/
theorem w11_shotgun_multi_offer_self_competition_dilutes_acceptance_below_two_fifths
    (g gL tau : ℝ) (hg : g = 11 / 32) (hgL : gL = 1 / 2)
    (htau0 : 0 ≤ tau) (htau1 : tau ≤ 1 / 1000) :
    let G : OneLawHypergraph 3 :=
      ⟨fun k => if k = (0 : Fin 3) then [⟨.pos, 6, [0]⟩, ⟨.zero, 6, [1]⟩, ⟨.zero, 6, [2]⟩] else []⟩
    let u : Fin 3 → ℝ := fun _ => 0
    let z_tailored : Fin 3 → ℝ := fun k => if k = 0 then 4 / 5 else 0
    let z_shotgun : Fin 3 → ℝ := fun _ => 4 / 5
    7 / 10 < ol1Step g gL tau G u z_tailored 0 ∧
    ol1Step g gL tau G u z_shotgun 0 < 2 / 5 := by
  dsimp only
  set G : OneLawHypergraph 3 :=
    ⟨fun k => if k = (0 : Fin 3) then [⟨.pos, 6, [0]⟩, ⟨.zero, 6, [1]⟩, ⟨.zero, 6, [2]⟩] else []⟩
  set u : Fin 3 → ℝ := fun _ => 0
  set z_tailored : Fin 3 → ℝ := fun k => if k = 0 then 4 / 5 else 0
  set z_shotgun : Fin 3 → ℝ := fun _ => 4 / 5
  have hTt : ol1Target g gL G u z_tailored 0 = (33 : ℝ) / 43 := by
    unfold ol1Target OneLawHypergraph.signedSum OneLawHypergraph.denomSum
    simp [G, u, z_tailored, OneLawTerm.evalProd, TermSign.toReal, hg, hgL]
    norm_num
  have hTs : ol1Target g gL G u z_shotgun 0 = (33 : ℝ) / 109 := by
    unfold ol1Target OneLawHypergraph.signedSum OneLawHypergraph.denomSum
    simp [G, u, z_shotgun, OneLawTerm.evalProd, TermSign.toReal, hg, hgL]
    norm_num
  refine ⟨?_, ?_⟩
  · have hge : (76 / 100 : ℝ) ≤ ol1Step g gL tau G u z_tailored 0 := by
      rw [ol1Step, hTt]
      exact w11_shrinkTau_ge_of_add_le (by norm_num) (by linarith)
    linarith
  · calc ol1Step g gL tau G u z_shotgun 0
        ≤ ol1Target g gL G u z_shotgun 0 :=
          w11_shrinkTau_le_self_of_nonneg htau0 (by rw [hTs]; norm_num)
      _ = (33 : ℝ) / 109 := hTs
      _ < 2 / 5 := by norm_num

/-- **W11_09 (Point-of-Intake Completeness Pre-Check Sustains Underwriting Lane For All Time — Layer A).** -/
theorem w11_intake_completeness_precheck_sustains_underwriting_lane_all_time
    (g gL tau : ℝ) (hg : g = 11 / 32) (hgL : gL = 1 / 2)
    (htau1 : tau ≤ 1 / 1000)
    (u : ℕ → Fin 2 → ℝ) (z0 : Fin 2 → ℝ)
    (hu : ∀ t, u t 0 = 0 ∧ u t 1 = 0)
    (hz0 : 3 / 4 ≤ z0 0) (hz1 : 3 / 4 ≤ z0 1) (t : ℕ) :
    let G : OneLawHypergraph 2 :=
      ⟨fun k =>
        if k = (0 : Fin 2) then [⟨.pos, 7, [0, 0]⟩, ⟨.pos, 3, [0, 1]⟩]
        else [⟨.pos, 7, [1, 1]⟩, ⟨.pos, 3, [0, 1]⟩]⟩
    3 / 4 ≤ ol1Iter g gL tau G u z0 t 0 ∧
    3 / 4 ≤ ol1Iter g gL tau G u z0 t 1 := by
  dsimp only
  set G : OneLawHypergraph 2 :=
    ⟨fun k =>
      if k = (0 : Fin 2) then [⟨.pos, 7, [0, 0]⟩, ⟨.pos, 3, [0, 1]⟩]
      else [⟨.pos, 7, [1, 1]⟩, ⟨.pos, 3, [0, 1]⟩]⟩
  induction t with
  | zero => exact ⟨hz0, hz1⟩
  | succ t ih =>
    rcases ih with ⟨ih0, ih1⟩
    rcases hu t with ⟨hu0, hu1⟩
    set zt := ol1Iter g gL tau G u z0 t
    have h0_nn : 0 ≤ zt 0 := by linarith
    have h1_nn : 0 ≤ zt 1 := by linarith
    have hT0 : ol1Target g gL G (u t) zt 0 =
        ((77 / 32 : ℝ) * (zt 0) ^ 2 + (33 / 32 : ℝ) * (zt 0 * zt 1)) /
          (1 / 2 + ((77 / 32 : ℝ) * (zt 0) ^ 2 + (33 / 32 : ℝ) * (zt 0 * zt 1))) := by
      unfold ol1Target OneLawHypergraph.signedSum OneLawHypergraph.denomSum
      have hG0 : G.incoming 0 = [⟨.pos, 7, [0, 0]⟩, ⟨.pos, 3, [0, 1]⟩] := by simp [G]
      rw [hG0, hu0]
      simp [OneLawTerm.evalProd, TermSign.toReal, abs_of_nonneg h0_nn, abs_of_nonneg h1_nn, hg, hgL]
      congr 1 <;> ring
    have hT1 : ol1Target g gL G (u t) zt 1 =
        ((77 / 32 : ℝ) * (zt 1) ^ 2 + (33 / 32 : ℝ) * (zt 0 * zt 1)) /
          (1 / 2 + ((77 / 32 : ℝ) * (zt 1) ^ 2 + (33 / 32 : ℝ) * (zt 0 * zt 1))) := by
      unfold ol1Target OneLawHypergraph.signedSum OneLawHypergraph.denomSum
      have hG1 : G.incoming 1 = [⟨.pos, 7, [1, 1]⟩, ⟨.pos, 3, [0, 1]⟩] := by simp [G]
      rw [hG1, hu1]
      simp [OneLawTerm.evalProd, TermSign.toReal, abs_of_nonneg h0_nn, abs_of_nonneg h1_nn, hg, hgL]
      congr 1 <;> ring
    have hsq0 : (9 / 16 : ℝ) ≤ (zt 0) ^ 2 := by nlinarith
    have hsq1 : (9 / 16 : ℝ) ≤ (zt 1) ^ 2 := by nlinarith
    have hprd : (9 / 16 : ℝ) ≤ zt 0 * zt 1 := by nlinarith
    have hX0 : (495 / 256 : ℝ) ≤ (77 / 32 : ℝ) * (zt 0) ^ 2 + (33 / 32 : ℝ) * (zt 0 * zt 1) := by linarith
    have hX1 : (495 / 256 : ℝ) ≤ (77 / 32 : ℝ) * (zt 1) ^ 2 + (33 / 32 : ℝ) * (zt 0 * zt 1) := by linarith
    have hden0 : 0 < (1 / 2 : ℝ) + ((77 / 32 : ℝ) * (zt 0) ^ 2 + (33 / 32 : ℝ) * (zt 0 * zt 1)) := by linarith
    have hden1 : 0 < (1 / 2 : ℝ) + ((77 / 32 : ℝ) * (zt 1) ^ 2 + (33 / 32 : ℝ) * (zt 0 * zt 1)) := by linarith
    have hy0 : (3 / 4 : ℝ) + 1 / 1000 ≤ ol1Target g gL G (u t) zt 0 := by
      rw [hT0, le_div_iff₀ hden0]
      linarith
    have hy1 : (3 / 4 : ℝ) + 1 / 1000 ≤ ol1Target g gL G (u t) zt 1 := by
      rw [hT1, le_div_iff₀ hden1]
      linarith
    refine ⟨?_, ?_⟩
    · simp only [ol1Iter, ol1Step]
      exact w11_shrinkTau_ge_of_add_le (by norm_num) (by linarith)
    · simp only [ol1Iter, ol1Step]
      exact w11_shrinkTau_ge_of_add_le (by norm_num) (by linarith)

/-- **W11_10 (Fraud Exception Ring-Fence Protects Standard Credit Underwriting Lane — Layer A).** -/
theorem w11_fraud_exception_ringfence_protects_standard_credit_lane
    (g gL tau : ℝ) (hg : g = 11 / 32) (hgL : gL = 1 / 2)
    (htau0 : 0 ≤ tau) (htau1 : tau ≤ 1 / 1000) :
    let G_pooled : OneLawHypergraph 2 :=
      ⟨fun k => if k = (0 : Fin 2) then [⟨.pos, 7, [0, 0]⟩, ⟨.zero, 8, [1]⟩] else []⟩
    let G_ringfenced : OneLawHypergraph 2 :=
      ⟨fun k => if k = (0 : Fin 2) then [⟨.pos, 7, [0, 0]⟩] else [⟨.pos, 8, [1]⟩]⟩
    let u : Fin 2 → ℝ := fun _ => 0
    let z : Fin 2 → ℝ := fun k => if k = 0 then 4 / 5 else 4 / 5
    ol1Step g gL tau G_pooled u z 0 < 2 / 5 ∧
    3 / 4 < ol1Step g gL tau G_ringfenced u z 0 := by
  dsimp only
  set G_pooled : OneLawHypergraph 2 :=
    ⟨fun k => if k = (0 : Fin 2) then [⟨.pos, 7, [0, 0]⟩, ⟨.zero, 8, [1]⟩] else []⟩
  set G_ringfenced : OneLawHypergraph 2 :=
    ⟨fun k => if k = (0 : Fin 2) then [⟨.pos, 7, [0, 0]⟩] else [⟨.pos, 8, [1]⟩]⟩
  set u : Fin 2 → ℝ := fun _ => 0
  set z : Fin 2 → ℝ := fun k => if k = 0 then 4 / 5 else 4 / 5
  have hTp : ol1Target g gL G_pooled u z 0 = (77 : ℝ) / 212 := by
    unfold ol1Target OneLawHypergraph.signedSum OneLawHypergraph.denomSum
    simp [G_pooled, u, z, OneLawTerm.evalProd, TermSign.toReal, hg, hgL]
    norm_num
  have hTr : ol1Target g gL G_ringfenced u z 0 = (77 : ℝ) / 102 := by
    unfold ol1Target OneLawHypergraph.signedSum OneLawHypergraph.denomSum
    simp [G_ringfenced, u, z, OneLawTerm.evalProd, TermSign.toReal, hg, hgL]
    norm_num
  refine ⟨?_, ?_⟩
  · calc ol1Step g gL tau G_pooled u z 0
        ≤ ol1Target g gL G_pooled u z 0 :=
          w11_shrinkTau_le_self_of_nonneg htau0 (by rw [hTp]; norm_num)
      _ = (77 : ℝ) / 212 := hTp
      _ < 2 / 5 := by norm_num
  · have hge : (753 / 1000 : ℝ) ≤ ol1Step g gL tau G_ringfenced u z 0 := by
      rw [ol1Step, hTr]
      exact w11_shrinkTau_ge_of_add_le (by norm_num) (by linarith)
    linarith

/-- **W11_11 (Applicant Abandonment Conversion Decay In Underwriting Turnaround Latency — Layer C).** -/
theorem w11_applicant_abandonment_conversion_decay_in_underwriting_latency
    (p0 alpha L_low L_high : ℝ) (hp : 0 < p0) (ha : 0 < alpha) (hLl : 0 ≤ L_low) (hLh : L_low < L_high) :
    0 < p0 / (1 + alpha * L_high) ∧
    p0 / (1 + alpha * L_high) < p0 / (1 + alpha * L_low) := by
  have haLl : 0 ≤ alpha * L_low := mul_nonneg (le_of_lt ha) hLl
  have haLt : alpha * L_low < alpha * L_high := mul_lt_mul_of_pos_left hLh ha
  have hdl : 0 < 1 + alpha * L_low := by linarith
  have hdh : 0 < 1 + alpha * L_high := by linarith
  refine ⟨div_pos hp hdh, ?_⟩
  rw [div_lt_div_iff₀ hdh hdl]
  nlinarith

/-- **W11_12 (Rework Bounce Geometric Touch Multiplier Law — Layer C).** -/
theorem w11_rework_bounce_geometric_touch_multiplier_law
    (r : ℝ) (hr0 : 0 < r) (hr1 : r < 1) :
    1 < 1 / (1 - r) ∧
    1 / (1 - r) - 1 = r / (1 - r) := by
  have h1mr : 0 < 1 - r := by linarith
  refine ⟨?_, ?_⟩
  · rw [lt_div_iff₀ h1mr]
    linarith
  · field_simp [ne_of_gt h1mr]
    ring

end TheiaCommunities.CommunityVeilWave11SupplyCreditLaws
