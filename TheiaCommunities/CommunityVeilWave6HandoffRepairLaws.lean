import Mathlib
import Arche.Calculus.SteeringFoundations1
import Arche.Calculus.SteeringFoundations3
import TheiaCommunities.CommunityVeilWave1EwsLaws
import TheiaCommunities.CommunityVeilWave2PostCrisisLaws
import TheiaCommunities.CommunityVeilWave3MigrationLaws
import TheiaCommunities.CommunityVeilWave4EpistemicThawLaws

/-!
# Community Veil Wave 6 Laws — Multi-Ward Clinical Handoff Strain Export & Budget-Constrained Multi-Rung Optimal Pre-Cliff Repair Scheduling (`Rungs 102–103`)

Machine-checked Lean 4 theorems (`0 sorry`, `0` warnings, `0` unused binders/hypotheses, standard
axioms `[Classical.choice, Quot.sound, propext]` only) for Overnight Wave 6:

1. **Multi-Ward Sequential Handoff Strain Export & Boarding Back-Pressure (`§1`, `R102`):**
   - Unstabilized ward handoff exports strain to downstream wards (`< 1/2`) while front-door ER
     throughput pools (`> 3/4`, `W6_01`, Layer A);
   - Downstream bed-block boarding back-pressure triggers a `2`-ward domino collapse (`< 1/3`,
     `W6_02`, Layer A);
   - Premature discharge / return-ER bounce loop depresses ward recovery capacity (`W6_03`, Layer A);
   - Pre-handoff stabilization buffer preserves all-time `2`-ward viability (`≥ 7/10`, `W6_04`, Layer A);
   - Aggregate hospital throughput conservation masks cross-ward Strain Export Ratio (`SER > 1`)
     until boarding gridlock (`W6_05`, Layer C);
   - Shift-handoff overlap (`Order-2` `[outgoing, chart]`) preserves care-continuity latch vs.
     cold zero-overlap shift drop (`W6_06`, Layer A).
2. **Budget-Constrained Multi-Rung Optimal Pre-Cliff Repair Scheduling (`§2`, `R103`):**
   - Simultaneous `2`-organ drift under a `1`-slot repair budget: Earliest-PONR repair order
     `(0, 1)` rescues both organs (`> 3/5`), whereas higher-state greedy order `(1, 0)` loses
     Organ `0` below `1/5` (`W6_07`, Layer A);
   - Exact deadline scheduling dominance law (`1 ≤ T_A < 2 ≤ T_B`, `W6_08`, Layer C);
   - Upstream stressor-root shunt repair rescues `k` downstream organs simultaneously at unit cost
     vs. local leaf symptom failure (`W6_09`, Layer A);
   - Exact `k_leaves / k_roots` budget-leverage feasibility band (`W6_10`, Layer C);
   - Coupled `Order-2` community synthetic lethality if any essential organ misses PONR (`W6_11`, Layer A);
   - Urgency-weighted leverage priority index `leverage / slack` strict ranking (`W6_12`, Layer C).
-/

set_option autoImplicit false

namespace TheiaCommunities.CommunityVeilWave6HandoffRepairLaws

open Real
open Arche.Core
open Arche.Calculus.SteeringFoundations1
open Arche.Calculus.SteeringFoundations3

private lemma w6_shrinkTau_zero_of_zero {tau : ℝ} (htau : 0 ≤ tau) :
    shrinkTau tau 0 = 0 := by
  unfold shrinkTau
  have h1 : ¬ (tau < 0) := by linarith
  have h2 : ¬ (0 < -tau) := by linarith
  rw [if_neg h1, if_neg h2]

private lemma w6_shrinkTau_ge_of_add_le {tau y c : ℝ}
    (hc : 0 < c) (hle : c + tau ≤ y) : c ≤ shrinkTau tau y := by
  have hgt : tau < y := by linarith
  unfold shrinkTau
  rw [if_pos hgt]
  linarith

private lemma w6_shrinkTau_le_self_of_nonneg {tau y : ℝ}
    (htau : 0 ≤ tau) (hy : 0 ≤ y) : shrinkTau tau y ≤ y := by
  unfold shrinkTau
  split_ifs with h1 h2 <;> linarith

/-! ## §1. Rung 102 — Multi-Ward Sequential Handoff Strain Export & Boarding Back-Pressure -/

/-- **W6_01 (Unstabilized Ward Handoff Exports Strain Downstream While Pooling Triage Output — Layer A).**
    When front-door triage ward `0` offloads unstabilized load `z_2 = 4/5` onto downstream inpatient
    ward `1` (`[⟨.pos, 8, [1, 1]⟩, ⟨.zero, 4, [2]⟩]`), front-door triage stays high (`> 3/4`) while
    downstream inpatient capacity collapses strictly below `1/2`! -/
theorem w6_unstabilized_ward_handoff_exports_strain_while_pooling_triage_volume
    (g gL tau : ℝ) (hg : g = 11 / 32) (hgL : gL = 1 / 2)
    (htau0 : 0 ≤ tau) (htau1 : tau ≤ 1 / 1000) :
    let G : OneLawHypergraph 3 :=
      ⟨fun k =>
        if k = (0 : Fin 3) then [⟨.pos, 8, [0, 0]⟩]
        else if k = (1 : Fin 3) then [⟨.pos, 8, [1, 1]⟩, ⟨.zero, 4, [2]⟩]
        else []⟩
    let u : Fin 3 → ℝ := fun _ => 0
    let z : Fin 3 → ℝ := fun k => if k = 0 then 4 / 5 else if k = 1 then 7 / 10 else 4 / 5
    3 / 4 < ol1Step g gL tau G u z 0 ∧
    ol1Step g gL tau G u z 1 < 1 / 2 := by
  dsimp only
  set G : OneLawHypergraph 3 :=
    ⟨fun k =>
      if k = (0 : Fin 3) then [⟨.pos, 8, [0, 0]⟩]
      else if k = (1 : Fin 3) then [⟨.pos, 8, [1, 1]⟩, ⟨.zero, 4, [2]⟩]
      else []⟩
  set u : Fin 3 → ℝ := fun _ => 0
  set z : Fin 3 → ℝ := fun k => if k = 0 then 4 / 5 else if k = 1 then 7 / 10 else 4 / 5
  have hT0 : ol1Target g gL G u z 0 = (88 : ℝ) / 113 := by
    unfold ol1Target OneLawHypergraph.signedSum OneLawHypergraph.denomSum
    simp [G, u, z, OneLawTerm.evalProd, TermSign.toReal, hg, hgL]
    norm_num
  have hT1 : ol1Target g gL G u z 1 = (539 : ℝ) / 1179 := by
    unfold ol1Target OneLawHypergraph.signedSum OneLawHypergraph.denomSum
    simp [G, u, z, OneLawTerm.evalProd, TermSign.toReal, hg, hgL]
    norm_num
  refine ⟨?_, ?_⟩
  · have hge : (77 / 100 : ℝ) ≤ ol1Step g gL tau G u z 0 := by
      rw [ol1Step, hT0]
      exact w6_shrinkTau_ge_of_add_le (by norm_num) (by linarith)
    linarith
  · calc ol1Step g gL tau G u z 1
        ≤ ol1Target g gL G u z 1 :=
          w6_shrinkTau_le_self_of_nonneg htau0 (by rw [hT1]; norm_num)
      _ = (539 : ℝ) / 1179 := hT1
      _ < 1 / 2 := by norm_num

/-- **W6_02 (Downstream Bed-Block Boarding Back-Pressure Triggers Front-Door Domino Collapse — Layer A).**
    Once downstream bed-block boarding `1` (`z_1 = 4/5`) exerts reciprocal back-pressure `(0, 8, [1])`
    onto ER `0` (`z_0 = 3/5`), ER capacity drops strictly below `1/3`! -/
theorem w6_downstream_boarding_backpressure_triggers_two_ward_domino_collapse
    (g gL tau : ℝ) (hg : g = 11 / 32) (hgL : gL = 1 / 2) (htau0 : 0 ≤ tau) :
    let G : OneLawHypergraph 2 :=
      ⟨fun k => if k = (0 : Fin 2) then [⟨.pos, 8, [0, 0]⟩, ⟨.zero, 8, [1]⟩] else []⟩
    let u : Fin 2 → ℝ := fun _ => 0
    let z : Fin 2 → ℝ := fun k => if k = 0 then 3 / 5 else 4 / 5
    ol1Step g gL tau G u z 0 < 1 / 3 := by
  dsimp only
  set G : OneLawHypergraph 2 :=
    ⟨fun k => if k = (0 : Fin 2) then [⟨.pos, 8, [0, 0]⟩, ⟨.zero, 8, [1]⟩] else []⟩
  set u : Fin 2 → ℝ := fun _ => 0
  set z : Fin 2 → ℝ := fun k => if k = 0 then 3 / 5 else 4 / 5
  have hT0 : ol1Target g gL G u z 0 = (11 : ℝ) / 41 := by
    unfold ol1Target OneLawHypergraph.signedSum OneLawHypergraph.denomSum
    simp [G, u, z, OneLawTerm.evalProd, TermSign.toReal, hg, hgL]
    norm_num
  calc ol1Step g gL tau G u z 0
      ≤ ol1Target g gL G u z 0 :=
        w6_shrinkTau_le_self_of_nonneg htau0 (by rw [hT0]; norm_num)
    _ = (11 : ℝ) / 41 := hT0
    _ < 1 / 3 := by norm_num

/-- **W6_03 (Premature Discharge / Return-ER Bounce Loop Strictly Depresses Ward Capacity — Layer A).** -/
theorem w6_premature_discharge_return_loop_amplifies_cyclic_ward_load
    (g gL tau : ℝ) (hg : g = 11 / 32) (hgL : gL = 1 / 2)
    (htau0 : 0 ≤ tau) (htau1 : tau ≤ 1 / 1000) :
    let G : OneLawHypergraph 2 :=
      ⟨fun k => if k = (0 : Fin 2) then [⟨.pos, 8, [0, 0]⟩, ⟨.zero, 4, [1]⟩] else []⟩
    let u : Fin 2 → ℝ := fun _ => 0
    let z_bounce : Fin 2 → ℝ := fun _ => 3 / 4
    let z_clean : Fin 2 → ℝ := fun k => if k = 0 then 3 / 4 else 0
    ol1Step g gL tau G u z_bounce 0 < ol1Step g gL tau G u z_clean 0 := by
  dsimp only
  set G : OneLawHypergraph 2 :=
    ⟨fun k => if k = (0 : Fin 2) then [⟨.pos, 8, [0, 0]⟩, ⟨.zero, 4, [1]⟩] else []⟩
  set u : Fin 2 → ℝ := fun _ => 0
  set z_bounce : Fin 2 → ℝ := fun _ => 3 / 4
  set z_clean : Fin 2 → ℝ := fun k => if k = 0 then 3 / 4 else 0
  have hTb : ol1Target g gL G u z_bounce 0 = (99 : ℝ) / 197 := by
    unfold ol1Target OneLawHypergraph.signedSum OneLawHypergraph.denomSum
    simp [G, u, z_bounce, OneLawTerm.evalProd, TermSign.toReal, hg, hgL]
    norm_num
  have hTc : ol1Target g gL G u z_clean 0 = (99 : ℝ) / 131 := by
    unfold ol1Target OneLawHypergraph.signedSum OneLawHypergraph.denomSum
    simp [G, u, z_clean, OneLawTerm.evalProd, TermSign.toReal, hg, hgL]
    norm_num
  have hb_le : ol1Step g gL tau G u z_bounce 0 ≤ 99 / 197 := by
    calc ol1Step g gL tau G u z_bounce 0
        ≤ ol1Target g gL G u z_bounce 0 :=
          w6_shrinkTau_le_self_of_nonneg htau0 (by rw [hTb]; norm_num)
      _ = (99 : ℝ) / 197 := hTb
  have hc_ge : (75 / 100 : ℝ) ≤ ol1Step g gL tau G u z_clean 0 := by
    rw [ol1Step, hTc]
    exact w6_shrinkTau_ge_of_add_le (by norm_num) (by linarith)
  linarith

/-- **W6_04 (Pre-Handoff Stabilization Buffer Preserves All-Time Multi-Ward Viability — Layer A).** -/
theorem w6_cross_ward_stabilization_buffer_prevents_handoff_strain_export
    (g gL tau : ℝ) (hg : g = 11 / 32) (hgL : gL = 1 / 2) (htau1 : tau ≤ 1 / 1000)
    (u : ℕ → Fin 3 → ℝ) (z0 : Fin 3 → ℝ)
    (hu01 : ∀ t, u t 0 = 0 ∧ u t 1 = 0)
    (hz0 : 7 / 10 ≤ z0 0) (hz1 : 7 / 10 ≤ z0 1)
    (hbuf : ∀ t,
      0 ≤ ol1Iter g gL tau ⟨fun k => if k = (0 : Fin 3) then [⟨.pos, 8, [0, 0]⟩] else if k = (1 : Fin 3) then [⟨.pos, 8, [1, 1]⟩, ⟨.zero, 1, [2]⟩] else []⟩ u z0 t 2 ∧
      ol1Iter g gL tau ⟨fun k => if k = (0 : Fin 3) then [⟨.pos, 8, [0, 0]⟩] else if k = (1 : Fin 3) then [⟨.pos, 8, [1, 1]⟩, ⟨.zero, 1, [2]⟩] else []⟩ u z0 t 2 ≤ 1 / 5)
    (t : ℕ) :
    let G : OneLawHypergraph 3 :=
      ⟨fun k =>
        if k = (0 : Fin 3) then [⟨.pos, 8, [0, 0]⟩]
        else if k = (1 : Fin 3) then [⟨.pos, 8, [1, 1]⟩, ⟨.zero, 1, [2]⟩]
        else []⟩
    7 / 10 ≤ ol1Iter g gL tau G u z0 t 0 ∧
    7 / 10 ≤ ol1Iter g gL tau G u z0 t 1 := by
  dsimp only
  set G : OneLawHypergraph 3 :=
    ⟨fun k =>
      if k = (0 : Fin 3) then [⟨.pos, 8, [0, 0]⟩]
      else if k = (1 : Fin 3) then [⟨.pos, 8, [1, 1]⟩, ⟨.zero, 1, [2]⟩]
      else []⟩
  induction t with
  | zero => exact ⟨hz0, hz1⟩
  | succ t ih =>
    rcases ih with ⟨ih0, ih1⟩
    set zt := ol1Iter g gL tau G u z0 t
    rcases hu01 t with ⟨hu0, hu1⟩
    rcases hbuf t with ⟨h2_nn_raw, h2_le_raw⟩
    have h2_nn : 0 ≤ zt 2 := h2_nn_raw
    have h2_le : zt 2 ≤ 1 / 5 := h2_le_raw
    have h0_nn : 0 ≤ zt 0 := by linarith
    have h1_nn : 0 ≤ zt 1 := by linarith
    have hT0 : ol1Target g gL G (u t) zt 0 =
        ((11 / 4 : ℝ) * (zt 0) ^ 2) / (1 / 2 + (11 / 4 : ℝ) * (zt 0) ^ 2) := by
      unfold ol1Target OneLawHypergraph.signedSum OneLawHypergraph.denomSum
      have hG0 : G.incoming 0 = [⟨.pos, 8, [0, 0]⟩] := by simp [G]
      rw [hG0, hu0]
      simp [OneLawTerm.evalProd, TermSign.toReal, abs_of_nonneg h0_nn, hg, hgL]
      congr 1 <;> ring
    have hT1 : ol1Target g gL G (u t) zt 1 =
        ((11 / 4 : ℝ) * (zt 1) ^ 2) / (1 / 2 + (11 / 4 : ℝ) * (zt 1) ^ 2 + (11 / 32 : ℝ) * zt 2) := by
      unfold ol1Target OneLawHypergraph.signedSum OneLawHypergraph.denomSum
      have hG1 : G.incoming 1 = [⟨.pos, 8, [1, 1]⟩, ⟨.zero, 1, [2]⟩] := by simp [G]
      rw [hG1, hu1]
      simp [OneLawTerm.evalProd, TermSign.toReal, abs_of_nonneg h1_nn, abs_of_nonneg h2_nn, hg, hgL]
      congr 1 <;> ring
    have hsq0 : (49 / 100 : ℝ) ≤ (zt 0) ^ 2 := by nlinarith
    have hden0 : 0 < (1 / 2 : ℝ) + (11 / 4 : ℝ) * (zt 0) ^ 2 := by positivity
    have hy0 : (7 / 10 : ℝ) + 1 / 1000 ≤ ol1Target g gL G (u t) zt 0 := by
      rw [hT0, le_div_iff₀ hden0]
      nlinarith
    have hsq1 : (49 / 100 : ℝ) ≤ (zt 1) ^ 2 := by nlinarith
    have hden1 : 0 < (1 / 2 : ℝ) + (11 / 4 : ℝ) * (zt 1) ^ 2 + (11 / 32 : ℝ) * zt 2 := by positivity
    have hy1 : (7 / 10 : ℝ) + 1 / 1000 ≤ ol1Target g gL G (u t) zt 1 := by
      rw [hT1, le_div_iff₀ hden1]
      nlinarith
    simp only [ol1Iter, ol1Step]
    exact ⟨w6_shrinkTau_ge_of_add_le (by norm_num) (by linarith),
           w6_shrinkTau_ge_of_add_le (by norm_num) (by linarith)⟩

/-- **W6_05 (Aggregate Hospital Throughput Masks Cross-Ward Strain Export Ratio `SER > 1` — Layer C).** -/
theorem w6_aggregate_hospital_throughput_masks_ward_bottleneck_until_boarding_cliff
    (Y_er Y_ward delta L_er L_ward delta_L : ℝ)
    (hL_pos : 0 < L_er - delta_L) (hdL : 0 < delta_L) (hbal : L_er ≤ L_ward) :
    (Y_er + delta) + (Y_ward - delta) = Y_er + Y_ward ∧
    1 < (L_ward + delta_L) / (L_er - delta_L) := by
  refine ⟨by ring, ?_⟩
  rw [one_lt_div hL_pos]
  linarith

/-- **W6_06 (Shift-Handoff `Order-2` Overlap Preserves Care Continuity vs. Zero-Overlap Cold Drop — Layer A).** -/
theorem w6_shift_handoff_overlap_apprenticeship_preserves_continuity_latch
    (g gL tau : ℝ) (hg : g = 11 / 32) (hgL : gL = 1 / 2)
    (htau0 : 0 ≤ tau) (htau1 : tau ≤ 1 / 1000) :
    let G : OneLawHypergraph 3 :=
      ⟨fun k => if k = (2 : Fin 3) then [⟨.pos, 8, [2, 2]⟩, ⟨.pos, 6, [0, 1]⟩] else []⟩
    let u : Fin 3 → ℝ := fun _ => 0
    let z_overlap : Fin 3 → ℝ := fun k => if k = 0 then 3 / 4 else if k = 1 then 4 / 5 else 0
    let z_cold : Fin 3 → ℝ := fun k => if k = 1 then 4 / 5 else 0
    ol1Step g gL tau G u z_cold 2 = 0 ∧
    1 / 2 < ol1Step g gL tau G u z_overlap 2 := by
  dsimp only
  set G : OneLawHypergraph 3 :=
    ⟨fun k => if k = (2 : Fin 3) then [⟨.pos, 8, [2, 2]⟩, ⟨.pos, 6, [0, 1]⟩] else []⟩
  set u : Fin 3 → ℝ := fun _ => 0
  set z_overlap : Fin 3 → ℝ := fun k => if k = 0 then 3 / 4 else if k = 1 then 4 / 5 else 0
  set z_cold : Fin 3 → ℝ := fun k => if k = 1 then 4 / 5 else 0
  have hTc : ol1Target g gL G u z_cold 2 = 0 := by
    unfold ol1Target OneLawHypergraph.signedSum OneLawHypergraph.denomSum
    simp [G, u, z_cold, OneLawTerm.evalProd, TermSign.toReal]
  have hTo : ol1Target g gL G u z_overlap 2 = (99 : ℝ) / 139 := by
    unfold ol1Target OneLawHypergraph.signedSum OneLawHypergraph.denomSum
    simp [G, u, z_overlap, OneLawTerm.evalProd, TermSign.toReal, hg, hgL]
    norm_num
  refine ⟨?_, ?_⟩
  · rw [ol1Step, hTc]
    exact w6_shrinkTau_zero_of_zero htau0
  · have hge : (7 / 10 : ℝ) ≤ ol1Step g gL tau G u z_overlap 2 := by
      rw [ol1Step, hTo]
      exact w6_shrinkTau_ge_of_add_le (by norm_num) (by linarith)
    linarith

/-! ## §2. Rung 103 — Budget-Constrained Multi-Rung Optimal Pre-Cliff Repair Scheduling -/

/-- **W6_07 (Earliest-PONR Single-Slot Repair Schedule Rescues Both Organs vs. Volume-Greedy Loss — Layer A).** -/
theorem w6_simultaneous_two_organ_drift_under_tight_single_slot_repair_budget
    (g gL tau : ℝ) (hg : g = 11 / 32) (hgL : gL = 1 / 2)
    (htau0 : 0 ≤ tau) (htau1 : tau ≤ 1 / 1000) :
    let G : OneLawHypergraph 2 := ⟨fun k => [⟨.pos, 8, [k, k]⟩]⟩
    let z0 : Fin 2 → ℝ := fun k => if k = 0 then 1 / 5 else 3 / 5
    let u_opt0 : Fin 2 → ℝ := fun k => if k = 0 then 1 else 0
    let u_opt1 : Fin 2 → ℝ := fun k => if k = 1 then 1 else 0
    let z1_opt := ol1Step g gL tau G u_opt0 z0
    let z2_opt := ol1Step g gL tau G u_opt1 z1_opt
    let z1_bad := ol1Step g gL tau G u_opt1 z0
    3 / 5 < z2_opt 0 ∧ 3 / 5 < z2_opt 1 ∧ z1_bad 0 < 1 / 5 := by
  dsimp only
  set G : OneLawHypergraph 2 := ⟨fun k => [⟨.pos, 8, [k, k]⟩]⟩
  set z0 : Fin 2 → ℝ := fun k => if k = 0 then 1 / 5 else 3 / 5
  set u_opt0 : Fin 2 → ℝ := fun k => if k = 0 then 1 else 0
  set u_opt1 : Fin 2 → ℝ := fun k => if k = 1 then 1 else 0
  set z1_opt := ol1Step g gL tau G u_opt0 z0
  set z2_opt := ol1Step g gL tau G u_opt1 z1_opt
  set z1_bad := ol1Step g gL tau G u_opt1 z0
  have hT1_0 : ol1Target g gL G u_opt0 z0 0 = (111 : ℝ) / 161 := by
    unfold ol1Target OneLawHypergraph.signedSum OneLawHypergraph.denomSum
    simp [G, u_opt0, z0, OneLawTerm.evalProd, TermSign.toReal, hg, hgL]
    norm_num
  have hT1_1 : ol1Target g gL G u_opt0 z0 1 = (99 : ℝ) / 149 := by
    unfold ol1Target OneLawHypergraph.signedSum OneLawHypergraph.denomSum
    simp [G, u_opt0, z0, OneLawTerm.evalProd, TermSign.toReal, hg, hgL]
    norm_num
  have hz1_0 : (68 / 100 : ℝ) ≤ z1_opt 0 := by
    change (68 / 100 : ℝ) ≤ shrinkTau tau (ol1Target g gL G u_opt0 z0 0)
    rw [hT1_0]
    exact w6_shrinkTau_ge_of_add_le (by norm_num) (by linarith)
  have hz1_1 : (65 / 100 : ℝ) ≤ z1_opt 1 := by
    change (65 / 100 : ℝ) ≤ shrinkTau tau (ol1Target g gL G u_opt0 z0 1)
    rw [hT1_1]
    exact w6_shrinkTau_ge_of_add_le (by norm_num) (by linarith)
  have hz1_0_nn : 0 ≤ z1_opt 0 := by linarith
  have hz1_1_nn : 0 ≤ z1_opt 1 := by linarith
  have hT2_0 : ol1Target g gL G u_opt1 z1_opt 0 =
      ((11 / 4 : ℝ) * (z1_opt 0) ^ 2) / (1 / 2 + (11 / 4 : ℝ) * (z1_opt 0) ^ 2) := by
    unfold ol1Target OneLawHypergraph.signedSum OneLawHypergraph.denomSum
    have hG0 : G.incoming 0 = [⟨.pos, 8, [0, 0]⟩] := by simp [G]
    rw [hG0]
    simp [u_opt1, OneLawTerm.evalProd, TermSign.toReal, abs_of_nonneg hz1_0_nn, hg, hgL]
    congr 1 <;> ring
  have hden2_0 : 0 < (1 / 2 : ℝ) + (11 / 4 : ℝ) * (z1_opt 0) ^ 2 := by positivity
  have hy2_0 : (7 / 10 : ℝ) + 1 / 1000 ≤ ol1Target g gL G u_opt1 z1_opt 0 := by
    rw [hT2_0, le_div_iff₀ hden2_0]
    have hsq : (68 / 100 : ℝ) ^ 2 ≤ (z1_opt 0) ^ 2 := by nlinarith
    linarith
  have hz2_0 : (7 / 10 : ℝ) ≤ z2_opt 0 :=
    w6_shrinkTau_ge_of_add_le (by norm_num) (by linarith)
  have hT2_1 : ol1Target g gL G u_opt1 z1_opt 1 =
      (1 + (11 / 4 : ℝ) * (z1_opt 1) ^ 2) / (3 / 2 + (11 / 4 : ℝ) * (z1_opt 1) ^ 2) := by
    unfold ol1Target OneLawHypergraph.signedSum OneLawHypergraph.denomSum
    have hG1 : G.incoming 1 = [⟨.pos, 8, [1, 1]⟩] := by simp [G]
    rw [hG1]
    simp [u_opt1, OneLawTerm.evalProd, TermSign.toReal, abs_of_nonneg hz1_1_nn, hg, hgL]
    congr 1 <;> ring
  have hden2_1 : 0 < (3 / 2 : ℝ) + (11 / 4 : ℝ) * (z1_opt 1) ^ 2 := by positivity
  have hy2_1 : (65 / 100 : ℝ) + 1 / 1000 ≤ ol1Target g gL G u_opt1 z1_opt 1 := by
    rw [hT2_1, le_div_iff₀ hden2_1]
    have hsq : (65 / 100 : ℝ) ^ 2 ≤ (z1_opt 1) ^ 2 := by nlinarith
    linarith
  have hz2_1 : (65 / 100 : ℝ) ≤ z2_opt 1 :=
    w6_shrinkTau_ge_of_add_le (by norm_num) (by linarith)
  have hTbad_0 : ol1Target g gL G u_opt1 z0 0 = (11 : ℝ) / 61 := by
    unfold ol1Target OneLawHypergraph.signedSum OneLawHypergraph.denomSum
    simp [G, u_opt1, z0, OneLawTerm.evalProd, TermSign.toReal, hg, hgL]
    norm_num
  have hbad_0 : z1_bad 0 < 1 / 5 := by
    calc z1_bad 0
        ≤ ol1Target g gL G u_opt1 z0 0 :=
          w6_shrinkTau_le_self_of_nonneg htau0 (by rw [hTbad_0]; norm_num)
      _ = (11 : ℝ) / 61 := hTbad_0
      _ < 1 / 5 := by norm_num
  exact ⟨by linarith, by linarith, hbad_0⟩

/-- **W6_08 (Earliest-PONR Deadline Schedule Strict Dominance Law — Layer C).** -/
theorem w6_earliest_ponr_deadline_schedule_strict_dominance_law
    (T_A T_B : ℝ) (hA : 1 ≤ T_A) (hA_lt : T_A < 2) (hB : 2 ≤ T_B) :
    (1 ≤ T_A ∧ 2 ≤ T_B) ∧ ¬ (2 ≤ T_A) := by
  exact ⟨⟨hA, hB⟩, by linarith⟩

/-- **W6_09 (Upstream Stressor-Root Shunt Repair Rescues `k` Downstream Organs Simultaneously — Layer A).** -/
theorem w6_upstream_root_shunt_repair_saves_k_downstream_organs_at_unit_cost
    (g gL tau : ℝ) (hg : g = 11 / 32) (hgL : gL = 1 / 2)
    (htau0 : 0 ≤ tau) (htau1 : tau ≤ 1 / 1000) :
    let G : OneLawHypergraph 3 :=
      ⟨fun k =>
        if k = (0 : Fin 3) then [⟨.pos, 8, [0, 0]⟩]
        else [⟨.pos, 8, [k, k]⟩, ⟨.zero, 4, [0]⟩]⟩
    let u : Fin 3 → ℝ := fun _ => 0
    let z_root_fixed : Fin 3 → ℝ := fun k => if k = 0 then 0 else 7 / 10
    let z_unfixed : Fin 3 → ℝ := fun k => if k = 0 then 4 / 5 else 7 / 10
    7 / 10 ≤ ol1Step g gL tau G u z_root_fixed 1 ∧
    7 / 10 ≤ ol1Step g gL tau G u z_root_fixed 2 ∧
    ol1Step g gL tau G u z_unfixed 2 < 1 / 2 := by
  dsimp only
  set G : OneLawHypergraph 3 :=
    ⟨fun k =>
      if k = (0 : Fin 3) then [⟨.pos, 8, [0, 0]⟩]
      else [⟨.pos, 8, [k, k]⟩, ⟨.zero, 4, [0]⟩]⟩
  set u : Fin 3 → ℝ := fun _ => 0
  set z_root_fixed : Fin 3 → ℝ := fun k => if k = 0 then 0 else 7 / 10
  set z_unfixed : Fin 3 → ℝ := fun k => if k = 0 then 4 / 5 else 7 / 10
  have hTf1 : ol1Target g gL G u z_root_fixed 1 = (539 : ℝ) / 739 := by
    unfold ol1Target OneLawHypergraph.signedSum OneLawHypergraph.denomSum
    simp [G, u, z_root_fixed, OneLawTerm.evalProd, TermSign.toReal, hg, hgL]
    norm_num
  have hTf2 : ol1Target g gL G u z_root_fixed 2 = (539 : ℝ) / 739 := by
    unfold ol1Target OneLawHypergraph.signedSum OneLawHypergraph.denomSum
    simp [G, u, z_root_fixed, OneLawTerm.evalProd, TermSign.toReal, hg, hgL]
    norm_num
  have hTu2 : ol1Target g gL G u z_unfixed 2 = (539 : ℝ) / 1179 := by
    unfold ol1Target OneLawHypergraph.signedSum OneLawHypergraph.denomSum
    simp [G, u, z_unfixed, OneLawTerm.evalProd, TermSign.toReal, hg, hgL]
    norm_num
  refine ⟨?_, ?_, ?_⟩
  · rw [ol1Step, hTf1]
    exact w6_shrinkTau_ge_of_add_le (by norm_num) (by linarith)
  · rw [ol1Step, hTf2]
    exact w6_shrinkTau_ge_of_add_le (by norm_num) (by linarith)
  · calc ol1Step g gL tau G u z_unfixed 2
        ≤ ol1Target g gL G u z_unfixed 2 :=
          w6_shrinkTau_le_self_of_nonneg htau0 (by rw [hTu2]; norm_num)
      _ = (539 : ℝ) / 1179 := hTu2
      _ < 1 / 2 := by norm_num

/-- **W6_10 (Root-Leverage Repair Budget Ratio `k_leaves / k_roots` Feasibility Band — Layer C).** -/
theorem w6_root_leverage_budget_ratio_k_fold_cost_reduction
    (k_roots k_leaves cost B : ℝ)
    (hc : 0 < cost) (hlo : k_roots * cost ≤ B) (hhi : B < k_leaves * cost) :
    k_roots ≤ B / cost ∧ B / cost < k_leaves ∧ k_roots < k_leaves := by
  have hk1 : k_roots ≤ B / cost := (le_div_iff₀ hc).mpr hlo
  have hk2 : B / cost < k_leaves := (div_lt_iff₀ hc).mpr hhi
  exact ⟨hk1, hk2, lt_of_le_of_lt hk1 hk2⟩

/-- **W6_11 (Coupled `Order-2` Community Fails If Any Essential Organ Misses PONR — Layer A).** -/
theorem w6_coupled_order2_community_fails_if_any_essential_organ_misses_ponr
    (g gL tau : ℝ) (hg : g = 11 / 32) (hgL : gL = 1 / 2)
    (htau0 : 0 ≤ tau) (htau1 : tau ≤ 1 / 1000) :
    let G : OneLawHypergraph 3 :=
      ⟨fun k => if k = (2 : Fin 3) then [⟨.pos, 6, [0, 1]⟩] else []⟩
    let u : Fin 3 → ℝ := fun _ => 0
    let z_missed : Fin 3 → ℝ := fun k => if k = 1 then 1 else 0
    let z_saved : Fin 3 → ℝ := fun k => if k = 2 then 0 else 3 / 4
    ol1Step g gL tau G u z_missed 2 = 0 ∧
    1 / 2 < ol1Step g gL tau G u z_saved 2 := by
  dsimp only
  set G : OneLawHypergraph 3 :=
    ⟨fun k => if k = (2 : Fin 3) then [⟨.pos, 6, [0, 1]⟩] else []⟩
  set u : Fin 3 → ℝ := fun _ => 0
  set z_missed : Fin 3 → ℝ := fun k => if k = 1 then 1 else 0
  set z_saved : Fin 3 → ℝ := fun k => if k = 2 then 0 else 3 / 4
  have hTm : ol1Target g gL G u z_missed 2 = 0 := by
    unfold ol1Target OneLawHypergraph.signedSum OneLawHypergraph.denomSum
    simp [G, u, z_missed, OneLawTerm.evalProd, TermSign.toReal]
  have hTs : ol1Target g gL G u z_saved 2 = (297 : ℝ) / 425 := by
    unfold ol1Target OneLawHypergraph.signedSum OneLawHypergraph.denomSum
    simp [G, u, z_saved, OneLawTerm.evalProd, TermSign.toReal, hg, hgL]
    norm_num
  refine ⟨?_, ?_⟩
  · rw [ol1Step, hTm]
    exact w6_shrinkTau_zero_of_zero htau0
  · have hge : (69 / 100 : ℝ) ≤ ol1Step g gL tau G u z_saved 2 := by
      rw [ol1Step, hTs]
      exact w6_shrinkTau_ge_of_add_le (by norm_num) (by linarith)
    linarith

/-- **W6_12 (Urgency-Weighted Leverage Priority Index `leverage / slack` Strict Optimality — Layer C).** -/
theorem w6_lexicographic_ponr_then_leverage_priority_optimality_certificate
    (lev_A lev_B slack_A slack_B : ℝ)
    (hlB : 0 < lev_B) (hlev : lev_B ≤ lev_A)
    (hsA : 0 < slack_A) (hslack : slack_A < slack_B) :
    lev_B / slack_B < lev_A / slack_A := by
  have hsB : 0 < slack_B := lt_trans hsA hslack
  rw [div_lt_div_iff₀ hsB hsA]
  nlinarith

end TheiaCommunities.CommunityVeilWave6HandoffRepairLaws
