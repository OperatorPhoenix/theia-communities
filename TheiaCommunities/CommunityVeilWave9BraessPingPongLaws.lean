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

/-!
# Community Veil Wave 9 Laws — Organizational Braess's Paradox, Multi-Tier Support Ping-Pong Loops & Parked-Backlog Streetlight Masking (`Rungs 108–109`)

Machine-checked Lean 4 theorems (`0 sorry`, `0` warnings, `0` unused binders/hypotheses, standard
axioms `[Classical.choice, Quot.sound, propext]` only) for Overnight Wave 9:

1. **Organizational Braess's Paradox & `CAP_KEY` Escalation Triage (`§1`, `R108`):**
   - **One-Law Braess's Paradox:** adding an unshunted direct escalation shortcut `(0, 8, [1])` from
     frontline intake onto the central `Tier-3` specialist hub collapses `Tier-3` capacity from
     `> 3/4` down to `< 2/5` (`W9_01`, Layer A);
   - Hub degradation from the Braess shortcut collapses downstream joint resolution from `> 7/10`
     down to `< 2/5` — so *deleting* the shortcut wire paradoxically *increases* total output
     (`W9_02`, Layer A);
   - All-time `Order-2` `CAP_KEY` triage severity filtering seals `Tier-3` capacity (`≥ 3/4`)
     against arbitrary frontline surges `u(t, 1)` (`W9_03`, Layer A);
   - Exact net throughput loss inequality whenever hub congestion loss exceeds direct shortcut gain
     (`W9_04`, Layer C);
   - Triage gate restores positive `6/11` saddle-node headroom margin (`W9_12`, Layer C).
2. **Support-Line Ping-Pong Hot-Potato Loops, Parked-Ticket Masking & Root-Problem Batch Fixes (`§2`, `R109`):**
   - Mutual `Line-1 ↔ Line-2` ticket ping-pong drags both desks below `1/2` while yielding `0`
     resolution (`W9_05`, Layer A) vs. first-contact ownership (`> 3/4` desk, `> 7/10` closure,
     `W9_06`, Layer A);
   - Parked-ticket (`"Wait - User"`) Streetlight masking shrinks `Q_act < Q_act + P` while lowering
     true resolution rate `R / (Q_act + P) < R / Q_act` (`W9_07`, Layer C);
   - Fixing `1` upstream Problem Root eliminates `k = 3` recurring incident shunts (`< 2/5 → > 7/10`,
     `W9_08`, Layer A);
   - Unfiltered incident firefighting starves Problem-Root engineering (`< 1/3`, `W9_09`, Layer A),
     whereas ring-fenced problem capacity holds `≥ 3/4` for all `t : ℕ` (`W9_10`, Layer A);
   - Per-handoff context-loss resolution degradation (`W9_11`, Layer C).
-/

set_option autoImplicit false

namespace TheiaCommunities.CommunityVeilWave9BraessPingPongLaws

open Real
open Arche.Core
open Arche.Calculus.SteeringFoundations1
open Arche.Calculus.SteeringFoundations3

private lemma w9_shrinkTau_zero_of_zero {tau : ℝ} (htau : 0 ≤ tau) :
    shrinkTau tau 0 = 0 := by
  unfold shrinkTau
  have h1 : ¬ (tau < 0) := by linarith
  have h2 : ¬ (0 < -tau) := by linarith
  rw [if_neg h1, if_neg h2]

private lemma w9_shrinkTau_ge_of_add_le {tau y c : ℝ}
    (hc : 0 < c) (hle : c + tau ≤ y) : c ≤ shrinkTau tau y := by
  have hgt : tau < y := by linarith
  unfold shrinkTau
  rw [if_pos hgt]
  linarith

private lemma w9_shrinkTau_le_self_of_nonneg {tau y : ℝ}
    (htau : 0 ≤ tau) (hy : 0 ≤ y) : shrinkTau tau y ≤ y := by
  unfold shrinkTau
  split_ifs with h1 h2 <;> linarith

/-! ## §1. Rung 108 — Organizational Braess's Paradox & `CAP_KEY` Escalation Triage -/

/-- **W9_01 (Organizational Braess's Paradox — Adding Direct Escalation Shortcut Collapses `Tier-3` Hub — Layer A).** -/
theorem w9_organizational_braess_paradox_adding_direct_escalation_shortcut_collapses_tier3_hub
    (g gL tau : ℝ) (hg : g = 11 / 32) (hgL : gL = 1 / 2)
    (htau0 : 0 ≤ tau) (htau1 : tau ≤ 1 / 1000) :
    let G_tiered : OneLawHypergraph 2 :=
      ⟨fun k => if k = (0 : Fin 2) then [⟨.pos, 8, [0, 0]⟩] else []⟩
    let G_braess : OneLawHypergraph 2 :=
      ⟨fun k => if k = (0 : Fin 2) then [⟨.pos, 8, [0, 0]⟩, ⟨.zero, 8, [1]⟩] else []⟩
    let u : Fin 2 → ℝ := fun _ => 0
    let z : Fin 2 → ℝ := fun k => if k = 0 then 3 / 4 else 4 / 5
    3 / 4 < ol1Step g gL tau G_tiered u z 0 ∧
    ol1Step g gL tau G_braess u z 0 < 2 / 5 := by
  dsimp only
  set G_tiered : OneLawHypergraph 2 :=
    ⟨fun k => if k = (0 : Fin 2) then [⟨.pos, 8, [0, 0]⟩] else []⟩
  set G_braess : OneLawHypergraph 2 :=
    ⟨fun k => if k = (0 : Fin 2) then [⟨.pos, 8, [0, 0]⟩, ⟨.zero, 8, [1]⟩] else []⟩
  set u : Fin 2 → ℝ := fun _ => 0
  set z : Fin 2 → ℝ := fun k => if k = 0 then 3 / 4 else 4 / 5
  have hTt : ol1Target g gL G_tiered u z 0 = (99 : ℝ) / 131 := by
    unfold ol1Target OneLawHypergraph.signedSum OneLawHypergraph.denomSum
    simp [G_tiered, u, z, OneLawTerm.evalProd, TermSign.toReal, hg, hgL]
    norm_num
  have hTb : ol1Target g gL G_braess u z 0 = (55 : ℝ) / 151 := by
    unfold ol1Target OneLawHypergraph.signedSum OneLawHypergraph.denomSum
    simp [G_braess, u, z, OneLawTerm.evalProd, TermSign.toReal, hg, hgL]
    norm_num
  refine ⟨?_, ?_⟩
  · have hge : (754 / 1000 : ℝ) ≤ ol1Step g gL tau G_tiered u z 0 := by
      rw [ol1Step, hTt]
      exact w9_shrinkTau_ge_of_add_le (by norm_num) (by linarith)
    linarith
  · calc ol1Step g gL tau G_braess u z 0
        ≤ ol1Target g gL G_braess u z 0 :=
          w9_shrinkTau_le_self_of_nonneg htau0 (by rw [hTb]; norm_num)
      _ = (55 : ℝ) / 151 := hTb
      _ < 2 / 5 := by norm_num

/-- **W9_02 (Braess Hub Degradation Collapses Downstream Joint Resolution — Layer A).** -/
theorem w9_braess_hub_degradation_collapses_downstream_joint_resolution
    (g gL tau : ℝ) (hg : g = 11 / 32) (hgL : gL = 1 / 2)
    (htau0 : 0 ≤ tau) (htau1 : tau ≤ 1 / 1000) :
    let G : OneLawHypergraph 3 :=
      ⟨fun k => if k = (2 : Fin 3) then [⟨.pos, 6, [0, 1]⟩] else []⟩
    let u : Fin 3 → ℝ := fun _ => 0
    let z_tiered : Fin 3 → ℝ := fun k => if k = 0 then 3 / 4 else if k = 1 then 4 / 5 else 0
    let z_braess : Fin 3 → ℝ := fun k => if k = 0 then 1 / 5 else if k = 1 then 4 / 5 else 0
    7 / 10 < ol1Step g gL tau G u z_tiered 2 ∧
    ol1Step g gL tau G u z_braess 2 < 2 / 5 := by
  dsimp only
  set G : OneLawHypergraph 3 :=
    ⟨fun k => if k = (2 : Fin 3) then [⟨.pos, 6, [0, 1]⟩] else []⟩
  set u : Fin 3 → ℝ := fun _ => 0
  set z_tiered : Fin 3 → ℝ := fun k => if k = 0 then 3 / 4 else if k = 1 then 4 / 5 else 0
  set z_braess : Fin 3 → ℝ := fun k => if k = 0 then 1 / 5 else if k = 1 then 4 / 5 else 0
  have hTt : ol1Target g gL G u z_tiered 2 = (99 : ℝ) / 139 := by
    unfold ol1Target OneLawHypergraph.signedSum OneLawHypergraph.denomSum
    simp [G, u, z_tiered, OneLawTerm.evalProd, TermSign.toReal, hg, hgL]
    norm_num
  have hTb : ol1Target g gL G u z_braess 2 = (33 : ℝ) / 83 := by
    unfold ol1Target OneLawHypergraph.signedSum OneLawHypergraph.denomSum
    simp [G, u, z_braess, OneLawTerm.evalProd, TermSign.toReal, hg, hgL]
    norm_num
  refine ⟨?_, ?_⟩
  · have hge : (71 / 100 : ℝ) ≤ ol1Step g gL tau G u z_tiered 2 := by
      rw [ol1Step, hTt]
      exact w9_shrinkTau_ge_of_add_le (by norm_num) (by linarith)
    linarith
  · calc ol1Step g gL tau G u z_braess 2
        ≤ ol1Target g gL G u z_braess 2 :=
          w9_shrinkTau_le_self_of_nonneg htau0 (by rw [hTb]; norm_num)
      _ = (33 : ℝ) / 83 := hTb
      _ < 2 / 5 := by norm_num

/-- **W9_03 (`Tier-1` `CAP_KEY` Triage Filter Prevents Braess Flood For All Time — Layer A).** -/
theorem w9_tier1_triage_filter_capkey_prevents_braess_flood_all_time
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

/-- **W9_04 (Braess Shortcut Local Attraction vs. Net System Throughput Loss — Layer C).** -/
theorem w9_braess_shortcut_net_throughput_loss_inequality
    (Y_base delta_s delta_hub : ℝ) (hs : 0 < delta_s) (hloss : delta_s < delta_hub) :
    Y_base < Y_base + delta_s ∧
    Y_base + delta_s - delta_hub < Y_base := by
  exact ⟨by linarith, by linarith⟩

/-! ## §2. Rung 109 — Support-Line Ping-Pong, Parked-Ticket Masking & Root-Problem Batch Fixes -/

/-- **W9_05 (Support-Line Ping-Pong Hot-Potato Burns Two Desks With Zero Resolution — Layer A).** -/
theorem w9_support_line_pingpong_hot_potato_burns_two_desks_zero_resolution
    (g gL tau : ℝ) (hg : g = 11 / 32) (hgL : gL = 1 / 2) (htau0 : 0 ≤ tau) :
    let G : OneLawHypergraph 3 :=
      ⟨fun k =>
        if k = (0 : Fin 3) then [⟨.pos, 8, [0, 0]⟩, ⟨.zero, 6, [1]⟩]
        else if k = (1 : Fin 3) then [⟨.pos, 8, [1, 1]⟩, ⟨.zero, 6, [0]⟩]
        else [⟨.pos, 8, [0, 1, 2]⟩]⟩
    let u : Fin 3 → ℝ := fun _ => 0
    let z : Fin 3 → ℝ := fun k => if k = 2 then 0 else 7 / 10
    ol1Step g gL tau G u z 0 < 1 / 2 ∧
    ol1Step g gL tau G u z 1 < 1 / 2 ∧
    ol1Step g gL tau G u z 2 = 0 := by
  dsimp only
  set G : OneLawHypergraph 3 :=
    ⟨fun k =>
      if k = (0 : Fin 3) then [⟨.pos, 8, [0, 0]⟩, ⟨.zero, 6, [1]⟩]
      else if k = (1 : Fin 3) then [⟨.pos, 8, [1, 1]⟩, ⟨.zero, 6, [0]⟩]
      else [⟨.pos, 8, [0, 1, 2]⟩]⟩
  set u : Fin 3 → ℝ := fun _ => 0
  set z : Fin 3 → ℝ := fun k => if k = 2 then 0 else 7 / 10
  have hT0 : ol1Target g gL G u z 0 = (1078 : ℝ) / 2633 := by
    unfold ol1Target OneLawHypergraph.signedSum OneLawHypergraph.denomSum
    simp [G, u, z, OneLawTerm.evalProd, TermSign.toReal, hg, hgL]
    norm_num
  have hT1 : ol1Target g gL G u z 1 = (1078 : ℝ) / 2633 := by
    unfold ol1Target OneLawHypergraph.signedSum OneLawHypergraph.denomSum
    simp [G, u, z, OneLawTerm.evalProd, TermSign.toReal, hg, hgL]
    norm_num
  have hT2 : ol1Target g gL G u z 2 = 0 := by
    unfold ol1Target OneLawHypergraph.signedSum OneLawHypergraph.denomSum
    simp [G, u, z, OneLawTerm.evalProd, TermSign.toReal]
  refine ⟨?_, ?_, ?_⟩
  · calc ol1Step g gL tau G u z 0
        ≤ ol1Target g gL G u z 0 :=
          w9_shrinkTau_le_self_of_nonneg htau0 (by rw [hT0]; norm_num)
      _ = (1078 : ℝ) / 2633 := hT0
      _ < 1 / 2 := by norm_num
  · calc ol1Step g gL tau G u z 1
        ≤ ol1Target g gL G u z 1 :=
          w9_shrinkTau_le_self_of_nonneg htau0 (by rw [hT1]; norm_num)
      _ = (1078 : ℝ) / 2633 := hT1
      _ < 1 / 2 := by norm_num
  · rw [ol1Step, hT2]
    exact w9_shrinkTau_zero_of_zero htau0

/-- **W9_06 (First-Contact Single-Line Ownership Sustains Desk Capacity and Closure — Layer A).** -/
theorem w9_single_line_first_contact_ownership_sustains_desk_and_closure
    (g gL tau : ℝ) (hg : g = 11 / 32) (hgL : gL = 1 / 2) (htau1 : tau ≤ 1 / 1000) :
    let G : OneLawHypergraph 3 :=
      ⟨fun k =>
        if k = (0 : Fin 3) then [⟨.pos, 8, [0, 0]⟩, ⟨.zero, 6, [1]⟩]
        else if k = (2 : Fin 3) then [⟨.pos, 6, [0, 2]⟩]
        else []⟩
    let u : Fin 3 → ℝ := fun _ => 0
    let z : Fin 3 → ℝ := fun k => if k = 0 then 3 / 4 else if k = 1 then 0 else 4 / 5
    3 / 4 < ol1Step g gL tau G u z 0 ∧
    7 / 10 < ol1Step g gL tau G u z 2 := by
  dsimp only
  set G : OneLawHypergraph 3 :=
    ⟨fun k =>
      if k = (0 : Fin 3) then [⟨.pos, 8, [0, 0]⟩, ⟨.zero, 6, [1]⟩]
      else if k = (2 : Fin 3) then [⟨.pos, 6, [0, 2]⟩]
      else []⟩
  set u : Fin 3 → ℝ := fun _ => 0
  set z : Fin 3 → ℝ := fun k => if k = 0 then 3 / 4 else if k = 1 then 0 else 4 / 5
  have hT0 : ol1Target g gL G u z 0 = (99 : ℝ) / 131 := by
    unfold ol1Target OneLawHypergraph.signedSum OneLawHypergraph.denomSum
    simp [G, u, z, OneLawTerm.evalProd, TermSign.toReal, hg, hgL]
    norm_num
  have hT2 : ol1Target g gL G u z 2 = (99 : ℝ) / 139 := by
    unfold ol1Target OneLawHypergraph.signedSum OneLawHypergraph.denomSum
    simp [G, u, z, OneLawTerm.evalProd, TermSign.toReal, hg, hgL]
    norm_num
  refine ⟨?_, ?_⟩
  · have hge : (754 / 1000 : ℝ) ≤ ol1Step g gL tau G u z 0 := by
      rw [ol1Step, hT0]
      exact w9_shrinkTau_ge_of_add_le (by norm_num) (by linarith)
    linarith
  · have hge : (71 / 100 : ℝ) ≤ ol1Step g gL tau G u z 2 := by
      rw [ol1Step, hT2]
      exact w9_shrinkTau_ge_of_add_le (by norm_num) (by linarith)
    linarith

/-- **W9_07 (`"Wait - User"` Parked-Ticket Streetlight Masking Law — Layer C).** -/
theorem w9_wait_user_stall_parking_masks_active_queue_kpi_while_aging_backlog
    (R Q_act P : ℝ) (hR : 0 < R) (hQ : 0 < Q_act) (hP : 0 < P) :
    Q_act < Q_act + P ∧
    R / (Q_act + P) < R / Q_act := by
  have hQP : 0 < Q_act + P := by linarith
  refine ⟨by linarith, ?_⟩
  rw [div_lt_div_iff₀ hQP hQ]
  nlinarith

/-- **W9_08 (Upstream Problem-Root Batch Fix Eliminates `k` Recurring Incident Shunts — Layer A).** -/
theorem w9_problem_root_batch_fix_eliminates_k_recurring_incident_shunts
    (g gL tau : ℝ) (hg : g = 11 / 32) (hgL : gL = 1 / 2)
    (htau0 : 0 ≤ tau) (htau1 : tau ≤ 1 / 1000) :
    let G : OneLawHypergraph 2 :=
      ⟨fun k =>
        if k = (0 : Fin 2) then [⟨.pos, 8, [0, 0]⟩, ⟨.zero, 2, [1]⟩, ⟨.zero, 2, [1]⟩, ⟨.zero, 2, [1]⟩]
        else []⟩
    let u : Fin 2 → ℝ := fun _ => 0
    let z_unfixed : Fin 2 → ℝ := fun k => if k = 0 then 7 / 10 else 4 / 5
    let z_fixed : Fin 2 → ℝ := fun k => if k = 0 then 7 / 10 else 0
    ol1Step g gL tau G u z_unfixed 0 < 2 / 5 ∧
    7 / 10 < ol1Step g gL tau G u z_fixed 0 := by
  dsimp only
  set G : OneLawHypergraph 2 :=
    ⟨fun k =>
      if k = (0 : Fin 2) then [⟨.pos, 8, [0, 0]⟩, ⟨.zero, 2, [1]⟩, ⟨.zero, 2, [1]⟩, ⟨.zero, 2, [1]⟩]
      else []⟩
  set u : Fin 2 → ℝ := fun _ => 0
  set z_unfixed : Fin 2 → ℝ := fun k => if k = 0 then 7 / 10 else 4 / 5
  set z_fixed : Fin 2 → ℝ := fun k => if k = 0 then 7 / 10 else 0
  have hTu : ol1Target g gL G u z_unfixed 0 = (539 : ℝ) / 1399 := by
    unfold ol1Target OneLawHypergraph.signedSum OneLawHypergraph.denomSum
    simp [G, u, z_unfixed, OneLawTerm.evalProd, TermSign.toReal, hg, hgL]
    norm_num
  have hTf : ol1Target g gL G u z_fixed 0 = (539 : ℝ) / 739 := by
    unfold ol1Target OneLawHypergraph.signedSum OneLawHypergraph.denomSum
    simp [G, u, z_fixed, OneLawTerm.evalProd, TermSign.toReal, hg, hgL]
    norm_num
  refine ⟨?_, ?_⟩
  · calc ol1Step g gL tau G u z_unfixed 0
        ≤ ol1Target g gL G u z_unfixed 0 :=
          w9_shrinkTau_le_self_of_nonneg htau0 (by rw [hTu]; norm_num)
      _ = (539 : ℝ) / 1399 := hTu
      _ < 2 / 5 := by norm_num
  · have hge : (72 / 100 : ℝ) ≤ ol1Step g gL tau G u z_fixed 0 := by
      rw [ol1Step, hTf]
      exact w9_shrinkTau_ge_of_add_le (by norm_num) (by linarith)
    linarith

/-- **W9_09 (Unfiltered Incident Firefighting Trap Starves Problem-Root Engineering — Layer A).** -/
theorem w9_incident_firefighting_trap_starves_problem_root_engineering
    (g gL tau : ℝ) (hg : g = 11 / 32) (hgL : gL = 1 / 2) (htau0 : 0 ≤ tau) :
    let G : OneLawHypergraph 2 :=
      ⟨fun k => if k = (0 : Fin 2) then [⟨.pos, 8, [0, 0]⟩, ⟨.zero, 8, [1]⟩] else []⟩
    let u : Fin 2 → ℝ := fun _ => 0
    let z : Fin 2 → ℝ := fun k => if k = 0 then 7 / 10 else 4 / 5
    ol1Step g gL tau G u z 0 < 1 / 3 := by
  dsimp only
  set G : OneLawHypergraph 2 :=
    ⟨fun k => if k = (0 : Fin 2) then [⟨.pos, 8, [0, 0]⟩, ⟨.zero, 8, [1]⟩] else []⟩
  set u : Fin 2 → ℝ := fun _ => 0
  set z : Fin 2 → ℝ := fun k => if k = 0 then 7 / 10 else 4 / 5
  have hT : ol1Target g gL G u z 0 = (539 : ℝ) / 1619 := by
    unfold ol1Target OneLawHypergraph.signedSum OneLawHypergraph.denomSum
    simp [G, u, z, OneLawTerm.evalProd, TermSign.toReal, hg, hgL]
    norm_num
  calc ol1Step g gL tau G u z 0
      ≤ ol1Target g gL G u z 0 :=
        w9_shrinkTau_le_self_of_nonneg htau0 (by rw [hT]; norm_num)
    _ = (539 : ℝ) / 1619 := hT
    _ < 1 / 3 := by norm_num

/-- **W9_10 (Protected Ring-Fenced Problem Engineering Sustains Root-Cure Capacity All-Time — Layer A).** -/
theorem w9_protected_problem_engineering_ringfence_sustains_root_cure_capacity
    (g gL tau : ℝ) (hg : g = 11 / 32) (hgL : gL = 1 / 2)
    (htau1 : tau ≤ 1 / 1000)
    (u : ℕ → Fin 2 → ℝ) (z0 : Fin 2 → ℝ)
    (hu0 : ∀ t, u t 0 = 0) (hz0 : 3 / 4 ≤ z0 0) (t : ℕ) :
    let G : OneLawHypergraph 2 :=
      ⟨fun k => if k = (0 : Fin 2) then [⟨.pos, 8, [0, 0]⟩] else []⟩
    3 / 4 ≤ ol1Iter g gL tau G u z0 t 0 := by
  dsimp only
  set G : OneLawHypergraph 2 :=
    ⟨fun k => if k = (0 : Fin 2) then [⟨.pos, 8, [0, 0]⟩] else []⟩
  induction t with
  | zero => exact hz0
  | succ t ih =>
    set zt := ol1Iter g gL tau G u z0 t
    have h0_nn : 0 ≤ zt 0 := by linarith
    have hT0 : ol1Target g gL G (u t) zt 0 =
        ((11 / 4 : ℝ) * (zt 0) ^ 2) / (1 / 2 + (11 / 4 : ℝ) * (zt 0) ^ 2) := by
      unfold ol1Target OneLawHypergraph.signedSum OneLawHypergraph.denomSum
      have hG0 : G.incoming 0 = [⟨.pos, 8, [0, 0]⟩] := by simp [G]
      rw [hG0, hu0 t]
      simp [OneLawTerm.evalProd, TermSign.toReal, abs_of_nonneg h0_nn, hg, hgL]
      congr 1 <;> ring
    have hsq0 : (9 / 16 : ℝ) ≤ (zt 0) ^ 2 := by nlinarith
    have hden0 : 0 < (1 / 2 : ℝ) + (11 / 4 : ℝ) * (zt 0) ^ 2 := by positivity
    have hy0 : (3 / 4 : ℝ) + 1 / 1000 ≤ ol1Target g gL G (u t) zt 0 := by
      rw [hT0, le_div_iff₀ hden0]
      nlinarith
    simp only [ol1Iter, ol1Step]
    exact w9_shrinkTau_ge_of_add_le (by norm_num) (by linarith)

/-- **W9_11 (Per-Handoff Context-Loss Resolution Degradation — Layer C).** -/
theorem w9_pingpong_hop_count_context_loss_resolution_degradation
    (p gamma : ℝ) (hp : 0 < p) (hg0 : 0 < gamma) (hg1 : gamma < 1) :
    0 < p * gamma ∧
    p * gamma < p := by
  exact ⟨mul_pos hp hg0, by nlinarith⟩

/-- **W9_12 (Braess Triage Gate Restores Positive `6/11` Saddle-Node Headroom Margin — Layer C).** -/
theorem w9_braess_triage_gate_restores_positive_saddle_node_headroom_margin
    (D_base D_short alpha : ℝ)
    (hbase : D_base < 6 / 11)
    (hover : 6 / 11 < D_base + D_short)
    (hgate : alpha * D_short ≤ (6 / 11 - D_base) / 2) :
    D_base + D_short - 6 / 11 > 0 ∧
    (6 / 11 - D_base) / 2 ≤ 6 / 11 - (D_base + alpha * D_short) ∧
    0 < 6 / 11 - (D_base + alpha * D_short) := by
  exact ⟨by linarith, by linarith, by linarith⟩

end TheiaCommunities.CommunityVeilWave9BraessPingPongLaws
