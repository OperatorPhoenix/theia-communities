import Mathlib
import Arche.Calculus.SteeringFoundations1
import Arche.Calculus.SteeringFoundations3
import Theia.Steering.Part23
import Theia.Steering.Part24
import TheiaCommunities.CommunityVeilWave1EwsLaws

/-!
# Community Veil Wave 2 Laws — Post-Crisis Antifragility vs. `2M` Emergency-Control Scar Fossilization & Sunset-Shunt Unwinding (`Rungs 96–97`)

Machine-checked Lean 4 theorems (`0 sorry`, `0` warnings, `0` unused binders/hypotheses, standard
axioms `[Classical.choice, Quot.sound, propext]` only) for Overnight Wave 2:

1. **Rung 96 (`§1`):** Post-Shock Bifurcation Between Grounded Worn-Terrain Latch Learning (`0.0 W`
   standing shunt cost) and `2M` Emergency-Control Scar Fossilization (`21×` next-shock fragility
   amplification and calm-vs-second-shock rupture bifurcation; `6` theorems: `4 A + 2 C`).
2. **Rung 97 (`§2`):** The Sunset-Shunt Unwinding Law, Skill-Released Emergency Triage, Rule-Accretion
   Peacetime Ratchet Collapse, and Behavioral Veil Lens `L7` Recovery-Tail Hysteresis (`6` theorems:
   `4 A + 2 C`).
-/

set_option autoImplicit false

namespace TheiaCommunities.CommunityVeilWave2PostCrisisLaws

open Real
open Arche.Core
open Arche.Calculus.SteeringFoundations1
open Arche.Calculus.SteeringFoundations3

private lemma w2_shrinkTau_eq_zero_of_zero {tau : ℝ} (htau : 0 ≤ tau) :
    shrinkTau tau 0 = 0 := by
  unfold shrinkTau
  split_ifs with h1 h2 <;> linarith

private lemma w2_shrinkTau_ge_of_add_le {tau y c : ℝ}
    (hc : 0 < c) (hle : c + tau ≤ y) : c ≤ shrinkTau tau y := by
  have hgt : tau < y := by linarith
  unfold shrinkTau
  rw [if_pos hgt]
  linarith

private lemma w2_shrinkTau_le_self_of_nonneg {tau y : ℝ}
    (htau : 0 ≤ tau) (hy : 0 ≤ y) : shrinkTau tau y ≤ y := by
  unfold shrinkTau
  split_ifs with h1 h2 <;> linarith

private lemma w2_shrinkTau_nonneg_of_nonneg {tau y : ℝ}
    (hy : 0 ≤ y) : 0 ≤ shrinkTau tau y := by
  unfold shrinkTau
  split_ifs with h1 h2 <;> linarith

private lemma w2_shrinkTau_strict_mono_pos {tau y1 y2 : ℝ}
    (htau : 0 ≤ tau) (hy1 : 0 ≤ y1) (hlt : y1 < y2) (hfire : tau < y2) :
    shrinkTau tau y1 < shrinkTau tau y2 := by
  unfold shrinkTau
  rw [if_pos hfire]
  split_ifs with h1 h2 <;> linarith

private lemma w2_quad8_latch_step_ge_three_quarters
    {N : ℕ} (G : OneLawHypergraph N) (g gL tau : ℝ) (u z : Fin N → ℝ) (i : Fin N)
    (hg : g = 11 / 32) (hgL : gL = 1 / 2) (htau1 : tau ≤ 1 / 1000)
    (hG : G.incoming i = [⟨.pos, 8, [i, i]⟩]) (hu : u i = 0) (hz : 3 / 4 ≤ z i) :
    3 / 4 ≤ ol1Step g gL tau G u z i := by
  have hzi0 : 0 ≤ z i := by linarith
  have hp : (⟨TermSign.pos, 8, [i, i]⟩ : OneLawTerm N).evalProd z = (z i) ^ 2 := by
    simp only [OneLawTerm.evalProd, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil]
    ring
  have hp_nn : 0 ≤ (z i) ^ 2 := sq_nonneg (z i)
  have hS : G.signedSum z i = 8 * (z i) ^ 2 := by
    unfold OneLawHypergraph.signedSum
    rw [hG]
    simp [TermSign.toReal, hp]
  have hD : G.denomSum z i = 8 * (z i) ^ 2 := by
    unfold OneLawHypergraph.denomSum
    rw [hG]
    simp [hp, abs_of_nonneg hp_nn]
  have hT : ol1Target g gL G u z i = ((11 / 4 : ℝ) * (z i) ^ 2) / (1 / 2 + (11 / 4 : ℝ) * (z i) ^ 2) := by
    unfold ol1Target
    rw [hu, abs_zero, zero_add, add_zero, hS, hD, hg, hgL]
    ring
  have hsq : (9 / 16 : ℝ) ≤ (z i) ^ 2 := by nlinarith
  have hden : 0 < (1 / 2 : ℝ) + (11 / 4 : ℝ) * (z i) ^ 2 := by positivity
  have hy_ge : (3 / 4 : ℝ) + 1 / 1000 ≤ ol1Target g gL G u z i := by
    rw [hT, le_div_iff₀ hden]
    nlinarith
  rw [ol1Step]
  exact w2_shrinkTau_ge_of_add_le (by norm_num) (by linarith)

/-! ## §1. Rung 96 — Post-Crisis Grounded Learning vs. `2M` Emergency-Control Scar Fossilization -/

/-- **R96_01 (Crisis Triage Valve Caps Intake Overload While Preserving Core Competence Latch — Layer A).**
    During an acute external surge `u_surge ≥ 4`, an untriaged intake (`z_1 = 4/5 > 6/11`) exports
    excess denominator load onto core latch `0` and strictly contracts it (`ol1Step < z_0`), whereas
    engaging an emergency triage valve (`2` at `z_2 = 1`) strictly damps intake surge response while
    keeping core competence latched at `≥ 7/10` when triage caps intake load at `1/5`. -/
theorem r96_crisis_triage_prevents_overload_while_preserving_core_latch
    (g gL tau u_surge : ℝ)
    (hg : g = 11 / 32) (hgL : gL = 1 / 2) (htau0 : 0 ≤ tau) (htau1 : tau ≤ 1 / 1000)
    (hu : 4 ≤ u_surge) :
    let G_untriaged : OneLawHypergraph 2 :=
      ⟨fun k => if k = (0 : Fin 2) then [⟨.pos, 8, [0, 0]⟩, ⟨.zero, 1, [1]⟩] else []⟩
    let G_triaged : OneLawHypergraph 3 :=
      ⟨fun k =>
        if k = (0 : Fin 3) then [⟨.pos, 8, [0, 0]⟩, ⟨.zero, 1, [1]⟩]
        else if k = (1 : Fin 3) then [⟨.zero, 8, [2]⟩]
        else []⟩
    let u2 : Fin 2 → ℝ := fun k => if k = 1 then u_surge else 0
    let z2 : Fin 2 → ℝ := fun k => if k = 0 then 7 / 10 else 4 / 5
    let u3 : Fin 3 → ℝ := fun k => if k = 1 then u_surge else 0
    let z3 : Fin 3 → ℝ := fun k => if k = 0 then 7 / 10 else if k = 1 then 1 / 5 else 1
    ol1Step g gL tau G_untriaged u2 z2 0 < 7 / 10 ∧
    7 / 10 ≤ ol1Step g gL tau G_triaged u3 z3 0 ∧
    ol1Step g gL tau G_triaged u3 z3 1 < ol1Step g gL tau G_untriaged u2 z2 1 := by
  dsimp only
  set G_untriaged : OneLawHypergraph 2 :=
    ⟨fun k => if k = (0 : Fin 2) then [⟨.pos, 8, [0, 0]⟩, ⟨.zero, 1, [1]⟩] else []⟩
  set G_triaged : OneLawHypergraph 3 :=
    ⟨fun k =>
      if k = (0 : Fin 3) then [⟨.pos, 8, [0, 0]⟩, ⟨.zero, 1, [1]⟩]
      else if k = (1 : Fin 3) then [⟨.zero, 8, [2]⟩]
      else []⟩
  set u2 : Fin 2 → ℝ := fun k => if k = 1 then u_surge else 0
  set z2 : Fin 2 → ℝ := fun k => if k = 0 then 7 / 10 else 4 / 5
  set u3 : Fin 3 → ℝ := fun k => if k = 1 then u_surge else 0
  set z3 : Fin 3 → ℝ := fun k => if k = 0 then 7 / 10 else if k = 1 then 1 / 5 else 1
  refine ⟨?_, ?_, ?_⟩
  · have hT0 : ol1Target g gL G_untriaged u2 z2 0 = (539 : ℝ) / 849 := by
      unfold ol1Target OneLawHypergraph.signedSum OneLawHypergraph.denomSum
      simp [G_untriaged, u2, z2, OneLawTerm.evalProd, TermSign.toReal, hg, hgL]
      norm_num
    calc ol1Step g gL tau G_untriaged u2 z2 0
        ≤ ol1Target g gL G_untriaged u2 z2 0 := by
          apply w2_shrinkTau_le_self_of_nonneg htau0
          rw [hT0]; norm_num
      _ = (539 : ℝ) / 849 := hT0
      _ < 7 / 10 := by norm_num
  · have hT3 : ol1Target g gL G_triaged u3 z3 0 = (1078 : ℝ) / 1533 := by
      unfold ol1Target OneLawHypergraph.signedSum OneLawHypergraph.denomSum
      simp [G_triaged, u3, z3, OneLawTerm.evalProd, TermSign.toReal, hg, hgL]
      norm_num
    rw [ol1Step, hT3]
    exact w2_shrinkTau_ge_of_add_le (by norm_num) (by linarith)
  · have hTu1 : ol1Target g gL G_untriaged u2 z2 1 = u_surge / (1 / 2 + u_surge) := by
      unfold ol1Target OneLawHypergraph.signedSum OneLawHypergraph.denomSum
      simp [G_untriaged, u2, z2, hgL, abs_of_nonneg (by linarith : (0 : ℝ) ≤ u_surge)]
    have hTt1 : ol1Target g gL G_triaged u3 z3 1 = u_surge / (13 / 4 + u_surge) := by
      unfold ol1Target OneLawHypergraph.signedSum OneLawHypergraph.denomSum
      simp [G_triaged, u3, z3, OneLawTerm.evalProd, TermSign.toReal, hg, hgL,
        abs_of_nonneg (by linarith : (0 : ℝ) ≤ u_surge)]
      ring
    have hd1 : 0 < (1 / 2 : ℝ) + u_surge := by linarith
    have hd2 : 0 < (13 / 4 : ℝ) + u_surge := by linarith
    have hlt : ol1Target g gL G_triaged u3 z3 1 < ol1Target g gL G_untriaged u2 z2 1 := by
      rw [hTt1, hTu1]
      exact div_lt_div_of_pos_left (by linarith) hd1 (by linarith)
    have hfire : tau < ol1Target g gL G_untriaged u2 z2 1 := by
      rw [hTu1, lt_div_iff₀ hd1]
      nlinarith
    have hnn : 0 ≤ ol1Target g gL G_triaged u3 z3 1 := by
      rw [hTt1]; exact div_nonneg (by linarith) (le_of_lt hd2)
    exact w2_shrinkTau_strict_mono_pos htau0 hnn hlt hfire

/-- **R96_02 (Grounded Post-Crisis Worn-Terrain Latch Persists Across All Time at Zero Shunt Load — Layer A).**
    Once crisis contact writes a grounded quadratic worn-terrain skill latch (`z_0 ≥ 3/4`) and
    emergency triage unwinds (`z_1 = 0`), both the skill latch (`≥ 3/4`) and community delivery (`≥ 3/4`)
    persist across ALL post-crisis dark/calm ticks `t + 1` with `0.0` active triage shunt! -/
theorem r96_grounded_post_crisis_worn_terrain_latch_zero_shunt_persistence
    (g gL tau : ℝ) (hg : g = 11 / 32) (hgL : gL = 1 / 2)
    (htau0 : 0 ≤ tau) (htau1 : tau ≤ 1 / 1000)
    (z0 : Fin 3 → ℝ) (hz0 : 3 / 4 ≤ z0 0) (hz1 : z0 1 = 0) (t : ℕ) :
    let G : OneLawHypergraph 3 :=
      ⟨fun k =>
        if k = (0 : Fin 3) then [⟨.pos, 8, [0, 0]⟩]
        else if k = (2 : Fin 3) then [⟨.pos, 8, [0]⟩, ⟨.zero, 8, [1]⟩]
        else []⟩
    let u : ℕ → Fin 3 → ℝ := fun _ _ => 0
    3 / 4 ≤ ol1Iter g gL tau G u z0 (t + 1) 0 ∧
    ol1Iter g gL tau G u z0 (t + 1) 1 = 0 ∧
    3 / 4 ≤ ol1Iter g gL tau G u z0 (t + 1) 2 := by
  dsimp only
  set G : OneLawHypergraph 3 :=
    ⟨fun k =>
      if k = (0 : Fin 3) then [⟨.pos, 8, [0, 0]⟩]
      else if k = (2 : Fin 3) then [⟨.pos, 8, [0]⟩, ⟨.zero, 8, [1]⟩]
      else []⟩
  set u : ℕ → Fin 3 → ℝ := fun _ _ => 0
  have h01 : ∀ k : ℕ, 3 / 4 ≤ ol1Iter g gL tau G u z0 k 0 ∧ ol1Iter g gL tau G u z0 k 1 = 0 := by
    intro k
    induction k with
    | zero => exact ⟨hz0, hz1⟩
    | succ k ih =>
      rcases ih with ⟨hk0, _⟩
      refine ⟨?_, ?_⟩
      · simp only [ol1Iter]
        exact w2_quad8_latch_step_ge_three_quarters G g gL tau (u k) (ol1Iter g gL tau G u z0 k) 0
          hg hgL htau1 (by simp [G]) (by simp [u]) hk0
      · simp only [ol1Iter, ol1Step, ol1Target, OneLawHypergraph.signedSum, OneLawHypergraph.denomSum]
        have hG1 : G.incoming 1 = [] := by simp [G]
        rw [hG1]
        simp [u, w2_shrinkTau_eq_zero_of_zero htau0]
  rcases h01 t with ⟨ht0, ht1⟩
  rcases h01 (t + 1) with ⟨ht1_0, ht1_1⟩
  refine ⟨ht1_0, ht1_1, ?_⟩
  set zt := ol1Iter g gL tau G u z0 t
  have hzt0_nn : 0 ≤ zt 0 := by linarith
  have hT2 : ol1Target g gL G (u t) zt 2 = ((11 / 4 : ℝ) * zt 0) / (1 / 2 + (11 / 4 : ℝ) * zt 0) := by
    unfold ol1Target OneLawHypergraph.signedSum OneLawHypergraph.denomSum
    have hG2 : G.incoming 2 = [⟨.pos, 8, [0]⟩, ⟨.zero, 8, [1]⟩] := by simp [G]
    rw [hG2]
    simp [u, OneLawTerm.evalProd, TermSign.toReal, ht1, abs_of_nonneg hzt0_nn, hg, hgL]
    ring
  have hden : 0 < (1 / 2 : ℝ) + (11 / 4 : ℝ) * zt 0 := by linarith
  have hy2 : (3 / 4 : ℝ) + 1 / 1000 ≤ ol1Target g gL G (u t) zt 2 := by
    rw [hT2, le_div_iff₀ hden]
    linarith
  simp only [ol1Iter, ol1Step]
  exact w2_shrinkTau_ge_of_add_le (by norm_num) (by linarith)

/-- **R96_03 (Fossilized Emergency-Control Scar Locks On Forever & Geometrically Contracts Core Skill — Layer A).**
    If an emergency coercive control node (`1`) is wired with an ungated self-holding latch `(1, 8, [1, 1])`,
    it remains permanently locked at `≥ 3/4` across ALL post-crisis ticks `t` even at `u ≡ 0`, imposing
    standing shunt load `(0, 8, [1])` (`≥ 6 > 6/11`) that geometrically crushes grounded skill `0` as `(2/3)^t`! -/
theorem r96_fossilized_emergency_scar_permanent_lockin_and_headroom_drain
    (g gL tau : ℝ) (hg : g = 11 / 32) (hgL : gL = 1 / 2)
    (htau0 : 0 ≤ tau) (htau1 : tau ≤ 1 / 1000)
    (z0 : Fin 3 → ℝ) (hz0 : 0 ≤ z0 0) (hz1 : 3 / 4 ≤ z0 1) (t : ℕ) :
    let G : OneLawHypergraph 3 :=
      ⟨fun k =>
        if k = (0 : Fin 3) then [⟨.pos, 8, [0, 0]⟩, ⟨.zero, 8, [1]⟩]
        else if k = (1 : Fin 3) then [⟨.pos, 8, [1, 1]⟩]
        else [⟨.pos, 8, [0]⟩]⟩
    let u : ℕ → Fin 3 → ℝ := fun _ _ => 0
    3 / 4 ≤ ol1Iter g gL tau G u z0 t 1 ∧
    0 ≤ ol1Iter g gL tau G u z0 t 0 ∧
    ol1Iter g gL tau G u z0 t 0 ≤ (2 / 3) ^ t * z0 0 := by
  dsimp only
  set G : OneLawHypergraph 3 :=
    ⟨fun k =>
      if k = (0 : Fin 3) then [⟨.pos, 8, [0, 0]⟩, ⟨.zero, 8, [1]⟩]
      else if k = (1 : Fin 3) then [⟨.pos, 8, [1, 1]⟩]
      else [⟨.pos, 8, [0]⟩]⟩
  set u : ℕ → Fin 3 → ℝ := fun _ _ => 0
  induction t with
  | zero => simp [ol1Iter, hz1, hz0]
  | succ t ih =>
    rcases ih with ⟨ht1, ht0_nn, ht0_le⟩
    set zt := ol1Iter g gL tau G u z0 t
    have hnext1 : 3 / 4 ≤ ol1Iter g gL tau G u z0 (t + 1) 1 := by
      simp only [ol1Iter]
      exact w2_quad8_latch_step_ge_three_quarters G g gL tau (u t) zt 1 hg hgL htau1
        (by simp [G]) (by simp [u]) ht1
    have hzt1_nn : 0 ≤ zt 1 := by linarith
    have hp0 : 0 ≤ (zt 0) ^ 2 := sq_nonneg (zt 0)
    have hT0 : ol1Target g gL G (u t) zt 0 =
        ((11 / 4 : ℝ) * (zt 0) ^ 2) / (1 / 2 + (11 / 4 : ℝ) * (zt 0) ^ 2 + (11 / 4 : ℝ) * zt 1) := by
      unfold ol1Target OneLawHypergraph.signedSum OneLawHypergraph.denomSum
      have hG0 : G.incoming 0 = [⟨.pos, 8, [0, 0]⟩, ⟨.zero, 8, [1]⟩] := by simp [G]
      rw [hG0]
      simp [u, OneLawTerm.evalProd, TermSign.toReal, abs_of_nonneg ht0_nn, abs_of_nonneg hzt1_nn, hg, hgL]
      congr 1 <;> ring
    have hden : 0 < (1 / 2 : ℝ) + (11 / 4 : ℝ) * (zt 0) ^ 2 + (11 / 4 : ℝ) * zt 1 := by positivity
    have hT0_nn : 0 ≤ ol1Target g gL G (u t) zt 0 := by
      rw [hT0]; exact div_nonneg (by positivity) (le_of_lt hden)
    have hT0_bound : ol1Target g gL G (u t) zt 0 ≤ (2 / 3 : ℝ) * zt 0 := by
      rw [hT0, div_le_iff₀ hden]
      have h1 : (41 / 16 : ℝ) ≤ (1 / 2 : ℝ) + (11 / 4 : ℝ) * zt 1 := by linarith
      have h2 : 0 ≤ (zt 0 - 3 / 4) ^ 2 := sq_nonneg _
      have hquad : 0 ≤ (11 / 6 : ℝ) * (zt 0) ^ 2 - (11 / 4 : ℝ) * zt 0 + 41 / 24 := by
        have hid : (11 / 6 : ℝ) * (zt 0) ^ 2 - (11 / 4 : ℝ) * zt 0 + 41 / 24 =
            (11 / 6 : ℝ) * (zt 0 - 3 / 4) ^ 2 + 65 / 96 := by ring
        rw [hid]; linarith
      have hmul_q : 0 ≤ zt 0 * ((11 / 6 : ℝ) * (zt 0) ^ 2 - (11 / 4 : ℝ) * zt 0 + 41 / 24) :=
        mul_nonneg ht0_nn hquad
      nlinarith
    refine ⟨hnext1, ?_, ?_⟩
    · simp only [ol1Iter, ol1Step]
      exact w2_shrinkTau_nonneg_of_nonneg hT0_nn
    · simp only [ol1Iter, ol1Step]
      calc shrinkTau tau (ol1Target g gL G (u t) zt 0)
          ≤ ol1Target g gL G (u t) zt 0 := w2_shrinkTau_le_self_of_nonneg htau0 hT0_nn
        _ ≤ (2 / 3 : ℝ) * zt 0 := hT0_bound
        _ ≤ (2 / 3 : ℝ) * ((2 / 3) ^ t * z0 0) := mul_le_mul_of_nonneg_left ht0_le (by norm_num)
        _ = (2 / 3) ^ (t + 1) * z0 0 := by rw [pow_succ']; ring

/-- **R96_04 (`21×` Post-Crisis Next-Shock Fragility Amplification Under Fossilized Emergency Scar — Layer C).**
    At the canonical `D_crit = 6/11` saddle-node rim, unwinding triage to `0` preserves full `6/11`
    next-shock headroom, whereas retaining a fossilized emergency scar `D_scar = 40/77` shrinks
    remaining survivable margin `21`-fold (`2/77 = (6/11) / 21`), causing any moderate second shock
    `delta_shock ∈ (2/77, 6/11]` to spare the grounded community while rupturing the scarred one! -/
theorem r96_twenty_one_fold_next_shock_fragility_amplification_law
    (D_crit D_scar delta_shock : ℝ)
    (hcrit : D_crit = 6 / 11) (hscar : D_scar = 40 / 77)
    (hd0 : 2 / 77 < delta_shock) (hd1 : delta_shock ≤ 6 / 11) :
    D_crit - 0 = 21 * (D_crit - D_scar) ∧
    0 + delta_shock ≤ D_crit ∧
    D_crit < D_scar + delta_shock := by
  refine ⟨?_, ?_, ?_⟩ <;> linarith

/-- **R96_05 (Calm Post-Crisis Pooling vs. Second-Shock Hypergraph Rupture Bifurcation — Layer A).**
    During post-crisis calm (`shock_2 = 0`), BOTH the Grounded community (`scar = 0`) and the
    Scarred community (`scar = 40/77`) look healthy above `3/5` (`0.60`), pooling macro KPIs; yet
    under an identical moderate second shock (`shock_2 = 3/11`), the Grounded community stays above
    `7/10` while the Scarred community drops strictly lower across the `6/11` cliff! -/
theorem r96_calm_pooling_vs_second_shock_hypergraph_rupture_bifurcation
    (g gL tau : ℝ) (hg : g = 11 / 32) (hgL : gL = 1 / 2)
    (htau0 : 0 ≤ tau) (htau1 : tau ≤ 1 / 1000) :
    let G : OneLawHypergraph 4 :=
      ⟨fun k =>
        if k = (3 : Fin 4) then [⟨.pos, 8, [0, 0]⟩, ⟨.zero, 1, [1]⟩, ⟨.zero, 1, [2]⟩]
        else []⟩
    let u : Fin 4 → ℝ := fun _ => 0
    let z_care_calm : Fin 4 → ℝ := fun k => if k = 0 then 3 / 4 else 0
    let z_scar_calm : Fin 4 → ℝ := fun k => if k = 0 then 3 / 4 else if k = 1 then 40 / 77 else 0
    let z_care_shock : Fin 4 → ℝ := fun k => if k = 0 then 3 / 4 else if k = 2 then 3 / 11 else 0
    let z_scar_shock : Fin 4 → ℝ :=
      fun k => if k = 0 then 3 / 4 else if k = 1 then 40 / 77 else if k = 2 then 3 / 11 else 0
    3 / 5 < ol1Step g gL tau G u z_care_calm 3 ∧
    3 / 5 < ol1Step g gL tau G u z_scar_calm 3 ∧
    7 / 10 ≤ ol1Step g gL tau G u z_care_shock 3 ∧
    ol1Step g gL tau G u z_scar_shock 3 < ol1Step g gL tau G u z_care_shock 3 := by
  dsimp only
  set G : OneLawHypergraph 4 :=
    ⟨fun k =>
      if k = (3 : Fin 4) then [⟨.pos, 8, [0, 0]⟩, ⟨.zero, 1, [1]⟩, ⟨.zero, 1, [2]⟩]
      else []⟩
  set u : Fin 4 → ℝ := fun _ => 0
  set z_care_calm : Fin 4 → ℝ := fun k => if k = 0 then 3 / 4 else 0
  set z_scar_calm : Fin 4 → ℝ := fun k => if k = 0 then 3 / 4 else if k = 1 then 40 / 77 else 0
  set z_care_shock : Fin 4 → ℝ := fun k => if k = 0 then 3 / 4 else if k = 2 then 3 / 11 else 0
  set z_scar_shock : Fin 4 → ℝ :=
    fun k => if k = 0 then 3 / 4 else if k = 1 then 40 / 77 else if k = 2 then 3 / 11 else 0
  have hTc0 : ol1Target g gL G u z_care_calm 3 = (99 : ℝ) / 131 := by
    unfold ol1Target OneLawHypergraph.signedSum OneLawHypergraph.denomSum
    simp [G, u, z_care_calm, OneLawTerm.evalProd, TermSign.toReal, hg, hgL]; norm_num
  have hTs0 : ol1Target g gL G u z_scar_calm 3 = (693 : ℝ) / 997 := by
    unfold ol1Target OneLawHypergraph.signedSum OneLawHypergraph.denomSum
    simp [G, u, z_scar_calm, OneLawTerm.evalProd, TermSign.toReal, hg, hgL]; norm_num
  have hTc1 : ol1Target g gL G u z_care_shock 3 = (99 : ℝ) / 137 := by
    unfold ol1Target OneLawHypergraph.signedSum OneLawHypergraph.denomSum
    simp [G, u, z_care_shock, OneLawTerm.evalProd, TermSign.toReal, hg, hgL]; norm_num
  have hTs1 : ol1Target g gL G u z_scar_shock 3 = (693 : ℝ) / 1039 := by
    unfold ol1Target OneLawHypergraph.signedSum OneLawHypergraph.denomSum
    simp [G, u, z_scar_shock, OneLawTerm.evalProd, TermSign.toReal, hg, hgL]; norm_num
  refine ⟨?_, ?_, ?_, ?_⟩
  · have h := w2_shrinkTau_ge_of_add_le (tau := tau) (c := 61 / 100) (y := ol1Target g gL G u z_care_calm 3)
      (by norm_num) (by rw [hTc0]; linarith)
    rw [ol1Step]; linarith
  · have h := w2_shrinkTau_ge_of_add_le (tau := tau) (c := 61 / 100) (y := ol1Target g gL G u z_scar_calm 3)
      (by norm_num) (by rw [hTs0]; linarith)
    rw [ol1Step]; linarith
  · rw [ol1Step]
    exact w2_shrinkTau_ge_of_add_le (by norm_num) (by rw [hTc1]; linarith)
  · apply w2_shrinkTau_strict_mono_pos htau0
    · rw [hTs1]; norm_num
    · rw [hTs1, hTc1]; norm_num
    · rw [hTc1]; linarith

/-- **R96_06 (Standing `2M` Bureaucratic Compliance Burn Inequality — Layer C).**
    Retaining post-crisis counter-checking escort/compliance force `p_escort > 0` against productive
    flow `p_work > 0` burns strictly positive `2M = 2 min(p_work, p_escort) > 0` every window while
    strictly reducing net forward progress below grounded `0`-escort operation. -/
theorem r96_standing_2m_bureaucratic_overhead_burn_inequality
    (p_work p_escort : ℝ) (hw : 0 < p_work) (he : 0 < p_escort) :
    2 * min p_work 0 = 0 ∧
    0 < 2 * min p_work p_escort ∧
    p_work - p_escort < p_work := by
  refine ⟨?_, ?_, ?_⟩
  · rw [min_eq_right (le_of_lt hw)]; ring
  · have hm : 0 < min p_work p_escort := lt_min hw he
    linarith
  · linarith

/-! ## §2. Rung 97 — The Sunset-Shunt Unwinding Law, Rule-Accretion Ratchet & Veil Lens `L7` -/

/-- **R97_01 (Crisis-Sustained Sunset Shunt Engages During Shock & Contracts Geometrically Post-Shock — Layer A).**
    Wiring emergency triage `1` with subcritical quadratic base `(1, 4, [1, 1])` (`4 < 64/11`) plus
    crisis-gated `Order-3` hold `(1, 6, [0, 1, 1])` keeps triage engaged at `≥ 3/4` while crisis
    indicator `z_on 0 ≥ 3/4`, and automatically contracts by factor `≤ 7/8` per tick once crisis
    clears (`z_clear 0 = 0`) — zero manual repeal vote required! -/
theorem r97_sunset_shunt_crisis_engaged_and_post_crisis_geometric_contraction
    (g gL tau : ℝ) (hg : g = 11 / 32) (hgL : gL = 1 / 2)
    (htau0 : 0 ≤ tau) (htau1 : tau ≤ 1 / 1000)
    (z_on z_clear : Fin 2 → ℝ)
    (hon0 : 3 / 4 ≤ z_on 0) (hon1 : 3 / 4 ≤ z_on 1)
    (hcl0 : z_clear 0 = 0) (hcl1 : 0 ≤ z_clear 1) :
    let G : OneLawHypergraph 2 :=
      ⟨fun k => if k = (1 : Fin 2) then [⟨.pos, 4, [1, 1]⟩, ⟨.pos, 6, [0, 1, 1]⟩] else []⟩
    let u_off : Fin 2 → ℝ := fun _ => 0
    3 / 4 ≤ ol1Step g gL tau G u_off z_on 1 ∧
    ol1Step g gL tau G u_off z_clear 1 ≤ (7 / 8) * z_clear 1 := by
  dsimp only
  set G : OneLawHypergraph 2 :=
    ⟨fun k => if k = (1 : Fin 2) then [⟨.pos, 4, [1, 1]⟩, ⟨.pos, 6, [0, 1, 1]⟩] else []⟩
  set u_off : Fin 2 → ℝ := fun _ => 0
  refine ⟨?_, ?_⟩
  · have h0_nn : 0 ≤ z_on 0 := by linarith
    have hmul1 : 0 ≤ z_on 1 * z_on 1 := mul_self_nonneg (z_on 1)
    have hmul3 : 0 ≤ z_on 0 * (z_on 1 * z_on 1) := mul_nonneg h0_nn hmul1
    have hTon : ol1Target g gL G u_off z_on 1 =
        ((11 / 32 : ℝ) * ((4 + 6 * z_on 0) * (z_on 1) ^ 2)) /
          (1 / 2 + (11 / 32 : ℝ) * ((4 + 6 * z_on 0) * (z_on 1) ^ 2)) := by
      unfold ol1Target OneLawHypergraph.signedSum OneLawHypergraph.denomSum
      have hG1 : G.incoming 1 = [⟨.pos, 4, [1, 1]⟩, ⟨.pos, 6, [0, 1, 1]⟩] := by simp [G]
      rw [hG1]
      simp [u_off, OneLawTerm.evalProd, TermSign.toReal, abs_of_nonneg hmul1,
        abs_of_nonneg hmul3, hg, hgL]
      ring
    have hsq : (9 / 16 : ℝ) ≤ (z_on 1) ^ 2 := by nlinarith
    have hc : (17 / 2 : ℝ) ≤ 4 + 6 * z_on 0 := by linarith
    have hprod : (153 / 32 : ℝ) ≤ (4 + 6 * z_on 0) * (z_on 1) ^ 2 := by nlinarith
    have hden : 0 < (1 / 2 : ℝ) + (11 / 32 : ℝ) * ((4 + 6 * z_on 0) * (z_on 1) ^ 2) := by linarith
    have hy : (3 / 4 : ℝ) + 1 / 1000 ≤ ol1Target g gL G u_off z_on 1 := by
      rw [hTon, le_div_iff₀ hden]
      nlinarith
    rw [ol1Step]
    exact w2_shrinkTau_ge_of_add_le (by norm_num) (by linarith)
  · have hTcl : ol1Target g gL G u_off z_clear 1 =
        ((11 : ℝ) * (z_clear 1) ^ 2) / (4 + 11 * (z_clear 1) ^ 2) := by
      unfold ol1Target OneLawHypergraph.signedSum OneLawHypergraph.denomSum
      have hG1 : G.incoming 1 = [⟨.pos, 4, [1, 1]⟩, ⟨.pos, 6, [0, 1, 1]⟩] := by simp [G]
      rw [hG1]
      simp [u_off, OneLawTerm.evalProd, TermSign.toReal, hcl0, abs_of_nonneg hcl1, hg, hgL]
      have hd1 : (1 / 2 : ℝ) + (11 / 32 : ℝ) * (4 * (z_clear 1 * z_clear 1)) ≠ 0 := by positivity
      have hd2 : (4 : ℝ) + 11 * (z_clear 1) ^ 2 ≠ 0 := by positivity
      field_simp
      ring
    have hden : 0 < (4 : ℝ) + 11 * (z_clear 1) ^ 2 := by positivity
    have hT_nn : 0 ≤ ol1Target g gL G u_off z_clear 1 := by
      rw [hTcl]; exact div_nonneg (by positivity) (le_of_lt hden)
    have hT_le : ol1Target g gL G u_off z_clear 1 ≤ (7 / 8 : ℝ) * z_clear 1 := by
      rw [hTcl, div_le_iff₀ hden]
      have hq : 0 ≤ (77 / 8 : ℝ) * (z_clear 1) ^ 2 - 11 * z_clear 1 + 7 / 2 := by
        have hid : (77 / 8 : ℝ) * (z_clear 1) ^ 2 - 11 * z_clear 1 + 7 / 2 =
            (77 / 8 : ℝ) * (z_clear 1 - 4 / 7) ^ 2 + 5 / 14 := by ring
        rw [hid]; positivity
      have hm := mul_nonneg hcl1 hq
      nlinarith
    calc ol1Step g gL tau G u_off z_clear 1
        ≤ ol1Target g gL G u_off z_clear 1 := w2_shrinkTau_le_self_of_nonneg htau0 hT_nn
      _ ≤ (7 / 8) * z_clear 1 := hT_le

/-- **R97_02 (Competence-Released Emergency Triage: Learned Skill Shunts Triage Across `6/11` Cliff — Layer A).**
    Wiring newly learned grounded competence `0` (`z_0 ≥ 3/4`) as a pure-shunt release `(0, 8, [0])`
    onto emergency triage `1` pushes triage across its `6/11` saddle-node cliff (`8 · 3/4 = 6 > 6/11`),
    preserving `z_0 ≥ 3/4` while forcing `1` to contract by `≤ 2/3` in one step! -/
theorem r97_learned_skill_shunts_emergency_triage_to_subcritical_release
    (g gL tau : ℝ) (hg : g = 11 / 32) (hgL : gL = 1 / 2)
    (htau0 : 0 ≤ tau) (htau1 : tau ≤ 1 / 1000)
    (z : Fin 2 → ℝ) (hz0 : 3 / 4 ≤ z 0) (hz1 : 0 ≤ z 1) :
    let G : OneLawHypergraph 2 :=
      ⟨fun k => if k = (0 : Fin 2) then [⟨.pos, 8, [0, 0]⟩] else [⟨.pos, 8, [1, 1]⟩, ⟨.zero, 8, [0]⟩]⟩
    let u : Fin 2 → ℝ := fun _ => 0
    3 / 4 ≤ ol1Step g gL tau G u z 0 ∧
    ol1Step g gL tau G u z 1 ≤ (2 / 3) * z 1 := by
  dsimp only
  set G : OneLawHypergraph 2 :=
    ⟨fun k => if k = (0 : Fin 2) then [⟨.pos, 8, [0, 0]⟩] else [⟨.pos, 8, [1, 1]⟩, ⟨.zero, 8, [0]⟩]⟩
  set u : Fin 2 → ℝ := fun _ => 0
  refine ⟨?_, ?_⟩
  · exact w2_quad8_latch_step_ge_three_quarters G g gL tau u z 0 hg hgL htau1
      (by simp [G]) (by simp [u]) hz0
  · have hz0_nn : 0 ≤ z 0 := by linarith
    have hT1 : ol1Target g gL G u z 1 =
        ((11 / 4 : ℝ) * (z 1) ^ 2) / (1 / 2 + (11 / 4 : ℝ) * (z 1) ^ 2 + (11 / 4 : ℝ) * z 0) := by
      unfold ol1Target OneLawHypergraph.signedSum OneLawHypergraph.denomSum
      have hG1 : G.incoming 1 = [⟨.pos, 8, [1, 1]⟩, ⟨.zero, 8, [0]⟩] := by simp [G]
      rw [hG1]
      simp [u, OneLawTerm.evalProd, TermSign.toReal, abs_of_nonneg hz1,
        abs_of_nonneg hz0_nn, hg, hgL]
      congr 1 <;> ring
    have hden : 0 < (1 / 2 : ℝ) + (11 / 4 : ℝ) * (z 1) ^ 2 + (11 / 4 : ℝ) * z 0 := by positivity
    have hT_nn : 0 ≤ ol1Target g gL G u z 1 := by
      rw [hT1]; exact div_nonneg (by positivity) (le_of_lt hden)
    have hT_le : ol1Target g gL G u z 1 ≤ (2 / 3 : ℝ) * z 1 := by
      rw [hT1, div_le_iff₀ hden]
      have hq : 0 ≤ (11 / 6 : ℝ) * (z 1) ^ 2 - (11 / 4 : ℝ) * z 1 + 41 / 24 := by
        have hid : (11 / 6 : ℝ) * (z 1) ^ 2 - (11 / 4 : ℝ) * z 1 + 41 / 24 =
            (11 / 6 : ℝ) * (z 1 - 3 / 4) ^ 2 + 65 / 96 := by ring
        rw [hid]; positivity
      have hm := mul_nonneg hz1 hq
      nlinarith
    calc ol1Step g gL tau G u z 1
        ≤ ol1Target g gL G u z 1 := w2_shrinkTau_le_self_of_nonneg htau0 hT_nn
      _ ≤ (2 / 3) * z 1 := hT_le

/-- **R97_03 (Multi-Step Competence-Released Triage Unwinding Across All Time — Layer A).**
    Under `z_0(0) ≥ 3/4` and `z_1(0) ≥ 0`, grounded competence stays `≥ 3/4` across all `t : ℕ`
    while emergency triage decays geometrically as `(2/3)^t z_1(0)` at zero ongoing control cost. -/
theorem r97_multi_step_sunset_triage_unwinding_contraction
    (g gL tau : ℝ) (hg : g = 11 / 32) (hgL : gL = 1 / 2)
    (htau0 : 0 ≤ tau) (htau1 : tau ≤ 1 / 1000)
    (z0 : Fin 2 → ℝ) (hz0 : 3 / 4 ≤ z0 0) (hz1 : 0 ≤ z0 1) (t : ℕ) :
    let G : OneLawHypergraph 2 :=
      ⟨fun k => if k = (0 : Fin 2) then [⟨.pos, 8, [0, 0]⟩] else [⟨.pos, 8, [1, 1]⟩, ⟨.zero, 8, [0]⟩]⟩
    let u : ℕ → Fin 2 → ℝ := fun _ _ => 0
    3 / 4 ≤ ol1Iter g gL tau G u z0 t 0 ∧
    0 ≤ ol1Iter g gL tau G u z0 t 1 ∧
    ol1Iter g gL tau G u z0 t 1 ≤ (2 / 3) ^ t * z0 1 := by
  dsimp only
  set G : OneLawHypergraph 2 :=
    ⟨fun k => if k = (0 : Fin 2) then [⟨.pos, 8, [0, 0]⟩] else [⟨.pos, 8, [1, 1]⟩, ⟨.zero, 8, [0]⟩]⟩
  set u : ℕ → Fin 2 → ℝ := fun _ _ => 0
  induction t with
  | zero => simp [ol1Iter, hz0, hz1]
  | succ t ih =>
    rcases ih with ⟨ht0, ht1_nn, ht1_le⟩
    have hstep := r97_learned_skill_shunts_emergency_triage_to_subcritical_release
      g gL tau hg hgL htau0 htau1 (ol1Iter g gL tau G u z0 t) ht0 ht1_nn
    refine ⟨hstep.1, ?_, ?_⟩
    · set zt := ol1Iter g gL tau G u z0 t
      have hz0t : 0 ≤ zt 0 := by linarith
      have hT1_eq : ol1Target g gL G (u t) zt 1 =
          ((11 / 4 : ℝ) * (zt 1) ^ 2) / (1 / 2 + (11 / 4 : ℝ) * (zt 1) ^ 2 + (11 / 4 : ℝ) * zt 0) := by
        unfold ol1Target OneLawHypergraph.signedSum OneLawHypergraph.denomSum
        have hG1 : G.incoming 1 = [⟨.pos, 8, [1, 1]⟩, ⟨.zero, 8, [0]⟩] := by simp [G]
        rw [hG1]
        simp [u, OneLawTerm.evalProd, TermSign.toReal, abs_of_nonneg ht1_nn,
          abs_of_nonneg hz0t, hg, hgL]
        congr 1 <;> ring
      simp only [ol1Iter, ol1Step]
      apply w2_shrinkTau_nonneg_of_nonneg
      rw [hT1_eq]
      positivity
    · calc ol1Iter g gL tau G u z0 (t + 1) 1
          ≤ (2 / 3 : ℝ) * ol1Iter g gL tau G u z0 t 1 := hstep.2
        _ ≤ (2 / 3 : ℝ) * ((2 / 3) ^ t * z0 1) := mul_le_mul_of_nonneg_left ht1_le (by norm_num)
        _ = (2 / 3) ^ (t + 1) * z0 1 := by rw [pow_succ']; ring

/-- **R97_04 (Repeated-Incident Rule-Accretion Ratchet & Peacetime Collapse Converse — Layer A).**
    When each survived crisis leaves behind one small permanent compliance rule (`1/5 < 6/11`),
    a single fossilized rule (`D_1 = 1/5`) looks benign in peacetime (`ol1Step ≥ 7/10`), yet
    accumulating `4` such rules (`4 · 1/5 = 4/5 > 6/11`) strictly contracts core community capacity
    (`ol1Step < z_core` for EVERY `z_core > 0`) in complete peacetime (`u ≡ 0`)! -/
theorem r97_repeated_incident_rule_accretion_ratchet_peacetime_collapse
    (g gL tau z_core : ℝ) (hg : g = 11 / 32) (hgL : gL = 1 / 2)
    (htau0 : 0 ≤ tau) (htau1 : tau ≤ 1 / 1000) (hzc : 0 < z_core) :
    let G : OneLawHypergraph 5 :=
      ⟨fun k =>
        if k = (0 : Fin 5) then
          [⟨.pos, 8, [0, 0]⟩, ⟨.zero, 1, [1]⟩, ⟨.zero, 1, [2]⟩, ⟨.zero, 1, [3]⟩, ⟨.zero, 1, [4]⟩]
        else [⟨.pos, 8, [k, k]⟩]⟩
    let u : Fin 5 → ℝ := fun _ => 0
    let z_1scar : Fin 5 → ℝ := fun k => if k = 0 then 7 / 10 else if k = 1 then 1 / 5 else 0
    let z_4scars : Fin 5 → ℝ := fun k => if k = 0 then z_core else 1 / 5
    7 / 10 ≤ ol1Step g gL tau G u z_1scar 0 ∧
    ol1Step g gL tau G u z_4scars 0 < z_core := by
  dsimp only
  set G : OneLawHypergraph 5 :=
    ⟨fun k =>
      if k = (0 : Fin 5) then
        [⟨.pos, 8, [0, 0]⟩, ⟨.zero, 1, [1]⟩, ⟨.zero, 1, [2]⟩, ⟨.zero, 1, [3]⟩, ⟨.zero, 1, [4]⟩]
      else [⟨.pos, 8, [k, k]⟩]⟩
  set u : Fin 5 → ℝ := fun _ => 0
  set z_1scar : Fin 5 → ℝ := fun k => if k = 0 then 7 / 10 else if k = 1 then 1 / 5 else 0
  set z_4scars : Fin 5 → ℝ := fun k => if k = 0 then z_core else 1 / 5
  refine ⟨?_, ?_⟩
  · have hT1 : ol1Target g gL G u z_1scar 0 = (1078 : ℝ) / 1533 := by
      unfold ol1Target OneLawHypergraph.signedSum OneLawHypergraph.denomSum
      simp [G, u, z_1scar, OneLawTerm.evalProd, TermSign.toReal, hg, hgL]
      norm_num
    rw [ol1Step, hT1]
    exact w2_shrinkTau_ge_of_add_le (by norm_num) (by linarith)
  · have hT4 : ol1Target g gL G u z_4scars 0 =
        ((11 / 4 : ℝ) * z_core ^ 2) / (31 / 40 + (11 / 4 : ℝ) * z_core ^ 2) := by
      unfold ol1Target OneLawHypergraph.signedSum OneLawHypergraph.denomSum
      have hG0 : G.incoming 0 =
          [⟨.pos, 8, [0, 0]⟩, ⟨.zero, 1, [1]⟩, ⟨.zero, 1, [2]⟩, ⟨.zero, 1, [3]⟩, ⟨.zero, 1, [4]⟩] := by
        simp [G]
      rw [hG0]
      simp [u, z_4scars, OneLawTerm.evalProd, TermSign.toReal, abs_of_nonneg (le_of_lt hzc), hg, hgL]
      congr 1 <;> ring
    have hden : 0 < (31 / 40 : ℝ) + (11 / 4 : ℝ) * z_core ^ 2 := by positivity
    have hT4_nn : 0 ≤ ol1Target g gL G u z_4scars 0 := by
      rw [hT4]; exact div_nonneg (by positivity) (le_of_lt hden)
    have hT4_lt : ol1Target g gL G u z_4scars 0 < z_core := by
      rw [hT4, div_lt_iff₀ hden]
      have hpos : 0 < (11 / 4 : ℝ) * (z_core - 1 / 2) ^ 2 + 7 / 80 := by positivity
      have hid : z_core * (31 / 40 + (11 / 4 : ℝ) * z_core ^ 2) - (11 / 4 : ℝ) * z_core ^ 2 =
          z_core * ((11 / 4 : ℝ) * (z_core - 1 / 2) ^ 2 + 7 / 80) := by ring
      nlinarith [mul_pos hzc hpos]
    calc ol1Step g gL tau G u z_4scars 0
        ≤ ol1Target g gL G u z_4scars 0 := w2_shrinkTau_le_self_of_nonneg htau0 hT4_nn
      _ < z_core := hT4_lt

/-- **R97_05 (Behavioral Veil Lens `L7` Recovery-Tail Hysteresis Separation — Layer C).**
    Behind the Behavioral Veil, normalized post-shock recovery-tail residual overhead
    `max(0, e_tail / e_base - 1)` vanishes identically (`= 0`) for Grounded Unwinding (`e_tail_care ≤ e_base`)
    while bounding fossilized bureaucratic scar retention below by `delta_scar > 0` *during the calm
    recovery tail*, long before Shock #2 arrives. -/
theorem r97_veil_l7_recovery_tail_hysteresis_separates_unwinding_from_scar
    (e_base e_tail_care e_tail_scar delta_scar : ℝ)
    (hb : 0 < e_base) (hd : 0 < delta_scar)
    (hcare : e_tail_care ≤ e_base) (hscar : e_base * (1 + delta_scar) ≤ e_tail_scar) :
    max 0 (e_tail_care / e_base - 1) = 0 ∧
    0 < max 0 (e_tail_scar / e_base - 1) ∧
    delta_scar ≤ max 0 (e_tail_scar / e_base - 1) := by
  have hdiv_s : 1 + delta_scar ≤ e_tail_scar / e_base := by
    rw [le_div_iff₀ hb]
    linarith
  have hsub_s : delta_scar ≤ e_tail_scar / e_base - 1 := by linarith
  have hle_max : delta_scar ≤ max 0 (e_tail_scar / e_base - 1) := le_trans hsub_s (le_max_right 0 _)
  refine ⟨?_, lt_of_lt_of_le hd hle_max, hle_max⟩
  apply max_eq_left
  have hdiv : e_tail_care / e_base ≤ 1 := (div_le_one hb).2 hcare
  linarith

/-- **R97_06 (Benign Post-Sprint Cooling-Tail Late-Persistence Zero Hysteresis (`B8`) — Layer C).**
    A healthy community whose post-shock cooling tail still carries elevated overhead in the first
    recovery window (`e_early ≥ e_base`) but unwinds cleanly to baseline in the second half (`e_late ≤ e_base`)
    registers exact `0` late-persistent hysteresis product, preventing false alarms on normal sprint cooldowns. -/
theorem r97_benign_cooling_tail_late_persistence_zero_hysteresis
    (e_base e_early e_late : ℝ)
    (hb : 0 < e_base) (hearly : e_base < e_early) (hlate : e_late ≤ e_base) :
    0 < max 0 (e_early / e_base - 1) ∧
    max 0 (e_early / e_base - 1) * max 0 (e_late / e_base - 1) = 0 := by
  have h1 : 1 < e_early / e_base := (one_lt_div hb).2 hearly
  have h2 : e_late / e_base ≤ 1 := (div_le_one hb).2 hlate
  refine ⟨lt_of_lt_of_le (by linarith) (le_max_right 0 _), ?_⟩
  have hz : max 0 (e_late / e_base - 1) = 0 := max_eq_left (by linarith)
  rw [hz, mul_zero]

end TheiaCommunities.CommunityVeilWave2PostCrisisLaws
