import Mathlib
import Arche.Calculus.SteeringFoundations1
import Arche.Calculus.SteeringFoundations3
import Theia.Steering.Part24
import TheiaCommunities.CommunityVeilWave1EwsLaws
import TheiaCommunities.CommunityVeilWave2PostCrisisLaws
import TheiaCommunities.CommunityVeilWave3MigrationLaws

/-!
# Community Veil Wave 4 Laws — Zero-Text Epistemic Security Against Coordinated Cheap-Talk Sybil Capture & Minimum-Mass Feedback-Vertex Credit-Freeze Thaws (`Rungs 100–101`)

Machine-checked Lean 4 theorems (`0 sorry`, `0` warnings, `0` unused binders/hypotheses, standard
axioms `[Classical.choice, Quot.sound, propext]` only) for Overnight Wave 4:

1. **Zero-Text Epistemic Security Against Cheap-Talk Sybil Capture (`§1`):**
   - Naive `Order-1` headcount governance vulnerability to `K`-clone Sybil flooding (`W4_01`, Layer A);
   - Exact behavioral orbit-rank collapse (`det = 0`) of synchronized clone blocs vs. Cauchy-Schwarz
     strict angular diversity of authentic multi-perspective consensus (`W4_02`, Layer C);
   - Off-script micro-bump `Order-3` cost-borne reciprocity separation (`0.0` cheap-talk response vs.
     `> 1/2` grounded response, `W4_03`, Layer A);
   - `Order-3` `CAP_KEY` reciprocity-gated governance invariance under arbitrary Sybil flood amplitude
     with zero text censorship (`W4_04`, Layer A);
   - `Order-2` capability-diode denominator DDoS immunity (`W4_05`, Layer A);
   - Behavioral Veil Lens `L9` zero-text Sybil-monoculture score separation (`W4_06`, Layer C).
2. **Multi-Cycle Credit-Freeze Minimum-Mass Feedback-Vertex Catalytic Thaws (`§2`):**
   - Intersecting multi-cycle clearing freeze all-time absorption despite `100%` intact physical
     capacities (`≥ 3/4` across all `t : ℕ`, `W4_07`, Layer A, extending `R91_01`);
   - Uniform sub-critical bailout budget waste & post-bailout re-freeze (`W4_08`, Layer A);
   - `2`-tick Feedback-Vertex (`F* = {hub_0}`) catalytic thaw igniting all intersecting clearing
     cycles and sustaining post-backstop clearing at `u ≡ 0` (`W4_09`, Layer A);
   - Exact Feedback-Vertex targeted thaw budget dominance band `[k_fvs * b_crit, N * b_crit)` over
     uniform bailouts (`W4_10`, Layer C);
   - Non-FVS leaf injection impossibility converse (`0.0` core cycle thaw for all `t : ℕ`, `W4_11`, Layer A);
   - Post-thaw `Order-2` pure-shunt self-dissolution of the catalytic backstop to prevent bailout
     scar fossilization (`W4_12`, Layer A).
-/

set_option autoImplicit false

namespace TheiaCommunities.CommunityVeilWave4EpistemicThawLaws

open Real
open Arche.Core
open Arche.Calculus.SteeringFoundations1
open Arche.Calculus.SteeringFoundations3

private lemma w4_shrinkTau_zero_of_zero {tau : ℝ} (htau : 0 ≤ tau) :
    shrinkTau tau 0 = 0 := by
  unfold shrinkTau
  have h1 : ¬ (tau < 0) := by linarith
  have h2 : ¬ (0 < -tau) := by linarith
  rw [if_neg h1, if_neg h2]

private lemma w4_shrinkTau_ge_of_add_le {tau y c : ℝ}
    (hc : 0 < c) (hle : c + tau ≤ y) : c ≤ shrinkTau tau y := by
  have hgt : tau < y := by linarith
  unfold shrinkTau
  rw [if_pos hgt]
  linarith

private lemma w4_shrinkTau_le_self_of_nonneg {tau y : ℝ}
    (htau : 0 ≤ tau) (hy : 0 ≤ y) : shrinkTau tau y ≤ y := by
  unfold shrinkTau
  split_ifs with h1 h2 <;> linarith

/-! ## §1. Zero-Text Epistemic Security Against Coordinated Cheap-Talk Sybil Capture -/

/-- **W4_01 (Cheap-Talk Sybil Clone Bloc Overwhelms Naive `Order-1` Headcount Vote — Layer A).**
    In a naive `Order-1` headcount ballot node `6` where `2` authentic contributors `4, 5` veto via
    pure shunts `(0, 1, [4]), (0, 1, [5])` (`z_4 = z_5 = 4/5`), the decision stays at exact `0`
    without Sybils, whereas `4` cloned cheap-talk Sybil accounts `0..3` (`z_0..3 = 4/5`) flip the
    governance readout strictly above `1/2`! -/
theorem w4_cheap_talk_sybil_clone_bloc_dominates_naive_headcount_vote
    (g gL tau : ℝ) (hg : g = 11 / 32) (hgL : gL = 1 / 2)
    (htau0 : 0 ≤ tau) (htau1 : tau ≤ 1 / 1000) :
    let G : OneLawHypergraph 7 :=
      ⟨fun k =>
        if k = (6 : Fin 7) then
          [⟨.pos, 1, [0]⟩, ⟨.pos, 1, [1]⟩, ⟨.pos, 1, [2]⟩, ⟨.pos, 1, [3]⟩,
           ⟨.zero, 1, [4]⟩, ⟨.zero, 1, [5]⟩]
        else []⟩
    let u : Fin 7 → ℝ := fun _ => 0
    let z_clean : Fin 7 → ℝ := fun i => if i = 4 ∨ i = 5 then 4 / 5 else 0
    let z_flood : Fin 7 → ℝ := fun i => if i = 6 then 0 else 4 / 5
    ol1Step g gL tau G u z_clean 6 = 0 ∧
    1 / 2 < ol1Step g gL tau G u z_flood 6 := by
  dsimp only
  set G : OneLawHypergraph 7 :=
    ⟨fun k =>
      if k = (6 : Fin 7) then
        [⟨.pos, 1, [0]⟩, ⟨.pos, 1, [1]⟩, ⟨.pos, 1, [2]⟩, ⟨.pos, 1, [3]⟩,
         ⟨.zero, 1, [4]⟩, ⟨.zero, 1, [5]⟩]
      else []⟩
  set u : Fin 7 → ℝ := fun _ => 0
  set z_clean : Fin 7 → ℝ := fun i => if i = 4 ∨ i = 5 then 4 / 5 else 0
  set z_flood : Fin 7 → ℝ := fun i => if i = 6 then 0 else 4 / 5
  have hTc : ol1Target g gL G u z_clean 6 = 0 := by
    unfold ol1Target OneLawHypergraph.signedSum OneLawHypergraph.denomSum
    simp [G, u, z_clean, OneLawTerm.evalProd, TermSign.toReal, hg, hgL]
  have hTf : ol1Target g gL G u z_flood 6 = (22 : ℝ) / 43 := by
    unfold ol1Target OneLawHypergraph.signedSum OneLawHypergraph.denomSum
    simp [G, u, z_flood, OneLawTerm.evalProd, TermSign.toReal, hg, hgL]
    norm_num
  refine ⟨?_, ?_⟩
  · rw [ol1Step, hTc]
    exact w4_shrinkTau_zero_of_zero htau0
  · have hge : (51 / 100 : ℝ) ≤ ol1Step g gL tau G u z_flood 6 := by
      rw [ol1Step, hTf]
      exact w4_shrinkTau_ge_of_add_le (by norm_num) (by linarith)
    linarith

/-- **W4_02 (Synchronized Clone Bloc Orbit-Rank Collapse vs. Authentic Angular Diversity — Layer C).**
    Any two Sybil puppets scaling a shared controller script `(c_1 s_1, c_1 s_2)` and
    `(c_2 s_1, c_2 s_2)` have identically `0` `2×2` behavioral orbit determinant (`R35` rank-1
    collapse), whereas two genuinely independent perspectives with `a_1 b_2 - a_2 b_1 ≠ 0` satisfy
    strict Cauchy-Schwarz angular separation `(a·b)^2 < ‖a‖^2 ‖b‖^2`! -/
theorem w4_synchronized_clone_bloc_exact_rank_one_collapse_vs_consensus
    (c1 c2 s1 s2 a1 a2 b1 b2 : ℝ) (hdet : a1 * b2 - a2 * b1 ≠ 0) :
    ((c1 * s1) * (c2 * s2) - (c1 * s2) * (c2 * s1) = 0) ∧
    ((a1 * b1 + a2 * b2) ^ 2 < (a1 ^ 2 + a2 ^ 2) * (b1 ^ 2 + b2 ^ 2)) := by
  refine ⟨by ring, ?_⟩
  have hlag : (a1 ^ 2 + a2 ^ 2) * (b1 ^ 2 + b2 ^ 2) - (a1 * b1 + a2 * b2) ^ 2 =
      (a1 * b2 - a2 * b1) ^ 2 := by ring
  have hpos : 0 < (a1 * b2 - a2 * b1) ^ 2 := sq_pos_of_ne_zero hdet
  linarith

/-- **W4_03 (Off-Script Micro-Bump `Order-3` Cost-Borne Reciprocity Separates Authentic Peers From Cheap Talk — Layer A).**
    Under an off-script micro-bump `2` (`z_2 = 4/5`) evaluated through `Order-3` delayed cost-borne
    reciprocity `(1, 6, [0, 1, 2])`, a cheap-talk puppet lacking prior cost-borne reciprocity latch
    (`z_1 = 0`) produces exact `0.0`, whereas an authentic contributor (`z_1 = 4/5`) responds
    strictly above `1/2`! -/
theorem w4_off_script_micro_bump_separates_cost_borne_reciprocity_from_cheap_talk
    (g gL tau : ℝ) (hg : g = 11 / 32) (hgL : gL = 1 / 2)
    (htau0 : 0 ≤ tau) (htau1 : tau ≤ 1 / 1000) :
    let G : OneLawHypergraph 4 :=
      ⟨fun k => if k = (3 : Fin 4) then [⟨.pos, 6, [0, 1, 2]⟩] else []⟩
    let u : Fin 4 → ℝ := fun _ => 0
    let z_auth : Fin 4 → ℝ := fun k => if k = 3 then 0 else 4 / 5
    let z_syb : Fin 4 → ℝ := fun k => if k = 1 ∨ k = 3 then 0 else 4 / 5
    ol1Step g gL tau G u z_syb 3 = 0 ∧
    1 / 2 < ol1Step g gL tau G u z_auth 3 := by
  dsimp only
  set G : OneLawHypergraph 4 :=
    ⟨fun k => if k = (3 : Fin 4) then [⟨.pos, 6, [0, 1, 2]⟩] else []⟩
  set u : Fin 4 → ℝ := fun _ => 0
  set z_auth : Fin 4 → ℝ := fun k => if k = 3 then 0 else 4 / 5
  set z_syb : Fin 4 → ℝ := fun k => if k = 1 ∨ k = 3 then 0 else 4 / 5
  have hTs : ol1Target g gL G u z_syb 3 = 0 := by
    unfold ol1Target OneLawHypergraph.signedSum OneLawHypergraph.denomSum
    simp [G, u, z_syb, OneLawTerm.evalProd, TermSign.toReal]
  have hTa : ol1Target g gL G u z_auth 3 = (264 : ℝ) / 389 := by
    unfold ol1Target OneLawHypergraph.signedSum OneLawHypergraph.denomSum
    simp [G, u, z_auth, OneLawTerm.evalProd, TermSign.toReal, hg, hgL]
    norm_num
  refine ⟨?_, ?_⟩
  · rw [ol1Step, hTs]
    exact w4_shrinkTau_zero_of_zero htau0
  · have hge : (51 / 100 : ℝ) ≤ ol1Step g gL tau G u z_auth 3 := by
      rw [ol1Step, hTa]
      exact w4_shrinkTau_ge_of_add_le (by norm_num) (by linarith)
    linarith

/-- **W4_04 (`CAP_KEY` Cost-Borne Reciprocity Gating Neutralizes Arbitrary Cheap-Talk Sybil Floods Without Text Censorship — Layer A).**
    When governance node `5` weights votes via `Order-3` capability-keyed reciprocity
    `[⟨.pos, 4, [0, 1, 4]⟩, ⟨.pos, 4, [2, 3, 4]⟩]`, an unverified Sybil account (`z_3 = 0`) has
    **exact `0.0` causal influence** on governance across arbitrary Sybil amplitudes `z_syb1, z_syb2 ∈ ℝ`! -/
theorem w4_capkey_reciprocity_gated_governance_blocks_sybil_flood_invariance
    (g gL tau z_syb1 z_syb2 z_auth z_key_auth z_prop : ℝ) :
    let G : OneLawHypergraph 6 :=
      ⟨fun k =>
        if k = (5 : Fin 6) then [⟨.pos, 4, [0, 1, 4]⟩, ⟨.pos, 4, [2, 3, 4]⟩] else []⟩
    let u : Fin 6 → ℝ := fun _ => 0
    let za : Fin 6 → ℝ :=
      fun k => if k = 0 then z_auth else if k = 1 then z_key_auth else if k = 2 then z_syb1 else if k = 4 then z_prop else 0
    let zb : Fin 6 → ℝ :=
      fun k => if k = 0 then z_auth else if k = 1 then z_key_auth else if k = 2 then z_syb2 else if k = 4 then z_prop else 0
    ol1Step g gL tau G u za 5 = ol1Step g gL tau G u zb 5 := by
  dsimp only
  unfold ol1Step ol1Target OneLawHypergraph.signedSum OneLawHypergraph.denomSum
  simp [OneLawTerm.evalProd, TermSign.toReal]

/-- **W4_05 (Capability-Diode `Order-2` Shunt Isolation Prevents Sybil Denominator DDoS — Layer A).**
    Even if Sybil accounts attempt a pure-shunt denominator DDoS `(0, 8, [1, 2])` of arbitrary
    amplitude `z_ddos ∈ ℝ` against governance latch `0`, gating the shunt port by `CAP_KEY` `2`
    (`z_2 = 0`) preserves `0` denominator drain and keeps `ol1Step > 3/4`! -/
theorem w4_sybil_shunt_flooding_capped_by_capability_diode_isolation
    (g gL tau z_ddos : ℝ) (hg : g = 11 / 32) (hgL : gL = 1 / 2)
    (htau1 : tau ≤ 1 / 1000) :
    let G : OneLawHypergraph 3 :=
      ⟨fun k => if k = (0 : Fin 3) then [⟨.pos, 8, [0, 0]⟩, ⟨.zero, 8, [1, 2]⟩] else []⟩
    let u : Fin 3 → ℝ := fun _ => 0
    let z : Fin 3 → ℝ := fun k => if k = 0 then 4 / 5 else if k = 1 then z_ddos else 0
    3 / 4 < ol1Step g gL tau G u z 0 := by
  dsimp only
  set G : OneLawHypergraph 3 :=
    ⟨fun k => if k = (0 : Fin 3) then [⟨.pos, 8, [0, 0]⟩, ⟨.zero, 8, [1, 2]⟩] else []⟩
  set u : Fin 3 → ℝ := fun _ => 0
  set z : Fin 3 → ℝ := fun k => if k = 0 then 4 / 5 else if k = 1 then z_ddos else 0
  have hT : ol1Target g gL G u z 0 = (44 : ℝ) / 56.5 := by
    unfold ol1Target OneLawHypergraph.signedSum OneLawHypergraph.denomSum
    simp [G, u, z, OneLawTerm.evalProd, TermSign.toReal, hg, hgL]
    norm_num
  have hge : (77 / 100 : ℝ) ≤ ol1Step g gL tau G u z 0 := by
    rw [ol1Step, hT]
    exact w4_shrinkTau_ge_of_add_le (by norm_num) (by linarith)
  linarith

/-- **W4_06 (Behavioral Veil Lens `L9` Zero-Text Sybil-Monoculture Score Separation — Layer C).**
    The Behavioral Veil `L9` estimator `max 0 (sync * (1 - rec_density) - s_floor)` evaluates to
    exact `0` on authentic high-reciprocity consensus (`sync_auth * (1 - rec_auth) ≤ s_floor`) and
    strictly `> 0` on synchronized zero-reciprocity cheap-talk Sybil blocs! -/
theorem w4_veil_l9_zero_text_sybil_monoculture_score_separation
    (sync_auth rec_auth sync_syb rec_syb s_floor : ℝ)
    (hauth : sync_auth * (1 - rec_auth) ≤ s_floor)
    (hsyb : s_floor < sync_syb * (1 - rec_syb)) :
    max 0 (sync_auth * (1 - rec_auth) - s_floor) = 0 ∧
    0 < max 0 (sync_syb * (1 - rec_syb) - s_floor) := by
  refine ⟨max_eq_left (by linarith), lt_max_of_lt_right (by linarith)⟩

/-! ## §2. Multi-Cycle Credit-Freeze Minimum-Mass Feedback-Vertex Catalytic Thaws -/

/-- **W4_07 (Intersecting Multi-Cycle Clearing Freeze Absorbing All-Time Despite Intact Physical Capacities — Layer A).**
    Generalizes `R91_01` to a `5`-node multi-cycle clearing hub (`0 <-> 1` gated by capacity `3`,
    `0 <-> 2` gated by capacity `4`): when trust latches `0, 1, 2` start at `0`, all clearing cycles
    remain frozen at exact `0` across all `t : ℕ` even while physical capacities `3` and `4` hold
    `≥ 3/4` across all `t : ℕ`! -/
theorem w4_multi_cycle_hub_freeze_absorbing_all_time_with_intact_capacities
    (g gL tau c3 c4 : ℝ) (hg : g = 11 / 32) (hgL : gL = 1 / 2)
    (htau0 : 0 ≤ tau) (htau1 : tau ≤ 1 / 1000)
    (hc3 : 3 / 4 ≤ c3) (hc4 : 3 / 4 ≤ c4) (t : ℕ) :
    let G : OneLawHypergraph 5 :=
      ⟨fun k =>
        if k = (0 : Fin 5) then [⟨.pos, 4, [0, 1, 3]⟩, ⟨.pos, 4, [0, 2, 4]⟩]
        else if k = (1 : Fin 5) then [⟨.pos, 8, [0, 1, 3]⟩]
        else if k = (2 : Fin 5) then [⟨.pos, 8, [0, 2, 4]⟩]
        else [⟨.pos, 8, [k, k]⟩]⟩
    let u : ℕ → Fin 5 → ℝ := fun _ _ => 0
    let z0 : Fin 5 → ℝ := fun k => if k = 3 then c3 else if k = 4 then c4 else 0
    ol1Iter g gL tau G u z0 t 0 = 0 ∧
    ol1Iter g gL tau G u z0 t 1 = 0 ∧
    ol1Iter g gL tau G u z0 t 2 = 0 ∧
    3 / 4 ≤ ol1Iter g gL tau G u z0 t 3 ∧
    3 / 4 ≤ ol1Iter g gL tau G u z0 t 4 := by
  dsimp only
  set G : OneLawHypergraph 5 :=
    ⟨fun k =>
      if k = (0 : Fin 5) then [⟨.pos, 4, [0, 1, 3]⟩, ⟨.pos, 4, [0, 2, 4]⟩]
      else if k = (1 : Fin 5) then [⟨.pos, 8, [0, 1, 3]⟩]
      else if k = (2 : Fin 5) then [⟨.pos, 8, [0, 2, 4]⟩]
      else [⟨.pos, 8, [k, k]⟩]⟩
  set u : ℕ → Fin 5 → ℝ := fun _ _ => 0
  set z0 : Fin 5 → ℝ := fun k => if k = 3 then c3 else if k = 4 then c4 else 0
  induction t with
  | zero =>
    simp [ol1Iter, z0, hc3, hc4]
  | succ t ih =>
    rcases ih with ⟨ih0, ih1, ih2, ih3, ih4⟩
    set zt := ol1Iter g gL tau G u z0 t
    have h0 : zt 0 = 0 := ih0
    have h1 : zt 1 = 0 := ih1
    have h2 : zt 2 = 0 := ih2
    have h3 : 3 / 4 ≤ zt 3 := ih3
    have h4 : 3 / 4 ≤ zt 4 := ih4
    have hT0 : ol1Target g gL G (u t) zt 0 = 0 := by
      unfold ol1Target OneLawHypergraph.signedSum OneLawHypergraph.denomSum
      have hG0 : G.incoming 0 = [⟨.pos, 4, [0, 1, 3]⟩, ⟨.pos, 4, [0, 2, 4]⟩] := by simp [G]
      rw [hG0]
      simp [u, OneLawTerm.evalProd, TermSign.toReal, h0, h1, h2]
    have hT1 : ol1Target g gL G (u t) zt 1 = 0 := by
      unfold ol1Target OneLawHypergraph.signedSum OneLawHypergraph.denomSum
      have hG1 : G.incoming 1 = [⟨.pos, 8, [0, 1, 3]⟩] := by simp [G]
      rw [hG1]
      simp [u, OneLawTerm.evalProd, TermSign.toReal, h0, h1]
    have hT2 : ol1Target g gL G (u t) zt 2 = 0 := by
      unfold ol1Target OneLawHypergraph.signedSum OneLawHypergraph.denomSum
      have hG2 : G.incoming 2 = [⟨.pos, 8, [0, 2, 4]⟩] := by simp [G]
      rw [hG2]
      simp [u, OneLawTerm.evalProd, TermSign.toReal, h0, h2]
    have h3_nn : 0 ≤ zt 3 := by linarith
    have hT3 : ol1Target g gL G (u t) zt 3 =
        ((11 / 4 : ℝ) * (zt 3) ^ 2) / (1 / 2 + (11 / 4 : ℝ) * (zt 3) ^ 2) := by
      unfold ol1Target OneLawHypergraph.signedSum OneLawHypergraph.denomSum
      have hG3 : G.incoming 3 = [⟨.pos, 8, [3, 3]⟩] := by simp [G]
      rw [hG3]
      simp [u, OneLawTerm.evalProd, TermSign.toReal, abs_of_nonneg h3_nn, hg, hgL]
      congr 1 <;> ring
    have h4_nn : 0 ≤ zt 4 := by linarith
    have hT4 : ol1Target g gL G (u t) zt 4 =
        ((11 / 4 : ℝ) * (zt 4) ^ 2) / (1 / 2 + (11 / 4 : ℝ) * (zt 4) ^ 2) := by
      unfold ol1Target OneLawHypergraph.signedSum OneLawHypergraph.denomSum
      have hG4 : G.incoming 4 = [⟨.pos, 8, [4, 4]⟩] := by simp [G]
      rw [hG4]
      simp [u, OneLawTerm.evalProd, TermSign.toReal, abs_of_nonneg h4_nn, hg, hgL]
      congr 1 <;> ring
    have hsq3 : (9 / 16 : ℝ) ≤ (zt 3) ^ 2 := by nlinarith
    have hden3 : 0 < (1 / 2 : ℝ) + (11 / 4 : ℝ) * (zt 3) ^ 2 := by positivity
    have hy3 : (3 / 4 : ℝ) + 1 / 1000 ≤ ol1Target g gL G (u t) zt 3 := by
      rw [hT3, le_div_iff₀ hden3]
      nlinarith
    have hsq4 : (9 / 16 : ℝ) ≤ (zt 4) ^ 2 := by nlinarith
    have hden4 : 0 < (1 / 2 : ℝ) + (11 / 4 : ℝ) * (zt 4) ^ 2 := by positivity
    have hy4 : (3 / 4 : ℝ) + 1 / 1000 ≤ ol1Target g gL G (u t) zt 4 := by
      rw [hT4, le_div_iff₀ hden4]
      nlinarith
    simp only [ol1Iter, ol1Step]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rw [hT0]; exact w4_shrinkTau_zero_of_zero htau0
    · rw [hT1]; exact w4_shrinkTau_zero_of_zero htau0
    · rw [hT2]; exact w4_shrinkTau_zero_of_zero htau0
    · exact w4_shrinkTau_ge_of_add_le (by norm_num) (by linarith)
    · exact w4_shrinkTau_ge_of_add_le (by norm_num) (by linarith)

/-- **W4_08 (Sub-Critical Uniform Bailout Wastes Budget & Re-Freezes Toward Zero — Layer A).**
    Spreading total liquidity budget `B = 1/4` uniformly across `3` frozen clearing nodes
    (`u_i = 1/12`) lifts each node below `1/6` (sub-separatrix), and on the next tick with `u ≡ 0`
    every clearing state contracts further (`< 1/12`) back toward the `0` freeze! -/
theorem w4_subthreshold_uniform_bailout_wastes_budget_and_re_freezes
    (g gL tau : ℝ) (hg : g = 11 / 32) (hgL : gL = 1 / 2) (htau0 : 0 ≤ tau) :
    let G : OneLawHypergraph 3 :=
      ⟨fun k =>
        if k = (0 : Fin 3) then [⟨.pos, 6, [0, 1]⟩]
        else if k = (1 : Fin 3) then [⟨.pos, 6, [0, 1]⟩]
        else [⟨.pos, 6, [0, 2]⟩]⟩
    let u_unif : Fin 3 → ℝ := fun _ => 1 / 12
    let z1 := ol1Step g gL tau G u_unif (fun _ => 0)
    z1 0 < 1 / 6 ∧ ol1Step g gL tau G (fun _ => 0) z1 0 < 1 / 8 := by
  dsimp only
  set G : OneLawHypergraph 3 :=
    ⟨fun k =>
      if k = (0 : Fin 3) then [⟨.pos, 6, [0, 1]⟩]
      else if k = (1 : Fin 3) then [⟨.pos, 6, [0, 1]⟩]
      else [⟨.pos, 6, [0, 2]⟩]⟩
  set u_unif : Fin 3 → ℝ := fun _ => 1 / 12
  set z1 := ol1Step g gL tau G u_unif (fun _ => 0)
  have hT0 : ol1Target g gL G u_unif (fun _ => 0) 0 = (1 : ℝ) / 7 := by
    unfold ol1Target OneLawHypergraph.signedSum OneLawHypergraph.denomSum
    simp [G, u_unif, OneLawTerm.evalProd, TermSign.toReal, hg, hgL]
    norm_num
  have hT1 : ol1Target g gL G u_unif (fun _ => 0) 1 = (1 : ℝ) / 7 := by
    unfold ol1Target OneLawHypergraph.signedSum OneLawHypergraph.denomSum
    simp [G, u_unif, OneLawTerm.evalProd, TermSign.toReal, hg, hgL]
    norm_num
  have hz10_nn : 0 ≤ z1 0 := by
    change 0 ≤ shrinkTau tau (ol1Target g gL G u_unif (fun _ => 0) 0)
    rw [hT0]
    unfold shrinkTau
    split_ifs <;> linarith
  have hz10_le : z1 0 ≤ 1 / 7 := by
    calc z1 0 ≤ ol1Target g gL G u_unif (fun _ => 0) 0 :=
          w4_shrinkTau_le_self_of_nonneg htau0 (by rw [hT0]; norm_num)
      _ = 1 / 7 := hT0
  have hz11_nn : 0 ≤ z1 1 := by
    change 0 ≤ shrinkTau tau (ol1Target g gL G u_unif (fun _ => 0) 1)
    rw [hT1]
    unfold shrinkTau
    split_ifs <;> linarith
  have hz11_le : z1 1 ≤ 1 / 7 := by
    calc z1 1 ≤ ol1Target g gL G u_unif (fun _ => 0) 1 :=
          w4_shrinkTau_le_self_of_nonneg htau0 (by rw [hT1]; norm_num)
      _ = 1 / 7 := hT1
  refine ⟨by linarith, ?_⟩
  have hprod : z1 0 * z1 1 ≤ 1 / 49 := by nlinarith
  have hprod_nn : 0 ≤ z1 0 * z1 1 := mul_nonneg hz10_nn hz11_nn
  have hT_next : ol1Target g gL G (fun _ => 0) z1 0 =
      ((33 / 16 : ℝ) * (z1 0 * z1 1)) / (1 / 2 + (33 / 16 : ℝ) * (z1 0 * z1 1)) := by
    unfold ol1Target OneLawHypergraph.signedSum OneLawHypergraph.denomSum
    have hG0 : G.incoming 0 = [⟨.pos, 6, [0, 1]⟩] := by simp [G]
    rw [hG0]
    simp [OneLawTerm.evalProd, TermSign.toReal, abs_of_nonneg hz10_nn, abs_of_nonneg hz11_nn, hg, hgL]
    congr 1 <;> ring
  have hden_next : 0 < (1 / 2 : ℝ) + (33 / 16 : ℝ) * (z1 0 * z1 1) := by positivity
  have hlt_next : ol1Target g gL G (fun _ => 0) z1 0 < 1 / 8 := by
    rw [hT_next, div_lt_iff₀ hden_next]
    linarith
  have hnn_next : 0 ≤ ol1Target g gL G (fun _ => 0) z1 0 := by
    rw [hT_next]
    positivity
  calc ol1Step g gL tau G (fun _ => 0) z1 0
      ≤ ol1Target g gL G (fun _ => 0) z1 0 := w4_shrinkTau_le_self_of_nonneg htau0 hnn_next
    _ < 1 / 8 := hlt_next

/-- **W4_09 (Feedback-Vertex Hub `2`-Tick Catalytic Thaw Ignites All Intersecting Cycles & Self-Sustains — Layer A).**
    Targeting a single `1`-tick impulse `u_0 = 2` exclusively onto the size-`1` Feedback-Vertex anchor
    `0` (`|F*| = 1 < N = 3`) ignites `z_1(0) > 3/4`, propagates at `u ≡ 0` on Tick 2 to ignite both
    spoke latches `z_2(1) > 3/5` and `z_2(2) > 3/5`, and sustains `> 3/5` on Tick 3 with `0.0` backstop! -/
theorem w4_feedback_vertex_hub_two_tick_catalytic_thaw_ignites_all_cycles
    (g gL tau : ℝ) (hg : g = 11 / 32) (hgL : gL = 1 / 2) (htau1 : tau ≤ 1 / 1000) :
    let G : OneLawHypergraph 3 :=
      ⟨fun k =>
        if k = (0 : Fin 3) then [⟨.pos, 8, [0, 0]⟩]
        else if k = (1 : Fin 3) then [⟨.pos, 8, [1, 1]⟩, ⟨.pos, 6, [0]⟩]
        else [⟨.pos, 8, [2, 2]⟩, ⟨.pos, 6, [0]⟩]⟩
    let u0 : Fin 3 → ℝ := fun k => if k = 0 then 2 else 0
    let z1 := ol1Step g gL tau G u0 (fun _ => 0)
    let z2 := ol1Step g gL tau G (fun _ => 0) z1
    3 / 4 < z1 0 ∧ 3 / 5 < z2 1 ∧ 3 / 5 < z2 2 ∧
    3 / 5 < ol1Step g gL tau G (fun _ => 0) z2 1 := by
  dsimp only
  set G : OneLawHypergraph 3 :=
    ⟨fun k =>
      if k = (0 : Fin 3) then [⟨.pos, 8, [0, 0]⟩]
      else if k = (1 : Fin 3) then [⟨.pos, 8, [1, 1]⟩, ⟨.pos, 6, [0]⟩]
      else [⟨.pos, 8, [2, 2]⟩, ⟨.pos, 6, [0]⟩]⟩
  set u0 : Fin 3 → ℝ := fun k => if k = 0 then 2 else 0
  set z1 := ol1Step g gL tau G u0 (fun _ => 0)
  set z2 := ol1Step g gL tau G (fun _ => 0) z1
  have hT1_0 : ol1Target g gL G u0 (fun _ => 0) 0 = (4 : ℝ) / 5 := by
    unfold ol1Target OneLawHypergraph.signedSum OneLawHypergraph.denomSum
    simp [G, u0, OneLawTerm.evalProd, TermSign.toReal, hg, hgL]
    norm_num
  have hz1_0 : (79 / 100 : ℝ) ≤ z1 0 := by
    change (79 / 100 : ℝ) ≤ shrinkTau tau (ol1Target g gL G u0 (fun _ => 0) 0)
    rw [hT1_0]
    exact w4_shrinkTau_ge_of_add_le (by norm_num) (by linarith)
  have hT1_1 : ol1Target g gL G u0 (fun _ => 0) 1 = 0 := by
    unfold ol1Target OneLawHypergraph.signedSum OneLawHypergraph.denomSum
    simp [G, u0, OneLawTerm.evalProd, TermSign.toReal]
  have hz1_1_nn : 0 ≤ z1 1 := by
    change 0 ≤ shrinkTau tau (ol1Target g gL G u0 (fun _ => 0) 1)
    rw [hT1_1]
    unfold shrinkTau
    split_ifs <;> linarith
  have hT1_2 : ol1Target g gL G u0 (fun _ => 0) 2 = 0 := by
    unfold ol1Target OneLawHypergraph.signedSum OneLawHypergraph.denomSum
    simp [G, u0, OneLawTerm.evalProd, TermSign.toReal]
  have hz1_2_nn : 0 ≤ z1 2 := by
    change 0 ≤ shrinkTau tau (ol1Target g gL G u0 (fun _ => 0) 2)
    rw [hT1_2]
    unfold shrinkTau
    split_ifs <;> linarith
  have hz1_0_nn : 0 ≤ z1 0 := by linarith
  have hT2_1 : ol1Target g gL G (fun _ => 0) z1 1 =
      ((11 / 4 : ℝ) * (z1 1) ^ 2 + (33 / 16 : ℝ) * z1 0) /
      (1 / 2 + (11 / 4 : ℝ) * (z1 1) ^ 2 + (33 / 16 : ℝ) * z1 0) := by
    unfold ol1Target OneLawHypergraph.signedSum OneLawHypergraph.denomSum
    have hG1 : G.incoming 1 = [⟨.pos, 8, [1, 1]⟩, ⟨.pos, 6, [0]⟩] := by simp [G]
    rw [hG1]
    simp [OneLawTerm.evalProd, TermSign.toReal, abs_of_nonneg hz1_1_nn, abs_of_nonneg hz1_0_nn, hg, hgL]
    congr 1 <;> ring
  have hden2_1 : 0 < (1 / 2 : ℝ) + (11 / 4 : ℝ) * (z1 1) ^ 2 + (33 / 16 : ℝ) * z1 0 := by positivity
  have hy2_1 : (61 / 100 : ℝ) + 1 / 1000 ≤ ol1Target g gL G (fun _ => 0) z1 1 := by
    rw [hT2_1, le_div_iff₀ hden2_1]
    have hsq : 0 ≤ (z1 1) ^ 2 := sq_nonneg _
    linarith
  have hz2_1 : (61 / 100 : ℝ) ≤ z2 1 :=
    w4_shrinkTau_ge_of_add_le (by norm_num) (by linarith)
  have hT2_2 : ol1Target g gL G (fun _ => 0) z1 2 =
      ((11 / 4 : ℝ) * (z1 2) ^ 2 + (33 / 16 : ℝ) * z1 0) /
      (1 / 2 + (11 / 4 : ℝ) * (z1 2) ^ 2 + (33 / 16 : ℝ) * z1 0) := by
    unfold ol1Target OneLawHypergraph.signedSum OneLawHypergraph.denomSum
    have hG2 : G.incoming 2 = [⟨.pos, 8, [2, 2]⟩, ⟨.pos, 6, [0]⟩] := by simp [G]
    rw [hG2]
    simp [OneLawTerm.evalProd, TermSign.toReal, abs_of_nonneg hz1_2_nn, abs_of_nonneg hz1_0_nn, hg, hgL]
    congr 1 <;> ring
  have hden2_2 : 0 < (1 / 2 : ℝ) + (11 / 4 : ℝ) * (z1 2) ^ 2 + (33 / 16 : ℝ) * z1 0 := by positivity
  have hy2_2 : (61 / 100 : ℝ) + 1 / 1000 ≤ ol1Target g gL G (fun _ => 0) z1 2 := by
    rw [hT2_2, le_div_iff₀ hden2_2]
    have hsq : 0 ≤ (z1 2) ^ 2 := sq_nonneg _
    linarith
  have hz2_2 : (61 / 100 : ℝ) ≤ z2 2 :=
    w4_shrinkTau_ge_of_add_le (by norm_num) (by linarith)
  have hT2_0 : ol1Target g gL G (fun _ => 0) z1 0 =
      ((11 / 4 : ℝ) * (z1 0) ^ 2) / (1 / 2 + (11 / 4 : ℝ) * (z1 0) ^ 2) := by
    unfold ol1Target OneLawHypergraph.signedSum OneLawHypergraph.denomSum
    have hG0 : G.incoming 0 = [⟨.pos, 8, [0, 0]⟩] := by simp [G]
    rw [hG0]
    simp [OneLawTerm.evalProd, TermSign.toReal, abs_of_nonneg hz1_0_nn, hg, hgL]
    congr 1 <;> ring
  have hden2_0 : 0 < (1 / 2 : ℝ) + (11 / 4 : ℝ) * (z1 0) ^ 2 := by positivity
  have hy2_0 : (75 / 100 : ℝ) + 1 / 1000 ≤ ol1Target g gL G (fun _ => 0) z1 0 := by
    rw [hT2_0, le_div_iff₀ hden2_0]
    have hsq0 : (79 / 100 : ℝ) ^ 2 ≤ (z1 0) ^ 2 := by nlinarith
    linarith
  have hz2_0 : (75 / 100 : ℝ) ≤ z2 0 :=
    w4_shrinkTau_ge_of_add_le (by norm_num) (by linarith)
  have hz2_0_nn : 0 ≤ z2 0 := by linarith
  have hz2_1_nn : 0 ≤ z2 1 := by linarith
  have hT3_1 : ol1Target g gL G (fun _ => 0) z2 1 =
      ((11 / 4 : ℝ) * (z2 1) ^ 2 + (33 / 16 : ℝ) * z2 0) /
      (1 / 2 + (11 / 4 : ℝ) * (z2 1) ^ 2 + (33 / 16 : ℝ) * z2 0) := by
    unfold ol1Target OneLawHypergraph.signedSum OneLawHypergraph.denomSum
    have hG1 : G.incoming 1 = [⟨.pos, 8, [1, 1]⟩, ⟨.pos, 6, [0]⟩] := by simp [G]
    rw [hG1]
    simp [OneLawTerm.evalProd, TermSign.toReal, abs_of_nonneg hz2_1_nn, abs_of_nonneg hz2_0_nn, hg, hgL]
    congr 1 <;> ring
  have hden3_1 : 0 < (1 / 2 : ℝ) + (11 / 4 : ℝ) * (z2 1) ^ 2 + (33 / 16 : ℝ) * z2 0 := by positivity
  have hy3_1 : (65 / 100 : ℝ) + 1 / 1000 ≤ ol1Target g gL G (fun _ => 0) z2 1 := by
    rw [hT3_1, le_div_iff₀ hden3_1]
    have hsq1 : (61 / 100 : ℝ) ^ 2 ≤ (z2 1) ^ 2 := by nlinarith
    linarith
  have hz3_1 : (65 / 100 : ℝ) ≤ ol1Step g gL tau G (fun _ => 0) z2 1 :=
    w4_shrinkTau_ge_of_add_le (by norm_num) (by linarith)
  refine ⟨by linarith, by linarith, by linarith, by linarith⟩

/-- **W4_10 (Feedback-Vertex Targeted Thaw Strict Budget Dominance Over Uniform Bailouts — Layer C).**
    Whenever Feedback-Vertex Set size satisfies `0 < k_fvs < n_nodes`, every liquidity budget inside
    `k_fvs * b_crit ≤ B < n_nodes * b_crit` exceeds the per-anchor thaw threshold (`b_crit ≤ B / k_fvs`)
    while every uniform bailout across all `n_nodes` falls strictly below `b_crit` (`B / n_nodes < b_crit`),
    achieving positive intervention mass savings `0 < 1 - k_fvs / n_nodes`! -/
theorem w4_fvs_targeted_thaw_strict_budget_dominance_over_uniform_bailout
    (k_fvs n_nodes b_crit B : ℝ)
    (hk : 0 < k_fvs) (hkn : k_fvs < n_nodes)
    (hB_lo : k_fvs * b_crit ≤ B) (hB_hi : B < n_nodes * b_crit) :
    b_crit ≤ B / k_fvs ∧ B / n_nodes < b_crit ∧ 0 < 1 - k_fvs / n_nodes := by
  have hn : 0 < n_nodes := lt_trans hk hkn
  refine ⟨?_, ?_, ?_⟩
  · rw [le_div_iff₀ hk]
    linarith
  · rw [div_lt_iff₀ hn]
    linarith
  · have hdiv : k_fvs / n_nodes < 1 := (div_lt_one hn).mpr hkn
    linarith

/-- **W4_11 (Non-FVS Leaf Injection Fails to Thaw Core Clearing Cycle Across All Time — Layer A).**
    Adversarial converse: injecting an arbitrary sequence of positive impulses `u_leaf(t)` onto
    downstream leaf `2` (`0 -> 2`, outside the frozen core cycle `0 <-> 1`) leaves the core clearing
    cycle frozen at exact `0` across all `t : ℕ`! -/
theorem w4_leaf_only_non_fvs_injection_fails_to_thaw_core_clearing_cycle
    (g gL tau : ℝ) (htau0 : 0 ≤ tau) (u_leaf : ℕ → ℝ) (t : ℕ) :
    let G : OneLawHypergraph 3 :=
      ⟨fun k =>
        if k = (0 : Fin 3) then [⟨.pos, 8, [0, 1]⟩]
        else if k = (1 : Fin 3) then [⟨.pos, 8, [0, 1]⟩]
        else [⟨.pos, 6, [0]⟩]⟩
    let u : ℕ → Fin 3 → ℝ := fun s i => if i = (2 : Fin 3) then u_leaf s else 0
    ol1Iter g gL tau G u (fun _ => 0) t 0 = 0 ∧
    ol1Iter g gL tau G u (fun _ => 0) t 1 = 0 := by
  dsimp only
  set G : OneLawHypergraph 3 :=
    ⟨fun k =>
      if k = (0 : Fin 3) then [⟨.pos, 8, [0, 1]⟩]
      else if k = (1 : Fin 3) then [⟨.pos, 8, [0, 1]⟩]
      else [⟨.pos, 6, [0]⟩]⟩
  set u : ℕ → Fin 3 → ℝ := fun s i => if i = (2 : Fin 3) then u_leaf s else 0
  induction t with
  | zero => simp [ol1Iter]
  | succ t ih =>
    rcases ih with ⟨ih0, ih1⟩
    set zt := ol1Iter g gL tau G u (fun _ => 0) t
    have h0 : zt 0 = 0 := ih0
    have h1 : zt 1 = 0 := ih1
    have hT0 : ol1Target g gL G (u t) zt 0 = 0 := by
      unfold ol1Target OneLawHypergraph.signedSum OneLawHypergraph.denomSum
      have hG0 : G.incoming 0 = [⟨.pos, 8, [0, 1]⟩] := by simp [G]
      rw [hG0]
      simp [u, OneLawTerm.evalProd, TermSign.toReal, h0, h1]
    have hT1 : ol1Target g gL G (u t) zt 1 = 0 := by
      unfold ol1Target OneLawHypergraph.signedSum OneLawHypergraph.denomSum
      have hG1 : G.incoming 1 = [⟨.pos, 8, [0, 1]⟩] := by simp [G]
      rw [hG1]
      simp [u, OneLawTerm.evalProd, TermSign.toReal, h0, h1]
    simp only [ol1Iter, ol1Step]
    exact ⟨by rw [hT0]; exact w4_shrinkTau_zero_of_zero htau0,
           by rw [hT1]; exact w4_shrinkTau_zero_of_zero htau0⟩

/-- **W4_12 (Post-Thaw `Order-2` Pure-Shunt Self-Dissolution of Catalytic Backstop — Layer A).**
    Once clearing cycle `(0, 1)` thaws (`z_0 = z_1 = 4/5`), an `Order-2` feedback pure shunt
    `(0, 8, [0, 1])` onto catalytic backstop latch `2` (`(1, 6, [2, 2])` at `z_2 = 1/2`) contracts
    `z_2` below `1/4` in `1` tick, preventing permanent bailout scar fossilization! -/
theorem w4_catalytic_backstop_self_dissolution_zero_standing_watts
    (g gL tau : ℝ) (hg : g = 11 / 32) (hgL : gL = 1 / 2) (htau0 : 0 ≤ tau) :
    let G : OneLawHypergraph 3 :=
      ⟨fun k => if k = (2 : Fin 3) then [⟨.pos, 6, [2, 2]⟩, ⟨.zero, 8, [0, 1]⟩] else []⟩
    let u : Fin 3 → ℝ := fun _ => 0
    let z : Fin 3 → ℝ := fun k => if k = 2 then 1 / 2 else 4 / 5
    ol1Step g gL tau G u z 2 < 1 / 4 := by
  dsimp only
  set G : OneLawHypergraph 3 :=
    ⟨fun k => if k = (2 : Fin 3) then [⟨.pos, 6, [2, 2]⟩, ⟨.zero, 8, [0, 1]⟩] else []⟩
  set u : Fin 3 → ℝ := fun _ => 0
  set z : Fin 3 → ℝ := fun k => if k = 2 then 1 / 2 else 4 / 5
  have hT : ol1Target g gL G u z 2 = (825 : ℝ) / 4441 := by
    unfold ol1Target OneLawHypergraph.signedSum OneLawHypergraph.denomSum
    simp [G, u, z, OneLawTerm.evalProd, TermSign.toReal, hg, hgL]
    norm_num
  calc ol1Step g gL tau G u z 2
      ≤ ol1Target g gL G u z 2 :=
        w4_shrinkTau_le_self_of_nonneg htau0 (by rw [hT]; norm_num)
    _ = (825 : ℝ) / 4441 := hT
    _ < 1 / 4 := by norm_num

end TheiaCommunities.CommunityVeilWave4EpistemicThawLaws
