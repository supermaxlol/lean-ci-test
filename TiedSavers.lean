/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import Mathlib
import ManySaverReduce

/-!
# No borrowing with several most patient households: the path the shares take (Stage 993)

Under the no-borrowing limit, the stationary state of Stage 908 has only the most patient
households saving. The others save nothing. Stage 919 showed that when several households tie at
the top patience the split of capital among them is not pinned down, and Stage 930 showed that
there is then a continuum of resting ownership splits, one for each way the tied households
divide their saving. Neither stage says which split a path reaches.

This stage follows the share path when a set `P` of tied households all save the same fraction
`k > 0` and everyone else saves nothing (Stage 909's map with `κ_i = k` on `P`, `κ_i = 0` off
`P`). Write `θ = (1 + λγ)/(1 + γ)`, `f = (1 - λ)γ/n/(1 + γ)` (the floor),
`S* = θ + |P| f` and `e = S*/|P|`.

* `tie_mass`, `tie_step_out`, `tie_step_in`: one step. A household outside `P` holds exactly the
  floor `f` after one step. A household in `P` moves to `θ s_i / S_P + f`, where `S_P` is the
  share held by `P`.
* `tie_step_mass`: after one step `P` holds exactly `S*`, whatever it held before (if positive).
* `tie_path_pos`, `tie_path_mass`: so `P` holds `S*` at every date from date one on.
* `tie_exact`: for `i` in `P`, `x_{t+1,i} - e = (θ/S*)^t (x_{1,i} - e)`. The path is exactly
  geometric.
* `tie_converges`: with `γ > 0` and `λ < 1`, every household in `P` tends to the equal share `e`.
* `tie_out_floor`: every household outside `P` holds `f` at every date from date one.
* `tie_fixed_unique`: with `γ > 0` and `λ < 1` this is the only resting split with `S_P > 0`.
* `tie_continuum`: with `λ = 1` every split held only by `P` is a resting split. So the
  continuum of Stage 930 appears at `λ = 1` even with equal saving fractions.

So once the tied households save at the same rate, the model does say where ownership goes: to
an equal split among them, at the geometric rate `θ/S* < 1`, with everyone else at the floor.
The indeterminacy of Stage 930 comes from unequal saving fractions among the tied households,
which Stage 919 leaves open, or from `λ = 1`.

**Not claimed here.** That the tied households save at the same rate along a transition. The
saving fractions are taken as given, not derived from one price path. Unequal fractions among
the tied set.
-/

noncomputable section
open scoped BigOperators
open Finset Filter Topology

namespace TiedSavers
open VotedOwnership ConstrainedShares ManySaverReduce

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- Saving fraction `k` on the set `P`, zero elsewhere. -/
def tie (P : Finset I) (k : ℝ) : I → ℝ := fun i => if i ∈ P then k else 0

/-- The factor `(1 + λγ)/(1 + γ)`. -/
def th (γ lam : ℝ) : ℝ := (1 + lam * γ) / (1 + γ)

/-- The floor `(1 - λ)γ/n/(1 + γ)`. -/
def fl (I : Type*) [Fintype I] (γ lam : ℝ) : ℝ := cc I γ lam / (1 + γ)

/-- The share held by `P` after one step. -/
def Sstar (P : Finset I) (γ lam : ℝ) : ℝ := th γ lam + (P.card : ℝ) * fl I γ lam

/-- The equal share within `P`. -/
def eqs (P : Finset I) (γ lam : ℝ) : ℝ := Sstar P γ lam / (P.card : ℝ)

theorem tie_mass (P : Finset I) (k : ℝ) (s : I → ℝ) :
    ∑ j, tie P k j * s j = k * ∑ j ∈ P, s j := by
  calc ∑ j, tie P k j * s j = ∑ j ∈ P, tie P k j * s j :=
        (sum_subset (subset_univ P) (fun j _ hj => by simp [tie, hj])).symm
    _ = ∑ j ∈ P, k * s j := sum_congr rfl (fun j hj => by simp [tie, hj])
    _ = k * ∑ j ∈ P, s j := by rw [mul_sum]

theorem tie_step_out (P : Finset I) (γ lam k : ℝ) (s : I → ℝ) (i : I) (hi : i ∉ P) :
    stepK γ lam (tie P k) s i = fl I γ lam := by
  have h : tie P k i = 0 := by simp [tie, hi]
  rw [step_eq, h, zero_mul, zero_div, mul_zero, zero_add]
  rfl

theorem tie_step_in (P : Finset I) (γ lam k : ℝ) (s : I → ℝ) (hk : 0 < k)
    (i : I) (hi : i ∈ P) :
    stepK γ lam (tie P k) s i = th γ lam * (s i / ∑ j ∈ P, s j) + fl I γ lam := by
  have h : tie P k i = k := by simp [tie, hi]
  rw [step_eq, h, tie_mass, mul_div_mul_left _ _ hk.ne']
  unfold th fl
  ring

theorem tie_step_mass (P : Finset I) (γ lam k : ℝ) (s : I → ℝ) (hk : 0 < k)
    (hS : 0 < ∑ j ∈ P, s j) :
    ∑ i ∈ P, stepK γ lam (tie P k) s i = Sstar P γ lam := by
  rw [sum_congr rfl (fun i hi => tie_step_in P γ lam k s hk i hi), sum_add_distrib, ← mul_sum,
    ← sum_div, div_self hS.ne', mul_one, sum_const, nsmul_eq_mul]
  rfl

omit [DecidableEq I] in
theorem path_succ (γ lam : ℝ) (κ s0 : I → ℝ) (t : ℕ) :
    pathK γ lam (fun _ => κ) s0 (t + 1) = stepK γ lam κ (pathK γ lam (fun _ => κ) s0 t) := rfl

omit [DecidableEq I] in
theorem Sstar_pos (P : Finset I) (γ lam : ℝ) (hγ : 0 ≤ γ) (hl0 : 0 ≤ lam) (hl1 : lam ≤ 1) :
    0 < Sstar P γ lam := by
  have hb : (0 : ℝ) < 1 + γ := by linarith
  have ht : 0 < th γ lam := div_pos (by nlinarith [mul_nonneg hl0 hγ]) hb
  have hf : 0 ≤ fl I γ lam := by
    unfold fl cc
    exact div_nonneg (div_nonneg (mul_nonneg (by linarith) hγ) (Nat.cast_nonneg _)) hb.le
  unfold Sstar
  nlinarith [mul_nonneg (Nat.cast_nonneg P.card : (0 : ℝ) ≤ P.card) hf]

theorem tie_path_pos (P : Finset I) (γ lam k : ℝ) (s0 : I → ℝ) (hγ : 0 ≤ γ) (hl0 : 0 ≤ lam)
    (hl1 : lam ≤ 1) (hk : 0 < k) (hS0 : 0 < ∑ j ∈ P, s0 j) :
    ∀ t, 0 < ∑ j ∈ P, pathK γ lam (fun _ => tie P k) s0 t j := by
  intro t
  induction t with
  | zero => exact hS0
  | succ n ih =>
    rw [path_succ, tie_step_mass P γ lam k _ hk ih]
    exact Sstar_pos P γ lam hγ hl0 hl1

theorem tie_path_mass (P : Finset I) (γ lam k : ℝ) (s0 : I → ℝ) (hγ : 0 ≤ γ) (hl0 : 0 ≤ lam)
    (hl1 : lam ≤ 1) (hk : 0 < k) (hS0 : 0 < ∑ j ∈ P, s0 j) (t : ℕ) :
    ∑ j ∈ P, pathK γ lam (fun _ => tie P k) s0 (t + 1) j = Sstar P γ lam := by
  rw [path_succ]
  exact tie_step_mass P γ lam k _ hk (tie_path_pos P γ lam k s0 hγ hl0 hl1 hk hS0 t)

omit [DecidableEq I] in
theorem eqs_fixed (P : Finset I) (γ lam : ℝ) (hP : P.Nonempty) (hγ : 0 ≤ γ) (hl0 : 0 ≤ lam)
    (hl1 : lam ≤ 1) :
    th γ lam * (eqs P γ lam / Sstar P γ lam) + fl I γ lam = eqs P γ lam := by
  have hS := Sstar_pos P γ lam hγ hl0 hl1
  have hc : (0 : ℝ) < P.card := Nat.cast_pos.2 (card_pos.2 hP)
  unfold eqs
  rw [div_right_comm, div_self hS.ne']
  unfold Sstar
  rw [add_div, mul_div_cancel_left₀ _ hc.ne']
  ring

theorem tie_exact (P : Finset I) (γ lam k : ℝ) (s0 : I → ℝ) (hP : P.Nonempty) (hγ : 0 ≤ γ)
    (hl0 : 0 ≤ lam) (hl1 : lam ≤ 1) (hk : 0 < k) (hS0 : 0 < ∑ j ∈ P, s0 j) (i : I)
    (hi : i ∈ P) (t : ℕ) :
    pathK γ lam (fun _ => tie P k) s0 (t + 1) i - eqs P γ lam =
      (th γ lam / Sstar P γ lam) ^ t *
        (pathK γ lam (fun _ => tie P k) s0 1 i - eqs P γ lam) := by
  induction t with
  | zero => simp
  | succ n ih =>
    have he := eqs_fixed P γ lam hP hγ hl0 hl1
    have hstep := tie_step_in P γ lam k (pathK γ lam (fun _ => tie P k) s0 (n + 1)) hk i hi
    rw [tie_path_mass P γ lam k s0 hγ hl0 hl1 hk hS0 n] at hstep
    rw [path_succ, hstep]
    calc th γ lam * (pathK γ lam (fun _ => tie P k) s0 (n + 1) i / Sstar P γ lam) + fl I γ lam
          - eqs P γ lam
        = th γ lam * (pathK γ lam (fun _ => tie P k) s0 (n + 1) i / Sstar P γ lam)
          - th γ lam * (eqs P γ lam / Sstar P γ lam) := by linear_combination he
      _ = th γ lam / Sstar P γ lam *
          (pathK γ lam (fun _ => tie P k) s0 (n + 1) i - eqs P γ lam) := by ring
      _ = th γ lam / Sstar P γ lam * ((th γ lam / Sstar P γ lam) ^ n *
          (pathK γ lam (fun _ => tie P k) s0 1 i - eqs P γ lam)) := by rw [ih]
      _ = (th γ lam / Sstar P γ lam) ^ (n + 1) *
          (pathK γ lam (fun _ => tie P k) s0 1 i - eqs P γ lam) := by ring

omit [DecidableEq I] in
theorem rate_mem (P : Finset I) (γ lam : ℝ) (hP : P.Nonempty) (hγ : 0 < γ) (hl0 : 0 ≤ lam)
    (hl1 : lam < 1) :
    0 ≤ th γ lam / Sstar P γ lam ∧ th γ lam / Sstar P γ lam < 1 := by
  have hS := Sstar_pos P γ lam hγ.le hl0 hl1.le
  have hb : (0 : ℝ) < 1 + γ := by linarith
  have ht : 0 ≤ th γ lam := div_nonneg (by nlinarith [mul_nonneg hl0 hγ.le]) hb.le
  have hc : (0 : ℝ) < P.card := Nat.cast_pos.2 (card_pos.2 hP)
  have hf : 0 < fl I γ lam := by
    have : Nonempty I := ⟨hP.choose⟩
    exact div_pos (cc_pos γ lam hγ hl1) hb
  refine ⟨div_nonneg ht hS.le, ?_⟩
  rw [div_lt_one hS]
  unfold Sstar
  nlinarith [mul_pos hc hf]

theorem tie_converges (P : Finset I) (γ lam k : ℝ) (s0 : I → ℝ) (hP : P.Nonempty)
    (hγ : 0 < γ) (hl0 : 0 ≤ lam) (hl1 : lam < 1) (hk : 0 < k) (hS0 : 0 < ∑ j ∈ P, s0 j)
    (i : I) (hi : i ∈ P) :
    Tendsto (fun t => pathK γ lam (fun _ => tie P k) s0 t i) atTop (𝓝 (eqs P γ lam)) := by
  rw [← tendsto_add_atTop_iff_nat 1]
  obtain ⟨hr0, hr1⟩ := rate_mem P γ lam hP hγ hl0 hl1
  have h := ((tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hr1).mul_const
    (pathK γ lam (fun _ => tie P k) s0 1 i - eqs P γ lam)).const_add (eqs P γ lam)
  rw [zero_mul, add_zero] at h
  refine h.congr (fun t => ?_)
  have := tie_exact P γ lam k s0 hP hγ.le hl0 hl1.le hk hS0 i hi t
  linarith

theorem tie_out_floor (P : Finset I) (γ lam k : ℝ) (s0 : I → ℝ) (i : I) (hi : i ∉ P)
    (t : ℕ) : pathK γ lam (fun _ => tie P k) s0 (t + 1) i = fl I γ lam := by
  rw [path_succ]
  exact tie_step_out P γ lam k _ i hi

theorem tie_fixed_unique (P : Finset I) (γ lam k : ℝ) (s : I → ℝ) (hP : P.Nonempty)
    (hγ : 0 < γ) (hl0 : 0 ≤ lam) (hl1 : lam < 1) (hk : 0 < k) (hS : 0 < ∑ j ∈ P, s j)
    (hf : stepK γ lam (tie P k) s = s) (i : I) :
    s i = if i ∈ P then eqs P γ lam else fl I γ lam := by
  split_ifs with hi
  · have hmass : ∑ j ∈ P, s j = Sstar P γ lam := by
      conv_lhs => rw [← hf]
      exact tie_step_mass P γ lam k s hk hS
    have hstep := tie_step_in P γ lam k s hk i hi
    rw [hf, hmass] at hstep
    have he := eqs_fixed P γ lam hP hγ.le hl0 hl1.le
    obtain ⟨_, hr1⟩ := rate_mem P γ lam hP hγ hl0 hl1
    have hS' := Sstar_pos P γ lam hγ.le hl0 hl1.le
    have key : (1 - th γ lam / Sstar P γ lam) * (s i - eqs P γ lam) = 0 := by
      have e1 : th γ lam * (s i / Sstar P γ lam) = th γ lam / Sstar P γ lam * s i := by ring
      have e2 : th γ lam * (eqs P γ lam / Sstar P γ lam) =
          th γ lam / Sstar P γ lam * eqs P γ lam := by ring
      rw [e1] at hstep
      rw [e2] at he
      linear_combination hstep + he
    rcases mul_eq_zero.1 key with h | h
    · linarith
    · linarith
  · rw [← hf]
    exact tie_step_out P γ lam k s i hi

theorem tie_continuum (P : Finset I) (γ k : ℝ) (s : I → ℝ) (hγ : 0 ≤ γ) (hk : 0 < k)
    (hs : Simplex s) (hsupp : ∀ i, i ∉ P → s i = 0) :
    stepK γ 1 (tie P k) s = s := by
  have hb : (0 : ℝ) < 1 + γ := by linarith
  have hsum : ∑ j ∈ P, s j = 1 := by
    rw [← hs.2]
    exact sum_subset (subset_univ P) (fun j _ hj => hsupp j hj)
  have hth : th γ 1 = 1 := by unfold th; rw [one_mul, div_self hb.ne']
  have hfl : fl I γ 1 = 0 := by unfold fl cc; simp
  funext i
  by_cases hi : i ∈ P
  · rw [tie_step_in P γ 1 k s hk i hi, hsum, hth, hfl, div_one, one_mul, add_zero]
  · rw [tie_step_out P γ 1 k s i hi, hfl, hsupp i hi]

end TiedSavers

#print axioms TiedSavers.tie_mass
#print axioms TiedSavers.tie_step_out
#print axioms TiedSavers.tie_step_in
#print axioms TiedSavers.tie_step_mass
#print axioms TiedSavers.path_succ
#print axioms TiedSavers.Sstar_pos
#print axioms TiedSavers.tie_path_pos
#print axioms TiedSavers.tie_path_mass
#print axioms TiedSavers.eqs_fixed
#print axioms TiedSavers.tie_exact
#print axioms TiedSavers.rate_mem
#print axioms TiedSavers.tie_converges
#print axioms TiedSavers.tie_out_floor
#print axioms TiedSavers.tie_fixed_unique
#print axioms TiedSavers.tie_continuum
