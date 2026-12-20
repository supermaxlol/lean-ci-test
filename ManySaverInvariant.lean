/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import Mathlib
import ManySaverMap
import ManySaverExist
import ManySaverUnique

/-!
# Many savers: the simplex is invariant and the map's fixed point is the split of 967–969 (Stage 985)

Setting of Stage 984, with fixed saving fractions `κ_i > 0`, `γ ≥ 0` and `0 ≤ λ ≤ 1`. The share
path is `x_{t+1} = stepK γ λ κ x_t` (`path`).

* `step_simplex`: the map sends the simplex into itself.
* `step_floor`: every new share is at least the equal-issuance floor `c / (1 + γ)`.
* `path_simplex`, `path_floor`: the path stays on the simplex at every date, and from date 1 on
  every share is at least the floor, whatever the starting split (households may start at zero).
* `fixed_iff_eigen`: on the simplex, `s` is stationary exactly when `lin s = (1 + γ) M(s) s`, so
  a stationary split is a positive eigenvector of the matrix of Stage 984.
* `fixed_iff_share`: on the simplex, `s` is stationary exactly when `s_i = share_i(M)` with
  `M = ∑ κ_j s_j`, every `den_i(M) > 0` and `F(M) = 1`: the equations of Stage 967.
* `exists_unique_fixed`: if `γ > 0` and `λ < 1`, exactly one split on the simplex is stationary
  (Stages 968 and 969), and it is above the floor (`fixed_floor`).

**Not claimed here.** That the path reaches the stationary split. That is Stages 986–988.
-/

noncomputable section
open scoped BigOperators
open Finset

namespace ManySaverInvariant
open VotedOwnership ConstrainedShares ManySaverReduce ManySaverMap

variable {I : Type*} [Fintype I] [Nonempty I]

/-- The share path with fixed saving fractions. -/
def path (γ lam : ℝ) (κ s0 : I → ℝ) : ℕ → I → ℝ := pathK γ lam (fun _ => κ) s0

omit [Nonempty I] in
theorem path_succ (γ lam : ℝ) (κ s0 : I → ℝ) (t : ℕ) :
    path γ lam κ s0 (t + 1) = stepK γ lam κ (path γ lam κ s0 t) := rfl

theorem cc_nonneg (γ lam : ℝ) (hγ : 0 ≤ γ) (hl1 : lam ≤ 1) : 0 ≤ cc I γ lam :=
  div_nonneg (mul_nonneg (sub_nonneg.2 hl1) hγ) (card_pos_real (I := I)).le

theorem step_floor (γ lam : ℝ) (κ s : I → ℝ) (hγ : 0 ≤ γ) (hl0 : 0 ≤ lam)
    (hκ : ∀ i, 0 < κ i) (hs : Simplex s) (i : I) :
    cc I γ lam / (1 + γ) ≤ stepK γ lam κ s i := by
  have hM := mass_pos κ s hκ hs
  have hb : (0 : ℝ) < 1 + γ := by linarith
  have ha : 0 ≤ 1 + lam * γ := by have := mul_nonneg hl0 hγ; linarith
  rw [step_eq]
  apply div_le_div_of_nonneg_right _ hb.le
  have : 0 ≤ (1 + lam * γ) * (κ i * s i / ∑ j, κ j * s j) :=
    mul_nonneg ha (div_nonneg (mul_nonneg (hκ i).le (hs.1 i)) hM.le)
  linarith

theorem step_simplex (γ lam : ℝ) (κ s : I → ℝ) (hγ : 0 ≤ γ) (hl0 : 0 ≤ lam) (hl1 : lam ≤ 1)
    (hκ : ∀ i, 0 < κ i) (hs : Simplex s) : Simplex (stepK γ lam κ s) := by
  have hb : (0 : ℝ) < 1 + γ := by linarith
  refine ⟨fun i => ?_, step_sum γ lam κ s hγ (mass_pos κ s hκ hs)⟩
  exact (div_nonneg (cc_nonneg γ lam hγ hl1) hb.le).trans (step_floor γ lam κ s hγ hl0 hκ hs i)

theorem path_simplex (γ lam : ℝ) (κ s0 : I → ℝ) (hγ : 0 ≤ γ) (hl0 : 0 ≤ lam) (hl1 : lam ≤ 1)
    (hκ : ∀ i, 0 < κ i) (hs0 : Simplex s0) : ∀ t, Simplex (path γ lam κ s0 t) := by
  intro t
  induction t with
  | zero => exact hs0
  | succ t ih => exact step_simplex γ lam κ _ hγ hl0 hl1 hκ ih

theorem path_floor (γ lam : ℝ) (κ s0 : I → ℝ) (hγ : 0 ≤ γ) (hl0 : 0 ≤ lam) (hl1 : lam ≤ 1)
    (hκ : ∀ i, 0 < κ i) (hs0 : Simplex s0) (t : ℕ) (i : I) :
    cc I γ lam / (1 + γ) ≤ path γ lam κ s0 (t + 1) i :=
  step_floor γ lam κ _ hγ hl0 hκ (path_simplex γ lam κ s0 hγ hl0 hl1 hκ hs0 t) i

theorem fixed_iff_eigen (γ lam : ℝ) (κ s : I → ℝ) (hγ : 0 ≤ γ) (hκ : ∀ i, 0 < κ i)
    (hs : Simplex s) :
    stepK γ lam κ s = s ↔ lin γ lam κ s = fun i => ((1 + γ) * ∑ j, κ j * s j) * s i := by
  have hM := mass_pos κ s hκ hs
  have hb : (0 : ℝ) < 1 + γ := by linarith
  have hp : 0 < (1 + γ) * ∑ j, κ j * s j := mul_pos hb hM
  constructor
  · intro h
    funext i
    have e := congrFun h i
    rw [step_lin γ lam κ s hγ hM, div_eq_iff hp.ne'] at e
    rw [e]
    ring
  · intro h
    funext i
    rw [step_lin γ lam κ s hγ hM, congrFun h i]
    field_simp

theorem fixed_iff_share (γ lam : ℝ) (κ s : I → ℝ) (hγ : 0 < γ) (hl0 : 0 ≤ lam) (hl1 : lam < 1)
    (hκ : ∀ i, 0 < κ i) (hs : Simplex s) :
    stepK γ lam κ s = s ↔
      (∀ i, 0 < den γ lam κ (∑ j, κ j * s j) i) ∧ F γ lam κ (∑ j, κ j * s j) = 1 ∧
        s = share γ lam κ (∑ j, κ j * s j) := by
  constructor
  · intro h
    refine ⟨fun i => (fixed_form γ lam κ s hγ hl1 hκ hs h i).1,
      ManySaverUnique.F_one γ lam κ s hγ hl1 hκ hs h, ?_⟩
    funext i
    exact (fixed_form γ lam κ s hγ hl1 hκ hs h i).2
  · rintro ⟨hd, hF, hsh⟩
    have hM := mass_pos κ s hκ hs
    have := (of_form γ lam κ hγ hl0 hl1 _ hM hd hF).2.2
    rw [← hsh] at this
    exact this

theorem exists_unique_fixed (γ lam : ℝ) (κ : I → ℝ) (hγ : 0 < γ) (hl0 : 0 ≤ lam)
    (hl1 : lam < 1) (hκ : ∀ i, 0 < κ i) :
    ∃! s : I → ℝ, Simplex s ∧ stepK γ lam κ s = s := by
  obtain ⟨s, hs, hf⟩ := ManySaverExist.exists_fixed γ lam κ hγ hl0 hl1 hκ
  exact ⟨s, ⟨hs, hf⟩, fun s' h' =>
    ManySaverUnique.unique γ lam κ s' s hγ hl0 hl1 hκ h'.1 hs h'.2 hf⟩

theorem fixed_floor (γ lam : ℝ) (κ s : I → ℝ) (hγ : 0 ≤ γ) (hl0 : 0 ≤ lam)
    (hκ : ∀ i, 0 < κ i) (hs : Simplex s) (hf : stepK γ lam κ s = s) (i : I) :
    cc I γ lam / (1 + γ) ≤ s i := by
  have := step_floor γ lam κ s hγ hl0 hκ hs i
  rwa [hf] at this

/-- Connect witness (Stage 985): `exists_unique_fixed` at two households,
`γ = 1`, `λ = 0`, saving fractions `![1, 1]`: there is a unique distribution
fixed by the share step. -/
theorem witness_exists_unique_fixed :
    ∃! s : Fin 2 → ℝ, Simplex s ∧ stepK 1 0 ![1, 1] s = s :=
  exists_unique_fixed 1 0 ![1, 1] (by norm_num) (by norm_num) (by norm_num)
    (fun i => by fin_cases i <;> norm_num)

/-- Connect NEGATIVE (Stage 985): dropping the named hypothesis `hl1`
(`λ < 1`, some equal-grant issuance) in the same two-household model breaks
`exists_unique_fixed`: at `λ = 1` with saving fractions `![2, 1]` both
concentrated distributions `![1, 0]` and `![0, 1]` are fixed. -/
theorem exists_unique_fixed_NEGATIVE :
    ¬ ∃! s : Fin 2 → ℝ, Simplex s ∧ stepK 1 1 ![2, 1] s = s := by
  rintro ⟨s, -, huniq⟩
  have hfix : ∀ x : Fin 2 → ℝ, x = ![1, 0] ∨ x = ![0, 1] →
      Simplex x ∧ stepK 1 1 ![2, 1] x = x := by
    intro x hx
    rcases hx with rfl | rfl <;>
      refine ⟨⟨fun i => by fin_cases i <;> norm_num,
        by norm_num [Fin.sum_univ_two]⟩, ?_⟩ <;>
      · unfold stepK
        rw [VotedOwnership.issue_one 1 _ (by norm_num)]
        funext i
        fin_cases i <;> norm_num [ConstrainedShares.saveStep, Fin.sum_univ_two]
  have h1 := huniq ![1, 0] (hfix _ (Or.inl rfl))
  have h2 := huniq ![0, 1] (hfix _ (Or.inr rfl))
  have h10 : (![1, 0] : Fin 2 → ℝ) = ![0, 1] := h1.trans h2.symm
  have := congrFun h10 0
  norm_num at this

end ManySaverInvariant

#print axioms ManySaverInvariant.path_succ
#print axioms ManySaverInvariant.cc_nonneg
#print axioms ManySaverInvariant.step_floor
#print axioms ManySaverInvariant.step_simplex
#print axioms ManySaverInvariant.path_simplex
#print axioms ManySaverInvariant.path_floor
#print axioms ManySaverInvariant.fixed_iff_eigen
#print axioms ManySaverInvariant.fixed_iff_share
#print axioms ManySaverInvariant.exists_unique_fixed
#print axioms ManySaverInvariant.fixed_floor
#print axioms ManySaverInvariant.witness_exists_unique_fixed
#print axioms ManySaverInvariant.exists_unique_fixed_NEGATIVE
