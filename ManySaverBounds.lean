/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import Mathlib
import ManySaverReduce

/-!
# Many savers: a ceiling on any share and bounds on the saving mass (Stage 973)

Setting of Stage 967, with a stationary split `s` on the simplex and saving mass
`M = ∑ κ_j s_j`.

* `ceiling`: every share is at most `(1 + λγ + (1-λ)γ/n) / (1 + γ)`. This does not depend on the
  saving fractions: however frugal one household is, the equal part of issuance caps its share
  strictly below `1` when `n ≥ 2` and `λ < 1`.
* `ceiling_lt_one`: that cap is below `1` when `n ≥ 2`.
* `mass_le`, `le_mass`: the saving mass lies between the smallest and largest saving fraction.

**Not claimed here.** That the ceiling is reached.
-/

noncomputable section
open scoped BigOperators
open Finset

namespace ManySaverBounds
open VotedOwnership ConstrainedShares ManySaverReduce

variable {I : Type*} [Fintype I]

theorem ceiling [Nonempty I] (γ lam : ℝ) (κ s : I → ℝ) (hγ : 0 < γ) (hl0 : 0 ≤ lam) (hl1 : lam < 1)
    (hκ : ∀ i, 0 < κ i) (hs : Simplex s) (hfix : stepK γ lam κ s = s) (i : I) :
    s i ≤ (1 + lam * γ + (1 - lam) * γ / (Fintype.card I : ℝ)) / (1 + γ) := by
  have hM := mass_pos κ s hκ hs
  have ha : 0 ≤ 1 + lam * γ := by have := mul_nonneg hl0 hγ.le; linarith
  obtain ⟨hd, e⟩ := fixed_form γ lam κ s hγ hl1 hκ hs hfix i
  have hmul : s i * den γ lam κ (∑ j, κ j * s j) i = cc I γ lam := by
    rw [e]; unfold share; exact div_mul_cancel₀ _ hd.ne'
  have hone : κ i * s i ≤ ∑ j, κ j * s j :=
    single_le_sum (f := fun j => κ j * s j) (fun j _ => mul_nonneg (hκ j).le (hs.1 j))
      (mem_univ i)
  have hq : (1 + lam * γ) * (κ i * s i) / (∑ j, κ j * s j) ≤ 1 + lam * γ := by
    rw [div_le_iff₀ hM]; exact mul_le_mul_of_nonneg_left hone ha
  have hexp : s i * den γ lam κ (∑ j, κ j * s j) i =
      (1 + γ) * s i - (1 + lam * γ) * (κ i * s i) / (∑ j, κ j * s j) := by
    unfold den; ring
  rw [le_div_iff₀ (by linarith)]
  unfold cc at hmul
  linarith

theorem ceiling_lt_one (γ lam : ℝ) (hγ : 0 < γ) (hl1 : lam < 1)
    (h2 : (2 : ℝ) ≤ Fintype.card I) :
    (1 + lam * γ + (1 - lam) * γ / (Fintype.card I : ℝ)) / (1 + γ) < 1 := by
  have hn : (0 : ℝ) < Fintype.card I := by linarith
  have hp : 0 < (1 - lam) * γ := mul_pos (by linarith) hγ
  have h : (1 - lam) * γ / (Fintype.card I : ℝ) < (1 - lam) * γ := by
    rw [div_lt_iff₀ hn]; nlinarith
  rw [div_lt_one (by linarith)]
  nlinarith

theorem mass_le (κ s : I → ℝ) (hs : Simplex s) (K : ℝ) (hK : ∀ i, κ i ≤ K) :
    ∑ j, κ j * s j ≤ K := by
  calc ∑ j, κ j * s j ≤ ∑ j, K * s j :=
        sum_le_sum (fun j _ => mul_le_mul_of_nonneg_right (hK j) (hs.1 j))
    _ = K := by rw [← mul_sum, hs.2, mul_one]

theorem le_mass (κ s : I → ℝ) (hs : Simplex s) (K : ℝ) (hK : ∀ i, K ≤ κ i) :
    K ≤ ∑ j, κ j * s j := by
  calc K = ∑ j, K * s j := by rw [← mul_sum, hs.2, mul_one]
    _ ≤ ∑ j, κ j * s j :=
        sum_le_sum (fun j _ => mul_le_mul_of_nonneg_right (hK j) (hs.1 j))

end ManySaverBounds

#print axioms ManySaverBounds.ceiling
#print axioms ManySaverBounds.ceiling_lt_one
#print axioms ManySaverBounds.mass_le
#print axioms ManySaverBounds.le_mass
