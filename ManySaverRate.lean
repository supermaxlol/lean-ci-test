/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import Mathlib
import ManySaverConverge
import ManySaverBounds

/-!
# Many savers: what sets the speed of convergence (Stage 990)

Setting of Stages 986–988. Write `θ = (1 + λγ) / (1 + γ)`, the weight that issuance leaves on old
holdings, and `ρ = θ κ_max / M*` for the factor of Stage 986, so Stage 988 gives
`|x_{t+1,i} - s*_i| ≤ ρ^t (1/f² - 1) s*_i`.

* `theta_le_rate`: `θ ≤ ρ`. Convergence is never proved faster than the issuance weight allows.
* `rate_le_ratio`: `ρ ≤ θ κ_max / κ_min`. With `ρ < 1` (Stage 986), the factor lies in
  `[θ, min(1, θ κ_max/κ_min))`, so it is set by the issuance mix and growth (`θ`) and by how unequal
  saving is (`κ_max/κ_min`).
* `equal_rate`: if every household saves the same fraction, `ρ = θ`.
* `equal_exact`: and then the path is exactly geometric: `x_{t,i} - 1/n = θ^t (x_{0,i} - 1/n)`.
  So the factor `ρ = θ` is attained and the rate of Stage 988 cannot be improved in that case.

**Not claimed here.** The exact asymptotic rate (the second eigenvalue of the matrix of Stage 984)
when saving is unequal.
-/

noncomputable section
open scoped BigOperators
open Finset

namespace ManySaverRate
open VotedOwnership ConstrainedShares ManySaverReduce ManySaverInvariant ManySaverRatio

variable {I : Type*} [Fintype I] [Nonempty I]

theorem mass_le_max (κ s : I → ℝ) (hs : Simplex s) :
    ∑ j, κ j * s j ≤ univ.sup' univ_nonempty κ :=
  ManySaverBounds.mass_le κ s hs _ (fun j => le_sup' κ (mem_univ j))

theorem min_le_mass (κ s : I → ℝ) (hs : Simplex s) :
    univ.inf' univ_nonempty κ ≤ ∑ j, κ j * s j :=
  ManySaverBounds.le_mass κ s hs _ (fun j => inf'_le κ (mem_univ j))

theorem theta_le_rate (γ lam : ℝ) (κ s : I → ℝ) (hγ : 0 < γ) (hl0 : 0 ≤ lam)
    (hκ : ∀ i, 0 < κ i) (hs : Simplex s) :
    (1 + lam * γ) / (1 + γ) ≤ rate γ lam κ (∑ j, κ j * s j) := by
  have hM := mass_pos κ s hκ hs
  have hb : (0 : ℝ) < 1 + γ := by linarith
  have ha : 0 < 1 + lam * γ := by have := mul_nonneg hl0 hγ.le; linarith
  unfold rate
  rw [div_le_div_iff₀ hb (mul_pos hb hM)]
  have := mass_le_max κ s hs
  nlinarith [mul_le_mul_of_nonneg_left this (mul_pos ha hb).le]

theorem rate_le_ratio (γ lam : ℝ) (κ s : I → ℝ) (hγ : 0 < γ) (hl0 : 0 ≤ lam)
    (hκ : ∀ i, 0 < κ i) (hs : Simplex s) :
    rate γ lam κ (∑ j, κ j * s j) ≤
      (1 + lam * γ) / (1 + γ) * (univ.sup' univ_nonempty κ / univ.inf' univ_nonempty κ) := by
  have hM := mass_pos κ s hκ hs
  have hb : (0 : ℝ) < 1 + γ := by linarith
  have ha : 0 < 1 + lam * γ := by have := mul_nonneg hl0 hγ.le; linarith
  obtain ⟨i0, -, hi0⟩ := exists_mem_eq_inf' (univ_nonempty (α := I)) κ
  have hmin : 0 < univ.inf' univ_nonempty κ := by rw [hi0]; exact hκ i0
  have hmax : 0 < univ.sup' univ_nonempty κ := lt_of_lt_of_le (hκ i0) (le_sup' κ (mem_univ i0))
  have hle := min_le_mass κ s hs
  unfold rate
  rw [div_mul_div_comm, div_le_div_iff₀ (mul_pos hb hM) (mul_pos hb hmin)]
  have : (1 + lam * γ) * univ.sup' univ_nonempty κ * (1 + γ) * univ.inf' univ_nonempty κ ≤
      (1 + lam * γ) * univ.sup' univ_nonempty κ * (1 + γ) * ∑ j, κ j * s j :=
    mul_le_mul_of_nonneg_left hle (by positivity)
  linarith

theorem equal_rate (γ lam c : ℝ) (hc : 0 < c) (s : I → ℝ) (hs : Simplex s) :
    rate γ lam (fun _ : I => c) (∑ j, (fun _ : I => c) j * s j) = (1 + lam * γ) / (1 + γ) := by
  have hsum : ∑ j, (fun _ : I => c) j * s j = c := by
    show ∑ j, c * s j = c
    rw [← mul_sum, hs.2, mul_one]
  rw [hsum]
  unfold rate
  rw [sup'_const, mul_div_mul_right _ _ hc.ne']

theorem equal_exact (γ lam c : ℝ) (hc : 0 < c) (s0 : I → ℝ) (hs0 : Simplex s0) (hγ : 0 ≤ γ)
    (hl0 : 0 ≤ lam) (hl1 : lam ≤ 1) (t : ℕ) (i : I) :
    path γ lam (fun _ => c) s0 t i - 1 / (Fintype.card I : ℝ) =
      ((1 + lam * γ) / (1 + γ)) ^ t * (s0 i - 1 / (Fintype.card I : ℝ)) := by
  have hn := card_pos_real (I := I)
  have hb : (0 : ℝ) < 1 + γ := by linarith
  induction t generalizing i with
  | zero => simp [path, pathK]
  | succ t ih =>
    have hp := path_simplex γ lam (fun _ => c) s0 hγ hl0 hl1 (fun _ => hc) hs0 t
    rw [path_succ, step_eq]
    have hsum : ∑ j, (fun _ : I => c) j * path γ lam (fun _ => c) s0 t j = c := by
      show ∑ j, c * path γ lam (fun _ => c) s0 t j = c
      rw [← mul_sum, hp.2, mul_one]
    rw [hsum, pow_succ]
    have e := ih i
    unfold cc
    have hpi : path γ lam (fun _ => c) s0 t i =
        ((1 + lam * γ) / (1 + γ)) ^ t * (s0 i - 1 / (Fintype.card I : ℝ)) +
          1 / (Fintype.card I : ℝ) := by linarith
    rw [hpi]
    field_simp
    ring

end ManySaverRate

#print axioms ManySaverRate.mass_le_max
#print axioms ManySaverRate.min_le_mass
#print axioms ManySaverRate.theta_le_rate
#print axioms ManySaverRate.rate_le_ratio
#print axioms ManySaverRate.equal_rate
#print axioms ManySaverRate.equal_exact
