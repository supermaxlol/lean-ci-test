/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import Mathlib
import LabourAggregate
import FactorPrices

/-!
# Labour market equilibrium within a period (Stage 1006)

Capital `K > 0` is given, and so are the non-labour incomes `m i ≥ 0` of the household types of
Stage 1004. Firms pay the wage of Stage 1005, `wage(L) = (1 - α) A K^α L^(-α)`. Labour clears when
the labour firms use equals the labour households supply at that wage:

  `L = Lsup (wage L)`.

* `wage_continuousOn`: the wage is continuous in `L` on `(0, ∞)`.
* `Lsup_ge_wage_only`: a type with no non-labour income supplies `μ_i / (1 + φ_i)` at every wage.
  So aggregate supply is at least that much.
* `exists_equilibrium`: if some type has `m i = 0` and `μ i > 0`, a clearing `L` exists, with
  `μ_i / (1 + φ_i) ≤ L ≤ Σ μ_j`.
* `equilibrium_unique`: two positive clearing levels of labour are equal.
* `exists_unique_equilibrium`: so there is exactly one positive clearing `L`.

The existence proof uses the intermediate value theorem on `h(L) = Lsup (wage L) - L` over
`[μ_i / (1 + φ_i), Σ μ_j]`. Uniqueness holds because more labour lowers the wage, a lower wage
never raises supply, and so `h` is strictly decreasing.

**Not claimed here.** Existence when every type has positive non-labour income. Then supply is
zero at low wages, so the lower bound used here fails. That case needs a separate lower bound
for supply at high wages, that is near `L = 0`. Also not claimed: that incomes `m i` or capital
`K` are set in the same equilibrium, or anything about the path of `K` over time.
-/

noncomputable section
open scoped BigOperators
open Set

namespace LabourEquilibrium
open LabourAllTypes LabourAggregate FactorPrices

theorem wage_continuousOn (A α K : ℝ) : ContinuousOn (fun L => wage A α K L) (Ioi 0) := by
  unfold wage
  refine ContinuousOn.mul continuousOn_const ?_
  exact ContinuousOn.rpow_const continuousOn_id fun x hx => Or.inl (Set.mem_Ioi.mp hx).ne'

variable {I : Type*} [Fintype I]

theorem Lsup_ge_wage_only (μ m φ : I → ℝ) (hμ : ∀ i, 0 ≤ μ i) (hm : ∀ i, 0 ≤ m i)
    (hφ : ∀ i, 0 < φ i) {w : ℝ} (hw : 0 < w) (i0 : I) (hm0 : m i0 = 0) :
    μ i0 / (1 + φ i0) ≤ Lsup μ m φ w := by
  unfold Lsup
  calc μ i0 / (1 + φ i0) = μ i0 * lopt w (m i0) (φ i0) := by
        rw [hm0, wage_only hw (hφ i0)]
        ring
    _ ≤ ∑ i, μ i * lopt w (m i) (φ i) :=
        Finset.single_le_sum (f := fun i => μ i * lopt w (m i) (φ i))
          (fun i _ => mul_nonneg (hμ i) (lopt_mem hw (hm i) (hφ i)).1) (Finset.mem_univ i0)

theorem exists_equilibrium (μ m φ : I → ℝ) (A α K : ℝ) (hμ : ∀ i, 0 ≤ μ i)
    (hm : ∀ i, 0 ≤ m i) (hφ : ∀ i, 0 < φ i) (hα : 0 < α) (hα1 : α < 1) (hA : 0 < A)
    (hK : 0 < K) (i0 : I) (hm0 : m i0 = 0) (hμ0 : 0 < μ i0) :
    ∃ L, μ i0 / (1 + φ i0) ≤ L ∧ L ≤ (∑ i, μ i) ∧ L = Lsup μ m φ (wage A α K L) := by
  have ha : 0 < μ i0 / (1 + φ i0) := div_pos hμ0 (by linarith [hφ i0])
  have hw : ∀ L : ℝ, 0 < L → 0 < wage A α K L := fun L hL =>
    (prices_pos A α K L hα hα1 hA hK hL).1
  have hlow : ∀ L : ℝ, 0 < L → μ i0 / (1 + φ i0) ≤ Lsup μ m φ (wage A α K L) := fun L hL =>
    Lsup_ge_wage_only μ m φ hμ hm hφ (hw L hL) i0 hm0
  have hupp : ∀ L : ℝ, 0 < L → Lsup μ m φ (wage A α K L) ≤ (∑ i, μ i) := fun L hL =>
    (Lsup_bounds μ m φ hμ hm hφ (hw L hL)).2
  have hab : μ i0 / (1 + φ i0) ≤ (∑ i, μ i) := le_trans (hlow _ ha) (hupp _ ha)
  have hb : 0 < (∑ i, μ i) := lt_of_lt_of_le ha hab
  have hmaps : Set.MapsTo (fun L => wage A α K L) (Icc (μ i0 / (1 + φ i0)) (∑ i, μ i))
      (Ioi 0) := fun L hL => hw L (lt_of_lt_of_le ha hL.1)
  have hc1 : ContinuousOn (fun L => Lsup μ m φ (wage A α K L))
      (Icc (μ i0 / (1 + φ i0)) (∑ i, μ i)) :=
    (Lsup_continuousOn μ m φ hφ).comp
      ((wage_continuousOn A α K).mono fun L hL => lt_of_lt_of_le ha hL.1) hmaps
  have hcont : ContinuousOn (fun L => Lsup μ m φ (wage A α K L) - L)
      (Icc (μ i0 / (1 + φ i0)) (∑ i, μ i)) := hc1.sub continuousOn_id
  have h1 : Lsup μ m φ (wage A α K (∑ i, μ i)) - (∑ i, μ i) ≤ 0 := by
    linarith [hupp _ hb]
  have h2 : 0 ≤ Lsup μ m φ (wage A α K (μ i0 / (1 + φ i0))) - μ i0 / (1 + φ i0) := by
    linarith [hlow _ ha]
  obtain ⟨L, hL, hL0⟩ := intermediate_value_Icc' hab hcont ⟨h1, h2⟩
  refine ⟨L, hL.1, hL.2, ?_⟩
  have e : Lsup μ m φ (wage A α K L) - L = 0 := hL0
  linarith

theorem equilibrium_unique (μ m φ : I → ℝ) (A α K : ℝ) (hμ : ∀ i, 0 ≤ μ i)
    (hm : ∀ i, 0 ≤ m i) (hφ : ∀ i, 0 < φ i) (hα : 0 < α) (hα1 : α < 1) (hA : 0 < A)
    (hK : 0 < K) (L₁ L₂ : ℝ) (h₁ : 0 < L₁) (h₂ : 0 < L₂)
    (e₁ : L₁ = Lsup μ m φ (wage A α K L₁)) (e₂ : L₂ = Lsup μ m φ (wage A α K L₂)) :
    L₁ = L₂ := by
  have key : ∀ x y : ℝ, 0 < x → x < y →
      Lsup μ m φ (wage A α K y) ≤ Lsup μ m φ (wage A α K x) := by
    intro x y hx hxy
    have hy : 0 < y := lt_trans hx hxy
    have hwx : 0 < wage A α K x := (prices_pos A α K x hα hα1 hA hK hx).1
    have hwy : 0 < wage A α K y := (prices_pos A α K y hα hα1 hA hK hy).1
    have hlt : wage A α K y < wage A α K x := wage_strictAntiOn_L A α K hα hα1 hA hK hx hy hxy
    exact Lsup_monotone μ m φ hμ hm hφ hwy hwx hlt.le
  rcases lt_trichotomy L₁ L₂ with h | h | h
  · have := key L₁ L₂ h₁ h
    linarith
  · exact h
  · have := key L₂ L₁ h₂ h
    linarith

theorem exists_unique_equilibrium (μ m φ : I → ℝ) (A α K : ℝ) (hμ : ∀ i, 0 ≤ μ i)
    (hm : ∀ i, 0 ≤ m i) (hφ : ∀ i, 0 < φ i) (hα : 0 < α) (hα1 : α < 1) (hA : 0 < A)
    (hK : 0 < K) (i0 : I) (hm0 : m i0 = 0) (hμ0 : 0 < μ i0) :
    ∃! L, 0 < L ∧ L = Lsup μ m φ (wage A α K L) := by
  obtain ⟨L, hL1, -, hL⟩ := exists_equilibrium μ m φ A α K hμ hm hφ hα hα1 hA hK i0 hm0 hμ0
  have hpos : 0 < L := lt_of_lt_of_le (div_pos hμ0 (by linarith [hφ i0])) hL1
  refine ExistsUnique.intro L ⟨hpos, hL⟩ fun y hy => ?_
  obtain ⟨hy0, hy1⟩ := hy
  exact equilibrium_unique μ m φ A α K hμ hm hφ hα hα1 hA hK y L hy0 hpos hy1 hL

end LabourEquilibrium

#print axioms LabourEquilibrium.wage_continuousOn
#print axioms LabourEquilibrium.Lsup_ge_wage_only
#print axioms LabourEquilibrium.exists_equilibrium
#print axioms LabourEquilibrium.equilibrium_unique
#print axioms LabourEquilibrium.exists_unique_equilibrium
