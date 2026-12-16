/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Shehzad Ahmed
-/
import Mathlib.Analysis.Convex.Deriv
import LucasTransversality

/-!
# Supergradient, concave interior (Stage 1680)

Roadmap closure 1667--1696, Milestone 47, Stage 1680:
`SupergradientConcaveInterior`. Separate draft; not integrated and
not published. Classified COMPOSE by the overlap audit. Draft Stage
1634 discharged supergradient existence only on the interior CRRA
subclass (Stage 297 `LucasTransversality.power_sg_nonneg`), and
Stage 1119 `ConcaveDecentral.planner_is_equilibrium` needs a
supergradient sequence for general concave utility. This stage
widens the subclass: any utility concave on `[0, ∞)` and
differentiable at an interior consumption point has its derivative
as a supergradient on the whole half-line Stage 1119 quantifies
over.

**Results.** `concave_interior_supergradient_exists`: existence of
a supergradient at every interior differentiable point of a concave
utility, namely `deriv u c`, supporting `u` at every `x ≥ 0`.
`crra_regression`: the CRRA member agrees with Stage 297, so the
general theorem and the Stage 1634 construction coincide where
both apply (stated as the same inequality, not identified
numerically beyond it).

**Built on.** Mathlib `ConvexOn.le_slope_of_hasDerivAt` /
`slope_le_of_hasDerivAt` applied to `-u` in proof; Stage 297
`LucasTransversality.power_sg_nonneg` composed in the regression.

**Supplied vs derived.**

| Object | Status in this stage |
| --- | --- |
| Utility `u`, concavity on `[0, ∞)` | Supplied |
| Interior point `c > 0`, differentiability at `c` | Supplied; both load-bearing (Stage 1681) |
| Supergradient `deriv u c` and the support inequality on `x ≥ 0` | Derived |
| Non-negativity of the supergradient | Not derived; monotonicity of `u` would supply it, Stage 1685 names it |
| Supergradients at corners or non-differentiable interior points | Not claimed; Stage 1681 |

**NEGATIVE.** `concavity_load_bearing_NEGATIVE`: the convex
utility `u x = x ^ 2` at `c = 1` is not supported by its derivative
`2` on `x ≥ 0` (fails at `x = 0`: `0 ≤ 1 - 2` is false).
Differentiability and interiority without concavity do not give a
supergradient.

**Non-vacuity.** `witness_concrete`: linear utility `u x = x` at
`c = 1` has supergradient `1` by the headline.

**Status: PROVED (COMPOSE).** Supergradient existence is no longer
CRRA-only: it holds for every concave utility at interior
differentiable points. Remaining supplied for Stage 1119 are
interiority along the path, differentiability, Euler growth and
transversality (Stages 1684--1685).

**Not claimed.** An envelope theorem, supergradients for the
general Class B optimum at corners, or Euler growth derived from
planner optimality.
-/

namespace SupergradientConcaveInterior

/-- **Headline (COMPOSE).** A concave utility differentiable at an
interior point is supported there by its derivative, on the whole
half-line `x ≥ 0`. -/
theorem concave_interior_supergradient_exists {u : ℝ → ℝ} {c : ℝ}
    (hc : 0 < c) (hu : ConcaveOn ℝ (Set.Ici 0) u)
    (hd : DifferentiableAt ℝ u c) :
    ∃ d : ℝ, ∀ x : ℝ, 0 ≤ x → u x ≤ u c + d * (x - c) := by
  refine ⟨deriv u c, fun x hx => ?_⟩
  have hconv : ConvexOn ℝ (Set.Ici 0) (-u) := hu.neg
  have hderiv : HasDerivAt (-u) (-deriv u c) c := hd.hasDerivAt.neg
  rcases lt_trichotomy x c with h | h | h
  · have hslope := hconv.slope_le_of_hasDerivAt hx hc.le h hderiv
    rw [slope_def_field] at hslope
    simp only [Pi.neg_apply] at hslope
    have hcx : (0 : ℝ) < c - x := by linarith
    have hle := (div_le_iff₀ hcx).mp hslope
    linarith
  · subst h
    simp
  · have hslope := hconv.le_slope_of_hasDerivAt hc.le hx h hderiv
    rw [slope_def_field] at hslope
    simp only [Pi.neg_apply] at hslope
    have hxc : (0 : ℝ) < x - c := by linarith
    have hle := (le_div_iff₀ hxc).mp hslope
    linarith

/-- **CRRA regression.** On the Stage 1634 subclass the support
inequality is Stage 297 `power_sg_nonneg` at `d = c ^ (p - 1)`. -/
theorem crra_regression {p c : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (hc : 0 < c) :
    ∀ x : ℝ, 0 ≤ x →
      1 / p * x ^ p ≤ 1 / p * c ^ p + c ^ (p - 1) * (x - c) :=
  fun x hx => LucasTransversality.power_sg_nonneg p x c hp0 hp1 hx hc

/-- **NEGATIVE.** Without concavity the derivative need not
support: `u x = x ^ 2` at `c = 1`, derivative candidate `2`, fails
at `x = 0`. -/
theorem concavity_load_bearing_NEGATIVE :
    ¬ ∀ x : ℝ, 0 ≤ x → x ^ 2 ≤ 1 ^ 2 + 2 * (x - 1) := by
  intro h
  have h0 := h 0 le_rfl
  norm_num at h0

/-- **Non-vacuity witness.** Linear utility at `c = 1`, via the
headline: a supergradient exists and supports on `x ≥ 0`. -/
theorem witness_concrete :
    ∃ d : ℝ, ∀ x : ℝ, 0 ≤ x → x ≤ 1 + d * (x - 1) := by
  have hu : ConcaveOn ℝ (Set.Ici 0) (fun x : ℝ => x) := by
    refine ⟨convex_Ici 0, fun x _ y _ a b ha hb hab => ?_⟩
    simp only [smul_eq_mul]
    linarith [hab]
  obtain ⟨d, hd⟩ := concave_interior_supergradient_exists
    (u := fun x : ℝ => x) (c := 1) one_pos hu
    (differentiableAt_id)
  exact ⟨d, hd⟩

end SupergradientConcaveInterior

#print axioms
  SupergradientConcaveInterior.concave_interior_supergradient_exists
#print axioms SupergradientConcaveInterior.crra_regression
#print axioms
  SupergradientConcaveInterior.concavity_load_bearing_NEGATIVE
#print axioms SupergradientConcaveInterior.witness_concrete
