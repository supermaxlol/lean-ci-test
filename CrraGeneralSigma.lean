/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Shehzad Ahmed
-/
import LucasTransversality

/-!
# CRRA general sigma (Stage 1682)

Roadmap closure 1667--1696, Milestone 47, Stage 1682:
`CrraGeneralSigma`. Separate draft; not integrated and not
published. Classified COMPOSE by the overlap audit. Draft Stage
1634 used CRRA exponent `p ∈ (0, 1)`, i.e. relative risk aversion
`σ = 1 - p ∈ (0, 1)` only. This stage states the general-`σ`
utility `(x ^ (1 - σ) - 1) / (1 - σ)` and its supergradient
`c ^ (-σ)` for every `σ > 0`, `σ ≠ 1`, at interior points, from
Stage 297 `LucasTransversality.crra_supergradient` at `p = 1 - σ`.

**Results.** `crraUtility`, `crra_supergradient_general`: for
`σ > 0`, `σ ≠ 1`, `c > 0`, the marginal utility `c ^ (-σ)` is
positive and supports the utility at every `x > 0`.
`crra_supergradient_nonneg_domain`: when additionally `σ < 1` the
support extends to `x ≥ 0`, the Stage 1119 domain, recovering
Stage 1634.

**Built on.** Stage 297 `crra_supergradient` and
`power_sg_nonneg`, composed in proof at `p = 1 - σ`.

**Supplied vs derived.**

| Object | Status in this stage |
| --- | --- |
| Curvature `σ > 0`, `σ ≠ 1`; interior `c > 0` | Supplied |
| Supergradient `c ^ (-σ)`, positivity, support on `x > 0` | Derived |
| Support on `x ≥ 0` | Derived only for `σ < 1`; false in general, NEGATIVE |
| `σ = 1` | Excluded here; Stage 1683 log limit |
| Euler growth / transversality along a path | Not claimed; Stages 1684--1685 |

**NEGATIVE.** `sigma_gt_one_fails_at_zero_NEGATIVE`: at `σ = 2`,
`c = 1` the candidate supergradient `1` does not support the
utility on `x ≥ 0`: the formula value at `x = 0` is `1`, while the
support bound there is `-1`. General `σ` therefore does not
discharge Stage 1119 on its stated domain without interiority of
the comparison consumption or `σ < 1`.

**Non-vacuity.** `witness_concrete`: `σ = 2`, `c = 1`,
supergradient `1` supports on `x > 0` by the headline.

**Status: PROVED (COMPOSE).** CRRA supergradients now cover all
`σ > 0`, `σ ≠ 1` interiorly. The Stage 1656 residual narrows to
the domain boundary at `x = 0` for `σ ≥ 1`, exactly as tabled.

**Not claimed.** Support at zero consumption for `σ ≥ 1`, or the
log case.
-/

namespace CrraGeneralSigma

/-- CRRA utility at curvature `σ ≠ 1`, normalised so the log
limit of Stage 1683 is `Real.log`. -/
noncomputable def crraUtility (σ x : ℝ) : ℝ :=
  (x ^ (1 - σ) - 1) / (1 - σ)

/-- **Headline (COMPOSE).** For every `σ > 0`, `σ ≠ 1`, marginal
utility `c ^ (-σ)` is a positive supergradient at interior `c`,
supporting on `x > 0`. -/
theorem crra_supergradient_general {σ c : ℝ} (hσ : 0 < σ)
    (hσ1 : σ ≠ 1) (hc : 0 < c) :
    0 < c ^ (-σ) ∧ ∀ x : ℝ, 0 < x →
      crraUtility σ x ≤ crraUtility σ c + c ^ (-σ) * (x - c) := by
  refine ⟨Real.rpow_pos_of_pos hc _, fun x hx => ?_⟩
  have hp : (1 - σ) ≠ 0 := sub_ne_zero.mpr (Ne.symm hσ1)
  have h := LucasTransversality.crra_supergradient (1 - σ) x c
    (by linarith) hp hx hc
  have hsg : c ^ (1 - σ - 1) = c ^ (-σ) := by
    congr 1
    ring
  rw [hsg] at h
  unfold crraUtility
  have hdiv : ∀ y : ℝ, (y - 1) / (1 - σ)
      = 1 / (1 - σ) * y - 1 / (1 - σ) := fun y => by
    field_simp
    ring
  rw [hdiv, hdiv]
  linarith [h]

/-- **Stage 1119 domain for `σ < 1`.** Support extends to
`x ≥ 0`, recovering draft Stage 1634. -/
theorem crra_supergradient_nonneg_domain {σ c : ℝ} (hσ : 0 < σ)
    (hσ1 : σ < 1) (hc : 0 < c) :
    ∀ x : ℝ, 0 ≤ x →
      crraUtility σ x ≤ crraUtility σ c + c ^ (-σ) * (x - c) := by
  intro x hx
  have hp : (0 : ℝ) < 1 - σ := by linarith
  have h := LucasTransversality.power_sg_nonneg (1 - σ) x c hp
    (by linarith) hx hc
  have hsg : c ^ (1 - σ - 1) = c ^ (-σ) := by
    congr 1
    ring
  rw [hsg] at h
  unfold crraUtility
  have hdiv : ∀ y : ℝ, (y - 1) / (1 - σ)
      = 1 / (1 - σ) * y - 1 / (1 - σ) := fun y => by
    field_simp
    ring
  rw [hdiv, hdiv]
  linarith [h]

/-- **NEGATIVE.** At `σ = 2`, `c = 1` support on `x ≥ 0` fails at
`x = 0`: formula value `1`, support bound `-1`. -/
theorem sigma_gt_one_fails_at_zero_NEGATIVE :
    ¬ ∀ x : ℝ, 0 ≤ x →
      crraUtility 2 x ≤ crraUtility 2 1 + (1 : ℝ) ^ (-2 : ℝ) * (x - 1) := by
  intro h
  have h0 := h 0 le_rfl
  norm_num [crraUtility] at h0

/-- **Non-vacuity witness.** `σ = 2`, `c = 1` interior support. -/
theorem witness_concrete :
    0 < (1 : ℝ) ^ (-2 : ℝ) ∧ ∀ x : ℝ, 0 < x →
      crraUtility 2 x ≤ crraUtility 2 1 + (1 : ℝ) ^ (-2 : ℝ) * (x - 1) :=
  crra_supergradient_general (by norm_num) (by norm_num) one_pos

end CrraGeneralSigma

#print axioms CrraGeneralSigma.crra_supergradient_general
#print axioms CrraGeneralSigma.crra_supergradient_nonneg_domain
#print axioms CrraGeneralSigma.sigma_gt_one_fails_at_zero_NEGATIVE
#print axioms CrraGeneralSigma.witness_concrete
