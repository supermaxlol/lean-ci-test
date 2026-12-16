/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Shehzad Ahmed
-/
import LucasTransversality

/-!
# Boundary supergradient, NEGATIVE (Stage 1681)

Roadmap closure 1667--1696, Milestone 47, Stage 1681:
`BoundarySupergradientNegative`. Separate draft; not integrated and
not published. Classified BRIDGE by the overlap audit: draft Stage
1634 already proved the corner and log-boundary failures inside the
CRRA stage; this stage collects the boundary of Stage 1680 in one
place and adds the interior kink, separating three distinct
failures -- no finite supergradient at a corner, the log candidate
failing on the Stage 1119 domain `x ≥ 0`, and non-uniqueness (not
non-existence) at an interior kink.

**Results.** `no_supergradient_at_corner_NEGATIVE`: square-root
utility at zero consumption has no finite supergradient.
`log_candidate_fails_at_zero_NEGATIVE`: the interior log
supergradient `1 / c` (Stage 297 `log_sg`, composed here on
`x > 0`) does not satisfy the Stage 1119 inequality on `x ≥ 0`.
`kink_supergradients_interval`: at the interior kink of
`min x 1` every slope in `[0, 1]` is a supergradient, so interior
non-differentiability costs uniqueness, not existence.

**Built on.** Stage 297 `LucasTransversality.log_sg` composed in
proof; Stage 1119's domain `x ≥ 0` is the domain tested.

**Supplied vs derived.**

| Object | Status in this stage |
| --- | --- |
| Utilities `√x`, `log x`, `min x 1`; points `0`, `1` | Supplied exhibits |
| Non-existence at the corner; log failure at `x = 0` | Derived |
| Supergradient interval at the kink | Derived |
| Supergradients for general concave utility at corners | Not claimed; the exhibit shows they can fail |
| A domain change for Stage 1119 to `x > 0` | Not made; named as the log route's price |

**NEGATIVE.** The two NEGATIVEs above are the stage: interiority
in Stage 1680 and the `x ≥ 0` domain in Stage 1119 are both
load-bearing, for different reasons.

**Non-vacuity.** `witness_concrete`: `1 / 2` is a supergradient of
`min x 1` at the kink `x = 1`, and `log_sg` supports log at
`c = 1` on `x > 0`.

**Status: PROVED (BRIDGE).** The boundary of supergradient
existence is exact: corners can have none, log needs a domain
change, kinks have an interval. Stage 1685 therefore keeps
interiority as a hypothesis, honestly.

**Not claimed.** That corners arise in the Class B optimum, or
that they do not; that is interiority of the optimum, still open.
-/

namespace BoundarySupergradientNegative

/-- **NEGATIVE: no supergradient at the corner.** Square-root
utility at zero: at `x = (1 / (d + 1)) ^ 2` the required
inequality fails for every `d ≥ 0`. -/
theorem no_supergradient_at_corner_NEGATIVE :
    ¬ ∃ d : ℝ, 0 ≤ d ∧ ∀ x : ℝ, 0 ≤ x →
        Real.sqrt x ≤ Real.sqrt 0 + d * (x - 0) := by
  rintro ⟨d, hd, h⟩
  have hd1 : (0 : ℝ) < d + 1 := by linarith
  have hpos : (0 : ℝ) < 1 / (d + 1) := div_pos one_pos hd1
  have hx := h ((1 / (d + 1)) ^ 2) (sq_nonneg _)
  rw [Real.sqrt_sq hpos.le, Real.sqrt_zero, sub_zero, zero_add] at hx
  have hfrac : d / (d + 1) < 1 := (div_lt_one hd1).mpr (by linarith)
  have hlt : d * ((1 / (d + 1)) ^ 2) < 1 / (d + 1) := by
    have heq : d * ((1 / (d + 1)) ^ 2)
        = (d / (d + 1)) * (1 / (d + 1)) := by
      field_simp [hd1.ne']
    rw [heq]
    calc (d / (d + 1)) * (1 / (d + 1))
        < 1 * (1 / (d + 1)) := mul_lt_mul_of_pos_right hfrac hpos
      _ = 1 / (d + 1) := one_mul _
  linarith

/-- **Log interior, composed.** Stage 297 `log_sg`: `1 / c`
supports log utility at every `x > 0`. -/
theorem log_supergradient_interior {c : ℝ} (hc : 0 < c) :
    ∀ x : ℝ, 0 < x → Real.log x ≤ Real.log c + 1 / c * (x - c) :=
  fun x hx => LucasTransversality.log_sg x c hx hc

/-- **NEGATIVE: the log candidate fails on the Stage 1119
domain.** At `c = 1`, `x = 0` gives `0 ≤ -1` under the
`Real.log 0 = 0` convention. -/
theorem log_candidate_fails_at_zero_NEGATIVE :
    ¬ ∀ x : ℝ, 0 ≤ x → Real.log x ≤ Real.log 1 + 1 * (x - 1) := by
  intro h
  have h0 := h 0 le_rfl
  simp only [Real.log_zero, Real.log_one] at h0
  norm_num at h0

/-- **Interior kink: existence without uniqueness.** Every slope
in `[0, 1]` supports `min x 1` at the kink `x = 1` on `x ≥ 0`. -/
theorem kink_supergradients_interval {d : ℝ} (hd0 : 0 ≤ d)
    (hd1 : d ≤ 1) :
    ∀ x : ℝ, 0 ≤ x → min x 1 ≤ min 1 1 + d * (x - 1) := by
  intro x _
  rcases le_or_gt x 1 with hx | hx
  · rw [min_eq_left hx, min_self]
    nlinarith [mul_nonneg hd0 (sub_nonneg.mpr hx)]
  · rw [min_eq_right hx.le, min_self]
    nlinarith [mul_nonneg (sub_nonneg.mpr hd1) (sub_nonneg.mpr hx.le)]

/-- **Non-vacuity witness.** Slope `1 / 2` at the kink, and the
log supergradient at `c = 1` on the interior domain. -/
theorem witness_concrete :
    (∀ x : ℝ, 0 ≤ x → min x 1 ≤ min 1 1 + 1 / 2 * (x - 1)) ∧
    (∀ x : ℝ, 0 < x → Real.log x ≤ Real.log 1 + 1 / 1 * (x - 1)) :=
  ⟨kink_supergradients_interval (by norm_num) (by norm_num),
    log_supergradient_interior one_pos⟩

end BoundarySupergradientNegative

#print axioms
  BoundarySupergradientNegative.no_supergradient_at_corner_NEGATIVE
#print axioms
  BoundarySupergradientNegative.log_supergradient_interior
#print axioms
  BoundarySupergradientNegative.log_candidate_fails_at_zero_NEGATIVE
#print axioms
  BoundarySupergradientNegative.kink_supergradients_interval
#print axioms BoundarySupergradientNegative.witness_concrete
