/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Shehzad Ahmed
-/
import ConstrainedShares

/-!
# Normalisation identification (Stage 1678)

Roadmap closure 1667--1696, Milestone 47, Stage 1678:
`NormalisationIdentification`. Separate draft; not integrated and
not published. Classified COMPOSE/BRIDGE by the overlap audit: the
scale fibre is Stage 1318 `kappa_not_identified_on_path`; this stage
constructs the canonical representative of each fibre -- weights
normalised to sum to one -- and proves it is the unique normalised
point of the fibre, which is the form in which patience can be
identified from successor shares.

**Results.** `normalised` divides by the total weight.
`normalised_sum_one`: the representative sums to one.
`saveStep_normalised`: it gives the same saving step as the
original weights. `normalised_unique_in_fibre`: any rescaling of
the weights that also sums to one is the representative, so the
normalisation cuts the Stage 1677 fibre in exactly one point.

**Built on.** Stage 909 `ConstrainedShares.saveStep`, unfolded in
proof; the fibre being cut is Stage 1318
`HouseholdOptimalityBinding.kappa_not_identified_on_path`.

**Supplied vs derived.**

| Object | Status in this stage |
| --- | --- |
| Weights `w` with `∑ i, w i ≠ 0`; shares `x` | Supplied |
| Normalised representative, its sum, its saving step | Derived |
| Uniqueness of the normalised point in the scale fibre | Derived |
| Original level of `w` | Destroyed by normalisation; NEGATIVE |
| That normalised patience equals `par.βi` unnormalised | Not claimed; Stage 1679 |

**NEGATIVE.** `normalisation_loses_level_NEGATIVE`: `(1, 2)` and
`(2, 4)` have the same normalised representative. Normalisation
identifies the fibre, not the level; quoting normalised weights as
patience levels overclaims by exactly the scale.

**Non-vacuity.** `witness_concrete`: `(1, 2)` normalises to
`(1/3, 2/3)`, summing to one.

**Status: PROVED (COMPOSE/BRIDGE).** The canonical representative
exists, is unique in its fibre, and preserves the saving step. The
Stage 1656 `κ` residual is narrowed to: `κ` is identified up to
scale, and exactly identified once a normalisation is imposed --
the level itself still needs Stage 1679's condition.

**Not claimed.** Recovery of unnormalised patience, or that any
equilibrium imposes this normalisation.
-/

namespace NormalisationIdentification

variable {I : Type*} [Fintype I]

/-- Weights normalised to sum to one: the canonical point of the
scale fibre. -/
noncomputable def normalised (w : I → ℝ) : I → ℝ :=
  fun i => w i / ∑ j, w j

/-- The representative sums to one. -/
theorem normalised_sum_one (w : I → ℝ) (hw : (∑ i, w i) ≠ 0) :
    ∑ i, normalised w i = 1 := by
  unfold normalised
  rw [← Finset.sum_div, div_self hw]

/-- The representative gives the same saving step. -/
theorem saveStep_normalised (w x : I → ℝ) (hw : (∑ i, w i) ≠ 0) :
    ConstrainedShares.saveStep (normalised w) x
      = ConstrainedShares.saveStep w x := by
  funext i
  unfold normalised ConstrainedShares.saveStep
  have hsum : (∑ j, w j / (∑ k, w k) * x j)
      = (∑ j, w j * x j) / ∑ k, w k := by
    rw [Finset.sum_div]
    exact Finset.sum_congr rfl fun j _ => by ring
  rw [hsum]
  field_simp
  ring

/-- **Headline.** The normalised point is unique in the fibre: a
rescaling of `w` summing to one is `normalised w`. -/
theorem normalised_unique_in_fibre (w : I → ℝ) {c : ℝ}
    (hw : (∑ i, w i) ≠ 0)
    (hsum : ∑ i, c * w i = 1) :
    (fun i => c * w i) = normalised w := by
  have hc : c = (∑ i, w i)⁻¹ := by
    rw [← Finset.mul_sum] at hsum
    field_simp at hsum ⊢
    linarith [hsum]
  funext i
  unfold normalised
  rw [hc]
  field_simp
  ring

/-- **NEGATIVE.** Normalisation identifies the fibre, not the
level: `(1, 2)` and `(2, 4)` normalise identically. -/
theorem normalisation_loses_level_NEGATIVE :
    normalised (fun i : Fin 2 => if i = 0 then 1 else 2)
      = normalised (fun i : Fin 2 => if i = 0 then 2 else 4) ∧
    (fun i : Fin 2 => if i = 0 then (1 : ℝ) else 2)
      ≠ (fun i : Fin 2 => if i = 0 then 2 else 4) := by
  constructor
  · funext i
    fin_cases i <;>
      simp [normalised, Finset.sum_fin_eq_sum_range,
        Finset.sum_range_succ] <;> norm_num
  · intro h
    have := congrFun h 0
    norm_num at this

/-- **Non-vacuity witness.** `(1, 2)` normalises to `(1/3, 2/3)`. -/
theorem witness_concrete :
    normalised (fun i : Fin 2 => if i = 0 then 1 else 2)
        = (fun i => if i = 0 then 1 / 3 else 2 / 3) ∧
      ∑ i, normalised (fun i : Fin 2 => if i = 0 then 1 else 2) i
        = 1 := by
  refine ⟨?_, normalised_sum_one _ (by
    simp [Finset.sum_fin_eq_sum_range, Finset.sum_range_succ]
    norm_num)⟩
  funext i
  fin_cases i <;>
    simp [normalised, Finset.sum_fin_eq_sum_range,
      Finset.sum_range_succ] <;> norm_num

end NormalisationIdentification

#print axioms NormalisationIdentification.normalised_sum_one
#print axioms NormalisationIdentification.saveStep_normalised
#print axioms NormalisationIdentification.normalised_unique_in_fibre
#print axioms
  NormalisationIdentification.normalisation_loses_level_NEGATIVE
#print axioms NormalisationIdentification.witness_concrete
