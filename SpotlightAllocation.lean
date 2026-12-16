/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import AllocationVote

/-!
# Spotlight allocation (Stage 1480)

Full Formula roadmap 1467--1516, Stage 1480: `SpotlightAllocation`. Separate
draft, not integrated into the formal library. It composes the
existing base named under Built on; it does not redefine the state,
the viability kernel, ESC settlement, or any organ. Where this layer
overlaps a landed result, that result is cited as a bridge leg
(`cited_leg`), not re-derived. The formula reading is
S_{t+1} = T(S_t, Gamma(S_t)) with S_0 in the viability kernel;
this stage proves only the stated scalar layer of that reading.

**Results.**

* `allocatedAmount`
* `allocated_mono_value`
* `ranking_preserved`
* `zero_weight_allocates_nothing_NEGATIVE`
* `headline`
* `witness_concrete`
* `cited_leg`

The NEGATIVE and the concrete witness are among the results above;
`headline` joins the principal bound or criterion with its companion.

**Supplied:** the spotlight weight, the salience factor and the candidate values.
**Derived:** the allocated amount, ranking preservation, and the NEGATIVE.

**Built on.** `AllocationVote`: `same_ranking`, `unanimous_opt`, `state_dominance`. Allocation ranking preservation below composes `same_ranking`; no allocation rule is redefined.

**Status: PARTIAL.** The stated-numbers layer above is complete as
stated. Not yet joined: the full kernel dynamics over the imported
state, the empirical measurement of the supplied quantities, and the
neighbouring Full Formula stages, which are prose-cited only and not
imported here.

**Not claimed.** No claim that spotlight weights are measured attention, or an empirical allocation claim. Witness numbers are stated
numbers, not measurements.
-/

namespace SpotlightAllocation

noncomputable section

def allocatedAmount (weight : ℝ) (value : ℝ) : ℝ := weight * value

theorem allocated_mono_value (weight : ℝ) (value : ℝ) (value' : ℝ)
    (h1 : 0 ≤ weight) (h2 : value ≤ value') :
    allocatedAmount weight value ≤ allocatedAmount weight value' := by
  unfold allocatedAmount
  exact mul_le_mul_of_nonneg_left h2 h1

theorem ranking_preserved {weight : ℝ} {salience : ℝ}
    {value : ℝ} {value' : ℝ}
    (h1 : 0 < weight) (h2 : 0 < salience) :
    weight * salience * value ≤ weight * salience * value' ↔
      value ≤ value' :=
  AllocationVote.same_ranking h1 h2

/-- NEGATIVE: zero spotlight weight allocates nothing, however large
the value. -/
theorem zero_weight_allocates_nothing_NEGATIVE :
    allocatedAmount 0 100 = 0 ∧ ¬ 0 < allocatedAmount 0 100 := by
  unfold allocatedAmount; norm_num

theorem headline (weight : ℝ) (value : ℝ) (value' : ℝ)
    (h1 : 0 ≤ weight) (h2 : value ≤ value') :
    allocatedAmount weight value ≤ allocatedAmount weight value' ∧
    allocatedAmount 0 value = 0 :=
  ⟨allocated_mono_value weight value value' h1 h2, by
    unfold allocatedAmount; ring⟩

theorem witness_concrete : allocatedAmount (1 / 4) 8 = 2 := by
  unfold allocatedAmount; norm_num

/-- Cited landed leg: `AllocationVote.same_ranking`. -/
theorem cited_leg {w : ℝ} {ρ : ℝ} {V : ℝ} {V' : ℝ}
    (hw : 0 < w) (hρ : 0 < ρ) :
    w * ρ * V ≤ w * ρ * V' ↔ V ≤ V' :=
  AllocationVote.same_ranking hw hρ

#print axioms SpotlightAllocation.allocatedAmount
#print axioms SpotlightAllocation.allocated_mono_value
#print axioms SpotlightAllocation.ranking_preserved
#print axioms SpotlightAllocation.zero_weight_allocates_nothing_NEGATIVE
#print axioms SpotlightAllocation.headline
#print axioms SpotlightAllocation.witness_concrete
#print axioms SpotlightAllocation.cited_leg

end

end SpotlightAllocation
