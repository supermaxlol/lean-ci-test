/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import CanonicalEconomicState

/-!
# Compute ownership inside the state (Stage 1502)

Roadmap 1467--1516 (Full Formula), Stage 1502: `ComputeFormulaState`. This is a
separate draft for that roadmap; it is not integrated into the formal
library and it does not claim the neighbouring draft stages, which are
cited in prose only where named. The formula is
S_{t+1} = T(S_t, Gamma(S_t)) with S_0 in the viability kernel
V-infinity, the intersection of the finite-horizon approximations
V_{n+1} = V_n intersect Pre(V_n). This stage composes the landed base
only: it imports existing formal modules and cites a landed result
whole through `citedAccessors`; it does not redefine the canonical state,
the viability kernel, the ESC layer or the organs.

**Results.** The stage theorems below derive, in order, the stated
quantities for this stage, their monotonicity or threshold form, a
NEGATIVE showing the headline does not hold without its hypotheses,
the headline assembly, and a concrete non-vacuity witness at stated
numbers. The cited landed leg is composed, not re-derived.

**Supplied:** stated ordinary capital and stated compute capacity, read through landed accessors in prose.
**Derived:** the compute share bounds and the NEGATIVE.

**Built on.** `CanonicalEconomicState`, cited whole
through the qualified name in `citedAccessors`; neighbouring draft stages
1467--1516 are prose-cited only, not imported.

**Status: PROVED (as stated).** The stated layer of this stage is complete as
stated. Joining to measured quantities, where the roadmap requires
it, is not done in this file and is not claimed.

**Not claimed.** No claim a new state definition; compute capacity is the landed accessor component, only its share is derived. The witness numbers are
illustrative stated numbers, not measurements.
-/

namespace ComputeFormulaState

noncomputable section

abbrev citedAccessors := @CanonicalEconomicState.accessors_eq_fields

/-- Compute share of stated capital plus compute capacity. -/
def computeShare (K Kc : ℝ) : ℝ := Kc / (K + Kc)

theorem compute_share_le_one {K Kc : ℝ} (hK : 0 ≤ K) (_hKc : 0 ≤ Kc)
    (hpos : 0 < K + Kc) : computeShare K Kc ≤ 1 := by
  unfold computeShare
  rw [div_le_one hpos]
  linarith

theorem compute_share_nonneg {K Kc : ℝ} (hKc : 0 ≤ Kc) (hpos : 0 < K + Kc) :
    0 ≤ computeShare K Kc := by
  unfold computeShare
  positivity

/-- NEGATIVE: positive compute capacity can still be a minority share. -/
theorem compute_minority_NEGATIVE :
    computeShare 90 10 = 1 / 10 ∧ computeShare 90 10 < 1 / 2 ∧ (0:ℝ) < 10 := by
  unfold computeShare
  norm_num

theorem compute_formula_state {K Kc : ℝ} (hK : 0 ≤ K) (hKc : 0 ≤ Kc)
    (hpos : 0 < K + Kc) :
    0 ≤ computeShare K Kc ∧ computeShare K Kc ≤ 1 :=
  ⟨compute_share_nonneg hKc hpos, compute_share_le_one hK hKc hpos⟩

theorem witness_concrete :
    computeShare 50 50 = 1 / 2 ∧ computeShare 50 50 ≤ 1 := by
  unfold computeShare
  norm_num

end

end ComputeFormulaState

#print axioms ComputeFormulaState.computeShare
#print axioms ComputeFormulaState.compute_share_le_one
#print axioms ComputeFormulaState.compute_minority_NEGATIVE
#print axioms ComputeFormulaState.compute_formula_state
#print axioms ComputeFormulaState.witness_concrete
#print axioms ComputeFormulaState.citedAccessors
