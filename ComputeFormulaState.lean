/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import CanonicalEconomicState

/-!
# Compute ownership inside the state (Stage 1502)

Roadmap 1467--1516 (Full Formula), Stage 1502: `ComputeFormulaState`. This is a
Integrated stage for that roadmap; it is integrated into the formal
library and it does not claim the neighbouring stages, which are
mentioned in prose only where named. The formula is
S_{t+1} = T(S_t, Gamma(S_t)) with S_0 in the viability kernel
V-infinity, the intersection of the finite-horizon approximations
V_{n+1} = V_n intersect Pre(V_n). This stage composes the landed base
only: it imports existing formal modules and wires `bridge_headline` to a landed result; it does not redefine the canonical state,
the viability kernel, the ESC layer or the organs.

**Results.** The stage theorems below derive, in order, the stated
quantities for this stage, their monotonicity or threshold form, a
NEGATIVE showing the headline does not hold without its hypotheses,
the headline assembly, and a concrete non-vacuity witness at stated
numbers. The landed leg is used in the bridge headline, not re-derived.

**Supplied:** stated ordinary capital and stated compute capacity, read through landed accessors in prose.
**Derived:** the compute share bounds and the NEGATIVE.

**Built on.** `CanonicalEconomicState`, wired into the headline; neighbouring stages
1467--1516 are prose-mentioned only, not imported.

**Status: PARTIAL.** Bridge/interface layer only; the headline is wired to the existing theorem named under Built on, and no duplicate scalar stage is claimed. Joining to measured quantities, where the roadmap requires
it, is not done in this file and is not claimed.

**Not claimed.** No claim a new state definition; compute capacity is the landed accessor component, only its share is derived. The witness numbers are
illustrative stated numbers, not measurements.

**Priority 3 fix.** `half_le_computeShare` is the scalar headline. `compute_minority_NEGATIVE` drops `hle : K ≤ Kc` only. `witness_concrete` applies the headline. `bridge_witness` applies `bridge_headline` at the landed witness state. Status remains PARTIAL.
-/


namespace ComputeFormulaState

noncomputable section

/-- Compute share of stated capital plus compute capacity. -/
def computeShare (K Kc : ℝ) : ℝ := Kc / (K + Kc)

/-- Scalar headline: compute capacity at ordinary capital is at least
half the stated total. -/
theorem half_le_computeShare {K Kc : ℝ} (_hK : 0 ≤ K) (_hKc : 0 ≤ Kc)
    (hpos : 0 < K + Kc) (hle : K ≤ Kc) : 1 / 2 ≤ computeShare K Kc := by
  unfold computeShare
  rw [le_div_iff₀ hpos]
  linarith [hle]

/-- NEGATIVE: `hle : K ≤ Kc` is dropped from `half_le_computeShare`.
The sign and positivity hypotheses hold; the half share fails. -/
theorem compute_minority_NEGATIVE :
    (0:ℝ) ≤ 90 ∧ (0:ℝ) ≤ 10 ∧ (0:ℝ) < 90 + 10 ∧ ¬ (90:ℝ) ≤ 10 ∧
    ¬ (1:ℝ) / 2 ≤ computeShare 90 10 := by
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num [computeShare]⟩

/-- Witness: `half_le_computeShare` at stated numbers. -/
theorem witness_concrete :
    (1:ℝ) / 2 ≤ computeShare 50 50 ∧ computeShare 50 50 = 1 / 2 :=
  ⟨half_le_computeShare (by norm_num) (by norm_num) (by norm_num)
      (by norm_num),
    by norm_num [computeShare]⟩

/-- Bridge headline: corollary/instantiation of the existing theorem named in the audit; duplicate scalar content removed. PARTIAL interface only. -/
theorem bridge_headline {I P J : Type*} (sstate : CanonicalEconomicState.State I P J) :
    CanonicalEconomicState.capital sstate = sstate.K ∧ CanonicalEconomicState.computeCapacity sstate = sstate.Kc ∧ CanonicalEconomicState.cash sstate = sstate.stocks.cash ∧ CanonicalEconomicState.reserve sstate = sstate.stocks.reserve :=
  ⟨(CanonicalEconomicState.accessors_eq_fields sstate).1, (CanonicalEconomicState.accessors_eq_fields sstate).2.1, (CanonicalEconomicState.accessors_eq_fields sstate).2.2.1, (CanonicalEconomicState.accessors_eq_fields sstate).2.2.2.1⟩

/-- Bridge witness: `bridge_headline` at the landed witness state. -/
theorem bridge_witness :
    CanonicalEconomicState.capital CanonicalEconomicState.witnessState = CanonicalEconomicState.witnessState.K ∧
    CanonicalEconomicState.computeCapacity CanonicalEconomicState.witnessState = CanonicalEconomicState.witnessState.Kc ∧
    CanonicalEconomicState.cash CanonicalEconomicState.witnessState = CanonicalEconomicState.witnessState.stocks.cash ∧
    CanonicalEconomicState.reserve CanonicalEconomicState.witnessState = CanonicalEconomicState.witnessState.stocks.reserve :=
  bridge_headline CanonicalEconomicState.witnessState

#print axioms ComputeFormulaState.computeShare
#print axioms ComputeFormulaState.compute_minority_NEGATIVE
#print axioms ComputeFormulaState.witness_concrete
#print axioms ComputeFormulaState.bridge_headline

#print axioms ComputeFormulaState.half_le_computeShare
#print axioms ComputeFormulaState.bridge_witness

end

end ComputeFormulaState
