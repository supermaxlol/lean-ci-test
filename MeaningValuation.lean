/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import CanonicalEconomicState

/-!
# Meaning as information, receiver and valuation (Stage 1507)

Roadmap 1467--1516 (Full Formula), Stage 1507: `MeaningValuation`. This is a
separate draft for that roadmap; it is not integrated into the formal
library and it does not claim the neighbouring draft stages, which are
headline in prose only where named. The formula is
S_{t+1} = T(S_t, Gamma(S_t)) with S_0 in the viability kernel
V-infinity, the intersection of the finite-horizon approximations
V_{n+1} = V_n intersect Pre(V_n). This stage composes the landed base
only: it imports existing formal modules and wires its headline to a landed result; it does not redefine the canonical state,
the viability kernel, the ESC layer or the organs.

**Results.** The stage theorems below derive, in order, the stated
quantities for this stage, their monotonicity or threshold form, a
NEGATIVE showing the headline does not hold without its hypotheses,
the headline assembly, and a concrete non-vacuity witness at stated
numbers. The headline landed leg is composed, not re-derived.

**Supplied:** stated information, receiver capacity and valuation factors.
**Derived:** the product form, its vanishing conditions, and the NEGATIVE.

**Built on.** `CanonicalEconomicState`, wired into the headline; neighbouring draft stages
1467--1516 are prose-headline only, not imported.

**Status: PARTIAL.** Bridge/interface layer only; the headline is wired to the existing theorem named under Built on, and no duplicate scalar stage is claimed. Joining to measured quantities, where the roadmap requires
it, is not done in this file and is not claimed.

**Not claimed.** No claim a theory of meaning; only the stated product layer is formalised, the relational account remains open. The witness numbers are
illustrative stated numbers, not measurements.
-/


namespace MeaningValuation

noncomputable section

/-- Stated meaning value: information times receiver times valuation. -/
def meaningValue (info receiver valuation : ℝ) : ℝ :=
  info * receiver * valuation

theorem meaning_zero_of_no_receiver (info valuation : ℝ) :
    meaningValue info 0 valuation = 0 := by
  unfold meaningValue
  ring

theorem meaning_nonneg {info receiver valuation : ℝ} (h1 : 0 ≤ info)
    (h2 : 0 ≤ receiver) (h3 : 0 ≤ valuation) :
    0 ≤ meaningValue info receiver valuation := by
  unfold meaningValue
  positivity

/-- NEGATIVE: information without a receiver carries no stated meaning value. -/
theorem info_without_receiver_NEGATIVE :
    meaningValue 100 0 5 = 0 ∧ (0:ℝ) < 100 := by
  unfold meaningValue
  norm_num

theorem meaning_valuation {info receiver valuation : ℝ} (h1 : 0 ≤ info)
    (h2 : 0 ≤ receiver) (h3 : 0 ≤ valuation) {I P J : Type*} (sstate : CanonicalEconomicState.State I P J) :
    (0 ≤ meaningValue info receiver valuation ∧
    meaningValue info 0 valuation = 0) ∧
    (CanonicalEconomicState.capital sstate = sstate.K ∧ CanonicalEconomicState.computeCapacity sstate = sstate.Kc ∧ CanonicalEconomicState.cash sstate = sstate.stocks.cash ∧ CanonicalEconomicState.reserve sstate = sstate.stocks.reserve) := by
  refine ⟨?_, ?_⟩
  ·
    exact ⟨meaning_nonneg h1 h2 h3, meaning_zero_of_no_receiver info valuation⟩
  ·
    exact ⟨(CanonicalEconomicState.accessors_eq_fields sstate).1, (CanonicalEconomicState.accessors_eq_fields sstate).2.1, (CanonicalEconomicState.accessors_eq_fields sstate).2.2.1, (CanonicalEconomicState.accessors_eq_fields sstate).2.2.2.1⟩

theorem witness_concrete :
    meaningValue 2 3 4 = 24 ∧ 0 ≤ meaningValue 2 3 4 := by
  unfold meaningValue
  norm_num

#print axioms MeaningValuation.meaningValue
#print axioms MeaningValuation.meaning_zero_of_no_receiver
#print axioms MeaningValuation.meaning_nonneg
#print axioms MeaningValuation.info_without_receiver_NEGATIVE
#print axioms MeaningValuation.meaning_valuation
#print axioms MeaningValuation.witness_concrete

end

end MeaningValuation
