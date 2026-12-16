/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import StochasticEconomy

/-!
# Stochastic reproductive viability (Stage 1601)

Roadmap TEER 1517--1616, Stage 1601: `StochasticReproductiveViability`. This is a separate
draft in `drafts-1517-1616/`; it is not integrated into the formal
library, not published, and it does not claim the neighbouring TEER
draft stages, which are cited in prose only where named. It composes
the landed base only and redefines no canonical state, viability
kernel, ESC layer, organ, decision architecture or transition.

**Results.** The headline theorem `stochastic_reproductive_viability` composes the cited landed
leg whole and derives the stage margin threshold alongside it. The
file also proves the margin equivalence, margin monotonicity in the
available quantity, a NEGATIVE showing the threshold fails below the
required quantity, and a concrete non-vacuity witness at stated
numbers. The cited landed leg is composed, not re-derived; where it
already covers part of this stage, this file is a bridge/interface
only and adds no duplicate definition of that part.

**Supplied:** a stochastic transition kernel, two state-contingent quantities ordered state by state, a state, and the reserve quantities.
**Derived:** monotonicity of the expected quantity, the reserve threshold, and the NEGATIVE.

**Built on.** `StochasticEconomy`, cited whole through the exact qualified name
`StochasticEconomy.expect_mono` in `cited_leg`, which the headline theorem applies.
Draft 1500 (stochastic kernel) is prose-cited only; no stochastic kernel is redefined here.

**Status: PARTIAL.** The stated layer of this stage is complete as
stated. The full roadmap result for this stage, including any
measured, simulated, reviewed or published component, is not done
in this file and is not claimed.

**Not claimed.** No claim of state-contingent reproductive viability under production, financial or institutional shocks; only the cited expectation monotonicity is composed. The witness numbers are illustrative
stated numbers, not measurements.
-/

namespace StochasticReproductiveViability

/-- The cited landed leg for this stage, named whole. -/
abbrev cited_leg := @StochasticEconomy.expect_mono

/-- Stage margin: reserve available over reserve required. -/
def stochasticBuffer (available required : ℝ) : ℝ := available - required

theorem stochasticBuffer_nonneg_iff (available required : ℝ) :
    0 ≤ stochasticBuffer available required ↔ required ≤ available := by
  unfold stochasticBuffer
  constructor <;> intro h <;> linarith

theorem stochasticBuffer_mono_available {a₁ a₂ required : ℝ}
    (h : a₁ ≤ a₂) :
    stochasticBuffer a₁ required ≤ stochasticBuffer a₂ required := by
  unfold stochasticBuffer
  linarith

/-- NEGATIVE: below the required quantity the stage margin is
negative, so the headline threshold does not hold without its
hypothesis. -/
theorem stochasticBuffer_below_required_NEGATIVE :
    stochasticBuffer 3 10 = -7 ∧ stochasticBuffer 3 10 < 0 ∧
      ¬ (0 : ℝ) ≤ stochasticBuffer 3 10 := by
  unfold stochasticBuffer
  norm_num

/-- Headline: the cited landed leg, composed whole, together with
the derived stage margin threshold. -/
theorem stochastic_reproductive_viability {S : Type*} [Fintype S] {P : S → S → ℝ}
    (hP : StochasticEconomy.Stochastic P) {f g : S → ℝ}
    (h : ∀ s, f s ≤ g s) (s : S) {available required : ℝ}
    (hm : required ≤ available) :
    StochasticEconomy.expect P f s ≤ StochasticEconomy.expect P g s ∧
      0 ≤ stochasticBuffer available required :=
  ⟨cited_leg hP h s, (stochasticBuffer_nonneg_iff available required).2 hm⟩

theorem witness_concrete :
    stochasticBuffer 12 5 = 7 ∧ 0 ≤ stochasticBuffer 12 5 ∧ (5 : ℝ) ≤ 12 := by
  unfold stochasticBuffer
  norm_num

end StochasticReproductiveViability

#print axioms StochasticReproductiveViability.cited_leg
#print axioms StochasticReproductiveViability.stochasticBuffer_nonneg_iff
#print axioms StochasticReproductiveViability.stochasticBuffer_mono_available
#print axioms StochasticReproductiveViability.stochasticBuffer_below_required_NEGATIVE
#print axioms StochasticReproductiveViability.stochastic_reproductive_viability
#print axioms StochasticReproductiveViability.witness_concrete
