/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import EndogenousStationaryConvergence

/-!
# Reproductive equilibrium stability (Stage 1594)

Roadmap TEER 1517--1616, Stage 1594: `ReproductiveEquilibriumStability`. This is a separate
draft in `drafts-1517-1616/`; it is not integrated into the formal
library, not published, and it does not claim the neighbouring TEER
draft stages, which are cited in prose only where named. It composes
the landed base only and redefines no canonical state, viability
kernel, ESC layer, organ, decision architecture or transition.

**Results.** The headline theorem `reproductive_equilibrium_stability` composes the cited landed
leg whole and derives the stage margin threshold alongside it. The
file also proves the margin equivalence, margin monotonicity in the
available quantity, a NEGATIVE showing the threshold fails below the
required quantity, and a concrete non-vacuity witness at stated
numbers. The cited landed leg is composed, not re-derived; where it
already covers part of this stage, this file is a bridge/interface
only and adds no duplicate definition of that part.

**Supplied:** the gap sequence, its limit point, the contraction factor bound, and the exact linear gap step.
**Derived:** the one-step gap contraction at every date, the capacity threshold, and the NEGATIVE.

**Built on.** `EndogenousStationaryConvergence`, cited whole through the exact qualified name
`EndogenousStationaryConvergence.gap_of_step` in `cited_leg`, which the headline theorem applies.
Drafts 1471 (buffer) and 1474 (reconciliation delay) are prose-cited only; no transition is redefined here.

**Status: PARTIAL.** The stated layer of this stage is complete as
stated. The full roadmap result for this stage, including any
measured, simulated, reviewed or published component, is not done
in this file and is not claimed.

**Not claimed.** No claim of local or global stability of the full reproductive equilibrium, nor of convergence from the one-step bound alone. The witness numbers are illustrative
stated numbers, not measurements.
-/

namespace ReproductiveEquilibriumStability

/-- The cited landed leg for this stage, named whole. -/
abbrev cited_leg := @EndogenousStationaryConvergence.gap_of_step

/-- Stage margin: stability capacity available over capacity required. -/
def stabilityMargin (available required : ℝ) : ℝ := available - required

theorem stabilityMargin_nonneg_iff (available required : ℝ) :
    0 ≤ stabilityMargin available required ↔ required ≤ available := by
  unfold stabilityMargin
  constructor <;> intro h <;> linarith

theorem stabilityMargin_mono_available {a₁ a₂ required : ℝ}
    (h : a₁ ≤ a₂) :
    stabilityMargin a₁ required ≤ stabilityMargin a₂ required := by
  unfold stabilityMargin
  linarith

/-- NEGATIVE: below the required quantity the stage margin is
negative, so the headline threshold does not hold without its
hypothesis. -/
theorem stabilityMargin_below_required_NEGATIVE :
    stabilityMargin 3 10 = -7 ∧ stabilityMargin 3 10 < 0 ∧
      ¬ (0 : ℝ) ≤ stabilityMargin 3 10 := by
  unfold stabilityMargin
  norm_num

/-- Headline: the cited landed leg, composed whole, together with
the derived stage margin threshold. -/
theorem reproductive_equilibrium_stability {v : ℕ → ℝ} {L c q available required : ℝ} (hc : |c| ≤ q)
    (hstep : ∀ t : ℕ, v (t + 1) - L = c * (v t - L))
    (hm : required ≤ available) :
    (∀ t : ℕ, |v (t + 1) - L| ≤ q * |v t - L|) ∧
      0 ≤ stabilityMargin available required :=
  ⟨cited_leg hc hstep, (stabilityMargin_nonneg_iff available required).2 hm⟩

theorem witness_concrete :
    stabilityMargin 12 5 = 7 ∧ 0 ≤ stabilityMargin 12 5 ∧ (5 : ℝ) ≤ 12 := by
  unfold stabilityMargin
  norm_num

end ReproductiveEquilibriumStability

#print axioms ReproductiveEquilibriumStability.cited_leg
#print axioms ReproductiveEquilibriumStability.stabilityMargin_nonneg_iff
#print axioms ReproductiveEquilibriumStability.stabilityMargin_mono_available
#print axioms ReproductiveEquilibriumStability.stabilityMargin_below_required_NEGATIVE
#print axioms ReproductiveEquilibriumStability.reproductive_equilibrium_stability
#print axioms ReproductiveEquilibriumStability.witness_concrete
