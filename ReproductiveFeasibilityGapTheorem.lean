/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import ViabilityForever

/-!
# ReproductiveFeasibilityGapTheorem (Stage 1595)

TEER roadmap 1517--1616, Stage 1595: `ReproductiveFeasibilityGapTheorem`. Separate draft, not
integrated into the formal library. Overlap-audit class:
BRIDGE (EXTENDS/NEW in audit). It does not redefine the canonical state, the viability
kernel, ESC settlement, ownership rights, organs, or Gamma.

**Headline.** `reproductive_feasibility_gap_theorem` is wired directly to the audit-named existing
theorem `ViabilityForever.shock_below_upkeep_kills_forever` (imported from `ViabilityForever`): it applies that theorem to
the same objects and derives the quantified statement, instantiated whole. There is no token cited leg
and no conjunction with an unrelated scalar margin.

**Scalar layer.** Kept as the stage interface quantity with its criterion theorems; it is a stated-number layer, not derived from the imported objects, and the headline does not depend on it.
The NEGATIVE is the boundary/failure case at explicit numbers and
`witness_concrete` is the non-vacuity witness at stated numbers.

**Results.** `feasibilityGapMargin`, `feasibilityGapMargin_nonneg_iff`, `feasibilityGapMargin_mono_available`, `feasibilityGapMargin_below_required_NEGATIVE`, `reproductive_feasibility_gap_theorem`, `witness_concrete`.

**Supplied:** the hypotheses of `ViabilityForever.shock_below_upkeep_kills_forever` and the stated numbers in
the NEGATIVE/witness. **Derived:** the headline corollary above.

**Built on.** `ViabilityForever`: `ViabilityForever.shock_below_upkeep_kills_forever`, applied in `reproductive_feasibility_gap_theorem`.

**Status: PARTIAL.** The bridge/interface layer above is complete as
stated. Not yet joined: derivation of the scalar interface quantities
from the canonical economy, the full roadmap dynamics, and empirical
measurement. 

**Not claimed.** No new proof of `ViabilityForever.shock_below_upkeep_kills_forever`, no measured-economy claim,
and no claim that the stated witness numbers are measurements.
-/

namespace ReproductiveFeasibilityGapTheorem

/-- Stage margin: reproductive capacity available over capacity required. -/
def feasibilityGapMargin (available required : ℝ) : ℝ := available - required

theorem feasibilityGapMargin_nonneg_iff (available required : ℝ) :
    0 ≤ feasibilityGapMargin available required ↔ required ≤ available := by
  unfold feasibilityGapMargin
  constructor <;> intro h <;> linarith

theorem feasibilityGapMargin_mono_available {a₁ a₂ required : ℝ}
    (h : a₁ ≤ a₂) :
    feasibilityGapMargin a₁ required ≤ feasibilityGapMargin a₂ required := by
  unfold feasibilityGapMargin
  linarith

/-- NEGATIVE: below the required quantity the stage margin is
negative, so the headline threshold does not hold without its
hypothesis. -/
theorem feasibilityGapMargin_below_required_NEGATIVE :
    feasibilityGapMargin 3 10 = -7 ∧ feasibilityGapMargin 3 10 < 0 ∧
      ¬ (0 : ℝ) ≤ feasibilityGapMargin 3 10 := by
  unfold feasibilityGapMargin
  norm_num

/-- Headline bridge/interface corollary: applies `ViabilityForever.shock_below_upkeep_kills_forever` to the
same objects and derives the quantified statement, instantiated whole. -/
theorem reproductive_feasibility_gap_theorem {b : ComputeFirmBudgetPath.Budget} {Kc I δw δr δo : ℕ → ℝ} {Clearing : ℕ → Prop} {q B : ℝ} (h1 : (∀ (t : ℕ), Kc (t + 1) = (1 - (δw t + δr t + δo t)) * Kc t + I t)) (h2 : (∀ (t : ℕ), b.capex t = q * I t)) (h3 : 0 ≤ q) (h4 : (∀ (t : ℕ), b.financeIn t = 0 ∧ b.distributions t = 0)) :
    ∀ {s : ℝ}, 0 < s → ∀ (t₀ : ℕ), (∀ t ≥ t₀, s ≤ ComputeProjectViabilityPath.netUpkeep b Kc δw δr δo q t) → ∃ T, ¬ComputeProjectViabilityPath.Viable b Kc I δw δr δo Clearing B (t₀ + T) ∧ b.cash t₀ + q * (Kc t₀ - B) < ↑T * s :=
  (@ViabilityForever.shock_below_upkeep_kills_forever b Kc I δw δr δo Clearing q B h1 h2 h3 h4)

theorem witness_concrete :
    feasibilityGapMargin 12 5 = 7 ∧ 0 ≤ feasibilityGapMargin 12 5 ∧ (5 : ℝ) ≤ 12 := by
  unfold feasibilityGapMargin
  norm_num

end ReproductiveFeasibilityGapTheorem

#print axioms ReproductiveFeasibilityGapTheorem.feasibilityGapMargin
#print axioms ReproductiveFeasibilityGapTheorem.feasibilityGapMargin_nonneg_iff
#print axioms ReproductiveFeasibilityGapTheorem.feasibilityGapMargin_mono_available
#print axioms ReproductiveFeasibilityGapTheorem.feasibilityGapMargin_below_required_NEGATIVE
#print axioms ReproductiveFeasibilityGapTheorem.reproductive_feasibility_gap_theorem
#print axioms ReproductiveFeasibilityGapTheorem.witness_concrete
