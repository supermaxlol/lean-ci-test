/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import TatonnementStability

/-!
# ReproductiveEquilibriumStability (Stage 1594)

TEER roadmap 1517--1616, Stage 1594: `ReproductiveEquilibriumStability`. Separate draft, not
integrated into the formal library. Overlap-audit class:
BRIDGE (EXTENDS/NEW in audit). It does not redefine the canonical state, the viability
kernel, ESC settlement, ownership rights, organs, or Gamma.

**Headline.** `reproductive_equilibrium_stability` is wired directly to the audit-named existing
theorem `TatonnementStability.tatonnement_distance_antitone` (imported from `TatonnementStability`): it applies that theorem to
the same objects and derives the antitone distance bound at two dates. There is no token cited leg
and no conjunction with an unrelated scalar margin.
Note: audit namespace corrected: theorem lives in namespace TatonnementStability.
**Scalar layer.** Kept as the stage interface quantity with its criterion theorems; it is a stated-number layer, not derived from the imported objects, and the headline does not depend on it.
The NEGATIVE is the boundary/failure case at explicit numbers and
`witness_concrete` is the non-vacuity witness at stated numbers.

**Results.** `stabilityMargin`, `stabilityMargin_nonneg_iff`, `stabilityMargin_mono_available`, `stabilityMargin_below_required_NEGATIVE`, `reproductive_equilibrium_stability`, `witness_concrete`.

**Supplied:** the hypotheses of `TatonnementStability.tatonnement_distance_antitone` and the stated numbers in
the NEGATIVE/witness. **Derived:** the headline corollary above.

**Built on.** `TatonnementStability`: `TatonnementStability.tatonnement_distance_antitone`, applied in `reproductive_equilibrium_stability`.

**Status: PARTIAL.** The bridge/interface layer above is complete as
stated. Not yet joined: derivation of the scalar interface quantities
from the canonical economy, the full roadmap dynamics, and empirical
measurement. 

**Not claimed.** No new proof of `TatonnementStability.tatonnement_distance_antitone`, no measured-economy claim,
and no claim that the stated witness numbers are measurements.
-/

namespace ReproductiveEquilibriumStability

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

/-- Headline bridge/interface corollary: applies `TatonnementStability.tatonnement_distance_antitone` to the
same objects and derives the statement instantiated whole (type inferred from the audit theorem, avoiding a lambda in the copied statement). -/
theorem reproductive_equilibrium_stability {S : Type*} [inst : Fintype S] (z : (S → ℝ) → S → ℝ) (pstar : S → ℝ) (p : ℝ → S → ℝ) (h1 : (∀ (q : S → ℝ), ∑ s, q s * z q s = 0)) (h2 : (∀ (q q' : S → ℝ), ∑ s, q s * z q' s ≤ 0 → z q' ≠ z q → 0 < ∑ s, q' s * z q s)) (h3 : (∀ (s : S), z pstar s = 0)) (h4 : (∀ (t : ℝ) (s : S), HasDerivAt (flip p s) (z (p t) s) t)) :
    ∀ a b : ℝ, a ≤ b → TatonnementStability.dist2 pstar (p b) ≤ TatonnementStability.dist2 pstar (p a) := by
  intro a b hab
  exact @TatonnementStability.tatonnement_distance_antitone S inst z h1 h2 pstar h3 p h4 a b hab
theorem witness_concrete :
    stabilityMargin 12 5 = 7 ∧ 0 ≤ stabilityMargin 12 5 ∧ (5 : ℝ) ≤ 12 := by
  unfold stabilityMargin
  norm_num

end ReproductiveEquilibriumStability

#print axioms ReproductiveEquilibriumStability.stabilityMargin
#print axioms ReproductiveEquilibriumStability.stabilityMargin_nonneg_iff
#print axioms ReproductiveEquilibriumStability.stabilityMargin_mono_available
#print axioms ReproductiveEquilibriumStability.stabilityMargin_below_required_NEGATIVE
#print axioms ReproductiveEquilibriumStability.reproductive_equilibrium_stability
#print axioms ReproductiveEquilibriumStability.witness_concrete
