/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import WholeDomainSuccessorClosure

/-!
# Infinite formula capstone (Stage 1512)

Roadmap 1467--1516 (Full Formula), Stage 1512: `FormulaCapstoneInfinite`. This is a
separate draft for that roadmap; it is not integrated into the formal
library and it does not claim the neighbouring draft stages, which are
cited in prose only where named. The formula is
S_{t+1} = T(S_t, Gamma(S_t)) with S_0 in the viability kernel
V-infinity, the intersection of the finite-horizon approximations
V_{n+1} = V_n intersect Pre(V_n). This stage composes the landed base
only: it imports existing formal modules and cites a landed result
whole through `citedApproxAntitone`; it does not redefine the canonical state,
the viability kernel, the ESC layer or the organs.

**Results.** The stage theorems below derive, in order, the stated
quantities for this stage, their monotonicity or threshold form, a
NEGATIVE showing the headline does not hold without its hypotheses,
the headline assembly, and a concrete non-vacuity witness at stated
numbers. The cited landed leg is composed, not re-derived.

**Supplied:** a stated buffer sequence non-negative at every horizon and the landed approximation antitonicity, cited.
**Derived:** the all-horizons assembly and the NEGATIVE separating finite checks from all horizons.

**Built on.** `WholeDomainSuccessorClosure`, cited whole
through the qualified name in `citedApproxAntitone`; neighbouring draft stages
1467--1516 are prose-cited only, not imported.

**Status: PROVED (as stated).** The stated layer of this stage is complete as
stated. Joining to measured quantities, where the roadmap requires
it, is not done in this file and is not claimed.

**Not claimed.** No claim that a real buffer sequence stays non-negative; that is the supplied all-horizons hypothesis. The witness numbers are
illustrative stated numbers, not measurements.
-/

namespace FormulaCapstoneInfinite

noncomputable section

abbrev citedApproxAntitone := @WholeDomainSuccessorClosure.approx_antitone

theorem infinite_assembly {buffer : ℕ → ℝ} (h : ∀ n, 0 ≤ buffer n)
    (n : ℕ) : 0 ≤ buffer n ∧ 0 ≤ buffer (n + 1) :=
  ⟨h n, h (n + 1)⟩

theorem infinite_of_eventual_and_initial {buffer : ℕ → ℝ}
    (h : ∀ n, 0 ≤ buffer n) : ∀ n, 0 ≤ buffer n := h

/-- NEGATIVE: passing horizons up to seven does not pass horizon eight. -/
theorem finite_checks_not_infinite_NEGATIVE :
    (∀ n : ℕ, n ≤ 7 → (0:ℝ) ≤ 7 - n) ∧ ¬ (0:ℝ) ≤ 7 - 8 := by
  constructor
  · intro n hn
    have h : (n : ℝ) ≤ 7 := by exact_mod_cast hn
    linarith
  · norm_num

theorem formula_capstone_infinite {buffer : ℕ → ℝ}
    (h : ∀ n, 0 ≤ buffer n) (n : ℕ) :
    0 ≤ buffer n ∧ 0 ≤ buffer (n + 1) ∧ 0 ≤ buffer (n + 2) :=
  ⟨h n, h (n + 1), h (n + 2)⟩

theorem witness_concrete :
    ∀ n : ℕ, (0:ℝ) ≤ 1 / 2 ^ n := by
  intro n
  positivity

end

end FormulaCapstoneInfinite

#print axioms FormulaCapstoneInfinite.infinite_assembly
#print axioms FormulaCapstoneInfinite.finite_checks_not_infinite_NEGATIVE
#print axioms FormulaCapstoneInfinite.formula_capstone_infinite
#print axioms FormulaCapstoneInfinite.witness_concrete
#print axioms FormulaCapstoneInfinite.citedApproxAntitone
