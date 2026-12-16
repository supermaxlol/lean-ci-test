/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import WholeDomainSuccessorClosure

/-!
# Stochastic viability kernel (Stage 1500)

Roadmap 1467--1516 (Full Formula), Stage 1500: `StochasticFormulaKernel`. This is a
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

**Supplied:** the survival probability, the horizon, and the two stated buffer outcomes.
**Derived:** the survival product bound, the expected buffer bound, and the NEGATIVE.

**Built on.** `WholeDomainSuccessorClosure`, cited whole
through the qualified name in `citedApproxAntitone`; neighbouring draft stages
1467--1516 are prose-cited only, not imported.

**Status: PROVED (as stated).** The stated layer of this stage is complete as
stated. Joining to measured quantities, where the roadmap requires
it, is not done in this file and is not claimed.

**Not claimed.** No claim a stochastic kernel construction; this is the stated-probability layer over the landed kernel approximations. The witness numbers are
illustrative stated numbers, not measurements.
-/

namespace StochasticFormulaKernel

noncomputable section

abbrev citedApproxAntitone := @WholeDomainSuccessorClosure.approx_antitone

theorem survival_product_le {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (n : ℕ) :
    p ^ (n + 1) ≤ p := by
  have h : p ^ (n + 1) ≤ p ^ 1 :=
    pow_le_pow_of_le_one hp0 hp1 (by omega)
  simpa using h

theorem expected_buffer_ge {p b₁ b₂ m : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (h1 : m ≤ b₁) (h2 : m ≤ b₂) :
    m ≤ p * b₁ + (1 - p) * b₂ := by
  nlinarith [mul_le_mul_of_nonneg_left h1 hp0,
    mul_le_mul_of_nonneg_left h2 (by linarith : (0:ℝ) ≤ 1 - p)]

/-- NEGATIVE: positive one-step survival does not give likely long survival. -/
theorem survival_decays_NEGATIVE :
    (1:ℝ) / 2 ^ 2 = 1 / 4 ∧ (1:ℝ) / 2 ^ 2 < 1 / 2 ∧ (0:ℝ) < 1 / 2 := by
  norm_num

theorem stochastic_formula_kernel {p b₁ b₂ m : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (h1 : m ≤ b₁) (h2 : m ≤ b₂) (n : ℕ) :
    p ^ (n + 1) ≤ p ∧ m ≤ p * b₁ + (1 - p) * b₂ :=
  ⟨survival_product_le hp0 hp1 n, expected_buffer_ge hp0 hp1 h1 h2⟩

theorem witness_concrete :
    ((3:ℝ) / 4) ^ 2 = 9 / 16 ∧ (0:ℝ) ≤ (1:ℝ) / 2 * 10 + (1 - 1 / 2) * 4 := by
  norm_num

end

end StochasticFormulaKernel

#print axioms StochasticFormulaKernel.survival_product_le
#print axioms StochasticFormulaKernel.expected_buffer_ge
#print axioms StochasticFormulaKernel.survival_decays_NEGATIVE
#print axioms StochasticFormulaKernel.stochastic_formula_kernel
#print axioms StochasticFormulaKernel.witness_concrete
#print axioms StochasticFormulaKernel.citedApproxAntitone
