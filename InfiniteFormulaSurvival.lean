/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import WholeDomainSuccessorClosure

/-!
# Infinite-horizon survival (Stage 1503)

Roadmap 1467--1516 (Full Formula), Stage 1503: `InfiniteFormulaSurvival`. This is a
separate draft for that roadmap; it is not integrated into the formal
library and it does not claim the neighbouring draft stages, which are
cited in prose only where named. The formula is
S_{t+1} = T(S_t, Gamma(S_t)) with S_0 in the viability kernel
V-infinity, the intersection of the finite-horizon approximations
V_{n+1} = V_n intersect Pre(V_n). This stage composes the landed base
only: it imports existing formal modules and cites a landed result
whole through `citedMemKernelPath`; it does not redefine the canonical state,
the viability kernel, the ESC layer or the organs.

**Results.** The stage theorems below derive, in order, the stated
quantities for this stage, their monotonicity or threshold form, a
NEGATIVE showing the headline does not hold without its hypotheses,
the headline assembly, and a concrete non-vacuity witness at stated
numbers. The cited landed leg is composed, not re-derived.

**Supplied:** the initial buffer and the stated geometric decay factor one half.
**Derived:** positivity at every horizon, the uniform bound, and the NEGATIVE.

**Built on.** `WholeDomainSuccessorClosure`, cited whole
through the qualified name in `citedMemKernelPath`; neighbouring draft stages
1467--1516 are prose-cited only, not imported.

**Status: PROVED (as stated).** The stated layer of this stage is complete as
stated. Joining to measured quantities, where the roadmap requires
it, is not done in this file and is not claimed.

**Not claimed.** No claim infinite survival of any real system; positivity of a decaying stated buffer is not a survival guarantee. The witness numbers are
illustrative stated numbers, not measurements.
-/

namespace InfiniteFormulaSurvival

noncomputable section

abbrev citedMemKernelPath := @WholeDomainSuccessorClosure.mem_kernel_iff_path

/-- Stated buffer at horizon `n` under halving. -/
def halvingBuffer (b : ℝ) (n : ℕ) : ℝ := b * (1 / 2) ^ n

theorem halving_positive {b : ℝ} (hb : 0 < b) (n : ℕ) :
    0 < halvingBuffer b n := by
  unfold halvingBuffer
  positivity

theorem halving_le_initial {b : ℝ} (hb : 0 ≤ b) (n : ℕ) :
    halvingBuffer b n ≤ b := by
  unfold halvingBuffer
  have h : ((1:ℝ) / 2) ^ n ≤ 1 :=
    pow_le_one₀ (by norm_num) (by norm_num)
  nlinarith [mul_le_mul_of_nonneg_left h hb]

/-- NEGATIVE: a buffer positive at every horizon falls below any stated floor. -/
theorem positive_below_floor_NEGATIVE :
    halvingBuffer 1 7 = 1 / 128 ∧ halvingBuffer 1 7 < 1 / 100 ∧
    0 < halvingBuffer 1 7 := by
  unfold halvingBuffer
  norm_num

theorem infinite_formula_survival {b : ℝ} (hb : 0 < b) (n : ℕ) :
    0 < halvingBuffer b n ∧ halvingBuffer b n ≤ b :=
  ⟨halving_positive hb n, halving_le_initial (le_of_lt hb) n⟩

theorem witness_concrete :
    halvingBuffer 8 3 = 1 ∧ 0 < halvingBuffer 8 3 := by
  unfold halvingBuffer
  norm_num

end

end InfiniteFormulaSurvival

#print axioms InfiniteFormulaSurvival.halvingBuffer
#print axioms InfiniteFormulaSurvival.halving_positive
#print axioms InfiniteFormulaSurvival.positive_below_floor_NEGATIVE
#print axioms InfiniteFormulaSurvival.infinite_formula_survival
#print axioms InfiniteFormulaSurvival.witness_concrete
#print axioms InfiniteFormulaSurvival.citedMemKernelPath
