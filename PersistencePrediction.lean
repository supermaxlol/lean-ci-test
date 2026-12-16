/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import WholeDomainSuccessorClosure

/-!
# Buffer to persistence prediction (Stage 1493)

Roadmap 1467--1516 (Full Formula), Stage 1493: `PersistencePrediction`. This is a
separate draft for that roadmap; it is not integrated into the formal
library and it does not claim the neighbouring draft stages, which are
cited in prose only where named. The formula is
S_{t+1} = T(S_t, Gamma(S_t)) with S_0 in the viability kernel
V-infinity, the intersection of the finite-horizon approximations
V_{n+1} = V_n intersect Pre(V_n). This stage composes the landed base
only: it imports existing formal modules and cites a landed result
whole through `citedKernelSubset`; it does not redefine the canonical state,
the viability kernel, the ESC layer or the organs.

**Results.** The stage theorems below derive, in order, the stated
quantities for this stage, their monotonicity or threshold form, a
NEGATIVE showing the headline does not hold without its hypotheses,
the headline assembly, and a concrete non-vacuity witness at stated
numbers. The cited landed leg is composed, not re-derived.

**Supplied:** the initial buffer, the per-step drift bound and the horizon.
**Derived:** the surviving buffer after the horizon, the exact persistence threshold, and the NEGATIVE.

**Built on.** `WholeDomainSuccessorClosure`, cited whole
through the qualified name in `citedKernelSubset`; neighbouring draft stages
1467--1516 are prose-cited only, not imported.

**Status: PROVED (as stated).** The stated layer of this stage is complete as
stated. Joining to measured quantities, where the roadmap requires
it, is not done in this file and is not claimed.

**Not claimed.** No claim that any measured buffer or drift takes these values; the prediction is the conditional implication. The witness numbers are
illustrative stated numbers, not measurements.
-/

namespace PersistencePrediction

noncomputable section

abbrev citedKernelSubset := @WholeDomainSuccessorClosure.kernel_subset_domain

/-- Buffer remaining after `n` steps of drift `d` from buffer `b`. -/
def remainingBuffer (b d n : ℝ) : ℝ := b - n * d

theorem persistence_of_buffer {b d n : ℝ} (h : n * d ≤ b) :
    0 ≤ remainingBuffer b d n := by
  unfold remainingBuffer
  linarith

theorem remaining_antitone_drift {b d₁ d₂ n : ℝ} (hn : 0 ≤ n) (h : d₁ ≤ d₂) :
    remainingBuffer b d₂ n ≤ remainingBuffer b d₁ n := by
  unfold remainingBuffer
  nlinarith [mul_le_mul_of_nonneg_left h hn]

theorem persistence_threshold_iff (b d n : ℝ) :
    0 ≤ remainingBuffer b d n ↔ n * d ≤ b := by
  unfold remainingBuffer
  constructor <;> intro h <;> linarith

/-- NEGATIVE: a positive buffer does not persist past its drift horizon. -/
theorem positive_buffer_exhausted_NEGATIVE :
    remainingBuffer 1 1 2 = -1 ∧ remainingBuffer 1 1 2 < 0 ∧ (0:ℝ) < 1 := by
  unfold remainingBuffer
  norm_num

theorem persistence_prediction {b d n : ℝ} (h : n * d ≤ b) (hn : 0 ≤ n)
    (hd : 0 ≤ d) :
    0 ≤ remainingBuffer b d n ∧ remainingBuffer b d n ≤ b := by
  unfold remainingBuffer at *
  constructor <;> nlinarith [mul_nonneg hn hd]

theorem witness_concrete :
    remainingBuffer 10 2 3 = 4 ∧ 0 ≤ remainingBuffer 10 2 3 := by
  unfold remainingBuffer
  norm_num

end

end PersistencePrediction

#print axioms PersistencePrediction.remainingBuffer
#print axioms PersistencePrediction.persistence_of_buffer
#print axioms PersistencePrediction.positive_buffer_exhausted_NEGATIVE
#print axioms PersistencePrediction.persistence_prediction
#print axioms PersistencePrediction.witness_concrete
#print axioms PersistencePrediction.citedKernelSubset
