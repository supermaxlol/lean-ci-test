/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import BufferStarvation

/-!
# Buffer distance (Stage 1471)

Full Formula roadmap 1467--1516, Stage 1471: `BufferDistance`. Separate
draft, not integrated into the formal library. It composes the
existing base named under Built on; it does not redefine the state,
the viability kernel, ESC settlement, or any organ. Where this layer
overlaps a landed result, that result is headline as a bridge leg
(`headline`), not re-derived. The formula reading is
S_{t+1} = T(S_t, Gamma(S_t)) with S_0 in the viability kernel;
this stage proves only the stated scalar layer of that reading.

**Results.**

* `bufferDistance`
* `persistenceMargin`
* `margin_eq_distance_sub_shock`
* `persists_of_shock_le_distance`
* `distance_mono_buffer`
* `positive_buffer_below_threshold_NEGATIVE`
* `headline`
* `witness_concrete`

The NEGATIVE and the concrete witness are among the results above;
`headline` joins the principal bound or criterion with its companion.

**Supplied:** the buffer, the threshold and the shock size.
**Derived:** buffer distance, the persistence margin, and the NEGATIVE.

**Built on.** `BufferStarvation` (Stage 1306): `CanFund`, `ActuallyLeaves`, `BufferLocked`, `buffer_locked_iff`, `buffer_starvation_witness`. This stage states buffer distance to a threshold and the persistence margin under a shock.

**Status: PARTIAL.** The stated-numbers layer above is complete as
stated. Not yet joined: the full kernel dynamics over the imported
state, the empirical measurement of the supplied quantities, and the
neighbouring Full Formula stages, which are prose-headline only and not
imported here.

**Not claimed.** No claim that a stated buffer will in fact persist in a real system, or an optimal buffer size. Witness numbers are stated
numbers, not measurements.
-/


namespace BufferDistance

noncomputable section

def bufferDistance (buffer : ℝ) (threshold : ℝ) : ℝ :=
  buffer - threshold

def persistenceMargin (buffer : ℝ) (shock : ℝ) (threshold : ℝ) : ℝ :=
  buffer - shock - threshold

theorem margin_eq_distance_sub_shock (buffer : ℝ) (shock : ℝ)
    (threshold : ℝ) :
    persistenceMargin buffer shock threshold =
      bufferDistance buffer threshold - shock := by
  unfold persistenceMargin bufferDistance; ring

theorem persists_of_shock_le_distance (buffer : ℝ) (shock : ℝ)
    (threshold : ℝ) (h : shock ≤ bufferDistance buffer threshold) :
    0 ≤ persistenceMargin buffer shock threshold := by
  rw [margin_eq_distance_sub_shock]; linarith

theorem distance_mono_buffer (buffer : ℝ) (buffer' : ℝ)
    (threshold : ℝ) (h : buffer ≤ buffer') :
    bufferDistance buffer threshold ≤ bufferDistance buffer' threshold := by
  unfold bufferDistance; linarith

/-- NEGATIVE: a positive buffer below threshold has negative distance. -/
theorem positive_buffer_below_threshold_NEGATIVE :
    bufferDistance 1 2 = -1 ∧ bufferDistance 1 2 < 0 ∧ (0 : ℝ) < 1 := by
  unfold bufferDistance; norm_num

theorem headline (buffer : ℝ) (shock : ℝ) (threshold : ℝ)
    (h : shock ≤ bufferDistance buffer threshold)  :
    (0 ≤ persistenceMargin buffer shock threshold ∧
    persistenceMargin buffer shock threshold =
      bufferDistance buffer threshold - shock) ∧
    (ZeroCapitalExit.holdings ![0, 1] 10 0 = 0 ∧ ZeroCapitalExit.holdings (ConstrainedShares.stepK (1 / 4) 0 ![1 / 2, 5 / 6] ![0, 1]) 10 0 = 1) := by
  refine ⟨?_, ?_⟩
  ·
    exact ⟨persists_of_shock_le_distance buffer shock threshold h,
      margin_eq_distance_sub_shock buffer shock threshold⟩
  ·
    exact ⟨BufferStarvation.buffer_starvation_witness.2.2.2.2.1, BufferStarvation.buffer_starvation_witness.2.2.2.2.2.2.1⟩

theorem witness_concrete :
    bufferDistance 5 2 = 3 ∧ persistenceMargin 5 1 2 = 2 := by
  unfold bufferDistance persistenceMargin; norm_num

#print axioms BufferDistance.bufferDistance
#print axioms BufferDistance.persistenceMargin
#print axioms BufferDistance.margin_eq_distance_sub_shock
#print axioms BufferDistance.persists_of_shock_le_distance
#print axioms BufferDistance.distance_mono_buffer
#print axioms BufferDistance.positive_buffer_below_threshold_NEGATIVE
#print axioms BufferDistance.headline
#print axioms BufferDistance.witness_concrete

end

end BufferDistance
