/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import DelayedClaims

/-!
# Brake delay (Stage 1481)

Full Formula roadmap 1467--1516, Stage 1481: `BrakeDelay`. Separate
draft, not integrated into the formal library. It composes the
existing base named under Built on; it does not redefine the state,
the viability kernel, ESC settlement, or any organ. Where this layer
overlaps a landed result, that result is cited as a bridge leg
(`cited_leg`), not re-derived. The formula reading is
S_{t+1} = T(S_t, Gamma(S_t)) with S_0 in the viability kernel;
this stage proves only the stated scalar layer of that reading.

**Results.**

* `brakeDelayCost`
* `remainingMargin`
* `remaining_pos_iff`
* `cost_mono_delay`
* `long_delay_exhausts_margin_NEGATIVE`
* `headline`
* `witness_concrete`
* `cited_leg`

The NEGATIVE and the concrete witness are among the results above;
`headline` joins the principal bound or criterion with its companion.

**Supplied:** the margin, the divergence rate and the brake delay.
**Derived:** the delay cost, the remaining margin criterion, and the NEGATIVE.

**Built on.** `DelayedClaims`: `net_eq`, `net_succ`, `clear_by`, `sum_paid`. This stage states brake-delay cost against a persistence margin; settlement dynamics are not redefined.

**Status: PARTIAL.** The stated-numbers layer above is complete as
stated. Not yet joined: the full kernel dynamics over the imported
state, the empirical measurement of the supplied quantities, and the
neighbouring Full Formula stages, which are prose-cited only and not
imported here.

**Not claimed.** No claim that braking always arrives in time, or a measured delay. Witness numbers are stated
numbers, not measurements.
-/

namespace BrakeDelay

noncomputable section

def brakeDelayCost (rate : ℝ) (delay : ℝ) : ℝ := rate * delay

def remainingMargin (margin : ℝ) (rate : ℝ) (delay : ℝ) : ℝ :=
  margin - brakeDelayCost rate delay

theorem remaining_pos_iff (margin : ℝ) (rate : ℝ) (delay : ℝ) :
    0 < remainingMargin margin rate delay ↔
      brakeDelayCost rate delay < margin := by
  unfold remainingMargin; constructor <;> intro h <;> linarith

theorem cost_mono_delay (rate : ℝ) (delay : ℝ) (delay' : ℝ)
    (h1 : 0 ≤ rate) (h2 : delay ≤ delay') :
    brakeDelayCost rate delay ≤ brakeDelayCost rate delay' := by
  unfold brakeDelayCost
  exact mul_le_mul_of_nonneg_left h2 h1

/-- NEGATIVE: a positive margin is exhausted by a long brake delay. -/
theorem long_delay_exhausts_margin_NEGATIVE :
    remainingMargin 5 2 3 = -1 ∧ remainingMargin 5 2 3 < 0 ∧
    (0 : ℝ) < 5 := by
  unfold remainingMargin brakeDelayCost; norm_num

theorem headline (margin : ℝ) (rate : ℝ) (delay : ℝ)
    (h0 : 0 ≤ rate) (h : brakeDelayCost rate delay < margin) :
    0 < remainingMargin margin rate delay ∧
    brakeDelayCost rate delay ≤ brakeDelayCost rate (delay + 1) :=
  ⟨(remaining_pos_iff margin rate delay).2 h,
   cost_mono_delay rate delay (delay + 1) h0 (by linarith)⟩

theorem witness_concrete :
    brakeDelayCost (1 / 2) 4 = 2 ∧ remainingMargin 5 (1 / 2) 4 = 3 := by
  refine ⟨?_, ?_⟩
  · unfold brakeDelayCost; norm_num
  · unfold remainingMargin brakeDelayCost; norm_num

/-- Cited landed leg, whole: `DelayedClaims.net_eq`. -/
theorem cited_leg {Hh : Type*} [Fintype Hh] {c : ℕ → ℝ}
    {L : ℕ → Hh → ℝ} {b0 : Hh → ℝ} {r0 : ℝ} (t : ℕ) :
    DelayedClaims.net c L b0 r0 t =
      (∑ h, b0 h - r0) + ∑ s ∈ Finset.range t, ((∑ h, L s h) - c s) :=
  DelayedClaims.net_eq t

#print axioms BrakeDelay.brakeDelayCost
#print axioms BrakeDelay.remainingMargin
#print axioms BrakeDelay.remaining_pos_iff
#print axioms BrakeDelay.cost_mono_delay
#print axioms BrakeDelay.long_delay_exhausts_margin_NEGATIVE
#print axioms BrakeDelay.headline
#print axioms BrakeDelay.witness_concrete
#print axioms BrakeDelay.cited_leg

end

end BrakeDelay
