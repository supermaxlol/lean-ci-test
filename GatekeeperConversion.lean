/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import ControlRights

/-!
# Gatekeeper conversion (Stage 1487)

Full Formula roadmap 1467--1516, Stage 1487: `GatekeeperConversion`. Separate
draft, not integrated into the formal library. It composes the
existing base named under Built on; it does not redefine the state,
the viability kernel, ESC settlement, or any organ. Where this layer
overlaps a landed result, that result is headline as a bridge leg
(`headline`), not re-derived. The formula reading is
S_{t+1} = T(S_t, Gamma(S_t)) with S_0 in the viability kernel;
this stage proves only the stated scalar layer of that reading.

**Results.**

* `lifecycleMargin`
* `margin_pos_iff`
* `margin_mono_operating`
* `entry_gain_not_cover_exit_NEGATIVE`
* `headline`
* `witness_concrete`
* `entryGain`
* `entry_gain_pos_iff`

The NEGATIVE and the concrete witness are among the results above;
`headline` joins the principal bound or criterion with its companion.

**Supplied:** the entry gain, the operating gain and the exit cost.
**Derived:** the lifecycle margin, its sign criterion, and the NEGATIVE.

**Built on.** `ControlRights`: `gain`, `aligned_iff`, `wedge_destroys`, `no_stake_follows_benefit`. The gatekeeper gain itself is imported through the headline leg; this stage states the lifecycle margin around it.

**Status: PARTIAL.** The stated-numbers layer above is complete as
stated. Not yet joined: the full kernel dynamics over the imported
state, the empirical measurement of the supplied quantities, and the
neighbouring Full Formula stages, which are prose-headline only and not
imported here.

**Not claimed.** No claim that a gatekeeper lifecycle is profitable in practice, or a measured conversion rate. Witness numbers are stated
numbers, not measurements.
-/


namespace GatekeeperConversion

noncomputable section

def lifecycleMargin (entryGain : ℝ) (operatingGain : ℝ)
    (exitCost : ℝ) : ℝ :=
  entryGain + operatingGain - exitCost

theorem margin_pos_iff (entryGain : ℝ) (operatingGain : ℝ)
    (exitCost : ℝ) :
    0 < lifecycleMargin entryGain operatingGain exitCost ↔
      exitCost < entryGain + operatingGain := by
  unfold lifecycleMargin; constructor <;> intro h <;> linarith

theorem margin_mono_operating (entryGain : ℝ) (operatingGain : ℝ)
    (operatingGain' : ℝ) (exitCost : ℝ)
    (h : operatingGain ≤ operatingGain') :
    lifecycleMargin entryGain operatingGain exitCost ≤
      lifecycleMargin entryGain operatingGain' exitCost := by
  unfold lifecycleMargin; linarith

/-- NEGATIVE: positive entry gain does not cover a larger exit cost. -/
theorem entry_gain_not_cover_exit_NEGATIVE :
    lifecycleMargin 2 1 5 = -2 ∧
    lifecycleMargin 2 1 5 < 0 ∧ (0 : ℝ) < 2 := by
  unfold lifecycleMargin; norm_num

theorem headline (entryGain : ℝ) (operatingGain : ℝ)
    (exitCost : ℝ) (h : exitCost < entryGain + operatingGain) {s : ℝ} {dV : ℝ} (hs : 0 < s) :
    (0 < lifecycleMargin entryGain operatingGain exitCost ∧
    lifecycleMargin entryGain operatingGain exitCost ≤
      lifecycleMargin entryGain (operatingGain + 1) exitCost) ∧
    (0 < ControlRights.gain s dV 0 ↔ 0 < dV) := by
  refine ⟨?_, ?_⟩
  ·
    exact ⟨(margin_pos_iff entryGain operatingGain exitCost).2 h,
      margin_mono_operating entryGain operatingGain
      (operatingGain + 1) exitCost (by linarith)⟩
  ·
    exact ControlRights.aligned_iff hs

theorem witness_concrete : lifecycleMargin 3 4 2 = 5 := by
  unfold lifecycleMargin; norm_num

def entryGain (s dV : ℝ) : ℝ := ControlRights.gain s dV 0

theorem entry_gain_pos_iff {s dV : ℝ} (hs : 0 < s) :
    0 < entryGain s dV ↔ 0 < dV :=
  ControlRights.aligned_iff hs

#print axioms GatekeeperConversion.lifecycleMargin
#print axioms GatekeeperConversion.margin_pos_iff
#print axioms GatekeeperConversion.margin_mono_operating
#print axioms GatekeeperConversion.entry_gain_not_cover_exit_NEGATIVE
#print axioms GatekeeperConversion.headline
#print axioms GatekeeperConversion.witness_concrete
#print axioms GatekeeperConversion.entryGain
#print axioms GatekeeperConversion.entry_gain_pos_iff

end

end GatekeeperConversion
