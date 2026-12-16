/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import OWRVUpkeepBridge

/-!
# Switchable upkeep kernel (Stage 1478)

Full Formula roadmap 1467--1516, Stage 1478: `SwitchableUpkeepKernel`. Separate
draft, not integrated into the formal library. It composes the
existing base named under Built on; it does not redefine the state,
the viability kernel, ESC settlement, or any organ. Where this layer
overlaps a landed result, that result is cited as a bridge leg
(`cited_leg`), not re-derived. The formula reading is
S_{t+1} = T(S_t, Gamma(S_t)) with S_0 in the viability kernel;
this stage proves only the stated scalar layer of that reading.

**Results.**

* `switchableUpkeep`
* `upkeepSaving`
* `zero_usage_eq_base`
* `saving_pos_iff`
* `switchable_can_exceed_fixed_NEGATIVE`
* `headline`
* `witness_concrete`
* `cited_leg`
* `cited_sustainable_leg`

The NEGATIVE and the concrete witness are among the results above;
`headline` joins the principal bound or criterion with its companion.

**Supplied:** the fixed upkeep, the switchable base, its rate and usage.
**Derived:** the switchable amount, its saving criterion, and the NEGATIVE.

**Built on.** `OWRVUpkeepBridge` (Stage 1139 bridge): `sustainable_iff`, `owners_surplus`, `obsolete_unsustainable`. Upkeep sustainability is imported through that bridge, not redefined; this stage compares fixed and switchable upkeep amounts.

**Status: PARTIAL.** The stated-numbers layer above is complete as
stated. Not yet joined: the full kernel dynamics over the imported
state, the empirical measurement of the supplied quantities, and the
neighbouring Full Formula stages, which are prose-cited only and not
imported here.

**Not claimed.** No claim that switchable upkeep is always cheaper, or a measured upkeep cost. Witness numbers are stated
numbers, not measurements.
-/

namespace SwitchableUpkeepKernel

noncomputable section

def switchableUpkeep (base : ℝ) (rate : ℝ) (usage : ℝ) : ℝ :=
  base + rate * usage

def upkeepSaving (fixedUpkeep : ℝ) (base : ℝ) (rate : ℝ)
    (usage : ℝ) : ℝ :=
  fixedUpkeep - switchableUpkeep base rate usage

theorem zero_usage_eq_base (base : ℝ) (rate : ℝ) :
    switchableUpkeep base rate 0 = base := by
  unfold switchableUpkeep; ring

theorem saving_pos_iff (fixedUpkeep : ℝ) (base : ℝ) (rate : ℝ)
    (usage : ℝ) :
    0 < upkeepSaving fixedUpkeep base rate usage ↔
      switchableUpkeep base rate usage < fixedUpkeep := by
  unfold upkeepSaving; constructor <;> intro h <;> linarith

/-- NEGATIVE: high usage makes switchable upkeep exceed fixed upkeep. -/
theorem switchable_can_exceed_fixed_NEGATIVE :
    switchableUpkeep 1 2 3 = 7 ∧ (5 : ℝ) < switchableUpkeep 1 2 3 ∧
    upkeepSaving 5 1 2 3 = -2 := by
  unfold upkeepSaving switchableUpkeep; norm_num

theorem headline (fixedUpkeep : ℝ) (base : ℝ) (rate : ℝ)
    (usage : ℝ) (h : switchableUpkeep base rate usage < fixedUpkeep) :
    0 < upkeepSaving fixedUpkeep base rate usage ∧
    switchableUpkeep base rate 0 = base :=
  ⟨(saving_pos_iff fixedUpkeep base rate usage).2 h,
   zero_usage_eq_base base rate⟩

theorem witness_concrete :
    switchableUpkeep 1 (1 / 2) 2 = 2 ∧ upkeepSaving 5 1 (1 / 2) 2 = 3 := by
  unfold upkeepSaving switchableUpkeep; norm_num

/-- Cited landed leg: Stage 1139 `OWRVUpkeepBridge.owners_surplus`. -/
theorem cited_leg (q : ℝ) (δh : ℝ) (ρ : ℝ) (B : ℝ) :
    q * (δh + ρ) * B - q * (δh * B) = q * ρ * B :=
  OWRVUpkeepBridge.owners_surplus q δh ρ B

/-- Cited landed leg, whole: Stage 1139 `sustainable_iff`. -/
theorem cited_sustainable_leg {q : ℝ} {δB : ℝ} {r : ℝ} {X : ℝ}
    {g : ℝ} (hq : 0 < q) (hd : 0 ≤ δB) (hX : 0 ≤ X) (hr : 0 ≤ r) :
    ((OWRV.RecursiveViability.Kern
        (OWRVUpkeepBridge.projectSys q δB r X g)).Nonempty ↔
      δB ≤ r ∧ q * δB ≤ g) :=
  OWRVUpkeepBridge.sustainable_iff hq hd hX hr

#print axioms SwitchableUpkeepKernel.switchableUpkeep
#print axioms SwitchableUpkeepKernel.upkeepSaving
#print axioms SwitchableUpkeepKernel.zero_usage_eq_base
#print axioms SwitchableUpkeepKernel.saving_pos_iff
#print axioms SwitchableUpkeepKernel.switchable_can_exceed_fixed_NEGATIVE
#print axioms SwitchableUpkeepKernel.headline
#print axioms SwitchableUpkeepKernel.witness_concrete
#print axioms SwitchableUpkeepKernel.cited_leg
#print axioms SwitchableUpkeepKernel.cited_sustainable_leg

end

end SwitchableUpkeepKernel
