/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import PowerConcentration

/-!
# Claim conversion power (Stage 1486)

Full Formula roadmap 1467--1516, Stage 1486: `ClaimConversionPower`. Separate
draft, not integrated into the formal library. It composes the
existing base named under Built on; it does not redefine the state,
the viability kernel, ESC settlement, or any organ. Where this layer
overlaps a landed result, that result is cited as a bridge leg
(`cited_leg`), not re-derived. The formula reading is
S_{t+1} = T(S_t, Gamma(S_t)) with S_0 in the viability kernel;
this stage proves only the stated scalar layer of that reading.

**Results.**

* `PowerLevels`
* `institutionalGap`
* `constitutionalGap`
* `gaps_sum`
* `institutional_gap_pos_iff`
* `productive_not_institutional_NEGATIVE`
* `headline`
* `witness_concrete`
* `cited_leg`

The NEGATIVE and the concrete witness are among the results above;
`headline` joins the principal bound or criterion with its companion.

**Supplied:** the three separately stated power levels.
**Derived:** the two conversion gaps, their sum, and the NEGATIVE.

**Built on.** `PowerConcentration`: `gap_mono`, `ratio_ge_init`, `share_tendsto_zero`. This stage keeps productive, institutional and constitutional power as separate fields (P9); none is redefined from another.

**Status: PARTIAL.** The stated-numbers layer above is complete as
stated. Not yet joined: the full kernel dynamics over the imported
state, the empirical measurement of the supplied quantities, and the
neighbouring Full Formula stages, which are prose-cited only and not
imported here.

**Not claimed.** No claim that asset control is system control, or that the levels are measured. Witness numbers are stated
numbers, not measurements.
-/

namespace ClaimConversionPower

noncomputable section

structure PowerLevels where
  productivePower : ℝ
  institutionalPower : ℝ
  constitutionalPower : ℝ

def institutionalGap (p : PowerLevels) : ℝ :=
  p.institutionalPower - p.productivePower

def constitutionalGap (p : PowerLevels) : ℝ :=
  p.constitutionalPower - p.institutionalPower

theorem gaps_sum (p : PowerLevels) :
    institutionalGap p + constitutionalGap p =
      p.constitutionalPower - p.productivePower := by
  unfold institutionalGap constitutionalGap; ring

theorem institutional_gap_pos_iff (p : PowerLevels) :
    0 < institutionalGap p ↔
      p.productivePower < p.institutionalPower := by
  unfold institutionalGap; constructor <;> intro h <;> linarith

/-- NEGATIVE: high productive power with low institutional power has
negative conversion gap: control over assets is not control over the
system. -/
theorem productive_not_institutional_NEGATIVE :
    institutionalGap ⟨10, 2, 3⟩ = -8 ∧ institutionalGap ⟨10, 2, 3⟩ < 0 := by
  unfold institutionalGap; norm_num

theorem headline (p : PowerLevels)
    (h : p.productivePower < p.institutionalPower) :
    0 < institutionalGap p ∧
    institutionalGap p + constitutionalGap p =
      p.constitutionalPower - p.productivePower :=
  ⟨(institutional_gap_pos_iff p).2 h, gaps_sum p⟩

theorem witness_concrete :
    institutionalGap ⟨2, 5, 9⟩ = 3 ∧ constitutionalGap ⟨2, 5, 9⟩ = 4 := by
  unfold institutionalGap constitutionalGap; norm_num

/-- Cited landed leg: `PowerConcentration.gap_mono`. -/
theorem cited_leg {r : ℝ} {s : ℝ} {ρ : ℝ}
    (hr : 1 ≤ r) (hs : 1 ≤ s) (hsρ : s ≤ ρ) :
    s ^ r - s ≤ ρ ^ r - ρ :=
  PowerConcentration.gap_mono hr hs hsρ

#print axioms ClaimConversionPower.PowerLevels
#print axioms ClaimConversionPower.institutionalGap
#print axioms ClaimConversionPower.constitutionalGap
#print axioms ClaimConversionPower.gaps_sum
#print axioms ClaimConversionPower.institutional_gap_pos_iff
#print axioms ClaimConversionPower.productive_not_institutional_NEGATIVE
#print axioms ClaimConversionPower.headline
#print axioms ClaimConversionPower.witness_concrete
#print axioms ClaimConversionPower.cited_leg

end

end ClaimConversionPower
