/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import FundamentalClaimValuation

/-!
# Valuation detachment (Stage 1473)

Full Formula roadmap 1467--1516, Stage 1473: `ValuationDetachment`. Separate
draft, not integrated into the formal library. It composes the
existing base named under Built on; it does not redefine the state,
the viability kernel, ESC settlement, or any organ. Where this layer
overlaps a landed result, that result is headline as a bridge leg
(`headline`), not re-derived. The formula reading is
S_{t+1} = T(S_t, Gamma(S_t)) with S_0 in the viability kernel;
this stage proves only the stated scalar layer of that reading.

**Results.**

* `detachment`
* `detachment_zero_iff`
* `detachment_pos_iff`
* `detachment_mono_valuation`
* `positive_valuation_negative_detachment_NEGATIVE`
* `headline`
* `witness_concrete`

The NEGATIVE and the concrete witness are among the results above;
`headline` joins the principal bound or criterion with its companion.

**Supplied:** the valuation and the reconciled value.
**Derived:** detachment, its sign criteria, and the NEGATIVE.

**Built on.** `FundamentalClaimValuation`: `pricing_iff_required`, `fundamental_claim_valuation`, `bubble_boundary`, `bubble_boundary_negative`; and `ForwardValuation` through it. This stage defines detachment as valuation minus reconciled value only.

**Status: PARTIAL.** The stated-numbers layer above is complete as
stated. Not yet joined: the full kernel dynamics over the imported
state, the empirical measurement of the supplied quantities, and the
neighbouring Full Formula stages, which are prose-headline only and not
imported here.

**Not claimed.** No claim that a positive valuation is a correct valuation, or any market price. Witness numbers are stated
numbers, not measurements.
-/


namespace ValuationDetachment

noncomputable section

def detachment (valuation : ℝ) (reconciled : ℝ) : ℝ :=
  valuation - reconciled

theorem detachment_zero_iff (valuation : ℝ) (reconciled : ℝ) :
    detachment valuation reconciled = 0 ↔ valuation = reconciled := by
  unfold detachment; constructor <;> intro h <;> linarith

theorem detachment_pos_iff (valuation : ℝ) (reconciled : ℝ) :
    0 < detachment valuation reconciled ↔ reconciled < valuation := by
  unfold detachment; constructor <;> intro h <;> linarith

theorem detachment_mono_valuation (valuation : ℝ) (valuation' : ℝ)
    (reconciled : ℝ) (h : valuation ≤ valuation') :
    detachment valuation reconciled ≤ detachment valuation' reconciled := by
  unfold detachment; linarith

/-- NEGATIVE: positive valuation with larger reconciled value is
negative detachment, not confirmation. -/
theorem positive_valuation_negative_detachment_NEGATIVE :
    detachment 3 5 = -2 ∧ detachment 3 5 < 0 ∧ (0 : ℝ) < 3 := by
  unfold detachment; norm_num

theorem headline (valuation : ℝ) (reconciled : ℝ)
    (h : reconciled < valuation)  :
    (0 < detachment valuation reconciled ∧
    detachment reconciled reconciled = 0) ∧
    (¬ FiatNoBubble.Prices (fun t : ℕ => (1 / 2 : ℝ) ^ t) (fun _ : ℕ => 1) (fun _ : ℕ => 0) ∧ (1 : ℝ) ≠ (1 / 2) * (1 + 1 / 2)) := by
  refine ⟨?_, ?_⟩
  ·
    exact ⟨(detachment_pos_iff valuation reconciled).2 h,
      (detachment_zero_iff reconciled reconciled).2 rfl⟩
  ·
    exact ⟨FundamentalClaimValuation.bubble_boundary_negative.2.1, FundamentalClaimValuation.bubble_boundary_negative.2.2.2.2⟩

theorem witness_concrete : detachment 7 5 = 2 := by
  unfold detachment; norm_num

#print axioms ValuationDetachment.detachment
#print axioms ValuationDetachment.detachment_zero_iff
#print axioms ValuationDetachment.detachment_pos_iff
#print axioms ValuationDetachment.detachment_mono_valuation
#print axioms ValuationDetachment.positive_valuation_negative_detachment_NEGATIVE
#print axioms ValuationDetachment.headline
#print axioms ValuationDetachment.witness_concrete

end

end ValuationDetachment
