/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import InstalledCapital

/-!
# Investment-goods conversion (Stage 1533)

TEER roadmap 1517--1616, Stage 1533: `InvestmentGoodsConversion`. Separate draft, not
integrated into the formal library. Overlap class and exact reuse are in
`OVERLAP_AUDIT_1517_1616.md`. This file proves only the stated scalar
layer; it does not redefine the canonical state, the viability kernel,
ESC settlement, organs, or Gamma.

**Results.**

* `ConversionLedger` and `conversionTotal` / `conversionSlack`
* `total_eq`, `slack_pos_iff`, `slack_nonneg_of_due_le_total`
* `positive_total_negative_slack_NEGATIVE` (NEGATIVE)
* `headline` (proof uses `InstalledCapital.capacity_law`)

**Supplied:** conversion pipeline totals.
**Derived:** conversion total, slack over retired capacity, NEGATIVE.


**Built on.** `InstalledCapital.capacity_law`, used directly in the `headline` proof; the scalar quantity is linked to the existing quantity by hypothesis, not conjoined as a separate leg.

**Status: PARTIAL.** Scalar layer complete as stated; joining to the full
TEER state dynamics, measured quantities, and neighbouring stages
(prose-cited only, not imported) is not done.

**Not claimed.** no claim conversion lag is one period in reality. Witness numbers are stated numbers, not measurements.
-/

namespace InvestmentGoodsConversion

noncomputable section

structure ConversionLedger where
  /-- investment goods produced. -/
  investmentGoods : ℝ
  /-- goods installed. -/
  goodsInstalled : ℝ
  /-- goods in transit. -/
  goodsInTransit : ℝ
  /-- installation labour. -/
  installationLabour : ℝ
  /-- capacity added. -/
  capacityAdded : ℝ
  /-- capacity retired. -/
  capacityRetired : ℝ

/-- Aggregate of the first five supplied quantities. -/
def conversionTotal (a : ConversionLedger) : ℝ :=
  a.investmentGoods + a.goodsInstalled + a.goodsInTransit + a.installationLabour + a.capacityAdded

/-- Aggregate minus the final due quantity. -/
def conversionSlack (a : ConversionLedger) : ℝ :=
  conversionTotal a - a.capacityRetired

theorem total_eq (a : ConversionLedger) :
    conversionTotal a = a.investmentGoods + a.goodsInstalled + a.goodsInTransit + a.installationLabour + a.capacityAdded := rfl

theorem slack_pos_iff (a : ConversionLedger) :
    0 < conversionSlack a ↔ a.capacityRetired < conversionTotal a := by
  unfold conversionSlack
  constructor <;> intro h <;> linarith

theorem slack_nonneg_of_due_le_total (a : ConversionLedger)
    (h : a.capacityRetired ≤ conversionTotal a) : 0 ≤ conversionSlack a := by
  unfold conversionSlack; linarith

/-- NEGATIVE: positive aggregate does not give positive slack. -/
theorem positive_total_negative_slack_NEGATIVE :
    0 < conversionTotal ⟨10, 10, 10, 10, 10, 60⟩ ∧ conversionSlack ⟨10, 10, 10, 10, 10, 60⟩ < 0 := by
  simp only [conversionTotal, conversionSlack]; norm_num

theorem headline {J Hh : Type*} [Fintype Hh] {d : J → ℝ}
    {p p' : (Hh → ℝ) × (Hh → J → ℝ)} {u : Hh → J → ℝ}
    (a : ConversionLedger)
    (hm : ∀ h j, p'.2 h j = (1 - d j) * (p.2 h j + u h j)) (j : J)
    (hlink : conversionTotal a = InstalledCapital.Xc p'.2 j) :
    conversionSlack a =
      (1 - d j) * (InstalledCapital.Xc p.2 j + ∑ h, u h j) - a.capacityRetired := by
  have h := InstalledCapital.capacity_law hm j
  unfold conversionSlack
  linarith

theorem witness_concrete :
    0 < conversionSlack ⟨10, 10, 10, 10, 10, 40⟩ ∧ 0 ≤ conversionSlack ⟨10, 10, 10, 10, 10, 40⟩ := by
  simp only [conversionTotal, conversionSlack]; norm_num

end

end InvestmentGoodsConversion

#print axioms InvestmentGoodsConversion.ConversionLedger
#print axioms InvestmentGoodsConversion.conversionTotal
#print axioms InvestmentGoodsConversion.conversionSlack
#print axioms InvestmentGoodsConversion.total_eq
#print axioms InvestmentGoodsConversion.slack_pos_iff
#print axioms InvestmentGoodsConversion.slack_nonneg_of_due_le_total
#print axioms InvestmentGoodsConversion.positive_total_negative_slack_NEGATIVE
#print axioms InvestmentGoodsConversion.headline
#print axioms InvestmentGoodsConversion.witness_concrete
