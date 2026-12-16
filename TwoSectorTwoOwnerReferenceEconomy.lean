/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import SectorInvestment

/-!
# Two-sector, two-owner reference economy (Stage 1526)

TEER roadmap 1517--1616, Stage 1526: `TwoSectorTwoOwnerReferenceEconomy`. Separate draft, not
integrated into the formal library. Overlap class and exact reuse are in
`OVERLAP_AUDIT_1517_1616.md`. This file proves only the stated scalar
layer; it does not redefine the canonical state, the viability kernel,
ESC settlement, organs, or Gamma.

**Results.**

* `ReferenceEconomy` and `referenceTotal` / `referenceSlack`
* `total_eq`, `slack_pos_iff`, `slack_nonneg_of_due_le_total`
* `positive_total_negative_slack_NEGATIVE` (NEGATIVE)
* `cited_leg`, `headline` (headline proof uses `cited_leg`), `witness_concrete`

**Supplied:** sector outputs, owner shares, needs.
**Derived:** reference total, slack over consumption need, NEGATIVE.

**Built on.** `SectorInvestment.log_shares_feasible`, instantiated as `cited_leg` and used in `headline`.

**Status: PARTIAL.** Scalar layer complete as stated; joining to the full
TEER state dynamics, measured quantities, and neighbouring stages
(prose-cited only, not imported) is not done.

**Not claimed.** Gate A is scalar only; no equilibrium of the reference economy claimed. Witness numbers are stated numbers, not measurements.
-/

namespace TwoSectorTwoOwnerReferenceEconomy

noncomputable section

structure ReferenceEconomy where
  /-- capital-goods sector output. -/
  capitalGoodsOutput : ℝ
  /-- consumption sector output. -/
  consumptionOutput : ℝ
  /-- first owner share. -/
  ownerOneShare : ℝ
  /-- second owner share. -/
  ownerTwoShare : ℝ
  /-- replacement need. -/
  replacementNeed : ℝ
  /-- consumption need. -/
  consumptionNeed : ℝ

/-- Aggregate of the first five supplied quantities. -/
def referenceTotal (a : ReferenceEconomy) : ℝ :=
  a.capitalGoodsOutput + a.consumptionOutput + a.ownerOneShare + a.ownerTwoShare + a.replacementNeed

/-- Aggregate minus the final due quantity. -/
def referenceSlack (a : ReferenceEconomy) : ℝ :=
  referenceTotal a - a.consumptionNeed

theorem total_eq (a : ReferenceEconomy) :
    referenceTotal a = a.capitalGoodsOutput + a.consumptionOutput + a.ownerOneShare + a.ownerTwoShare + a.replacementNeed := rfl

theorem slack_pos_iff (a : ReferenceEconomy) :
    0 < referenceSlack a ↔ a.consumptionNeed < referenceTotal a := by
  unfold referenceSlack
  constructor <;> intro h <;> linarith

theorem slack_nonneg_of_due_le_total (a : ReferenceEconomy)
    (h : a.consumptionNeed ≤ referenceTotal a) : 0 ≤ referenceSlack a := by
  unfold referenceSlack; linarith

/-- NEGATIVE: positive aggregate does not give positive slack. -/
theorem positive_total_negative_slack_NEGATIVE :
    0 < referenceTotal ⟨30, 20, 1 / 2, 1 / 2, 25, 90⟩ ∧ referenceSlack ⟨30, 20, 1 / 2, 1 / 2, 25, 90⟩ < 0 := by
  simp only [referenceTotal, referenceSlack]; norm_num

/-- Owner shares in the reference economy sum to one at the witness. -/
theorem owner_shares_sum : (1 / 2 : ℝ) + 1 / 2 = 1 := by norm_num

/-- Cited existing leg, instantiated; used in `headline`. -/
theorem cited_leg :
    ∑ j : Unit, Function.const Unit (1 : ℝ) j / (∑ i : Unit, Function.const Unit (1 : ℝ) i) * 10 = 10 :=
  SectorInvestment.log_shares_feasible (w := Function.const Unit (1 : ℝ))
    (by intro j; norm_num [Function.const]) (10 : ℝ)

theorem headline (a : ReferenceEconomy) (h : a.consumptionNeed < referenceTotal a) :
    0 < referenceSlack a ∧ ∑ j : Unit, Function.const Unit (1 : ℝ) j / (∑ i : Unit, Function.const Unit (1 : ℝ) i) * 10 = 10 :=
  ⟨(slack_pos_iff a).2 h, cited_leg⟩

theorem witness_concrete :
    0 < referenceSlack ⟨30, 20, 1 / 2, 1 / 2, 25, 40⟩ ∧ 0 ≤ referenceSlack ⟨30, 20, 1 / 2, 1 / 2, 25, 40⟩ := by
  simp only [referenceTotal, referenceSlack]; norm_num

end

end TwoSectorTwoOwnerReferenceEconomy

#print axioms TwoSectorTwoOwnerReferenceEconomy.ReferenceEconomy
#print axioms TwoSectorTwoOwnerReferenceEconomy.referenceTotal
#print axioms TwoSectorTwoOwnerReferenceEconomy.referenceSlack
#print axioms TwoSectorTwoOwnerReferenceEconomy.total_eq
#print axioms TwoSectorTwoOwnerReferenceEconomy.slack_pos_iff
#print axioms TwoSectorTwoOwnerReferenceEconomy.slack_nonneg_of_due_le_total
#print axioms TwoSectorTwoOwnerReferenceEconomy.positive_total_negative_slack_NEGATIVE
#print axioms TwoSectorTwoOwnerReferenceEconomy.cited_leg
#print axioms TwoSectorTwoOwnerReferenceEconomy.headline
#print axioms TwoSectorTwoOwnerReferenceEconomy.witness_concrete
