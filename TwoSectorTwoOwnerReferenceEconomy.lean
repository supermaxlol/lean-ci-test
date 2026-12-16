/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import SectorInvestment

/-!
# Two-sector, two-owner reference economy (Stage 1526)

TEER roadmap 1517--1616, Stage 1526: `TwoSectorTwoOwnerReferenceEconomy`. Integrated stage, not
integrated into the formal library. Overlap class and exact reuse are in
`OVERLAP_AUDIT_1517_1616.md`. This file proves only the stated scalar
layer; it does not redefine the canonical state, the viability kernel,
ESC settlement, organs, or Gamma.

**Results.**

* `ReferenceEconomy` and `referenceTotal` / `referenceSlack`
* `total_eq`, `slack_pos_iff`, `slack_nonneg_of_due_le_total`
* `hlink_drop_NEGATIVE` (NEGATIVE)
* `headline` (proof uses `SectorInvestment.log_shares_feasible`)
* `witness_concrete` (concrete headline instance)

**Supplied:** sector outputs, owner shares, needs.
**Derived:** reference total, slack over consumption need, NEGATIVE.


**Built on.** `SectorInvestment.log_shares_feasible`, used directly in the `headline` proof; the scalar quantity is linked to the existing quantity by hypothesis, not conjoined as a separate leg.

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

/-- NEGATIVE: same positive weights, with `hlink` dropped. The
feasible split sums to `10` while the ledger total is `76`, and the
slack identity fails. -/
theorem hlink_drop_NEGATIVE :
    (∀ j : Fin 2, 0 < (fun _ => (1 : ℝ)) j) ∧
      ¬ referenceTotal ⟨30, 20, 1 / 2, 1 / 2, 25, 40⟩ =
        ∑ j : Fin 2, (fun _ => (1 : ℝ)) j / (∑ i : Fin 2, (fun _ => (1 : ℝ)) i) * 10 ∧
      ¬ referenceSlack ⟨30, 20, 1 / 2, 1 / 2, 25, 40⟩ =
        10 - (⟨30, 20, 1 / 2, 1 / 2, 25, 40⟩ :
          ReferenceEconomy).consumptionNeed := by
  refine ⟨fun j => by norm_num, ?_, ?_⟩
  · norm_num [referenceTotal, Fin.sum_univ_two]
  · norm_num [referenceSlack, referenceTotal]

/-- Owner shares in the reference economy sum to one at the witness. -/
theorem owner_shares_sum : (1 / 2 : ℝ) + 1 / 2 = 1 := by norm_num

theorem headline {J : Type*} [Fintype J] [Nonempty J] {w : J → ℝ}
    (a : ReferenceEconomy) (hw : ∀ j, 0 < w j) (S : ℝ)
    (hlink : referenceTotal a = ∑ j, w j / (∑ i, w i) * S) :
    referenceSlack a = S - a.consumptionNeed := by
  have h := SectorInvestment.log_shares_feasible hw S
  unfold referenceSlack
  linarith

theorem witness_concrete :
    (∀ j : Fin 2, 0 < (fun _ => (1 : ℝ)) j) ∧
      referenceTotal ⟨30, 20, 1 / 2, 1 / 2, 25, 40⟩ =
        ∑ j : Fin 2, (fun _ => (1 : ℝ)) j / (∑ i : Fin 2, (fun _ => (1 : ℝ)) i) * 76 ∧
      referenceSlack ⟨30, 20, 1 / 2, 1 / 2, 25, 40⟩ =
        76 - (⟨30, 20, 1 / 2, 1 / 2, 25, 40⟩ :
          ReferenceEconomy).consumptionNeed := by
  have hw : ∀ j : Fin 2, 0 < (fun _ => (1 : ℝ)) j :=
    fun j => by norm_num
  have hlink : referenceTotal ⟨30, 20, 1 / 2, 1 / 2, 25, 40⟩ =
      ∑ j : Fin 2, (fun _ => (1 : ℝ)) j / (∑ i : Fin 2, (fun _ => (1 : ℝ)) i) * 76 := by
    norm_num [referenceTotal, Fin.sum_univ_two]
  exact ⟨hw, hlink,
    headline (w := fun _ : Fin 2 => (1 : ℝ)) _ hw 76 hlink⟩

end

end TwoSectorTwoOwnerReferenceEconomy

#print axioms TwoSectorTwoOwnerReferenceEconomy.ReferenceEconomy
#print axioms TwoSectorTwoOwnerReferenceEconomy.referenceTotal
#print axioms TwoSectorTwoOwnerReferenceEconomy.referenceSlack
#print axioms TwoSectorTwoOwnerReferenceEconomy.total_eq
#print axioms TwoSectorTwoOwnerReferenceEconomy.slack_pos_iff
#print axioms TwoSectorTwoOwnerReferenceEconomy.slack_nonneg_of_due_le_total
#print axioms TwoSectorTwoOwnerReferenceEconomy.hlink_drop_NEGATIVE
#print axioms TwoSectorTwoOwnerReferenceEconomy.headline
#print axioms TwoSectorTwoOwnerReferenceEconomy.witness_concrete
