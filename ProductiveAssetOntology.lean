/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import ComputeAssetRegister

/-!
# Productive asset ontology (Stage 1518)

TEER roadmap 1517--1616, Stage 1518: `ProductiveAssetOntology`. Separate draft, not
integrated into the formal library. Overlap class and exact reuse are in
`OVERLAP_AUDIT_1517_1616.md`. This file proves only the stated scalar
layer; it does not redefine the canonical state, the viability kernel,
ESC settlement, organs, or Gamma.

**Results.**

* `AssetLedger` and `totalAssetStock` / `assetSlack`
* `total_eq`, `slack_pos_iff`, `slack_nonneg_of_due_le_total`
* `positive_total_negative_slack_NEGATIVE` (NEGATIVE)
* `headline` (proof uses `ComputeAssetRegister.idle_degraded_bounds`)

**Supplied:** stock totals by asset kind.
**Derived:** aggregate stock, slack over retirement, NEGATIVE.


**Built on.** `ComputeAssetRegister.idle_degraded_bounds`, used directly in the `headline` proof; the scalar quantity is linked to the existing quantity by hypothesis, not conjoined as a separate leg.

**Status: PARTIAL.** Scalar layer complete as stated; joining to the full
TEER state dynamics, measured quantities, and neighbouring stages
(prose-cited only, not imported) is not done.

**Not claimed.** no claim stocks are measured or fungible across kinds. Witness numbers are stated numbers, not measurements.
-/

namespace ProductiveAssetOntology

noncomputable section

structure AssetLedger where
  /-- plant and machinery stock. -/
  plantStock : ℝ
  /-- inventory stock. -/
  inventoryStock : ℝ
  /-- infrastructure stock. -/
  infrastructureStock : ℝ
  /-- natural-resource stock. -/
  naturalStock : ℝ
  /-- intangible capability stock. -/
  intangibleStock : ℝ
  /-- stock due for retirement. -/
  retirementDue : ℝ

/-- Aggregate of the first five supplied quantities. -/
def totalAssetStock (a : AssetLedger) : ℝ :=
  a.plantStock + a.inventoryStock + a.infrastructureStock + a.naturalStock + a.intangibleStock

/-- Aggregate minus the final due quantity. -/
def assetSlack (a : AssetLedger) : ℝ :=
  totalAssetStock a - a.retirementDue

theorem total_eq (a : AssetLedger) :
    totalAssetStock a = a.plantStock + a.inventoryStock + a.infrastructureStock + a.naturalStock + a.intangibleStock := rfl

theorem slack_pos_iff (a : AssetLedger) :
    0 < assetSlack a ↔ a.retirementDue < totalAssetStock a := by
  unfold assetSlack
  constructor <;> intro h <;> linarith

theorem slack_nonneg_of_due_le_total (a : AssetLedger)
    (h : a.retirementDue ≤ totalAssetStock a) : 0 ≤ assetSlack a := by
  unfold assetSlack; linarith

/-- NEGATIVE: positive aggregate does not give positive slack. -/
theorem positive_total_negative_slack_NEGATIVE :
    0 < totalAssetStock ⟨10, 10, 10, 10, 10, 60⟩ ∧ assetSlack ⟨10, 10, 10, 10, 10, 60⟩ < 0 := by
  simp only [totalAssetStock, assetSlack]; norm_num

inductive AssetKind where
  | productivePlant
  | inventory
  | infrastructure
  | naturalResource
  | intangibleCapability

theorem plant_ne_natural :
    AssetKind.productivePlant ≠ AssetKind.naturalResource := by intro h; cases h

theorem headline {J : Type*} {r : ComputeAssetRegister.Register J}
    (a : AssetLedger) (hr : r.Valid) (j : J) (t : ℕ)
    (hlink : totalAssetStock a = r.installed j t)
    (hdue : a.retirementDue < r.dispatched j t) : 0 < assetSlack a := by
  have h := ComputeAssetRegister.idle_degraded_bounds hr j t
  rw [slack_pos_iff]
  linarith [h.2.2]

theorem witness_concrete :
    0 < assetSlack ⟨10, 10, 10, 10, 10, 40⟩ ∧ 0 ≤ assetSlack ⟨10, 10, 10, 10, 10, 40⟩ := by
  simp only [totalAssetStock, assetSlack]; norm_num

end

end ProductiveAssetOntology

#print axioms ProductiveAssetOntology.AssetLedger
#print axioms ProductiveAssetOntology.totalAssetStock
#print axioms ProductiveAssetOntology.assetSlack
#print axioms ProductiveAssetOntology.total_eq
#print axioms ProductiveAssetOntology.slack_pos_iff
#print axioms ProductiveAssetOntology.slack_nonneg_of_due_le_total
#print axioms ProductiveAssetOntology.positive_total_negative_slack_NEGATIVE
#print axioms ProductiveAssetOntology.headline
#print axioms ProductiveAssetOntology.witness_concrete
