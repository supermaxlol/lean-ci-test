/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import InstalledCapital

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
* `cited_leg`, `headline` (headline proof uses `cited_leg`), `witness_concrete`

**Supplied:** stock totals by asset kind.
**Derived:** aggregate stock, slack over retirement, NEGATIVE.

**Built on.** `InstalledCapital.capacity_law`, instantiated as `cited_leg` and used in `headline`.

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

/-- Cited existing leg, instantiated; used in `headline`. -/
theorem cited_leg :
    InstalledCapital.Xc (Function.const Unit (Function.const Unit ((1 - 1 / 4) * (8 + 2)))) () =
      (1 - 1 / 4) * (InstalledCapital.Xc (Function.const Unit (Function.const Unit 8)) () +
        ∑ h : Unit, Function.const Unit (Function.const Unit 2) h ()) :=
  InstalledCapital.capacity_law (d := Function.const Unit (1 / 4)) (p := (Function.const Unit 0, Function.const Unit (Function.const Unit 8))) (p' := (Function.const Unit 0, Function.const Unit (Function.const Unit ((1 - 1 / 4) * (8 + 2))))) (u := Function.const Unit (Function.const Unit 2)) (by intro h j; rfl) ()

theorem headline (a : AssetLedger) (h : a.retirementDue < totalAssetStock a) :
    0 < assetSlack a ∧ InstalledCapital.Xc (Function.const Unit (Function.const Unit ((1 - 1 / 4) * (8 + 2)))) () =
      (1 - 1 / 4) * (InstalledCapital.Xc (Function.const Unit (Function.const Unit 8)) () +
        ∑ h : Unit, Function.const Unit (Function.const Unit 2) h ()) :=
  ⟨(slack_pos_iff a).2 h, cited_leg⟩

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
#print axioms ProductiveAssetOntology.cited_leg
#print axioms ProductiveAssetOntology.headline
#print axioms ProductiveAssetOntology.witness_concrete
