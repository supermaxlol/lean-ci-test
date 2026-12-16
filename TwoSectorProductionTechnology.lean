/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import JointProduction

/-!
# Two-sector production technology (Stage 1527)

TEER roadmap 1517--1616, Stage 1527: `TwoSectorProductionTechnology`. Separate draft, not
integrated into the formal library. Overlap class and exact reuse are in
`OVERLAP_AUDIT_1517_1616.md`. This file proves only the stated scalar
layer; it does not redefine the canonical state, the viability kernel,
ESC settlement, organs, or Gamma.

**Results.**

* `SectorTechnology` and `technologyTotal` / `technologySlack`
* `total_eq`, `slack_pos_iff`, `slack_nonneg_of_due_le_total`
* `positive_total_negative_slack_NEGATIVE` (NEGATIVE)
* `cited_leg`, `headline` (headline proof uses `cited_leg`), `witness_concrete`

**Supplied:** sector outputs and inputs.
**Derived:** output total, slack over input cost, NEGATIVE.

**Built on.** `JointProduction.supply_optimal`, instantiated as `cited_leg` and used in `headline`.

**Status: PARTIAL.** Scalar layer complete as stated; joining to the full
TEER state dynamics, measured quantities, and neighbouring stages
(prose-cited only, not imported) is not done.

**Not claimed.** no claim technology is Cobb-Douglas or estimated. Witness numbers are stated numbers, not measurements.
-/

namespace TwoSectorProductionTechnology

noncomputable section

structure SectorTechnology where
  /-- capital-goods output. -/
  capitalSectorOutput : ℝ
  /-- consumption-goods output. -/
  consumptionSectorOutput : ℝ
  /-- capital input used. -/
  capitalInput : ℝ
  /-- labour input used. -/
  labourInput : ℝ
  /-- intermediate input used. -/
  intermediateInput : ℝ
  /-- input cost due. -/
  inputCostDue : ℝ

/-- Aggregate of the first five supplied quantities. -/
def technologyTotal (a : SectorTechnology) : ℝ :=
  a.capitalSectorOutput + a.consumptionSectorOutput + a.capitalInput + a.labourInput + a.intermediateInput

/-- Aggregate minus the final due quantity. -/
def technologySlack (a : SectorTechnology) : ℝ :=
  technologyTotal a - a.inputCostDue

theorem total_eq (a : SectorTechnology) :
    technologyTotal a = a.capitalSectorOutput + a.consumptionSectorOutput + a.capitalInput + a.labourInput + a.intermediateInput := rfl

theorem slack_pos_iff (a : SectorTechnology) :
    0 < technologySlack a ↔ a.inputCostDue < technologyTotal a := by
  unfold technologySlack
  constructor <;> intro h <;> linarith

theorem slack_nonneg_of_due_le_total (a : SectorTechnology)
    (h : a.inputCostDue ≤ technologyTotal a) : 0 ≤ technologySlack a := by
  unfold technologySlack; linarith

/-- NEGATIVE: positive aggregate does not give positive slack. -/
theorem positive_total_negative_slack_NEGATIVE :
    0 < technologyTotal ⟨30, 20, 10, 10, 10, 90⟩ ∧ technologySlack ⟨30, 20, 10, 10, 10, 90⟩ < 0 := by
  simp only [technologyTotal, technologySlack]; norm_num

/-- Cited existing leg, instantiated; used in `headline`. -/
theorem cited_leg :
    JointProduction.supplyAt 1 10 3 ∈ Set.Icc 0 10 ∧
      ∀ k ∈ Set.Icc (0 : ℝ) 10,
        JointProduction.profit 1 3 k ≤ JointProduction.profit 1 3 (JointProduction.supplyAt 1 10 3) :=
  JointProduction.supply_optimal (by norm_num) (by norm_num) (by norm_num)

theorem headline (a : SectorTechnology) (h : a.inputCostDue < technologyTotal a) :
    0 < technologySlack a ∧ JointProduction.supplyAt 1 10 3 ∈ Set.Icc 0 10 ∧
      ∀ k ∈ Set.Icc (0 : ℝ) 10,
        JointProduction.profit 1 3 k ≤ JointProduction.profit 1 3 (JointProduction.supplyAt 1 10 3) :=
  ⟨(slack_pos_iff a).2 h, cited_leg⟩

theorem witness_concrete :
    0 < technologySlack ⟨30, 20, 10, 10, 10, 70⟩ ∧ 0 ≤ technologySlack ⟨30, 20, 10, 10, 10, 70⟩ := by
  simp only [technologyTotal, technologySlack]; norm_num

end

end TwoSectorProductionTechnology

#print axioms TwoSectorProductionTechnology.SectorTechnology
#print axioms TwoSectorProductionTechnology.technologyTotal
#print axioms TwoSectorProductionTechnology.technologySlack
#print axioms TwoSectorProductionTechnology.total_eq
#print axioms TwoSectorProductionTechnology.slack_pos_iff
#print axioms TwoSectorProductionTechnology.slack_nonneg_of_due_le_total
#print axioms TwoSectorProductionTechnology.positive_total_negative_slack_NEGATIVE
#print axioms TwoSectorProductionTechnology.cited_leg
#print axioms TwoSectorProductionTechnology.headline
#print axioms TwoSectorProductionTechnology.witness_concrete
