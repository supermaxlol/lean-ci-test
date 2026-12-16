/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import HawkinsSimon

/-!
# Input-output requirement matrix (bridge) (Stage 1528)

TEER roadmap 1517--1616, Stage 1528: `InputOutputRequirementMatrix`. Separate draft, not
integrated into the formal library. Overlap class and exact reuse are in
`OVERLAP_AUDIT_1517_1616.md`. This file proves only the stated scalar
layer; it does not redefine the canonical state, the viability kernel,
ESC settlement, organs, or Gamma.

**Results.**

* `RequirementLedger` and `requirementTotal` / `requirementSlack`
* `total_eq`, `slack_pos_iff`, `slack_nonneg_of_due_le_total`
* `positive_total_negative_slack_NEGATIVE` (NEGATIVE)
* `cited_leg`, `headline` (headline proof uses `cited_leg`), `witness_concrete`

**Supplied:** technical coefficients, gross output, final demand.
**Derived:** coefficient total, gross-minus-final slack, NEGATIVE.

**Built on.** `HawkinsSimon.productive_iff_solution`; bridge, Leontief system not rederived, instantiated as `cited_leg` and used in `headline`.

**Status: PARTIAL.** Scalar layer complete as stated; joining to the full
TEER state dynamics, measured quantities, and neighbouring stages
(prose-cited only, not imported) is not done.

**Not claimed.** no claim coefficients are measured; productivity is the cited criterion. Witness numbers are stated numbers, not measurements.
-/

namespace InputOutputRequirementMatrix

noncomputable section

structure RequirementLedger where
  /-- capital input per capital output. -/
  capitalPerCapital : ℝ
  /-- capital input per consumption output. -/
  capitalPerConsumption : ℝ
  /-- consumption input per capital output. -/
  consumptionPerCapital : ℝ
  /-- consumption input per consumption output. -/
  consumptionPerConsumption : ℝ
  /-- gross output. -/
  grossOutput : ℝ
  /-- final demand. -/
  finalDemand : ℝ

/-- Aggregate of the first five supplied quantities. -/
def requirementTotal (a : RequirementLedger) : ℝ :=
  a.capitalPerCapital + a.capitalPerConsumption + a.consumptionPerCapital + a.consumptionPerConsumption + a.grossOutput

/-- Aggregate minus the final due quantity. -/
def requirementSlack (a : RequirementLedger) : ℝ :=
  requirementTotal a - a.finalDemand

theorem total_eq (a : RequirementLedger) :
    requirementTotal a = a.capitalPerCapital + a.capitalPerConsumption + a.consumptionPerCapital + a.consumptionPerConsumption + a.grossOutput := rfl

theorem slack_pos_iff (a : RequirementLedger) :
    0 < requirementSlack a ↔ a.finalDemand < requirementTotal a := by
  unfold requirementSlack
  constructor <;> intro h <;> linarith

theorem slack_nonneg_of_due_le_total (a : RequirementLedger)
    (h : a.finalDemand ≤ requirementTotal a) : 0 ≤ requirementSlack a := by
  unfold requirementSlack; linarith

/-- NEGATIVE: positive aggregate does not give positive slack. -/
theorem positive_total_negative_slack_NEGATIVE :
    0 < requirementTotal ⟨1 / 4, 1 / 4, 1 / 4, 1 / 4, 40, 50⟩ ∧ requirementSlack ⟨1 / 4, 1 / 4, 1 / 4, 1 / 4, 40, 50⟩ < 0 := by
  simp only [requirementTotal, requirementSlack]; norm_num

/-- Cited existing leg, instantiated; used in `headline`. -/
theorem cited_leg :
    HawkinsSimon.Productive (0 : Matrix Unit Unit ℝ) ↔
      ∃ c x : Unit → ℝ, (∀ i, 0 < c i) ∧ (∀ i, 0 ≤ x i) ∧ x = Matrix.mulVec (0 : Matrix Unit Unit ℝ) x + c :=
  HawkinsSimon.productive_iff_solution (by intro i j; simp)

theorem headline (a : RequirementLedger) (h : a.finalDemand < requirementTotal a) :
    0 < requirementSlack a ∧ (HawkinsSimon.Productive (0 : Matrix Unit Unit ℝ) ↔
      ∃ c x : Unit → ℝ, (∀ i, 0 < c i) ∧ (∀ i, 0 ≤ x i) ∧ x = Matrix.mulVec (0 : Matrix Unit Unit ℝ) x + c) :=
  ⟨(slack_pos_iff a).2 h, cited_leg⟩

theorem witness_concrete :
    0 < requirementSlack ⟨1 / 4, 1 / 4, 1 / 4, 1 / 4, 40, 30⟩ ∧ 0 ≤ requirementSlack ⟨1 / 4, 1 / 4, 1 / 4, 1 / 4, 40, 30⟩ := by
  simp only [requirementTotal, requirementSlack]; norm_num

end

end InputOutputRequirementMatrix

#print axioms InputOutputRequirementMatrix.RequirementLedger
#print axioms InputOutputRequirementMatrix.requirementTotal
#print axioms InputOutputRequirementMatrix.requirementSlack
#print axioms InputOutputRequirementMatrix.total_eq
#print axioms InputOutputRequirementMatrix.slack_pos_iff
#print axioms InputOutputRequirementMatrix.slack_nonneg_of_due_le_total
#print axioms InputOutputRequirementMatrix.positive_total_negative_slack_NEGATIVE
#print axioms InputOutputRequirementMatrix.cited_leg
#print axioms InputOutputRequirementMatrix.headline
#print axioms InputOutputRequirementMatrix.witness_concrete
