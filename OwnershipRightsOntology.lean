/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import ControlRights

/-!
# Ownership rights ontology (Stage 1521)

TEER roadmap 1517--1616, Stage 1521: `OwnershipRightsOntology`. Separate draft, not
integrated into the formal library. Overlap class and exact reuse are in
`OVERLAP_AUDIT_1517_1616.md`. This file proves only the stated scalar
layer; it does not redefine the canonical state, the viability kernel,
ESC settlement, organs, or Gamma.

**Results.**

* `RightsLedger` and `totalRights` / `rightsSlack`
* `total_eq`, `slack_pos_iff`, `slack_nonneg_of_due_le_total`
* `positive_total_negative_slack_NEGATIVE` (NEGATIVE)
* `cited_leg`, `headline` (headline proof uses `cited_leg`), `witness_concrete`

**Supplied:** rights totals by type.
**Derived:** aggregate rights, slack over liability, NEGATIVE.

**Built on.** `ControlRights.aligned_iff`, instantiated as `cited_leg` and used in `headline`.

**Status: PARTIAL.** Scalar layer complete as stated; joining to the full
TEER state dynamics, measured quantities, and neighbouring stages
(prose-cited only, not imported) is not done.

**Not claimed.** no claim any bundle is legally enforceable as stated. Witness numbers are stated numbers, not measurements.
-/

namespace OwnershipRightsOntology

noncomputable section

structure RightsLedger where
  /-- use rights held. -/
  useRights : ℝ
  /-- control rights held. -/
  controlRights : ℝ
  /-- income rights held. -/
  incomeRights : ℝ
  /-- transfer rights held. -/
  transferRights : ℝ
  /-- residual decision rights held. -/
  residualRights : ℝ
  /-- liability borne. -/
  liabilityBorne : ℝ

/-- Aggregate of the first five supplied quantities. -/
def totalRights (a : RightsLedger) : ℝ :=
  a.useRights + a.controlRights + a.incomeRights + a.transferRights + a.residualRights

/-- Aggregate minus the final due quantity. -/
def rightsSlack (a : RightsLedger) : ℝ :=
  totalRights a - a.liabilityBorne

theorem total_eq (a : RightsLedger) :
    totalRights a = a.useRights + a.controlRights + a.incomeRights + a.transferRights + a.residualRights := rfl

theorem slack_pos_iff (a : RightsLedger) :
    0 < rightsSlack a ↔ a.liabilityBorne < totalRights a := by
  unfold rightsSlack
  constructor <;> intro h <;> linarith

theorem slack_nonneg_of_due_le_total (a : RightsLedger)
    (h : a.liabilityBorne ≤ totalRights a) : 0 ≤ rightsSlack a := by
  unfold rightsSlack; linarith

/-- NEGATIVE: positive aggregate does not give positive slack. -/
theorem positive_total_negative_slack_NEGATIVE :
    0 < totalRights ⟨10, 10, 10, 10, 10, 60⟩ ∧ rightsSlack ⟨10, 10, 10, 10, 10, 60⟩ < 0 := by
  simp only [totalRights, rightsSlack]; norm_num

/-- Cited existing leg, instantiated; used in `headline`. -/
theorem cited_leg :
    0 < ControlRights.gain (1 / 2) 4 0 ↔ 0 < (4 : ℝ) :=
  ControlRights.aligned_iff (by norm_num)

theorem headline (a : RightsLedger) (h : a.liabilityBorne < totalRights a) :
    0 < rightsSlack a ∧ (0 < ControlRights.gain (1 / 2) 4 0 ↔ 0 < (4 : ℝ)) :=
  ⟨(slack_pos_iff a).2 h, cited_leg⟩

theorem witness_concrete :
    0 < rightsSlack ⟨10, 10, 10, 10, 10, 40⟩ ∧ 0 ≤ rightsSlack ⟨10, 10, 10, 10, 10, 40⟩ := by
  simp only [totalRights, rightsSlack]; norm_num

end

end OwnershipRightsOntology

#print axioms OwnershipRightsOntology.RightsLedger
#print axioms OwnershipRightsOntology.totalRights
#print axioms OwnershipRightsOntology.rightsSlack
#print axioms OwnershipRightsOntology.total_eq
#print axioms OwnershipRightsOntology.slack_pos_iff
#print axioms OwnershipRightsOntology.slack_nonneg_of_due_le_total
#print axioms OwnershipRightsOntology.positive_total_negative_slack_NEGATIVE
#print axioms OwnershipRightsOntology.cited_leg
#print axioms OwnershipRightsOntology.headline
#print axioms OwnershipRightsOntology.witness_concrete
