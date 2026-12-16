/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import RightsObligations

/-!
# Contractual claim ontology (Stage 1522)

TEER roadmap 1517--1616, Stage 1522: `ContractualClaimOntology`. Separate draft, not
integrated into the formal library. Overlap class and exact reuse are in
`OVERLAP_AUDIT_1517_1616.md`. This file proves only the stated scalar
layer; it does not redefine the canonical state, the viability kernel,
ESC settlement, organs, or Gamma.

**Results.**

* `ClaimLedger` and `totalClaims` / `claimSlack`
* `total_eq`, `slack_pos_iff`, `slack_nonneg_of_due_le_total`
* `positive_total_negative_slack_NEGATIVE` (NEGATIVE)
* `cited_leg`, `headline` (headline proof uses `cited_leg`), `witness_concrete`

**Supplied:** claim totals by type and priority.
**Derived:** aggregate claims, slack over fulfilled, NEGATIVE.

**Built on.** `RightsObligations.no_recognition_no_duty`; ESC contracts imported, not redefined, instantiated as `cited_leg` and used in `headline`.

**Status: PARTIAL.** Scalar layer complete as stated; joining to the full
TEER state dynamics, measured quantities, and neighbouring stages
(prose-cited only, not imported) is not done.

**Not claimed.** no claim priority ordering is legally settled by this typing. Witness numbers are stated numbers, not measurements.
-/

namespace ContractualClaimOntology

noncomputable section

structure ClaimLedger where
  /-- obligations open. -/
  obligationsOpen : ℝ
  /-- entitlements open. -/
  entitlementsOpen : ℝ
  /-- contingent claims. -/
  contingentClaims : ℝ
  /-- senior-priority claims. -/
  seniorClaims : ℝ
  /-- junior-priority claims. -/
  juniorClaims : ℝ
  /-- claims fulfilled. -/
  claimsFulfilled : ℝ

/-- Aggregate of the first five supplied quantities. -/
def totalClaims (a : ClaimLedger) : ℝ :=
  a.obligationsOpen + a.entitlementsOpen + a.contingentClaims + a.seniorClaims + a.juniorClaims

/-- Aggregate minus the final due quantity. -/
def claimSlack (a : ClaimLedger) : ℝ :=
  totalClaims a - a.claimsFulfilled

theorem total_eq (a : ClaimLedger) :
    totalClaims a = a.obligationsOpen + a.entitlementsOpen + a.contingentClaims + a.seniorClaims + a.juniorClaims := rfl

theorem slack_pos_iff (a : ClaimLedger) :
    0 < claimSlack a ↔ a.claimsFulfilled < totalClaims a := by
  unfold claimSlack
  constructor <;> intro h <;> linarith

theorem slack_nonneg_of_due_le_total (a : ClaimLedger)
    (h : a.claimsFulfilled ≤ totalClaims a) : 0 ≤ claimSlack a := by
  unfold claimSlack; linarith

/-- NEGATIVE: positive aggregate does not give positive slack. -/
theorem positive_total_negative_slack_NEGATIVE :
    0 < totalClaims ⟨10, 10, 10, 10, 10, 60⟩ ∧ claimSlack ⟨10, 10, 10, 10, 10, 60⟩ < 0 := by
  simp only [totalClaims, claimSlack]; norm_num

/-- Cited existing leg, instantiated; used in `headline`. -/
theorem cited_leg :
    RightsObligations.book ([] : List (EscPrimitives.Contract Unit Unit))
        ([] : List (EscPrimitives.Event Unit)) ∅ = [] :=
  RightsObligations.no_recognition_no_duty [] []

theorem headline (a : ClaimLedger) (h : a.claimsFulfilled < totalClaims a) :
    0 < claimSlack a ∧ RightsObligations.book ([] : List (EscPrimitives.Contract Unit Unit))
        ([] : List (EscPrimitives.Event Unit)) ∅ = [] :=
  ⟨(slack_pos_iff a).2 h, cited_leg⟩

theorem witness_concrete :
    0 < claimSlack ⟨10, 10, 10, 10, 10, 40⟩ ∧ 0 ≤ claimSlack ⟨10, 10, 10, 10, 10, 40⟩ := by
  simp only [totalClaims, claimSlack]; norm_num

end

end ContractualClaimOntology

#print axioms ContractualClaimOntology.ClaimLedger
#print axioms ContractualClaimOntology.totalClaims
#print axioms ContractualClaimOntology.claimSlack
#print axioms ContractualClaimOntology.total_eq
#print axioms ContractualClaimOntology.slack_pos_iff
#print axioms ContractualClaimOntology.slack_nonneg_of_due_le_total
#print axioms ContractualClaimOntology.positive_total_negative_slack_NEGATIVE
#print axioms ContractualClaimOntology.cited_leg
#print axioms ContractualClaimOntology.headline
#print axioms ContractualClaimOntology.witness_concrete
