/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import RightsObligations

/-!
# Contractual claim ontology (Stage 1522)

TEER roadmap 1517--1616, Stage 1522: `ContractualClaimOntology`. Integrated stage, not
integrated into the formal library. Overlap class and exact reuse are in
`OVERLAP_AUDIT_1517_1616.md`. This file proves only the stated scalar
layer; it does not redefine the canonical state, the viability kernel,
ESC settlement, organs, or Gamma.

**Results.**

* `ClaimLedger` and `totalClaims` / `claimSlack`
* `total_eq`, `slack_pos_iff`, `slack_nonneg_of_due_le_total`
* `hlink_drop_NEGATIVE` (NEGATIVE)
* `headline` (proof uses `RightsObligations.no_recognition_no_duty`)
* `witness_concrete` (concrete headline instance)

**Supplied:** claim totals by type and priority.
**Derived:** aggregate claims, slack over fulfilled, NEGATIVE.


**Built on.** `RightsObligations.no_recognition_no_duty`, used directly in the `headline` proof; the scalar quantity is linked to the existing quantity by hypothesis, not conjoined as a separate leg.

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

/-- NEGATIVE: same empty contract book, with `hlink` dropped. The
book has length `0` while the ledger total is `50`, and slack `45`
is not `-claimsFulfilled`. -/
theorem hlink_drop_NEGATIVE :
    ¬ totalClaims ⟨10, 10, 10, 10, 10, 5⟩ =
        ((RightsObligations.book
          ([] : List (EscPrimitives.Contract Unit Unit))
          ([] : List (EscPrimitives.Event Unit)) ∅).length : ℝ) ∧
      ¬ claimSlack ⟨10, 10, 10, 10, 10, 5⟩ =
        -(⟨10, 10, 10, 10, 10, 5⟩ : ClaimLedger).claimsFulfilled := by
  refine ⟨by norm_num [totalClaims, RightsObligations.book], ?_⟩
  simp only [claimSlack, totalClaims]
  norm_num

theorem headline {P K : Type*} [DecidableEq K] (a : ClaimLedger)
    (cs : List (EscPrimitives.Contract P K)) (h : List (EscPrimitives.Event K))
    (hlink : totalClaims a = ((RightsObligations.book cs h ∅).length : ℝ)) :
    claimSlack a = -a.claimsFulfilled := by
  have hb := RightsObligations.no_recognition_no_duty cs h
  unfold claimSlack
  rw [hlink, hb]
  simp

theorem witness_concrete :
    totalClaims ⟨0, 0, 0, 0, 0, 5⟩ =
        ((RightsObligations.book
          ([] : List (EscPrimitives.Contract Unit Unit))
          ([] : List (EscPrimitives.Event Unit)) ∅).length : ℝ) ∧
      claimSlack ⟨0, 0, 0, 0, 0, 5⟩ =
        -(⟨0, 0, 0, 0, 0, 5⟩ : ClaimLedger).claimsFulfilled := by
  have hlink : totalClaims ⟨0, 0, 0, 0, 0, 5⟩ =
      ((RightsObligations.book
        ([] : List (EscPrimitives.Contract Unit Unit))
        ([] : List (EscPrimitives.Event Unit)) ∅).length : ℝ) := by
    simp [totalClaims, RightsObligations.book]
  exact ⟨hlink, headline _ [] [] hlink⟩

end

end ContractualClaimOntology

#print axioms ContractualClaimOntology.ClaimLedger
#print axioms ContractualClaimOntology.totalClaims
#print axioms ContractualClaimOntology.claimSlack
#print axioms ContractualClaimOntology.total_eq
#print axioms ContractualClaimOntology.slack_pos_iff
#print axioms ContractualClaimOntology.slack_nonneg_of_due_le_total
#print axioms ContractualClaimOntology.hlink_drop_NEGATIVE
#print axioms ContractualClaimOntology.headline
#print axioms ContractualClaimOntology.witness_concrete
