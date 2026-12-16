/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import RightsObligations

/-!
# ESC claim reconciliation (Stage 1556)

TEER roadmap 1517--1616, Milestone 34 (1547--1556), events, recognition and contractual claims, Stage 1556: `ESCClaimReconciliation`.
Separate draft in `workspace/drafts-1517-1616/`; not integrated into the
formal library, and neighbouring draft stages are prose-cited only, not
imported. Roadmap requirement: Prove consistency across events, recognised states, contracts, payments and remaining obligations.

Overlap: landed `ESCIntegratedSettlementEquilibrium`, `EscTransition` and `RightsObligations`, and the separate draft stage 1456 on ESC settlement, already reconcile ESC claims; this file is a bridge/interface layer joining owed/settled/outstanding accounting to the landed duty-right identity.

**Results.**

* `outstandingClaim`
* `reconciliation_identity`
* `outstanding_nonneg_iff`
* `over_settlement_NEGATIVE`
* `cited_leg`
* `headline`
* `witness_concrete`

The NEGATIVE and the concrete witness are among the results above;
`headline` joins the principal result of this layer with `cited_leg`,
the landed result cited whole and not re-derived.

**Supplied:** owed and settled amounts, and the obligation list in the cited leg.
**Derived:** the outstanding amount, the reconciliation identity, its sign condition, and the NEGATIVE.

**Built on.** `RightsObligations`: `RightsObligations.duty_eq_right`, cited whole through
`cited_leg` and composed in `headline`.

**Status: PARTIAL.** The stated layer above is complete as stated. Not
yet joined: the full canonical TEER state and transition, derivation of
the supplied quantities from earlier TEER stages, empirical measurement,
and integration with neighbouring stages.

**Not claimed.** No claim that a reconciled ledger is cash, that obligations are enforceable, or that recognition was truthful. Witness numbers are stated numbers, not measurements.
-/

namespace ESCClaimReconciliation

noncomputable section

def outstandingClaim (owed settled : ℝ) : ℝ := owed - settled

theorem reconciliation_identity (owed settled : ℝ) :
    owed = settled + outstandingClaim owed settled := by
  unfold outstandingClaim; ring

theorem outstanding_nonneg_iff (owed settled : ℝ) :
    0 ≤ outstandingClaim owed settled ↔ settled ≤ owed := by
  unfold outstandingClaim
  constructor <;> intro h <;> linarith

/-- NEGATIVE: settling more than is owed leaves a negative outstanding
claim; reconciliation exposes over-settlement rather than hiding it. -/
theorem over_settlement_NEGATIVE :
    outstandingClaim 100 120 = -20 ∧ outstandingClaim 100 120 < 0 := by
  unfold outstandingClaim; norm_num

/-- Cited landed leg: total duties equal total rights over an obligation
list (`RightsObligations.duty_eq_right`), cited whole. -/
theorem cited_leg {P : Type*} [DecidableEq P] [Fintype P]
    (os : List (EscPrimitives.Obligation P)) :
    ∑ p, RightsObligations.duty os p =
      ∑ p, RightsObligations.right os p :=
  RightsObligations.duty_eq_right os

theorem headline {P : Type*} [DecidableEq P] [Fintype P]
    (os : List (EscPrimitives.Obligation P)) (owed settled : ℝ) :
    owed = settled + outstandingClaim owed settled ∧
    ∑ p, RightsObligations.duty os p =
      ∑ p, RightsObligations.right os p :=
  ⟨reconciliation_identity owed settled, cited_leg os⟩

theorem witness_concrete :
    outstandingClaim 100 75 = 25 ∧ 100 = 75 + outstandingClaim 100 75 := by
  unfold outstandingClaim; norm_num

#print axioms ESCClaimReconciliation.outstandingClaim
#print axioms ESCClaimReconciliation.reconciliation_identity
#print axioms ESCClaimReconciliation.outstanding_nonneg_iff
#print axioms ESCClaimReconciliation.over_settlement_NEGATIVE
#print axioms ESCClaimReconciliation.cited_leg
#print axioms ESCClaimReconciliation.headline
#print axioms ESCClaimReconciliation.witness_concrete

end

end ESCClaimReconciliation
