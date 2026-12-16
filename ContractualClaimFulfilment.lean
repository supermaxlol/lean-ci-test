/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import StatesToRights

/-!
# Contractual claim fulfilment (Stage 1553)

TEER roadmap 1517--1616, Milestone 34 (1547--1556), events, recognition and contractual claims, Stage 1553: `ContractualClaimFulfilment`.
Separate draft in `workspace/drafts-1517-1616/`; not integrated into the
formal library, and neighbouring draft stages are prose-cited only, not
imported. Roadmap requirement: Establish conditions for obligations to be fulfilled, discharged or remain outstanding.

Overlap: landed `ContractLifecycle`, `RecognisedReceipts` and `FinancingClaims` already treat fulfilment and settlement; this file is a bridge/interface layer joining a scalar paid/outstanding split to the landed waterfall total.

**Results.**

* `paidAmount`
* `outstandingAmount`
* `fulfilled_of_resources`
* `paid_le_claim`
* `shortfall_outstanding_NEGATIVE`
* `headline` (proof uses `StatesToRights.settled_mono`)
* `witness_concrete`

The NEGATIVE and the concrete witness are among the results above.

**Supplied:** the claim amount, available resources, and the waterfall capacity and claims in the headline.
**Derived:** the paid amount, the outstanding amount, the fulfilment condition, and the NEGATIVE.

**Built on.** `StatesToRights.settled_mono`, used directly in the `headline` proof; the scalar quantity is linked to the existing quantity by hypothesis, not conjoined as a separate leg.

**Status: PARTIAL.** The stated layer above is complete as stated. Not
yet joined: the full canonical TEER state and transition, derivation of
the supplied quantities from earlier TEER stages, empirical measurement,
and integration with neighbouring stages.

**Not claimed.** No claim that partial payment discharges a claim legally, or that resources are liquid when needed. Witness numbers are stated numbers, not measurements.
-/

namespace ContractualClaimFulfilment

noncomputable section

def paidAmount (claim resources : ℝ) : ℝ := min claim resources

def outstandingAmount (claim resources : ℝ) : ℝ :=
  claim - paidAmount claim resources

theorem fulfilled_of_resources (claim resources : ℝ)
    (h : claim ≤ resources) :
    paidAmount claim resources = claim ∧
    outstandingAmount claim resources = 0 := by
  unfold outstandingAmount paidAmount
  rw [min_eq_left h]
  constructor <;> ring

theorem paid_le_claim (claim resources : ℝ) :
    paidAmount claim resources ≤ claim := by
  unfold paidAmount
  exact min_le_left claim resources

/-- NEGATIVE: resources below the claim leave a positive outstanding
amount; the obligation is not fulfilled by intention. -/
theorem shortfall_outstanding_NEGATIVE :
    paidAmount 100 60 = 60 ∧ outstandingAmount 100 60 = 40 ∧
    0 < outstandingAmount 100 60 := by
  unfold outstandingAmount paidAmount; norm_num

theorem headline {P K : Type*} [DecidableEq K]
    {adm upholds closed : ℕ → Prop} {s t : DisputeFinality.St}
    (hrun : DisputeFinality.Run adm upholds closed s t)
    (cs : List (EscPrimitives.Contract P K)) (hh : List (EscPrimitives.Event K)) :
    paidAmount (((EventEconomy.payable cs hh t.paid) : ℕ) : ℝ)
        (((EventEconomy.payable cs hh s.paid) : ℕ) : ℝ) =
      (((EventEconomy.payable cs hh s.paid) : ℕ) : ℝ) := by
  unfold paidAmount
  exact min_eq_right (by exact_mod_cast StatesToRights.settled_mono hrun cs hh)

theorem witness_concrete :
    paidAmount 80 100 = 80 ∧ outstandingAmount 80 100 = 0 := by
  unfold outstandingAmount paidAmount; norm_num

#print axioms ContractualClaimFulfilment.paidAmount
#print axioms ContractualClaimFulfilment.outstandingAmount
#print axioms ContractualClaimFulfilment.fulfilled_of_resources
#print axioms ContractualClaimFulfilment.paid_le_claim
#print axioms ContractualClaimFulfilment.shortfall_outstanding_NEGATIVE
#print axioms ContractualClaimFulfilment.headline
#print axioms ContractualClaimFulfilment.witness_concrete

end

end ContractualClaimFulfilment
