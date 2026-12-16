/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import EvidenceAdmission

/-!
# Institutional event recognition (Stage 1549)

TEER roadmap 1517--1616, Milestone 34 (1547--1556), events, recognition and contractual claims, Stage 1549: `InstitutionalEventRecognition`.
Separate draft in `workspace/drafts-1517-1616/`; not integrated into the
formal library, and neighbouring draft stages are prose-cited only, not
imported. Roadmap requirement: Define how evidence and institutional rules generate recognised economic states.

Overlap: landed `EvidenceAdmission`, `EconomicEventRecognition` and `RecognisedReceipts`, and the separate draft stage 1452 on autonomous event recognition, already treat recognition error; this file is a bridge/interface layer joining the signed-error accounting to the landed quorum condition, not a rival recognition rule.

**Results.**

* `recognisedOutput`
* `recognition_error_exact`
* `exact_recognition_iff`
* `recognised_without_production_NEGATIVE`
* `cited_leg`
* `headline`
* `witness_concrete`

The NEGATIVE and the concrete witness are among the results above;
`headline` joins the principal result of this layer with `cited_leg`,
the landed result cited whole and not re-derived.

**Supplied:** true output, false-positive and false-negative quantities, and the admission data in the cited leg.
**Derived:** recognised output, its exact signed error, the exactness condition, and the NEGATIVE.

**Built on.** `EvidenceAdmission`: `EvidenceAdmission.admits_quorum`, cited whole through
`cited_leg` and composed in `headline`.

**Status: PARTIAL.** The stated layer above is complete as stated. Not
yet joined: the full canonical TEER state and transition, derivation of
the supplied quantities from earlier TEER stages, empirical measurement,
and integration with neighbouring stages.

**Not claimed.** No claim that recognised output equals true output, that quorum members are honest, or that errors are observable. Witness numbers are stated numbers, not measurements.
-/

namespace InstitutionalEventRecognition

noncomputable section

def recognisedOutput (trueOutput falsePos falseNeg : ℝ) : ℝ :=
  trueOutput + falsePos - falseNeg

theorem recognition_error_exact (trueOutput falsePos falseNeg : ℝ) :
    recognisedOutput trueOutput falsePos falseNeg - trueOutput =
      falsePos - falseNeg := by
  unfold recognisedOutput; ring

theorem exact_recognition_iff (trueOutput falsePos falseNeg : ℝ) :
    recognisedOutput trueOutput falsePos falseNeg = trueOutput ↔
      falsePos = falseNeg := by
  unfold recognisedOutput
  constructor <;> intro h <;> linarith

/-- NEGATIVE: recognised output can be positive when nothing was
produced; institutional recognition is not truth. -/
theorem recognised_without_production_NEGATIVE :
    recognisedOutput 0 10 0 = 10 ∧ 0 < recognisedOutput 0 10 0 := by
  unfold recognisedOutput; norm_num

/-- Cited landed leg: admission implies the authorised quorum was met
(`EvidenceAdmission.admits_quorum`), cited whole. -/
theorem cited_leg {A K : Type*} {auth : Finset A} {k w t : ℕ}
    {r : A → Bool} {e : EscPrimitives.Event K}
    (h : EvidenceAdmission.Admits auth k w r t e) :
    k ≤ EvidenceAdmission.authYes auth r :=
  EvidenceAdmission.admits_quorum h

theorem headline {A K : Type*} {auth : Finset A} {k w t : ℕ}
    {r : A → Bool} {e : EscPrimitives.Event K}
    (h : EvidenceAdmission.Admits auth k w r t e)
    (trueOutput falsePos falseNeg : ℝ) :
    recognisedOutput trueOutput falsePos falseNeg - trueOutput =
      falsePos - falseNeg ∧
    k ≤ EvidenceAdmission.authYes auth r :=
  ⟨recognition_error_exact trueOutput falsePos falseNeg, cited_leg h⟩

theorem witness_concrete :
    recognisedOutput 100 3 1 = 102 ∧
    recognisedOutput 100 3 1 - 100 = 2 := by
  unfold recognisedOutput; norm_num

#print axioms InstitutionalEventRecognition.recognisedOutput
#print axioms InstitutionalEventRecognition.recognition_error_exact
#print axioms InstitutionalEventRecognition.exact_recognition_iff
#print axioms InstitutionalEventRecognition.recognised_without_production_NEGATIVE
#print axioms InstitutionalEventRecognition.cited_leg
#print axioms InstitutionalEventRecognition.headline
#print axioms InstitutionalEventRecognition.witness_concrete

end

end InstitutionalEventRecognition
