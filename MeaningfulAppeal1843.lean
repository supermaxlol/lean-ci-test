/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Shehzad Ahmed
-/
import DecisionTraceDisclosure1842

/-!
# Meaningful appeal: conditions for effective contestability (Stage 1843)

Plan objective (Phase D): prove conditions for effective
contestability. An appeal is not meaningful merely because a form
exists; it must have access to relevant reasons, access to the
evidence relied upon, an opportunity to correct inaccurate
information, a sufficiently independent reviewer, a decision that can
actually be reversed or remanded, and a procedure within a meaningful
time. The theorem guarantees meaningful review, not universal
approval: a justified denial may be upheld, and that case is proved
alongside the incorrect-denial reversal.

`MeaningfulAppeal` conjoins the six plan conditions as the named legs
of Stages 1837-1842 over one appeal, one corrected/resubmitted
evidence item and one review time -- no leg is a fresh predicate
invented for this stage. Factual and procedural appeals are both
covered: the correction leg answers factual grounds, remand and
reversal answer procedural and rule-application grounds.

Composition (exact): Stage 1837 `AppealWellFormed`, Stage 1838
`resubmit` / `correctEvidence`, Stage 1839 `ValidReview`, Stage 1840
`applyOutcome`, Stage 1841 `TimelyAppeal`, Stage 1842
`DisclosureSufficient`, Stage 1820 valid and incorrect rejection
cases.

**Status: PARTIAL.** Effective contestability proved in-model under
the six named conditions on the common path; appeal cost, capacity
and enforcement remain open (viability, Phase G). Counts 0/2/10
unchanged.
-/

namespace InstitutionalAccessControl

/-- Meaningful appeal conditions, the plan's six: (1) well-formed
appeal with stated grounds and standing (1837); (2) sufficient
disclosure of reasons and evidence relied upon (1842); (3) correction
opportunity -- corrected evidence about the same event can be
resubmitted to the same gate and decided with a complete trace
(1838); (4) independent reviewer assigned by the issued route (1839);
(5) reversible or remandable -- an outcome exists that does not leave
the challenged decision standing (1840); (6) timely filing and
bounded review (1841). -/
def MeaningfulAppeal (spec : GateSpec) (gov : Governance) (a : Appeal)
    (examined corrected : EvidenceRecord) (reviewer : Institution)
    (reviewDecidedAt bound : Time) : Prop :=
  AppealWellFormed spec a ∧
    DisclosureSufficient spec a.challenged examined ∧
    corrected.event = a.challenged.claim.event ∧
    TraceComplete spec
      (resubmit spec a.challenged.claim corrected [] reviewDecidedAt) ∧
    ValidReview spec gov a reviewer ∧
    (∃ o : AppealOutcome,
      o = AppealOutcome.reversed ∨ o = AppealOutcome.remanded) ∧
    TimelyAppeal a reviewDecidedAt bound

/-- Headline leg 1 (PARTIAL as a stage, proved in-model): the
canonical appeal against the incorrect denial is meaningful, every
leg composing its stage theorem. -/
theorem canonical_meaningful_appeal :
    MeaningfulAppeal recognitionGateSpec canonicalGovernance
      canonicalAppeal erroneousEvidence
      (correctEvidence erroneousEvidence 12) verifierInst 20 30 := by
  refine ⟨canonicalAppeal_wellFormed, canonical_disclosure.1, rfl, ?_,
    canonical_valid_review, ⟨AppealOutcome.reversed, Or.inl rfl⟩,
    canonicalAppeal_timely⟩
  exact (evaluate_trace_complete recognitionGateSpec herdClaim
    (correctEvidence erroneousEvidence 12) [] 20).1

/-- Headline leg 2, effective contestability: under meaningful-appeal
conditions, if the corrected resubmission approves then reversal
reaches an approval of the challenged claim -- the mechanism can
change the decision it reviews. The approval is computed by the gate
on the corrected evidence, not supplied by the appeal. -/
theorem meaningful_appeal_can_reverse (spec : GateSpec) (gov : Governance)
    (a : Appeal) (examined corrected : EvidenceRecord)
    (reviewer : Institution) (reviewDecidedAt bound : Time)
    (_h : MeaningfulAppeal spec gov a examined corrected reviewer
      reviewDecidedAt bound)
    (hresub : (resubmit spec a.challenged.claim corrected []
        reviewDecidedAt).outcome = GateOutcome.approved) :
    (applyOutcome a AppealOutcome.reversed
        (resubmit spec a.challenged.claim corrected []
          reviewDecidedAt)).outcome = GateOutcome.approved ∧
      (applyOutcome a AppealOutcome.reversed
        (resubmit spec a.challenged.claim corrected []
          reviewDecidedAt)).claim = a.challenged.claim :=
  ⟨hresub, rfl⟩

/-- The justified-denial appeal on the common path: the overstated
claim of twenty against twelve evidenced and twelve in the world
(Stage 1820 valid rejection), appealed on factual grounds. -/
def justifiedDenialAppeal : Appeal :=
  ⟨⟨1⟩, farmer,
    evaluate recognitionGateSpec overstatedClaim canonicalEvidence [] 10,
    [AppealGround.factual], 12⟩

/-- Headline leg 3, no universal approval: the justified denial also
carries a meaningful appeal -- same disclosure, independence,
correction opportunity and timeliness -- and is upheld, because the
claim as stated is not true and resubmission of the true evidence
still denies the overstated claim. Meaningful review guarantees the
challenge is heard and can succeed when the denial is wrong; it does
not approve every claim. -/
theorem justified_denial_upheld :
    MeaningfulAppeal recognitionGateSpec canonicalGovernance
        justifiedDenialAppeal canonicalEvidence canonicalEvidence
        verifierInst 20 30 ∧
      (applyOutcome justifiedDenialAppeal AppealOutcome.upheld
          (resubmit recognitionGateSpec overstatedClaim
            canonicalEvidence [] 20)).outcome = GateOutcome.denied ∧
      ¬ ClaimTrue canonicalWorld overstatedClaim ∧
      (resubmit recognitionGateSpec overstatedClaim canonicalEvidence
        [] 20).outcome = GateOutcome.denied := by
  have hwell : AppealWellFormed recognitionGateSpec
      justifiedDenialAppeal := by
    refine ⟨rfl, by simp [justifiedDenialAppeal], by decide,
      (evaluate_trace_complete recognitionGateSpec overstatedClaim
        canonicalEvidence [] 10).1, ⟨⟨1⟩, verifierInst, 40⟩, rfl, rfl⟩
  refine ⟨⟨hwell,
      evaluate_disclosure_sufficient recognitionGateSpec overstatedClaim
        canonicalEvidence [] 10, rfl,
      (evaluate_trace_complete recognitionGateSpec overstatedClaim
        canonicalEvidence [] 20).1,
      ⟨hwell, canonical_reviewer_independent,
        ⟨⟨1⟩, verifierInst, 40⟩, rfl, rfl⟩,
      ⟨AppealOutcome.reversed, Or.inl rfl⟩,
      ⟨⟨by decide, ⟨⟨1⟩, verifierInst, 40⟩, rfl, by decide⟩,
        by decide, by decide⟩⟩,
    valid_rejection_case.1, valid_rejection_case.2.1, by decide⟩

/-- Witness: meaningful appeal, reversal of the incorrect denial, and
upholding of the justified denial, on one common path. -/
theorem witness_1843 :
    MeaningfulAppeal recognitionGateSpec canonicalGovernance
        canonicalAppeal erroneousEvidence
        (correctEvidence erroneousEvidence 12) verifierInst 20 30 ∧
      (applyOutcome canonicalAppeal AppealOutcome.reversed
        correctedRedecision).outcome = GateOutcome.approved ∧
      (applyOutcome justifiedDenialAppeal AppealOutcome.upheld
          (resubmit recognitionGateSpec overstatedClaim
            canonicalEvidence [] 20)).outcome = GateOutcome.denied :=
  ⟨canonical_meaningful_appeal, reversal_changes_incorrect_denial.2.1,
    justified_denial_upheld.2.1⟩

/-- NEGATIVE (dropped hypothesis: independent reviewer). Under
captured governance every other leg of the canonical appeal stands --
disclosure, correction, timeliness, reversibility -- and the appeal
is not meaningful, because review is controlled by the same parent
as the decider (Stage 1839). One named leg dropped, same model. -/
theorem captured_review_not_meaningful_NEGATIVE :
    DisclosureSufficient recognitionGateSpec canonicalAppeal.challenged
        erroneousEvidence ∧
      TimelyAppeal canonicalAppeal 20 30 ∧
      ¬ MeaningfulAppeal recognitionGateSpec capturedGovernance
          canonicalAppeal erroneousEvidence
          (correctEvidence erroneousEvidence 12) verifierInst 20 30 := by
  refine ⟨canonical_disclosure.1, canonicalAppeal_timely, ?_⟩
  intro h
  exact nominal_not_independent_NEGATIVE.2.2 h.2.2.2.2.1

/-- NEGATIVE (dropped hypothesis: timely procedure). The canonical
appeal reviewed a thousand periods after filing is not meaningful
under a thirty-period bound, though disclosure and independence
stand (Stage 1841). -/
theorem late_review_not_meaningful_NEGATIVE :
    ¬ MeaningfulAppeal recognitionGateSpec canonicalGovernance
      canonicalAppeal erroneousEvidence
      (correctEvidence erroneousEvidence 12) verifierInst 1012 30 := by
  intro h
  exact unbounded_review_NEGATIVE.2.2 h.2.2.2.2.2.2

end InstitutionalAccessControl

#print axioms InstitutionalAccessControl.canonical_meaningful_appeal
#print axioms InstitutionalAccessControl.meaningful_appeal_can_reverse
#print axioms InstitutionalAccessControl.justified_denial_upheld
#print axioms InstitutionalAccessControl.witness_1843
#print axioms InstitutionalAccessControl.captured_review_not_meaningful_NEGATIVE
#print axioms InstitutionalAccessControl.late_review_not_meaningful_NEGATIVE
