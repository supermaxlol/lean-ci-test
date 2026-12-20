/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/

import SingleGateSemantics1821

/-!
# Gate outcome semantics: five distinct institutional states (Stage 1822)

Plan objective (Phase B): prove distinct semantics for approval, denial,
pending and conditional decisions, with referred as the fifth outcome
(plan Part II.3). Conditional (satisfy a stated condition), pending
(await verification) and referred (apply to another authority) neither
grant access nor finally deny it; only approval grants, and denial is
the only decisive refusal. Collapsing the five states to a Boolean
destroys exactly the information the applicant needs.

Headline: every outcome falls in exactly one semantic class; the branch
conditions of Stage 1818 `evaluate` produce the named outcomes with named
reasons; all five are exhibited on the common path.

Composition (exact): Stage 1818 `witness_1818`,
`non_denial_outcomes_distinct`, `boolean_collapse_NEGATIVE`, `nextStep`,
`collapseOutcome`. Salvage: none from the superseded 1822 file (gate
composition, renames to 1828's core per remap); outcome semantics was
missing, not misnamed.

**Status: PARTIAL.** Semantics are stipulated per outcome and exhibited
through one evaluation function; what conditional/pending/referred oblige
other institutions to do is Phases C-D. Counts 0/2/10 unchanged.

-/

namespace InstitutionalAccessControl

/-- Only approval grants access. -/
def GrantsAccess (o : GateOutcome) : Prop := o = GateOutcome.approved

/-- Denial is the only decisive refusal (appeal aside, Phase D). -/
def FinalDenial (o : GateOutcome) : Prop := o = GateOutcome.denied

/-- Conditional: access neither granted nor finally denied; a stated
condition must be satisfied first. -/
def AwaitsCondition (o : GateOutcome) : Prop := o = GateOutcome.conditional

/-- Pending: a verification step is outstanding. -/
def AwaitsVerification (o : GateOutcome) : Prop := o = GateOutcome.pending

/-- Referred: another authority is the right decision-maker. -/
def ReferredElsewhere (o : GateOutcome) : Prop := o = GateOutcome.referred

/-- Headline leg 1 (PARTIAL as a stage, proved in-model): the five
semantic classes partition the outcomes -- each outcome is in exactly one
class, and the three intermediate states grant nothing and finally deny
nothing. -/
theorem outcome_semantics_partition (o : GateOutcome) :
    (GrantsAccess o ∧ ¬ FinalDenial o) ∨
      (FinalDenial o ∧ ¬ GrantsAccess o) ∨
      (AwaitsCondition o ∧ ¬ GrantsAccess o ∧ ¬ FinalDenial o) ∨
      (AwaitsVerification o ∧ ¬ GrantsAccess o ∧ ¬ FinalDenial o) ∨
      (ReferredElsewhere o ∧ ¬ GrantsAccess o ∧ ¬ FinalDenial o) := by
  cases o <;> simp [GrantsAccess, FinalDenial, AwaitsCondition,
    AwaitsVerification, ReferredElsewhere]

/-- Headline leg 2: branch semantics of evaluation. Scope mismatch refers
(it is not a denial of the claim); unverified in-scope evidence pends. -/
theorem evaluate_branch_semantics (spec : GateSpec) (c : Claim)
    (ev : EvidenceRecord) (facilities : List Facility) (t : Time) :
    (ev.scope ≠ spec.rulebook.requiredScope →
      (evaluate spec c ev facilities t).outcome = GateOutcome.referred ∧
        (evaluate spec c ev facilities t).reasons =
          [Reason.scopeMismatch]) ∧
    (ev.scope = spec.rulebook.requiredScope →
      ev.verification ≠ VerificationStatus.verified →
      (evaluate spec c ev facilities t).outcome = GateOutcome.pending ∧
        (evaluate spec c ev facilities t).reasons =
          [Reason.verificationPending]) := by
  constructor
  · intro h
    unfold evaluate
    simp [h]
  · intro hscope hver
    unfold evaluate
    simp [hscope, hver]

/-- Witness: all five outcomes exhibited on common-path variants (Stage
1818 `witness_1818`), each in its semantic class, with distinct next
steps for the non-denial states (Stage 1818
`non_denial_outcomes_distinct`). -/
theorem witness_1822 :
    GrantsAccess (evaluate recognitionGateSpec herdClaim canonicalEvidence
        [] 10).outcome ∧
      FinalDenial (evaluate recognitionGateSpec herdClaim
        { canonicalEvidence with integrity := IntegrityStatus.compromised }
        [] 10).outcome ∧
      AwaitsCondition (evaluate financingGateSpec herdClaim
        canonicalEvidence [] 10).outcome ∧
      AwaitsVerification (evaluate recognitionGateSpec herdClaim
        { canonicalEvidence with
          verification := VerificationStatus.unverified } [] 10).outcome ∧
      ReferredElsewhere (evaluate recognitionGateSpec herdClaim
        { canonicalEvidence with scope := EvidenceScope.health } [] 10).outcome ∧
      nextStep GateOutcome.conditional ≠ nextStep GateOutcome.denied ∧
      nextStep GateOutcome.pending ≠ nextStep GateOutcome.denied ∧
      nextStep GateOutcome.referred ≠ nextStep GateOutcome.denied :=
  ⟨witness_1818.1, witness_1818.2.1, witness_1818.2.2.1,
    witness_1818.2.2.2.1, witness_1818.2.2.2.2,
    non_denial_outcomes_distinct.2.2.2.1,
    non_denial_outcomes_distinct.2.2.2.2, by decide⟩

/-- NEGATIVE (dropped hypothesis: the five-outcome distinction). Boolean
collapse identifies conditional, pending, referred and denied while their
semantics and next steps differ (Stage 1818 `boolean_collapse_NEGATIVE`,
extended to referred): a system reporting only pass/fail cannot tell an
applicant whether to satisfy a condition, await verification, apply
elsewhere, or appeal a denial. -/
theorem outcome_collapse_NEGATIVE :
    collapseOutcome GateOutcome.conditional =
        collapseOutcome GateOutcome.denied ∧
      collapseOutcome GateOutcome.pending =
        collapseOutcome GateOutcome.denied ∧
      collapseOutcome GateOutcome.referred =
        collapseOutcome GateOutcome.denied ∧
      ¬ AwaitsCondition GateOutcome.denied ∧
      ¬ AwaitsVerification GateOutcome.denied ∧
      ¬ ReferredElsewhere GateOutcome.denied :=
  ⟨boolean_collapse_NEGATIVE.1, boolean_collapse_NEGATIVE.2.1, rfl,
    by simp [AwaitsCondition], by simp [AwaitsVerification],
    by simp [ReferredElsewhere]⟩

end InstitutionalAccessControl

#print axioms InstitutionalAccessControl.outcome_semantics_partition
#print axioms InstitutionalAccessControl.evaluate_branch_semantics
#print axioms InstitutionalAccessControl.witness_1822
#print axioms InstitutionalAccessControl.outcome_collapse_NEGATIVE
