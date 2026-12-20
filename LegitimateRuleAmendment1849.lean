/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Shehzad Ahmed
-/
import ImmutableRuleVersion1848

/-!
# Legitimate rule amendment: proposal, review, adoption (Stage 1849)

Plan objective (Phase E): define authorized rule proposals, review
and adoption. An amendment is procedurally valid here when: the
proposer and adopter hold the amendment power in the Stage 1845
matrix (so the bank, holding authorization and enforcement, cannot
amend the rules it operates under -- Stage 1846 incompatibility); an
independent reviewer holding the audit power reviews before adoption;
the new rulebook is the next version, not a rewrite of the old
(Stage 1848); adoption appends to the archive; and application is
prospective, decisions before adoption keeping their governing
version.

**Normative legitimacy is OPEN.** Procedural validity in this model
does not establish that the amended rule is legitimate, any more
than Stage 1819 rule-relative correctness established legitimacy of
the rule applied. The stage name carries the plan's word; the proved
content is authorized procedure, and the legitimacy gap is stated,
not closed by definition.

Salvage (audited, 0 keep as-is): rule-challenge/amend idea of the
superseded contestability draft, rebuilt with authorization checks
against the matrix; its supplied amendment authority is exactly what
is no longer supplied.

Composition (exact): Stage 1845 `Controls`, Stage 1846
`Incompatible` / `canonical_separation`, Stage 1848 `AppendOnly` /
`canonical_archive_preservation`, Stage 1839 `IndependentOf`.

**Status: PARTIAL, legitimacy OPEN.** Counts 0 closed-conditional /
2 NEGATIVE-bounded / 10 PARTIAL unchanged.
-/

namespace InstitutionalAccessControl

/-- A rule amendment proposal: who proposes, who reviews, who adopts,
the rulebooks before and after, and the three times. -/
structure AmendmentProposal where
  proposer : Institution
  reviewer : Institution
  adopter : Institution
  oldRulebook : Rulebook
  newRulebook : Rulebook
  proposedAt : Time
  reviewedAt : Time
  adoptedAt : Time
  deriving DecidableEq, Repr

/-- Procedurally valid amendment (legitimacy of the resulting rule is
a separate, OPEN question): amendment power held by proposer and
adopter, audit power held by a reviewer independent of the proposer,
review between proposal and adoption, next version number, old
rulebook archived, adoption append-only. -/
def ValidAmendmentProcedure (gov : Governance) (m : AuthorityMatrix)
    (archiveBefore archiveAfter : RuleArchive)
    (a : AmendmentProposal) : Prop :=
  Controls m a.proposer Power.amendment ∧
    Controls m a.adopter Power.amendment ∧
    Controls m a.reviewer Power.audit ∧
    IndependentOf gov a.reviewer a.proposer ∧
    a.proposedAt ≤ a.reviewedAt ∧
    a.reviewedAt ≤ a.adoptedAt ∧
    a.newRulebook.version.version = a.oldRulebook.version.version + 1 ∧
    a.oldRulebook ∈ archiveBefore ∧
    archiveAfter = archiveBefore ++ [a.newRulebook]

/-- Canonical amendment: the rule authority proposes and adopts
version 2, the auditor reviews, on the common path archive. -/
def canonicalAmendment : AmendmentProposal where
  proposer := ruleAuthority
  reviewer := auditorInst
  adopter := ruleAuthority
  oldRulebook := rulebookV1
  newRulebook := rulebookV2
  proposedAt := 15
  reviewedAt := 16
  adoptedAt := 17

/-- Headline (PARTIAL as a stage, proved in-model): the canonical
amendment is procedurally valid, adoption is the append-only archive
extension of Stage 1848, and it is prospective -- the canonical
decision at time 10, before adoption at 17, keeps rule version 1 and
its provenance still resolves afterwards. -/
theorem canonical_amendment_procedure :
    ValidAmendmentProcedure canonicalGovernance canonicalMatrix
        archiveV1 archiveV2 canonicalAmendment ∧
      AppendOnly archiveV1 archiveV2 ∧
      (evaluate recognitionGateSpec herdClaim canonicalEvidence [] 10).decidedAt
        < canonicalAmendment.adoptedAt ∧
      (evaluate recognitionGateSpec herdClaim canonicalEvidence [] 10).ruleVersion
        = ruleV1 ∧
      DecisionProvenanceResolves archiveV2
        (evaluate recognitionGateSpec herdClaim canonicalEvidence [] 10) := by
  refine ⟨⟨by decide, by decide, by decide, ?_, by decide, by decide,
    rfl, by decide, rfl⟩, canonical_archive_preservation.1, by decide,
    rfl, canonical_archive_preservation.2.2.1⟩
  exact ⟨by decide, by decide, by decide, by decide⟩

/-- Witness: amendment power is separated from operating power on the
common path -- the bank cannot amend, the registry cannot amend, and
the auditor who reviews holds no operating power; Stage 1846
separation is the matrix-level statement of the same check. -/
theorem witness_1849 :
    ValidAmendmentProcedure canonicalGovernance canonicalMatrix
        archiveV1 archiveV2 canonicalAmendment ∧
      ¬ Controls canonicalMatrix bank Power.amendment ∧
      ¬ Controls canonicalMatrix registry Power.amendment ∧
      ¬ Controls canonicalMatrix auditorInst Power.authorization ∧
      Incompatible Power.amendment Power.authorization ∧
      EffectivelySeparated canonicalGovernance canonicalMatrix :=
  ⟨canonical_amendment_procedure.1, by decide, by decide, by decide,
    by decide, canonical_separation.2⟩

/-- Bank self-amendment variant: the bank proposes and adopts a rule
change it would operate under. -/
def bankAmendment : AmendmentProposal :=
  { canonicalAmendment with proposer := bank, adopter := bank }

/-- Self-reviewed variant: the proposer reviews its own amendment. -/
def selfReviewedAmendment : AmendmentProposal :=
  { canonicalAmendment with reviewer := ruleAuthority }

/-- Retroactive rewrite variant: "amendment" that replaces version 1
in place instead of adopting version 2. -/
def rewriteAmendment : AmendmentProposal :=
  { canonicalAmendment with newRulebook := rewrittenRulebookV1 }

/-- NEGATIVE (dropped hypotheses: authorization, independent review,
next-version). Each variant fails procedural validity for its named
reason: the bank holds no amendment power, the proposer is not
independent of itself and holds no audit power, and a same-version
rewrite is not a next version. Procedure catches all three; none of
the three failures is a legitimacy judgement, which remains OPEN. -/
theorem unauthorized_amendment_NEGATIVE :
    ¬ ValidAmendmentProcedure canonicalGovernance canonicalMatrix
        archiveV1 archiveV2 bankAmendment ∧
      ¬ ValidAmendmentProcedure canonicalGovernance canonicalMatrix
        archiveV1 archiveV2 selfReviewedAmendment ∧
      ¬ ValidAmendmentProcedure canonicalGovernance canonicalMatrix
        archiveV1 [rulebookV1, rewrittenRulebookV1] rewriteAmendment := by
  refine ⟨?_, ?_, ?_⟩
  · intro h
    exact (by decide : ¬ Controls canonicalMatrix bank Power.amendment)
      h.1
  · intro h
    exact (by decide : ¬ Controls canonicalMatrix ruleAuthority
      Power.audit) h.2.2.1
  · intro h
    have hnext := h.2.2.2.2.2.2.1
    simp [rewriteAmendment, canonicalAmendment, rewrittenRulebookV1,
      rulebookV1] at hnext

end InstitutionalAccessControl

#print axioms InstitutionalAccessControl.canonical_amendment_procedure
#print axioms InstitutionalAccessControl.witness_1849
#print axioms InstitutionalAccessControl.unauthorized_amendment_NEGATIVE
