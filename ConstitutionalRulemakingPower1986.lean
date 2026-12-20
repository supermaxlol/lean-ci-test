/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Shehzad Ahmed
-/
import ContractualLegalPower1985

/-!
# Constitutional rulemaking power (Stage 1986, Wave IV)

Plan: authority to establish and change institutional rules; who
can change the rules under which everyone else must operate.
Rulemaking authority is the Stage 1845 amendment power, exercised
only through the Stage 1849 procedurally valid amendment
(proposer/adopter hold amendment, independent auditor reviews,
next version, append-only archive, prospective application).
Bridge, not duplicate: no second amendment or rule type; this
stage adds the general separation corollary -- under Stage 1846
nominal separation a rulemaker neither authorises nor enforces
under its own rules -- and names the constitutional reading.

Overlap audit (exact): Stage 1849 `ValidAmendmentProcedure`,
`canonicalAmendment`, `bankAmendment`, `canonical_amendment_procedure`,
`witness_1849`, `unauthorized_amendment_NEGATIVE`; Stage 1848
`AppendOnly`; Stage 1846 `NominallySeparatedMatrix`,
`Incompatible`, `canonical_separation`; Stage 1845 `Controls`.
Part V: same rulebooks, archive and matrix as 1845-1852.
Part VII negative: wealth/operating power does not create
rulemaking authority (bank amendment fails); procedural validity
does not establish normative legitimacy (OPEN, as in 1849).

**Status: PARTIAL (conditional), legitimacy OPEN.** Counts
0 closed-conditional / 2 NEGATIVE-bounded / 10 PARTIAL unchanged.
Merged to main; not a tagged release.
-/

namespace InstitutionalPower

open InstitutionalAccessControl

/-- Rulemaking authority in a matrix: holding the amendment power.
A named projection of Stage 1845 `Controls`, not a new grant. -/
def RulemakingAuthority (m : AuthorityMatrix) (i : Institution) :
    Prop :=
  Controls m i Power.amendment

/-- General separation corollary: in a nominally separated matrix
(Stage 1846) a rulemaker holds neither authorization nor
enforcement -- it does not operate under rules it can rewrite. -/
theorem rulemaker_not_operator {m : AuthorityMatrix}
    {i : Institution} (hsep : NominallySeparatedMatrix m)
    (h : RulemakingAuthority m i) :
    ¬ Controls m i Power.authorization ∧
      ¬ Controls m i Power.enforcement :=
  ⟨fun ha => hsep i Power.amendment Power.authorization
      (by decide) ⟨h, ha⟩,
    fun he => hsep i Power.amendment Power.enforcement
      (by decide) ⟨h, he⟩⟩

/-- Headline (PARTIAL as a stage, proved in-model): the rule
authority's amendment is procedurally valid and prospective, the
archive extension is append-only, and neither bank nor registry
holds rulemaking authority. -/
theorem constitutionalRulemakingPower1986_PARTIAL :
    ValidAmendmentProcedure canonicalGovernance canonicalMatrix
        archiveV1 archiveV2 canonicalAmendment ∧
      AppendOnly archiveV1 archiveV2 ∧
      RulemakingAuthority canonicalMatrix ruleAuthority ∧
      ¬ RulemakingAuthority canonicalMatrix bank ∧
      ¬ RulemakingAuthority canonicalMatrix registry ∧
      (evaluate recognitionGateSpec herdClaim canonicalEvidence
          [] 10).decidedAt < canonicalAmendment.adoptedAt :=
  ⟨canonical_amendment_procedure.1,
    canonical_amendment_procedure.2.1,
    (by decide : Controls canonicalMatrix ruleAuthority
      Power.amendment),
    (by decide : ¬ Controls canonicalMatrix bank Power.amendment),
    (by decide : ¬ Controls canonicalMatrix registry
      Power.amendment),
    canonical_amendment_procedure.2.2.1⟩

/-- Witness (Test A): Stage 1849 witness composed with the
separation corollary applied to the rule authority. -/
theorem witness_1986 :
    ValidAmendmentProcedure canonicalGovernance canonicalMatrix
        archiveV1 archiveV2 canonicalAmendment ∧
      ¬ Controls canonicalMatrix ruleAuthority
          Power.authorization ∧
      ¬ Controls canonicalMatrix ruleAuthority
          Power.enforcement ∧
      EffectivelySeparated canonicalGovernance canonicalMatrix :=
  ⟨witness_1849.1,
    (rulemaker_not_operator canonical_separation.1
      (by decide : Controls canonicalMatrix ruleAuthority
        Power.amendment)).1,
    (rulemaker_not_operator canonical_separation.1
      (by decide : Controls canonicalMatrix ruleAuthority
        Power.amendment)).2,
    witness_1849.2.2.2.2.2⟩

/-- NEGATIVE (Test B, dropped hypotheses: rulemaking authority,
independent review, next version): the three Stage 1849 failures,
restated as constitutional failures -- operating power, self-review
and in-place rewrite each fail to change the rules validly. -/
theorem rulemaking_leg_drop_NEGATIVE :
    ¬ ValidAmendmentProcedure canonicalGovernance canonicalMatrix
        archiveV1 archiveV2 bankAmendment ∧
      ¬ ValidAmendmentProcedure canonicalGovernance canonicalMatrix
        archiveV1 archiveV2 selfReviewedAmendment ∧
      ¬ ValidAmendmentProcedure canonicalGovernance canonicalMatrix
        archiveV1 [rulebookV1, rewrittenRulebookV1]
        rewriteAmendment :=
  unauthorized_amendment_NEGATIVE

/-- Hollow audit (Test D): validity is not a field of the proposed
rulebook. The same new rulebook is validly adopted by the rule
authority and invalidly by the bank; only the proposer/adopter
legs change. -/
theorem rulemaking_not_supplied_hollow :
    ValidAmendmentProcedure canonicalGovernance canonicalMatrix
        archiveV1 archiveV2 canonicalAmendment ∧
      ¬ ValidAmendmentProcedure canonicalGovernance canonicalMatrix
        archiveV1 archiveV2 bankAmendment ∧
      bankAmendment.newRulebook = canonicalAmendment.newRulebook :=
  ⟨canonical_amendment_procedure.1,
    unauthorized_amendment_NEGATIVE.1, rfl⟩

end InstitutionalPower

#print axioms InstitutionalPower.rulemaker_not_operator
#print axioms InstitutionalPower.constitutionalRulemakingPower1986_PARTIAL
#print axioms InstitutionalPower.witness_1986
#print axioms InstitutionalPower.rulemaking_leg_drop_NEGATIVE
#print axioms InstitutionalPower.rulemaking_not_supplied_hollow
