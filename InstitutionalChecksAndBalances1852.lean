/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Shehzad Ahmed
-/
import GatekeeperConcentration1851

/-!
# Institutional checks and balances: the Phase E composition (Stage 1852)

Plan objective (Phase E): compose authority separation, independent
review and revision protections. This is the plan's fourth milestone:
a formal distribution of authority that prevents one actor from
exercising unchecked control over every critical institutional
function, on the same common path as recognition, financing and
appeal.

`ChecksAndBalances` conjoins the named legs of Stages 1845-1851 over
one matrix, one governance structure and one archive -- coverage
with no unchecked holder, effective separation, independent
verification, meaningful appeal with independent review, append-only
rule preservation, procedurally valid amendment, interoperability
under a common standard, and Gamma below one half. No leg is a fresh
predicate invented for the capstone. Legitimate denials remain
possible inside the composition: the justified denial is upheld
(Stage 1844) at the same time as the incorrect denial is reversed.

Salvage (audited, 0 keep as-is): capstone shape of the superseded
authority draft, rebuilt composing the plan's legs; delegation and
revocation headline legs dropped.

Composition (exact): Stage 1845 `canonical_no_unchecked_holder`,
1846 `canonical_separation`, 1847
`canonical_independent_verification`, 1844 `witness_1844` /
`end_to_end_justified_upheld`, 1848
`canonical_archive_preservation`, 1849
`canonical_amendment_procedure`, 1850 `canonical_interoperability`,
1851 `witness_1851`.

**Status: PARTIAL.** Composition proved in-model; governance,
assignment and standard remain supplied, amendment legitimacy OPEN
(1849), viability over time is Phase G. Counts 0 closed-conditional /
2 NEGATIVE-bounded / 10 PARTIAL unchanged.
-/

namespace InstitutionalAccessControl

/-- Checks and balances over one matrix, governance structure and
archive pair: the eight named Phase E legs. -/
def ChecksAndBalances (gov : Governance) (m : AuthorityMatrix)
    (archiveBefore archiveAfter : RuleArchive) : Prop :=
  CoversAllPowers m ∧
    (∀ i ∈ canonicalHolders, ¬ HoldsAllPowers m i) ∧
    EffectivelySeparated gov m ∧
    IndependentVerification gov m canonicalEvidence ∧
    MeaningfulAppeal recognitionGateSpec gov canonicalAppeal
      erroneousEvidence (correctEvidence erroneousEvidence 12)
      verifierInst 20 30 ∧
    AppendOnly archiveBefore archiveAfter ∧
    ValidAmendmentProcedure gov m archiveBefore archiveAfter
      canonicalAmendment ∧
    InteroperableUnder standardV1 recognitionGateSpec financingGateSpec ∧
    gamma m canonicalHolders < 1 / 2

/-- Headline (PARTIAL as a stage, proved in-model): the canonical
system satisfies checks and balances, every leg composing its stage
theorem, and inside it the incorrect denial is reversed while the
justified denial is upheld -- contestability without universal
approval, distribution without paralysis. -/
theorem canonical_checks_and_balances :
    ChecksAndBalances canonicalGovernance canonicalMatrix
        archiveV1 archiveV2 ∧
      (applyOutcome canonicalAppeal AppealOutcome.reversed
        correctedRedecision).outcome = GateOutcome.approved ∧
      MeaningfulAppeal recognitionGateSpec canonicalGovernance
          justifiedDenialAppeal canonicalEvidence canonicalEvidence
          verifierInst 20 30 ∧
      (applyOutcome justifiedDenialAppeal AppealOutcome.upheld
          (resubmit recognitionGateSpec overstatedClaim
            canonicalEvidence [] 20)).outcome = GateOutcome.denied := by
  refine ⟨⟨canonical_matrix_coverage.1,
    canonical_no_unchecked_holder.1, canonical_separation.2,
    canonical_independent_verification.1, witness_1844.1,
    canonical_archive_preservation.1,
    canonical_amendment_procedure.1, canonical_interoperability.1,
    witness_1851.1⟩, witness_1844.2.2.2,
    end_to_end_justified_upheld.1, end_to_end_justified_upheld.2.1⟩

/-- Witness: the milestone statement in one tuple -- no holder has
all nine powers, Gamma is 1/3, verification and review are
independent of the registry, amendment is procedurally valid with
legitimacy still OPEN, and recognition remains approved while
financing remains conditional. -/
theorem witness_1852 :
    ChecksAndBalances canonicalGovernance canonicalMatrix
        archiveV1 archiveV2 ∧
      gamma canonicalMatrix canonicalHolders = 1 / 3 ∧
      IndependentOf canonicalGovernance verifierInst registry ∧
      (composeDecisions recognitionGateSpec financingGateSpec herdClaim
          canonicalEvidence [] [] 10).1.outcome = GateOutcome.approved ∧
      (composeDecisions recognitionGateSpec financingGateSpec herdClaim
          canonicalEvidence [] [] 10).2.outcome = GateOutcome.conditional :=
  ⟨canonical_checks_and_balances.1, canonical_concentration.1,
    canonical_reviewer_independent, modular_composition_canonical.1,
    modular_composition_canonical.2.1⟩

/-- NEGATIVE (dropped hypotheses: distinct ultimate control, then
distribution). Captured governance breaks the composition although
the matrix, archive, standard and nominal Gamma are unchanged --
effective separation and independent verification fail together.
The concentrated matrix breaks it from the other side: coverage
holds, distribution does not. Either failure is unchecked control
returning through a leg the other legs cannot cover. -/
theorem checks_balances_leg_drop_NEGATIVE :
    ¬ ChecksAndBalances capturedGovernance canonicalMatrix
        archiveV1 archiveV2 ∧
      ¬ ChecksAndBalances canonicalGovernance concentratedMatrix
          archiveV1 archiveV2 ∧
      CoversAllPowers concentratedMatrix ∧
      gamma canonicalMatrix canonicalHolders = 1 / 3 := by
  refine ⟨?_, ?_, coverage_not_separation_NEGATIVE.1,
    canonical_concentration.1⟩
  · intro h
    exact nominal_not_effective_NEGATIVE.2.1 h.2.2.1
  · intro h
    exact h.2.1 registry (by decide)
      coverage_not_separation_NEGATIVE.2.1

end InstitutionalAccessControl

#print axioms InstitutionalAccessControl.canonical_checks_and_balances
#print axioms InstitutionalAccessControl.witness_1852
#print axioms InstitutionalAccessControl.checks_balances_leg_drop_NEGATIVE
