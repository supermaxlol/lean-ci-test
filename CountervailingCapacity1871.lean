/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Shehzad Ahmed
-/
import L8InstitutionalInterventions1870

/-!
# Countervailing capacity (Stage 1871)

Plan objective (Phase I): model independent information, civil
oversight and administrative checks as countervailing capacity
against wealth-derived rule-writing influence.

The countervailing holders on the one common path are the auditor
(audit power, Stage 1845) and the verifier (verification and
appeal powers), the two holders whose institutional role is
checking other holders rather than operating a gate. Their
combined Stage 1869 weight is 21, which exceeds the bank's weight
15 and still exceeds the bank's weight 19 after converting 4
wealth, and exceeds even the capped-conversion weight 17 of Stage
1870. But that capacity counts only under independence: the
oversight capacity of a governance structure credits a checker's
weight only when the checker is independent of the bank in the
Stage 1839 sense (distinct ultimate controllers). Under captured
governance the same nominal holders, the same matrix and the same
Gamma 1/3 give oversight capacity 0. Countervailing capacity is
therefore not the existence of oversight bodies; it is their
weight under distinct ultimate control, funded inside the Stage
1861 viability budget, with meaningful appeal (Phase D, composed
through Stage 1852 checks and balances) as the civil-oversight
route by which an affected party actually reaches the checkers.

Overlap audit (exact): Stage 1839 `IndependentOf` /
`canonicalGovernance` / `capturedGovernance` /
`nominal_not_independent_NEGATIVE`, Stage 1851
`gamma_misses_capture_NEGATIVE`, Stage 1852
`canonical_checks_and_balances`, Stage 1861
`canonical_institutional_viability`, Stage 1865
`auditorResources` / `verifierResources` / `bankResources`,
Stage 1869 `ruleWritingWeight`, Stage 1870 `intervenedWeight`
composed in proof terms. Earlier repo contestability results
(`LedgerContestability.ledger_contestability`, the contest door
over supplied reals; `ContestabilityInTuple` and
`ContestabilityKernel` inside the canonical tuple) measure
contestability coordinates of the economic tuple, not the
independence-gated weight of named checking institutions; bridged
by subject only, not imported or identified. The P9 distinction
(`ClaimConversionPower.productive_not_institutional_NEGATIVE`)
is likewise bridged, not reused: countervailing capacity here is
institutional weight under independence, not a power level.
Superseded index draft `InfluenceConversion1871`
(batch1869-1876): 0 keep as-is.

**Status: PARTIAL.** Checker weights are stipulated stocks;
whether oversight weight actually deters or reverses influence
attempts, civil-society organization outside the appeal route,
and the funding source behind the viability budget are not
modelled. Counts 0 closed-conditional / 2 NEGATIVE-bounded /
10 PARTIAL unchanged.
-/

namespace InstitutionalAccessControl

/-- Independence as a decidable check, exactly the four Stage 1839
conditions: distinct identities, distinct ultimate controllers,
neither the other's controller. -/
def independentCheck (gov : Governance) (reviewer decider :
    Institution) : Bool :=
  decide (reviewer ≠ decider ∧
    gov.controller reviewer ≠ gov.controller decider ∧
    reviewer ≠ gov.controller decider ∧
    decider ≠ gov.controller reviewer)

/-- The Boolean check is Stage 1839 independence, neither weaker
nor stronger: the bridge between the counted capacity below and
the appeal-review independence of Phase D. -/
theorem independentCheck_iff (gov : Governance)
    (reviewer decider : Institution) :
    independentCheck gov reviewer decider = true ↔
      IndependentOf gov reviewer decider := by
  simp only [independentCheck, IndependentOf, decide_eq_true_eq]

/-- Countervailing oversight capacity of a governance structure
against the bank: the auditor's and verifier's influence weights,
each credited only when that checker is independent of the bank.
Nominal oversight bodies under common control contribute zero. -/
def oversightCapacity (gov : Governance) : Nat :=
  (if independentCheck gov auditorInst bank then
      ruleWritingWeight auditorResources else 0) +
    (if independentCheck gov verifierInst bank then
      ruleWritingWeight verifierResources else 0)

/-- Independent information held by the checkers: auditor and
verifier information stocks, the evidence base oversight can draw
on without asking the bank. -/
def independentInfoStock : Nat :=
  auditorResources.infoStock + verifierResources.infoStock

/-- Headline (PARTIAL as a stage, proved in-model): under
canonical governance oversight capacity is 21, exceeding the
bank's weight 15, its post-conversion weight 19 (Stage 1869
witness) and its capped-conversion weight 17 (Stage 1870);
independent information stock 13 exceeds the bank's 4; the
checkers are independent of the bank in the Stage 1839 sense;
checks and balances with meaningful appeal stand (Stage 1852)
inside institutional viability (Stage 1861) -- independent
information, civil oversight through appeal, and administrative
checks on the same path, outweighing the wealthiest holder's
converted influence. -/
theorem countervailingCapacity1871_PARTIAL :
    oversightCapacity canonicalGovernance = 21 ∧
      ruleWritingWeight bankResources = 15 ∧
      oversightCapacity canonicalGovernance >
        ruleWritingWeight bankResources ∧
      oversightCapacity canonicalGovernance >
        ruleWritingWeight (convertWealthToInfra bankResources 4) ∧
      oversightCapacity canonicalGovernance >
        intervenedWeight bankResources 10
          (L8Intervention.conversionCap 2) ∧
      independentInfoStock = 13 ∧
      independentInfoStock > bankResources.infoStock ∧
      IndependentOf canonicalGovernance auditorInst bank ∧
      IndependentOf canonicalGovernance verifierInst bank ∧
      ChecksAndBalances canonicalGovernance canonicalMatrix
        archiveV1 archiveV2 ∧
      InstitutionalViability canonicalInstitutionalState := by
  refine ⟨by decide, by decide, by decide, by decide, by decide,
    by decide, by decide,
    (independentCheck_iff canonicalGovernance auditorInst bank).1
      (by decide),
    (independentCheck_iff canonicalGovernance verifierInst bank).1
      (by decide),
    canonical_checks_and_balances.1,
    canonical_institutional_viability⟩

/-- Witness (Test A): the administrative budget leg applied --
the canonical state's four costs (verification, audit, appeal,
maintenance) exactly meet its budget 100, so the checkers'
capacity is funded inside viability, and Gamma remains 1/3
while oversight outweighs the bank. -/
theorem witness_1871 :
    canonicalInstitutionalState.costVerification +
        canonicalInstitutionalState.costAudit +
        canonicalInstitutionalState.costAppeal +
        canonicalInstitutionalState.costMaintenance ≤
      canonicalInstitutionalState.budget ∧
    gamma canonicalMatrix canonicalHolders = 1 / 3 ∧
    oversightCapacity canonicalGovernance = 21 ∧
    MeaningfulAppeal recognitionGateSpec canonicalGovernance
      canonicalAppeal erroneousEvidence
      (correctEvidence erroneousEvidence 12) verifierInst 20 30 := by
  refine ⟨by decide, gamma_canonical, by decide,
    canonical_checks_and_balances.1.2.2.2.2.1⟩

/-- NEGATIVE (Test B, dropped hypothesis: distinct ultimate
control). Under captured governance the auditor and verifier
remain nominally separate holders with unchanged weights, matrix
and Gamma, yet oversight capacity is 0 -- below the bank's 15 --
composing Stage 1839's nominal-is-not-independent result and
Stage 1851's capture result. Oversight bodies without
independence are not countervailing capacity, however they are
labelled. -/
theorem captured_oversight_zero_NEGATIVE :
    oversightCapacity capturedGovernance = 0 ∧
      oversightCapacity capturedGovernance <
        ruleWritingWeight bankResources ∧
      NominallySeparated verifierInst registry ∧
      ¬ IndependentOf capturedGovernance verifierInst registry ∧
      gamma canonicalMatrix canonicalHolders = 1 / 3 ∧
      ¬ EffectivelySeparated capturedGovernance canonicalMatrix ∧
      ruleWritingWeight auditorResources = 9 ∧
      ruleWritingWeight verifierResources = 12 := by
  refine ⟨by decide, by decide,
    nominal_not_independent_NEGATIVE.1,
    nominal_not_independent_NEGATIVE.2.1,
    gamma_misses_capture_NEGATIVE.1,
    gamma_misses_capture_NEGATIVE.2.2.2.2, by decide, by decide⟩

-- Hollow audit (Test D): oversight capacity is not the sum of
-- checker weights renamed, since the same sum 21 is credited
-- under canonical governance and zeroed under captured
-- governance with every weight unchanged; nor is it Gamma,
-- which reports 1/3 in both cases while capacity moves 21 to 0.
theorem oversight_not_weight_sum_hollow :
    ruleWritingWeight auditorResources +
        ruleWritingWeight verifierResources = 21 ∧
      oversightCapacity canonicalGovernance = 21 ∧
      oversightCapacity capturedGovernance = 0 ∧
      gamma canonicalMatrix canonicalHolders = 1 / 3 ∧
      ¬ ChecksAndBalances capturedGovernance canonicalMatrix
        archiveV1 archiveV2 := by
  refine ⟨by decide, by decide, by decide, gamma_canonical,
    checks_balances_leg_drop_NEGATIVE.1⟩

end InstitutionalAccessControl

#print axioms InstitutionalAccessControl.independentCheck_iff
#print axioms InstitutionalAccessControl.countervailingCapacity1871_PARTIAL
#print axioms InstitutionalAccessControl.witness_1871
#print axioms InstitutionalAccessControl.captured_oversight_zero_NEGATIVE
#print axioms InstitutionalAccessControl.oversight_not_weight_sum_hollow
