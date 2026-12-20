/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Shehzad Ahmed
-/
import InstitutionalChecksAndBalances1852
import GateNetworkComposition1836

/-!
# Institutional viability set: the safe set K_I (Stage 1861)

Plan objective (Phase G): define the institutional safe set

  K_I = K_evidence ∩ K_authority ∩ K_appeal ∩ K_revision ∩ K_access

preserving evidence integrity and provenance, valid rule versions,
independent review capacity, accessible appeal routes, legitimate
rule amendment, sufficient administrative resources
(B_t^I ≥ C_verification + C_audit + C_appeal + C_maintenance) and
required alternative pathways for specified critical activities.

Each component set is a conjunction of the named legs of the earlier
phases over one common institutional state -- no leg is a fresh
predicate invented for the capstone, and the state structure carries
data only, no proof fields, so membership is earned leg by leg and
never supplied as a field:

- `KEvidence`: Stage 1814 `ProvenanceSound` (provenance preserved,
  integrity intact, verified) and Stage 1815 `Admissible` under the
  recognition gate's rulebook at the state date.
- `KAuthority`: Stage 1845 coverage with no unchecked holder,
  Stage 1846 `EffectivelySeparated`, Stage 1847
  `IndependentVerification`, Stage 1850 `InteroperableUnder` a common
  standard, Stage 1851 `gamma < 1 / 2`, and the plan's resource
  inequality over the four administrative costs.
- `KAppeal`: Stage 1843 `MeaningfulAppeal` (disclosure, correction
  opportunity, independent reviewer, reversible/remandable, timely).
- `KRevision`: Stage 1848 `AppendOnly` archive extension, Stage 1849
  `ValidAmendmentProcedure` (procedural validity; normative
  legitimacy remains OPEN, Stage 1849), and decision provenance
  resolving in the successor archive.
- `KAccess`: Stage 1833 `PathEligible` entry → market access on the
  canonical finite network under the computed outcome assignment
  `canonicalOutcomeVerifiedA facilities`, Stage 1835
  `ResilientParticipation` under removal of verifier B, Stage 1831
  `AlternativeAccess` at the verifier layer, and Stage 1834
  `CriticalGate` identification of financing registration -- the
  bottleneck is named inside the safe set, not assumed away.

Composition (exact): Stage 1814 `witness_1814`, Stage 1815
`admissibility_rule_dependent`, Stage 1831/1833/1834/1835 via
Stage 1836 `gateNetworkComposition1836_PARTIAL` / `witness_1836`,
Stage 1843 `canonical_meaningful_appeal`, Stages 1845-1851 via
Stage 1852 `canonical_checks_and_balances` legs and their stage
theorems. Phase F (1853-1860, feedback/modulation) is composed at
the Stage 1864 capstone as a witness leg; K_I itself does not yet
internalise feedback dynamics or an anti-self-confirming leg, a
named OPEN integration residual, not silently assumed.

**Status: PARTIAL.** The safe set is defined and inhabited on the
canonical common path in-model. Preservation over time is Stage
1862, the main theorem Stage 1863. Material, epistemic and
normative validity of the supplied rules, topology and costs are
not established. Counts 0 closed-conditional / 2 NEGATIVE-bounded /
10 PARTIAL unchanged.
-/

namespace InstitutionalAccessControl

/-- One institutional state on the common path: date, governance,
authority matrix, rule archive and its proposed successor under a
named amendment, common standard, recognition and financing gates,
claim, evidence and its record, the live appeal cycle (appeal,
examined and corrected evidence, reviewer, review date and bound),
facilities, and the administrative budget with its four named
costs. Data only: no field states any viability conclusion. -/
structure InstitutionalState where
  time : Time
  gov : Governance
  matrix : AuthorityMatrix
  archive : RuleArchive
  successorArchive : RuleArchive
  amendment : AmendmentProposal
  standard : CommonStandard
  spec : GateSpec
  financingSpec : GateSpec
  claim : Claim
  evidence : EvidenceRecord
  record : Record
  appeal : Appeal
  examined : EvidenceRecord
  corrected : EvidenceRecord
  reviewer : Institution
  reviewDecidedAt : Time
  reviewBound : Time
  facilities : List Facility
  budget : Nat
  costVerification : Nat
  costAudit : Nat
  costAppeal : Nat
  costMaintenance : Nat

/-- K_evidence: integrity and provenance preserved (Stage 1814
sound provenance) and the evidence admissible under the gate's
rulebook at the state date (Stage 1815). -/
def KEvidence (x : InstitutionalState) : Prop :=
  ProvenanceSound x.evidence x.record ∧
    Admissible x.evidence x.spec.rulebook x.time

/-- K_authority: coverage without an unchecked holder (1845),
effective separation (1846), independent verification (1847),
common-standard interoperability (1850), concentration below one
half (1851), and administrative resources covering verification,
audit, appeal and maintenance: B^I ≥ C^verification + C^audit +
C^appeal + C^maintenance. -/
def KAuthority (x : InstitutionalState) : Prop :=
  CoversAllPowers x.matrix ∧
    (∀ i ∈ canonicalHolders, ¬ HoldsAllPowers x.matrix i) ∧
    EffectivelySeparated x.gov x.matrix ∧
    IndependentVerification x.gov x.matrix x.evidence ∧
    InteroperableUnder x.standard x.spec x.financingSpec ∧
    gamma x.matrix canonicalHolders < 1 / 2 ∧
    x.costVerification + x.costAudit + x.costAppeal +
        x.costMaintenance ≤ x.budget

/-- K_appeal: the live appeal is meaningful in Stage 1843's sense --
reasons and evidence disclosed, correction possible, reviewer
independent, decision reversible or remandable, procedure timely. -/
def KAppeal (x : InstitutionalState) : Prop :=
  MeaningfulAppeal x.spec x.gov x.appeal x.examined x.corrected
    x.reviewer x.reviewDecidedAt x.reviewBound

/-- K_revision: rules can be revised through a valid procedure --
append-only archive (1848), procedurally valid amendment (1849,
legitimacy OPEN), and the current decision's provenance resolves in
the successor archive. -/
def KRevision (x : InstitutionalState) : Prop :=
  AppendOnly x.archive x.successorArchive ∧
    ValidAmendmentProcedure x.gov x.matrix x.archive
      x.successorArchive x.amendment ∧
    DecisionProvenanceResolves x.successorArchive
      (evaluate x.spec x.claim x.evidence x.facilities x.time)

/-- K_access: required pathways are actually eligible, not merely
present -- eligible route entry → market access (1833) under the
computed assignment, participation resilient to removal of
verifier B through the verified alternative (1835), alternative
access at the verifier layer (1831), with financing registration
identified as the critical gate (1834). -/
def KAccess (x : InstitutionalState) : Prop :=
  PathEligible canonicalNetwork
      (canonicalOutcomeVerifiedA x.facilities) 0 8 ∧
    ResilientParticipation canonicalNetwork
      (canonicalOutcomeVerifiedA x.facilities) 3 0 8 ∧
    AlternativeAccess (canonicalOutcomeVerifiedA x.facilities)
      [2, 3, 4] ∧
    CriticalGate canonicalNetwork 7 0 8

/-- The institutional viability set K_I, the plan's intersection. -/
def InstitutionalViability (x : InstitutionalState) : Prop :=
  KEvidence x ∧ KAuthority x ∧ KAppeal x ∧ KRevision x ∧ KAccess x

/-- Canonical institutional state X₀ on the common path: the
Phase A-E canonical objects assembled at time 10, facility granted,
budget exactly covering the four administrative costs. -/
def canonicalInstitutionalState : InstitutionalState where
  time := 10
  gov := canonicalGovernance
  matrix := canonicalMatrix
  archive := archiveV1
  successorArchive := archiveV2
  amendment := canonicalAmendment
  standard := standardV1
  spec := recognitionGateSpec
  financingSpec := financingGateSpec
  claim := herdClaim
  evidence := canonicalEvidence
  record := canonicalRecord
  appeal := canonicalAppeal
  examined := erroneousEvidence
  corrected := correctEvidence erroneousEvidence 12
  reviewer := verifierInst
  reviewDecidedAt := 20
  reviewBound := 30
  facilities := [canonicalFacility]
  budget := 100
  costVerification := 25
  costAudit := 25
  costAppeal := 25
  costMaintenance := 25

/-- Eligible route under the verified-alternative assignment,
constructed along entry → registration → verifier B → recognition →
insurance → financing registration → market access; every outcome
is computed by Stage 1818 `evaluate` inside
`canonicalOutcomeVerifiedA`, none supplied. -/
theorem canonical_path_eligible_verifiedA :
    PathEligible canonicalNetwork
      (canonicalOutcomeVerifiedA [canonicalFacility]) 0 8 :=
  @ApprovedReach.step Nat canonicalNetwork
    (canonicalOutcomeVerifiedA [canonicalFacility]) 0 1 8
    EdgeKind.sequentialRequirement (by decide)
    (canonical_edge (by decide))
    (@ApprovedReach.step Nat canonicalNetwork
      (canonicalOutcomeVerifiedA [canonicalFacility]) 1 3 8
      EdgeKind.alternativeRoute (by decide)
      (canonical_edge (by decide))
      (@ApprovedReach.step Nat canonicalNetwork
        (canonicalOutcomeVerifiedA [canonicalFacility]) 3 5 8
        EdgeKind.sequentialRequirement (by decide)
        (canonical_edge (by decide))
        (@ApprovedReach.step Nat canonicalNetwork
          (canonicalOutcomeVerifiedA [canonicalFacility]) 5 6 8
          EdgeKind.sequentialRequirement (by decide)
          (canonical_edge (by decide))
          (@ApprovedReach.step Nat canonicalNetwork
            (canonicalOutcomeVerifiedA [canonicalFacility]) 6 7 8
            EdgeKind.sequentialRequirement (by decide)
            (canonical_edge (by decide))
            (@ApprovedReach.step Nat canonicalNetwork
              (canonicalOutcomeVerifiedA [canonicalFacility]) 7 8 8
              EdgeKind.sequentialRequirement (by decide)
              (canonical_edge (by decide))
              (ApprovedReach.refl (by decide)))))))

/-- Headline (PARTIAL as a stage, proved in-model): X₀ ∈ K_I, every
leg composing its stage theorem -- sound provenance and
admissibility, distributed and separated authority with independent
verification, interoperability, Gamma below one half and the budget
inequality, meaningful appeal, append-only valid revision with
resolving provenance, and eligible resilient access with the
critical gate named. -/
theorem canonical_institutional_viability :
    InstitutionalViability canonicalInstitutionalState :=
  ⟨⟨witness_1814.1, admissibility_rule_dependent.1⟩,
    ⟨canonical_matrix_coverage.1, canonical_no_unchecked_holder.1,
      canonical_separation.2, canonical_independent_verification.1,
      canonical_interoperability.1, witness_1851.1, by decide⟩,
    canonical_meaningful_appeal,
    ⟨canonical_archive_preservation.1,
      canonical_amendment_procedure.1,
      ⟨rulebookV1, by decide, rfl⟩⟩,
    ⟨canonical_path_eligible_verifiedA,
      alternativePathResilience1835_PARTIAL.1,
      ⟨2, by simp, by decide⟩,
      witness_1836.2.1⟩⟩

/-- Witness (Test A): the headline with the budget inequality in the
plan's direction and the concentration value explicit, so the safe
set cannot be read as contestability without resources. -/
theorem witness_1861 :
    InstitutionalViability canonicalInstitutionalState ∧
      canonicalInstitutionalState.costVerification +
          canonicalInstitutionalState.costAudit +
          canonicalInstitutionalState.costAppeal +
          canonicalInstitutionalState.costMaintenance ≤
        canonicalInstitutionalState.budget ∧
      gamma canonicalInstitutionalState.matrix canonicalHolders =
        1 / 3 ∧
      ChecksAndBalances canonicalInstitutionalState.gov
        canonicalInstitutionalState.matrix
        canonicalInstitutionalState.archive
        canonicalInstitutionalState.successorArchive :=
  ⟨canonical_institutional_viability, by decide,
    canonical_concentration.1, canonical_checks_and_balances.1⟩

/-- NEGATIVE (Test B, dropped hypotheses: resources, then distinct
ultimate control, then the facility). Same canonical state with the
budget cut below administrative cost is outside K_I although every
other leg stands; under captured governance it is outside K_I
although the matrix and budget are unchanged; with the facility
withdrawn it is outside K_I although the network, alternatives and
critical-gate identification are unchanged, because financing
registration does not approve and a critical gate's failure blocks
eligible access (Stage 1834). Each leg of the intersection is
load-bearing. -/
theorem viability_leg_drop_NEGATIVE :
    ¬ InstitutionalViability
        { canonicalInstitutionalState with budget := 0 } ∧
      ¬ InstitutionalViability
        { canonicalInstitutionalState with
          gov := capturedGovernance } ∧
      ¬ InstitutionalViability
        { canonicalInstitutionalState with facilities := [] } := by
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
  · have hbudget := h.2.1.2.2.2.2.2.2
    exact absurd hbudget (by decide)
  · exact nominal_not_effective_NEGATIVE.2.1 h.2.1.2.2.1
  · exact critical_failure_blocks_eligibility witness_1836.2.1
      (by decide) h.2.2.2.2.1

/-- Hollow audit (Test D): membership is not a field of the state.
The identical canonical components with only the budget changed
move the state out of K_I, and with only governance changed move
it out through a different leg, while X₀ itself is in K_I: the
conclusion tracks the named legs, not the structure. -/
theorem viability_not_state_field_hollow :
    InstitutionalViability canonicalInstitutionalState ∧
      ¬ InstitutionalViability
        { canonicalInstitutionalState with budget := 0 } ∧
      ¬ InstitutionalViability
        { canonicalInstitutionalState with
          gov := capturedGovernance } :=
  ⟨canonical_institutional_viability,
    viability_leg_drop_NEGATIVE.1, viability_leg_drop_NEGATIVE.2.1⟩

end InstitutionalAccessControl

#print axioms InstitutionalAccessControl.canonical_path_eligible_verifiedA
#print axioms InstitutionalAccessControl.canonical_institutional_viability
#print axioms InstitutionalAccessControl.witness_1861
#print axioms InstitutionalAccessControl.viability_leg_drop_NEGATIVE
#print axioms InstitutionalAccessControl.viability_not_state_field_hollow
