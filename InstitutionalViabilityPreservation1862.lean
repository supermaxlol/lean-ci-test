/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Shehzad Ahmed
-/
import InstitutionalViabilitySet1861

/-!
# Institutional viability preservation: successor under conditions
(Stage 1862)

Plan objective (Phase G): prove successor preservation under
specified conditions. The transition is explicit and three-part:
a named admissible disturbance strikes the state, then a governance
action is applied, then the date advances and administration is
paid for. Nothing in the successor is a supplied viability field;
each K_I leg of the successor is derived from the corresponding
leg of the predecessor plus the named maintenance capacities:

- evidence is re-observed and re-verified every period
  (`renewEvidence`): without renewal admissibility expires at the
  rulebook window boundary, proved in the NEGATIVE;
- administration is funded and spent every period: successor
  budget is disturbed budget plus funding minus the four
  administrative costs, so the resource inequality is maintained
  against a budget cut and a cost surge only by funding at the
  stated scale;
- the facility is re-granted, separation is restored to the
  pre-disturbance governance arrangement, the successor archive is
  restored to the append-only amendment extension, and the common
  standard is realigned to the gates' shared version and
  verification requirement.

These restoration capacities are the plan's named assumptions --
adequate verification and appeal capacity, appropriate separation
of authority, valid rule-version transitions, compatible common
standards -- stated as action effects, not hidden in a predicate.
What is not assumed: that any of them is costless, automatic or
available in a real institution; the idle-action NEGATIVE shows
the same disturbances break K_I without them. Fiscal revenue
behind funding (Stage 1812 connection), adoption dynamics of the
amendment into the archive, and Phase F feedback effects on
classification are OPEN residuals, named in the stage note.

Composition (exact): Stage 1861 K_I legs; Stage 1814
`ProvenanceSound` structure, Stage 1815 `Admissible` legs, Stage
1847 `IndependentVerification` legs, Stage 1850 `InteroperableUnder`
legs, Stage 1849 `ValidAmendmentProcedure` archive equation,
Stage 1834 `critical_failure_blocks_eligibility`.

**Status: PARTIAL.** One-step preservation proved in-model for the
eight named disturbances under the maintenance action. Counts
0 closed-conditional / 2 NEGATIVE-bounded / 10 PARTIAL unchanged.

-/

namespace InstitutionalAccessControl

/-- Total administrative cost: verification + audit + appeal +
maintenance, the plan's resource sum. -/
def adminCost (x : InstitutionalState) : Nat :=
  x.costVerification + x.costAudit + x.costAppeal +
    x.costMaintenance

/-- Named admissible disturbances. Anything outside this list --
matrix capture, appeal-route abolition, topology change, feedback
driven reclassification (Phase F) -- is outside the specified set
and outside the preservation claim. -/
inductive Disturbance where
  | none
  | evidenceCompromised
  | budgetCut
  | costSurge
  | facilityWithdrawn
  | reviewerCaptured
  | archiveRewrite
  | standardDrift
  deriving DecidableEq, Repr

/-- Disturbance effect on the state, before governance responds. -/
def disturbedState (x : InstitutionalState) :
    Disturbance → InstitutionalState
  | Disturbance.none => x
  | Disturbance.evidenceCompromised =>
      { x with evidence :=
          { x.evidence with integrity := IntegrityStatus.compromised } }
  | Disturbance.budgetCut => { x with budget := 0 }
  | Disturbance.costSurge =>
      { x with
        costVerification := 2 * x.costVerification,
        costAudit := 2 * x.costAudit,
        costAppeal := 2 * x.costAppeal,
        costMaintenance := 2 * x.costMaintenance }
  | Disturbance.facilityWithdrawn => { x with facilities := [] }
  | Disturbance.reviewerCaptured =>
      { x with gov := capturedGovernance }
  | Disturbance.archiveRewrite =>
      { x with successorArchive := [rewrittenRulebookV1] }
  | Disturbance.standardDrift =>
      { x with standard := ⟨ruleV2, true⟩ }

/-- A governance action: the maintenance capacities, each named.
`restoreGov` carries the governance arrangement to restore;
funding is an amount, not a guarantee. -/
structure GovernanceAction where
  renewEvidence : Bool
  funding : Nat
  grantFacility : Bool
  restoreGov : Option Governance
  restoreArchive : Bool
  realignStandard : Bool

/-- Re-observation and re-verification of evidence at date `t`:
integrity and verification restored, observation refreshed,
provenance, scope, origin, chain and stated quantity untouched. -/
def renewEvidence (ev : EvidenceRecord) (t : Time) : EvidenceRecord :=
  { ev with
    integrity := IntegrityStatus.intact,
    verification := VerificationStatus.verified,
    observedAt := t }

/-- Apply a governance action: date advances, the named capacities
act, and administration is paid for out of budget plus funding. -/
def applyGovernanceAction (x : InstitutionalState)
    (a : GovernanceAction) : InstitutionalState :=
  { x with
    time := x.time + 1,
    evidence :=
      if a.renewEvidence then renewEvidence x.evidence (x.time + 1)
      else x.evidence,
    budget := x.budget + a.funding - adminCost x,
    facilities :=
      if a.grantFacility then [canonicalFacility] else x.facilities,
    gov := a.restoreGov.getD x.gov,
    successorArchive :=
      if a.restoreArchive then x.archive ++ [x.amendment.newRulebook]
      else x.successorArchive,
    standard :=
      if a.realignStandard then
        ⟨x.spec.rulebook.version, x.spec.rulebook.requireVerified⟩
      else x.standard }

/-- One transition: disturbance, then governance action. -/
def successorState (x : InstitutionalState) (a : GovernanceAction)
    (d : Disturbance) : InstitutionalState :=
  applyGovernanceAction (disturbedState x d) a

/-- The standing maintenance policy action at state `x`: renew
evidence, fund administration at four times current cost (covering
spending under a budget cut or a doubling cost surge), re-grant
the facility, restore the current separation arrangement, restore
the append-only successor archive, realign the common standard.
Chosen from `x` alone, before the disturbance is known: robust
maintenance, not clairvoyant reaction. -/
def maintenanceAction (x : InstitutionalState) : GovernanceAction where
  renewEvidence := true
  funding := 4 * adminCost x
  grantFacility := true
  restoreGov := some x.gov
  restoreArchive := true
  realignStandard := true

/-- The idle action: no maintenance capacity exercised. -/
def idleAction : GovernanceAction where
  renewEvidence := false
  funding := 0
  grantFacility := false
  restoreGov := none
  restoreArchive := false
  realignStandard := false

/-- Renewal preserves sound provenance: provenance legs are
untouched, integrity and verification are restored. -/
theorem provenanceSound_renew {ev : EvidenceRecord} {r : Record}
    (h : ProvenanceSound ev r) (t : Time) :
    ProvenanceSound (renewEvidence ev t) r :=
  ⟨h.1, rfl, rfl⟩

/-- Renewal restores admissibility at the renewal date from the
scope and origin legs of prior admissibility; the window leg is
met by the fresh observation. -/
theorem admissible_renew {ev : EvidenceRecord} {rb : Rulebook}
    {t₀ : Time} (h : Admissible ev rb t₀) (t : Time) :
    Admissible (renewEvidence ev t) rb t :=
  ⟨h.1, rfl, fun _ => rfl, h.2.2.2.1, Nat.le_refl t,
    Nat.le_add_right t rb.maxAge⟩

/-- Renewal preserves independent verification under the same
governance and matrix: verifier, origin and chain are untouched. -/
theorem independentVerification_renew {gov : Governance}
    {m : AuthorityMatrix} {ev : EvidenceRecord}
    (h : IndependentVerification gov m ev) (t : Time) :
    IndependentVerification gov m (renewEvidence ev t) := by
  obtain ⟨v, hver, -, hcontrols, hindep, hchain⟩ := h
  exact ⟨v, hver, rfl, hcontrols, hindep, hchain⟩

/-- Realignment restores interoperability: the standard reset to
the recognition gate's version and verification requirement is
adopted by both gates exactly when they were interoperable before,
since both then shared those values. -/
theorem interoperable_realign {std : CommonStandard}
    {spec financingSpec : GateSpec}
    (h : InteroperableUnder std spec financingSpec) :
    InteroperableUnder
      ⟨spec.rulebook.version, spec.rulebook.requireVerified⟩
      spec financingSpec :=
  ⟨h.1, ⟨rfl, rfl⟩,
    ⟨h.2.2.1.trans h.2.1.1.symm, h.2.2.2.trans h.2.1.2.symm⟩⟩

/-- Headline (PARTIAL as a stage, proved in-model): successor
preservation. From any state in K_I, under any named disturbance,
the maintenance action's successor is in K_I -- each of the five
legs derived from its predecessor leg and the named capacity, the
budget leg by funding arithmetic net of spending. -/
theorem successor_preserves_viability (x : InstitutionalState)
    (hx : InstitutionalViability x) (d : Disturbance) :
    InstitutionalViability
      (successorState x (maintenanceAction x) d) := by
  obtain ⟨hev, hauth, happ, hrev, hacc⟩ := hx
  obtain ⟨hcov, hno, hsep, hverif, hinter, hgamma, hbudget⟩ := hauth
  have hvalid := hrev.2.1
  have harchiveEq : x.successorArchive =
      x.archive ++ [x.amendment.newRulebook] := hvalid.2.2.2.2.2.2.2.2
  cases d <;>
    simp only [successorState, disturbedState, applyGovernanceAction,
      maintenanceAction, InstitutionalViability, KEvidence, KAuthority,
      KAppeal, KRevision, KAccess, adminCost, ite_true] at * <;>
    refine ⟨⟨?_, ?_⟩, ⟨hcov, hno, hsep, ?_, ?_, hgamma, ?_⟩, happ,
      ⟨⟨[x.amendment.newRulebook], rfl⟩, ?_, ?_⟩,
      canonical_path_eligible_verifiedA,
      alternativePathResilience1835_PARTIAL.1,
      ⟨2, by simp, by decide⟩, witness_1836.2.1⟩
  all_goals
    first
      | exact provenanceSound_renew hev.1 _
      | exact admissible_renew hev.2 _
      | exact independentVerification_renew hverif _
      | exact interoperable_realign hinter
      | omega
      | (rw [← harchiveEq]; exact hvalid)
      | (obtain ⟨rb, hrb, hversion⟩ := hrev.2.2
         exact ⟨rb, by rwa [harchiveEq] at hrb, hversion⟩)

/-- Witness (Test A): the canonical state survives every named
disturbance under maintenance, with date advancing and budget
spent and replenished -- preservation is a transition, not the
identity. -/
theorem witness_1862 :
    (∀ d : Disturbance,
      InstitutionalViability
        (successorState canonicalInstitutionalState
          (maintenanceAction canonicalInstitutionalState) d)) ∧
      (successorState canonicalInstitutionalState
        (maintenanceAction canonicalInstitutionalState)
        Disturbance.none).time = 11 ∧
      (successorState canonicalInstitutionalState
        (maintenanceAction canonicalInstitutionalState)
        Disturbance.none).budget = 400 :=
  ⟨fun d => successor_preserves_viability _
      canonical_institutional_viability d, rfl, rfl⟩

/-- The boundary state: canonical components at time 14, the last
date the canonical evidence (observed at 4, window 10) is
admissible. Still in K_I; one unrenewed step leaves it. -/
theorem boundary_state_viable :
    InstitutionalViability
      { canonicalInstitutionalState with time := 14 } :=
  ⟨⟨canonical_institutional_viability.1.1, by decide⟩,
    canonical_institutional_viability.2.1,
    canonical_institutional_viability.2.2.1,
    ⟨canonical_institutional_viability.2.2.2.1.1,
      canonical_institutional_viability.2.2.2.1.2.1,
      ⟨rulebookV1, by decide, rfl⟩⟩,
    canonical_institutional_viability.2.2.2.2⟩

/-- NEGATIVE (Test B, dropped hypothesis: maintenance). The idle
action under the same disturbances leaves K_I: a budget cut is not
funded, a withdrawn facility is not re-granted so the critical
gate blocks eligible access, and unrenewed evidence expires at
the window boundary although nothing else changes. Preservation
is earned by the capacities, not by the transition definition. -/
theorem idle_action_breaks_viability_NEGATIVE :
    ¬ InstitutionalViability
        (successorState canonicalInstitutionalState idleAction
          Disturbance.budgetCut) ∧
      ¬ InstitutionalViability
        (successorState canonicalInstitutionalState idleAction
          Disturbance.facilityWithdrawn) ∧
      ¬ InstitutionalViability
        (successorState { canonicalInstitutionalState with time := 14 }
          idleAction Disturbance.none) := by
  refine ⟨fun h => absurd h.2.1.2.2.2.2.2.2 (by decide),
    fun h => ?_, fun h => absurd h.1.2 (by decide)⟩
  exact critical_failure_blocks_eligibility witness_1836.2.1
    (by decide) h.2.2.2.2.1

/-- Hollow audit (Test D): identical state, identical disturbance,
different action -- maintenance preserves K_I and idleness breaks
it, and the successor differs from the predecessor in date and
budget. The conclusion tracks the action legs, not a field of the
state or the successor definition. -/
theorem preservation_not_transition_field_hollow :
    InstitutionalViability
        (successorState canonicalInstitutionalState
          (maintenanceAction canonicalInstitutionalState)
          Disturbance.budgetCut) ∧
      ¬ InstitutionalViability
        (successorState canonicalInstitutionalState idleAction
          Disturbance.budgetCut) ∧
      (successorState canonicalInstitutionalState
          (maintenanceAction canonicalInstitutionalState)
          Disturbance.none).time ≠
        canonicalInstitutionalState.time :=
  ⟨successor_preserves_viability _ canonical_institutional_viability _,
    idle_action_breaks_viability_NEGATIVE.1, by decide⟩

end InstitutionalAccessControl

#print axioms InstitutionalAccessControl.provenanceSound_renew
#print axioms InstitutionalAccessControl.admissible_renew
#print axioms InstitutionalAccessControl.independentVerification_renew
#print axioms InstitutionalAccessControl.interoperable_realign
#print axioms InstitutionalAccessControl.successor_preserves_viability
#print axioms InstitutionalAccessControl.witness_1862
#print axioms InstitutionalAccessControl.boundary_state_viable
#print axioms InstitutionalAccessControl.idle_action_breaks_viability_NEGATIVE
#print axioms InstitutionalAccessControl.preservation_not_transition_field_hollow
