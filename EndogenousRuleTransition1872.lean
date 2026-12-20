/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Shehzad Ahmed
-/
import CountervailingCapacity1871

/-!
# Endogenous rule transition (Stage 1872)

Plan objective (Phase I): define the transition from existing
rules to new rules through specified governance procedures,

  R_{t+1} = Gamma(R_t, W_t, O_t, Q_t, P_t, u_t^{L8}),

with W_t the wealth distribution, O_t organizational and
outside-option capacity, Q_t state capacity, P_t political
influence and u_t^{L8} the Stage 1870 intervention; and establish
which conditions prevent wealth from automatically determining
future rule-writing influence.

The transition state carries each argument explicitly: current
rulebook R_t, the influence-seeker's resource profile (wealth W_t
and organization O_t as distinct components, Stage 1865), state
capacity Q_t, political influence P_t as the seeker's Stage 1869
weight after the intervened conversion, the L8 intervention, the
amendment proposal and governance procedure of Stage 1849, and
the Stage 1871 countervailing capacity of the governance
structure. The successor rulebook is adopted only when three
conditions jointly hold: the amendment procedure is valid
(Stage 1849), the proposal amends the current rulebook, and
political influence does not exceed countervailing capacity plus
state capacity. Otherwise the current rulebook persists.

Wealth does not automatically determine the transition, in both
directions, as theorems. Not sufficient: wealth 1000 behind an
invalid procedure (bank self-amendment, Stage 1849) or behind
captured governance with zero countervailing and state capacity
leaves R_t unchanged. Not necessary: the canonical transition
adopts version 2 with seeker wealth 0, because organization,
information, procedure and countervailing capacity -- not the
wealth stock -- are what the conditions inspect; and replacing
seeker wealth by any level that keeps the conversion affordable
leaves the successor unchanged (Stage 1869 wealth invariance
through Stage 1870's permitted spend). What wealth can do is
fund conversion spend, bounded by the L8 cap when one binds;
that bounded channel is the whole of its influence here.

Legitimacy remains OPEN. A valid procedure and a bounded
influence channel establish that the transition followed the
specified governance procedure; they do not establish that the
resulting rule is legitimate (Stages 1819, 1849). No legitimacy
predicate is defined in this module, deliberately: defining one
from procedural facts would collapse normative validity into
institutional validity.

Overlap audit (exact): Stage 1849 `AmendmentProposal` /
`ValidAmendmentProcedure` / `canonicalAmendment` /
`bankAmendment` / `canonical_amendment_procedure` /
`unauthorized_amendment_NEGATIVE`, Stage 1848 `AppendOnly` /
`canonical_archive_preservation`, Stage 1869
`ruleWritingWeight` / `weight_wealth_invariant`, Stage 1870
`L8Intervention` / `intervenedWeight` / `cap_bounds_gain`,
Stage 1871 `oversightCapacity` /
`countervailingCapacity1871_PARTIAL` /
`captured_oversight_zero_NEGATIVE`, Stage 1861
`canonical_institutional_viability` composed in proof terms.
Earlier repo rule-evolution results are a different ontology and
are not imported or identified:
`EndogenousInstitutionalRuleEvolution.headline` (menu membership
over supplied constitution and access-regime menus),
`GovernanceFeedbackAndAmendment.menu_successor_valid` /
`capped_decisive_amendment` (voting-menu successor and
decisiveness), `GovernanceP9Coordinates.governance_p9_coordinates_PARTIAL`
(supplied governance coordinates). Bridge only: those results
move rules through menus and votes; this transition moves a named
rulebook through a named amendment procedure bounded by counted
countervailing capacity on the common path. Superseded index
draft `InfluenceCapture1872` (batch1869-1876): 0 keep as-is.

**Status: PARTIAL.** One transition step on stipulated stocks;
who sets Q_t and the cap, repeated transitions, feedback from
R_{t+1} to W_{t+1} (Phase J), government choice (Stage 1873)
and legitimacy are not modelled. Counts 0 closed-conditional /
2 NEGATIVE-bounded / 10 PARTIAL unchanged.
-/

namespace InstitutionalAccessControl

/-- Inputs of the endogenous rule transition
R_{t+1} = Gamma(R_t, W_t, O_t, Q_t, P_t, u_t^{L8}): current
rulebook, amendment proposal with its governance procedure and
archive pair, the influence-seeker's resource profile (wealth and
organization as distinct components), conversion spend, the L8
intervention, and state capacity. Political influence P_t and
countervailing capacity are derived from these by
`politicalInfluence` and Stage 1871 `oversightCapacity`, not
supplied as outcome fields. -/
structure RuleTransitionState where
  rule : Rulebook
  amendment : AmendmentProposal
  gov : Governance
  matrix : AuthorityMatrix
  archiveBefore : RuleArchive
  archiveAfter : RuleArchive
  seekerResources : ControlResources
  conversionSpend : Nat
  intervention : L8Intervention
  stateCapacity : Nat

/-- Decidability of the Stage 1849 procedure from its components,
so the transition below computes rather than invoking classical
choice on a proposition. -/
instance decidableValidAmendmentProcedure (gov : Governance)
    (m : AuthorityMatrix) (archiveBefore archiveAfter : RuleArchive)
    (a : AmendmentProposal) :
    Decidable (ValidAmendmentProcedure gov m archiveBefore
      archiveAfter a) := by
  unfold ValidAmendmentProcedure IndependentOf
  infer_instance

/-- Political influence P_t: the seeker's rule-writing weight
after conversion under the L8 intervention (Stages 1869-1870).
Wealth enters only as affordable, possibly capped, spend. -/
def politicalInfluence (s : RuleTransitionState) : Nat :=
  intervenedWeight s.seekerResources s.conversionSpend
    s.intervention

/-- The transition Gamma: adopt the proposed rulebook exactly
when the amendment procedure is valid (Stage 1849), the proposal
amends the current rulebook, and political influence does not
exceed countervailing capacity plus state capacity. Otherwise
the current rulebook persists: influence without procedure, or
procedure under captured oversight with influence above the
bound, changes no rule. -/
def gammaRuleTransition (s : RuleTransitionState) : Rulebook :=
  if ValidAmendmentProcedure s.gov s.matrix s.archiveBefore
        s.archiveAfter s.amendment ∧
      s.amendment.oldRulebook = s.rule ∧
      politicalInfluence s ≤
        oversightCapacity s.gov + s.stateCapacity then
    s.amendment.newRulebook
  else
    s.rule

/-- Canonical transition state on the common path: rulebook
version 1, the canonical amendment to version 2 reviewed by the
auditor, the bank as influence-seeker converting 4 wealth under
an L8 cap of 2, state capacity 0 -- the bound is met by
countervailing capacity 21 alone against influence 17. -/
def canonicalTransitionState : RuleTransitionState where
  rule := rulebookV1
  amendment := canonicalAmendment
  gov := canonicalGovernance
  matrix := canonicalMatrix
  archiveBefore := archiveV1
  archiveAfter := archiveV2
  seekerResources := bankResources
  conversionSpend := 4
  intervention := L8Intervention.conversionCap 2
  stateCapacity := 0

/-- Wealth replacement invariance: replacing the seeker's wealth
by any level that keeps the permitted conversion spend
affordable, with organization, information, infrastructure,
procedure, intervention and capacities fixed, leaves the
successor rulebook unchanged. The wealth stock behind the spend
does not determine the transition; the bounded spend does. -/
theorem transition_wealth_invariant (s : RuleTransitionState)
    (w : Nat)
    (hnew : permittedSpend s.intervention s.conversionSpend ≤ w)
    (hold : permittedSpend s.intervention s.conversionSpend ≤
      s.seekerResources.wealth) :
    gammaRuleTransition
        { s with seekerResources :=
            ⟨w, s.seekerResources.orgCapacity,
              s.seekerResources.infoStock,
              s.seekerResources.infraControl⟩ } =
      gammaRuleTransition s := by
  have hweight :
      intervenedWeight
          ⟨w, s.seekerResources.orgCapacity,
            s.seekerResources.infoStock,
            s.seekerResources.infraControl⟩
          s.conversionSpend s.intervention =
        intervenedWeight s.seekerResources s.conversionSpend
          s.intervention := by
    unfold intervenedWeight
    rw [convert_raises_weight _ _ hnew,
      convert_raises_weight _ _ hold,
      weight_wealth_invariant s.seekerResources w]
  have hpol : politicalInfluence
        { s with seekerResources :=
            ⟨w, s.seekerResources.orgCapacity,
              s.seekerResources.infoStock,
              s.seekerResources.infraControl⟩ } =
      politicalInfluence s := hweight
  unfold gammaRuleTransition
  rw [hpol]

/-- Headline (PARTIAL as a stage, proved in-model): the canonical
transition adopts rulebook version 2 through the valid Stage
1849 procedure, with political influence 17 bounded by
countervailing capacity 21 at state capacity 0; adoption is the
append-only archive extension of Stage 1848 and the earlier
decision's provenance still resolves; institutional viability
stands (Stage 1861). The same transition with seeker wealth
replaced by 1000, and with seeker wealth 0, adopts the same
rulebook: wealth is neither the trigger nor a requirement. -/
theorem endogenousRuleTransition1872_PARTIAL :
    gammaRuleTransition canonicalTransitionState = rulebookV2 ∧
      (gammaRuleTransition canonicalTransitionState).version =
        ruleV2 ∧
      politicalInfluence canonicalTransitionState = 17 ∧
      oversightCapacity canonicalTransitionState.gov = 21 ∧
      politicalInfluence canonicalTransitionState ≤
        oversightCapacity canonicalTransitionState.gov +
          canonicalTransitionState.stateCapacity ∧
      ValidAmendmentProcedure canonicalGovernance canonicalMatrix
        archiveV1 archiveV2 canonicalAmendment ∧
      AppendOnly archiveV1 archiveV2 ∧
      DecisionProvenanceResolves archiveV2
        (evaluate recognitionGateSpec herdClaim canonicalEvidence
          [] 10) ∧
      InstitutionalViability canonicalInstitutionalState ∧
      gammaRuleTransition
          { canonicalTransitionState with
            seekerResources := ⟨1000, 6, 4, 5⟩ } = rulebookV2 ∧
      gammaRuleTransition
          { canonicalTransitionState with
            seekerResources := ⟨0, 6, 4, 5⟩ } = rulebookV2 := by
  refine ⟨by decide, by decide, by decide, by decide, by decide,
    canonical_amendment_procedure.1,
    canonical_archive_preservation.1,
    canonical_archive_preservation.2.2.1,
    canonical_institutional_viability, by decide, by decide⟩

/-- Witness (Test A): wealth invariance applied -- raising seeker
wealth from 10 to 1000 under the same cap, procedure and
oversight leaves the successor at version 2 by the invariance
theorem, and the influence bound is the Stage 1870 cap bound
composed with Stage 1871 capacity. -/
theorem witness_1872 :
    gammaRuleTransition
        { canonicalTransitionState with
          seekerResources :=
            ⟨1000, bankResources.orgCapacity,
              bankResources.infoStock,
              bankResources.infraControl⟩ } =
      gammaRuleTransition canonicalTransitionState ∧
    politicalInfluence canonicalTransitionState ≤
      ruleWritingWeight bankResources + 2 ∧
    oversightCapacity canonicalGovernance = 21 := by
  refine ⟨transition_wealth_invariant canonicalTransitionState
      1000 (by decide) (by decide), ?_,
    countervailingCapacity1871_PARTIAL.1⟩
  have h := (cap_bounds_gain bankResources 4 2 (by decide)).2
  exact h

/-- NEGATIVE (Test B, dropped hypotheses: valid procedure, then
countervailing capacity). Wealth 1000 behind the bank's
self-amendment leaves version 1 in place, composing Stage 1849's
unauthorized-amendment result; and under captured governance
with state capacity 0 the same canonical proposal is blocked
because influence 17 exceeds oversight capacity 0, composing
Stage 1871's capture result. Wealth does not buy the transition
past procedure or past the countervailing bound. -/
theorem wealth_cannot_force_transition_NEGATIVE :
    gammaRuleTransition
        { canonicalTransitionState with
          amendment := bankAmendment,
          seekerResources := ⟨1000, 6, 4, 5⟩ } = rulebookV1 ∧
      ¬ ValidAmendmentProcedure canonicalGovernance canonicalMatrix
          archiveV1 archiveV2 bankAmendment ∧
      gammaRuleTransition
          { canonicalTransitionState with
            gov := capturedGovernance } = rulebookV1 ∧
      oversightCapacity capturedGovernance = 0 ∧
      politicalInfluence canonicalTransitionState = 17 := by
  refine ⟨by decide, unauthorized_amendment_NEGATIVE.1, by decide,
    captured_oversight_zero_NEGATIVE.1, by decide⟩

-- Hollow audit (Test D): the successor is not the proposal's
-- new-rulebook field projected, since the same proposal field
-- yields version 2 under canonical governance and version 1
-- under captured governance; nor is it a wealth threshold, since
-- wealth 0 adopts and wealth 1000 behind self-amendment does not.
theorem transition_not_proposal_field_hollow :
    canonicalAmendment.newRulebook = rulebookV2 ∧
      gammaRuleTransition canonicalTransitionState = rulebookV2 ∧
      gammaRuleTransition
          { canonicalTransitionState with
            gov := capturedGovernance } = rulebookV1 ∧
      gammaRuleTransition
          { canonicalTransitionState with
            seekerResources := ⟨0, 6, 4, 5⟩ } = rulebookV2 ∧
      gammaRuleTransition
          { canonicalTransitionState with
            amendment := bankAmendment,
            seekerResources := ⟨1000, 6, 4, 5⟩ } = rulebookV1 := by
  refine ⟨rfl, endogenousRuleTransition1872_PARTIAL.1,
    wealth_cannot_force_transition_NEGATIVE.2.2.1,
    endogenousRuleTransition1872_PARTIAL.2.2.2.2.2.2.2.2.2.2,
    wealth_cannot_force_transition_NEGATIVE.1⟩

end InstitutionalAccessControl

#print axioms InstitutionalAccessControl.transition_wealth_invariant
#print axioms InstitutionalAccessControl.endogenousRuleTransition1872_PARTIAL
#print axioms InstitutionalAccessControl.witness_1872
#print axioms InstitutionalAccessControl.wealth_cannot_force_transition_NEGATIVE
#print axioms InstitutionalAccessControl.transition_not_proposal_field_hollow
