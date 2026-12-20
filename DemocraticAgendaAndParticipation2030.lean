/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Shehzad Ahmed
-/
import ConstitutionalDivisionOfPower2029
import ConstitutionalChoiceAggregation1874

/-!
# Democratic agenda and participation (Stage 2030, Wave IX)

Plan: participation and collective influence over priorities.
Agenda power is Stage 1993's (scarce slots, setter, attended
issues); aggregation is Stage 1874's (Borda scores under
eligibility/veto constraints, majority cycle possible).
Democratic agenda here = agenda power exercised with a
participation quorum and the affected issue actually attended,
composed with the 1874 aggregate choice. Participation without
agenda access, and aggregation without eligibility discipline,
are the negatives. L8 seven questions in `agendaAudit`.

Overlap audit (exact): reuses Stage 1993 `Agenda`, `AgendaPower`,
`Attended`, `canonicalAgenda`, `alternativeAgenda`,
`agendaAttentionPower1993_canonical_check_PARTIAL`; Stage 1874 `aggregateChoice`,
`canonicalMechanism`, `canonicalRankings`, `canonicalProposals`,
`proposalA`, `constitutionalChoiceAggregation1874_PARTIAL`,
`majority_cycle_NEGATIVE`; Stage 2025 coalition membership as
the participant list. `Participation` is new only as the quorum
conjunction. Attention is not importance and a Borda winner is
not legitimacy (ROIE non-collapse).

**Status: PARTIAL (conditional).** Quorum/agenda/aggregation
arithmetic in-model; real representation, turnout and agenda
capture dynamics OPEN. Counts 0/2/10 unchanged. Merged to main; not a tagged release.
-/

namespace CountervailingPower

open InstitutionalAccessControl SocialTemporalPower
  InstitutionalPower PowerArchitecture EpistemicPower

/-- Participation: an agenda, participants, and a quorum. -/
structure Participation where
  agenda : Agenda
  participants : List Actor
  quorum : Nat
  deriving DecidableEq, Repr

/-- Democratic agenda: agenda power (1993), quorum met, and the
financing-access issue actually attended -- participation that
never reaches the agenda is nominal. -/
def DemocraticAgenda (p : Participation) : Prop :=
  AgendaPower p.agenda ∧ p.quorum ≤ p.participants.length ∧
    Attended p.agenda Issue.financingAccess

/-- Canonical: canonical agenda, coalition members, quorum 3. -/
def canonicalParticipation : Participation :=
  ⟨canonicalAgenda, canonicalCoalition.members, 3⟩

/-- L8 audit: constrains agenda/attention power, bank loses
sole agenda-setting, participants gain, no shift, no new
bottleneck, capturable, challengeable. -/
def agendaAudit : InterventionAudit :=
  ⟨PowerDomain.agendaAttention, bank, registry,
    true, none, false, true, true⟩

/-- Adding a participant preserves a democratic agenda,
generally. -/
theorem democraticAgenda_mono_participant (p : Participation)
    (a : Actor) (h : DemocraticAgenda p) :
    DemocraticAgenda ⟨p.agenda, a :: p.participants, p.quorum⟩ := by
  refine ⟨h.1, ?_, h.2.2⟩
  have hlen := h.2.1
  simp only [List.length_cons]
  omega

/-- Headline (PARTIAL as a stage, proved in-model): democratic
agenda canonical, aggregate choice is proposal A under
eligibility constraints (1874), herd health still excluded by
scarce slots (1993), L8 audit passes, division leg composed. -/
theorem democraticAgendaAndParticipation2030_canonical_check_PARTIAL :
    DemocraticAgenda canonicalParticipation ∧
      aggregateChoice canonicalMechanism canonicalRankings
          canonicalProposals = some proposalA ∧
      ¬ Attended canonicalAgenda Issue.herdHealth ∧
      L8AuditPasses agendaAudit ∧
      DivisionOfPower canonicalGovernance canonicalMatrix
        selfDependence [auditorInst, ruleAuthority] :=
  ⟨⟨agendaAttentionPower1993_canonical_check_PARTIAL.1, by decide,
      agendaAttentionPower1993_canonical_check_PARTIAL.2.1⟩,
    constitutionalChoiceAggregation1874_PARTIAL.1,
    agendaAttentionPower1993_canonical_check_PARTIAL.2.2.1, by decide,
    constitutionalDivisionOfPower2029_canonical_check_PARTIAL.1⟩

/-- Witness (Test A): farmer participates, financing attended,
aggregate choice explicit, agenda domain named. -/
theorem witness_2030 :
    farmer ∈ canonicalParticipation.participants ∧
      Attended canonicalAgenda Issue.financingAccess ∧
      DemocraticAgenda canonicalParticipation ∧
      agendaAudit.constrained = PowerDomain.agendaAttention :=
  ⟨by decide, agendaAttentionPower1993_canonical_check_PARTIAL.2.1,
    democraticAgendaAndParticipation2030_canonical_check_PARTIAL.1, rfl⟩

/-- NEGATIVE (Test B, dropped hypotheses named): quorum unmet
breaks it; an agenda where financing is not attended breaks it
even with quorum; pairwise majorities cycle (1874) --
participation and aggregation do not by themselves produce a
coherent or legitimate collective priority, and agenda-setting
can be captured by slot scarcity. -/
theorem agenda_leg_drop_NEGATIVE :
    ¬ DemocraticAgenda ⟨canonicalAgenda,
        canonicalCoalition.members, 4⟩ ∧
      ¬ DemocraticAgenda ⟨⟨bank, [Issue.ruleAmendment], 2⟩,
          canonicalCoalition.members, 3⟩ ∧
      pairwiseSupport [1, 1, 1] [[0, 1, 2], [1, 2, 0], [2, 0, 1]]
          0 1 = 2 ∧
      pairwiseSupport [1, 1, 1] [[0, 1, 2], [1, 2, 0], [2, 0, 1]]
          1 0 = 1 :=
  ⟨by intro h; exact absurd h.2.1 (by decide),
    by intro h; exact absurd h.2.2 (by decide),
    majority_cycle_NEGATIVE.1, majority_cycle_NEGATIVE.2.1⟩

/-- Hollow audit (Test D): same agenda flips with quorum alone;
same quorum flips with the agenda alone. -/
theorem agenda_not_supplied_hollow :
    DemocraticAgenda canonicalParticipation ∧
      ¬ DemocraticAgenda ⟨canonicalAgenda,
          canonicalCoalition.members, 4⟩ ∧
      ¬ DemocraticAgenda ⟨⟨bank, [Issue.ruleAmendment], 2⟩,
          canonicalCoalition.members, 3⟩ :=
  ⟨democraticAgendaAndParticipation2030_canonical_check_PARTIAL.1,
    agenda_leg_drop_NEGATIVE.1, agenda_leg_drop_NEGATIVE.2.1⟩

end CountervailingPower

/-- General headline (Stage 2030, hollow-headline fix): quantified
statement proved by applying the in-file general lemma. The closed
canonical conjunction is retained as `democraticAgendaAndParticipation2030_canonical_check_PARTIAL`;
canonical values and composition legs stay there. PARTIAL: the
general statement is narrower than the canonical conjunction. -/
theorem democraticAgendaAndParticipation2030_PARTIAL (p : Participation)
    (a : Actor) (h : DemocraticAgenda p) :
    DemocraticAgenda ⟨p.agenda, a :: p.participants, p.quorum⟩ :=
  democraticAgenda_mono_participant p a h

#print axioms CountervailingPower.democraticAgenda_mono_participant
#print axioms CountervailingPower.democraticAgendaAndParticipation2030_canonical_check_PARTIAL
#print axioms CountervailingPower.democraticAgendaAndParticipation2030_PARTIAL
#print axioms CountervailingPower.witness_2030
#print axioms CountervailingPower.agenda_leg_drop_NEGATIVE
#print axioms CountervailingPower.agenda_not_supplied_hollow
