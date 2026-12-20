/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Shehzad Ahmed
-/
import AgendaAttentionPower1993

/-!
# Cultural and normative power (Stage 1994, Wave V)

Plan (FULL_PLAN_1961_2040_RECOVERED.md, Wave V): influence
over social norms, values, legitimacy and accepted conduct.
A norm profile accepts some conduct and sanctions other
conduct; normative acceptance is a fourth validity domain
(ROIE Section 3) and is not collapsed into institutional
recognition: the herd claim is recognised and its contract
enforceable (Stages 1817/1985) while distress sale of the
herd is norm-sanctioned, not norm-accepted, in the same
model. Conversely norm-accepted cooperative ownership does
not by itself authorise financing (Stage 1817 leg).

Overlap audit (exact): reuses Stage 1993 agenda path,
Stage 1817 `RecognizedClaim` / `FinancingAuthorized` /
`recognition_not_financing`, Stage 1985
`contractualLegalPower1985_PARTIAL`. No prior norm, value or
legitimacy type exists in 1813-1993 (`legitimacy` there is
the OPEN amendment-legitimacy label, not a norm object), so
`Conduct`/`NormProfile` are new and named here; no duplicate
claim or contract type (plan Part V). Part VII negatives:
legal recognition does not imply normative legitimacy;
normative acceptance does not imply practical capacity.

**Status: PARTIAL (conditional).** Norm membership proved
in-model over a supplied profile; how norms form, whose
values they are, and whether they are legitimate are OPEN
(normative validity established by no programme, ROIE
Section 13). Counts 0/2/10 unchanged. Merged to main;
not a tagged release.
-/

namespace SocialTemporalPower

open InstitutionalAccessControl EpistemicPower InstitutionalPower

/-- Conduct a norm profile can accept or sanction on the
common path. Stipulative in-model. -/
inductive Conduct where
  | cooperativeOwnership
  | mutualAid
  | distressSale
  | speculativeHoarding
  deriving DecidableEq, Repr

/-- A norm profile: whose norms, which conduct is accepted,
which is sanctioned. -/
structure NormProfile where
  holder : Actor
  accepted : List Conduct
  sanctioned : List Conduct
  deriving DecidableEq, Repr

/-- Normative acceptance is membership in the accepted list;
it is not institutional recognition (ROIE Section 3). -/
def NormAccepted (p : NormProfile) (c : Conduct) : Prop :=
  c ∈ p.accepted

instance (p : NormProfile) (c : Conduct) :
    Decidable (NormAccepted p c) :=
  inferInstanceAs (Decidable (c ∈ p.accepted))

/-- Normative sanction is membership in the sanctioned list. -/
def NormSanctioned (p : NormProfile) (c : Conduct) : Prop :=
  c ∈ p.sanctioned

instance (p : NormProfile) (c : Conduct) :
    Decidable (NormSanctioned p c) :=
  inferInstanceAs (Decidable (c ∈ p.sanctioned))

/-- A coherent profile never both accepts and sanctions the
same conduct. -/
def CoherentNorms (p : NormProfile) : Prop :=
  ∀ c : Conduct, ¬ (NormAccepted p c ∧ NormSanctioned p c)

/-- Canonical profile: cooperative ownership and mutual aid
accepted, distress sale sanctioned. -/
def canonicalNorms : NormProfile :=
  ⟨farmer, [Conduct.cooperativeOwnership, Conduct.mutualAid],
    [Conduct.distressSale]⟩

/-- Coherence excludes joint acceptance and sanction,
generally. -/
theorem coherent_not_both {p : NormProfile}
    (h : CoherentNorms p) (c : Conduct) :
    ¬ (NormAccepted p c ∧ NormSanctioned p c) := h c

/-- The canonical profile is coherent, case by case. -/
theorem canonicalNorms_coherent : CoherentNorms canonicalNorms := by
  intro c
  cases c <;> decide

/-- Headline (PARTIAL as a stage, proved in-model):
cooperative ownership is norm-accepted, distress sale is
norm-sanctioned and not norm-accepted, the profile is
coherent, and the herd claim is recognised -- institutional
validity without normative acceptance of distress sale. -/
theorem culturalNormativePower1994_canonical_check_PARTIAL :
    NormAccepted canonicalNorms Conduct.cooperativeOwnership ∧
      NormSanctioned canonicalNorms Conduct.distressSale ∧
      ¬ NormAccepted canonicalNorms Conduct.distressSale ∧
      CoherentNorms canonicalNorms ∧
      RecognizedClaim herdClaim rulebookV1 10 :=
  ⟨by decide, by decide, by decide, canonicalNorms_coherent,
    witness_1817.1⟩

/-- Witness (Test A): headline applied on the common path --
norm-accepted cooperation, enforceable contract (1985),
financing attended on the agenda (1993), distress sale
sanctioned. -/
theorem witness_1994 :
    NormAccepted canonicalNorms Conduct.cooperativeOwnership ∧
      EnforceableContract canonicalMatrix canonicalFacilities
        canonicalContract ∧
      Attended canonicalAgenda Issue.financingAccess ∧
      NormSanctioned canonicalNorms Conduct.distressSale :=
  ⟨culturalNormativePower1994_canonical_check_PARTIAL.1,
    contractualLegalPower1985_PARTIAL.1,
    agendaAttentionPower1993_canonical_check_PARTIAL.2.1,
    culturalNormativePower1994_canonical_check_PARTIAL.2.1⟩

/-- NEGATIVE (Test B, dropped hypotheses named): drop the
accepted list and cooperative ownership is not norm-accepted;
keep acceptance but drop the facility and financing is still
not authorised -- normative acceptance is not practical
capacity, and recognition is not legitimacy (Part VII). -/
theorem norm_leg_drop_NEGATIVE :
    ¬ NormAccepted ⟨farmer, [], [Conduct.distressSale]⟩
        Conduct.cooperativeOwnership ∧
      NormAccepted canonicalNorms
        Conduct.cooperativeOwnership ∧
      ¬ FinancingAuthorized [] herdClaim ∧
      RecognizedClaim herdClaim rulebookV1 10 :=
  ⟨by decide, by decide, recognition_not_financing.2,
    witness_1817.1⟩

/-- Hollow audit (Test D): acceptance is not a field of the
conduct. The same conduct flips between the canonical and
the empty profile while holder and sanction list stay fixed. -/
theorem norm_not_supplied_hollow :
    NormAccepted canonicalNorms Conduct.cooperativeOwnership ∧
      ¬ NormAccepted ⟨farmer, [], [Conduct.distressSale]⟩
          Conduct.cooperativeOwnership ∧
      canonicalNorms.holder = farmer :=
  ⟨by decide, by decide, rfl⟩

end SocialTemporalPower

#print axioms SocialTemporalPower.coherent_not_both
#print axioms SocialTemporalPower.canonicalNorms_coherent
#print axioms SocialTemporalPower.culturalNormativePower1994_canonical_check_PARTIAL
#print axioms SocialTemporalPower.witness_1994
#print axioms SocialTemporalPower.norm_leg_drop_NEGATIVE
#print axioms SocialTemporalPower.norm_not_supplied_hollow
