/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Shehzad Ahmed
-/
import EvidenceProvenance1814
import EvidenceAdmission

/-!
# Evidence admissibility is rule-dependent (Stage 1815)

Plan objective (Phase A): define which evidence is admissible under a
particular rule version. Headline: `Admissible ev rb t` is relative to a
versioned rulebook -- the same evidence satisfies one institution's
admissibility requirements and fails another's, with no contradiction.
Admissibility is a conjunction of named legs (scope, integrity,
verification, authorised origin, filing window), never a hidden Boolean;
the Boolean `admissibleBool` used by the Stage 1818 gate is proved
equivalent to the proposition, leg by leg.

Composition (exact): Stage 1814 `canonicalEvidence` / `ProvenanceSound`;
existing base Stage 1062 `EvidenceAdmission.Admits`,
`EvidenceAdmission.admits_quorum`, `EvidenceAdmission.false_recognised`
exhibited as one quorum rule instance over the Stage 1813 bridge
`toEscEvent`. Salvage (duplicate-audited): `authYes_mono` from the
superseded index-based 1814 draft, relocated here where the remap said
it belongs; the plural-threshold witness shape of the superseded 1815
draft is reused as a shape only -- the classified object here is
evidence under a rule version, not a material value under a threshold.

**Status: PARTIAL.** Rule-dependence is proved in-model. Which rulebooks
are legitimate, who may issue them, and how versions transition are not
established (Phases E and I). Counts 0/2/10 unchanged.
-/

namespace InstitutionalAccessControl

/-- A versioned rulebook: the separate rule object the plan requires.
Criteria are explicit fields, so two rulebooks can differ in exactly one
named criterion. -/
structure Rulebook where
  version : RuleVersion
  issuer : Institution
  requiredScope : EvidenceScope
  authorisedOrigins : List Institution
  maxAge : Nat
  requireVerified : Bool
  deriving DecidableEq, Repr

/-- Admissibility of evidence under a rulebook at decision time `t`:
scope matches, integrity intact, verification present if the rulebook
requires it, provenance origin authorised, and the evidence was observed
no later than the decision and within the rulebook's window. -/
def Admissible (ev : EvidenceRecord) (rb : Rulebook) (t : Time) : Prop :=
  ev.scope = rb.requiredScope ∧
    ev.integrity = IntegrityStatus.intact ∧
    (rb.requireVerified = true →
      ev.verification = VerificationStatus.verified) ∧
    ev.provenance.origin ∈ rb.authorisedOrigins ∧
    ev.observedAt ≤ t ∧ t ≤ ev.observedAt + rb.maxAge

instance (ev : EvidenceRecord) (rb : Rulebook) (t : Time) :
    Decidable (Admissible ev rb t) := by
  unfold Admissible; infer_instance

/-- Boolean form of admissibility for the Stage 1818 gate evaluation,
proved equivalent below -- the gate computes with this, the theory
reasons with `Admissible`. -/
def admissibleBool (ev : EvidenceRecord) (rb : Rulebook) (t : Time) : Bool :=
  decide (Admissible ev rb t)

theorem admissibleBool_iff (ev : EvidenceRecord) (rb : Rulebook) (t : Time) :
    admissibleBool ev rb t = true ↔ Admissible ev rb t := by
  simp [admissibleBool]

/-- Canonical rulebook, version 1: registry-issued, ownership scope,
registry-origin evidence, ten-period window, verification required. -/
def rulebookV1 : Rulebook :=
  ⟨ruleV1, registry, EvidenceScope.ownership, [registry], 10, true⟩

/-- Stricter rulebook, version 2: same issuer and scope, two-period
window. Differs from `rulebookV1` in exactly the window criterion (and
version), so rule-dependence below is attributable to one named leg. -/
def rulebookV2 : Rulebook :=
  ⟨ruleV2, registry, EvidenceScope.ownership, [registry], 2, true⟩

/-- Bank rulebook: financing-capacity scope, bank-origin evidence. The
canonical ownership evidence is not admissible here -- different mandate,
not a contradiction. -/
def bankRulebook : Rulebook :=
  ⟨ruleV1, bank, EvidenceScope.financingCapacity, [bank], 10, true⟩

/-- Headline (PARTIAL as a stage, proved in-model): admissibility is
rule-dependent. The same canonical evidence, at the same decision time,
is admissible under rulebook V1 and inadmissible under the stricter V2
(window leg) and under the bank's rulebook (scope and origin legs). -/
theorem admissibility_rule_dependent :
    Admissible canonicalEvidence rulebookV1 10 ∧
      ¬ Admissible canonicalEvidence rulebookV2 10 ∧
      ¬ Admissible canonicalEvidence bankRulebook 10 := by
  refine ⟨⟨rfl, rfl, fun _ => rfl, by simp [rulebookV1, canonicalEvidence,
      evidenceFromRecord, canonicalRecord], by decide, by decide⟩, ?_, ?_⟩
  · intro h
    have hwin := h.2.2.2.2.2
    simp [rulebookV2, canonicalEvidence, evidenceFromRecord,
      canonicalRecord] at hwin
  · intro h
    have hscope := h.1
    simp [bankRulebook, canonicalEvidence, evidenceFromRecord,
      canonicalRecord] at hscope

/-- Witness: the headline applied, with Stage 1814 sound provenance
composed in -- admissible canonical evidence is also sound-provenance
evidence over the canonical record. Admissibility does not replace
provenance; both legs are exhibited. -/
theorem witness_1815 :
    Admissible canonicalEvidence rulebookV1 10 ∧
      ProvenanceSound canonicalEvidence canonicalRecord ∧
      admissibleBool canonicalEvidence rulebookV1 10 = true :=
  ⟨admissibility_rule_dependent.1, witness_1814.1,
    (admissibleBool_iff _ _ _).2 admissibility_rule_dependent.1⟩

/-- Admissibility without the integrity leg: the remaining named legs. -/
def AdmissibleWithoutIntegrity (ev : EvidenceRecord) (rb : Rulebook)
    (t : Time) : Prop :=
  ev.scope = rb.requiredScope ∧
    (rb.requireVerified = true →
      ev.verification = VerificationStatus.verified) ∧
    ev.provenance.origin ∈ rb.authorisedOrigins ∧
    ev.observedAt ≤ t ∧ t ≤ ev.observedAt + rb.maxAge

/-- NEGATIVE (dropped hypothesis: integrity). Drop the integrity leg and
compromised canonical evidence is admitted by the remaining legs under
the same rulebook at the same time, while full admissibility rejects it.
Same model, one named leg dropped. -/
theorem integrity_leg_drop_NEGATIVE :
    ∃ ev : EvidenceRecord,
      AdmissibleWithoutIntegrity ev rulebookV1 10 ∧
        ¬ Admissible ev rulebookV1 10 := by
  refine ⟨{ canonicalEvidence with integrity := IntegrityStatus.compromised },
    ⟨rfl, fun _ => rfl, by simp [rulebookV1, canonicalEvidence,
      evidenceFromRecord, canonicalRecord], by decide, by decide⟩, ?_⟩
  intro h
  exact absurd h.2.1 (by decide)

/-- NEGATIVE (dropped hypothesis: filing window). Evidence observed long
before the decision is inadmissible under V1 at time 100 purely on the
window leg; every other leg still holds. -/
theorem window_leg_NEGATIVE :
    ¬ Admissible canonicalEvidence rulebookV1 100 ∧
      canonicalEvidence.scope = rulebookV1.requiredScope ∧
      canonicalEvidence.integrity = IntegrityStatus.intact := by
  refine ⟨?_, rfl, rfl⟩
  intro h
  have hwin := h.2.2.2.2.2
  simp [rulebookV1, canonicalEvidence, evidenceFromRecord,
    canonicalRecord] at hwin

/-! ## Composition: the Stage 1062 quorum rule as one rule instance

`EvidenceAdmission.Admits` (authorised attesters, quorum, filing window)
is one concrete admissibility/recognition rule over ESC events. It is
exhibited here, over the Stage 1813 bridge, as an instance -- not
identified with `Admissible`, which is about evidence records and
rulebooks. The two rules coexist; no identification theorem is claimed. -/

/-- Salvaged `authYes_mono` (superseded 1814 draft, duplicate-audited:
no namesake in the existing base): more yes-reports never reduce the
authorised yes count. -/
theorem authYes_mono {A : Type*} {auth : Finset A} {r r' : A → Bool}
    (h : ∀ a, r a = true → r' a = true) :
    EvidenceAdmission.authYes auth r ≤ EvidenceAdmission.authYes auth r' := by
  unfold EvidenceAdmission.authYes
  apply Finset.card_le_card
  intro a ha
  simp only [Finset.mem_filter] at ha ⊢
  exact ⟨ha.1, h a ha.2⟩

/-- Composition: a quorum of authorised attesters recognises the bridged
canonical event under Stage 1062's rule, via
`EvidenceAdmission.false_recognised`, and the quorum leg is exactly
`EvidenceAdmission.admits_quorum`. Recognition under this rule still
says nothing about whether the event happened (Stage 1814 leg 2). -/
theorem quorum_rule_instance :
    EvidenceAdmission.Admits (Finset.univ : Finset (Fin 2)) 2 10
        (fun _ => true) 10 (toEscEvent herdEvent) ∧
      2 ≤ EvidenceAdmission.authYes (Finset.univ : Finset (Fin 2))
        (fun _ => true) := by
  have hadm : EvidenceAdmission.Admits (Finset.univ : Finset (Fin 2)) 2 10
      (fun _ => true) 10 (toEscEvent herdEvent) :=
    EvidenceAdmission.false_recognised (by decide) (by decide) (by decide)
  exact ⟨hadm, EvidenceAdmission.admits_quorum hadm⟩

end InstitutionalAccessControl

#print axioms InstitutionalAccessControl.admissibleBool_iff
#print axioms InstitutionalAccessControl.admissibility_rule_dependent
#print axioms InstitutionalAccessControl.witness_1815
#print axioms InstitutionalAccessControl.integrity_leg_drop_NEGATIVE
#print axioms InstitutionalAccessControl.window_leg_NEGATIVE
#print axioms InstitutionalAccessControl.authYes_mono
#print axioms InstitutionalAccessControl.quorum_rule_instance
