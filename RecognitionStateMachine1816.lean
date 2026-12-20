/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Shehzad Ahmed
-/
import EvidenceAdmissibility1815
import RecognitionTransitions

/-!
# Recognition state machine: no skipping the pipeline (Stage 1816)

Plan objective (Phase A): formalize transitions from unobserved events to
recorded, evidenced and recognized states. Headline: a recognized state
is reachable only through observed, recorded and evidenced states, and
the evidenced step carries admissible evidence under a named rulebook --
recognition cannot jump from reality, or from a bare record, straight to
recognized. Rejection is a separate terminal branch from the recorded
state when the evidence is inadmissible.

Hollow audit, stated plainly: the no-skip property is enforced by the
constructor discipline of `Reach`; the substantive content is that each
constructor carries its pipeline guard (a genuine observation, a record
citing it, admissible evidence under a rulebook), and the inversion
theorems extract those guards from any derivation. The NEGATIVE shows
what the dropped evidenced guard admits.

Composition (exact): Stage 1815 `Admissible` / `admissibility_rule_dependent`,
Stage 1813 `canonicalObservation` / `canonicalRecord`, and existing base
Stage 1063 `RecognitionTransitions.reach_admitted` bridged to the
recognized identifier record. Salvage: the Stage 1063 `Reach` bridge idea
from the superseded 1816 draft; its `passAll` multi-gate conjunction is
Phase C material and is not imported here.

**Status: PARTIAL.** The state machine and guards are proved in-model.
Who may drive transitions, finality/reversal (Stage 1068 territory) and
appeal of a rejection (Phase D) are not established.
Counts 0/2/10 unchanged.
-/

namespace InstitutionalAccessControl

/-- Recognition states along the pipeline, plus the rejection branch. -/
inductive RecognitionState where
  | unobserved
  | observed
  | recorded
  | evidenced
  | recognized
  | rejected
  deriving DecidableEq, Repr

/-- Reachable recognition states for one event under one rulebook at one
decision time. Each constructor is one pipeline step with its guard:
observation of the event, a record citing that observation, admissible
evidence for the event, then recognition. Rejection branches from
recorded when the presented evidence is inadmissible. -/
inductive Reach (e : Event) (rb : Rulebook) (t : Time) :
    RecognitionState → Prop where
  | unobserved : Reach e rb t RecognitionState.unobserved
  | observed (o : Observation) (ho : o.event = e) :
      Reach e rb t RecognitionState.observed
  | recorded (o : Observation) (r : Record) (ho : o.event = e)
      (hr : r.observationId = o.id) (hre : r.event = e) :
      Reach e rb t RecognitionState.recorded
  | evidenced (o : Observation) (r : Record) (ev : EvidenceRecord)
      (ho : o.event = e) (hr : r.observationId = o.id)
      (hre : r.event = e) (hev : ev.event = e)
      (hadm : Admissible ev rb t) :
      Reach e rb t RecognitionState.evidenced
  | recognized (o : Observation) (r : Record) (ev : EvidenceRecord)
      (ho : o.event = e) (hr : r.observationId = o.id)
      (hre : r.event = e) (hev : ev.event = e)
      (hadm : Admissible ev rb t) :
      Reach e rb t RecognitionState.recognized
  | rejected (o : Observation) (r : Record) (ev : EvidenceRecord)
      (ho : o.event = e) (hr : r.observationId = o.id)
      (hre : r.event = e) (hev : ev.event = e)
      (hinadm : ¬ Admissible ev rb t) :
      Reach e rb t RecognitionState.rejected

/-- Headline (PARTIAL as a stage, proved in-model): recognition is
reachable only through the pipeline. Any derivation of the recognized
state exhibits an observation of the event, a record citing it, and
evidence for the event admissible under the rulebook at the decision
time. There is no constructor that skips a stage. -/
theorem recognized_requires_pipeline {e : Event} {rb : Rulebook}
    {t : Time} (h : Reach e rb t RecognitionState.recognized) :
    ∃ (o : Observation) (r : Record) (ev : EvidenceRecord),
      o.event = e ∧ r.observationId = o.id ∧ r.event = e ∧
        ev.event = e ∧ Admissible ev rb t := by
  cases h with
  | recognized o r ev ho hr hre hev hadm => exact ⟨o, r, ev, ho, hr, hre, hev, hadm⟩

/-- The evidenced state likewise carries admissible evidence: the guard
is present before recognition, not added by it. -/
theorem evidenced_requires_admissible {e : Event} {rb : Rulebook}
    {t : Time} (h : Reach e rb t RecognitionState.evidenced) :
    ∃ ev : EvidenceRecord, ev.event = e ∧ Admissible ev rb t := by
  cases h with
  | evidenced _ _ ev _ _ _ hev hadm => exact ⟨ev, hev, hadm⟩

/-- Rejection exhibits inadmissible evidence: the branch is taken for a
named reason, which is what an appeal (Phase D) would have to answer. -/
theorem rejected_requires_inadmissible {e : Event} {rb : Rulebook}
    {t : Time} (h : Reach e rb t RecognitionState.rejected) :
    ∃ ev : EvidenceRecord, ev.event = e ∧ ¬ Admissible ev rb t := by
  cases h with
  | rejected _ _ ev _ _ _ hev hinadm => exact ⟨ev, hev, hinadm⟩

/-- Witness: the full canonical path reaches recognized under rulebook
V1 at time 10, composing Stage 1815 admissibility; the headline is then
applied to extract the pipeline guards back out. -/
theorem witness_1816 :
    Reach herdEvent rulebookV1 10 RecognitionState.recognized ∧
      ∃ (o : Observation) (r : Record) (ev : EvidenceRecord),
        o.event = herdEvent ∧ r.observationId = o.id ∧
          Admissible ev rulebookV1 10 := by
  have hreach : Reach herdEvent rulebookV1 10 RecognitionState.recognized :=
    Reach.recognized canonicalObservation canonicalRecord canonicalEvidence
      rfl rfl rfl rfl admissibility_rule_dependent.1
  obtain ⟨o, r, ev, ho, hr, -, -, hadm⟩ :=
    recognized_requires_pipeline hreach
  exact ⟨hreach, o, r, ev, ho, hr, hadm⟩

/-- The same canonical evidence under the stricter rulebook V2 reaches
rejected, not recognized: rule-dependence (Stage 1815) propagates into
the state machine outcome on the same path. -/
theorem witness_1816_rejected_under_v2 :
    Reach herdEvent rulebookV2 10 RecognitionState.rejected :=
  Reach.rejected canonicalObservation canonicalRecord canonicalEvidence
    rfl rfl rfl rfl admissibility_rule_dependent.2.1

/-- Lax reachability with the evidenced guard dropped: recognition
directly from a record, no admissible evidence required. -/
inductive LaxReach (e : Event) : RecognitionState → Prop where
  | recorded (o : Observation) (r : Record) (ho : o.event = e)
      (hr : r.observationId = o.id) (hre : r.event = e) :
      LaxReach e RecognitionState.recorded
  | recognized (o : Observation) (r : Record) (ho : o.event = e)
      (hr : r.observationId = o.id) (hre : r.event = e) :
      LaxReach e RecognitionState.recognized

/-- NEGATIVE (dropped hypothesis: the evidenced/admissibility guard).
Without it, the canonical event is recognized under rulebook V2 at
time 10 even though its only evidence is inadmissible there -- exactly
the skip the headline forbids. Same model, one guard dropped. -/
theorem evidenced_guard_drop_NEGATIVE :
    LaxReach herdEvent RecognitionState.recognized ∧
      ¬ Admissible canonicalEvidence rulebookV2 10 :=
  ⟨LaxReach.recognized canonicalObservation canonicalRecord rfl rfl rfl,
    admissibility_rule_dependent.2.1⟩

/-! ## Composition: bridge to Stage 1063 recognised-identifier records

Stage 1063's `RecognitionTransitions.Reach adm` records recognised
identifiers admitted under a rule `adm`. Taking `adm i` to be "some
event with identifier `i` is recognized here" makes every identifier in
such a record a recognized event, by `reach_admitted`. -/

/-- Admission rule on identifiers induced by this state machine. -/
def admRule1816 (rb : Rulebook) (t : Time) (i : Nat) : Prop :=
  ∃ e : Event, e.id = i ∧ Reach e rb t RecognitionState.recognized

/-- Composition: every identifier in a Stage 1063 reachable record under
the induced rule names a recognized event, applying
`RecognitionTransitions.reach_admitted` (Stage 1063). -/
theorem record_identifiers_recognized {rb : Rulebook} {t : Time}
    {s : List Nat} (h : RecognitionTransitions.Reach (admRule1816 rb t) s) :
    ∀ i ∈ s, ∃ e : Event, e.id = i ∧
      Reach e rb t RecognitionState.recognized :=
  RecognitionTransitions.reach_admitted h

end InstitutionalAccessControl

#print axioms InstitutionalAccessControl.recognized_requires_pipeline
#print axioms InstitutionalAccessControl.evidenced_requires_admissible
#print axioms InstitutionalAccessControl.rejected_requires_inadmissible
#print axioms InstitutionalAccessControl.witness_1816
#print axioms InstitutionalAccessControl.witness_1816_rejected_under_v2
#print axioms InstitutionalAccessControl.evidenced_guard_drop_NEGATIVE
#print axioms InstitutionalAccessControl.record_identifiers_recognized
