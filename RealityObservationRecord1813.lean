/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Shehzad Ahmed
-/
import InstitutionalAccessControlCommon
import EscPrimitives

/-!
# Reality, observation and record are separate objects (Stage 1813)

Plan objective (Phase A): define physical conditions, events, observations
and records as separate objects. Headline: reality is not recognition --
`EventExists e` does not imply `Recorded e`, and (the other direction,
needed for the hollow audit) a record can exist for an event that never
happened. A physical asset is not automatically a recorded asset.

Composition (exact): `EscPrimitives.Event` (Stage 1060) via the explicit
bridge `toEscEvent`, and `EscPrimitives.triggered_empty` applied to the
unrecorded canonical event: with no recognised identifiers, the ESC
contract machinery creates no obligation. The bridge loses asset, actor
and quantity; that loss is stated, not hidden.

**Status: PARTIAL.** The separation is proved inside the model. What is
not established: any link from `World` to a real material state, how
observations are produced, or record-keeping practice of any institution.
Counts 0/2/10 unchanged.
-/

namespace InstitutionalAccessControl

/-- A physical condition of an asset: how much there is and whether it is
sound. Material state, before any institution looks at it. -/
structure PhysicalCondition where
  asset : Asset
  quantity : Nat
  sound : Bool
  deriving DecidableEq, Repr

/-- The modelled material world: physical conditions and the events that
in fact occurred. Institutions do not get to edit this. -/
structure World where
  conditions : List PhysicalCondition
  events : List Event
  deriving DecidableEq

/-- An observation: someone looked at an event at a time and reported a
quantity. Distinct from the event and from any record made from it. -/
structure Observation where
  id : Nat
  event : Event
  observer : Institution
  observedAt : Time
  reportedQuantity : Nat
  deriving DecidableEq, Repr

/-- A record: an institution wrote something down, citing the observation
it came from. A record can misstate the quantity, and a fabricated record
can cite no genuine observation at all. -/
structure Record where
  id : Nat
  observationId : Nat
  event : Event
  recordedBy : Institution
  recordedAt : Time
  statedQuantity : Nat
  deriving DecidableEq, Repr

/-- The event in fact occurred in the modelled world. -/
def EventExists (w : World) (e : Event) : Prop := e ∈ w.events

/-- Some observation in the list is an observation of `e`. -/
def ObservedIn (obs : List Observation) (e : Event) : Prop :=
  ∃ o ∈ obs, o.event = e

/-- Some record in the list records `e`. Defined from records alone --
deliberately not defined as `EventExists` (hollow audit). -/
def RecordedIn (recs : List Record) (e : Event) : Prop :=
  ∃ r ∈ recs, r.event = e

/-- The physical quantity of an asset in the world, if a condition for it
is present. -/
def conditionQuantity (w : World) (a : Asset) : Option Nat :=
  (w.conditions.find? fun c => c.asset = a).map PhysicalCondition.quantity

/-- A record is faithful when it cites an observation of the same event,
the event exists, and the stated quantity matches both the observation
and the physical condition. Each leg can fail separately. -/
def FaithfulRecord (w : World) (o : Observation) (r : Record) : Prop :=
  r.observationId = o.id ∧ o.event = r.event ∧ EventExists w r.event ∧
    r.statedQuantity = o.reportedQuantity ∧
    conditionQuantity w r.event.asset = some r.statedQuantity

/-- Headline (PARTIAL as a stage, proved in-model): reality is not
recognition, in both directions. There is a world and event that exist
with no record, and a record of an event that does not exist in that
world. Neither predicate is defined in terms of the other. -/
theorem reality_is_not_recognition :
    (∃ (w : World) (e : Event) (recs : List Record),
      EventExists w e ∧ ¬ RecordedIn recs e) ∧
    (∃ (w : World) (e : Event) (recs : List Record),
      RecordedIn recs e ∧ ¬ EventExists w e) := by
  constructor
  · exact ⟨⟨[], [herdEvent]⟩, herdEvent, [], by simp [EventExists],
      by simp [RecordedIn]⟩
  · refine ⟨⟨[], []⟩, herdEvent, [⟨1, 99, herdEvent, registry, 4, 12⟩],
      ⟨⟨1, 99, herdEvent, registry, 4, 12⟩, by simp, rfl⟩, ?_⟩
    simp [EventExists]

/-- A faithful record does reach back to an existing event: the bridge
from record to reality needs the observation link, the existence leg and
the quantity legs, all named. -/
theorem faithful_record_event_exists {w : World} {o : Observation}
    {r : Record} (h : FaithfulRecord w o r) : EventExists w r.event := h.2.2.1

/-- A faithful record's stated quantity is the physical quantity. -/
theorem faithful_record_quantity {w : World} {o : Observation}
    {r : Record} (h : FaithfulRecord w o r) :
    conditionQuantity w r.event.asset = some r.statedQuantity := h.2.2.2.2

/-! ## Canonical path objects for Stage 1813 -/

/-- Canonical world: twelve sound head, and the ownership event occurred. -/
def canonicalWorld : World :=
  ⟨[⟨herd, 12, true⟩], [herdEvent]⟩

/-- Canonical observation of the herd event by the registry at time 4. -/
def canonicalObservation : Observation := ⟨1, herdEvent, registry, 4, 12⟩

/-- Canonical record made from the canonical observation. -/
def canonicalRecord : Record := ⟨1, 1, herdEvent, registry, 4, 12⟩

/-- Witness: the headline applied on the canonical path. Before any
record is made the event exists unrecorded; the canonical record is
faithful, so after recording the quantity leg reaches the physical
condition. -/
theorem witness_1813 :
    EventExists canonicalWorld herdEvent ∧
      ¬ RecordedIn [] herdEvent ∧
      FaithfulRecord canonicalWorld canonicalObservation canonicalRecord ∧
      RecordedIn [canonicalRecord] herdEvent := by
  refine ⟨by simp [EventExists, canonicalWorld], by simp [RecordedIn], ?_,
    by unfold RecordedIn
       exact ⟨canonicalRecord, List.mem_singleton_self canonicalRecord,
         (rfl : canonicalRecord.event = herdEvent)⟩⟩
  have h1 : canonicalRecord.observationId = canonicalObservation.id := rfl
  have h2 : canonicalObservation.event = canonicalRecord.event := rfl
  have h3 : EventExists canonicalWorld canonicalRecord.event := by
    simp [EventExists, canonicalWorld, canonicalRecord]
  have h4 : canonicalRecord.statedQuantity =
      canonicalObservation.reportedQuantity := rfl
  have h5 : conditionQuantity canonicalWorld canonicalRecord.event.asset =
      some canonicalRecord.statedQuantity := rfl
  exact ⟨h1, h2, h3, h4, h5⟩

/-- NEGATIVE (dropped hypothesis: the observation/existence link). Drop
the requirement that a record cite a genuine observation of an existing
event, and a fabricated record records an event that never happened,
stating a quantity no physical condition supports. Same model, same
canonical event; only the link is dropped. -/
theorem fabricated_record_NEGATIVE :
    ∃ (w : World) (r : Record),
      RecordedIn [r] herdEvent ∧ ¬ EventExists w herdEvent ∧
        conditionQuantity w herd = none := by
  refine ⟨⟨[], []⟩, ⟨7, 99, herdEvent, registry, 4, 500⟩,
    ⟨⟨7, 99, herdEvent, registry, 4, 500⟩, by simp, rfl⟩, ?_, rfl⟩
  simp [EventExists]

/-- NEGATIVE (dropped hypothesis: quantity fidelity). A record citing the
genuine canonical observation but misstating the quantity is a record of
an existing event whose stated quantity is not the physical quantity:
the record-error case Stage 1820 needs. -/
theorem record_error_NEGATIVE :
    ∃ r : Record,
      RecordedIn [r] herdEvent ∧ EventExists canonicalWorld herdEvent ∧
        r.observationId = canonicalObservation.id ∧
        conditionQuantity canonicalWorld herd ≠ some r.statedQuantity := by
  refine ⟨⟨2, 1, herdEvent, registry, 4, 5⟩,
    ⟨⟨2, 1, herdEvent, registry, 4, 5⟩, by simp, rfl⟩,
    by simp [EventExists, canonicalWorld], rfl, ?_⟩
  decide

/-! ## Composition with the existing ESC base (Stage 1060)

Bridge to `EscPrimitives.Event`: keeps identifier, time and kind;
loses asset, actor and every quantity. That loss is the translation
audit entry for this stage; no identification theorem is claimed. -/

/-- Explicit bridge into the ESC event type of Stage 1060. -/
def toEscEvent (e : Event) : EscPrimitives.Event EventKind :=
  ⟨e.id, e.time, e.kind⟩

/-- The bridge preserves identifier, time and kind, and nothing else is
claimed for it. -/
theorem toEscEvent_preserves (e : Event) :
    (toEscEvent e).id = e.id ∧ (toEscEvent e).time = e.time ∧
      (toEscEvent e).kind = e.kind := ⟨rfl, rfl, rfl⟩

/-- Composition: an existing but unrecorded (hence unrecognised) event
creates no ESC obligation. Applies `EscPrimitives.triggered_empty`
(Stage 1060) to the bridged canonical event under the empty recognised
set -- the downstream consequence of reality without recognition. -/
theorem unrecorded_no_obligation
    (c : EscPrimitives.Contract Actor EventKind) :
    EscPrimitives.triggered c [toEscEvent herdEvent] ∅ = [] :=
  EscPrimitives.triggered_empty c [toEscEvent herdEvent]

end InstitutionalAccessControl

#print axioms InstitutionalAccessControl.reality_is_not_recognition
#print axioms InstitutionalAccessControl.faithful_record_event_exists
#print axioms InstitutionalAccessControl.faithful_record_quantity
#print axioms InstitutionalAccessControl.witness_1813
#print axioms InstitutionalAccessControl.fabricated_record_NEGATIVE
#print axioms InstitutionalAccessControl.record_error_NEGATIVE
#print axioms InstitutionalAccessControl.toEscEvent_preserves
#print axioms InstitutionalAccessControl.unrecorded_no_obligation
