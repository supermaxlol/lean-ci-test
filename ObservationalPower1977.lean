/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Shehzad Ahmed
-/
import RealityObservationRecord1813
import PowerTaxonomyCapstone1968

/-!
# Observational power (Stage 1977, Wave III — informational and
epistemic power)

Plan (FULL_PLAN_1961_2040_RECOVERED.md, Wave III): capacity to
observe, measure and collect information. Who can see an event is
a relation between an institution and an observation infrastructure,
not a property of the event: on the canonical path the registry
observes the herd event and the bank does not, while the event
exists either way (Stage 1813). Observation is therefore a power
resource distinct from the material fact observed (Part I:
resource / capability / authority / exercise / effect are not
conflated; ROIE invariants 1–2).

Overlap audit (exact): reuses Stage 1813 `Observation`,
`canonicalObservation`, `ObservedIn`, `EventExists`,
`reality_is_not_recognition`, `witness_1813`. No second observation
type is defined; `ObservesEvent` is the institution-indexed
projection of 1813's list predicate, which 1813 does not state.
Cross-wave join (rewire 7.2, done): the Wave I taxonomy cone
is imported through `PowerTaxonomyCapstone1968` and its
headline composed below; the observational domain is Wave I's
`PowerDomain.observational`, in the informational-epistemic
family. Stage 1984 imports the Wave II capstone 1976.

**Status: PARTIAL (conditional).** Observation coverage is proved
in-model over supplied observation lists; who funds, mandates or
can compel observation, sensor truth and measurement error are
OPEN. Counts 0 closed-conditional / 2 NEGATIVE-bounded /
10 PARTIAL unchanged. Merged to main; not a tagged release.
-/

namespace EpistemicPower

open InstitutionalAccessControl PowerArchitecture

/-- Institution `inst` observes event `e` in observation list `obs`:
some observation in the list is by `inst` and of `e`. -/
def ObservesEvent (obs : List Observation) (inst : Institution)
    (e : Event) : Prop :=
  ∃ o ∈ obs, o.observer = inst ∧ o.event = e

/-- Observation coverage: how many observations in the list are
`inst`'s. A count of exercised observation, not a power score. -/
def observationCoverage (obs : List Observation)
    (inst : Institution) : Nat :=
  (obs.filter (fun o => o.observer = inst)).length

/-- General bridge: institution-indexed observation implies
Stage 1813's unindexed `ObservedIn`. -/
theorem observes_implies_observedIn {obs : List Observation}
    {inst : Institution} {e : Event}
    (h : ObservesEvent obs inst e) : ObservedIn obs e :=
  ⟨h.choose, h.choose_spec.1, h.choose_spec.2.2⟩

/-- Headline (PARTIAL as a stage, proved in-model): observational
asymmetry on the canonical path. The registry observes the herd
event, the bank does not, coverage differs, and the event exists
independently of both (Stage 1813 composed). -/
theorem observationalPower1977_PARTIAL :
    ObservesEvent [canonicalObservation] registry herdEvent ∧
      ¬ ObservesEvent [canonicalObservation] bank herdEvent ∧
      observationCoverage [canonicalObservation] registry = 1 ∧
      observationCoverage [canonicalObservation] bank = 0 ∧
      EventExists canonicalWorld herdEvent := by
  refine ⟨⟨canonicalObservation, by simp, rfl, rfl⟩, ?_, by decide,
    by decide, witness_1813.1⟩
  rintro ⟨o, ho, hobs, -⟩
  simp at ho
  rw [ho] at hobs
  exact absurd hobs (by decide)

/-- Witness (Test A): the headline applied with the faithful-record
leg of Stage 1813 — the registry's observation supports a faithful
record of twelve head, which the bank's non-observation cannot. -/
theorem witness_1977 :
    ObservesEvent [canonicalObservation] registry herdEvent ∧
      FaithfulRecord canonicalWorld canonicalObservation
        canonicalRecord ∧
      RecordedIn [canonicalRecord] herdEvent :=
  ⟨observationalPower1977_PARTIAL.1, witness_1813.2.2.1,
    witness_1813.2.2.2⟩

/-- NEGATIVE (Test B, dropped hypothesis: observation
infrastructure). With no observations at all, nobody observes the
event, yet it exists and is unrecorded: removing the infrastructure
removes observational power, not the material fact. -/
theorem no_observation_infrastructure_NEGATIVE :
    ¬ ObservesEvent [] registry herdEvent ∧
      EventExists canonicalWorld herdEvent ∧
      ¬ RecordedIn [] herdEvent := by
  refine ⟨?_, witness_1813.1, witness_1813.2.1⟩
  rintro ⟨o, ho, -, -⟩
  simp at ho

/-- Hollow audit (Test D): observation is not a field of the event
or the world. Stage 1813's separation holds in both directions —
existing-but-unrecorded and recorded-but-nonexistent — and on the
canonical path the same event is observed by one institution and
not another. -/
theorem observation_not_existence_hollow :
    (∃ (w : World) (e : Event) (recs : List Record),
      EventExists w e ∧ ¬ RecordedIn recs e) ∧
    (∃ (w : World) (e : Event) (recs : List Record),
      RecordedIn recs e ∧ ¬ EventExists w e) ∧
    ObservesEvent [canonicalObservation] registry herdEvent ∧
    ¬ ObservesEvent [canonicalObservation] bank herdEvent :=
  ⟨reality_is_not_recognition.1, reality_is_not_recognition.2,
    observationalPower1977_PARTIAL.1,
    observationalPower1977_PARTIAL.2.1⟩

/-- Bridge witness (Test A): Stage 1968 taxonomy headline
applied -- sixteen domains, observational domain in the
informational-epistemic family -- with the registry observing
the herd event on the same path. -/
theorem taxonomy1968_observational_bridge_witness :
    allDomains.length = 16 ∧
      domainFamily PowerDomain.observational =
        DomainFamily.informationalEpistemic ∧
      PowerDomain.observational ∈ allDomains ∧
      ObservesEvent [canonicalObservation] registry herdEvent :=
  ⟨power_taxonomy_capstone1968_PARTIAL.1, rfl, by decide,
    observationalPower1977_PARTIAL.1⟩

/-- Bridge NEGATIVE (Test B, dropped hypothesis: observation
infrastructure). Same model: with no observations the registry
does not observe, the event still exists, and the taxonomy
family assignment is unchanged -- domain classification does
not supply observation. -/
theorem taxonomy1968_observational_bridge_NEGATIVE :
    ¬ ObservesEvent [] registry herdEvent ∧
      EventExists canonicalWorld herdEvent ∧
      domainFamily PowerDomain.observational ≠
        DomainFamily.materialEconomic :=
  ⟨no_observation_infrastructure_NEGATIVE.1,
    no_observation_infrastructure_NEGATIVE.2.1, by decide⟩

/-- Bridge hollow audit (Test D): observation is not the
domain label; the same observational domain assignment holds
while coverage flips between registry and bank. -/
theorem taxonomy1968_observational_bridge_hollow :
    observationCoverage [canonicalObservation] registry = 1 ∧
      observationCoverage [canonicalObservation] bank = 0 ∧
      domainFamily PowerDomain.observational =
        DomainFamily.informationalEpistemic :=
  ⟨observationalPower1977_PARTIAL.2.2.1,
    observationalPower1977_PARTIAL.2.2.2.1, rfl⟩

end EpistemicPower

#print axioms EpistemicPower.taxonomy1968_observational_bridge_witness
#print axioms EpistemicPower.taxonomy1968_observational_bridge_NEGATIVE
#print axioms EpistemicPower.taxonomy1968_observational_bridge_hollow
#print axioms EpistemicPower.observationalPower1977_PARTIAL
#print axioms EpistemicPower.witness_1977
#print axioms EpistemicPower.no_observation_infrastructure_NEGATIVE
#print axioms EpistemicPower.observation_not_existence_hollow
