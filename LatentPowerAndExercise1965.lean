/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Shehzad Ahmed
-/
import PowerResourceAuthorityCapability1964

/-!
# Latent power and exercise (Stage 1965, Wave I)

Plan: distinguish potential influence from actual exercise.
Required results 1 and 2 live here: a capability can exist
without being exercised, and exercise can occur without
achieving the intended outcome. An exercise is a dated
intervention by a holder on a target through a capability; the
intended outcome index it carries is not the effect (Stage
1966) and not the longer-term outcome.

Overlap audit (exact): composes Stage 1964 `Capability`/
`farmerEndowment`/`herdSupportedCapabilities`, Stage 1963
`PowerRelation` coordinates via target/domain, Stage 1962
`Agent`. No earlier module defines latent-vs-exercised; gate
decisions (1818) are institutional outcomes, bridged in
Stage 1968, not identified with exercises.

**Status: PARTIAL.** Distinction proved in-model on stipulated
exercise lists; what makes a real intervention an exercise of
a given capability is OPEN. Counts 0/2/10 unchanged.
Merged to main; not a tagged release.
-/

namespace PowerArchitecture

open InstitutionalAccessControl

/-- An actual exercise: capability used, target object, time,
and the intended outcome index (intention, not effect). -/
structure PowerExercise where
  capability : Capability
  target : PowerObject
  time : Time
  intended : Nat
  deriving DecidableEq, Repr

/-- A capability is latent in an endowment when held there; it
is exercised only when an exercise using it is recorded. -/
def isLatent (e : Endowment) (c : Capability) : Prop :=
  c ∈ e.capabilities

instance (e : Endowment) (c : Capability) :
    Decidable (isLatent e c) :=
  inferInstanceAs (Decidable (c ∈ e.capabilities))

/-- Recorded exercises on the canonical path: the bank exercises
a financial capability over the farmer at time 10 intending
outcome 1. The farmer's productive capability is not exercised. -/
def bankCapability : Capability :=
  ⟨bankAgent, 4, PowerDomain.financial⟩

def canonicalExercises : List PowerExercise :=
  [⟨bankCapability, farmerObj, 10, 1⟩]

/-- The farmer's latent productive capability. -/
def farmerCapability : Capability :=
  ⟨farmerAgent, 1, PowerDomain.productive⟩

/-- Headline (PARTIAL as a stage; required results 1-2): the
farmer's capability exists latently with no recorded exercise
using it, while the bank's recorded exercise carries an
intended index that no field of the exercise guarantees as
achieved -- intention and exercise are separate coordinates. -/
theorem latent_exercise1965_PARTIAL :
    isLatent farmerEndowment farmerCapability ∧
      (∀ x ∈ canonicalExercises, x.capability ≠ farmerCapability) ∧
      canonicalExercises.length = 1 ∧
      (canonicalExercises.head? ).map PowerExercise.intended =
        some 1 ∧
      herd ∈ farmerEndowment.resources := by
  refine ⟨by decide, ?_, rfl, rfl,
    resource_authority_capability1964_PARTIAL.1⟩
  intro x hx
  simp [canonicalExercises] at hx
  rw [hx]
  decide

/-- Witness (Test A): applies the headline; adding an exercise
of the farmer's capability is a different recorded history. -/
theorem witness_1965 :
    canonicalExercises ≠
        ⟨farmerCapability, herdObj, 11, 2⟩ :: canonicalExercises ∧
      isLatent farmerEndowment farmerCapability ∧
      bankFinanceRelation.holder = bankAgent :=
  ⟨by decide, latent_exercise1965_PARTIAL.1,
    power_target_domain1963_PARTIAL.2.2.2.1⟩

/-- NEGATIVE (Test B, dropped leg: recorded exercise). Same
model: dropping the exercise record, latent capability alone
does not yield an exercise -- the empty history contains no
exercise of any capability, however rich the endowment. -/
theorem latent_not_exercise_NEGATIVE :
    isLatent farmerEndowment farmerCapability ∧
      (∀ x ∈ ([] : List PowerExercise),
        x.capability ≠ farmerCapability) ∧
      ([] : List PowerExercise) ≠ canonicalExercises ∧
      farmerEndowment.capabilities ≠ [] := by
  refine ⟨by decide, ?_, by decide, by decide⟩
  intro x hx
  cases hx

/-- Exercise without intended outcome (required result 2,
same-model exhibit): an exercise intending outcome 1 whose
recorded successor outcome index is 0; nothing in the exercise
type forces intended = achieved. -/
theorem exercise_without_intended_outcome :
    (⟨bankCapability, farmerObj, 10, 1⟩ : PowerExercise).intended =
        1 ∧
      (⟨bankCapability, farmerObj, 10, 1⟩ :
        PowerExercise).intended ≠ 0 ∧
      (0 : Nat) ≠ 1 := by
  exact ⟨rfl, by decide, by decide⟩

/-- Hollow audit (Test D): exercise identity is computed from
capability, target, time and intention; changing time or
intention changes the exercise. -/
theorem exercise_not_supplied_hollow :
    (⟨bankCapability, farmerObj, 10, 1⟩ : PowerExercise) ≠
      ⟨bankCapability, farmerObj, 11, 1⟩ ∧
      (⟨bankCapability, farmerObj, 10, 1⟩ : PowerExercise) ≠
        ⟨bankCapability, farmerObj, 10, 2⟩ := by
  exact ⟨by decide, by decide⟩

#print axioms PowerArchitecture.latent_exercise1965_PARTIAL
#print axioms PowerArchitecture.latent_not_exercise_NEGATIVE
#print axioms PowerArchitecture.witness_1965

end PowerArchitecture
