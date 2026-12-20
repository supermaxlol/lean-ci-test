/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Shehzad Ahmed
-/
import PowerEffectCounterfactual1966

/-!
# Power mode semantics (Stage 1967, Wave I)

Plan: formalise power to, power over, power with and power
within (Part I). The modes are analytical distinctions, not
mutually exclusive categories: a workers' cooperative can have
power with its members, power to undertake production, and
power over distribution decisions at once. A mode profile is
therefore a list that may contain several modes; no mode is
defined as another and none implies another.

Overlap audit (exact): composes Stage 1962 `coopAgent`/
`farmerAgent`/`bankAgent`, Stage 1966 `Influences`/
`canonicalInfluence` (power over is exhibited through recorded
influence pairs plus option removal, not a new relation), and
Stage 1965 latent capability for power to. No earlier module
defines the four modes.

**Status: PARTIAL.** Non-exclusivity and non-implication
proved in-model on stipulated profiles; measuring real agency
(power within) is OPEN. Counts 0/2/10 unchanged.
Merged to main; not a tagged release.
-/

namespace PowerArchitecture

open InstitutionalAccessControl

/-- The four modes of Part I. -/
inductive PowerMode where
  | powerTo
  | powerOver
  | powerWith
  | powerWithin
  deriving DecidableEq, Repr

/-- A mode profile: modes present, possibly several. A list,
not a single choice, because modes are non-exclusive. -/
abbrev ModeProfile := List PowerMode

/-- The cooperative's profile: with, to and over at once
(the plan's own example). -/
def coopProfile : ModeProfile :=
  [PowerMode.powerWith, PowerMode.powerTo, PowerMode.powerOver]

/-- A solitary producer's profile: power to and within, no
power over anyone. -/
def solitaryProfile : ModeProfile :=
  [PowerMode.powerTo, PowerMode.powerWithin]

/-- Headline (PARTIAL as a stage): the cooperative profile
contains three modes simultaneously (non-exclusivity), the
solitary profile contains power to and within without power
over, and the bank's power over the farmer is exhibited by
the Stage 1966 influence pair and option removal. -/
theorem power_mode_semantics1967_PARTIAL :
    PowerMode.powerWith ∈ coopProfile ∧
      PowerMode.powerTo ∈ coopProfile ∧
      PowerMode.powerOver ∈ coopProfile ∧
      coopProfile.length = 3 ∧
      PowerMode.powerTo ∈ solitaryProfile ∧
      PowerMode.powerWithin ∈ solitaryProfile ∧
      PowerMode.powerOver ∉ solitaryProfile ∧
      Influences canonicalInfluence bankAgent farmerAgent ∧
      removedOptions baselineState intervenedState = [2] := by
  exact ⟨by decide, by decide, by decide, rfl, by decide,
    by decide, by decide,
    power_effect_counterfactual1966_PARTIAL.2.2.2.1,
    power_effect_counterfactual1966_PARTIAL.1⟩

/-- Witness (Test A): applies the headline to the cooperative
agent of Stage 1962, whose members are the canonical actors. -/
theorem witness_1967 :
    coopAgent.members = [farmer, ⟨2⟩] ∧
      PowerMode.powerWith ∈ coopProfile ∧
      coopAgent.kind = AgentKind.coalition :=
  ⟨rfl, power_mode_semantics1967_PARTIAL.1,
    actor_collective_agency1962_PARTIAL.2.2.1⟩

/-- NEGATIVE (Test B, dropped leg: mode separation). Same
model: power to does not imply power over -- the solitary
profile is the counterexample; and power with does not imply
power within. Dropping the mode distinction would collapse
all four into one undifferentiated "power". -/
theorem mode_implication_NEGATIVE :
    PowerMode.powerTo ∈ solitaryProfile ∧
      PowerMode.powerOver ∉ solitaryProfile ∧
      PowerMode.powerWith ∈ coopProfile ∧
      PowerMode.powerWithin ∉ coopProfile ∧
      PowerMode.powerTo ≠ PowerMode.powerOver := by
  exact ⟨by decide, by decide, by decide, by decide, by decide⟩

/-- Hollow audit (Test D): profile membership is computed from
the list; removing a mode changes the profile and its
membership facts. -/
theorem mode_profile_not_supplied_hollow :
    coopProfile ≠ [PowerMode.powerWith, PowerMode.powerTo] ∧
      PowerMode.powerOver ∈ coopProfile ∧
      PowerMode.powerOver ∉
        [PowerMode.powerWith, PowerMode.powerTo] := by
  exact ⟨by decide, by decide, by decide⟩

#print axioms PowerArchitecture.power_mode_semantics1967_PARTIAL
#print axioms PowerArchitecture.mode_implication_NEGATIVE
#print axioms PowerArchitecture.witness_1967

end PowerArchitecture
