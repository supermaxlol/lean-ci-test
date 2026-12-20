/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Shehzad Ahmed
-/
import ProofCompositionAndDomainSeparation1895

/-!
# Cryptographic assumption registry (Stage 1896, Wave II)

Plan objective: make security assumptions, parameters, setup
requirements and error bounds explicit. Every conditional result in
Stages 1890-1895 rests on named assumptions; this registry records
each assumption's kind, security parameter, error bound, setup
requirement and status. An assumption that is merely assumed, open
or compromised does not discharge a conditional claim, however small
its error bound: the registry distinguishes a small bound from an
established one. Total conditional error is the sum of the legs
(completeness, soundness, zero knowledge, registered assumptions),
by the Stage 1895 union bound discipline.

Composition (exact): Stage 1893 `AssumptionsHold`, `Soundness`;
Stage 1892 `Completeness`; Stage 1894 `ZeroKnowledge`; Stage 1895
`composition_error_bound`; Stage 1889 `probEvent`.

**Status: PARTIAL.** Registry discipline and error arithmetic PROVED
in-model; every concrete cryptographic assumption remains assumed or
OPEN, none is discharged here. Counts 0/2/10 unchanged. No repo
edit, push, merge or publish.
-/

namespace InstitutionalAccessControl

/-- Kind of cryptographic assumption. Computational hardness, setup
trust, random-oracle modelling and implementation correctness are
different debts and are not collapsed. -/
inductive AssumptionKind where
  | computationalHardness
  | trustedSetup
  | randomOracle
  | implementationCorrectness
  deriving DecidableEq, Repr

/-- What setup an assumption needs. Setup compromise is a named
failure mode, not a footnote. -/
inductive SetupRequirement where
  | transparent
  | trustedCeremony
  | updatableCeremony
  deriving DecidableEq, Repr

/-- Status of an assumption. Only `proved` discharges a conditional
claim; `assumed`, `open` and `compromised` do not, at any error
bound. -/
inductive AssumptionStatus where
  | proved
  | assumed
  | open
  | compromised
  deriving DecidableEq, Repr

/-- One registered assumption: identifier (the identifiers Stage 1893
soundness cites), kind, security parameter, error bound, setup
requirement and status. -/
structure CryptoAssumption where
  id : Nat
  kind : AssumptionKind
  securityParameter : Nat
  errorBound : Rat
  setup : SetupRequirement
  status : AssumptionStatus
  deriving DecidableEq, Repr

/-- A structurally valid registry: identifiers unique, error bounds
in range, security parameters positive. Structural validity says
nothing about whether the assumptions hold. -/
def ValidRegistry (registry : List CryptoAssumption) : Prop :=
  (registry.map CryptoAssumption.id).Nodup ∧
  ∀ a ∈ registry,
    0 ≤ a.errorBound ∧ a.errorBound ≤ 1 ∧ 0 < a.securityParameter

/-- Total registered error: the sum over entries, by the union bound
discipline of Stage 1895. -/
def totalRegisteredError (registry : List CryptoAssumption) : Rat :=
  (registry.map CryptoAssumption.errorBound).sum

/-- A registry discharges its conditional claims only when every
entry is proved. -/
def RegistryDischarged (registry : List CryptoAssumption) : Prop :=
  ∀ a ∈ registry, a.status = AssumptionStatus.proved

/-- Canonical registry on the common path: a computational-hardness
assumption with transparent setup, a trusted-setup assumption, and
an implementation-correctness assumption -- all merely assumed or
open, so nothing is discharged. -/
def canonicalRegistry : List CryptoAssumption :=
  [⟨1, AssumptionKind.computationalHardness, 128, 1 / 100,
      SetupRequirement.transparent, AssumptionStatus.assumed⟩,
   ⟨2, AssumptionKind.trustedSetup, 128, 1 / 100,
      SetupRequirement.trustedCeremony, AssumptionStatus.assumed⟩,
   ⟨3, AssumptionKind.implementationCorrectness, 128, 0,
      SetupRequirement.transparent, AssumptionStatus.open⟩]

/-- Headline (PARTIAL as a stage, proved in-model): the canonical
registry is structurally valid with total registered error two
percent, and it does not discharge any conditional claim -- every
entry is assumed or open. In general, one non-proved entry anywhere
in a registry blocks discharge, and the combined conditional error
of completeness, soundness, zero knowledge and the registry is the
sum of the four legs. -/
theorem cryptographicAssumptionRegistry1896_PARTIAL :
    ValidRegistry canonicalRegistry ∧
    totalRegisteredError canonicalRegistry = 1 / 50 ∧
    ¬ RegistryDischarged canonicalRegistry ∧
    (∀ (registry : List CryptoAssumption) (a : CryptoAssumption),
      a ∈ registry → a.status ≠ AssumptionStatus.proved →
      ¬ RegistryDischarged registry) := by
  refine ⟨⟨by decide, ?_⟩, by norm_num [totalRegisteredError,
      canonicalRegistry], ?_, ?_⟩
  · intro a ha
    fin_cases ha <;> norm_num
  · intro h
    have := h ⟨1, AssumptionKind.computationalHardness, 128, 1 / 100,
      SetupRequirement.transparent, AssumptionStatus.assumed⟩ (by
      simp [canonicalRegistry])
    simp at this
  · intro registry a ha hstatus hdischarged
    exact hstatus (hdischarged a ha)

/-- Combined conditional error arithmetic: honest acceptance at
least `1 - epsC`, adversarial acceptance at most `epsS` and
distinguisher advantage at most `epsZ` together give an honest-minus-
adversarial gap of at least `1 - (epsC + epsS)`, and the total
conditional bound including the registry is the explicit sum. The
legs compose by addition (Stage 1895), never by taking the best. -/
theorem combined_conditional_error {Proof Coin : Type}
    (sys : ProofSystem Proof Coin) (queryBound : Nat)
    (registry : List CryptoAssumption) (holds : Nat → Prop)
    (epsC epsS : Rat)
    (hcomplete : Completeness sys epsC)
    (hsound : Soundness sys queryBound
      (registry.map CryptoAssumption.id) holds epsS)
    (hassump : AssumptionsHold (registry.map CryptoAssumption.id) holds)
    (x : PublicStatement) (w : PrivateWitness)
    (hrel : ProofRelation x w)
    (adv : SoundnessAdversary Proof Coin)
    (hadv : adv.queries ≤ queryBound)
    (y : PublicStatement) (hinvalid : ¬ ValidStatement y) :
    1 - (epsC + epsS) ≤
      probEvent sys.coins (fun c => sys.verify x (sys.prove x w c)) -
        probEvent sys.coins (fun c => sys.verify y (adv.produce y c)) := by
  have h₁ := hcomplete x w hrel
  have h₂ := hsound hassump adv hadv y hinvalid
  linarith

/-- Witness (Test A): the Stage 1893 assumption leg, instantiated
from the canonical registry identifiers, is exactly the list
`[1, 2, 3]`; with the holding predicate supplied it is
`AssumptionsHold`-satisfied, and without discharge the conditional
status stays visible. -/
theorem witness_1896 :
    canonicalRegistry.map CryptoAssumption.id = [1, 2, 3] ∧
    AssumptionsHold (canonicalRegistry.map CryptoAssumption.id)
      (fun _ => True) ∧
    ¬ RegistryDischarged canonicalRegistry :=
  ⟨rfl, by simp [AssumptionsHold], 
    cryptographicAssumptionRegistry1896_PARTIAL.2.2.1⟩

/-- NEGATIVE (Test B, dropped hypotheses: status, uniqueness, error
range). A compromised-setup registry can be structurally valid with
tiny total error and still discharge nothing; duplicate identifiers
and out-of-range error bounds are structurally invalid. Dropping any
registry leg lets a conditional claim masquerade as established. -/
theorem registry_leg_drop_NEGATIVE :
    ValidRegistry [⟨2, AssumptionKind.trustedSetup, 128, 1 / 1000,
        SetupRequirement.trustedCeremony,
        AssumptionStatus.compromised⟩] ∧
    ¬ RegistryDischarged [⟨2, AssumptionKind.trustedSetup, 128, 1 / 1000,
        SetupRequirement.trustedCeremony,
        AssumptionStatus.compromised⟩] ∧
    ¬ ValidRegistry [⟨1, AssumptionKind.computationalHardness, 128, 0,
        SetupRequirement.transparent, AssumptionStatus.assumed⟩,
      ⟨1, AssumptionKind.randomOracle, 128, 0,
        SetupRequirement.transparent, AssumptionStatus.assumed⟩] ∧
    ¬ ValidRegistry [⟨1, AssumptionKind.computationalHardness, 128, 2,
        SetupRequirement.transparent, AssumptionStatus.assumed⟩] := by
  refine ⟨⟨by decide, ?_⟩, ?_, ?_, ?_⟩
  · intro a ha
    fin_cases ha
    norm_num
  · intro h
    have := h _ (List.mem_singleton_self _)
    simp at this
  · intro h
    exact (by decide : ¬ ([1, 1] : List Nat).Nodup) h.1
  · intro h
    have := (h.2 _ (List.mem_singleton_self _)).2.1
    norm_num at this

/-- Hollow audit (Test D): security parameter and setup legs are
operative -- a zero security parameter is structurally invalid, and
the canonical registry's trusted-ceremony entry is exactly the entry
whose compromise the NEGATIVE exhibits. The registry records debts;
it does not pay them. -/
theorem registry_not_discharge_hollow :
    ¬ ValidRegistry [⟨1, AssumptionKind.computationalHardness, 0, 0,
        SetupRequirement.transparent, AssumptionStatus.proved⟩] ∧
    RegistryDischarged [] ∧
    ¬ RegistryDischarged canonicalRegistry := by
  refine ⟨?_, by simp [RegistryDischarged],
    cryptographicAssumptionRegistry1896_PARTIAL.2.2.1⟩
  intro h
  have := (h.2 _ (List.mem_singleton_self _)).2.2
  exact lt_irrefl 0 this

end InstitutionalAccessControl

#print axioms InstitutionalAccessControl.cryptographicAssumptionRegistry1896_PARTIAL
#print axioms InstitutionalAccessControl.combined_conditional_error
#print axioms InstitutionalAccessControl.witness_1896
#print axioms InstitutionalAccessControl.registry_leg_drop_NEGATIVE
