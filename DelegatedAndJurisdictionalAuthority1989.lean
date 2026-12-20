/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Shehzad Ahmed
-/
import OrganisationalCoordinationPower1988

/-!
# Delegated and jurisdictional authority (Stage 1989, Wave IV)

Plan: allocation of decision-making authority across institutions.
A delegation is valid here when the delegator actually holds the
delegated power in the Stage 1845 matrix, delegator and delegate
differ, and the delegated power is compatible (Stage 1846
`Incompatible`) with every power the delegate already holds -- so
delegation cannot manufacture an unchecked combination. The
delegate's jurisdiction is exactly the delegated power: the bank,
delegated observation by the registry, gains no recognition or
amendment jurisdiction, and observation is not in its matrix
holdings. Bridge, not duplicate: superseded delegation-chain
drafts were dropped at Stage 1846; this is the plan's Wave IV
slot, stated over the matrix rather than a second grant system.

Overlap audit (exact): Stage 1845 `Controls`, `canonicalMatrix`;
Stage 1846 `Incompatible`, `canonical_separation`. Part VII
negative: delegated authority does not expand beyond its scope,
and a delegator cannot delegate what it does not hold.

**Status: PARTIAL (conditional).** Valid bounded delegation
proved in-model; chains, revocation timing, sub-delegation and
real jurisdictional law are OPEN. Counts 0/2/10 unchanged. No
repo edit, push, merge, CI or publish.
-/

namespace InstitutionalPower

open InstitutionalAccessControl

/-- A delegation of one power from delegator to delegate. -/
structure Delegation where
  delegator : Institution
  delegate : Institution
  power : Power
  deriving DecidableEq, Repr

/-- Valid delegation: delegator holds the power, the parties
differ, and the power is compatible with all the delegate's
existing holdings. -/
def ValidDelegation (m : AuthorityMatrix) (d : Delegation) :
    Prop :=
  Controls m d.delegator d.power ∧
    d.delegator ≠ d.delegate ∧
    ¬ ∃ q : Power, Controls m d.delegate q ∧
        Incompatible d.power q

/-- Jurisdiction under a delegation: exactly the delegated power,
for exactly the delegate, under a valid delegation. -/
def DelegatedJurisdiction (m : AuthorityMatrix) (d : Delegation)
    (i : Institution) (p : Power) : Prop :=
  ValidDelegation m d ∧ d.delegate = i ∧ d.power = p

/-- Canonical delegation: the registry delegates observation to
the bank, whose authorization/enforcement holdings are compatible
with observation. -/
def canonicalDelegation : Delegation :=
  ⟨registry, bank, Power.observation⟩

/-- Headline (PARTIAL as a stage, proved in-model): the canonical
delegation is valid, the bank's jurisdiction under it is
observation only -- not recognition, not amendment -- and
observation is not among the bank's own matrix holdings. -/
theorem delegatedAndJurisdictionalAuthority1989_PARTIAL :
    DelegatedJurisdiction canonicalMatrix canonicalDelegation
        bank Power.observation ∧
      ¬ DelegatedJurisdiction canonicalMatrix canonicalDelegation
          bank Power.recognition ∧
      ¬ DelegatedJurisdiction canonicalMatrix canonicalDelegation
          bank Power.amendment ∧
      ¬ Controls canonicalMatrix bank Power.observation := by
  have hvalid : ValidDelegation canonicalMatrix
      canonicalDelegation := by
    refine ⟨by decide, by decide, ?_⟩
    rintro ⟨q, hq, hi⟩
    simp [Controls, canonicalMatrix, Prod.ext_iff] at hq
    rcases hq with ⟨h1, rfl⟩ | ⟨h1, rfl⟩ | ⟨h1, rfl⟩ |
        ⟨h1, rfl⟩ | ⟨h1, rfl⟩ | ⟨h1, rfl⟩ | ⟨h1, rfl⟩ |
        ⟨h1, rfl⟩ | ⟨h1, rfl⟩ <;>
      first
        | exact absurd h1 (by decide)
        | exact absurd hi (by decide)
  exact ⟨⟨hvalid, rfl, rfl⟩,
    fun h => absurd h.2.2 (by decide),
    fun h => absurd h.2.2 (by decide), by decide⟩

/-- Witness (Test A): delegated observation beside the parties' own
holdings -- registry recognition and bank authorization unchanged. -/
theorem witness_1989 :
    DelegatedJurisdiction canonicalMatrix canonicalDelegation
        bank Power.observation ∧
      Controls canonicalMatrix registry Power.recognition ∧
      Controls canonicalMatrix bank Power.authorization ∧
      NominallySeparatedMatrix canonicalMatrix :=
  ⟨delegatedAndJurisdictionalAuthority1989_PARTIAL.1, by decide,
    by decide, canonical_separation.1⟩

/-- NEGATIVE (Test B, dropped hypotheses named): a delegator
without the power cannot delegate it (bank delegating
recognition); delegation into an incompatible combination fails
(observation to the verifier, who verifies); self-delegation
fails. Each bound is load-bearing. -/
theorem delegation_leg_drop_NEGATIVE :
    ¬ ValidDelegation canonicalMatrix
        ⟨bank, registry, Power.recognition⟩ ∧
      ¬ ValidDelegation canonicalMatrix
          ⟨registry, verifierInst, Power.observation⟩ ∧
      ¬ ValidDelegation canonicalMatrix
          ⟨registry, registry, Power.observation⟩ := by
  refine ⟨?_, ?_, ?_⟩
  · intro h
    exact (by decide : ¬ Controls canonicalMatrix bank
      Power.recognition) h.1
  · intro h
    exact h.2.2 ⟨Power.verification, by decide, by decide⟩
  · intro h
    exact h.2.1 rfl

/-- Hollow audit (Test D): validity is not a field of the delegate
or power. The same delegate receiving the same power is validly
delegated by the registry and invalidly by the bank, who does
not hold observation to delegate. -/
theorem delegation_not_supplied_hollow :
    ValidDelegation canonicalMatrix canonicalDelegation ∧
      ¬ ValidDelegation canonicalMatrix
          ⟨bank, bank, Power.observation⟩ ∧
      canonicalDelegation.delegate = bank ∧
      canonicalDelegation.power = Power.observation :=
  ⟨delegatedAndJurisdictionalAuthority1989_PARTIAL.1.1,
    fun h => (by decide : ¬ Controls canonicalMatrix bank
      Power.observation) h.1, rfl, rfl⟩

end InstitutionalPower

#print axioms InstitutionalPower.delegatedAndJurisdictionalAuthority1989_PARTIAL
#print axioms InstitutionalPower.witness_1989
#print axioms InstitutionalPower.delegation_leg_drop_NEGATIVE
#print axioms InstitutionalPower.delegation_not_supplied_hollow
