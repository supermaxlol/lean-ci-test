/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Shehzad Ahmed
-/

/-!
# Institutional access control: shared common types (Phase A, Stages 1813-1820)

Shared interface for the Phase A rebuild under the recovered governing plan
(Stages 1813-1880, Part II): one common institutional path
event -> observation -> record -> evidence -> admissibility -> recognition
-> rights -> authorization -> action -> settlement, with the stages not
collapsed. This module defines only the core entity types named in the plan
(`Actor`, `Institution`, `Asset`, `Event`, `Claim`, `EvidenceId`,
`RuleVersion`, `GateId`, `Action`, `AppealId`, `Time`) and the single
canonical path objects every Phase A stage reuses, so no stage builds an
unrelated economy. Stage-specific objects (physical conditions, records,
evidence records, rulebooks, state machines, gate decisions, correctness
predicates) are defined in their own stages 1813-1819 and composed in 1820.

**Status: PARTIAL.** These are stipulative model types. No real institution,
jurisdiction or adopting authority is represented, and no material,
epistemic or normative validity is claimed for the canonical objects.
Counts 0 closed-conditional / 2 NEGATIVE-bounded / 10 PARTIAL unchanged.
-/

namespace InstitutionalAccessControl

/-- Discrete decision period. -/
abbrev Time := Nat

/-- Household, firm, public body or other participant. -/
structure Actor where
  id : Nat
  deriving DecidableEq, Repr

/-- Organization operating an institutional function. -/
structure Institution where
  id : Nat
  deriving DecidableEq, Repr

/-- Physical or financial asset. -/
structure Asset where
  id : Nat
  deriving DecidableEq, Repr

/-- Kind of economically relevant occurrence. -/
inductive EventKind where
  | ownershipAcquired
  | production
  | transfer
  | loss
  deriving DecidableEq, Repr

/-- An economically relevant occurrence, as an object distinct from any
observation, record or recognition of it (Stage 1813). -/
structure Event where
  id : Nat
  asset : Asset
  actor : Actor
  time : Time
  kind : EventKind
  deriving DecidableEq, Repr

/-- Kind of proposed or recognized right. -/
inductive ClaimKind where
  | ownership
  | use
  | transfer
  | financing
  deriving DecidableEq, Repr

/-- A proposed or recognized right or obligation. A claim object existing
does not mean it is recognized (Stage 1817), and a recognized claim does
not mean financing is authorized (Stage 1817 headline). -/
structure Claim where
  id : Nat
  claimant : Actor
  asset : Asset
  event : Event
  quantity : Nat
  kind : ClaimKind
  deriving DecidableEq, Repr

/-- Identifier for a piece of evidence. -/
structure EvidenceId where
  id : Nat
  deriving DecidableEq, Repr

/-- Version of the governing rules. Admissibility is relative to a rule
version (Stage 1815), never absolute. -/
structure RuleVersion where
  version : Nat
  deriving DecidableEq, Repr

/-- Identifier for an access gate. -/
structure GateId where
  id : Nat
  deriving DecidableEq, Repr

/-- Activity for which authorization is requested. Ownership recognition
and financing authorization are different actions and different decisions. -/
inductive Action where
  | ownershipRecognition
  | financing
  | transferRegistration
  | marketAdmission
  deriving DecidableEq, Repr

/-- Identifier for an appeal process (Phase D; present here only so gate
decision traces in Stage 1818 can carry an appeal route). -/
structure AppealId where
  id : Nat
  deriving DecidableEq, Repr

/-! ## The single canonical path

Every Phase A stage uses these same objects: one farmer, one registry,
one bank, one independent verifier, one herd asset, one ownership event
and one ownership claim over twelve head. Variants in later stages change
one named field at a time (evidence expiry, record error, claim quantity),
so positive and negative cases stay on the same path. -/

/-- Canonical claimant. -/
def farmer : Actor := ⟨1⟩

/-- Canonical recording / recognition institution. -/
def registry : Institution := ⟨1⟩

/-- Canonical financing institution, distinct from the registry. -/
def bank : Institution := ⟨2⟩

/-- Canonical verifying institution, distinct from registry and bank. -/
def verifierInst : Institution := ⟨3⟩

/-- Canonical asset: a herd. -/
def herd : Asset := ⟨1⟩

/-- Canonical event: the farmer acquired ownership of the herd at time 3. -/
def herdEvent : Event := ⟨10, herd, farmer, 3, EventKind.ownershipAcquired⟩

/-- Canonical claim: ownership of twelve head, grounded in `herdEvent`. -/
def herdClaim : Claim := ⟨20, farmer, herd, herdEvent, 12, ClaimKind.ownership⟩

/-- Canonical governing rule version. -/
def ruleV1 : RuleVersion := ⟨1⟩

/-- A second, stricter rule version used for rule-dependence exhibits. -/
def ruleV2 : RuleVersion := ⟨2⟩

/-- Canonical recognition gate. -/
def recognitionGate : GateId := ⟨1⟩

/-- The registry, bank and verifier are pairwise distinct institutions:
separation on the canonical path is by distinct identity, not assumed
independence of control (that is Phase E). -/
theorem canonical_institutions_distinct :
    registry ≠ bank ∧ registry ≠ verifierInst ∧ bank ≠ verifierInst := by
  refine ⟨?_, ?_, ?_⟩ <;> decide

/-- The canonical claim is grounded in the canonical event, asset and
claimant: the common path is one path, not per-stage copies. -/
theorem canonical_claim_grounded :
    herdClaim.event = herdEvent ∧ herdClaim.asset = herd ∧
      herdClaim.claimant = farmer ∧ herdEvent.asset = herd ∧
      herdEvent.actor = farmer := ⟨rfl, rfl, rfl, rfl, rfl⟩

end InstitutionalAccessControl

#print axioms InstitutionalAccessControl.canonical_institutions_distinct
#print axioms InstitutionalAccessControl.canonical_claim_grounded
