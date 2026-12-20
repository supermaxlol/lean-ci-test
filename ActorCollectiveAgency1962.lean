/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Shehzad Ahmed
-/
import PowerObjectOntology1961

/-!
# Actor and collective agency (Stage 1962, Wave I)

Plan: represent individuals, organisations, coalitions and
institutions as distinct agents. An agent carries a kind; a
coalition agent is not its members, an institution agent is not
an individual with the same numeric id, and collective agency
(power with, Stage 1967) attaches to the coalition agent, not
automatically to each member.

Overlap audit (exact): bridges Stage 1813-1820 `Actor` and
`Institution` by embedding, never redefining them; composes
Stage 1961 `objectKind`/`farmerObj` and
`canonical_institutions_distinct`. No earlier module defines a
coalition/organisation agent kind (1845 matrices assign powers
to institutions only), so `Agent`/`AgentKind` are new and are
not a second identity system: ids are inherited from the
embedded canonical objects.

**Status: PARTIAL.** Kind separation proved in-model; how real
collectives form, decide and bind members is OPEN. Counts
0/2/10 unchanged. Merged to main; not a tagged release.
-/

namespace PowerArchitecture

open InstitutionalAccessControl

/-- Kind of agent (plan Stage 1962 list). -/
inductive AgentKind where
  | individual
  | organisation
  | coalition
  | institutionAgent
  deriving DecidableEq, Repr

/-- An agent: inherited numeric id plus kind. Members are carried
only by coalition agents, as a list of canonical `Actor`s. -/
structure Agent where
  id : Nat
  kind : AgentKind
  members : List Actor
  deriving DecidableEq, Repr

/-- Bridge: a canonical actor as an individual agent. -/
def agentOfActor (a : Actor) : Agent :=
  ⟨a.id, AgentKind.individual, []⟩

/-- Bridge: a canonical institution as an institution agent. -/
def agentOfInstitution (i : Institution) : Agent :=
  ⟨i.id, AgentKind.institutionAgent, []⟩

/-- A coalition agent over canonical actors. -/
def coalitionAgent (id : Nat) (members : List Actor) : Agent :=
  ⟨id, AgentKind.coalition, members⟩

/-- Canonical agents on the common path: the farmer, the bank,
and a two-member producers' coalition containing the farmer. -/
def farmerAgent : Agent := agentOfActor farmer
def bankAgent : Agent := agentOfInstitution bank
def coopAgent : Agent := coalitionAgent 50 [farmer, ⟨2⟩]

/-- Headline (PARTIAL as a stage): the three canonical agents
have distinct kinds, the coalition's members are the canonical
actors, the coalition agent is neither member as an individual
agent, and the embedded institutions stay distinct
(Stage 1813-1820 composition). -/
theorem actor_collective_agency1962_PARTIAL :
    farmerAgent.kind = AgentKind.individual ∧
      bankAgent.kind = AgentKind.institutionAgent ∧
      coopAgent.kind = AgentKind.coalition ∧
      coopAgent.members = [farmer, ⟨2⟩] ∧
      coopAgent ≠ farmerAgent ∧
      agentOfInstitution registry ≠ agentOfInstitution bank ∧
      objectKind farmerObj = PowerObjectKind.actorKind ∧
      registry ≠ bank := by
  refine ⟨rfl, rfl, rfl, rfl, by decide, ?_,
    power_object_ontology1961_PARTIAL.1,
    canonical_institutions_distinct.1⟩
  intro h
  have hid : registry.id = bank.id := congrArg Agent.id h
  exact (by decide : registry.id ≠ bank.id) hid

/-- Witness (Test A): applies the headline; an organisation agent
is a fourth distinct kind on the same path. -/
theorem witness_1962 :
    (⟨60, AgentKind.organisation, []⟩ : Agent).kind =
        AgentKind.organisation ∧
      coopAgent ≠ bankAgent ∧
      farmer ∈ coopAgent.members ∧
      coopAgent.kind = AgentKind.coalition :=
  ⟨rfl, by decide, by decide,
    actor_collective_agency1962_PARTIAL.2.2.1⟩

/-- NEGATIVE (Test B, dropped leg: kind). Same model, same id:
dropping the kind leg would identify a singleton coalition with
its sole member as an individual; with kind retained they are
different agents, and membership does not make the member the
coalition. -/
theorem kind_drop_NEGATIVE :
    coalitionAgent 1 [farmer] ≠ agentOfActor farmer ∧
      (coalitionAgent 1 [farmer]).id = (agentOfActor farmer).id ∧
      farmer ∈ (coalitionAgent 1 [farmer]).members := by
  exact ⟨by decide, rfl, by decide⟩

/-- Hollow audit (Test D): agent identity is computed from id,
kind and members; changing any one changes the agent. -/
theorem agent_not_supplied_hollow :
    coopAgent ≠ coalitionAgent 50 [farmer] ∧
      coopAgent ≠ ⟨50, AgentKind.organisation, [farmer, ⟨2⟩]⟩ ∧
      coopAgent ≠ coalitionAgent 51 [farmer, ⟨2⟩] := by
  exact ⟨by decide, by decide, by decide⟩

#print axioms PowerArchitecture.actor_collective_agency1962_PARTIAL
#print axioms PowerArchitecture.kind_drop_NEGATIVE
#print axioms PowerArchitecture.witness_1962

end PowerArchitecture
