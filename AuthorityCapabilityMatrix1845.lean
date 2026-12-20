/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Shehzad Ahmed
-/
import EndToEndAppealWitness1844
import ModularGateComposition1828

/-!
# Authority capability matrix: the nine powers and Controls (Stage 1845)

Plan objective (Phase E): define observation, recording, verification,
recognition, authorization, enforcement, audit, appeal and amendment
powers -- `P = {O, R, V, N, A, E, U, P, M}` -- and the capability
relation `Controls(i, p)`, institution `i` controls function `p`, so
unchecked authority across the whole chain becomes a checkable
property of one matrix over the common path, not a slogan.

Canonical matrix on the one common path: the registry observes,
records and recognizes (Stages 1813-1817); the verifier institution
verifies evidence and hears appeals (Stages 1814, 1839-1844); the
bank authorizes and enforces financing (Stages 1817-1818, 1821); a
distinct auditor audits; a distinct rule authority amends. Every
power is held, no institution holds every power, and the largest
holding is three of nine. Coverage alone is proved not to be
separation: a concentrated matrix also covers every power.

Salvage (audited, 0 keep as-is): the superseded draft's exact
nine-power taxonomy, rebuilt as a multi-holder matrix over Phase A
institutions; its single-grant `Grant`/`Authorised` objects are
dropped as duplicates of a one-row matrix.

Composition (exact): Stage 1844 `witness_1844`, Stage 1828
`modular_composition_canonical`, Phase A `canonical_institutions_distinct`.

**Status: PARTIAL.** Matrix and coverage proved in-model; the
assignment is stipulated, not derived from appointment, ownership or
law, and nominal holding is not yet effective control (Stages
1846/1851). Counts 0 closed-conditional / 2 NEGATIVE-bounded /
10 PARTIAL unchanged.
-/

namespace InstitutionalAccessControl

/-- The nine institutional powers of the plan, in pipeline order:
observation, recording, verification, recognition, authorization,
enforcement, audit, appeal, amendment. -/
inductive Power where
  | observation
  | recording
  | verification
  | recognition
  | authorization
  | enforcement
  | audit
  | appeal
  | amendment
  deriving DecidableEq, Repr

/-- All nine powers, each exactly once. -/
def allPowers : List Power :=
  [Power.observation, Power.recording, Power.verification,
    Power.recognition, Power.authorization, Power.enforcement,
    Power.audit, Power.appeal, Power.amendment]

/-- An authority matrix: the list of (institution, power) assignments.
A list, not a hidden predicate, so holdings are countable (Stage
1851) and every claim below is decidable on the canonical matrix. -/
structure AuthorityMatrix where
  assignments : List (Institution × Power)
  deriving DecidableEq, Repr

/-- `Controls(i, p)`: institution `i` controls function `p` in the
matrix. -/
def Controls (m : AuthorityMatrix) (i : Institution) (p : Power) :
    Prop :=
  (i, p) ∈ m.assignments

instance (m : AuthorityMatrix) (i : Institution) (p : Power) :
    Decidable (Controls m i p) :=
  inferInstanceAs (Decidable ((i, p) ∈ m.assignments))

/-- Canonical auditor: distinct from registry, bank and verifier. -/
def auditorInst : Institution := ⟨4⟩

/-- Canonical rule authority: distinct from every operating
institution on the common path. -/
def ruleAuthority : Institution := ⟨5⟩

/-- The five canonical holders, in pipeline order. -/
def canonicalHolders : List Institution :=
  [registry, verifierInst, bank, auditorInst, ruleAuthority]

/-- Canonical authority matrix on the common path. -/
def canonicalMatrix : AuthorityMatrix where
  assignments :=
    [(registry, Power.observation), (registry, Power.recording),
      (registry, Power.recognition),
      (verifierInst, Power.verification), (verifierInst, Power.appeal),
      (bank, Power.authorization), (bank, Power.enforcement),
      (auditorInst, Power.audit), (ruleAuthority, Power.amendment)]

/-- Every power is held by some institution. -/
def CoversAllPowers (m : AuthorityMatrix) : Prop :=
  ∀ p : Power, ∃ i : Institution, Controls m i p

/-- One institution holds every power: unchecked authority across the
entire chain, the configuration Phase E exists to exclude. -/
def HoldsAllPowers (m : AuthorityMatrix) (i : Institution) : Prop :=
  ∀ p : Power, Controls m i p

/-- Assignment belongs to a named holder (named predicate, so counts
below are plain list filters). -/
def assignedTo (i : Institution) (a : Institution × Power) : Bool :=
  decide (a.1 = i)

/-- Powers held by one institution, counted from the assignment list. -/
def holderCount (m : AuthorityMatrix) (i : Institution) : Nat :=
  (m.assignments.filter (assignedTo i)).length

/-- Headline (PARTIAL as a stage, proved in-model): the canonical
matrix covers all nine powers, the five holders are pairwise
distinct, the registry does not verify or amend, the bank does not
recognize or hear appeals, and this is the same registry/verifier/
bank triple whose recognition, financing and appeal legs Stages
1828/1844 composed -- one path, now with its authority made explicit. -/
theorem canonical_matrix_coverage :
    CoversAllPowers canonicalMatrix ∧
      registry ≠ auditorInst ∧ registry ≠ ruleAuthority ∧
      bank ≠ auditorInst ∧ bank ≠ ruleAuthority ∧
      verifierInst ≠ auditorInst ∧ verifierInst ≠ ruleAuthority ∧
      auditorInst ≠ ruleAuthority ∧
      ¬ Controls canonicalMatrix registry Power.verification ∧
      ¬ Controls canonicalMatrix registry Power.amendment ∧
      ¬ Controls canonicalMatrix bank Power.recognition ∧
      ¬ Controls canonicalMatrix bank Power.appeal ∧
      Controls canonicalMatrix verifierInst Power.verification ∧
      Controls canonicalMatrix verifierInst Power.appeal ∧
      (composeDecisions recognitionGateSpec financingGateSpec herdClaim
          canonicalEvidence [] [] 10).1.outcome = GateOutcome.approved ∧
      (composeDecisions recognitionGateSpec financingGateSpec herdClaim
          canonicalEvidence [] [] 10).2.outcome = GateOutcome.conditional ∧
      IndependentOf canonicalGovernance verifierInst registry := by
  refine ⟨?_, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, modular_composition_canonical.1,
    modular_composition_canonical.2.1, witness_1844.2.1⟩
  intro p
  cases p <;> simp [Controls, canonicalMatrix]

/-- No canonical holder holds all nine powers; the largest holding is
the registry's three. Checked holder by holder over the assignment
list, not assumed. -/
theorem canonical_no_unchecked_holder :
    (∀ i ∈ canonicalHolders, ¬ HoldsAllPowers canonicalMatrix i) ∧
      holderCount canonicalMatrix registry = 3 ∧
      holderCount canonicalMatrix verifierInst = 2 ∧
      holderCount canonicalMatrix bank = 2 ∧
      holderCount canonicalMatrix auditorInst = 1 ∧
      holderCount canonicalMatrix ruleAuthority = 1 ∧
      canonicalMatrix.assignments.length = 9 ∧
      allPowers.length = 9 := by
  refine ⟨?_, by decide, by decide, by decide, by decide, by decide,
    rfl, rfl⟩
  intro i hi hall
  simp [canonicalHolders] at hi
  rcases hi with rfl | rfl | rfl | rfl | rfl
  · exact (by decide : ¬ Controls canonicalMatrix registry
      Power.verification) (hall Power.verification)
  · exact (by decide : ¬ Controls canonicalMatrix verifierInst
      Power.recognition) (hall Power.recognition)
  · exact (by decide : ¬ Controls canonicalMatrix bank
      Power.recognition) (hall Power.recognition)
  · exact (by decide : ¬ Controls canonicalMatrix auditorInst
      Power.recognition) (hall Power.recognition)
  · exact (by decide : ¬ Controls canonicalMatrix ruleAuthority
      Power.recognition) (hall Power.recognition)

/-- Witness: each pipeline power sits with the institution the earlier
phases actually used for it -- registry recognition approved the herd
claim, bank authorization stayed conditional without a facility, and
the verifier's appeal route reversed the incorrect denial. -/
theorem witness_1845 :
    Controls canonicalMatrix registry Power.recognition ∧
      Controls canonicalMatrix bank Power.authorization ∧
      Controls canonicalMatrix verifierInst Power.appeal ∧
      Controls canonicalMatrix auditorInst Power.audit ∧
      Controls canonicalMatrix ruleAuthority Power.amendment ∧
      MeaningfulAppeal recognitionGateSpec canonicalGovernance
          canonicalAppeal erroneousEvidence
          (correctEvidence erroneousEvidence 12) verifierInst 20 30 ∧
      ¬ FinancingAuthorized [] herdClaim :=
  ⟨by decide, by decide, by decide, by decide, by decide, witness_1844.1,
    modular_composition_canonical.2.2.2.1⟩

/-- Concentrated matrix: the registry holds all nine powers. -/
def concentratedMatrix : AuthorityMatrix where
  assignments :=
    [(registry, Power.observation), (registry, Power.recording),
      (registry, Power.verification), (registry, Power.recognition),
      (registry, Power.authorization), (registry, Power.enforcement),
      (registry, Power.audit), (registry, Power.appeal),
      (registry, Power.amendment)]

/-- NEGATIVE (dropped hypothesis: distribution). Coverage does not
imply separation: the concentrated matrix covers every power while
one institution holds all nine, so a coverage check alone would pass
exactly the unchecked configuration. An empty matrix fails coverage
outright. Distribution constraints are Stage 1846, not a corollary
of this stage. -/
theorem coverage_not_separation_NEGATIVE :
    CoversAllPowers concentratedMatrix ∧
      HoldsAllPowers concentratedMatrix registry ∧
      holderCount concentratedMatrix registry = 9 ∧
      ¬ CoversAllPowers ⟨[]⟩ := by
  refine ⟨?_, ?_, by decide, ?_⟩
  · intro p
    exact ⟨registry, by cases p <;> decide⟩
  · intro p
    cases p <;> decide
  · intro h
    obtain ⟨i, hi⟩ := h Power.observation
    simp [Controls] at hi

end InstitutionalAccessControl

#print axioms InstitutionalAccessControl.canonical_matrix_coverage
#print axioms InstitutionalAccessControl.canonical_no_unchecked_holder
#print axioms InstitutionalAccessControl.witness_1845
#print axioms InstitutionalAccessControl.coverage_not_separation_NEGATIVE
