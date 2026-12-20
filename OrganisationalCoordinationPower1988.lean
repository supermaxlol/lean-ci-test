/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Shehzad Ahmed
-/
import EnforcementCoercivePower1987

/-!
# Organisational coordination power (Stage 1988, Wave IV)

Plan: ability to organise people and resources for collective
action -- power with, in the plan's modes. Coordination is stated
over the Stage 1845 matrix: a coalition covers a power when some
member holds it, and its coordination capacity is the counted sum
of members' holdings. The canonical five holders jointly cover
all nine powers although no member holds all nine and the largest
holding is three: collective coverage without unchecked individual
control. The concentrated matrix covers the same powers through
one holder; coverage alone does not distinguish coordination from
concentration (Stage 1845 NEGATIVE composed).

Overlap audit (exact): Stage 1845 `canonicalHolders`,
`canonicalMatrix`, `concentratedMatrix`, `holderCount`,
`CoversAllPowers`, `HoldsAllPowers`, `canonical_matrix_coverage`,
`canonical_no_unchecked_holder`, `coverage_not_separation_NEGATIVE`,
`witness_1845`. No second membership or organisation type; a
coalition is a list of the existing institutions. Part V/VII:
same matrix path; a central/coordinating position is not control
of every function it coordinates.

**Status: PARTIAL (conditional).** Coverage/capacity proved
in-model over the stipulated matrix; how coalitions form, decide
internally, or mobilise real resources is OPEN. Counts 0/2/10
unchanged. Merged to main; not a tagged release.
-/

namespace InstitutionalPower

open InstitutionalAccessControl

/-- A coalition covers a power when some member holds it. -/
def CoalitionCovers (m : AuthorityMatrix)
    (members : List Institution) : Prop :=
  ∀ p : Power, ∃ i ∈ members, Controls m i p

/-- Coordination capacity: counted sum of members' holdings. A
count of coordinated functions, not a total-power score. -/
def coordinationCapacity (m : AuthorityMatrix)
    (members : List Institution) : Nat :=
  (members.map (holderCount m)).sum

/-- Headline (PARTIAL as a stage, proved in-model): the canonical
holders jointly cover all nine powers with capacity nine, no
member holds all nine, and the bank alone holds two. -/
theorem organisationalCoordinationPower1988_PARTIAL :
    CoalitionCovers canonicalMatrix canonicalHolders ∧
      coordinationCapacity canonicalMatrix canonicalHolders = 9 ∧
      (∀ i ∈ canonicalHolders,
        ¬ HoldsAllPowers canonicalMatrix i) ∧
      holderCount canonicalMatrix bank = 2 := by
  refine ⟨?_, by decide, canonical_no_unchecked_holder.1,
    canonical_no_unchecked_holder.2.2.2.1⟩
  intro p
  cases p <;> first
    | exact ⟨registry, by decide, by decide⟩
    | exact ⟨verifierInst, by decide, by decide⟩
    | exact ⟨bank, by decide, by decide⟩
    | exact ⟨auditorInst, by decide, by decide⟩
    | exact ⟨ruleAuthority, by decide, by decide⟩

/-- Witness (Test A): joint coverage with the Stage 1845 witness
holdings explicit -- recognition, authorization, appeal, audit
and amendment each sit with a different member. -/
theorem witness_1988 :
    CoalitionCovers canonicalMatrix canonicalHolders ∧
      Controls canonicalMatrix registry Power.recognition ∧
      Controls canonicalMatrix bank Power.authorization ∧
      Controls canonicalMatrix verifierInst Power.appeal ∧
      Controls canonicalMatrix auditorInst Power.audit ∧
      Controls canonicalMatrix ruleAuthority Power.amendment :=
  ⟨organisationalCoordinationPower1988_PARTIAL.1, witness_1845.1,
    witness_1845.2.1, witness_1845.2.2.1, witness_1845.2.2.2.1,
    witness_1845.2.2.2.2.1⟩

/-- NEGATIVE (Test B, dropped hypothesis: the other members). The
bank alone does not cover recognition, its capacity is two, and
the empty coalition covers nothing: coordination power here is
exactly the joint coverage no single member supplies. -/
theorem coordination_leg_drop_NEGATIVE :
    ¬ CoalitionCovers canonicalMatrix [bank] ∧
      coordinationCapacity canonicalMatrix [bank] = 2 ∧
      ¬ CoalitionCovers canonicalMatrix [] := by
  refine ⟨?_, by decide, ?_⟩
  · intro h
    obtain ⟨i, hi, hci⟩ := h Power.recognition
    simp at hi
    rw [hi] at hci
    exact (by decide : ¬ Controls canonicalMatrix bank
      Power.recognition) hci
  · intro h
    obtain ⟨i, hi, -⟩ := h Power.observation
    simp at hi

/-- Hollow audit (Test D): coverage is not supplied by the power
list. The same nine powers are covered jointly by five holders
(capacity nine, none unchecked) and by one concentrated holder
(holding nine): identical coverage, opposite organisation. -/
theorem coordination_not_supplied_hollow :
    CoalitionCovers canonicalMatrix canonicalHolders ∧
      CoversAllPowers concentratedMatrix ∧
      HoldsAllPowers concentratedMatrix registry ∧
      holderCount concentratedMatrix registry = 9 ∧
      (∀ i ∈ canonicalHolders,
        ¬ HoldsAllPowers canonicalMatrix i) :=
  ⟨organisationalCoordinationPower1988_PARTIAL.1,
    coverage_not_separation_NEGATIVE.1,
    coverage_not_separation_NEGATIVE.2.1,
    coverage_not_separation_NEGATIVE.2.2.1,
    canonical_no_unchecked_holder.1⟩

end InstitutionalPower

#print axioms InstitutionalPower.organisationalCoordinationPower1988_PARTIAL
#print axioms InstitutionalPower.witness_1988
#print axioms InstitutionalPower.coordination_leg_drop_NEGATIVE
#print axioms InstitutionalPower.coordination_not_supplied_hollow
