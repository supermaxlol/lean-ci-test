/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Shehzad Ahmed
-/
import ProofRelation1891

/-!
# Proof completeness with explicit error (Stage 1892, Wave II)

Plan objective: honest witnesses for valid statements produce
accepted proofs, subject to the defined completeness error.
Completeness is a property of a named proof system over an explicit
coin list: for every statement/witness pair in the Stage 1891
relation, the counted acceptance probability is at least `1 - eps`.
The toy system whose proof is the witness itself is perfectly
complete; it is also not zero-knowledge (Stage 1894) and is exhibited
only to mark the interface boundary, not as a concrete scheme.

Composition (exact): Stage 1891 `ProofRelation`, `checkRelation_iff`,
`proofRelation1891_PARTIAL`; Stage 1889 `probEvent`,
`exists_of_probEvent_pos`, `probEvent_eq_one_of_all`.

**Status: PARTIAL.** Completeness interface and its consequence
PROVED in-model / PROVED-CONDITIONAL on a system satisfying the
stated bound; a concrete complete-and-private scheme is OPEN.
Counts 0/2/10 unchanged. Merged to main; not a tagged release.
-/

namespace InstitutionalAccessControl

/-- A proof system interface: prover, verifier and the explicit coin
list over which acceptance probabilities are counted. No completeness,
soundness or privacy is built into the interface. -/
structure ProofSystem (Proof Coin : Type) where
  prove : PublicStatement → PrivateWitness → Coin → Proof
  verify : PublicStatement → Proof → Bool
  coins : List Coin
  coins_nonempty : coins ≠ []

/-- Completeness with explicit error `eps`: every honest witness for
a statement in the relation is accepted with counted probability at
least `1 - eps`. -/
def Completeness {Proof Coin : Type} (sys : ProofSystem Proof Coin)
    (eps : Rat) : Prop :=
  ∀ (x : PublicStatement) (w : PrivateWitness),
    ProofRelation x w →
    1 - eps ≤ probEvent sys.coins
      (fun c => sys.verify x (sys.prove x w c))

/-- Headline (PARTIAL as a stage, PROVED-CONDITIONAL): completeness
with error below one has operative content -- for every valid
statement and honest witness there is an explicit coin on which the
verifier accepts. The bound is not a label: at error one or above
the conclusion can fail (NEGATIVE). -/
theorem completeness_exists_accepting {Proof Coin : Type}
    (sys : ProofSystem Proof Coin) (eps : Rat)
    (hcomplete : Completeness sys eps) (heps : eps < 1)
    (x : PublicStatement) (w : PrivateWitness)
    (hrel : ProofRelation x w) :
    ∃ c ∈ sys.coins, sys.verify x (sys.prove x w c) = true := by
  apply exists_of_probEvent_pos
  have h := hcomplete x w hrel
  linarith

/-- Toy system: the proof is the witness itself and verification is
the Stage 1891 decidable relation check. Perfectly complete and
perfectly sound (Stage 1893); wholly non-private (Stage 1894). -/
def witnessRevealingSystem : ProofSystem PrivateWitness Unit where
  prove _ w _ := w
  verify x w := checkRelation x w
  coins := [()]
  coins_nonempty := by decide

theorem witnessRevealing_complete :
    Completeness witnessRevealingSystem 0 := by
  intro x w hrel
  rw [probEvent_eq_one_of_all]
  · norm_num
  · decide
  · intro c _
    exact (checkRelation_iff x w).mpr hrel

/-- Witness (Test A): the canonical honest witness is accepted with
probability one under the toy system, applying the headline
consequence on the common path. -/
theorem witness_1892 :
    probEvent witnessRevealingSystem.coins
        (fun c => witnessRevealingSystem.verify canonicalStatement
          (witnessRevealingSystem.prove canonicalStatement
            canonicalWitness c)) = 1 ∧
    ∃ c ∈ witnessRevealingSystem.coins,
      witnessRevealingSystem.verify canonicalStatement
        (witnessRevealingSystem.prove canonicalStatement
          canonicalWitness c) = true := by
  refine ⟨?_, completeness_exists_accepting witnessRevealingSystem 0
    witnessRevealing_complete (by norm_num) canonicalStatement
    canonicalWitness proofRelation1891_PARTIAL.2.1⟩
  rw [probEvent_eq_one_of_all]
  · decide
  · intro c _
    exact (checkRelation_iff canonicalStatement canonicalWitness).mpr
      proofRelation1891_PARTIAL.2.1

/-- Broken prover: always submits a zero-quantity witness. -/
def brokenProverSystem : ProofSystem PrivateWitness Unit where
  prove _ w _ := { w with quantity := 0 }
  verify x w := checkRelation x w
  coins := [()]
  coins_nonempty := by decide

/-- NEGATIVE (Test B, dropped hypothesis: honest proving). The
canonical statement is valid and the canonical witness is honest, yet
the broken prover is accepted with probability zero, so completeness
fails for every error below one. Completeness is a property of the
prover/verifier pair, not of statement validity alone. -/
theorem completeness_drop_NEGATIVE :
    ValidStatement canonicalStatement ∧
    probEvent brokenProverSystem.coins
        (fun c => brokenProverSystem.verify canonicalStatement
          (brokenProverSystem.prove canonicalStatement
            canonicalWitness c)) = 0 ∧
    ¬ Completeness brokenProverSystem (1 / 2) := by
  refine ⟨proofRelation1891_PARTIAL.2.2, ?_, ?_⟩
  · rw [probEvent_eq_zero_of_none]
    intro c _
    cases c
    decide
  · intro h
    have := h canonicalStatement canonicalWitness
      proofRelation1891_PARTIAL.2.1
    rw [probEvent_eq_zero_of_none] at this
    · norm_num at this
    · intro c _
      cases c
      decide

/-- Hollow audit (Test D): completeness at error zero forces
acceptance probability exactly one on the canonical path (counted,
not asserted), and the error parameter is operative: the broken
system satisfies the vacuous error-one bound while failing every
error below one on this statement. -/
theorem completeness_error_hollow :
    Completeness brokenProverSystem 1 ∧
    ¬ Completeness brokenProverSystem (1 / 2) := by
  refine ⟨?_, completeness_drop_NEGATIVE.2.2⟩
  intro x w _
  have h := probEvent_nonneg brokenProverSystem.coins
    (fun c => brokenProverSystem.verify x
      (brokenProverSystem.prove x w c))
  linarith

end InstitutionalAccessControl

#print axioms InstitutionalAccessControl.completeness_exists_accepting
#print axioms InstitutionalAccessControl.witnessRevealing_complete
#print axioms InstitutionalAccessControl.witness_1892
#print axioms InstitutionalAccessControl.completeness_drop_NEGATIVE
