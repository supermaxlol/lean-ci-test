/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Shehzad Ahmed
-/
import CommitmentSchemeAbstraction1890

/-!
# Proof relation: what a proof must establish (Stage 1891, Wave II)

Plan objective: define the mathematical relation that proofs must
establish. On the common path the relation is: the holder is the
claimant, the private evidence is about the claim's event, the private
quantity is the evidence's stated quantity, the public threshold is
met, and the verifier/purpose pair is authorised for the herd-ownership
field under the Stage 1824/1827 boundary. The relation is about the
committed inputs; it does not establish that the inputs describe
reality (Stage 1819 `ClaimTrue` is a separate leg), that the issuer
was qualified, or that the institution may legitimately ask.

Composition (exact): Stage 1889 statement/witness split; Stage 1827
`witness_1827`, `data_boundary_no_cross_purpose`, `CanAccess`; Stage 1824
`allowedFields`; Stage 1820 `erroneousEvidence`.

**Status: PARTIAL.** Relation, decidable check and boundary legs
PROVED in-model; credential authenticity/authority legs from Wave I
and material truth remain separate and OPEN here. Counts 0/2/10
unchanged. Merged to main; not a tagged release.
-/

namespace InstitutionalAccessControl

/-- The proof relation `R(x, w)`: private witness `w` establishes
public statement `x`. Every leg is named; dropping any one is a
different, weaker relation (see NEGATIVE). -/
def ProofRelation (x : PublicStatement) (w : PrivateWitness) : Prop :=
  w.holder = x.claim.claimant ∧
  w.evidence.event = x.claim.event ∧
  w.quantity = w.evidence.statedQuantity ∧
  x.threshold ≤ w.quantity ∧
  CanAccess x.verifier DataField.herdOwnership x.purpose ∧
  DataField.herdOwnership ∈ allowedFields x.purpose

/-- A statement is valid when a witness for it exists. Validity is
existence of a witness for the relation, not truth of the claim. -/
def ValidStatement (x : PublicStatement) : Prop :=
  ∃ w : PrivateWitness, ProofRelation x w

/-- Decidable Boolean check of the relation, leg by leg. -/
def checkRelation (x : PublicStatement) (w : PrivateWitness) : Bool :=
  (w.holder == x.claim.claimant) &&
  (w.evidence.event == x.claim.event) &&
  (w.quantity == w.evidence.statedQuantity) &&
  (x.threshold ≤ w.quantity) &&
  decide (CanAccess x.verifier DataField.herdOwnership x.purpose) &&
  decide (DataField.herdOwnership ∈ allowedFields x.purpose)

theorem checkRelation_iff (x : PublicStatement) (w : PrivateWitness) :
    checkRelation x w = true ↔ ProofRelation x w := by
  unfold checkRelation ProofRelation
  simp [Bool.and_eq_true, beq_iff_eq, and_assoc]

/-- Headline (PARTIAL as a stage, proved in-model): the relation
implies the public threshold is met by the evidence's stated quantity
(not merely by an asserted number), the holder is the claimant, and
the verifier/purpose access leg holds; the canonical pair satisfies
the relation, so the canonical statement is valid. -/
theorem proofRelation1891_PARTIAL :
    (∀ (x : PublicStatement) (w : PrivateWitness),
      ProofRelation x w →
      x.threshold ≤ w.evidence.statedQuantity ∧
      w.holder = x.claim.claimant ∧
      CanAccess x.verifier DataField.herdOwnership x.purpose) ∧
    ProofRelation canonicalStatement canonicalWitness ∧
    ValidStatement canonicalStatement := by
  have hcanon : ProofRelation canonicalStatement canonicalWitness :=
    ⟨rfl, by decide, by decide, by decide,
      witness_1827.1, by decide⟩
  refine ⟨?_, hcanon, ⟨canonicalWitness, hcanon⟩⟩
  intro x w h
  exact ⟨h.2.2.2.1.trans_eq h.2.2.1, h.1, h.2.2.2.2.1⟩

/-- Witness (Test A): the canonical relation checked by the decidable
check, and the same statement with threshold thirteen is not valid
for the canonical witness -- the predicate leg is operative. -/
theorem witness_1891 :
    checkRelation canonicalStatement canonicalWitness = true ∧
    checkRelation { canonicalStatement with threshold := 13 }
      canonicalWitness = false ∧
    ¬ CanAccess bank DataField.health Purpose.lending :=
  ⟨by decide, by decide, data_boundary_no_cross_purpose.1⟩

/-- The relation with the threshold leg dropped. -/
def ProofRelationNoThreshold (x : PublicStatement)
    (w : PrivateWitness) : Prop :=
  w.holder = x.claim.claimant ∧
  w.evidence.event = x.claim.event ∧
  w.quantity = w.evidence.statedQuantity ∧
  CanAccess x.verifier DataField.herdOwnership x.purpose ∧
  DataField.herdOwnership ∈ allowedFields x.purpose

/-- NEGATIVE (Test B, dropped hypothesis: the threshold leg, and the
access leg). With the threshold dropped, the erroneous-evidence
witness (stated quantity five, Stage 1820) satisfies the weakened
relation for the threshold-ten statement while the full relation
fails; with the access leg dropped, a health-purpose statement to
the bank would pass its quantity legs while `CanAccess` forbids it.
Each leg is load-bearing. -/
theorem relation_leg_drop_NEGATIVE :
    ProofRelationNoThreshold canonicalStatement
        ⟨farmer, erroneousEvidence, 5, 7⟩ ∧
    ¬ ProofRelation canonicalStatement ⟨farmer, erroneousEvidence, 5, 7⟩ ∧
    ¬ CanAccess bank DataField.herdOwnership Purpose.healthCare := by
  refine ⟨⟨rfl, ?_, rfl, witness_1827.1, by decide⟩,
    ?_, by decide⟩
  · decide
  · intro h
    have := h.2.2.2.1
    exact (by decide : ¬ (10 : Nat) ≤ 5) this

/-- Hollow audit (Test D): validity is not a field of the statement.
The threshold-thirteen statement differs from the canonical statement
only in the predicate, the canonical witness establishes one and not
the other, and relation satisfaction says nothing by itself about
material truth: the overstated claim's quantity leg can be met by an
overstated witness while the claim is not true in the canonical
world (Stage 1820 `valid_rejection_case`). -/
theorem relation_not_truth_hollow :
    ProofRelation canonicalStatement canonicalWitness ∧
    ¬ ProofRelation { canonicalStatement with threshold := 13 }
      canonicalWitness ∧
    ¬ ClaimTrue canonicalWorld overstatedClaim := by
  refine ⟨proofRelation1891_PARTIAL.2.1, ?_, valid_rejection_case.2.1⟩
  intro h
  have := h.2.2.2.1
  exact (by decide : ¬ (13 : Nat) ≤ 12) this

end InstitutionalAccessControl

#print axioms InstitutionalAccessControl.checkRelation_iff
#print axioms InstitutionalAccessControl.proofRelation1891_PARTIAL
#print axioms InstitutionalAccessControl.witness_1891
#print axioms InstitutionalAccessControl.relation_leg_drop_NEGATIVE
