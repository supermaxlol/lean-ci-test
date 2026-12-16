/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import OwnershipComposition

/-!
# Productive ownership matrix (Stage 1537)

TEER roadmap 1517--1616, Stage 1537: `ProductiveOwnershipMatrix`. Separate draft, not
integrated into the formal library. Overlap class and exact reuse are in
`OVERLAP_AUDIT_1517_1616.md`. This file proves only the stated scalar
layer; it does not redefine the canonical state, the viability kernel,
ESC settlement, organs, or Gamma.

**Results.**

* `OwnershipMatrixLedger` and `matrixTotal` / `matrixSlack`
* `total_eq`, `slack_pos_iff`, `slack_nonneg_of_due_le_total`
* `positive_total_negative_slack_NEGATIVE` (NEGATIVE)
* `cited_leg`, `headline` (headline proof uses `cited_leg`), `witness_concrete`

**Supplied:** owner-by-asset shares.
**Derived:** matrix total, slack over claims due, NEGATIVE.

**Built on.** `OwnershipComposition.vec_sum`, instantiated as `cited_leg` and used in `headline`.

**Status: PARTIAL.** Scalar layer complete as stated; joining to the full
TEER state dynamics, measured quantities, and neighbouring stages
(prose-cited only, not imported) is not done.

**Not claimed.** no claim shares are legally registered as stated. Witness numbers are stated numbers, not measurements.
-/

namespace ProductiveOwnershipMatrix

noncomputable section

structure OwnershipMatrixLedger where
  /-- owner one, asset one share. -/
  ownerOneAssetOne : ℝ
  /-- owner one, asset two share. -/
  ownerOneAssetTwo : ℝ
  /-- owner two, asset one share. -/
  ownerTwoAssetOne : ℝ
  /-- owner two, asset two share. -/
  ownerTwoAssetTwo : ℝ
  /-- unissued share. -/
  unissuedShare : ℝ
  /-- claims due on matrix. -/
  claimsDue : ℝ

/-- Aggregate of the first five supplied quantities. -/
def matrixTotal (a : OwnershipMatrixLedger) : ℝ :=
  a.ownerOneAssetOne + a.ownerOneAssetTwo + a.ownerTwoAssetOne + a.ownerTwoAssetTwo + a.unissuedShare

/-- Aggregate minus the final due quantity. -/
def matrixSlack (a : OwnershipMatrixLedger) : ℝ :=
  matrixTotal a - a.claimsDue

theorem total_eq (a : OwnershipMatrixLedger) :
    matrixTotal a = a.ownerOneAssetOne + a.ownerOneAssetTwo + a.ownerTwoAssetOne + a.ownerTwoAssetTwo + a.unissuedShare := rfl

theorem slack_pos_iff (a : OwnershipMatrixLedger) :
    0 < matrixSlack a ↔ a.claimsDue < matrixTotal a := by
  unfold matrixSlack
  constructor <;> intro h <;> linarith

theorem slack_nonneg_of_due_le_total (a : OwnershipMatrixLedger)
    (h : a.claimsDue ≤ matrixTotal a) : 0 ≤ matrixSlack a := by
  unfold matrixSlack; linarith

/-- NEGATIVE: positive aggregate does not give positive slack. -/
theorem positive_total_negative_slack_NEGATIVE :
    0 < matrixTotal ⟨1 / 4, 1 / 4, 1 / 4, 1 / 4, 0, 2⟩ ∧ matrixSlack ⟨1 / 4, 1 / 4, 1 / 4, 1 / 4, 0, 2⟩ < 0 := by
  simp only [matrixTotal, matrixSlack]; norm_num

/-- Matrix entries at the witness sum to one. -/
theorem matrix_entries_sum :
    (1 / 4 : ℝ) + 1 / 4 + 1 / 4 + 1 / 4 = 1 := by norm_num

/-- Cited existing leg, instantiated; used in `headline`. -/
theorem cited_leg :
    ∀ t, ∑ i : Unit, ShareConvergence.path (Function.const ℕ 0) 0 (↑(Fintype.card Unit)) (Function.const Unit 1 i) t = 1 :=
  OwnershipComposition.vec_sum (Function.const ℕ 0) (by intro t; simp [Function.const]) 0 (Function.const Unit 1) (by simp)

theorem headline (a : OwnershipMatrixLedger) (h : a.claimsDue < matrixTotal a) :
    0 < matrixSlack a ∧ ∀ t, ∑ i : Unit, ShareConvergence.path (Function.const ℕ 0) 0 (↑(Fintype.card Unit)) (Function.const Unit 1 i) t = 1 :=
  ⟨(slack_pos_iff a).2 h, cited_leg⟩

theorem witness_concrete :
    0 < matrixSlack ⟨1 / 4, 1 / 4, 1 / 4, 1 / 4, 0, 1 / 2⟩ ∧ 0 ≤ matrixSlack ⟨1 / 4, 1 / 4, 1 / 4, 1 / 4, 0, 1 / 2⟩ := by
  simp only [matrixTotal, matrixSlack]; norm_num

end

end ProductiveOwnershipMatrix

#print axioms ProductiveOwnershipMatrix.OwnershipMatrixLedger
#print axioms ProductiveOwnershipMatrix.matrixTotal
#print axioms ProductiveOwnershipMatrix.matrixSlack
#print axioms ProductiveOwnershipMatrix.total_eq
#print axioms ProductiveOwnershipMatrix.slack_pos_iff
#print axioms ProductiveOwnershipMatrix.slack_nonneg_of_due_le_total
#print axioms ProductiveOwnershipMatrix.positive_total_negative_slack_NEGATIVE
#print axioms ProductiveOwnershipMatrix.cited_leg
#print axioms ProductiveOwnershipMatrix.headline
#print axioms ProductiveOwnershipMatrix.witness_concrete
