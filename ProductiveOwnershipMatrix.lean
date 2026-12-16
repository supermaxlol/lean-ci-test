/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import OwnershipComposition

/-!
# Productive ownership matrix (Stage 1537)

TEER roadmap 1517--1616, Stage 1537: `ProductiveOwnershipMatrix`. Integrated stage, not
integrated into the formal library. Overlap class and exact reuse are in
`OVERLAP_AUDIT_1517_1616.md`. This file proves only the stated scalar
layer; it does not redefine the canonical state, the viability kernel,
ESC settlement, organs, or Gamma.

**Results.**

* `OwnershipMatrixLedger` and `matrixTotal` / `matrixSlack`
* `total_eq`, `slack_pos_iff`, `slack_nonneg_of_due_le_total`
* `hx_drop_NEGATIVE` (NEGATIVE)
* `headline` (proof uses `OwnershipComposition.vec_sum`)
* `witness_concrete` (concrete headline instance)

**Supplied:** owner-by-asset shares.
**Derived:** matrix total, slack over claims due, NEGATIVE.


**Built on.** `OwnershipComposition.vec_sum`, used directly in the `headline` proof; the scalar quantity is linked to the existing quantity by hypothesis, not conjoined as a separate leg.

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

/-- NEGATIVE: same share path and same link, with `hx` dropped.
Initial shares `(1, 1)` sum to `2`, the linked matrix total is
`2`, and the slack identity at target `1` fails. -/
theorem hx_drop_NEGATIVE :
    (∀ t : ℕ, 0 ≤ (fun _ => (0 : ℝ)) t) ∧
      matrixTotal ⟨1 / 2, 1 / 2, 1 / 2, 1 / 2, 0, 1 / 2⟩ =
        ∑ i : Fin 2, ShareConvergence.path (fun _ => 0) 0
          (Fintype.card (Fin 2) : ℝ) ((fun _ => (1 : ℝ)) i) 0 ∧
      ¬ ∑ i : Fin 2, (fun _ => (1 : ℝ)) i = 1 ∧
      ¬ matrixSlack ⟨1 / 2, 1 / 2, 1 / 2, 1 / 2, 0, 1 / 2⟩ =
        1 - (⟨1 / 2, 1 / 2, 1 / 2, 1 / 2, 0, 1 / 2⟩ :
          OwnershipMatrixLedger).claimsDue := by
  refine ⟨fun t => by norm_num,
    by norm_num [matrixTotal, ShareConvergence.path, Fin.sum_univ_two],
    by norm_num [Fin.sum_univ_two], ?_⟩
  norm_num [matrixSlack, matrixTotal]

/-- Matrix entries at the witness sum to one. -/
theorem matrix_entries_sum :
    (1 / 4 : ℝ) + 1 / 4 + 1 / 4 + 1 / 4 = 1 := by norm_num

theorem headline {H : Type*} [Fintype H] [Nonempty H]
    (a : OwnershipMatrixLedger) (γ : ℕ → ℝ) (hγ : ∀ t, 0 ≤ γ t)
    (lam : ℝ) (x0 : H → ℝ) (hx : ∑ i, x0 i = 1) (t : ℕ)
    (hlink : matrixTotal a =
      ∑ i, ShareConvergence.path γ lam (Fintype.card H : ℝ) (x0 i) t) :
    matrixSlack a = 1 - a.claimsDue := by
  have h := OwnershipComposition.vec_sum γ hγ lam x0 hx t
  unfold matrixSlack
  linarith

theorem witness_concrete :
    (∀ t : ℕ, 0 ≤ (fun _ => (0 : ℝ)) t) ∧
      matrixTotal ⟨1 / 4, 1 / 4, 1 / 4, 1 / 4, 0, 1 / 2⟩ =
        ∑ i : Fin 2, ShareConvergence.path (fun _ => 0) 0
          (Fintype.card (Fin 2) : ℝ) ((fun _ => (1 / 2 : ℝ)) i) 0 ∧
      ∑ i : Fin 2, (fun _ => (1 / 2 : ℝ)) i = 1 ∧
      matrixSlack ⟨1 / 4, 1 / 4, 1 / 4, 1 / 4, 0, 1 / 2⟩ =
        1 - (⟨1 / 4, 1 / 4, 1 / 4, 1 / 4, 0, 1 / 2⟩ :
          OwnershipMatrixLedger).claimsDue := by
  have hγ : ∀ t : ℕ, 0 ≤ (fun _ => (0 : ℝ)) t := fun t => by norm_num
  have hx : ∑ i : Fin 2, (fun _ => (1 / 2 : ℝ)) i = 1 := by
    norm_num [Fin.sum_univ_two]
  have hlink : matrixTotal ⟨1 / 4, 1 / 4, 1 / 4, 1 / 4, 0, 1 / 2⟩ =
      ∑ i : Fin 2, ShareConvergence.path (fun _ => 0) 0
        (Fintype.card (Fin 2) : ℝ) ((fun _ => (1 / 2 : ℝ)) i) 0 := by
    norm_num [matrixTotal, ShareConvergence.path, Fin.sum_univ_two]
  exact ⟨hγ, hlink, hx,
    headline _ (fun _ => 0) hγ 0 (fun _ => 1 / 2) hx 0 hlink⟩

end

end ProductiveOwnershipMatrix

#print axioms ProductiveOwnershipMatrix.OwnershipMatrixLedger
#print axioms ProductiveOwnershipMatrix.matrixTotal
#print axioms ProductiveOwnershipMatrix.matrixSlack
#print axioms ProductiveOwnershipMatrix.total_eq
#print axioms ProductiveOwnershipMatrix.slack_pos_iff
#print axioms ProductiveOwnershipMatrix.slack_nonneg_of_due_le_total
#print axioms ProductiveOwnershipMatrix.hx_drop_NEGATIVE
#print axioms ProductiveOwnershipMatrix.headline
#print axioms ProductiveOwnershipMatrix.witness_concrete
