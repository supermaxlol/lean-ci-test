/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import RecognisedReceipts

/-!
# ESCClaimReconciliation (Stage 1556)

TEER roadmap 1517--1616, Stage 1556: `ESCClaimReconciliation`. Integrated stage, not
integrated into the formal library. Overlap class DUPLICATE-bridge in
`OVERLAP_AUDIT_1517_1616.md`: the headline content is already proved in
the existing programme, so this file is reduced to a bridge/interface
corollary of `RecognisedReceipts.receipts_telescope` plus a NEGATIVE and a witness. No duplicate scalar
layer is kept, and the canonical state, viability kernel, ESC
settlement, organs, and Gamma are not redefined.

**Results.**

* `headline` (bridge corollary; proof uses `RecognisedReceipts.receipts_telescope`)
* `initial_settled_NEGATIVE` (NEGATIVE)
* `witness_concrete`

**Status: PARTIAL.** Bridge/interface only as stated; no independent
stage content is claimed beyond the corollary, NEGATIVE, and witness.
-/

namespace ESCClaimReconciliation

noncomputable section

theorem headline {P : Type*} (b : RecognisedReceipts.DatedBook P) (T : ℕ) :
    (∑ t ∈ Finset.range T, RecognisedReceipts.receipts b t) +
        ((RecognisedReceipts.settledDone b 0 : ℝ) -
          (RecognisedReceipts.settledOutage b 0 : ℝ)) =
      (RecognisedReceipts.settledDone b T : ℝ) -
        (RecognisedReceipts.settledOutage b T : ℝ) := by
  have h := RecognisedReceipts.receipts_telescope b T
  push_cast at h
  linarith


/-- NEGATIVE: same dated book shape as the witness, but settlement
is already complete at date zero. Receipts over the first date are
zero while settled done at date one is five, so the initial settled
term in the headline cannot be dropped. -/
theorem initial_settled_NEGATIVE :
    ∃ b : RecognisedReceipts.DatedBook (Fin 2),
      RecognisedReceipts.settledDone b 0 = 5 ∧
      RecognisedReceipts.receipts b 0 = 0 ∧
      (∑ t ∈ Finset.range 1, RecognisedReceipts.receipts b t) ≠
        (RecognisedReceipts.settledDone b 1 : ℝ) := by
  set b : RecognisedReceipts.DatedBook (Fin 2) :=
    { buyer := 0, op := 1, price := 5, penalty := 2,
      hist := fun _ =>
        [⟨7, 0, ComputeEventStateContracts.JobKind.done⟩],
      state := fun _ => ⟨{7}, {7}, ∅, {7}⟩ } with hb
  have hdone : ∀ t, RecognisedReceipts.settledDone b t = 5 := by
    intro t
    rw [hb]
    rfl
  have hout : ∀ t, RecognisedReceipts.settledOutage b t = 0 := by
    intro t
    rw [hb]
    rfl
  have hrec : RecognisedReceipts.receipts b 0 = 0 := by
    unfold RecognisedReceipts.receipts
    rw [hdone 1, hdone 0, hout 1, hout 0]
    norm_num
  refine ⟨b, hdone 0, hrec, ?_⟩
  rw [Finset.sum_range_one, hrec, hdone 1]
  norm_num


theorem witness_concrete :
    ∃ b : RecognisedReceipts.DatedBook (Fin 2),
      RecognisedReceipts.receipts b 0 = 5 ∧
      RecognisedReceipts.settledDone b 1 = 5 ∧
      (∑ t ∈ Finset.range 1, RecognisedReceipts.receipts b t) +
          ((RecognisedReceipts.settledDone b 0 : ℝ) -
            (RecognisedReceipts.settledOutage b 0 : ℝ)) =
        (RecognisedReceipts.settledDone b 1 : ℝ) -
          (RecognisedReceipts.settledOutage b 1 : ℝ) := by
  set b : RecognisedReceipts.DatedBook (Fin 2) :=
    { buyer := 0, op := 1, price := 5, penalty := 2,
      hist := fun _ =>
        [⟨7, 0, ComputeEventStateContracts.JobKind.done⟩],
      state := fun t =>
        if t = 0 then DisputeFinality.init
        else ⟨{7}, {7}, ∅, {7}⟩ } with hb
  have hdone1 : RecognisedReceipts.settledDone b 1 = 5 := by
    rw [hb]
    decide
  have hdone0 : RecognisedReceipts.settledDone b 0 = 0 := by
    rw [hb]
    decide
  have hout1 : RecognisedReceipts.settledOutage b 1 = 0 := by
    rw [hb]
    decide
  have hout0 : RecognisedReceipts.settledOutage b 0 = 0 := by
    rw [hb]
    decide
  have hrec : RecognisedReceipts.receipts b 0 = 5 := by
    unfold RecognisedReceipts.receipts
    rw [hdone1, hdone0, hout1, hout0]
    norm_num
  exact ⟨b, hrec, hdone1, headline b 1⟩

#print axioms ESCClaimReconciliation.headline
#print axioms ESCClaimReconciliation.initial_settled_NEGATIVE
#print axioms ESCClaimReconciliation.witness_concrete

end

end ESCClaimReconciliation
