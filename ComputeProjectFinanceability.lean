/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed

**Batch F hollow audit.** PARTIAL corollary bundle. Subscriptions and dated cash are supplied. Subscription choice and Stage 1121 settlement binding are OPEN here.

-/
import FormationLedgerCore
import OWRVUpkeepBridge

/-!
# When a compute project can be financed (Stage 1140)

Stage 222's frontier says a fixed issue forms when construction, reserve and the suppliers' outside
option fit inside the subscriptions, and its dated bills are affordable when the reserve covers the
largest cumulative shortfall (`FormationLedgerCore`). Here the project is a compute project: its
construction is hardware and capacity (Stage 1125), its dated net cash is rent minus running costs
minus replacement, and its subscriptions are what households settle (Stage 1121).

* `financeable_iff`: the project forms and pays every dated bill exactly when
  `K + R + bufferNeeded xs ≤ S`, with `S` the subscriptions, `K` construction, `R` the suppliers'
  outside option and `xs` the dated net cash.
* `competitive_no_buffer`: at the competitive rent the net cash each period is `q ρ B ≥ 0`
  (Stage 1139 `owners_surplus`), no buffer is needed, and the project is financeable exactly when
  `K + R ≤ S`.
* `free_cash_safe`: paying out any amount up to the cash above the buffer the rest of the path
  needs keeps every later bill affordable. Only free cash is distributed.
* `overpay_unsafe` (NEGATIVE): paying out more than that makes some later bill unaffordable.
* `start_loss_needs_buffer` (NEGATIVE): a loss `L` in the first period (for instance during an
  obsolescence shock, Stage 1138) raises the subscriptions needed by exactly `L`, even when every
  later period earns.
* `losses_unbounded` (NEGATIVE): when net cash is negative every period, as after Stage 1139's
  unsustainable shock, the buffer needed over `n` periods is `n` times the loss. No finite reserve
  carries the project forever.

**Built on.** `FormationLedgerCore` (`bufferNeeded`, `CashSafe`, `safe_iff_buffer`,
`formation_funding_iff`, used by Stage 222's frontier), Stage 1139 (`owners_surplus`,
`obsolete_unsustainable`), Stage 1138 (the shock), Stage 1125 (holding cost), Stage 1121 (the
settled subscriptions).

**Status: PARTIAL. Corollary bundle with subscriptions and dated cash given. Stage 1121 is not imported or applied.

**Not claimed.** That the subscriptions `S` are chosen here; that comes from Stage 1121. Any number
about a real project.
-/

namespace ComputeProjectFinanceability

open FormationLedgerCore

/-- **Financeable exactly when construction, the outside option and the buffer fit.** -/
theorem financeable_iff (S K R : ℝ) (xs : List ℝ) :
    CashSafe (S - (K + R)) xs ↔ K + R + bufferNeeded xs ≤ S :=
  formation_funding_iff S (K + R) xs

/-- A path with no losses needs no buffer. -/
theorem buffer_nonneg_path : ∀ xs : List ℝ, (∀ x ∈ xs, 0 ≤ x) → bufferNeeded xs = 0
  | [], _ => rfl
  | x :: xs, h => by
    simp only [bufferNeeded, buffer_nonneg_path xs fun y hy => h y (List.mem_cons_of_mem _ hy)]
    exact max_eq_left (by linarith [h x List.mem_cons_self])

/-- **At the competitive rent no buffer is needed.** -/
theorem competitive_no_buffer {q δh ρ B : ℝ} (hq : 0 ≤ q) (hρ : 0 ≤ ρ) (hB : 0 ≤ B)
    (S K R : ℝ) (n : ℕ) :
    q * (δh + ρ) * B - q * (δh * B) = q * ρ * B ∧
      (CashSafe (S - (K + R)) (List.replicate n (q * ρ * B)) ↔ K + R ≤ S) := by
  refine ⟨OWRVUpkeepBridge.owners_surplus q δh ρ B, ?_⟩
  rw [financeable_iff, buffer_nonneg_path _ fun x hx => by
    rw [List.eq_of_mem_replicate hx]; exact mul_nonneg (mul_nonneg hq hρ) hB, add_zero]

/-- **Only free cash is paid out.** -/
theorem free_cash_safe {b d : ℝ} (xs : List ℝ) (hd : d ≤ b - bufferNeeded xs) :
    CashSafe (b - d) xs := by
  rw [safe_iff_buffer]; linarith

/-- **NEGATIVE: paying out more than free cash breaks a later bill.** -/
theorem overpay_unsafe {b d : ℝ} (xs : List ℝ) (hd : b - bufferNeeded xs < d) :
    ¬ CashSafe (b - d) xs := by
  rw [safe_iff_buffer]; linarith

/-- **NEGATIVE: a first-period loss raises the subscriptions needed by the loss.** -/
theorem start_loss_needs_buffer {L : ℝ} (hL : 0 ≤ L) (xs : List ℝ) (hxs : ∀ x ∈ xs, 0 ≤ x)
    (S K R : ℝ) : CashSafe (S - (K + R)) (-L :: xs) ↔ K + R + L ≤ S := by
  rw [financeable_iff]
  simp only [bufferNeeded, buffer_nonneg_path xs hxs, zero_sub, neg_neg, max_eq_right hL]

/-- **NEGATIVE: with a loss every period the buffer grows without bound.** -/
theorem losses_unbounded {x : ℝ} (hx : x ≤ 0) :
    ∀ n : ℕ, bufferNeeded (List.replicate n x) = n * (-x)
  | 0 => by simp [bufferNeeded]
  | n + 1 => by
    rw [List.replicate_succ, bufferNeeded, losses_unbounded hx n]
    push_cast
    rw [max_eq_right (by nlinarith [show (0 : ℝ) ≤ n from n.cast_nonneg])]
    ring

/-- No fixed reserve covers every horizon when the project loses money each period. -/
theorem no_reserve_forever {x : ℝ} (hx : x < 0) (b : ℝ) :
    ∃ n : ℕ, ¬ CashSafe b (List.replicate n x) := by
  obtain ⟨n, hn⟩ := exists_nat_gt (b / (-x))
  refine ⟨n, ?_⟩
  rw [safe_iff_buffer, losses_unbounded hx.le, not_le]
  have := (div_lt_iff₀ (neg_pos.mpr hx)).mp hn
  linarith

end ComputeProjectFinanceability

#print axioms ComputeProjectFinanceability.financeable_iff
#print axioms ComputeProjectFinanceability.buffer_nonneg_path
#print axioms ComputeProjectFinanceability.competitive_no_buffer
#print axioms ComputeProjectFinanceability.free_cash_safe
#print axioms ComputeProjectFinanceability.overpay_unsafe
#print axioms ComputeProjectFinanceability.start_loss_needs_buffer
#print axioms ComputeProjectFinanceability.losses_unbounded
#print axioms ComputeProjectFinanceability.no_reserve_forever
