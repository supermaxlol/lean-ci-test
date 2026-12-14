/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import ComputeProjectFinanceability

/-!
# Reserves over the whole life of a compute project (Stage 1141)

Stage 1140 financed a project from its dated net cash. Here the hardware is replaced in lumps: each
cycle has `k + 1` periods, earns net rent `r ≥ 0` in each, and pays a replacement `Q` in its last
period. The project lives `n` cycles.

* `cycle_buffer`: one cycle in front of a tail that needs buffer `b` needs `max 0 (b + Q - (k+1) r)`.
* `life_buffer`: over `n` cycles the buffer needed is `n · max 0 (Q - (k+1) r)`.
* `sinking_fund`: when the rent over one cycle covers the replacement, `Q ≤ (k+1) r`, the whole life
  needs no buffer, and the project is financeable exactly when `K + R ≤ S` (Stage 1140). The rent
  saved within the cycle is the sinking fund.
* `competitive_cycle`: at the competitive rent `q (δh + ρ) B` with full replacement `Q = q B` every
  `1/δh` periods, the cycle's rent covers the replacement with `q ρ B (k+1)` to spare.
* `underfunded_cycle` (NEGATIVE): when `Q > (k+1) r` the buffer grows by `Q - (k+1) r` each cycle,
  so every fixed reserve runs out before the end of a long enough life.
* `payout_unfunds` (NEGATIVE): if owners take all the rent each period (`r = 0` retained), the
  buffer over `n` cycles is `n Q`. Paying the sinking fund out as dividends leaves replacement
  unfunded.

**Built on.** Stage 1140 (`financeable_iff`, `buffer_nonneg_path`, the free-cash rule),
`FormationLedgerCore` (`bufferNeeded`, `safe_iff_buffer`), Stage 1125 (holding cost), Stage 1139
(`owners_surplus`).

**Status: PROVED** for the stated model: identical cycles, constant rent and replacement cost.

**Not claimed.** Changing hardware prices across cycles (Stage 1138 treats one shock). Any number
about a real project.
-/

namespace ComputeLifecycleFinance

open FormationLedgerCore

/-- One replacement cycle: `k` periods of rent, then a period of rent less the replacement. -/
def cycle (k : ℕ) (r Q : ℝ) : List ℝ := List.replicate k r ++ [r - Q]

/-- The project's life: `n` cycles. -/
def life (k : ℕ) (r Q : ℝ) : ℕ → List ℝ
  | 0 => []
  | n + 1 => cycle k r Q ++ life k r Q n

/-- The buffer recursion runs over an appended list. -/
theorem buffer_append (xs ys : List ℝ) :
    bufferNeeded (xs ++ ys) = xs.foldr (fun x b => max 0 (b - x)) (bufferNeeded ys) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [List.cons_append, bufferNeeded, ih, List.foldr_cons]

/-- Rent periods in front of a tail reduce its buffer, never below zero. -/
theorem rent_reduces {r : ℝ} (hr : 0 ≤ r) (a : ℝ) :
    ∀ k : ℕ, (List.replicate k r).foldr (fun x b => max 0 (b - x)) (max 0 a) = max 0 (a - k * r)
  | 0 => by simp
  | k + 1 => by
    rw [List.replicate_succ, List.foldr_cons, rent_reduces hr a k]
    push_cast
    rcases le_total 0 (a - k * r) with h | h
    · rw [max_eq_right h]; congr 1; ring
    · rw [max_eq_left h, zero_sub, max_eq_left (by linarith),
        max_eq_left (by nlinarith [show (0 : ℝ) ≤ k from k.cast_nonneg])]

/-- **One cycle in front of a tail.** -/
theorem cycle_buffer {r : ℝ} (hr : 0 ≤ r) (k : ℕ) (Q : ℝ) (ys : List ℝ) :
    bufferNeeded (cycle k r Q ++ ys) = max 0 (bufferNeeded ys + Q - (k + 1) * r) := by
  rw [cycle, List.append_assoc, buffer_append, List.singleton_append]
  show (List.replicate k r).foldr _ (max 0 (bufferNeeded ys - (r - Q))) = _
  rw [rent_reduces hr]; congr 1; ring

/-- **The buffer over the whole life.** -/
theorem life_buffer {r : ℝ} (hr : 0 ≤ r) (k : ℕ) (Q : ℝ) :
    ∀ n : ℕ, bufferNeeded (life k r Q n) = n * max 0 (Q - (k + 1) * r)
  | 0 => by simp [life, bufferNeeded]
  | n + 1 => by
    rw [life, cycle_buffer hr, life_buffer hr k Q n]
    push_cast
    rcases le_total Q ((k + 1) * r) with h | h
    · rw [max_eq_left (by linarith : Q - (k + 1) * r ≤ 0)]; simp; exact h
    · rw [max_eq_right (by linarith : 0 ≤ Q - (k + 1) * r)]
      rw [max_eq_right (by nlinarith [show (0 : ℝ) ≤ n from n.cast_nonneg])]; ring

/-- **Sinking fund: when a cycle's rent covers its replacement, the life needs no buffer.** -/
theorem sinking_fund {r Q : ℝ} (hr : 0 ≤ r) (k n : ℕ) (hQ : Q ≤ (k + 1) * r) (S K R : ℝ) :
    bufferNeeded (life k r Q n) = 0 ∧ (CashSafe (S - (K + R)) (life k r Q n) ↔ K + R ≤ S) := by
  have h0 : bufferNeeded (life k r Q n) = 0 := by
    rw [life_buffer hr, max_eq_left (by linarith), mul_zero]
  exact ⟨h0, by rw [ComputeProjectFinanceability.financeable_iff, h0, add_zero]⟩

/-- **At the competitive rent a full replacement each cycle is covered.** -/
theorem competitive_cycle {q δh ρ B : ℝ} (k : ℕ) (hq : 0 ≤ q) (hρ : 0 ≤ ρ) (hB : 0 ≤ B)
    (hcyc : ((k : ℝ) + 1) * δh = 1) :
    (k + 1) * (q * (δh + ρ) * B) = q * B + q * ρ * B * (k + 1) ∧
      q * B ≤ (k + 1) * (q * (δh + ρ) * B) := by
  have e : (k + 1) * (q * (δh + ρ) * B) = q * B + q * ρ * B * (k + 1) := by
    linear_combination q * B * hcyc
  refine ⟨e, ?_⟩
  rw [e]
  have : 0 ≤ q * ρ * B * ((k : ℝ) + 1) :=
    mul_nonneg (mul_nonneg (mul_nonneg hq hρ) hB) (by positivity)
  linarith

/-- **NEGATIVE: an underfunded cycle exhausts every fixed reserve.** -/
theorem underfunded_cycle {r Q : ℝ} (hr : 0 ≤ r) (k : ℕ) (hQ : (k + 1) * r < Q) (b : ℝ) :
    ∃ n : ℕ, ¬ CashSafe b (life k r Q n) := by
  have hd : 0 < Q - (k + 1) * r := by linarith
  obtain ⟨n, hn⟩ := exists_nat_gt (b / (Q - (k + 1) * r))
  refine ⟨n, ?_⟩
  rw [safe_iff_buffer, life_buffer hr, max_eq_right hd.le, not_le]
  have := (div_lt_iff₀ hd).mp hn
  linarith

/-- **NEGATIVE: paying all rent out leaves every replacement to the reserve.** -/
theorem payout_unfunds (k : ℕ) {Q : ℝ} (hQ : 0 ≤ Q) (n : ℕ) :
    bufferNeeded (life k 0 Q n) = n * Q := by
  rw [life_buffer le_rfl, mul_zero, sub_zero, max_eq_right hQ]

end ComputeLifecycleFinance

#print axioms ComputeLifecycleFinance.buffer_append
#print axioms ComputeLifecycleFinance.rent_reduces
#print axioms ComputeLifecycleFinance.cycle_buffer
#print axioms ComputeLifecycleFinance.life_buffer
#print axioms ComputeLifecycleFinance.sinking_fund
#print axioms ComputeLifecycleFinance.competitive_cycle
#print axioms ComputeLifecycleFinance.underfunded_cycle
#print axioms ComputeLifecycleFinance.payout_unfunds
