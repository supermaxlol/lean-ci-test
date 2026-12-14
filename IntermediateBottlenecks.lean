/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import Mathlib
import EnergyAllocation

/-!
# Intermediate goods, inventories and bottlenecks (Stage 1072)

**Bottlenecks.** An enterprise turns inputs `x i` into output `out a x = min_i x i / a i`, with
fixed requirements `a i > 0` per unit.

* `out_le`: output is at most what each input alone allows.
* `out_mono`: more of every input never lowers output.
* `slack_useless`: raising an input that does not bind leaves output unchanged.

**Inventories.** A stock starts at `s0`, receives `q t` and ships `d t` each period.

* `stock_closed`: the stock at `n` is `s0` plus cumulative receipts minus cumulative shipments.
* `no_stockout_iff`: the stock never goes negative up to `n` exactly when cumulative shipments
  never exceed the opening stock plus cumulative receipts.

**Built on earlier stages.** The five-input bottleneck of Stage 815 (`bottleneck_815`,
`more_H_815`, `more_energy_815`) is the special case behind the general one here.

**Not claimed here.** Fixed proportions, no substitution, no optimal inventory policy.
-/

noncomputable section
open scoped BigOperators

namespace IntermediateBottlenecks

variable {ι : Type*} [Fintype ι] [Nonempty ι]

/-- Fixed-proportion output. -/
def out (a x : ι → ℝ) : ℝ := Finset.univ.inf' Finset.univ_nonempty (fun i => x i / a i)

theorem out_le (a x : ι → ℝ) (i : ι) : out a x ≤ x i / a i :=
  Finset.inf'_le _ (Finset.mem_univ i)

theorem out_mono {a x x' : ι → ℝ} (ha : ∀ i, 0 < a i) (h : ∀ i, x i ≤ x' i) :
    out a x ≤ out a x' :=
  Finset.le_inf' _ _ fun i _ =>
    (out_le a x i).trans (div_le_div_of_nonneg_right (h i) (ha i).le)

theorem out_attained (a x : ι → ℝ) : ∃ i, out a x = x i / a i := by
  obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty (fun i => x i / a i)
  exact ⟨i, hi⟩

/-- **A slack input is useless.** If input `k` does not bind, raising it changes nothing. -/
theorem slack_useless [DecidableEq ι] {a x : ι → ℝ} (ha : ∀ i, 0 < a i) {k : ι} {v : ℝ}
    (hslack : out a x < x k / a k) (hv : x k ≤ v) :
    out a (Function.update x k v) = out a x := by
  apply le_antisymm
  · obtain ⟨i, hi⟩ := out_attained a x
    have hik : i ≠ k := fun h => by rw [h] at hi; linarith
    calc out a (Function.update x k v) ≤ Function.update x k v i / a i := out_le _ _ i
      _ = x i / a i := by rw [Function.update_of_ne hik]
      _ = out a x := hi.symm
  · exact out_mono ha fun i => by
      by_cases h : i = k
      · subst h; simpa using hv
      · rw [Function.update_of_ne h]

/-- Inventory: `stock 0 = s0`, `stock (t+1) = stock t + q t - d t`. -/
def stock (s0 : ℝ) (q d : ℕ → ℝ) : ℕ → ℝ
  | 0 => s0
  | t + 1 => stock s0 q d t + q t - d t

theorem stock_closed (s0 : ℝ) (q d : ℕ → ℝ) (n : ℕ) :
    stock s0 q d n = s0 + ∑ t ∈ Finset.range n, q t - ∑ t ∈ Finset.range n, d t := by
  induction n with
  | zero => simp [stock]
  | succ m ih => rw [stock, ih, Finset.sum_range_succ, Finset.sum_range_succ]; ring

theorem no_stockout_iff (s0 : ℝ) (q d : ℕ → ℝ) (n : ℕ) :
    (∀ t ≤ n, 0 ≤ stock s0 q d t) ↔
      ∀ t ≤ n, ∑ k ∈ Finset.range t, d k ≤ s0 + ∑ k ∈ Finset.range t, q k := by
  constructor <;> intro h t ht <;> have := h t ht <;> rw [stock_closed] at * <;> linarith

alias bottleneck_815 := EnergyAllocation.q_le
alias more_H_815 := EnergyAllocation.more_H_useless
alias more_energy_815 := EnergyAllocation.more_energy_useless

end IntermediateBottlenecks

#print axioms IntermediateBottlenecks.out_mono
#print axioms IntermediateBottlenecks.slack_useless
#print axioms IntermediateBottlenecks.stock_closed
#print axioms IntermediateBottlenecks.no_stockout_iff
