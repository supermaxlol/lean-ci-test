/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import Mathlib
import ContingentOwnership
import EnergyAllocation
import LabourEquilibrium

/-!
# Allocation across energy, land, labour and capital (Stage 1077)

An enterprise buys factors `i` (energy, land, labour, capital, …) at prices `p i > 0` with a
budget `B > 0`. Output is Cobb-Douglas, so its log is `∑ α i log f i` with `α i > 0`.

* `factor_optimal`: buying `f i = α i / (∑ α) B / p i` is optimal among all positive bundles
  that cost `B`.
* `factor_cost_shares`: at that bundle, the spending share of factor `i` is `α i / ∑ α`,
  whatever the prices.
* `factor_budget`: that bundle costs exactly `B`.

**Built on earlier stages.** The inequality is Stage 1045's risk-sharing bound
(`share_optimal_1045`) applied to spending `p i f i`. A linear allocation of an energy budget is
Stage 815 (`energy_opt_815`, `energy_shadow_815`). The labour market clears at a unique wage by
Stage 1006 (`labour_1006`).

**Not claimed here.** Factor prices are given here, not cleared; constant returns are not
assumed or used.
-/

noncomputable section
open scoped BigOperators

namespace FactorAllocation

variable {I : Type*} [Fintype I]

theorem factor_optimal {α p f : I → ℝ} {B : ℝ} (hα : ∀ i, 0 < α i) (hp : ∀ i, 0 < p i)
    (hf : ∀ i, 0 < f i) (hB : ∑ i, p i * f i = B) (hB0 : 0 < B) :
    ∑ i, α i * Real.log (f i) ≤ ∑ i, α i * Real.log (α i / (∑ j, α j) * B / p i) := by
  have h := ContingentOwnership.share_optimal hα (fun i => mul_pos (hp i) (hf i)) hB hB0
  have hL : 0 < ∑ j, α j := by
    obtain ⟨i⟩ : Nonempty I := by
      by_contra hn; rw [not_nonempty_iff] at hn; simp at hB; linarith
    exact Finset.sum_pos (fun j _ => hα j) ⟨i, Finset.mem_univ i⟩
  have e1 : ∀ i, α i * Real.log (p i * f i) = α i * Real.log (p i) + α i * Real.log (f i) :=
    fun i => by rw [Real.log_mul (hp i).ne' (hf i).ne']; ring
  have e2 : ∀ i, α i * Real.log (α i / (∑ j, α j) * B) =
      α i * Real.log (p i) + α i * Real.log (α i / (∑ j, α j) * B / p i) := fun i => by
    have hpos : 0 < α i / (∑ j, α j) * B := mul_pos (div_pos (hα i) hL) hB0
    rw [Real.log_div hpos.ne' (hp i).ne']; ring
  simp only [e1, e2, Finset.sum_add_distrib] at h
  linarith

theorem factor_cost_shares {α p : I → ℝ} {B : ℝ} (hp : ∀ i, 0 < p i) (hB : B ≠ 0) (i : I) :
    p i * (α i / (∑ j, α j) * B / p i) / B = α i / ∑ j, α j := by
  field_simp [(hp i).ne']

theorem factor_budget [Nonempty I] {α p : I → ℝ} (hα : ∀ i, 0 < α i) (hp : ∀ i, 0 < p i)
    (B : ℝ) : ∑ i, p i * (α i / (∑ j, α j) * B / p i) = B := by
  have hL : 0 < ∑ j, α j := Finset.sum_pos (fun j _ => hα j) Finset.univ_nonempty
  have : ∀ i, p i * (α i / (∑ j, α j) * B / p i) = α i / (∑ j, α j) * B := fun i => by
    field_simp [(hp i).ne']
  simp only [this]
  rw [← Finset.sum_mul, ← Finset.sum_div, div_self hL.ne', one_mul]

alias share_optimal_1045 := ContingentOwnership.share_optimal
alias energy_opt_815 := EnergyAllocation.opt_exists
alias energy_shadow_815 := EnergyAllocation.shadow_optimal
alias labour_1006 := LabourEquilibrium.exists_unique_equilibrium

end FactorAllocation

#print axioms FactorAllocation.factor_optimal
#print axioms FactorAllocation.factor_cost_shares
#print axioms FactorAllocation.factor_budget
