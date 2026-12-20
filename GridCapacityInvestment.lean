/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed

**Batch F hollow audit.** PARTIAL. Short-run equilibrium is constructed for a strict bottleneck. Other results assume a supplied ShortRun record, including clearing and complementary slackness. Long-run capacity choice is OPEN here.
 Slack free first conjunct is a supplied ShortRun field projection. It is a plain lemma, not a result.

-/
import EnergySupplyInvestment

/-!
# Grid, cooling and network capacity: who earns the bottleneck rent (Stage 1135)

Stage 1134 priced energy. Compute also needs grid connection, cooling and network capacity, each
held by its own owners. Here every input is a capacity with its own price, and the markets for
all of them clear together.

Setting: inputs `k` (hardware, energy, grid, cooling, network, measured so that a unit of
compute needs one unit of each) with capacities `X k > 0` fixed for the period. Input prices
`w k ≥ 0`. Compute firms have constant returns and buy one unit of each input per unit of
output. Buyers spend `M > 0`, so they buy `M / p` units. Input markets clear in the usual way:
use is at most capacity, and an input with unused capacity has price zero.

* `zero_profit`: the price of compute is the sum of input prices.
* `bottleneck`: output equals the smallest capacity, and some input's capacity binds.
* `slack_free`: an input with unused capacity has price zero, so its owners earn
  nothing. Adding capacity where it does not bind has no return.
* `slack_input_takes_rent_NEGATIVE` (NEGATIVE): with every other `ShortRun` field kept and
  complementary slackness dropped, a slack input takes half of spending and the strict
  bottleneck does not take all of it. Complementary slackness cannot be dropped.
* `unique_bottleneck`: when one input has strictly the smallest capacity, its owners receive all
  of buyers' spending `M`, every other input earns nothing, and the price of compute is
  `M / X k0`.
* `exists_equilibrium`: that allocation is an equilibrium.
* `bottleneck_pays_iff`: adding capacity to the bottleneck pays exactly when `M / X k0` beats
  the input's holding cost.
* `composition_bottleneck_markets`: at a strict bottleneck, the same price and quantity
  clear Stage 1134's general market, form Stage 1133's short-run equilibrium with the
  bottleneck as the fixed stock, and make the bottleneck capacity Stage 1125's optimal
  holding when its holding cost is below the bottleneck price.

**Built on.** Stage 1134 (`EnergySupplyInvestment.long_run_general`), Stage 1133
(`ComputeDemandClearing.ShortRunEq` and `short_run_full`), and Stage 1125
(`ComputeInvestment.hardware_optimal`). All three are applied in
`composition_bottleneck_markets` at the strict bottleneck. Stage 205 is not imported or
applied here. Its `min` of inputs is context only.

**Status: PARTIAL.** Short run with given capacities; capacities are chosen in the long run in
Stage 1136. With ties between bottlenecks the split of the rent among them is not pinned.

**Not claimed.** Any number about real grids, cooling or networks.
-/

namespace GridCapacityInvestment

open scoped BigOperators
open Finset

variable {ι : Type*} [Fintype ι]

/-- Clearing of compute and of every input market. -/
structure ShortRun (X : ι → ℝ) (M p Q : ℝ) (w : ι → ℝ) : Prop where
  p_pos : 0 < p
  Q_nonneg : 0 ≤ Q
  w_nonneg : ∀ k, 0 ≤ w k
  within : ∀ k, Q ≤ X k
  slack : ∀ k, Q < X k → w k = 0
  firm : ∀ Q', 0 ≤ Q' → (p - ∑ k, w k) * Q' ≤ (p - ∑ k, w k) * Q
  demand : Q = M / p

variable {X : ι → ℝ} {M p Q : ℝ} {w : ι → ℝ}

/-- **The price of compute is the sum of input prices.** -/
theorem zero_profit (hM : 0 < M) (E : ShortRun X M p Q w) : p = ∑ k, w k := by
  have hQ : 0 < Q := by rw [E.demand]; exact div_pos hM E.p_pos
  rcases lt_trichotomy p (∑ k, w k) with h | h | h
  · have := E.firm 0 le_rfl; nlinarith
  · exact h
  · have := E.firm (Q + 1) (by linarith); nlinarith

/-- **An input with unused capacity earns nothing.** -/
theorem slack_free (E : ShortRun X M p Q w) {k : ι} (hk : Q < X k) :
    w k = 0 ∧ w k * X k = 0 := by
  have := E.slack k hk; exact ⟨this, by rw [this, zero_mul]⟩

/-- **Some capacity binds, and output is the smallest capacity.** -/
theorem bottleneck (hM : 0 < M) (E : ShortRun X M p Q w) :
    ∃ k, Q = X k ∧ ∀ j, Q ≤ X j := by
  by_contra hno
  push Not at hno
  have hall : ∀ k, w k = 0 := fun k => E.slack k (lt_of_le_of_ne (E.within k) (fun h => by
    obtain ⟨j, hj⟩ := hno k h; linarith [E.within j]))
  have := zero_profit hM E
  simp [hall] at this
  exact E.p_pos.ne' this

/-- **One strict bottleneck takes all spending.** -/
theorem unique_bottleneck (hM : 0 < M) (E : ShortRun X M p Q w) {k0 : ι}
    (hk0 : ∀ j, j ≠ k0 → X k0 < X j) :
    Q = X k0 ∧ (∀ j, j ≠ k0 → w j = 0) ∧ w k0 = p ∧ p = M / X k0 ∧ w k0 * X k0 = M := by
  classical
  obtain ⟨k, hk, -⟩ := bottleneck hM E
  have hQ : Q = X k0 := by
    by_contra hne
    have hlt : Q < X k0 := lt_of_le_of_ne (E.within k0) hne
    by_cases hkk : k = k0
    · exact hne (hkk ▸ hk)
    · have := hk0 k hkk; rw [← hk] at this; linarith
  have hothers : ∀ j, j ≠ k0 → w j = 0 := fun j hj => E.slack j (hQ ▸ hk0 j hj)
  have hsum : ∑ k, w k = w k0 := by
    rw [← sum_erase_add _ _ (mem_univ k0), sum_eq_zero, zero_add]
    intro j hj; exact hothers j (ne_of_mem_erase hj)
  have hw : w k0 = p := by rw [← hsum]; exact (zero_profit hM E).symm
  have hX : 0 < X k0 := by rw [← hQ, E.demand]; exact div_pos hM E.p_pos
  have hp : p = M / X k0 := by
    have := E.demand; rw [hQ, eq_div_iff E.p_pos.ne'] at this
    rw [eq_div_iff hX.ne']; linarith
  refine ⟨hQ, hothers, hw, hp, ?_⟩
  rw [hw, hp]; field_simp

/-- **The bottleneck allocation is an equilibrium.** -/
theorem exists_equilibrium [DecidableEq ι] (hM : 0 < M) {k0 : ι} (hX : ∀ k, 0 < X k)
    (hk0 : ∀ j, j ≠ k0 → X k0 < X j) :
    ShortRun X M (M / X k0) (X k0) (fun k => if k = k0 then M / X k0 else 0) := by
  have hp : 0 < M / X k0 := div_pos hM (hX k0)
  have hsum : ∑ k, (if k = k0 then M / X k0 else 0) = M / X k0 := by simp
  refine ⟨hp, (hX k0).le, fun k => by split_ifs <;> [exact hp.le; exact le_rfl], fun k => ?_,
    fun k hk => ?_, fun Q' _ => by rw [hsum]; simp, by field_simp⟩
  · by_cases h : k = k0
    · rw [h]
    · exact (hk0 k h).le
  · simp only [ite_eq_right_iff]; rintro rfl; exact absurd hk (lt_irrefl _)

/-- **Adding bottleneck capacity pays exactly when its price beats the holding cost.** -/
theorem bottleneck_pays_iff {M Xk u : ℝ} (hX : 0 < Xk) : u < M / Xk ↔ u * Xk < M := by
  rw [lt_div_iff₀ hX]

/-- **Composition at a strict bottleneck.** One price and one quantity
join four statements. This stage gives `Q = X k0`, `p = M / X k0` and
rent `M` to the bottleneck owners. Stage 1134 then reads `(p, Q)` as a
general market clearing at unit cost `M / X k0` against demand `M / x`.
Stage 1133 reads it as a short-run equilibrium with fixed stock `X k0`
and other-input cost `M / X k0`. Stage 1125 says holding exactly
`X k0` is optimal at that price when the holding cost `u` is below it. -/
theorem composition_bottleneck_markets (hM : 0 < M) (E : ShortRun X M p Q w)
    {k0 : ι} (hk0 : ∀ j, j ≠ k0 → X k0 < X j)
    {u : ℝ} (hu : 0 ≤ u) (hup : u < M / X k0) :
    Q = X k0 ∧ w k0 * X k0 = M ∧ p = M / X k0 ∧
      EnergySupplyInvestment.LongRunEqD (M / X k0) (fun x : ℝ => M / x) p Q ∧
      ComputeDemandClearing.ShortRunEq (M / X k0) (X k0) M p Q ∧
      p = M / X k0 ∧ Q = X k0 ∧
      (∀ h, 0 ≤ h → ComputeInvestment.value (M / X k0) u (X k0) h ≤
        ComputeInvestment.value (M / X k0) u (X k0) (X k0)) ∧
      (0 < u → ∀ h, 0 ≤ h →
        ComputeInvestment.value (M / X k0) u (X k0) h =
          ComputeInvestment.value (M / X k0) u (X k0) (X k0) → h = X k0) := by
  obtain ⟨hQ, -, -, hp, hrent⟩ := unique_bottleneck hM E hk0
  have hXk : 0 < X k0 := by
    rw [← hQ, E.demand]
    exact div_pos hM E.p_pos
  have hc : 0 < M / X k0 := div_pos hM hXk
  have h1134 : EnergySupplyInvestment.LongRunEqD (M / X k0)
      (fun x : ℝ => M / x) p Q := by
    refine (EnergySupplyInvestment.long_run_general (D := fun x : ℝ => M / x)
      hc (fun x hx => div_pos hM hx)).mpr ⟨hp, ?_⟩
    show Q = M / (M / X k0)
    rw [hQ, div_div_eq_mul_div, mul_div_cancel_left₀ _ hM.ne']
  have hrecord : ComputeDemandClearing.ShortRunEq (M / X k0) (X k0) M p Q :=
    ⟨E.p_pos, E.Q_nonneg, hQ.le, fun Q' _ _ => by rw [hp]; simp, E.demand⟩
  have h1133 : p = M / X k0 ∧ Q = X k0 := by
    refine (ComputeDemandClearing.short_run_full hc hXk ?_).mp hrecord
    rw [div_mul_cancel₀ M hXk.ne']
  have h1125 := ComputeInvestment.hardware_optimal (B := X k0) hu hup
  exact ⟨hQ, hrent, hp, h1134, hrecord, h1133.1, h1133.2, h1125.1, h1125.2⟩

/-- **NEGATIVE: without complementary slackness a slack input takes rent.**
Two inputs. Capacities are `1` and `2`. Spending is `1`. Output is `1`. Price is `1`.
Each input price is `1 / 2`.
Every `ShortRun` field holds except complementary slackness.
The second input is slack but its price is `1 / 2`, not zero.
So the strict bottleneck does not receive all spending. -/
theorem slack_input_takes_rent_NEGATIVE :
    0 < (1 : ℝ) ∧
      (∀ j : Fin 2, j ≠ 0 →
        (fun k : Fin 2 => if k = 0 then (1 : ℝ) else 2) 0 <
          (fun k : Fin 2 => if k = 0 then (1 : ℝ) else 2) j) ∧
      0 < (1 : ℝ) ∧ 0 ≤ (1 : ℝ) ∧
      (∀ k : Fin 2, 0 ≤ (fun _ : Fin 2 => (1 / 2 : ℝ)) k) ∧
      (∀ k : Fin 2, (1 : ℝ) ≤ (fun k : Fin 2 => if k = 0 then (1 : ℝ) else 2) k) ∧
      (∀ Q' : ℝ, 0 ≤ Q' →
        ((1 : ℝ) - ∑ k, (fun _ : Fin 2 => (1 / 2 : ℝ)) k) * Q' ≤
          ((1 : ℝ) - ∑ k, (fun _ : Fin 2 => (1 / 2 : ℝ)) k) * 1) ∧
      (1 : ℝ) = 1 / 1 ∧
      ¬ (∀ k : Fin 2, (1 : ℝ) <
          (fun k : Fin 2 => if k = 0 then (1 : ℝ) else 2) k →
        (fun _ : Fin 2 => (1 / 2 : ℝ)) k = 0) ∧
      ¬ ((1 : ℝ) = (fun k : Fin 2 => if k = 0 then (1 : ℝ) else 2) 0 ∧
        (∀ j : Fin 2, j ≠ 0 → (fun _ : Fin 2 => (1 / 2 : ℝ)) j = 0) ∧
        (fun _ : Fin 2 => (1 / 2 : ℝ)) 0 = 1 ∧
        (1 : ℝ) = 1 / (fun k : Fin 2 => if k = 0 then (1 : ℝ) else 2) 0 ∧
        (fun _ : Fin 2 => (1 / 2 : ℝ)) 0 *
          (fun k : Fin 2 => if k = 0 then (1 : ℝ) else 2) 0 = 1) := by
  have hsum : ∑ k : Fin 2, (fun _ : Fin 2 => (1 / 2 : ℝ)) k = 1 := by
    norm_num [Finset.sum_fin_eq_sum_range, Finset.sum_range_succ]
  refine ⟨by norm_num, ?_, by norm_num, by norm_num, fun _ => by norm_num, ?_,
    ?_, by norm_num, ?_, ?_⟩
  · intro j hj
    fin_cases j
    · exact absurd rfl hj
    · norm_num
  · intro k
    fin_cases k <;> norm_num
  · intro Q' _
    rw [hsum]
    norm_num
  · intro hslack
    have h1 := hslack 1 (by norm_num)
    norm_num at h1
  · intro huniq
    have h1 := huniq.2.1 1 (by decide)
    norm_num at h1

end GridCapacityInvestment

#print axioms GridCapacityInvestment.zero_profit
#print axioms GridCapacityInvestment.slack_free
#print axioms GridCapacityInvestment.bottleneck
#print axioms GridCapacityInvestment.unique_bottleneck
#print axioms GridCapacityInvestment.exists_equilibrium
#print axioms GridCapacityInvestment.bottleneck_pays_iff
#print axioms GridCapacityInvestment.composition_bottleneck_markets
#print axioms GridCapacityInvestment.slack_input_takes_rent_NEGATIVE
