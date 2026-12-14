/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import Mathlib
import BeliefComplete
import HeteroFailurePricing

/-!
# Heterogeneous beliefs in decisions and prices (Stage 1043)

Households own shares `θ i` of output (`∑ θ = 1`) and believe state `s` has probability
`π i s`. Stage 597 prices state claims at `π̄ s / Y s`, with `π̄ s = ∑ θ i π i s` the
wealth-weighted average belief.

* `pibar_common`: when every household holds the same belief, the average belief is that belief.
* `pibar_between`: the average belief of each state lies between the smallest and largest
  individual belief.
* `beliefs_move_prices` (NEGATIVE for price invariance): two belief profiles with the same
  output but different average beliefs give different prices. Prices carry beliefs, not only
  fundamentals.
* `wealth_moves_prices`: shifting wealth toward households who find a state more likely raises
  its average belief, hence its price.

Built on earlier stages: Stage 597's `representative` (`representative_597`) and `clears`
(`clears_597`): with log utility and complete claims, prices are those of one household holding
the average belief. Stage 602's `worst_overweight` (`failure_premium_602`): with incomplete
markets and any beliefs, every holder prices joint failure at a premium.

**Not claimed here.** Learning, or how beliefs change with information (Programme 2). Belief
heterogeneity with incomplete markets beyond Stage 602's pricing result.
-/

namespace BeliefPrices

open Finset BigOperators

variable {I S : Type*} [Fintype I]

/-- The wealth-weighted average belief. -/
def pibar (θ : I → ℝ) (π : I → S → ℝ) (s : S) : ℝ := ∑ i, θ i * π i s

theorem pibar_common {θ : I → ℝ} (hθ : ∑ i, θ i = 1) (p : S → ℝ) (s : S) :
    pibar θ (fun _ => p) s = p s := by
  simp [pibar, ← Finset.sum_mul, hθ]

theorem pibar_between {θ : I → ℝ} (hθ0 : ∀ i, 0 ≤ θ i) (hθ : ∑ i, θ i = 1) {π : I → S → ℝ}
    {s : S} {lo hi : ℝ} (hlo : ∀ i, lo ≤ π i s) (hhi : ∀ i, π i s ≤ hi) :
    lo ≤ pibar θ π s ∧ pibar θ π s ≤ hi := by
  constructor
  · calc lo = ∑ i, θ i * lo := by rw [← Finset.sum_mul, hθ, one_mul]
      _ ≤ pibar θ π s := Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hlo i) (hθ0 i)
  · calc pibar θ π s ≤ ∑ i, θ i * hi :=
          Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hhi i) (hθ0 i)
      _ = hi := by rw [← Finset.sum_mul, hθ, one_mul]

/-- The price of the claim on state `s`, Stage 597's form. -/
noncomputable def price (θ : I → ℝ) (π : I → S → ℝ) (Y : S → ℝ) (s : S) : ℝ :=
  pibar θ π s / Y s

theorem beliefs_move_prices {θ : I → ℝ} {π π' : I → S → ℝ} {Y : S → ℝ} {s : S} (hY : 0 < Y s)
    (h : pibar θ π s ≠ pibar θ π' s) : price θ π Y s ≠ price θ π' Y s := by
  unfold price
  intro he
  exact h (by field_simp at he; linarith)

theorem wealth_moves_prices {π : I → S → ℝ} {Y : S → ℝ} {s : S} (hY : 0 < Y s) {θ θ' : I → ℝ}
    (h : pibar θ π s < pibar θ' π s) : price θ π Y s < price θ' π Y s :=
  div_lt_div_of_pos_right h hY

/-- Stage 597: prices are those of a representative household with the average belief. -/
alias representative_597 := BeliefComplete.representative
/-- Stage 597: the average-belief prices clear every state. -/
alias clears_597 := BeliefComplete.clears
/-- Stage 602: failure is priced at a premium whatever the beliefs. -/
alias failure_premium_602 := HeteroFailurePricing.worst_overweight

end BeliefPrices

#print axioms BeliefPrices.pibar_common
#print axioms BeliefPrices.pibar_between
#print axioms BeliefPrices.beliefs_move_prices
#print axioms BeliefPrices.wealth_moves_prices
#print axioms BeliefPrices.representative_597
#print axioms BeliefPrices.clears_597
#print axioms BeliefPrices.failure_premium_602
