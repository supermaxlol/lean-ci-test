/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import OperatorCapacityInvestment

/-!
# Firm production and investment choice (Stage 1558)

TEER roadmap 1517--1616, Milestone 35 (1557--1566), endogenous economic coordination, Stage 1558: `FirmProductionAndInvestmentChoice`.
Integrated stage in `workspace/drafts-1517-1616/`; integrated into the
formal library, and neighbouring stages are prose-cited only, not
imported. Roadmap requirement: Derive firms' production, factor demand, investment and retained earnings.

Overlap: landed `FirmSupply`, `CapacityReplacement` and `ContractsToProduction` already derive firm supply and replacement; this file is a bridge/interface layer joining retained-profit and replacement-gap accounting to the landed replacement path.

**Results.**

* `retainedProfit`
* `replacementGap`
* `replacement_covered_iff`
* `retained_add_investment`
* `underinvestment_NEGATIVE`
* `headline` (proof uses `OperatorCapacityInvestment.best_response_iff`)
* `witness_concrete`

The NEGATIVE and the concrete witness are among the results above.

**Supplied:** profit, investment, depreciation, capital, and the depreciation path quantities in the headline.
**Derived:** retained profit, the replacement gap, its threshold form, and the NEGATIVE.

**Built on.** `OperatorCapacityInvestment.best_response_iff`, used directly in the `headline` proof; the scalar quantity is linked to the existing quantity by hypothesis, not conjoined as a separate leg.

**Status: PARTIAL.** The stated layer above is complete as stated. Not
yet joined: the full canonical TEER state and transition, derivation of
the supplied quantities from earlier TEER stages, empirical measurement,
and integration with neighbouring stages.

**Not claimed.** No claim that the stated investment is profit-maximising, that factor prices clear, or that retained profit is liquid. Witness numbers are stated numbers, not measurements.
-/

namespace FirmProductionAndInvestmentChoice

noncomputable section

def retainedProfit (profit investment : ℝ) : ℝ := profit - investment

def replacementGap (investment depreciation capital : ℝ) : ℝ :=
  investment - depreciation * capital

theorem replacement_covered_iff (investment depreciation capital : ℝ) :
    0 ≤ replacementGap investment depreciation capital ↔
      depreciation * capital ≤ investment := by
  unfold replacementGap
  constructor <;> intro h <;> linarith

theorem retained_add_investment (profit investment : ℝ) :
    retainedProfit profit investment + investment = profit := by
  unfold retainedProfit; ring

/-- NEGATIVE: investment below depreciation leaves a negative
replacement gap even with positive profit; producing is not reproducing. -/
theorem underinvestment_NEGATIVE :
    replacementGap 5 (1 / 10) 100 = -5 ∧
    replacementGap 5 (1 / 10) 100 < 0 ∧ 0 < retainedProfit 50 5 := by
  unfold replacementGap retainedProfit; norm_num

theorem headline {J : Type*} [Fintype J] [DecidableEq J] {M c u : ℝ}
    (hM : 0 < M) (hw : 0 < c + u) {K : J → ℝ} (hK : ∀ i, 0 ≤ K i) (j : J)
    (hBR : ∀ y : ℝ, 0 ≤ y →
      OperatorCapacityInvestment.investPayoff M c u (Function.update K j y) j ≤
        OperatorCapacityInvestment.investPayoff M c u K j) :
    retainedProfit M ((c + u) * ∑ i, K i) ≤ 0 ∨
      (0 < K j ∧ M * (∑ i ∈ Finset.univ.erase j, K i) = (c + u) * (∑ i, K i) ^ 2) := by
  have h := (OperatorCapacityInvestment.best_response_iff hM hw hK j).mp hBR
  rcases h with ⟨-, hle⟩ | h2
  · left
    unfold retainedProfit
    linarith
  · exact Or.inr h2


theorem witness_concrete :
    retainedProfit 4 ((1 / 2 + 1 / 2) *
        ∑ i, (![1, 1] : Fin 2 → ℝ) i) ≤ 0 ∨
      (0 < (![1, 1] : Fin 2 → ℝ) 0 ∧
        4 * (∑ i ∈ Finset.univ.erase (0 : Fin 2),
          (![1, 1] : Fin 2 → ℝ) i) =
          (1 / 2 + 1 / 2) * (∑ i, (![1, 1] : Fin 2 → ℝ) i) ^ 2) ∧
    retainedProfit 4 2 = 2 ∧
    replacementGap 10 (1 / 10) 100 = 0 := by
  have herase : (∑ i ∈ Finset.univ.erase (0 : Fin 2),
      (![1, 1] : Fin 2 → ℝ) i) = 1 := by
    have hset : Finset.univ.erase (0 : Fin 2) = {1} := by decide
    rw [hset]
    simp
  have hBR : ∀ y : ℝ, 0 ≤ y →
      OperatorCapacityInvestment.investPayoff 4 (1 / 2) (1 / 2)
          (Function.update (![1, 1] : Fin 2 → ℝ) 0 y) 0 ≤
        OperatorCapacityInvestment.investPayoff 4 (1 / 2) (1 / 2)
          (![1, 1] : Fin 2 → ℝ) 0 := by
    have hiff := OperatorCapacityInvestment.best_response_iff
      (M := 4) (c := 1 / 2) (u := 1 / 2)
      (K := (![1, 1] : Fin 2 → ℝ)) (by norm_num) (by norm_num)
      (by intro i; fin_cases i <;> norm_num) 0
    refine hiff.mpr (Or.inr ⟨by norm_num, ?_⟩)
    rw [herase]
    norm_num [Fin.sum_univ_two]
  have h := headline (J := Fin 2) (M := 4) (c := 1 / 2) (u := 1 / 2)
    (K := (![1, 1] : Fin 2 → ℝ)) (by norm_num) (by norm_num)
    (by intro i; fin_cases i <;> norm_num) 0 hBR
  rcases h with h | h
  · exact Or.inl h
  · refine Or.inr ⟨h, ?_, ?_⟩
    · unfold retainedProfit; norm_num
    · unfold replacementGap; norm_num

#print axioms FirmProductionAndInvestmentChoice.retainedProfit
#print axioms FirmProductionAndInvestmentChoice.replacementGap
#print axioms FirmProductionAndInvestmentChoice.replacement_covered_iff
#print axioms FirmProductionAndInvestmentChoice.retained_add_investment
#print axioms FirmProductionAndInvestmentChoice.underinvestment_NEGATIVE
#print axioms FirmProductionAndInvestmentChoice.headline
#print axioms FirmProductionAndInvestmentChoice.witness_concrete

end

end FirmProductionAndInvestmentChoice
