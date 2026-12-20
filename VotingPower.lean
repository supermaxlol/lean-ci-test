/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import Mathlib
import MedianStrategyProof
import HalfWeightTie
import ShareWeightedVoting
import SincereVoting
import TieRule

/-!
# Voting power rules (Stage 1081)

Members `i` hold weights `w i ≥ 0` with total `W`. A coalition `S` is decisive under quota `q`
when its weight exceeds `q W`.

* `quota_proper`: with `q ≥ 1/2`, two disjoint coalitions are never both decisive. The rule never
  approves an action and its opposite.
* `single_decisive_iff`: one member decides alone exactly when its weight exceeds `q W`.
* `complement_blocks`: with `q ≥ 1/2`, if `S` is not decisive at majority then its complement
  holds at least half the weight.
* `decisive_mono`: adding members never makes a decisive coalition lose.

**Built on earlier stages.** The weighted median is strategy-proof (Stage 755,
`median_strategyproof_755`); a tie at exactly half the weight is needed for several undefeated
outcomes (Stage 773, `tie_needed_773`); the share-weighted rule never changes (Stage 891,
`share_rule_891`); sincere voting loses nothing (Stage 890, `rule_frozen_890`); ties are broken by
the lowest undefeated option (Stage 667, `lowest_undefeated_667`).

**Not claimed here.** Power indices (Shapley-Shubik, Banzhaf) are not computed.
-/

noncomputable section
open scoped BigOperators

namespace VotingPower

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Weight of a coalition. -/
def weight (w : ι → ℝ) (S : Finset ι) : ℝ := ∑ i ∈ S, w i

def Decisive (w : ι → ℝ) (q : ℝ) (S : Finset ι) : Prop := q * weight w Finset.univ < weight w S

theorem quota_proper {w : ι → ℝ} (hw : ∀ i, 0 ≤ w i) {q : ℝ} (hq : 1 / 2 ≤ q) {S T : Finset ι}
    (hST : Disjoint S T) : ¬ (Decisive w q S ∧ Decisive w q T) := by
  rintro ⟨hS, hT⟩
  unfold Decisive weight at *
  have h1 : ∑ i ∈ S ∪ T, w i = ∑ i ∈ S, w i + ∑ i ∈ T, w i := Finset.sum_union hST
  have h2 : ∑ i ∈ S ∪ T, w i ≤ ∑ i, w i :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun i _ _ => hw i
  have h3 : 0 ≤ ∑ i, w i := Finset.sum_nonneg fun i _ => hw i
  nlinarith

omit [DecidableEq ι] in
theorem single_decisive_iff (w : ι → ℝ) (q : ℝ) (i : ι) :
    Decisive w q {i} ↔ q * weight w Finset.univ < w i := by
  simp [Decisive, weight]

theorem complement_blocks {w : ι → ℝ} {S : Finset ι} (h : ¬ Decisive w (1 / 2) S) :
    1 / 2 * weight w Finset.univ ≤ weight w Sᶜ := by
  unfold Decisive weight at *
  push Not at h
  have := Finset.sum_add_sum_compl S w
  linarith

omit [DecidableEq ι] in
theorem decisive_mono {w : ι → ℝ} (hw : ∀ i, 0 ≤ w i) {q : ℝ} {S T : Finset ι} (hST : S ⊆ T)
    (hS : Decisive w q S) : Decisive w q T := by
  unfold Decisive weight at *
  exact lt_of_lt_of_le hS (Finset.sum_le_sum_of_subset_of_nonneg hST fun i _ _ => hw i)

alias median_strategyproof_755 := MedianStrategyProof.rmed_strategyproof
alias tie_needed_773 := HalfWeightTie.tie_needed
alias share_rule_891 := ShareWeightedVoting.share_rule_frozen
alias rule_frozen_890 := SincereVoting.rule_frozen
alias lowest_undefeated_667 := TieRule.lowest_undefeated

/-- Connect witness (Stage 1081): `quota_proper` at weights `![3, 1, 1]`,
quota `1 / 2`: coalition `{0}` is decisive, and it and `{1, 2}` are not both
decisive. -/
theorem witness_quota_proper :
    Decisive ![3, 1, 1] (1 / 2) {0} ∧
      ¬ (Decisive ![3, 1, 1] (1 / 2) {0} ∧ Decisive ![3, 1, 1] (1 / 2) {1, 2}) := by
  refine ⟨?_, quota_proper (fun i => by fin_cases i <;> norm_num) (by norm_num)
    (by decide)⟩
  norm_num [Decisive, weight, Fin.sum_univ_three]

/-- Connect NEGATIVE (Stage 1081): dropping the named hypothesis `hq`
(`1 / 2 ≤ q`) in the same kind of model breaks `quota_proper`: at quota
`1 / 4` with weights `![2, 2]`, both disjoint singletons are decisive. -/
theorem quota_proper_NEGATIVE :
    Decisive ![2, 2] (1 / 4) {0} ∧ Decisive ![2, 2] (1 / 4) {1} := by
  constructor <;> norm_num [Decisive, weight, Fin.sum_univ_two]

end VotingPower

#print axioms VotingPower.quota_proper
#print axioms VotingPower.single_decisive_iff
#print axioms VotingPower.complement_blocks
#print axioms VotingPower.decisive_mono
#print axioms VotingPower.witness_quota_proper
#print axioms VotingPower.quota_proper_NEGATIVE
