/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Shehzad Ahmed
-/
import CoordinationLockIn
import WelfareComparison
import CRRAMultiplicity

/-!
# Welfare and selection ranking under multiplicity (Stage 1727)

Separate draft in `drafts-1667-closure/`; not integrated into the
formal library and not published. Stage 1652 proved multiplicity
by regime and named selection and welfare ranking across regimes
as not claimed; Stage 1709 left joint-tuple uniqueness open. This
stage proves the ranking that does exist inside one multiplicity
regime, and proves that no criterion-free ranking exists across
regimes.

**Headline.** In the Stage 1305 coordination regime, all-stay and
all-leave are both equilibria, and all-leave **strictly
Pareto-dominates** all-stay in payoffs (every agent strictly
better), hence also ranks strictly higher under the utilitarian
sum of payoffs (`pareto_ranked_multiplicity`, composing Stage 1305
`CoordinationLockIn.two_equilibria`). So multiplicity here is
ranked: the welfare-superior equilibrium is identified, and
all-stay is an equilibrium that is Pareto-dominated by another
equilibrium. What ranking does not give is selection: Stage 1305
`no_individual_escape` is the reason the dominated equilibrium
persists, and no dynamics selecting all-leave is derived here.

**Kill criterion applied.** Ranking equilibria of the joint
Stage 1656 tuple would need a welfare criterion over that tuple
(weights, aggregation, or a Pareto order on its coordinates) that
the base does not supply; adding it as a new supplied field and
conjoining it with the coordination ranking would manufacture a
selection theorem. Per the kill criterion this stage labels the
joint-tuple ranking PARTIAL and stops; the coordination ranking
stands in its own regime, unjoined.

**Supplied vs derived.**

| Object | Status in this stage |
| --- | --- |
| Coordination values `vA`, `exitCost`, `vB`, lone-switcher and full-coordination inequalities | Supplied (Stage 1305 hypotheses) |
| Pareto criterion, and utilitarian sum as second criterion | Chosen explicitly in this stage; not derived from primitives |
| Both equilibria, strict Pareto ranking, strict sum ranking | Derived |
| Selection dynamics reaching all-leave; ranking of joint-tuple equilibria; criterion-free ranking across regimes | Not claimed; last is false, see NEGATIVE |

**NEGATIVE.** `no_criterion_free_ranking_NEGATIVE` (Stage 1299
`WelfareComparison.no_general_ranking` composed): one exhibit
where the interest-free arm Pareto-dominates and one where the
debt arm Pareto-dominates, so no general ranking of regimes exists
without conditions. `selection_not_canonical_NEGATIVE` (Stage 1283
composed): the scalar zero predicate does not canonically select
a price, so selection cannot be read off multiplicity alone.

**Non-vacuity.** `witness_concrete`: Stage 1305 witness, three
agents, payoffs `10` at all-stay against `13` at all-leave, both
equilibria, sum ranking `30 < 39`.

**Status: PARTIAL (BRIDGE).** Ranked multiplicity is proved inside
the coordination regime under an explicit criterion; selection and
joint-tuple ranking remain open, and cross-regime ranking without
a criterion is disproved.
-/

namespace WelfareSelectionMultiplicityRanking

/-- **Headline (BRIDGE).** Ranked multiplicity: all-stay and
all-leave are both equilibria, all-leave strictly Pareto-dominates
all-stay, and the payoff sum ranks all-leave strictly higher. -/
theorem pareto_ranked_multiplicity {I : Type*} [Fintype I]
    [Nonempty I] [DecidableEq I] (vA exitCost : ℝ) (vB : ℕ → ℝ)
    (hcost : 0 ≤ exitCost) (hlone : vB 1 - exitCost ≤ vA)
    (hfull : vA < vB (Fintype.card I) - exitCost) :
    CoordinationLockIn.Equilibrium (I := I) vA exitCost vB (fun _ => false) ∧
    CoordinationLockIn.Equilibrium (I := I) vA exitCost vB (fun _ => true) ∧
    WelfareComparison.ParetoDominates (ι := I)
      (CoordinationLockIn.payoff (I := I) vA exitCost vB (fun _ => true))
      (CoordinationLockIn.payoff (I := I) vA exitCost vB (fun _ => false)) ∧
    (∑ i, CoordinationLockIn.payoff (I := I) vA exitCost vB (fun _ => false) i)
      < ∑ i, CoordinationLockIn.payoff (I := I) vA exitCost vB (fun _ => true) i := by
  obtain ⟨hstay, hleave, hbetter, -⟩ :=
    CoordinationLockIn.two_equilibria vA exitCost vB hcost hlone hfull
  refine ⟨hstay, hleave, ⟨fun i => (hbetter i).le, ?_⟩, ?_⟩
  · exact ⟨Classical.arbitrary I, hbetter (Classical.arbitrary I)⟩
  · exact Finset.sum_lt_sum (s := (Finset.univ : Finset I))
      (f := CoordinationLockIn.payoff (I := I) vA exitCost vB (fun _ => false))
      (g := CoordinationLockIn.payoff (I := I) vA exitCost vB (fun _ => true))
      (fun i _ => (hbetter i).le)
      ⟨Classical.arbitrary I, Finset.mem_univ _,
        hbetter (Classical.arbitrary I)⟩

/-- **NEGATIVE.** No criterion-free ranking of regimes: Stage 1299
exhibits Pareto dominance in both directions. -/
theorem no_criterion_free_ranking_NEGATIVE :
    WelfareComparison.ParetoDominates
        WelfareComparison.exhibitR0Consumption
        WelfareComparison.exhibitR1Consumption ∧
      WelfareComparison.ParetoDominates
        WelfareComparison.exhibitDebtConsumption
        WelfareComparison.exhibitNoSubscriptionConsumption :=
  ⟨WelfareComparison.no_general_ranking.1,
    WelfareComparison.no_general_ranking.2.1⟩

/-- **NEGATIVE.** Multiplicity alone does not select: the
Stage 1283 scalar zero predicate has no canonical selected price. -/
theorem selection_not_canonical_NEGATIVE :
    ¬ ∃! p : ℝ, 0 < p ∧ CRRAMultiplicity.exhibitExcess p = 0 :=
  CRRAMultiplicity.selection_not_canonical

/-- **Non-vacuity witness.** Stage 1305 numbers: both equilibria,
payoffs `10` against `13`, sum ranking `30 < 39`. -/
theorem witness_concrete :
    CoordinationLockIn.Equilibrium (I := Fin 3) 10 1
        (fun m => 8 + 2 * (m : ℝ)) (fun _ => false) ∧
    CoordinationLockIn.Equilibrium (I := Fin 3) 10 1
        (fun m => 8 + 2 * (m : ℝ)) (fun _ => true) ∧
    (∀ i : Fin 3, CoordinationLockIn.payoff 10 1
        (fun m => 8 + 2 * (m : ℝ)) (fun _ => false) i = 10) ∧
    (∀ i : Fin 3, CoordinationLockIn.payoff 10 1
        (fun m => 8 + 2 * (m : ℝ)) (fun _ => true) i = 13) ∧
    (∑ i : Fin 3, CoordinationLockIn.payoff 10 1
        (fun m => 8 + 2 * (m : ℝ)) (fun _ => false) i)
      < ∑ i : Fin 3, CoordinationLockIn.payoff 10 1
        (fun m => 8 + 2 * (m : ℝ)) (fun _ => true) i := by
  obtain ⟨hstay, hleave, h10, h13, -⟩ :=
    CoordinationLockIn.coordination_witness
  refine ⟨hstay, hleave, h10, h13, ?_⟩
  simp_rw [h10, h13]
  norm_num [Finset.sum_const, Finset.card_univ]

end WelfareSelectionMultiplicityRanking

#print axioms
  WelfareSelectionMultiplicityRanking.pareto_ranked_multiplicity
#print axioms
  WelfareSelectionMultiplicityRanking.no_criterion_free_ranking_NEGATIVE
#print axioms
  WelfareSelectionMultiplicityRanking.selection_not_canonical_NEGATIVE
#print axioms WelfareSelectionMultiplicityRanking.witness_concrete
