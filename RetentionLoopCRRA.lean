/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import BellmanConcave
import CRRAValueIteration

/-!
# The retention vote inside the infinite loop, for CRRA households (Stage 1115)

Stage 757 (`BellmanConcave.loop_vote`) shows that inside the loop the median retention rate is
strategy-proof and undefeated, once the period utility and the continuation value are concave
and continuous. Stage 745 left open where a concave continuation value comes from for CRRA
`γ ≠ 1` on a continuum of wealth levels. Stage 768 (`CRRAValueIteration`) answers that: the
Bellman equation of the CRRA saver has the solution `v* W = A* W^{1-γ}/(1-γ)`, value iteration
converges to it from every start in a band, it is the only fixed point there, and it is concave.

**Results.**
* `hom_continuousOn`: `A W^{1-γ}/(1-γ)` is continuous on `W > 0`.
* `value_concave_continuous`: the CRRA saver's value `v*` is concave and continuous on `W > 0`,
  solves the Bellman equation, and is the limit of value iteration from every start in a band.
* `crra_loop_vote`: with CRRA period utility and the continuation value `v*`, the weighted median
  of the households' ideal retention rates is undefeated by majority, and no household gains by
  misreporting its ideal rate.

**What this closes.** Stage 745's remaining open item: convergence of value iteration for CRRA
`γ ≠ 1` on a continuum of states, and its use inside the loop vote.

**Built on.** Stage 757 (`loop_vote`), Stage 768 (`hom`, `hom_concave`, `bellman`,
`value_iteration`, `Astar_pos`), Stage 745 (the CRRA retention setting).

Status: **PROVED.**

**Not claimed here.** That the payouts inside the loop are affine in the rate is assumed, as in
Stages 745 and 757. Strategic voting beyond misreporting one's own ideal rate. Infinitely many
shock values.
-/

noncomputable section
open scoped BigOperators
open scoped Classical
open Set Filter Topology

namespace RetentionLoopCRRA

open CRRAValueIteration

theorem hom_continuousOn (γ A : ℝ) : ContinuousOn (hom γ A) (Ioi 0) := by
  unfold hom
  refine ((continuousOn_const.mul ?_).div_const _)
  exact continuousOn_id.rpow_const fun x hx => Or.inl (ne_of_gt hx)

variable {J : Type*} [Fintype J] {γ β R : ℝ} {p ρ : J → ℝ}

/-- **The CRRA saver's value.** `v*` solves the Bellman equation, is the limit of value
iteration from every start in a band, and is concave and continuous on `W > 0`. -/
theorem value_concave_continuous (H : CRRAValueIteration.Hyp γ β R p ρ) :
    let v := hom γ (Astar γ (kap γ β R p ρ))
    ConcaveOn ℝ (Ioi 0) v ∧ ContinuousOn v (Ioi 0) ∧
      (∀ W, 0 < W → T γ β R p ρ v W = v W) ∧
      ∀ {lo hi : ℝ}, 0 < lo → 0 < hi → ∀ {v0 : ℝ → ℝ},
        (∀ x, 0 < x → hom γ lo x ≤ v0 x) → (∀ x, 0 < x → v0 x ≤ hom γ hi x) →
        ∀ W, 0 < W → Tendsto (fun n => (T γ β R p ρ)^[n] v0 W) atTop (𝓝 (v W)) := by
  intro v
  refine ⟨hom_concave H.hγ H.hγ1 (Astar_pos H.hγ (kap_pos H) H.hκ).le, hom_continuousOn _ _,
    fun W hW => bellman H hW, ?_⟩
  intro lo hi hlo hhi v0 h1 h2 W hW
  exact value_iteration H hlo hhi h1 h2 hW

/-- **The loop vote for CRRA households.** Period utility `c^{1-γ}/(1-γ)` and continuation value
`v*`. Payouts `p k s + l q k s` and next wealth `p' k s + l q' k s` stay positive for every rate
`l ∈ [0, 1]`. Then there are ideal rates whose weighted median no household can improve on by
misreporting, and which no rate beats by a weighted majority. -/
theorem crra_loop_vote {Sx ι : Type*} [Fintype Sx] [Fintype ι]
    (H : CRRAValueIteration.Hyp γ β R p ρ) {π : ι → Sx → ℝ} {pp qq pp' qq' : ι → Sx → ℝ}
    (hπ : ∀ k s, 0 ≤ π k s) (hβ : 0 ≤ β)
    (hpu : ∀ k s, ∀ l ∈ Icc (0 : ℝ) 1, pp k s + l * qq k s ∈ Ioi (0 : ℝ))
    (hpW : ∀ k s, ∀ l ∈ Icc (0 : ℝ) 1, pp' k s + l * qq' k s ∈ Ioi (0 : ℝ))
    {w : ι → ℝ} (hw : ∀ k, 0 ≤ w k) :
    let u := hom γ 1
    let v := hom γ (Astar γ (kap γ β R p ρ))
    ∃ tk : ι → ℝ, (∀ k, tk k ∈ Icc (0 : ℝ) 1) ∧
      (∀ i, ∀ r ∈ Icc (0 : ℝ) 1,
        BellmanConcave.rateVal (π i) u v β (pp i) (qq i) (pp' i) (qq' i)
            (RetentionVote.rmed w (Function.update tk i r)) ≤
          BellmanConcave.rateVal (π i) u v β (pp i) (qq i) (pp' i) (qq' i)
            (RetentionVote.rmed w tk)) ∧
      ∀ x ∈ Icc (0 : ℝ) 1, ∑ k, w k ≤ 2 * ∑ k ∈ Finset.univ.filter (fun k =>
        BellmanConcave.rateVal (π k) u v β (pp k) (qq k) (pp' k) (qq' k) x ≤
        BellmanConcave.rateVal (π k) u v β (pp k) (qq k) (pp' k) (qq' k)
          (RetentionVote.rmed w tk)), w k := by
  intro u v
  obtain ⟨hv, hvc, -, -⟩ := value_concave_continuous H
  exact BellmanConcave.loop_vote hπ hβ (hom_concave H.hγ H.hγ1 zero_le_one) hv
    (hom_continuousOn _ _) hvc hpu hpW hw

end RetentionLoopCRRA

#print axioms RetentionLoopCRRA.value_concave_continuous
#print axioms RetentionLoopCRRA.crra_loop_vote
