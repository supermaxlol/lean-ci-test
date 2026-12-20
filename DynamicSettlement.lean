/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import StatesToRights
import GovernanceComparison

/-!
# Execution, settlement, disputes and governance over time (Stage 1104)

**Results.**
* `reach_run`: a run from a reachable dispute state ends in a reachable state.
* `settlement_path`: along any run from a reachable state, the amount settled never falls,
  final events stay final, and no reversed event is ever paid.
* `distribution_total`: paying the settled total out by the governance rule of Stage 1088
  (pooled share `μ`, the rest by holdings) pays out exactly that total.
* `waterfall_total`: paying a pool against a priority list of claims pays the smaller of the
  pool and the claims (Stage 1067).
* `reversed_paid_without_reach_NEGATIVE` (NEGATIVE): without reachability, a reversed event
  can be paid. The empty run does not repair the state.

**Built on.** Stage 1068 (`reach_inv`, `run_final`, `reversed_unpaid`), Stage 1102
(`settled_mono`), Stage 1088 (`mix_total`), Stage 1067 (`waterfall_sum`).

**Not claimed here.** That disputes end. A run is any finite sequence of steps; nothing forces
an open event to be finalised or reversed.
-/

namespace DynamicSettlement

open EscPrimitives DisputeFinality EventEconomy

variable {P K : Type*} [DecidableEq K]

theorem reach_run {adm upholds closed : ℕ → Prop} {s t : St}
    (hs : Reach adm upholds closed s) (h : Run adm upholds closed s t) :
    Reach adm upholds closed t := by
  induction h with
  | refl => exact hs
  | tail _ hst ih => exact Reach.step ih hst

theorem settlement_path {adm upholds closed : ℕ → Prop} {s t : St}
    (hs : Reach adm upholds closed s) (h : Run adm upholds closed s t)
    (cs : List (Contract P K)) (hh : List (Event K)) :
    payable cs hh s.paid ≤ payable cs hh t.paid ∧ s.fin ⊆ t.fin ∧
      ∀ i ∈ t.rev, i ∉ t.paid :=
  ⟨StatesToRights.settled_mono h cs hh, fun _ hi => (run_final (reach_inv hs) h hi).1,
    fun _ hi => reversed_unpaid (reach_run hs h) hi⟩

theorem distribution_total {ι : Type*} [Fintype ι] [Nonempty ι] {x : ι → ℝ}
    (hx : ∑ i, x i = 1) (μ T : ℝ) : ∑ i, GovernanceComparison.mix μ T x i = T :=
  GovernanceComparison.mix_total hx μ T

theorem waterfall_total (Pool : ℕ) (cs : List ℕ) :
    (FinancingClaims.waterfall Pool cs).sum = min Pool cs.sum :=
  FinancingClaims.waterfall_sum Pool cs

/-- NEGATIVE. Drop reachability in `settlement_path`.
The state has event `0` reversed and paid. The run is empty.
The last conclusion of `settlement_path` fails. -/
theorem reversed_paid_without_reach_NEGATIVE :
    Run (fun _ => True) (fun _ => True) (fun _ => True)
        (⟨∅, ∅, {0}, {0}⟩ : St) (⟨∅, ∅, {0}, {0}⟩ : St) ∧
      ¬ Reach (fun _ => True) (fun _ => True) (fun _ => True)
        (⟨∅, ∅, {0}, {0}⟩ : St) ∧
      ¬ ∀ i ∈ (⟨∅, ∅, {0}, {0}⟩ : St).rev, i ∉ (⟨∅, ∅, {0}, {0}⟩ : St).paid := by
  refine ⟨Run.refl _, fun hs => ?_, by simp⟩
  exact reversed_unpaid hs (s := (⟨∅, ∅, {0}, {0}⟩ : St)) (i := 0) (by simp) (by simp)

end DynamicSettlement

#print axioms DynamicSettlement.reversed_paid_without_reach_NEGATIVE
#print axioms DynamicSettlement.reach_run
#print axioms DynamicSettlement.settlement_path
#print axioms DynamicSettlement.distribution_total
#print axioms DynamicSettlement.waterfall_total
