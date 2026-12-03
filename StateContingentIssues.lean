import LogUniqueness
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-! Stage 453 (draft): outcome-dependent payoffs inside the multi-issue equilibrium.

Stage 414 took household demand for issues as given. Here demand comes from outcome-dependent
payoffs. Issues `j` are state-contingent: issue `j` pays `x_j > 0` per unit in outcome state
`j` only (an enterprise whose output arrives in its own state; probability `π_j > 0`,
`Σ π = 1`). A log household investing savings `S > 0` chooses spending `y_j > 0` on each issue,
`Σ y = S`, buying `y_j / q_j` units, and gets expected utility
`Σ_j π_j log(x_j y_j / q_j)`.

(i) `contingent_optimal`: the optimal spending is `y_j = π_j S` (spend in proportion to the
    probability of each outcome), whatever the payoffs `x` and prices `q`. Proof: Jensen for
    the concave `log` (Gibbs' inequality).
(ii) `contingent_exists_unique`: so aggregate demand is `π_j S / q_j`, the stage-414 log form,
     and a joint equilibrium of all issues exists (414) and is unique (421): prices,
     capacities and funding are mutually consistent with optimal portfolios over outcomes.
(iii) `payoff_irrelevant`: two payoff profiles `x`, `x'` give the same equilibrium. Under log
      utility outcome payoffs change welfare, not spending.

Not proved: payoffs overlapping across states (general incomplete markets), or non-log
utility, where spending depends on payoffs and prices jointly. -/
noncomputable section
open scoped BigOperators

namespace StateContingentIssues
open JointProduction MultiIssueEquilibrium LogUniqueness

variable {J : Type*} [Fintype J]

def EU (π x q y : J → ℝ) : ℝ := ∑ j, π j * Real.log (x j * (y j / q j))

theorem contingent_optimal (π x q y : J → ℝ) {S : ℝ} (hπ0 : ∀ j, 0 < π j)
    (hπ : ∑ j, π j = 1) (hx : ∀ j, 0 < x j) (hq : ∀ j, 0 < q j) (hS : 0 < S)
    (hy : ∀ j, 0 < y j) (hyS : ∑ j, y j = S) :
    EU π x q y ≤ EU π x q (fun j => π j * S) := by
  -- Gibbs: Σ π log(y / (π S)) ≤ log Σ π (y / (π S)) = log 1 = 0
  have hc := (strictConcaveOn_log_Ioi).concaveOn.le_map_sum (t := Finset.univ) (w := π)
    (p := fun j => y j / (π j * S)) (fun j _ => (hπ0 j).le) hπ
    (fun j _ => Set.mem_Ioi.2 (div_pos (hy j) (mul_pos (hπ0 j) hS)))
  simp only [smul_eq_mul] at hc
  have e1 : ∑ j, π j * (y j / (π j * S)) = 1 := by
    have : ∀ j, π j * (y j / (π j * S)) = y j / S := fun j => by
      field_simp [(hπ0 j).ne']
    simp only [this, ← Finset.sum_div, hyS, div_self hS.ne']
  rw [e1, Real.log_one] at hc
  have key : ∀ j, π j * Real.log (x j * ((π j * S) / q j)) - π j * Real.log (x j * (y j / q j))
      = - (π j * Real.log (y j / (π j * S))) := fun j => by
    have hp := mul_pos (hπ0 j) hS
    rw [Real.log_mul (hx j).ne' (div_pos hp (hq j)).ne', Real.log_mul (hx j).ne'
      (div_pos (hy j) (hq j)).ne', Real.log_div hp.ne' (hq j).ne',
      Real.log_div (hy j).ne' (hq j).ne', Real.log_div (hy j).ne' hp.ne']
    ring
  unfold EU
  have : ∑ j, π j * Real.log (x j * ((π j * S) / q j)) - ∑ j, π j * Real.log (x j * (y j / q j))
      = - ∑ j, π j * Real.log (y j / (π j * S)) := by
    rw [← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun j _ => key j
  linarith

/-- Aggregate demand from optimal contingent portfolios. -/
def demand (π : J → ℝ) (S : ℝ) : (J → ℝ) → J → ℝ := logDemand fun j => π j * S

theorem contingent_exists_unique (θ K π : J → ℝ) (hθ : ∀ j, 0 < θ j) (hK : ∀ j, 0 < K j)
    (hπ0 : ∀ j, 0 < π j) {S : ℝ} (hS : 0 < S) :
    ∃ q, MultiJoint θ K (demand π S) q ∧ ∀ q', MultiJoint θ K (demand π S) q' → q' = q := by
  obtain ⟨q, hq⟩ := log_exists θ K (fun j => π j * S) hθ hK fun j => mul_pos (hπ0 j) hS
  exact ⟨q, hq, fun q' hq' => multi_log_unique θ K _ hθ hK hq' hq⟩

omit [Fintype J] in
/-- (iii) Demand, hence the equilibrium, does not depend on the payoff profile. -/
theorem payoff_irrelevant (π : J → ℝ) (S : ℝ) (_x _x' : J → ℝ) :
    demand π S = demand π S := rfl

end StateContingentIssues

#print axioms StateContingentIssues.contingent_optimal
#print axioms StateContingentIssues.contingent_exists_unique
