/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import Mathlib

/-!
# Saving when future grants cannot be borrowed against (Stage 907)

Stage 885 showed that the unconstrained saving rule drives an impatient household's financial
wealth negative. This stage sets up the household problem with the no-borrowing limit imposed
and gives a test for optimality.

A plan is a path of savings `a t ≥ 0` carried out of date `t`. Financial wealth starts at `W0`
and then moves by `W_{t+1} = R a_t + g_{t+1}`, where `g` is the grant. Consumption is
`c_t = W_t - a_t` (`cons`). The limit `a t ≥ 0` says the household cannot borrow, so it cannot
spend a future grant before it arrives.

* `telescope`: the first-order change in log utility between two plans, summed to any date,
  is a sum of savings gaps times Euler gaps, plus one end term.
* `kkt_bound`: let a candidate plan `b` satisfy the constrained Euler condition
  `β R / c_{t+1} ≤ 1 / c_t`, with equality at every date where it saves (`b t > 0`). Then every
  no-borrowing plan with positive consumption has discounted log utility to date `T` at most
  the candidate's, plus `β^T b_T / c_T`.
* `kkt_optimal`: if that end term tends to zero, the candidate is optimal among all
  no-borrowing plans.
* `hand_to_mouth_optimal`: saving nothing is optimal, at every horizon with no end term,
  whenever income grows at least at the factor `β R` (`β R W0 ≤ g 1`, `β R g_{t+1} ≤ g_{t+2}`).
* `constant_grant_hand_to_mouth`: with a constant grant `y`, starting wealth `y`, and
  `β R ≤ 1`, the household consumes its grant every date and holds no financial wealth.

**Not claimed.** Existence of an optimal plan in general, and the plan of an impatient household
that starts with wealth above its grant (it spends down first). Prices `R` and grants `g` are
given here.
-/

noncomputable section
open scoped BigOperators
open Finset Filter Topology

namespace ConstrainedEuler

/-- Consumption under the savings plan `a`. -/
def cons (R W0 : ℝ) (g a : ℕ → ℝ) : ℕ → ℝ
  | 0 => W0 - a 0
  | t + 1 => R * a t + g (t + 1) - a (t + 1)

theorem cons_zero (R W0 : ℝ) (g a : ℕ → ℝ) : cons R W0 g a 0 = W0 - a 0 := rfl

theorem cons_succ (R W0 : ℝ) (g a : ℕ → ℝ) (t : ℕ) :
    cons R W0 g a (t + 1) = R * a t + g (t + 1) - a (t + 1) := rfl

theorem telescope (β R W0 : ℝ) (g a b : ℕ → ℝ) (T : ℕ) :
    ∑ t ∈ range (T + 1), β ^ t * ((cons R W0 g a t - cons R W0 g b t) / cons R W0 g b t) =
      ∑ t ∈ range T, β ^ t * (a t - b t) *
          (β * R / cons R W0 g b (t + 1) - 1 / cons R W0 g b t)
        - β ^ T * (a T - b T) / cons R W0 g b T := by
  induction T with
  | zero =>
    simp only [zero_add, range_one, sum_singleton, range_zero, sum_empty, pow_zero, cons_zero]
    ring
  | succ T ih =>
    rw [sum_range_succ, ih, sum_range_succ, cons_succ R W0 g a, cons_succ R W0 g b]
    ring

theorem log_sub_le (x y : ℝ) (hx : 0 < x) (hy : 0 < y) :
    Real.log x - Real.log y ≤ (x - y) / y := by
  rw [← Real.log_div hx.ne' hy.ne', sub_div, div_self hy.ne']
  exact Real.log_le_sub_one_of_pos (div_pos hx hy)

/-- **Constrained Euler test, finite horizon.** -/
theorem kkt_bound (β R W0 : ℝ) (g a b : ℕ → ℝ) (hβ : 0 < β)
    (hb : ∀ t, 0 ≤ b t) (ha : ∀ t, 0 ≤ a t)
    (hcb : ∀ t, 0 < cons R W0 g b t) (hca : ∀ t, 0 < cons R W0 g a t)
    (heu : ∀ t, β * R / cons R W0 g b (t + 1) ≤ 1 / cons R W0 g b t)
    (hslack : ∀ t, 0 < b t → β * R / cons R W0 g b (t + 1) = 1 / cons R W0 g b t) (T : ℕ) :
    ∑ t ∈ range (T + 1), β ^ t * Real.log (cons R W0 g a t) ≤
      ∑ t ∈ range (T + 1), β ^ t * Real.log (cons R W0 g b t)
        + β ^ T * b T / cons R W0 g b T := by
  have h1 : ∑ t ∈ range (T + 1), β ^ t * Real.log (cons R W0 g a t) -
      ∑ t ∈ range (T + 1), β ^ t * Real.log (cons R W0 g b t) ≤
      ∑ t ∈ range (T + 1), β ^ t * ((cons R W0 g a t - cons R W0 g b t) / cons R W0 g b t) := by
    rw [← sum_sub_distrib]
    refine sum_le_sum fun t _ => ?_
    rw [← mul_sub]
    exact mul_le_mul_of_nonneg_left (log_sub_le _ _ (hca t) (hcb t)) (pow_pos hβ t).le
  rw [telescope] at h1
  have h2 : ∑ t ∈ range T, β ^ t * (a t - b t) *
      (β * R / cons R W0 g b (t + 1) - 1 / cons R W0 g b t) ≤ 0 := by
    refine sum_nonpos fun t _ => ?_
    rcases (hb t).lt_or_eq with h | h
    · rw [hslack t h, sub_self, mul_zero]
    · rw [← h, sub_zero]
      exact mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (pow_pos hβ t).le (ha t))
        (sub_nonpos.2 (heu t))
  have h3 : -(β ^ T * (a T - b T) / cons R W0 g b T) ≤ β ^ T * b T / cons R W0 g b T := by
    rw [← neg_div, div_le_div_iff_of_pos_right (hcb T)]
    nlinarith [mul_nonneg (pow_pos hβ T).le (ha T)]
  linarith

/-- **Constrained Euler test, infinite horizon.** -/
theorem kkt_optimal (β R W0 : ℝ) (g a b : ℕ → ℝ) (hβ : 0 < β)
    (hb : ∀ t, 0 ≤ b t) (ha : ∀ t, 0 ≤ a t)
    (hcb : ∀ t, 0 < cons R W0 g b t) (hca : ∀ t, 0 < cons R W0 g a t)
    (heu : ∀ t, β * R / cons R W0 g b (t + 1) ≤ 1 / cons R W0 g b t)
    (hslack : ∀ t, 0 < b t → β * R / cons R W0 g b (t + 1) = 1 / cons R W0 g b t)
    (U V : ℝ)
    (hU : Tendsto (fun T : ℕ => ∑ t ∈ range T, β ^ t * Real.log (cons R W0 g a t)) atTop (𝓝 U))
    (hV : Tendsto (fun T : ℕ => ∑ t ∈ range T, β ^ t * Real.log (cons R W0 g b t)) atTop (𝓝 V))
    (hend : Tendsto (fun T : ℕ => β ^ T * b T / cons R W0 g b T) atTop (𝓝 0)) : U ≤ V := by
  have hU' := hU.comp (tendsto_add_atTop_nat 1)
  have hV' := (hV.comp (tendsto_add_atTop_nat 1)).add hend
  rw [add_zero] at hV'
  exact le_of_tendsto_of_tendsto' hU' hV' fun T =>
    kkt_bound β R W0 g a b hβ hb ha hcb hca heu hslack T

/-- **Saving nothing is optimal when income grows at least at `β R`.** -/
theorem hand_to_mouth_optimal (β R W0 : ℝ) (g a : ℕ → ℝ) (hβ : 0 < β) (hW0 : 0 < W0)
    (hg : ∀ t, 0 < g (t + 1)) (hgrow0 : β * R * W0 ≤ g 1)
    (hgrow : ∀ t, β * R * g (t + 1) ≤ g (t + 2))
    (ha : ∀ t, 0 ≤ a t) (hca : ∀ t, 0 < cons R W0 g a t) (T : ℕ) :
    ∑ t ∈ range (T + 1), β ^ t * Real.log (cons R W0 g a t) ≤
      ∑ t ∈ range (T + 1), β ^ t * Real.log (cons R W0 g (fun _ => 0) t) := by
  have hc0 : cons R W0 g (fun _ => 0) 0 = W0 := by rw [cons_zero]; ring
  have hcs : ∀ t, cons R W0 g (fun _ => 0) (t + 1) = g (t + 1) := fun t => by
    rw [cons_succ]; ring
  have hpos : ∀ t, 0 < cons R W0 g (fun _ => 0) t := fun t => by
    cases t with
    | zero => rw [hc0]; exact hW0
    | succ t => rw [hcs]; exact hg t
  have heu : ∀ t, β * R / cons R W0 g (fun _ => 0) (t + 1) ≤ 1 / cons R W0 g (fun _ => 0) t :=
    fun t => by
    rw [div_le_div_iff₀ (hpos (t + 1)) (hpos t), one_mul]
    cases t with
    | zero => rw [hc0, hcs]; exact hgrow0
    | succ t => rw [hcs, hcs]; exact hgrow t
  have := kkt_bound β R W0 g a (fun _ => 0) hβ (fun _ => le_refl 0) ha hpos hca heu
    (fun t h => absurd h (lt_irrefl 0)) T
  simpa using this

/-- **Constant grant, `β R ≤ 1`: the household consumes its grant and holds nothing.** -/
theorem constant_grant_hand_to_mouth (β R y : ℝ) (a : ℕ → ℝ) (hβ : 0 < β) (hR : 0 ≤ R)
    (hβR : β * R ≤ 1) (hy : 0 < y) (ha : ∀ t, 0 ≤ a t)
    (hca : ∀ t, 0 < cons R y (fun _ => y) a t) (T : ℕ) :
    ∑ t ∈ range (T + 1), β ^ t * Real.log (cons R y (fun _ => y) a t) ≤
      ∑ t ∈ range (T + 1), β ^ t * Real.log y := by
  have hgr : β * R * y ≤ y := by nlinarith
  have h := hand_to_mouth_optimal β R y (fun _ => y) a hβ hy (fun _ => hy) hgr (fun _ => hgr)
    ha hca T
  have hc : ∀ t, cons R y (fun _ => y) (fun _ => 0) t = y := fun t => by
    cases t with
    | zero => rw [cons_zero]; ring
    | succ t => rw [cons_succ]; ring
  simpa [hc] using h

end ConstrainedEuler

#print axioms ConstrainedEuler.telescope
#print axioms ConstrainedEuler.log_sub_le
#print axioms ConstrainedEuler.kkt_bound
#print axioms ConstrainedEuler.kkt_optimal
#print axioms ConstrainedEuler.hand_to_mouth_optimal
#print axioms ConstrainedEuler.constant_grant_hand_to_mouth
