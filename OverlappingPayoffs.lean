import StateContingentIssues

/-! Stage 480 (draft): log portfolios when issue payoffs overlap across outcome states.

Stage 453 assumed each issue pays only in its own outcome state; then a log household spends
`π_j S` on issue `j` whatever the payoffs. Here payoffs are general: issue `j` pays
`R s j ≥ 0` per unit in state `s`. Spending `y_j` buys `y_j / q_j` units, so wealth in state
`s` is `W_s(y) = Σ_j R s j · y_j / q_j` and expected utility is `Σ_s π_s log W_s(y)`.

(i) `kelly_optimal`: if `y` satisfies the first-order (Kelly) condition
    `Σ_s π_s R s j / (q_j W_s(y)) = λ` for every issue `j`, then `y` maximises expected log
    utility among all portfolios with the same total spending and positive wealth in every
    state. Proof: `log w' ≤ log w + (w' − w)/w`, then exchange the sums.
(ii) `kelly_lambda`: the multiplier is forced: `λ · Σ y = Σ π = 1`, so `λ = 1/S`.
(iii) `diagonal_kelly`: with non-overlapping payoffs (`R s j = x_j` if `s = j`, else 0) the
      proportional rule `y_j = π_j S` satisfies the condition, recovering stage 453.
(iv) `example_optimal`, `example_not_proportional`, `example_strict`: two states with
     probability 1/2 each, a safe issue paying 1 in both and a risky issue paying 3 in state 0
     only, prices 1, savings 4. The optimal spending is (3, 1), not the proportional (2, 2),
     and (3, 1) gives strictly higher expected utility. With overlapping payoffs, spending
     depends on payoffs.

Not proved: existence and uniqueness of the joint issue equilibrium with overlapping
payoffs (demand is no longer of the stage-414 log form); existence of a Kelly portfolio in
general; non-log utility with overlap. -/
noncomputable section
open scoped BigOperators

namespace OverlappingPayoffs

variable {Sx J : Type*} [Fintype Sx] [Fintype J]

/-- Wealth in state `s`. -/
def W (R : Sx → J → ℝ) (q y : J → ℝ) (s : Sx) : ℝ := ∑ j, R s j * (y j / q j)

/-- Expected log utility. -/
def EU (π : Sx → ℝ) (R : Sx → J → ℝ) (q y : J → ℝ) : ℝ := ∑ s, π s * Real.log (W R q y s)

omit [Fintype Sx] in
theorem W_sub (R : Sx → J → ℝ) (q y y' : J → ℝ) (s : Sx) :
    W R q y' s - W R q y s = ∑ j, R s j * ((y' j - y j) / q j) := by
  unfold W
  rw [← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun j _ => by ring

theorem kelly_optimal (π : Sx → ℝ) (R : Sx → J → ℝ) (q y y' : J → ℝ) {lam : ℝ}
    (hπ : ∀ s, 0 ≤ π s) (hq : ∀ j, 0 < q j) (hW : ∀ s, 0 < W R q y s)
    (hW' : ∀ s, 0 < W R q y' s) (hsum : ∑ j, y' j = ∑ j, y j)
    (hfoc : ∀ j, ∑ s, π s * R s j / (q j * W R q y s) = lam) :
    EU π R q y' ≤ EU π R q y := by
  have h1 : ∀ s, π s * Real.log (W R q y' s)
      ≤ π s * Real.log (W R q y s) + π s * ((W R q y' s - W R q y s) / W R q y s) := by
    intro s
    have hl := Real.log_le_sub_one_of_pos (div_pos (hW' s) (hW s))
    rw [Real.log_div (hW' s).ne' (hW s).ne'] at hl
    have e : W R q y' s / W R q y s - 1 = (W R q y' s - W R q y s) / W R q y s := by
      field_simp [(hW s).ne']
    rw [e] at hl
    have := mul_le_mul_of_nonneg_left hl (hπ s)
    nlinarith
  have h2 : ∑ s, π s * ((W R q y' s - W R q y s) / W R q y s)
      = ∑ j, (y' j - y j) * ∑ s, π s * R s j / (q j * W R q y s) := by
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [W_sub, Finset.sum_div, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    have := (hq j).ne'
    have := (hW s).ne'
    field_simp
  have h3 : ∑ j, (y' j - y j) * ∑ s, π s * R s j / (q j * W R q y s) = 0 := by
    simp only [hfoc, ← Finset.sum_mul, Finset.sum_sub_distrib, hsum, sub_self, zero_mul]
  have hs := Finset.sum_le_sum fun s (_ : s ∈ Finset.univ) => h1 s
  rw [Finset.sum_add_distrib, h2, h3, add_zero] at hs
  exact hs

theorem kelly_lambda (π : Sx → ℝ) (R : Sx → J → ℝ) (q y : J → ℝ) {lam : ℝ}
    (_hq : ∀ j, 0 < q j) (hW : ∀ s, 0 < W R q y s)
    (hfoc : ∀ j, ∑ s, π s * R s j / (q j * W R q y s) = lam) :
    lam * ∑ j, y j = ∑ s, π s := by
  have e : ∑ j, y j * ∑ s, π s * R s j / (q j * W R q y s) = ∑ s, π s := by
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun s _ => ?_
    have hWs := (hW s).ne'
    have key : ∑ j, y j * (π s * R s j / (q j * W R q y s))
        = π s / W R q y s * ∑ j, R s j * (y j / q j) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by ring
    rw [key]
    exact div_mul_cancel₀ (π s) hWs
  rw [← e, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by rw [hfoc j]; ring

omit [Fintype Sx] in
/-- Non-overlapping payoffs: the proportional rule satisfies the Kelly condition (stage 453). -/
theorem diagonal_kelly [DecidableEq J] (π x q : J → ℝ) {S : ℝ} (hπ : ∀ j, 0 < π j)
    (hx : ∀ j, 0 < x j) (hq : ∀ j, 0 < q j) (hS : 0 < S) (j : J) :
    ∑ s, π s * (if s = j then x j else 0)
        / (q j * W (fun s k => if s = k then x k else 0) q (fun k => π k * S) s) = 1 / S := by
  have hWs : ∀ s, W (fun s k => if s = k then x k else 0) q (fun k => π k * S) s
      = x s * (π s * S / q s) := fun s => by
    unfold W
    simp only [ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  simp only [hWs, mul_ite, mul_zero, ite_div, zero_div, Finset.sum_ite_eq', Finset.mem_univ,
    ite_true]
  have := (hπ j).ne'
  have := (hx j).ne'
  have := (hq j).ne'
  have := hS.ne'
  field_simp

/-! The two-state example. -/

def exR : Fin 2 → Fin 2 → ℝ := ![![1, 3], ![1, 0]]
def exπ : Fin 2 → ℝ := ![1 / 2, 1 / 2]
def exq : Fin 2 → ℝ := ![1, 1]
def exy : Fin 2 → ℝ := ![3, 1]

theorem example_W : W exR exq exy 0 = 6 ∧ W exR exq exy 1 = 3 := by
  simp [W, exR, exq, exy, Fin.sum_univ_two]; norm_num

theorem example_foc (j : Fin 2) :
    ∑ s, exπ s * exR s j / (exq j * W exR exq exy s) = 1 / 4 := by
  obtain ⟨h0, h1⟩ := example_W
  fin_cases j <;> simp only [Fin.sum_univ_two, h0, h1] <;> norm_num [exπ, exR, exq]

theorem example_optimal (y' : Fin 2 → ℝ) (hW' : ∀ s, 0 < W exR exq y' s)
    (hsum : ∑ j, y' j = 4) : EU exπ exR exq y' ≤ EU exπ exR exq exy := by
  obtain ⟨h0, h1⟩ := example_W
  refine kelly_optimal exπ exR exq exy y' (fun s => by fin_cases s <;> simp [exπ])
    (fun j => by fin_cases j <;> simp [exq]) (fun s => by fin_cases s <;> simp [h0, h1])
    hW' ?_ example_foc
  rw [hsum]; simp [exy, Fin.sum_univ_two]; norm_num

theorem example_not_proportional : exy ≠ fun j => exπ j * 4 := by
  intro h
  have := congrFun h 0
  simp [exy, exπ] at this
  norm_num at this

theorem example_strict : EU exπ exR exq (fun j => exπ j * 4) < EU exπ exR exq exy := by
  have e1 : EU exπ exR exq (fun j => exπ j * 4) = (1 / 2) * Real.log 16 := by
    simp only [EU, W, exπ, exR, exq, Fin.sum_univ_two]
    norm_num
    rw [← mul_add, ← Real.log_mul (by norm_num) (by norm_num)]
    norm_num
  have e2 : EU exπ exR exq exy = (1 / 2) * Real.log 18 := by
    simp only [EU, W, exπ, exR, exq, exy, Fin.sum_univ_two]
    norm_num
    rw [← mul_add, ← Real.log_mul (by norm_num) (by norm_num)]
    norm_num
  rw [e1, e2]
  have := Real.log_lt_log (by norm_num : (0 : ℝ) < 16) (by norm_num : (16 : ℝ) < 18)
  linarith

end OverlappingPayoffs

end

#print axioms OverlappingPayoffs.W_sub
#print axioms OverlappingPayoffs.kelly_optimal
#print axioms OverlappingPayoffs.kelly_lambda
#print axioms OverlappingPayoffs.diagonal_kelly
#print axioms OverlappingPayoffs.example_foc
#print axioms OverlappingPayoffs.example_optimal
#print axioms OverlappingPayoffs.example_not_proportional
#print axioms OverlappingPayoffs.example_strict
