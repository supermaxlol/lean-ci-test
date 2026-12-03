import BeliefGrowth

/-! Stage 536 (draft): deriving stage 528's portfolio rule.

Stage 528 assumed that a log-utility household spends on each state in proportion to belief divided by price. Here
that rule is derived. A household with savings `S > 0` and belief `π` (positive, summing to one) buys state-contingent
claims `x s` at prices `p s > 0`, subject to `∑ p s x s = S`, and maximises `∑ π s log x s`.

(i) `opt_budget`: the candidate `x* s = S π s / p s` meets the budget.
(ii) `log_optimal`: every positive plan on the budget gives expected log utility at most that of `x*` (Gibbs-type
     inequality `log z ≤ z − 1`).
(iii) `log_unique`: any other positive plan on the budget does strictly worse.
(iv) `market_rule`: at state prices `P s / R s`, stage 528's next-period wealth `W h s` is exactly household `h`'s
     optimal plan, and these plans clear (`clears`).

Status: PROVED for the one-period log-utility claims market. Stage 544 (`SpannedPortfolio`) links it to firm
shares under spanning and state-price share prices; that stage 522's prices have this form remains OPEN. -/
noncomputable section
open scoped BigOperators

namespace LogPortfolio
open BeliefGrowth

variable {Sx : Type*} [Fintype Sx]

/-- Expected log utility. -/
def EU (π x : Sx → ℝ) : ℝ := ∑ s, π s * Real.log (x s)

/-- The candidate optimal plan. -/
def opt (S : ℝ) (π p : Sx → ℝ) (s : Sx) : ℝ := S * π s / p s

variable {S : ℝ} {π p : Sx → ℝ}

/-- (i) The candidate meets the budget. -/
theorem opt_budget (hp : ∀ s, 0 < p s) (hπ1 : ∑ s, π s = 1) : ∑ s, p s * opt S π p s = S := by
  unfold opt
  have e : ∀ s, p s * (S * π s / p s) = S * π s := fun s => by
    have := hp s; field_simp
  rw [Finset.sum_congr rfl fun s _ => e s, ← Finset.mul_sum, hπ1, mul_one]

omit [Fintype Sx] in
theorem opt_pos (hS : 0 < S) (hπ : ∀ s, 0 < π s) (hp : ∀ s, 0 < p s) (s : Sx) :
    0 < opt S π p s := div_pos (mul_pos hS (hπ s)) (hp s)

omit [Fintype Sx] in
/-- Per-state bound used in (ii) and (iii). -/
theorem term_le (hS : 0 < S) (hπ : ∀ s, 0 < π s) (hp : ∀ s, 0 < p s) {x : Sx → ℝ}
    (hx : ∀ s, 0 < x s) (s : Sx) :
    π s * Real.log (x s) - π s * Real.log (opt S π p s) ≤ p s * x s / S - π s := by
  have ho := opt_pos hS hπ hp s
  have hl := Real.log_le_sub_one_of_pos (div_pos (hx s) ho)
  rw [Real.log_div (hx s).ne' ho.ne'] at hl
  have e : π s * (x s / opt S π p s - 1) = p s * x s / S - π s := by
    have := hp s; have := hπ s
    unfold opt; field_simp
  have m := mul_le_mul_of_nonneg_left hl (hπ s).le
  rw [e] at m
  linarith [mul_sub (π s) (Real.log (x s)) (Real.log (opt S π p s))]

/-- (ii) The candidate is optimal. -/
theorem log_optimal (hS : 0 < S) (hπ : ∀ s, 0 < π s) (hπ1 : ∑ s, π s = 1) (hp : ∀ s, 0 < p s)
    {x : Sx → ℝ} (hx : ∀ s, 0 < x s) (hbud : ∑ s, p s * x s = S) :
    EU π x ≤ EU π (opt S π p) := by
  have h := Finset.sum_le_sum fun s (_ : s ∈ Finset.univ) => term_le hS hπ hp hx s
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.sum_div, hbud, div_self hS.ne', hπ1,
    sub_self] at h
  unfold EU; linarith

/-- (iii) The optimum is unique. -/
theorem log_unique (hS : 0 < S) (hπ : ∀ s, 0 < π s) (hπ1 : ∑ s, π s = 1) (hp : ∀ s, 0 < p s)
    {x : Sx → ℝ} (hx : ∀ s, 0 < x s) (hbud : ∑ s, p s * x s = S) (hne : x ≠ opt S π p) :
    EU π x < EU π (opt S π p) := by
  obtain ⟨s0, hs0⟩ : ∃ s, x s ≠ opt S π p s := by
    by_contra hc; push Not at hc; exact hne (funext hc)
  have strict : π s0 * Real.log (x s0) - π s0 * Real.log (opt S π p s0) < p s0 * x s0 / S - π s0 := by
    have ho := opt_pos hS hπ hp s0
    have hne1 : x s0 / opt S π p s0 ≠ 1 := fun h1 => hs0 (by field_simp at h1; linarith)
    have hl := Real.log_lt_sub_one_of_pos (div_pos (hx s0) ho) hne1
    rw [Real.log_div (hx s0).ne' ho.ne'] at hl
    have e : π s0 * (x s0 / opt S π p s0 - 1) = p s0 * x s0 / S - π s0 := by
      have := hp s0; have := hπ s0
      unfold opt; field_simp
    have m := mul_lt_mul_of_pos_left hl (hπ s0)
    rw [e] at m
    linarith [mul_sub (π s0) (Real.log (x s0)) (Real.log (opt S π p s0))]
  have h := Finset.sum_lt_sum (fun s (_ : s ∈ Finset.univ) => term_le hS hπ hp hx s)
    ⟨s0, Finset.mem_univ _, strict⟩
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.sum_div, hbud, div_self hS.ne', hπ1,
    sub_self] at h
  unfold EU; linarith

variable {Hh : Type*} [Fintype Hh]

omit [Fintype Sx] in
/-- (iv) Stage 528's wealth is each household's optimal plan at state prices `P / R`. -/
theorem market_rule [Nonempty Hh] {Sh : Hh → ℝ} {πh : Hh → Sx → ℝ} (hS : ∀ h, 0 < Sh h)
    (hπ : ∀ h s, 0 < πh h s) {R : Sx → ℝ} (hR : ∀ s, 0 < R s) (h : Hh) :
    W R Sh πh h = opt (Sh h) (πh h) (fun s => P Sh πh s / R s) := by
  funext s
  unfold W opt
  have := P_pos hS hπ s
  have := hR s
  field_simp

end LogPortfolio

end

#print axioms LogPortfolio.opt_budget
#print axioms LogPortfolio.log_optimal
#print axioms LogPortfolio.log_unique
#print axioms LogPortfolio.market_rule
