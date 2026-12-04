import SequentialEconomy

/-!
# Stage 849: the sequential equilibrium need not be efficient (draft)

In the sequential economy of Stages 840, 841 and 846 a household meets a separate budget at every date: value cannot
be moved from one date to another except through ownership dividends. This stage settles the efficiency question
for that economy.

**Counterexample (`date_budgets_inefficient`).** Two households, two dates, one good per date, no enterprises.
Household 0 has endowment `(2, 1)` and utility `x₀ + 2 x₁`; household 1 has `(1, 2)` and `2 x₀ + x₁`. At every
date the price of the single good is `1` (the only point of the date simplex), so a date budget says
`x_d ≤ ω_d`. Hence the endowment allocation is a sequential equilibrium: each household is optimal within its
date budgets and markets clear. But *every* allocation that satisfies the date budgets gives each household
utility at most `4`, while the swap `(1, 2)`, `(2, 1)` uses the same resources and gives both households `5`.
So no sequential equilibrium of this economy is Pareto efficient.

**Positive statement (`one_date_budget_efficient`).** If a household's date budgets are replaced by one budget on
the total value (the Stage 839 setting), the swap is affordable for both, so the counterexample disappears: the
loss comes from the missing market across dates, not from ownership. Stage 839 proves efficiency in that setting
in general.

Not claimed: a general efficiency theorem for the sequential economy (it is false), or that the ownership dividends
of 841/846 restore efficiency (they move value across dates only in the proportions set by production).
-/

noncomputable section
open scoped BigOperators
open Finset GEOverlap SequentialEconomy

namespace SequentialEfficiency

/-- Endowments: household 0 has `(2, 1)`, household 1 has `(1, 2)`. -/
def ω (i : Fin 2) : Fin 2 × Unit → ℝ := fun s => if s.1 = i then 2 else 1

/-- Utilities: each household weights the date where it is poorer twice. -/
def U (i : Fin 2) (x : Fin 2 × Unit → ℝ) : ℝ := ∑ d : Fin 2, (if d = i then 1 else 2) * x (d, ())

/-- The swap: household 0 gets household 1's endowment and vice versa. -/
def swap (i : Fin 2) : Fin 2 × Unit → ℝ := ω (1 - i)

theorem price_one (p : Fin 2 × Unit → ℝ) (hp : p ∈ Pset (Fin 2) Unit) (d : Fin 2) : p (d, ()) = 1 := by
  have h := (hp d).2
  simpa [block] using h

theorem vd_eq (p : Fin 2 × Unit → ℝ) (hp : p ∈ Pset (Fin 2) Unit) (d : Fin 2) (x : Fin 2 × Unit → ℝ) :
    vd p d x = x (d, ()) := by
  simp [vd, price_one p hp d]

theorem U_endow (i : Fin 2) : U i (ω i) = 4 := by
  fin_cases i <;> simp [U, ω, Fin.sum_univ_two] <;> norm_num

theorem U_swap (i : Fin 2) : U i (swap i) = 5 := by
  fin_cases i <;> simp [U, swap, ω, Fin.sum_univ_two] <;> norm_num

/-- The swap uses exactly the same resources at every date. -/
theorem swap_feasible (s : Fin 2 × Unit) : ∑ i, swap i s = ∑ i, ω i s := by
  obtain ⟨d, u⟩ := s
  simp [swap, Fin.sum_univ_two]
  ring

/-- Within the date budgets no household can exceed utility `4`. -/
theorem date_budget_bound (p : Fin 2 × Unit → ℝ) (hp : p ∈ Pset (Fin 2) Unit) (i : Fin 2)
    (x : Fin 2 × Unit → ℝ) (hb : ∀ d, vd p d x ≤ vd p d (ω i)) : U i x ≤ 4 := by
  have h0 := hb 0
  have h1 := hb 1
  rw [vd_eq p hp, vd_eq p hp] at h0 h1
  rw [← U_endow i]
  simp only [U, Fin.sum_univ_two]
  have c0 : (0 : ℝ) ≤ (if (0 : Fin 2) = i then 1 else 2) := by split_ifs <;> norm_num
  have c1 : (0 : ℝ) ≤ (if (1 : Fin 2) = i then 1 else 2) := by split_ifs <;> norm_num
  nlinarith [mul_le_mul_of_nonneg_left h0 c0, mul_le_mul_of_nonneg_left h1 c1]

/-- **The endowment allocation is a sequential equilibrium**, at the only date prices. -/
theorem endowment_equilibrium (p : Fin 2 × Unit → ℝ) (hp : p ∈ Pset (Fin 2) Unit) (i : Fin 2) :
    (∀ d, vd p d (ω i) ≤ vd p d (ω i)) ∧
    (∀ x : Fin 2 × Unit → ℝ, (∀ d, vd p d x ≤ vd p d (ω i)) → U i x ≤ U i (ω i)) := by
  refine ⟨fun _ => le_rfl, fun x hb => ?_⟩
  rw [U_endow]
  exact date_budget_bound p hp i x hb

/-- **No sequential equilibrium is efficient.** Every allocation that satisfies the date budgets
is strictly Pareto dominated by the swap, which uses the same resources. -/
theorem date_budgets_inefficient (p : Fin 2 × Unit → ℝ) (hp : p ∈ Pset (Fin 2) Unit)
    (x : Fin 2 → Fin 2 × Unit → ℝ) (hb : ∀ i d, vd p d (x i) ≤ vd p d (ω i)) :
    (∀ s, ∑ i, swap i s = ∑ i, ω i s) ∧ ∀ i, U i (x i) < U i (swap i) := by
  refine ⟨swap_feasible, fun i => ?_⟩
  rw [U_swap]
  linarith [date_budget_bound p hp i (x i) (hb i)]

/-- **With one budget over both dates the swap is affordable** for both households. -/
theorem one_date_budget_efficient (p : Fin 2 × Unit → ℝ) (hp : p ∈ Pset (Fin 2) Unit) (i : Fin 2) :
    ∑ d, vd p d (swap i) ≤ ∑ d, vd p d (ω i) := by
  simp only [vd_eq p hp]
  fin_cases i <;> simp [swap, ω, Fin.sum_univ_two] <;> norm_num

end SequentialEfficiency
