import Mathlib

/-! Stage 597: households with different beliefs, complete state claims.

Stages 595–596 price correlated projects when all households share the same beliefs. Here households disagree. There
is one claim for each state `s` (paying one unit in `s`, nothing otherwise), so markets are complete; aggregate
output in state `s` is `Y s > 0` (cash plus all project payoffs, e.g. `m + D s` of stage 595). Household `i` owns the
share `θ i > 0` of all output (`∑ θ = 1`), believes state `s` has probability `π i s > 0`, and has log utility. No
interest: claims are bought with the value of the household's endowment, normalised so total value is one.

(i)   `demand_optimal`: at state prices `q ≫ 0`, buying `x* s = w π s / q s` maximises expected log consumption over
      every affordable bundle.
(ii)  `budget`: `x*` spends exactly the wealth `w`.
(iii) `clears`: at `q s = π̄ s / Y s`, with `π̄ s = ∑ θ i π i s` the wealth-weighted average belief, demands add up
      to output in every state.
(iv)  `value_one`, `pibar_sum`: total output is worth one, so each household's wealth equals the value of its
      endowment share, and `π̄` is a probability vector.
(v)   `representative`: these prices are the ones a single log household with belief `π̄` and all the wealth would
      set, so stages 595–596 apply with `π̄` as the belief: correlated projects are priced as there, under the
      average belief.

Status: PARTIAL. Integrated and compiled in the library. Covers complete markets and log utility. Different beliefs with
incomplete markets (fewer projects than states) and CRRA remain OPEN. -/
noncomputable section
open Finset

namespace BeliefComplete

variable {S I : Type*} [Fintype S] [Fintype I]

/-- Log-optimal demand. -/
def xstar (π : S → ℝ) (w : ℝ) (q : S → ℝ) (s : S) : ℝ := w * π s / q s

/-- Expected log consumption. -/
def EU (π x : S → ℝ) : ℝ := ∑ s, π s * Real.log (x s)

/-- Wealth-weighted average belief. -/
def pibar (θ : I → ℝ) (π : I → S → ℝ) (s : S) : ℝ := ∑ i, θ i * π i s

/-- (ii) The demand spends exactly the wealth. -/
theorem budget {π q : S → ℝ} {w : ℝ} (hπ1 : ∑ s, π s = 1) (hq : ∀ s, 0 < q s) :
    ∑ s, q s * xstar π w q s = w := by
  have e : ∀ s, q s * xstar π w q s = w * π s := fun s => by
    unfold xstar; have := (hq s).ne'; field_simp
  rw [sum_congr rfl fun s _ => e s, ← mul_sum, hπ1, mul_one]

/-- (i) The demand is optimal among affordable bundles. -/
theorem demand_optimal {π q x : S → ℝ} {w : ℝ} (hπ : ∀ s, 0 < π s) (hπ1 : ∑ s, π s = 1) (hw : 0 < w)
    (hq : ∀ s, 0 < q s) (hx : ∀ s, 0 < x s) (hb : ∑ s, q s * x s ≤ w) :
    EU π x ≤ EU π (xstar π w q) := by
  have hxs : ∀ s, 0 < xstar π w q s := fun s => by
    unfold xstar; have := hπ s; have := hq s; positivity
  have hterm : ∀ s, π s * Real.log (x s) - π s * Real.log (xstar π w q s) ≤ q s * x s / w - π s := by
    intro s
    have hl := Real.log_le_sub_one_of_pos (div_pos (hx s) (hxs s))
    rw [Real.log_div (hx s).ne' (hxs s).ne'] at hl
    have e : π s * (x s / xstar π w q s - 1) = q s * x s / w - π s := by
      unfold xstar; have := (hπ s).ne'; have := (hq s).ne'; field_simp
    nlinarith [mul_le_mul_of_nonneg_left hl (hπ s).le]
  have hsum := sum_le_sum fun s (_ : s ∈ (univ : Finset S)) => hterm s
  have hR : ∑ s, (q s * x s / w - π s) = (∑ s, q s * x s) / w - 1 := by
    rw [sum_sub_distrib, ← sum_div, hπ1]
  have hL : ∑ s, (π s * Real.log (x s) - π s * Real.log (xstar π w q s)) = EU π x - EU π (xstar π w q) := by
    unfold EU; rw [sum_sub_distrib]
  rw [hR, hL] at hsum
  have : (∑ s, q s * x s) / w ≤ 1 := (div_le_one hw).mpr hb
  linarith

omit [Fintype S] in
theorem pibar_pos {θ : I → ℝ} {π : I → S → ℝ} [Nonempty I] (hθ : ∀ i, 0 < θ i) (hπ : ∀ i s, 0 < π i s)
    (s : S) : 0 < pibar θ π s :=
  sum_pos (fun i _ => mul_pos (hθ i) (hπ i s)) univ_nonempty

/-- (iv) The average belief is a probability vector. -/
theorem pibar_sum {θ : I → ℝ} {π : I → S → ℝ} (hθ1 : ∑ i, θ i = 1) (hπ1 : ∀ i, ∑ s, π i s = 1) :
    ∑ s, pibar θ π s = 1 := by
  unfold pibar
  rw [sum_comm]
  simp_rw [← mul_sum, hπ1, mul_one, hθ1]

/-- (iv) Total output is worth one at the prices `π̄ / Y`. -/
theorem value_one {θ : I → ℝ} {π : I → S → ℝ} {Y : S → ℝ} (hY : ∀ s, 0 < Y s) (hθ1 : ∑ i, θ i = 1)
    (hπ1 : ∀ i, ∑ s, π i s = 1) :
    ∑ s, pibar θ π s / Y s * Y s = 1 := by
  have e : ∀ s, pibar θ π s / Y s * Y s = pibar θ π s := fun s => by
    have := (hY s).ne'; field_simp
  rw [sum_congr rfl fun s _ => e s, pibar_sum hθ1 hπ1]

omit [Fintype S] in
/-- (iii) Markets clear in every state. -/
theorem clears {θ : I → ℝ} {π : I → S → ℝ} {Y : S → ℝ} [Nonempty I] (hθ : ∀ i, 0 < θ i)
    (hπ : ∀ i s, 0 < π i s) (hY : ∀ s, 0 < Y s) (s : S) :
    ∑ i, xstar (π i) (θ i) (fun t => pibar θ π t / Y t) s = Y s := by
  have hP := (pibar_pos hθ hπ s).ne'
  have hYs := (hY s).ne'
  unfold xstar
  rw [← sum_div]
  change pibar θ π s / (pibar θ π s / Y s) = Y s
  field_simp

omit [Fintype S] in
/-- (v) The same prices come from one log household with belief `π̄` holding all wealth. -/
theorem representative {θ : I → ℝ} {π : I → S → ℝ} {Y : S → ℝ} [Nonempty I] (hθ : ∀ i, 0 < θ i)
    (hπ : ∀ i s, 0 < π i s) (hY : ∀ s, 0 < Y s) (s : S) :
    xstar (pibar θ π) 1 (fun t => pibar θ π t / Y t) s = Y s := by
  have hP := (pibar_pos hθ hπ s).ne'
  have hYs := (hY s).ne'
  unfold xstar
  field_simp

/-- Connect witness (Stage 597): `clears` at two households with equal
wealth shares and equal beliefs `![1 / 2, 1 / 2]`, endowment `![2, 2]`:
aggregate demand in state `0` equals the endowment `2`. -/
theorem witness_clears :
    (∑ i, xstar ((fun _ => ![1 / 2, 1 / 2]) i) (![1 / 2, 1 / 2] i)
      (fun t => pibar ![1 / 2, 1 / 2] (fun _ => ![1 / 2, 1 / 2]) t / ![2, 2] t) 0) = 2 := by
  exact clears (fun i => by fin_cases i <;> norm_num)
    (fun i s => by fin_cases s <;> norm_num)
    (fun s => by fin_cases s <;> norm_num) 0

/-- Connect NEGATIVE (Stage 597): dropping the named hypothesis `hθ1`
(wealth shares sum to one) in the same model breaks `pibar_sum`: shares
`![1, 1]` make the average belief sum to `2`, not `1`. -/
theorem pibar_sum_NEGATIVE :
    ¬ (∑ s, pibar ![1, 1] (fun _ => ![1 / 2, 1 / 2]) s) = 1 := by
  norm_num [pibar, Fin.sum_univ_two]

end BeliefComplete

end

#print axioms BeliefComplete.budget
#print axioms BeliefComplete.demand_optimal
#print axioms BeliefComplete.pibar_sum
#print axioms BeliefComplete.value_one
#print axioms BeliefComplete.clears
#print axioms BeliefComplete.representative
#print axioms BeliefComplete.witness_clears
#print axioms BeliefComplete.pibar_sum_NEGATIVE
