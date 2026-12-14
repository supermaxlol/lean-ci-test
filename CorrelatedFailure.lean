import Mathlib

/-! Stage 595 (draft): pricing several projects whose failures are correlated.

Stage 556 prices one project with two outcomes; stage 562 notes that several projects with correlated failures remain
open. Here: a finite set of states `S` with probabilities `p`, a finite set of projects `J`, project `j` paying
`X j s ≥ 0` in state `s`. Failures may be correlated in any way. One assumption carries the risk: there is a state
`s0` of positive probability in which every project fails (`D s0 = 0`, `D` the aggregate payoff), and some state
of positive probability in which the aggregate payoff is positive. A representative household with log utility and
cash wealth `W` buys shares at prices `q`; cash pays one in every state (no interest).

(i)   `root_exists`: some cash level `m ∈ (0, W)` solves the clearing equation `∑ p s (1 − W/(m + D s)) = 0`.
(ii)  `sum_price`: at that root the prices `q j = W ∑ p s X j s / (m + D s)` sum to `W − m`, so the household
      keeps cash `m > 0` after buying one share of every project.
(iii) `optimal`: holding one share of every project maximises expected log wealth over all holdings that keep
      wealth positive in every state: the prices clear all markets at once.
(iv)  `price_cov`: `q j = E[X j] + W · (E[X j / c] − E[X j] E[1/c])`, `c = m + D`: each project is priced at its
      expected payoff plus a covariance term; it is discounted when it pays in states where the other projects also pay.
(v)   `aggregate_discount`: the projects together sell strictly below their total expected payoff.

Status: PROVED ON PAPER, Lean draft not yet compiled. Covers log utility, a representative household, finitely many
states, any correlation of failures, provided a joint-failure state has positive probability. CRRA, heterogeneous
households and embedding into stage 524 remain OPEN. -/
noncomputable section
open Finset Set

namespace CorrelatedFailure

variable {S J : Type*} [Fintype S] [Fintype J]

/-- Aggregate payoff in state `s`. -/
def D (X : J → S → ℝ) (s : S) : ℝ := ∑ j, X j s

/-- Clearing function in the cash level `m`. -/
def phi (p : S → ℝ) (W : ℝ) (X : J → S → ℝ) (m : ℝ) : ℝ := ∑ s, p s * (1 - W / (m + D X s))

/-- Share prices at cash level `m`. -/
def price (p : S → ℝ) (W : ℝ) (X : J → S → ℝ) (m : ℝ) (j : J) : ℝ :=
  W * ∑ s, p s * (X j s / (m + D X s))

/-- Final wealth from holdings `a` at prices `q`. -/
def wealth (W : ℝ) (q : J → ℝ) (X : J → S → ℝ) (a : J → ℝ) (s : S) : ℝ :=
  W - ∑ j, q j * a j + ∑ j, a j * X j s

/-- Expected log final wealth. -/
def U (p : S → ℝ) (W : ℝ) (q : J → ℝ) (X : J → S → ℝ) (a : J → ℝ) : ℝ :=
  ∑ s, p s * Real.log (wealth W q X a s)

omit [Fintype S] in
theorem D_nonneg {X : J → S → ℝ} (hX : ∀ j s, 0 ≤ X j s) (s : S) : 0 ≤ D X s :=
  sum_nonneg fun j _ => hX j s

/-- (i) A clearing cash level exists in `(0, W)`. -/
theorem root_exists {p : S → ℝ} {W : ℝ} {X : J → S → ℝ} (hp : ∀ s, 0 ≤ p s) (hp1 : ∑ s, p s = 1)
    (hW : 0 < W) (hX : ∀ j s, 0 ≤ X j s) {s0 s1 : S} (h0p : 0 < p s0) (h0 : D X s0 = 0)
    (h1p : 0 < p s1) (h1 : 0 < D X s1) :
    ∃ m ∈ Ioo 0 W, phi p W X m = 0 := by
  have hD := D_nonneg hX
  have hps0 : p s0 ≤ 1 := hp1 ▸ single_le_sum (fun s _ => hp s) (mem_univ s0)
  set m1 := p s0 * W / 2 with hm1
  have hm10 : 0 < m1 := by positivity
  have hm1W : m1 < W := by rw [hm1]; nlinarith
  have hc : ContinuousOn (phi p W X) (Icc m1 W) := by
    unfold phi
    apply continuousOn_finsetSum
    intro s _
    apply ContinuousOn.mul continuousOn_const
    apply ContinuousOn.sub continuousOn_const
    apply ContinuousOn.div continuousOn_const (continuousOn_id.add continuousOn_const)
    intro x hx; have := hD s; have := hx.1; exact ne_of_gt (show (0:ℝ) < x + D X s by linarith)
  -- value at m1 is at most −1
  have hlow : phi p W X m1 < 0 := by
    have hsplit : phi p W X m1 = ∑ s, p s - ∑ s, p s * (W / (m1 + D X s)) := by
      unfold phi; rw [← sum_sub_distrib]; exact sum_congr rfl fun s _ => by ring
    have hg : ∀ s, 0 ≤ p s * (W / (m1 + D X s)) := fun s =>
      mul_nonneg (hp s) (div_nonneg hW.le (by have := hD s; linarith))
    have hs0 : p s0 * (W / (m1 + D X s0)) = 2 := by
      rw [h0, add_zero, hm1]; field_simp
    have := single_le_sum (fun s _ => hg s) (mem_univ s0)
    rw [hsplit, hp1]; linarith
  -- value at W is positive
  have hhigh : 0 < phi p W X W := by
    have hg : ∀ s, 0 ≤ p s * (1 - W / (W + D X s)) := fun s => by
      have hDs := hD s
      have : 1 - W / (W + D X s) = D X s / (W + D X s) := by field_simp; ring
      rw [this]; exact mul_nonneg (hp s) (div_nonneg hDs (by linarith))
    have hpos : 0 < p s1 * (1 - W / (W + D X s1)) := by
      have : 1 - W / (W + D X s1) = D X s1 / (W + D X s1) := by field_simp; ring
      rw [this]; exact mul_pos h1p (div_pos h1 (by linarith))
    unfold phi
    exact lt_of_lt_of_le hpos (single_le_sum (fun s _ => hg s) (mem_univ s1))
  obtain ⟨m, hm, hm0⟩ := intermediate_value_Ioo hm1W.le hc ⟨hlow, hhigh⟩
  exact ⟨m, ⟨by linarith [hm.1], hm.2⟩, hm0⟩

/-- At a root, the expected inverse consumption is `1/W`. -/
theorem inv_mean {p : S → ℝ} {W m : ℝ} {X : J → S → ℝ} (hp1 : ∑ s, p s = 1) (hW : 0 < W)
    (hr : phi p W X m = 0) : ∑ s, p s / (m + D X s) = 1 / W := by
  have h : ∑ s, p s * (1 - W / (m + D X s)) = ∑ s, p s - W * ∑ s, p s / (m + D X s) := by
    rw [mul_sum, ← sum_sub_distrib]; exact sum_congr rfl fun s _ => by ring
  unfold phi at hr
  rw [h, hp1] at hr
  field_simp; linarith

/-- (ii) Prices sum to `W − m`. -/
theorem sum_price {p : S → ℝ} {W m : ℝ} {X : J → S → ℝ} (hp1 : ∑ s, p s = 1) (hW : 0 < W)
    (hc : ∀ s, 0 < m + D X s) (hr : phi p W X m = 0) :
    ∑ j, price p W X m j = W - m := by
  have hi := inv_mean hp1 hW hr
  have e1 : ∑ j, price p W X m j = W * ∑ s, p s * (D X s / (m + D X s)) := by
    unfold price D
    rw [← mul_sum, sum_comm]
    congr 1
    refine sum_congr rfl fun s _ => ?_
    rw [← mul_sum, ← sum_div]
  have e2 : ∑ s, p s * (D X s / (m + D X s)) = ∑ s, p s - m * ∑ s, p s / (m + D X s) := by
    rw [mul_sum, ← sum_sub_distrib]
    refine sum_congr rfl fun s _ => ?_
    have := (hc s).ne'
    field_simp; ring
  rw [e1, e2, hp1, hi]; field_simp

/-- Wealth from holding one share of every project is `m + D`. -/
theorem wealth_one {p : S → ℝ} {W m : ℝ} {X : J → S → ℝ} (hp1 : ∑ s, p s = 1) (hW : 0 < W)
    (hc : ∀ s, 0 < m + D X s) (hr : phi p W X m = 0) (s : S) :
    wealth W (price p W X m) X (fun _ => 1) s = m + D X s := by
  unfold wealth
  simp only [mul_one, one_mul]
  rw [sum_price hp1 hW hc hr]; unfold D; ring

/-- (iii) One share of every project is optimal at these prices. -/
theorem optimal {p : S → ℝ} {W m : ℝ} {X : J → S → ℝ} (hp : ∀ s, 0 ≤ p s) (hp1 : ∑ s, p s = 1)
    (hW : 0 < W) (hc : ∀ s, 0 < m + D X s) (hr : phi p W X m = 0) {a : J → ℝ}
    (ha : ∀ s, 0 < wealth W (price p W X m) X a s) :
    U p W (price p W X m) X a ≤ U p W (price p W X m) X (fun _ => 1) := by
  set q := price p W X m with hq
  have hi := inv_mean hp1 hW hr
  -- the first-order identity: ∑ p s · w(a) s / c s = 1 for every holding a
  have hEX : ∀ j, ∑ s, p s * (X j s / (m + D X s)) = q j / W := by
    intro j; rw [hq]; unfold price; field_simp
  have key : ∑ s, p s * (wealth W q X a s / (m + D X s)) = 1 := by
    have e : ∀ s, p s * (wealth W q X a s / (m + D X s))
        = (W - ∑ j, q j * a j) * (p s / (m + D X s)) + ∑ j, a j * (p s * (X j s / (m + D X s))) := by
      intro s; unfold wealth
      rw [add_div, mul_add, sum_div, mul_sum]
      congr 1
      · ring
      · exact sum_congr rfl fun j _ => by ring
    rw [sum_congr rfl fun s _ => e s, sum_add_distrib, ← mul_sum, hi]
    have h2 : ∑ s, ∑ j, a j * (p s * (X j s / (m + D X s))) = (∑ j, q j * a j) / W := by
      rw [sum_comm, sum_div]
      refine sum_congr rfl fun j _ => ?_
      rw [← mul_sum, hEX]; ring
    rw [h2]; field_simp; ring
  have hterm : ∀ s, p s * Real.log (wealth W q X a s) - p s * Real.log (wealth W q X (fun _ => 1) s)
      ≤ p s * (wealth W q X a s / (m + D X s)) - p s := by
    intro s
    rw [hq, wealth_one hp1 hW hc hr s, ← hq]
    have hl := Real.log_le_sub_one_of_pos (div_pos (ha s) (hc s))
    rw [Real.log_div (ha s).ne' (hc s).ne'] at hl
    have := mul_le_mul_of_nonneg_left hl (hp s)
    nlinarith
  have hsum := sum_le_sum fun s (_ : s ∈ (univ : Finset S)) => hterm s
  have hR : ∑ s, (p s * (wealth W q X a s / (m + D X s)) - p s) = 0 := by
    rw [sum_sub_distrib, key, hp1, sub_self]
  rw [hR, sum_sub_distrib] at hsum
  unfold U
  linarith

/-- (iv) Price = expected payoff + `W` × covariance of payoff with inverse consumption. -/
theorem price_cov {p : S → ℝ} {W m : ℝ} {X : J → S → ℝ} (hp1 : ∑ s, p s = 1) (hW : 0 < W)
    (hr : phi p W X m = 0) (j : J) :
    price p W X m j = ∑ s, p s * X j s
      + W * (∑ s, p s * (X j s / (m + D X s)) - (∑ s, p s * X j s) * ∑ s, p s / (m + D X s)) := by
  rw [inv_mean hp1 hW hr]; unfold price; field_simp; ring

/-- (v) The projects together sell strictly below their total expected payoff. -/
theorem aggregate_discount {p : S → ℝ} {W m : ℝ} {X : J → S → ℝ} (hp : ∀ s, 0 ≤ p s)
    (hp1 : ∑ s, p s = 1) (hW : 0 < W) (hX : ∀ j s, 0 ≤ X j s) (hm : 0 < m)
    {s0 s1 : S} (h0p : 0 < p s0) (h0 : D X s0 = 0) (h1p : 0 < p s1) (h1 : 0 < D X s1)
    (hr : phi p W X m = 0) :
    ∑ j, price p W X m j < ∑ s, p s * D X s := by
  have hD := D_nonneg hX
  have hc : ∀ s, 0 < m + D X s := fun s => by linarith [hD s]
  have hED : 0 < ∑ s, p s * D X s :=
    lt_of_lt_of_le (mul_pos h1p h1) (single_le_sum (fun s _ => mul_nonneg (hp s) (hD s)) (mem_univ s1))
  set k := m + ∑ s, p s * D X s with hk
  have hk0 : 0 < k := by linarith
  have hEc : ∑ s, p s * (m + D X s) = k := by
    simp_rw [mul_add]
    rw [sum_add_distrib, ← sum_mul, hp1, one_mul]
  -- tangent bound p/c ≥ p (2k − c)/k², strict at s0
  have tang : ∀ s, p s * ((2 * k - (m + D X s)) / k ^ 2) ≤ p s / (m + D X s) := by
    intro s
    have hcs := hc s
    have e : p s / (m + D X s) - p s * ((2 * k - (m + D X s)) / k ^ 2)
        = p s * ((m + D X s - k) ^ 2 / ((m + D X s) * k ^ 2)) := by
      field_simp; ring
    have : 0 ≤ p s * ((m + D X s - k) ^ 2 / ((m + D X s) * k ^ 2)) :=
      mul_nonneg (hp s) (by positivity)
    linarith
  have tang0 : p s0 * ((2 * k - (m + D X s0)) / k ^ 2) < p s0 / (m + D X s0) := by
    have hcs := hc s0
    have e : p s0 / (m + D X s0) - p s0 * ((2 * k - (m + D X s0)) / k ^ 2)
        = p s0 * ((m + D X s0 - k) ^ 2 / ((m + D X s0) * k ^ 2)) := by
      field_simp; ring
    have hne : m + D X s0 - k ≠ 0 := by rw [h0, hk]; linarith
    have : 0 < p s0 * ((m + D X s0 - k) ^ 2 / ((m + D X s0) * k ^ 2)) :=
      mul_pos h0p (div_pos (lt_of_le_of_ne (sq_nonneg _) (Ne.symm (pow_ne_zero 2 hne))) (by positivity))
    linarith
  have hlt := sum_lt_sum (fun s (_ : s ∈ (univ : Finset S)) => tang s) ⟨s0, mem_univ s0, tang0⟩
  have hleft : ∑ s, p s * ((2 * k - (m + D X s)) / k ^ 2) = 1 / k := by
    have e : ∀ s, p s * ((2 * k - (m + D X s)) / k ^ 2)
        = (2 * k / k ^ 2) * p s - (1 / k ^ 2) * (p s * (m + D X s)) := fun s => by
      field_simp
    rw [sum_congr rfl fun s _ => e s, sum_sub_distrib, ← mul_sum, ← mul_sum, hp1, hEc]
    field_simp; ring
  rw [hleft, inv_mean hp1 hW hr] at hlt
  have hWk : W < k := by
    rwa [one_div_lt_one_div hk0 hW] at hlt
  rw [sum_price hp1 hW hc hr]
  linarith

end CorrelatedFailure

end

#print axioms CorrelatedFailure.root_exists
#print axioms CorrelatedFailure.sum_price
#print axioms CorrelatedFailure.optimal
#print axioms CorrelatedFailure.price_cov
#print axioms CorrelatedFailure.aggregate_discount
