import CorrelatedFailure
import StateContingentCRRA

/-! Stage 598 (draft): correlated failure pricing with CRRA utility.

Stage 595 prices several projects with correlated failures for a log household. Here the household has CRRA utility
`c^e / e` with `e = 1 − γ`, `e < 1`, `e ≠ 0` (every `γ > 0` except the log case `γ = 1`). Same economy: finite states,
probabilities `pr`, projects paying `X j s ≥ 0`, a joint-failure state `s0` of positive probability, a state `s1` of
positive probability with positive aggregate payoff, cash wealth `W`, cash paying one in every state (no interest).
Write `c = m + D` for consumption when the household keeps cash `m` and holds one share of every project, and
`g = c^(e−1)` for marginal utility.

(i)   `root_exists`: some `m ∈ (0, W)` solves `E[(m + D − W) g] = 0`.
(ii)  `sum_price`: at that root the prices `q j = E[X j g] / E[g]` sum to `W − m`.
(iii) `optimal`: holding one share of every project maximises expected CRRA utility over all holdings that keep
      wealth positive in every state (tangent bound of stage 477): all markets clear at once.
(iv)  `price_cov`: `q j = E[X j] + (E[X j g] − E[X j] E[g]) / E[g]`: price = expected payoff + covariance with
      marginal utility, discounted when the project pays where the others pay.
(v)   `aggregate_discount`: the projects together sell strictly below their total expected payoff
      (Chebyshev's sum inequality: `g` falls as `D` rises).

Status: PROVED ON PAPER, Lean draft not yet compiled. With stage 595 (γ = 1) this covers every γ > 0 for a
representative household. Different beliefs with incomplete markets and different γ across households remain OPEN. -/
noncomputable section
open Finset Set

namespace CorrelatedCRRA
open CorrelatedFailure

variable {S J : Type*} [Fintype S] [Fintype J]

/-- Marginal utility of consumption `m + D s`. -/
def g (X : J → S → ℝ) (e m : ℝ) (s : S) : ℝ := (m + D X s) ^ (e - 1)

/-- Clearing function in the cash level `m`. -/
def psi (pr : S → ℝ) (W : ℝ) (X : J → S → ℝ) (e m : ℝ) : ℝ :=
  ∑ s, pr s * ((m + D X s - W) * g X e m s)

/-- Share prices at cash level `m`. -/
def priceC (pr : S → ℝ) (X : J → S → ℝ) (e m : ℝ) (j : J) : ℝ :=
  (∑ s, pr s * (X j s * g X e m s)) / ∑ s, pr s * g X e m s

/-- Expected CRRA utility of final wealth. -/
def UC (pr : S → ℝ) (W : ℝ) (q : J → ℝ) (X : J → S → ℝ) (e : ℝ) (a : J → ℝ) : ℝ :=
  ∑ s, pr s * (wealth W q X a s ^ e / e)

/-- A sum of nonpositive terms is at most any one of them. -/
theorem sum_le_one_term {f : S → ℝ} (h : ∀ s, f s ≤ 0) (s0 : S) : ∑ s, f s ≤ f s0 := by
  classical
  rw [← add_sum_erase _ _ (mem_univ s0)]
  linarith [sum_nonpos fun s (_ : s ∈ univ.erase s0) => h s]

/-- Per-state bound used for the low end of the clearing function. -/
theorem term_le {m W d e : ℝ} (hm : 0 < m) (hmW : m ≤ W) (hd : 0 ≤ d) (he1 : e < 1) (he0 : e ≠ 0) :
    (m + d - W) * (m + d) ^ (e - 1) ≤ d ^ e := by
  rcases hd.eq_or_lt with h | h
  · subst h
    rw [Real.zero_rpow he0]
    have := Real.rpow_pos_of_pos (by linarith : (0:ℝ) < m + 0) (e - 1)
    nlinarith
  · have hpos := Real.rpow_pos_of_pos (by linarith : (0:ℝ) < m + d) (e - 1)
    have h1 : (m + d) ^ (e - 1) ≤ d ^ (e - 1) :=
      Real.rpow_le_rpow_of_nonpos h (by linarith) (by linarith)
    rw [Real.rpow_sub_one h.ne'] at h1
    calc (m + d - W) * (m + d) ^ (e - 1) ≤ d * (m + d) ^ (e - 1) :=
          mul_le_mul_of_nonneg_right (by linarith) hpos.le
      _ ≤ d * (d ^ e / d) := mul_le_mul_of_nonneg_left h1 h.le
      _ = d ^ e := by field_simp

/-- (i) A clearing cash level exists in `(0, W)`. -/
theorem root_exists {pr : S → ℝ} {W e : ℝ} {X : J → S → ℝ} (hp : ∀ s, 0 ≤ pr s) (_hp1 : ∑ s, pr s = 1)
    (hW : 0 < W) (hX : ∀ j s, 0 ≤ X j s) (he1 : e < 1) (he0 : e ≠ 0) {s0 s1 : S} (h0p : 0 < pr s0)
    (h0 : D X s0 = 0) (h1p : 0 < pr s1) (h1 : 0 < D X s1) :
    ∃ m ∈ Ioo 0 W, psi pr W X e m = 0 := by
  have hD := D_nonneg hX
  set B := ∑ s, pr s * D X s ^ e with hB
  have hB0 : 0 ≤ B := sum_nonneg fun s _ => mul_nonneg (hp s) (Real.rpow_nonneg (hD s) e)
  set L := 2 * (B + 1) / (pr s0 * W) with hL
  have hL0 : 0 < L := by positivity
  set m1 := min (W / 2) (L ^ (e - 1)⁻¹) with hm1
  have hm10 : 0 < m1 := lt_min (by positivity) (Real.rpow_pos_of_pos hL0 _)
  have hm1h : m1 ≤ W / 2 := min_le_left _ _
  have hm1W : m1 < W := by linarith
  have hm1L : L ≤ m1 ^ (e - 1) := by
    have h := Real.rpow_le_rpow_of_nonpos hm10 (min_le_right (W / 2) (L ^ (e - 1)⁻¹))
      (by linarith : e - 1 ≤ 0)
    rwa [Real.rpow_inv_rpow hL0.le (by linarith : e - 1 ≠ 0)] at h
  have hc : ContinuousOn (psi pr W X e) (Icc m1 W) := by
    unfold psi g
    apply continuousOn_finsetSum
    intro s _
    apply ContinuousOn.mul continuousOn_const
    apply ContinuousOn.mul (by fun_prop)
    apply ContinuousOn.rpow_const (by fun_prop)
    intro x hx
    left
    have := hD s; have := hx.1
    exact (by linarith : (0:ℝ) < x + D X s).ne'
  -- low end
  have hlow : psi pr W X e m1 < 0 := by
    set f : S → ℝ := fun s => pr s * ((m1 + D X s - W) * g X e m1 s) - pr s * D X s ^ e with hf
    have hfle : ∀ s, f s ≤ 0 := by
      intro s
      have := mul_le_mul_of_nonneg_left (term_le hm10 hm1W.le (hD s) he1 he0) (hp s)
      simp only [hf, g]; linarith
    have hsplit : psi pr W X e m1 = ∑ s, f s + B := by
      simp only [psi, hf, hB, sum_sub_distrib]; ring
    have hf0 : f s0 = pr s0 * ((m1 - W) * m1 ^ (e - 1)) := by
      simp only [hf, g, h0, add_zero, Real.zero_rpow he0, mul_zero, sub_zero]
    have hkey : pr s0 * W * L = 2 * (B + 1) := by rw [hL]; field_simp
    have hneg : (m1 - W) * m1 ^ (e - 1) ≤ -(W / 2) * L := by
      have hx := Real.rpow_pos_of_pos hm10 (e - 1)
      nlinarith
    have : f s0 ≤ -(B + 1) := by
      rw [hf0]
      have := mul_le_mul_of_nonneg_left hneg h0p.le
      nlinarith
    have := sum_le_one_term hfle s0
    rw [hsplit]; linarith
  -- high end
  have hhigh : 0 < psi pr W X e W := by
    have hg : ∀ s, 0 ≤ pr s * ((W + D X s - W) * g X e W s) := fun s => by
      unfold g
      exact mul_nonneg (hp s) (mul_nonneg (by linarith [hD s])
        (Real.rpow_nonneg (by linarith [hD s]) _))
    have hpos : 0 < pr s1 * ((W + D X s1 - W) * g X e W s1) := by
      unfold g
      exact mul_pos h1p (mul_pos (by linarith) (Real.rpow_pos_of_pos (by linarith) _))
    unfold psi
    exact lt_of_lt_of_le hpos (single_le_sum (fun s _ => hg s) (mem_univ s1))
  obtain ⟨m, hm, hm0⟩ := intermediate_value_Ioo hm1W.le hc ⟨hlow, hhigh⟩
  exact ⟨m, ⟨by linarith [hm.1], hm.2⟩, hm0⟩

omit [Fintype S] in
theorem g_pos {X : J → S → ℝ} {e m : ℝ} {s : S} (hc : 0 < m + D X s) : 0 < g X e m s :=
  Real.rpow_pos_of_pos hc _

theorem Eg_pos {pr : S → ℝ} {X : J → S → ℝ} {e m : ℝ} (hp : ∀ s, 0 ≤ pr s) (hc : ∀ s, 0 < m + D X s)
    {s0 : S} (h0p : 0 < pr s0) : 0 < ∑ s, pr s * g X e m s :=
  lt_of_lt_of_le (mul_pos h0p (g_pos (hc s0)))
    (single_le_sum (fun s _ => mul_nonneg (hp s) (g_pos (hc s)).le) (mem_univ s0))

/-- Root identity: `E[D g] = (W − m) E[g]`. -/
theorem root_id {pr : S → ℝ} {W e m : ℝ} {X : J → S → ℝ} (hr : psi pr W X e m = 0) :
    ∑ s, pr s * (D X s * g X e m s) = (W - m) * ∑ s, pr s * g X e m s := by
  have h : psi pr W X e m = ∑ s, pr s * (D X s * g X e m s) - (W - m) * ∑ s, pr s * g X e m s := by
    unfold psi; rw [mul_sum, ← sum_sub_distrib]; exact sum_congr rfl fun s _ => by ring
  linarith

/-- (ii) Prices sum to `W − m`. -/
theorem sum_price {pr : S → ℝ} {W e m : ℝ} {X : J → S → ℝ} (hp : ∀ s, 0 ≤ pr s)
    (hc : ∀ s, 0 < m + D X s) {s0 : S} (h0p : 0 < pr s0) (hr : psi pr W X e m = 0) :
    ∑ j, priceC pr X e m j = W - m := by
  have hE := (Eg_pos (e := e) hp hc h0p).ne'
  have e1 : ∑ j, priceC pr X e m j = (∑ s, pr s * (D X s * g X e m s)) / ∑ s, pr s * g X e m s := by
    unfold priceC
    rw [← sum_div]
    congr 1
    rw [sum_comm]
    refine sum_congr rfl fun s _ => ?_
    unfold D
    rw [sum_mul, mul_sum]
  rw [e1, root_id hr]
  field_simp

/-- Wealth from holding one share of every project is `m + D`. -/
theorem wealth_one {pr : S → ℝ} {W e m : ℝ} {X : J → S → ℝ} (hp : ∀ s, 0 ≤ pr s)
    (hc : ∀ s, 0 < m + D X s) {s0 : S} (h0p : 0 < pr s0) (hr : psi pr W X e m = 0) (s : S) :
    wealth W (priceC pr X e m) X (fun _ => 1) s = m + D X s := by
  unfold wealth
  simp only [mul_one, one_mul]
  rw [sum_price hp hc h0p hr]; unfold D; ring

/-- First-order condition for each project. -/
theorem foc {pr : S → ℝ} {X : J → S → ℝ} {e m : ℝ} (hp : ∀ s, 0 ≤ pr s) (hc : ∀ s, 0 < m + D X s)
    {s0 : S} (h0p : 0 < pr s0) (j : J) :
    ∑ s, pr s * (g X e m s * (X j s - priceC pr X e m j)) = 0 := by
  have hE := (Eg_pos (e := e) hp hc h0p).ne'
  have h : ∑ s, pr s * (g X e m s * (X j s - priceC pr X e m j))
      = ∑ s, pr s * (X j s * g X e m s) - priceC pr X e m j * ∑ s, pr s * g X e m s := by
    rw [mul_sum, ← sum_sub_distrib]; exact sum_congr rfl fun s _ => by ring
  rw [h]; unfold priceC; field_simp; ring

/-- (iii) One share of every project is optimal at these prices. -/
theorem optimal {pr : S → ℝ} {W e m : ℝ} {X : J → S → ℝ} (hp : ∀ s, 0 ≤ pr s) (he1 : e < 1) (he0 : e ≠ 0)
    (hc : ∀ s, 0 < m + D X s) {s0 : S} (h0p : 0 < pr s0) (hr : psi pr W X e m = 0) {a : J → ℝ}
    (ha : ∀ s, 0 < wealth W (priceC pr X e m) X a s) :
    UC pr W (priceC pr X e m) X e a ≤ UC pr W (priceC pr X e m) X e (fun _ => 1) := by
  set q := priceC pr X e m with hq
  have hdiff : ∀ s, wealth W q X a s - (m + D X s) = ∑ j, (a j - 1) * (X j s - q j) := by
    intro s
    rw [← wealth_one hp hc h0p hr s, ← hq]
    have e' : ∀ j, (a j - 1) * (X j s - q j) = a j * X j s - q j * a j - X j s + q j := fun j => by ring
    rw [sum_congr rfl fun j _ => e' j, sum_add_distrib, sum_sub_distrib, sum_sub_distrib]
    unfold wealth; simp only [mul_one, one_mul]; ring
  have hzero : ∑ s, pr s * (g X e m s * (wealth W q X a s - (m + D X s))) = 0 := by
    have e2 : ∀ s, pr s * (g X e m s * (wealth W q X a s - (m + D X s)))
        = ∑ j, (a j - 1) * (pr s * (g X e m s * (X j s - q j))) := by
      intro s; rw [hdiff s, mul_sum, mul_sum]
      exact sum_congr rfl fun j _ => by ring
    rw [sum_congr rfl fun s _ => e2 s, sum_comm]
    refine sum_eq_zero fun j _ => ?_
    rw [← mul_sum, hq, foc hp hc h0p j, mul_zero]
  have hterm : ∀ s, pr s * (wealth W q X a s ^ e / e)
      ≤ pr s * ((m + D X s) ^ e / e) + pr s * (g X e m s * (wealth W q X a s - (m + D X s))) := by
    intro s
    have ht := StateContingentCRRA.tangent he1.le he0 (ha s) (hc s)
    have := mul_le_mul_of_nonneg_left ht (hp s)
    unfold g; linarith [mul_add (pr s) ((m + D X s) ^ e / e)
      ((m + D X s) ^ (e - 1) * (wealth W q X a s - (m + D X s)))]
  have hsum := sum_le_sum fun s (_ : s ∈ (univ : Finset S)) => hterm s
  rw [sum_add_distrib, hzero, add_zero] at hsum
  have hw1 : ∀ s, wealth W q X (fun _ => 1) s = m + D X s := fun s => by
    rw [hq]; exact wealth_one hp hc h0p hr s
  unfold UC
  simp only [hw1]
  exact hsum

/-- (iv) Price = expected payoff + covariance with marginal utility over mean marginal utility. -/
theorem price_cov {pr : S → ℝ} {X : J → S → ℝ} {e m : ℝ} (hp : ∀ s, 0 ≤ pr s) (_hp1 : ∑ s, pr s = 1)
    (hc : ∀ s, 0 < m + D X s) {s0 : S} (h0p : 0 < pr s0) (j : J) :
    priceC pr X e m j = ∑ s, pr s * X j s
      + (∑ s, pr s * (X j s * g X e m s) - (∑ s, pr s * X j s) * ∑ s, pr s * g X e m s)
        / ∑ s, pr s * g X e m s := by
  have hE := (Eg_pos (e := e) hp hc h0p).ne'
  unfold priceC; field_simp; ring

/-- (v) The projects together sell strictly below their total expected payoff. -/
theorem aggregate_discount {pr : S → ℝ} {W e m : ℝ} {X : J → S → ℝ} (hp : ∀ s, 0 ≤ pr s)
    (hp1 : ∑ s, pr s = 1) (hX : ∀ j s, 0 ≤ X j s) (he1 : e < 1) (hm : 0 < m) {s0 s1 : S}
    (h0p : 0 < pr s0) (h0 : D X s0 = 0) (h1p : 0 < pr s1) (h1 : 0 < D X s1)
    (hr : psi pr W X e m = 0) :
    ∑ j, priceC pr X e m j < ∑ s, pr s * D X s := by
  have hD := D_nonneg hX
  have hc : ∀ s, 0 < m + D X s := fun s => by linarith [hD s]
  have hEg := Eg_pos (e := e) hp hc h0p
  -- g falls as D rises
  have hpair : ∀ s t, (D X s - D X t) * (g X e m s - g X e m t) ≤ 0 := by
    intro s t
    unfold g
    rcases le_total (D X s) (D X t) with h | h
    · have := Real.rpow_le_rpow_of_nonpos (hc s) (by linarith : m + D X s ≤ m + D X t)
        (by linarith : e - 1 ≤ 0)
      nlinarith
    · have := Real.rpow_le_rpow_of_nonpos (hc t) (by linarith : m + D X t ≤ m + D X s)
        (by linarith : e - 1 ≤ 0)
      nlinarith
  have hstrict : (D X s1 - D X s0) * (g X e m s1 - g X e m s0) < 0 := by
    unfold g
    have := Real.rpow_lt_rpow_of_neg (hc s0) (by linarith : m + D X s0 < m + D X s1)
      (by linarith : e - 1 < 0)
    rw [h0] at this ⊢
    nlinarith
  set F : S → S → ℝ := fun s t => pr s * pr t * ((D X s - D X t) * (g X e m s - g X e m t)) with hF
  have hFle : ∀ s t, F s t ≤ 0 := fun s t =>
    mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (hp s) (hp t)) (hpair s t)
  have hinner : ∀ s, ∑ t, F s t ≤ 0 := fun s => sum_nonpos fun t _ => hFle s t
  have hinner1 : ∑ t, F s1 t < 0 :=
    lt_of_le_of_lt (sum_le_one_term (hFle s1) s0)
      (mul_neg_of_pos_of_neg (mul_pos h1p h0p) hstrict)
  have htot : ∑ s, ∑ t, F s t < 0 := lt_of_le_of_lt (sum_le_one_term hinner s1) hinner1
  have hid : ∑ s, ∑ t, F s t
      = 2 * (∑ s, pr s * (D X s * g X e m s) - (∑ s, pr s * D X s) * ∑ s, pr s * g X e m s) := by
    have ex : ∀ s t, F s t = pr t * (pr s * (D X s * g X e m s)) + pr s * (pr t * (D X t * g X e m t))
        - (pr s * D X s) * (pr t * g X e m t) - (pr t * D X t) * (pr s * g X e m s) := fun s t => by
      simp only [hF]; ring
    simp only [ex, sum_add_distrib, sum_sub_distrib, ← sum_mul, ← mul_sum, hp1]
    ring
  rw [hid] at htot
  rw [sum_price hp hc h0p hr]
  have hDg := root_id hr
  have : (W - m) * ∑ s, pr s * g X e m s < (∑ s, pr s * D X s) * ∑ s, pr s * g X e m s := by
    linarith
  exact lt_of_mul_lt_mul_right this hEg.le

end CorrelatedCRRA

end

#print axioms CorrelatedCRRA.root_exists
#print axioms CorrelatedCRRA.sum_price
#print axioms CorrelatedCRRA.optimal
#print axioms CorrelatedCRRA.price_cov
#print axioms CorrelatedCRRA.aggregate_discount
