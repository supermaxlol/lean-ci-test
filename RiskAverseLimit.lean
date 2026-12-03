import RiskAverseFeedback

/-! Stage 473 (draft): the limit of the risk-averse holdings-feedback dynamic.

Stage 467 showed that under pure pro-rata payout with mean-variance contributors (risk
penalty `v`, cost `κ`) the larger-to-smaller holdings ratio never rises when `v ≤ κ`. Open
were strict decrease, the limit, and `v > κ`.

(i) `core`, `step_contract`: one step contracts the excess ratio:
    `r' − 1 ≤ (r − 1)(1 − 2θv x_i² / ((N(κ+v) + θ)(κ+v)))`, with `r = u_j/u_i ≥ 1`.
(ii) `strict_ratio_step`: if `θ, v > 0` and `u_i < u_j`, the ratio falls strictly.
(iii) `sum_step_le`, `sum_iter_le`: total holdings grow by at most `θ/κ` per date.
(iv) `share_lower`: when `v ≤ κ`, every share stays at least `u_i / (n Σu)`.
(v) `contract_tendsto`: if `a_{t+1} ≤ a_t(1 − b_t)`, `a ≥ 0` and `b_t ≥ c/(t+1)` with `c > 0`,
    then `a_t → 0` (harmonic divergence).
(vi) `ratio_tendsto_one`: if `θ > 0` and `0 < v ≤ κ`, every holdings ratio converges to 1.
(vii) `share_tendsto`: so every share converges to `1/n`: risk aversion alone equalises
     ownership in the long run under pure pro-rata payout. (With `v = 0`, stage 467
     `ratio_eq_of_v_zero`, ratios are frozen.)
(viii) `order_reversal`: for `v > κ` the order of holdings can reverse in one step
      (`θ = κ = 1`, `v = 9`, holdings `1/60, 1/30` become `11/60, 10/60`), so the stage-467
      monotonicity argument does not extend to `v > κ`.

Not proved: the rate of convergence beyond the harmonic bound; the limit for `v > κ`; risk
aversion combined with `lam > 0`. -/
noncomputable section
open scoped BigOperators
open Filter Topology

namespace RiskAverseLimit
open HoldingsFeedback RiskAverseFeedback

theorem core {N θ κ v xi r : ℝ} (hN : 0 < N) (hθ : 0 ≤ θ) (hκ : 0 < κ) (hv : 0 ≤ v)
    (hxi : 0 < xi) (hxi1 : xi ≤ 1) (hr : 1 ≤ r) (hxj1 : r * xi ≤ 1) :
    r * ((1 + θ / (N * (κ + v * (r * xi) ^ 2))) / (1 + θ / (N * (κ + v * xi ^ 2)))) - 1
      ≤ (r - 1) * (1 - 2 * θ * v * xi ^ 2 / ((N * (κ + v) + θ) * (κ + v))) := by
  have hdi : 0 < κ + v * xi ^ 2 := by positivity
  have hdj : 0 < κ + v * (r * xi) ^ 2 := by positivity
  have hP : 0 < (N * (κ + v * xi ^ 2) + θ) * (κ + v * (r * xi) ^ 2) := by positivity
  have hQ : 0 < (N * (κ + v) + θ) * (κ + v) := by positivity
  have e1 : r * ((1 + θ / (N * (κ + v * (r * xi) ^ 2))) / (1 + θ / (N * (κ + v * xi ^ 2)))) - 1
      = (r * (N * (κ + v * (r * xi) ^ 2) + θ) * (κ + v * xi ^ 2)
          - (N * (κ + v * xi ^ 2) + θ) * (κ + v * (r * xi) ^ 2))
        / ((N * (κ + v * xi ^ 2) + θ) * (κ + v * (r * xi) ^ 2)) := by
    rw [eq_div_iff hP.ne']
    field_simp
  have hexact : r * (N * (κ + v * (r * xi) ^ 2) + θ) * (κ + v * xi ^ 2)
      - (N * (κ + v * xi ^ 2) + θ) * (κ + v * (r * xi) ^ 2)
      ≤ (r - 1) * ((N * (κ + v * xi ^ 2) + θ) * (κ + v * (r * xi) ^ 2) - 2 * θ * v * xi ^ 2) := by
    have hid : (r - 1) * ((N * (κ + v * xi ^ 2) + θ) * (κ + v * (r * xi) ^ 2)
          - 2 * θ * v * xi ^ 2)
        - (r * (N * (κ + v * (r * xi) ^ 2) + θ) * (κ + v * xi ^ 2)
          - (N * (κ + v * xi ^ 2) + θ) * (κ + v * (r * xi) ^ 2))
        = θ * v * xi ^ 2 * ((r - 1) ^ 2 * (r + 2)) := by ring
    have : 0 ≤ θ * v * xi ^ 2 * ((r - 1) ^ 2 * (r + 2)) :=
      mul_nonneg (by positivity) (mul_nonneg (sq_nonneg _) (by linarith))
    linarith
  have hxi2 : xi ^ 2 ≤ 1 := pow_le_one₀ hxi.le hxi1
  have hxj2 : (r * xi) ^ 2 ≤ 1 := pow_le_one₀ (by positivity) hxj1
  have hdi1 : κ + v * xi ^ 2 ≤ κ + v := by nlinarith
  have hdj1 : κ + v * (r * xi) ^ 2 ≤ κ + v := by nlinarith
  have hPQ : (N * (κ + v * xi ^ 2) + θ) * (κ + v * (r * xi) ^ 2)
      ≤ (N * (κ + v) + θ) * (κ + v) :=
    mul_le_mul (by nlinarith) hdj1 hdj.le (by positivity)
  have hb : 2 * θ * v * xi ^ 2 / ((N * (κ + v) + θ) * (κ + v))
      ≤ 2 * θ * v * xi ^ 2 / ((N * (κ + v * xi ^ 2) + θ) * (κ + v * (r * xi) ^ 2)) :=
    div_le_div_of_nonneg_left (by positivity) hP hPQ
  rw [e1]
  calc _ ≤ (r - 1) * ((N * (κ + v * xi ^ 2) + θ) * (κ + v * (r * xi) ^ 2) - 2 * θ * v * xi ^ 2)
        / ((N * (κ + v * xi ^ 2) + θ) * (κ + v * (r * xi) ^ 2)) :=
        div_le_div_of_nonneg_right hexact hP.le
    _ = (r - 1) * (1 - 2 * θ * v * xi ^ 2
          / ((N * (κ + v * xi ^ 2) + θ) * (κ + v * (r * xi) ^ 2))) := by
        field_simp
    _ ≤ (r - 1) * (1 - 2 * θ * v * xi ^ 2 / ((N * (κ + v) + θ) * (κ + v))) :=
        mul_le_mul_of_nonneg_left (by linarith) (by linarith)

variable {H : Type*} [Fintype H] [Nonempty H] {θ κ v : ℝ}

omit [Nonempty H] in
theorem step_contract {w : H → ℝ} (hpos : ∀ k, 0 < w k) (hθ : 0 ≤ θ) (hκ : 0 < κ)
    (hv : 0 ≤ v) {i j : H} (hij : w i ≤ w j) :
    rstep θ κ v w j / rstep θ κ v w i - 1
      ≤ (w j / w i - 1)
        * (1 - 2 * θ * v * x w i ^ 2 / (((∑ k, w k) * (κ + v) + θ) * (κ + v))) := by
  have hN : 0 < ∑ k, w k := Finset.sum_pos (fun k _ => hpos k) ⟨i, Finset.mem_univ i⟩
  have hxi : 0 < x w i := div_pos (hpos i) hN
  have hxj : x w j = (w j / w i) * x w i := by
    unfold x; rw [div_mul_div_comm, mul_comm (w j) (w i), mul_div_mul_left _ _ (hpos i).ne']
  have hr : 1 ≤ w j / w i := (one_le_div (hpos i)).2 hij
  have hc := core hN hθ hκ hv hxi (x_le_one hpos i) hr (by rw [← hxj]; exact x_le_one hpos j)
  rw [rstep_eq, rstep_eq, hxj, mul_div_mul_comm]
  exact hc

omit [Nonempty H] in
theorem strict_ratio_step {w : H → ℝ} (hpos : ∀ k, 0 < w k) (hθ : 0 < θ) (hκ : 0 < κ)
    (hv : 0 < v) {i j : H} (hij : w i < w j) :
    rstep θ κ v w j / rstep θ κ v w i < w j / w i := by
  have hN : 0 < ∑ k, w k := Finset.sum_pos (fun k _ => hpos k) ⟨i, Finset.mem_univ i⟩
  have hxi : 0 < x w i := div_pos (hpos i) hN
  have h := step_contract hpos hθ.le hκ hv.le hij.le
  have hr : 0 < w j / w i - 1 := by
    have := (one_lt_div (hpos i)).2 hij; linarith
  have hB : 0 < 2 * θ * v * x w i ^ 2 / (((∑ k, w k) * (κ + v) + θ) * (κ + v)) := by
    positivity
  nlinarith

omit [Nonempty H] in
theorem sum_step_le {w : H → ℝ} (hpos : ∀ k, 0 < w k) (hθ : 0 ≤ θ) (hκ : 0 < κ) (hv : 0 ≤ v)
    (i : H) : ∑ k, rstep θ κ v w k ≤ ∑ k, w k + θ / κ := by
  have hN : 0 < ∑ k, w k := Finset.sum_pos (fun k _ => hpos k) ⟨i, Finset.mem_univ i⟩
  simp only [rstep]
  rw [Finset.sum_add_distrib]
  have hle : ∑ k, rcontrib θ κ v w k ≤ ∑ k, θ * x w k / κ := Finset.sum_le_sum fun k _ => by
    unfold rcontrib
    have := x_nonneg hpos k
    exact div_le_div_of_nonneg_left (mul_nonneg hθ this) hκ
      (le_add_of_nonneg_right (by positivity))
  have hx1 : ∑ k, x w k = 1 := by unfold x; rw [← Finset.sum_div, div_self hN.ne']
  have hs : ∑ k, θ * x w k / κ = θ / κ := by
    rw [← Finset.sum_div, ← Finset.mul_sum, hx1, mul_one]
  linarith

omit [Nonempty H] in
theorem sum_iter_le {u : H → ℝ} (hpos : ∀ k, 0 < u k) (hθ : 0 ≤ θ) (hκ : 0 < κ) (hv : 0 ≤ v)
    (i : H) (t : ℕ) :
    ∑ k, (rstep θ κ v)^[t] u k ≤ ∑ k, u k + t * (θ / κ) := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [Function.iterate_succ_apply']
    have := sum_step_le (pos_iter hpos hθ hκ hv t) hθ hκ hv i
    push_cast
    linarith

omit [Nonempty H] in
theorem ratio_le_init {u : H → ℝ} (hpos : ∀ k, 0 < u k) (hθ : 0 ≤ θ) (hκ : 0 < κ)
    (hv : 0 ≤ v) (hvk : v ≤ κ) {i k : H} (hik : u i ≤ u k) (t : ℕ) :
    (rstep θ κ v)^[t] u k / (rstep θ κ v)^[t] u i ≤ u k / u i := by
  induction t with
  | zero => simp
  | succ t ih => exact (ratio_antitone hpos hθ hκ hv hvk hik t).trans ih

omit [Nonempty H] in
theorem share_lower {u : H → ℝ} (hpos : ∀ k, 0 < u k) (hθ : 0 ≤ θ) (hκ : 0 < κ) (hv : 0 ≤ v)
    (hvk : v ≤ κ) (i : H) (t : ℕ) :
    u i / (Fintype.card H * ∑ k, u k) ≤ x ((rstep θ κ v)^[t] u) i := by
  have hN : 0 < ∑ k, u k := Finset.sum_pos (fun k _ => hpos k) ⟨i, Finset.mem_univ i⟩
  have hp := pos_iter hpos hθ hκ hv t
  have hNt : 0 < ∑ k, (rstep θ κ v)^[t] u k :=
    Finset.sum_pos (fun k _ => hp k) ⟨i, Finset.mem_univ i⟩
  have hui : u i ≤ ∑ k, u k := Finset.single_le_sum (fun k _ => (hpos k).le) (Finset.mem_univ i)
  have hk : ∀ k, (rstep θ κ v)^[t] u k * u i ≤ (∑ k, u k) * (rstep θ κ v)^[t] u i := by
    intro k
    rcases le_total (u k) (u i) with h | h
    · have := order_iter hpos hθ hκ hv hvk h t
      nlinarith [hp i, hpos i]
    · have h1 := ratio_le_init hpos hθ hκ hv hvk h t
      rw [div_le_div_iff₀ (hp i) (hpos i)] at h1
      have hk' : u k ≤ ∑ k, u k :=
        Finset.single_le_sum (fun k _ => (hpos k).le) (Finset.mem_univ k)
      nlinarith [hp i]
  have hsum : (∑ k, (rstep θ κ v)^[t] u k) * u i
      ≤ Fintype.card H * ((∑ k, u k) * (rstep θ κ v)^[t] u i) := by
    rw [Finset.sum_mul]
    calc _ ≤ ∑ _k : H, (∑ k, u k) * (rstep θ κ v)^[t] u i := Finset.sum_le_sum fun k _ => hk k
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hc : (0 : ℝ) < Fintype.card H := Nat.cast_pos.2 (Fintype.card_pos_iff.2 ⟨i⟩)
  unfold x
  rw [div_le_div_iff₀ (by positivity) hNt]
  nlinarith

theorem contract_tendsto (a b : ℕ → ℝ) {c : ℝ} (hc : 0 < c) (ha : ∀ t, 0 ≤ a t)
    (hstep : ∀ t, a (t + 1) ≤ a t * (1 - b t)) (hb : ∀ t : ℕ, c / ((t : ℝ) + 1) ≤ b t) :
    Tendsto a atTop (𝓝 0) := by
  have hexp : ∀ t, a t ≤ a 0 * Real.exp (-(∑ s ∈ Finset.range t, b s)) := by
    intro t
    induction t with
    | zero => simp
    | succ t ih =>
      rw [Finset.sum_range_succ, neg_add, Real.exp_add]
      have h1 : 1 - b t ≤ Real.exp (-b t) := by linarith [Real.add_one_le_exp (-b t)]
      calc a (t + 1) ≤ a t * (1 - b t) := hstep t
        _ ≤ a t * Real.exp (-b t) := mul_le_mul_of_nonneg_left h1 (ha t)
        _ ≤ a 0 * Real.exp (-(∑ s ∈ Finset.range t, b s)) * Real.exp (-b t) :=
          mul_le_mul_of_nonneg_right ih (Real.exp_pos _).le
        _ = _ := by ring
  have hS : Tendsto (fun t => ∑ s ∈ Finset.range t, b s) atTop atTop := by
    refine tendsto_atTop_mono (fun t => ?_) (Real.tendsto_sum_range_one_div_nat_succ_atTop.const_mul_atTop hc)
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun s _ => by rw [mul_one_div]; exact hb s
  have hE : Tendsto (fun t => a 0 * Real.exp (-(∑ s ∈ Finset.range t, b s))) atTop (𝓝 0) := by
    simpa using (Real.tendsto_exp_neg_atTop_nhds_zero.comp hS).const_mul (a 0)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hE ha hexp

theorem ratio_tendsto_one {u : H → ℝ} (hpos : ∀ k, 0 < u k) (hθ : 0 < θ) (hκ : 0 < κ)
    (hv : 0 < v) (hvk : v ≤ κ) {i j : H} (hij : u i ≤ u j) :
    Tendsto (fun t => (rstep θ κ v)^[t] u j / (rstep θ κ v)^[t] u i) atTop (𝓝 1) := by
  set N0 := ∑ k, u k with hN0
  have hN : 0 < N0 := Finset.sum_pos (fun k _ => hpos k) ⟨i, Finset.mem_univ i⟩
  have hcard : (0 : ℝ) < Fintype.card H := Nat.cast_pos.2 Fintype.card_pos
  set c0 := u i / (Fintype.card H * N0) with hc0
  have hc00 : 0 < c0 := div_pos (hpos i) (by positivity)
  set M := ((N0 + θ / κ) * (κ + v) + θ) * (κ + v) with hM
  have hM0 : 0 < M := by positivity
  set C := 2 * θ * v * c0 ^ 2 / M with hC
  have hC0 : 0 < C := by positivity
  set a : ℕ → ℝ := fun t => (rstep θ κ v)^[t] u j / (rstep θ κ v)^[t] u i - 1 with ha
  have ha0 : ∀ t, 0 ≤ a t := fun t => by
    have hp := pos_iter hpos hθ.le hκ hv.le t
    have := (one_le_div (hp i)).2 (order_iter hpos hθ.le hκ hv.le hvk hij t)
    simp only [ha]; linarith
  have hstep : ∀ t, a (t + 1) ≤ a t * (1 - C / ((t : ℝ) + 1)) := by
    intro t
    have hp := pos_iter hpos hθ.le hκ hv.le t
    have hsc := step_contract hp hθ.le hκ hv.le (order_iter hpos hθ.le hκ hv.le hvk hij t)
    set w := (rstep θ κ v)^[t] u with hw
    have hx := share_lower hpos hθ.le hκ hv.le hvk i t
    rw [← hw] at hx
    have hNt := sum_iter_le hpos hθ.le hκ hv.le i t
    rw [← hw] at hNt
    have hNt0 : 0 < ∑ k, w k := Finset.sum_pos (fun k _ => hp k) ⟨i, Finset.mem_univ i⟩
    have ht0 : (0 : ℝ) ≤ t := Nat.cast_nonneg t
    have hD0 : 0 < ((∑ k, w k) * (κ + v) + θ) * (κ + v) := by positivity
    have hDle : ((∑ k, w k) * (κ + v) + θ) * (κ + v) ≤ M * ((t : ℝ) + 1) := by
      have hθκ : 0 ≤ θ / κ := div_nonneg hθ.le hκ.le
      have h1 : ∑ k, w k ≤ ((t : ℝ) + 1) * (N0 + θ / κ) := by nlinarith
      have h2 : (∑ k, w k) * (κ + v) + θ ≤ ((t : ℝ) + 1) * ((N0 + θ / κ) * (κ + v) + θ) := by
        nlinarith
      simp only [hM]
      nlinarith
    have hxx : c0 ^ 2 ≤ x w i ^ 2 := pow_le_pow_left₀ hc00.le hx 2
    have hB : C / ((t : ℝ) + 1)
        ≤ 2 * θ * v * x w i ^ 2 / (((∑ k, w k) * (κ + v) + θ) * (κ + v)) := by
      rw [hC, div_div]
      calc 2 * θ * v * c0 ^ 2 / (M * ((t : ℝ) + 1))
          ≤ 2 * θ * v * x w i ^ 2 / (M * ((t : ℝ) + 1)) :=
            div_le_div_of_nonneg_right (by nlinarith [mul_pos hθ hv]) (by positivity)
        _ ≤ _ := div_le_div_of_nonneg_left (by positivity) hD0 hDle
    have hat : a (t + 1) = rstep θ κ v w j / rstep θ κ v w i - 1 := by
      simp only [ha, hw, Function.iterate_succ_apply']
    rw [hat]
    calc _ ≤ (w j / w i - 1)
          * (1 - 2 * θ * v * x w i ^ 2 / (((∑ k, w k) * (κ + v) + θ) * (κ + v))) := hsc
      _ ≤ a t * (1 - C / ((t : ℝ) + 1)) :=
          mul_le_mul_of_nonneg_left (by linarith) (ha0 t)
  have hlim := contract_tendsto a (fun t => C / ((t : ℝ) + 1)) hC0 ha0 hstep (fun t => le_rfl)
  have := hlim.add_const 1
  simp only [zero_add] at this
  refine this.congr fun t => ?_
  simp only [ha]; ring

theorem ratio_tendsto_one' {u : H → ℝ} (hpos : ∀ k, 0 < u k) (hθ : 0 < θ) (hκ : 0 < κ)
    (hv : 0 < v) (hvk : v ≤ κ) (i j : H) :
    Tendsto (fun t => (rstep θ κ v)^[t] u j / (rstep θ κ v)^[t] u i) atTop (𝓝 1) := by
  rcases le_total (u i) (u j) with h | h
  · exact ratio_tendsto_one hpos hθ hκ hv hvk h
  · have := (ratio_tendsto_one hpos hθ hκ hv hvk h).inv₀ one_ne_zero
    simp only [inv_one] at this
    refine this.congr fun t => ?_
    simp only [inv_div]

theorem share_tendsto {u : H → ℝ} (hpos : ∀ k, 0 < u k) (hθ : 0 < θ) (hκ : 0 < κ)
    (hv : 0 < v) (hvk : v ≤ κ) (i : H) :
    Tendsto (fun t => x ((rstep θ κ v)^[t] u) i) atTop (𝓝 (1 / Fintype.card H)) := by
  have hs : Tendsto (fun t => ∑ k, (rstep θ κ v)^[t] u k / (rstep θ κ v)^[t] u i) atTop
      (𝓝 (∑ _k : H, (1 : ℝ))) :=
    tendsto_finsetSum _ fun k _ => ratio_tendsto_one' hpos hθ hκ hv hvk i k
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one] at hs
  have hcard : (Fintype.card H : ℝ) ≠ 0 := (Nat.cast_pos.2 Fintype.card_pos).ne'
  have := hs.inv₀ hcard
  rw [← one_div] at this
  refine this.congr fun t => ?_
  have hp := pos_iter hpos hθ.le hκ hv.le t
  unfold x
  rw [← Finset.sum_div, inv_div]

/-- For `v > κ` the order of holdings can reverse in one step. -/
theorem order_reversal :
    rstep (H := Fin 2) 1 1 9 ![1 / 60, 1 / 30] 1 < rstep 1 1 9 ![1 / 60, 1 / 30] 0 ∧
      (![1 / 60, 1 / 30] : Fin 2 → ℝ) 0 < ![1 / 60, 1 / 30] 1 := by
  constructor
  · norm_num [rstep, rcontrib, x, Fin.sum_univ_two]
  · norm_num

end RiskAverseLimit

end

#print axioms RiskAverseLimit.core
#print axioms RiskAverseLimit.step_contract
#print axioms RiskAverseLimit.strict_ratio_step
#print axioms RiskAverseLimit.sum_step_le
#print axioms RiskAverseLimit.sum_iter_le
#print axioms RiskAverseLimit.ratio_le_init
#print axioms RiskAverseLimit.share_lower
#print axioms RiskAverseLimit.contract_tendsto
#print axioms RiskAverseLimit.ratio_tendsto_one
#print axioms RiskAverseLimit.ratio_tendsto_one'
#print axioms RiskAverseLimit.share_tendsto
#print axioms RiskAverseLimit.order_reversal
