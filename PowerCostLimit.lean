import PowerCostFeedback
import RiskAverseLimit

/-! Stage 474 (draft): the limit of the power-cost holdings-feedback dynamic.

Stage 468: with cost `κc^p/p` household `i` adds `(b x_i)^r` to its holdings each date
(`b = θ/κ`, `r = 1/(p−1)`), and for `r ≤ 1` (`p ≥ 2`) the larger-to-smaller holdings ratio
never rises. Open were strict monotonicity and the limit.

(i) `step_contract`: for `0 ≤ r ≤ 1`, with `ρ = u_j/u_i ≥ 1` (Bernoulli: `ρ^r ≤ 1 + r(ρ−1)`),
    `ρ' − 1 ≤ (ρ − 1)(1 − (1−r)(b x_i)^r / (u_i + (b x_i)^r))`.
(ii) `strict_ratio_step`: for `r < 1` (`p > 2`) and `u_i < u_j` the ratio falls strictly.
(iii) `sum_iter_le`: total holdings grow by at most `n b^r` per date.
(iv) `share_lower`: every share stays at least `u_i / (n Σu)`.
(v) `ratio_tendsto_one`, `share_tendsto`: for `b > 0` and `0 ≤ r < 1` (costs steeper than
    quadratic) every holdings ratio converges to 1 and every share to `1/n`, using the
    harmonic contraction lemma of stage 473.

At `p = 2` (`r = 1`) ratios are frozen (462). Not proved: the limit for `1 < p < 2` (`r > 1`,
where stage 468 shows the ratio never falls); other cost families; power costs with
`lam > 0`. -/
noncomputable section
open scoped BigOperators
open Filter Topology

namespace PowerCostLimit
open HoldingsFeedback PowerCostFeedback

variable {H : Type*} [Fintype H] {b r : ℝ}

theorem step_contract {w : H → ℝ} (hpos : ∀ k, 0 < w k) (hb : 0 < b) (hr0 : 0 ≤ r)
    (hr1 : r ≤ 1) {i j : H} (hij : w i ≤ w j) :
    pstep b r w j / pstep b r w i - 1
      ≤ (w j / w i - 1) * (1 - (1 - r) * (b * x w i) ^ r / (w i + (b * x w i) ^ r)) := by
  have hxi : 0 < x w i := x_pos hpos i
  have hA := hpos i
  have hwj : w j = (w j / w i) * w i := by field_simp
  have hxj : x w j = (w j / w i) * x w i := by
    unfold x; rw [div_mul_div_comm, mul_comm (w j) (w i), mul_div_mul_left _ _ (hpos i).ne']
  set ρ := w j / w i with hρ
  have hρ1 : 1 ≤ ρ := (one_le_div (hpos i)).2 hij
  have hB : 0 < (b * x w i) ^ r := Real.rpow_pos_of_pos (mul_pos hb hxi) r
  have hpj : pstep b r w j = ρ * w i + (b * x w i) ^ r * ρ ^ r := by
    simp only [pstep]
    rw [hxj, show b * (ρ * x w i) = (b * x w i) * ρ by ring,
      Real.mul_rpow (mul_pos hb hxi).le (by linarith)]
    rw [← hwj]
  have hpi : pstep b r w i = w i + (b * x w i) ^ r := by simp only [pstep]
  have hbern : ρ ^ r ≤ 1 + r * (ρ - 1) := by
    have := rpow_one_add_le_one_add_mul_self (s := ρ - 1) (by linarith) hr0 hr1
    rwa [show 1 + (ρ - 1) = ρ by ring] at this
  rw [hpj, hpi]
  set B := (b * x w i) ^ r with hBdef
  have hden : 0 < w i + B := by linarith
  have key : (ρ * w i + B * ρ ^ r) / (w i + B) - 1
      = (ρ - 1) * (1 - (1 - r) * B / (w i + B)) + B * (ρ ^ r - 1 - r * (ρ - 1)) / (w i + B) := by
    field_simp
    ring
  rw [key]
  have hnum : B * (ρ ^ r - 1 - r * (ρ - 1)) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos hB.le (by linarith)
  have h2 := div_le_div_of_nonneg_right hnum hden.le
  rw [zero_div] at h2
  linarith

theorem strict_ratio_step {w : H → ℝ} (hpos : ∀ k, 0 < w k) (hb : 0 < b) (hr0 : 0 ≤ r)
    (hr1 : r < 1) {i j : H} (hij : w i < w j) :
    pstep b r w j / pstep b r w i < w j / w i := by
  have h := step_contract hpos hb hr0 hr1.le hij.le
  have hρ : 0 < w j / w i - 1 := by have := (one_lt_div (hpos i)).2 hij; linarith
  have hB : 0 < (b * x w i) ^ r := Real.rpow_pos_of_pos (mul_pos hb (x_pos hpos i)) r
  have hq : 0 < (1 - r) * (b * x w i) ^ r / (w i + (b * x w i) ^ r) :=
    div_pos (mul_pos (by linarith) hB) (by linarith [hpos i])
  nlinarith

theorem sum_step_le {w : H → ℝ} (hpos : ∀ k, 0 < w k) (hb : 0 < b) (hr0 : 0 ≤ r) :
    ∑ k, pstep b r w k ≤ ∑ k, w k + Fintype.card H * b ^ r := by
  simp only [pstep]
  rw [Finset.sum_add_distrib]
  have : ∑ k, (b * x w k) ^ r ≤ ∑ _k : H, b ^ r := Finset.sum_le_sum fun k _ =>
    Real.rpow_le_rpow (mul_nonneg hb.le (x_pos hpos k).le)
      (mul_le_of_le_one_right hb.le (RiskAverseFeedback.x_le_one hpos k)) hr0
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at this
  linarith

theorem sum_iter_le {u : H → ℝ} (hpos : ∀ k, 0 < u k) (hb : 0 < b) (hr0 : 0 ≤ r) (t : ℕ) :
    ∑ k, (pstep b r)^[t] u k ≤ ∑ k, u k + t * (Fintype.card H * b ^ r) := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [Function.iterate_succ_apply']
    have := sum_step_le (pos_iter (r := r) hpos hb t) hb hr0
    push_cast
    linarith

theorem ratio_le_init {u : H → ℝ} (hpos : ∀ k, 0 < u k) (hb : 0 < b) (hr0 : 0 ≤ r)
    (hr1 : r ≤ 1) {i k : H} (hik : u i ≤ u k) (t : ℕ) :
    (pstep b r)^[t] u k / (pstep b r)^[t] u i ≤ u k / u i := by
  induction t with
  | zero => simp
  | succ t ih => exact (ratio_antitone hpos hb hr0 hr1 hik t).trans ih

theorem share_lower {u : H → ℝ} (hpos : ∀ k, 0 < u k) (hb : 0 < b) (hr0 : 0 ≤ r)
    (hr1 : r ≤ 1) (i : H) (t : ℕ) :
    u i / (Fintype.card H * ∑ k, u k) ≤ x ((pstep b r)^[t] u) i := by
  have hN : 0 < ∑ k, u k := Finset.sum_pos (fun k _ => hpos k) ⟨i, Finset.mem_univ i⟩
  have hp := pos_iter (r := r) hpos hb t
  have hNt : 0 < ∑ k, (pstep b r)^[t] u k :=
    Finset.sum_pos (fun k _ => hp k) ⟨i, Finset.mem_univ i⟩
  have hui : u i ≤ ∑ k, u k := Finset.single_le_sum (fun k _ => (hpos k).le) (Finset.mem_univ i)
  have hk : ∀ k, (pstep b r)^[t] u k * u i ≤ (∑ k, u k) * (pstep b r)^[t] u i := by
    intro k
    rcases le_total (u k) (u i) with h | h
    · have := order_iter hpos hb hr0 h t
      nlinarith [hp i, hpos i]
    · have h1 := ratio_le_init hpos hb hr0 hr1 h t
      rw [div_le_div_iff₀ (hp i) (hpos i)] at h1
      have hk' : u k ≤ ∑ k, u k :=
        Finset.single_le_sum (fun k _ => (hpos k).le) (Finset.mem_univ k)
      nlinarith [hp i]
  have hsum : (∑ k, (pstep b r)^[t] u k) * u i
      ≤ Fintype.card H * ((∑ k, u k) * (pstep b r)^[t] u i) := by
    rw [Finset.sum_mul]
    calc _ ≤ ∑ _k : H, (∑ k, u k) * (pstep b r)^[t] u i := Finset.sum_le_sum fun k _ => hk k
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hc : (0 : ℝ) < Fintype.card H := Nat.cast_pos.2 (Fintype.card_pos_iff.2 ⟨i⟩)
  unfold x
  rw [div_le_div_iff₀ (by positivity) hNt]
  nlinarith

variable [Nonempty H]

theorem ratio_tendsto_one {u : H → ℝ} (hpos : ∀ k, 0 < u k) (hb : 0 < b) (hr0 : 0 ≤ r)
    (hr1 : r < 1) {i j : H} (hij : u i ≤ u j) :
    Tendsto (fun t => (pstep b r)^[t] u j / (pstep b r)^[t] u i) atTop (𝓝 1) := by
  set N0 := ∑ k, u k with hN0
  have hN : 0 < N0 := Finset.sum_pos (fun k _ => hpos k) ⟨i, Finset.mem_univ i⟩
  have hcard : (0 : ℝ) < Fintype.card H := Nat.cast_pos.2 Fintype.card_pos
  set c0 := u i / (Fintype.card H * N0) with hc0
  have hc00 : 0 < c0 := div_pos (hpos i) (by positivity)
  have hbr : 0 < b ^ r := Real.rpow_pos_of_pos hb r
  set M := N0 + Fintype.card H * b ^ r + b ^ r with hM
  have hM0 : 0 < M := by positivity
  have h1r : 0 < 1 - r := by linarith
  set C := (1 - r) * (b * c0) ^ r / M with hC
  have hC0 : 0 < C := div_pos (mul_pos h1r (Real.rpow_pos_of_pos (mul_pos hb hc00) r)) hM0
  set a : ℕ → ℝ := fun t => (pstep b r)^[t] u j / (pstep b r)^[t] u i - 1 with ha
  have ha0 : ∀ t, 0 ≤ a t := fun t => by
    have hp := pos_iter (r := r) hpos hb t
    have := (one_le_div (hp i)).2 (order_iter hpos hb hr0 hij t)
    simp only [ha]; linarith
  have hstep : ∀ t, a (t + 1) ≤ a t * (1 - C / ((t : ℝ) + 1)) := by
    intro t
    have hp := pos_iter (r := r) hpos hb t
    have hsc := step_contract hp hb hr0 hr1.le (order_iter hpos hb hr0 hij t)
    have hx := share_lower hpos hb hr0 hr1.le i t
    have hNt := sum_iter_le hpos hb hr0 t
    set w := (pstep b r)^[t] u with hw
    have hwi : w i ≤ ∑ k, w k := Finset.single_le_sum (fun k _ => (hp k).le) (Finset.mem_univ i)
    have hxb : (b * x w i) ^ r ≤ b ^ r :=
      Real.rpow_le_rpow (mul_nonneg hb.le (x_pos hp i).le)
        (mul_le_of_le_one_right hb.le (RiskAverseFeedback.x_le_one hp i)) hr0
    have hxc : (b * c0) ^ r ≤ (b * x w i) ^ r :=
      Real.rpow_le_rpow (by positivity) (mul_le_mul_of_nonneg_left hx hb.le) hr0
    have ht0 : (0 : ℝ) ≤ t := Nat.cast_nonneg t
    have hD0 : 0 < w i + (b * x w i) ^ r := by
      have := Real.rpow_pos_of_pos (mul_pos hb (x_pos hp i)) r; linarith [hp i]
    have hDle : w i + (b * x w i) ^ r ≤ M * ((t : ℝ) + 1) := by
      have hK : 0 ≤ (Fintype.card H : ℝ) * b ^ r := by positivity
      simp only [hM]
      nlinarith
    have hB : C / ((t : ℝ) + 1) ≤ (1 - r) * (b * x w i) ^ r / (w i + (b * x w i) ^ r) := by
      rw [hC, div_div]
      calc (1 - r) * (b * c0) ^ r / (M * ((t : ℝ) + 1))
          ≤ (1 - r) * (b * x w i) ^ r / (M * ((t : ℝ) + 1)) :=
            div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hxc h1r.le) (by positivity)
        _ ≤ _ := div_le_div_of_nonneg_left
            (mul_nonneg h1r.le (Real.rpow_nonneg (mul_nonneg hb.le (x_pos hp i).le) _)) hD0 hDle
    have hat : a (t + 1) = pstep b r w j / pstep b r w i - 1 := by
      simp only [ha, hw, Function.iterate_succ_apply']
    rw [hat]
    calc _ ≤ (w j / w i - 1)
          * (1 - (1 - r) * (b * x w i) ^ r / (w i + (b * x w i) ^ r)) := hsc
      _ ≤ a t * (1 - C / ((t : ℝ) + 1)) :=
          mul_le_mul_of_nonneg_left (by linarith) (ha0 t)
  have hlim := RiskAverseLimit.contract_tendsto a (fun t => C / ((t : ℝ) + 1)) hC0 ha0 hstep
    (fun t => le_rfl)
  have := hlim.add_const 1
  simp only [zero_add] at this
  refine this.congr fun t => ?_
  simp only [ha]; ring

theorem ratio_tendsto_one' {u : H → ℝ} (hpos : ∀ k, 0 < u k) (hb : 0 < b) (hr0 : 0 ≤ r)
    (hr1 : r < 1) (i j : H) :
    Tendsto (fun t => (pstep b r)^[t] u j / (pstep b r)^[t] u i) atTop (𝓝 1) := by
  rcases le_total (u i) (u j) with h | h
  · exact ratio_tendsto_one hpos hb hr0 hr1 h
  · have := (ratio_tendsto_one hpos hb hr0 hr1 h).inv₀ one_ne_zero
    simp only [inv_one] at this
    refine this.congr fun t => ?_
    simp only [inv_div]

theorem share_tendsto {u : H → ℝ} (hpos : ∀ k, 0 < u k) (hb : 0 < b) (hr0 : 0 ≤ r)
    (hr1 : r < 1) (i : H) :
    Tendsto (fun t => x ((pstep b r)^[t] u) i) atTop (𝓝 (1 / Fintype.card H)) := by
  have hs : Tendsto (fun t => ∑ k, (pstep b r)^[t] u k / (pstep b r)^[t] u i) atTop
      (𝓝 (∑ _k : H, (1 : ℝ))) :=
    tendsto_finsetSum _ fun k _ => ratio_tendsto_one' hpos hb hr0 hr1 i k
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one] at hs
  have hcard : (Fintype.card H : ℝ) ≠ 0 := (Nat.cast_pos.2 Fintype.card_pos).ne'
  have := hs.inv₀ hcard
  rw [← one_div] at this
  refine this.congr fun t => ?_
  unfold x
  rw [← Finset.sum_div, inv_div]

end PowerCostLimit

end

#print axioms PowerCostLimit.step_contract
#print axioms PowerCostLimit.strict_ratio_step
#print axioms PowerCostLimit.sum_step_le
#print axioms PowerCostLimit.sum_iter_le
#print axioms PowerCostLimit.ratio_le_init
#print axioms PowerCostLimit.share_lower
#print axioms PowerCostLimit.ratio_tendsto_one
#print axioms PowerCostLimit.ratio_tendsto_one'
#print axioms PowerCostLimit.share_tendsto
