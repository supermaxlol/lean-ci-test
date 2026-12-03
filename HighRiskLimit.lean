import RiskAverseLimit
import BoundedMixedLimit

/-! Stage 484 (draft): the risk-averse holdings-feedback limit for every risk penalty `v > 0`.

Stage 473 proved that under pure pro-rata payout with mean-variance contributors (risk
penalty `v`, cost `κ`) every share converges to `1/n` when `0 < v ≤ κ`, and showed
(`order_reversal`) that for `v > κ` the order of holdings can reverse, so its monotone
argument fails. Here the condition `v ≤ κ` is removed.

`ex w i j = max(w_j/w_i, w_i/w_j) − 1` measures how unequal two holdings are, in either order.

(i) `pair_step`: one step gives
    `ex' ≤ max(ex · (1 − B), θ/(N κ))`, where `B > 0` is the stage-473 contraction factor of
    the smaller holder and `N` is total holdings. A reversal can happen, but it overshoots by
    at most `θ/(N κ)`.
(ii) `sum_iter_ge`: total holdings grow by at least `θ/(κ+v)` per date, so `θ/(N_t κ) → 0`.
(iii) `ex_bound`, `share_lower`: inequality stays bounded, so every share stays bounded
      away from zero.
(iv) `ex_tendsto`: so `ex → 0` (stage 479 `max_contract_tendsto`).
(v) `ratio_tendsto_one`, `share_tendsto`: for every `θ > 0`, `κ > 0`, `v > 0`, every holdings
    ratio converges to 1 and every share to `1/n`. Risk aversion of any strength equalises
    ownership in the long run under pure pro-rata payout; large risk aversion can reorder
    holdings along the way but not prevent convergence.

Not proved: rates of convergence; risk aversion combined with `lam > 0`. -/
noncomputable section
open scoped BigOperators
open Filter Topology

namespace HighRiskLimit
open HoldingsFeedback RiskAverseFeedback RiskAverseLimit

variable {H : Type*} [Fintype H] [Nonempty H] {θ κ v : ℝ}

/-- Two-sided inequality of a pair. -/
def ex (w : H → ℝ) (i j : H) : ℝ := max (w j / w i) (w i / w j) - 1

/-- The stage-473 contraction factor at holder `i`. -/
def Bf (θ κ v : ℝ) (w : H → ℝ) (i : H) : ℝ :=
  2 * θ * v * x w i ^ 2 / (((∑ k, w k) * (κ + v) + θ) * (κ + v))

omit [Fintype H] [Nonempty H] in
theorem ex_symm (w : H → ℝ) (i j : H) : ex w i j = ex w j i := by
  unfold ex; rw [max_comm]

omit [Fintype H] [Nonempty H] in
theorem ex_of_le {w : H → ℝ} (hpos : ∀ k, 0 < w k) {i j : H} (hij : w i ≤ w j) :
    ex w i j = w j / w i - 1 := by
  unfold ex
  rw [max_eq_left]
  exact le_trans ((div_le_one (hpos j)).2 hij) ((one_le_div (hpos i)).2 hij)

omit [Fintype H] [Nonempty H] in
theorem ex_nonneg {w : H → ℝ} (hpos : ∀ k, 0 < w k) (i j : H) : 0 ≤ ex w i j := by
  rcases le_total (w i) (w j) with h | h
  · rw [ex_of_le hpos h]; have := (one_le_div (hpos i)).2 h; linarith
  · rw [ex_symm, ex_of_le hpos h]; have := (one_le_div (hpos j)).2 h; linarith

omit [Nonempty H] in
theorem Bf_nonneg {w : H → ℝ} (hpos : ∀ k, 0 < w k) (hθ : 0 ≤ θ) (hκ : 0 < κ) (hv : 0 ≤ v)
    (i : H) : 0 ≤ Bf θ κ v w i := by
  have hN : 0 < ∑ k, w k := Finset.sum_pos (fun k _ => hpos k) ⟨i, Finset.mem_univ i⟩
  unfold Bf; positivity

omit [Nonempty H] in
theorem pair_step_ord {w : H → ℝ} (hpos : ∀ k, 0 < w k) (hθ : 0 ≤ θ) (hκ : 0 < κ)
    (hv : 0 ≤ v) {i j : H} (hij : w i ≤ w j) :
    ex (rstep θ κ v w) i j ≤ max (ex w i j * (1 - Bf θ κ v w i)) (θ / ((∑ k, w k) * κ)) := by
  have hN : 0 < ∑ k, w k := Finset.sum_pos (fun k _ => hpos k) ⟨i, Finset.mem_univ i⟩
  have hsc := step_contract hpos hθ hκ hv hij
  rw [ex, ex_of_le hpos hij, ← max_sub_sub_right]
  refine max_le_max hsc ?_
  have hri := rstep_eq (θ := θ) (κ := κ) (v := v) w i
  have hd : (∑ k, w k) * κ ≤ (∑ k, w k) * (κ + v * x w i ^ 2) :=
    mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg (x w i)]) hN.le
  have hD : θ / ((∑ k, w k) * (κ + v * x w i ^ 2)) ≤ θ / ((∑ k, w k) * κ) :=
    div_le_div_of_nonneg_left hθ (by positivity) hd
  have hD0 : 0 ≤ θ / ((∑ k, w k) * κ) := by positivity
  have hrj : w j ≤ rstep θ κ v w j := by
    unfold rstep rcontrib
    have := x_nonneg hpos j
    have : 0 ≤ θ * x w j / (κ + v * x w j ^ 2) := by positivity
    linarith
  have hrj0 := rstep_pos hpos hθ hκ hv j
  have h1 : rstep θ κ v w i ≤ w i * (1 + θ / ((∑ k, w k) * κ)) := by
    rw [hri]; exact mul_le_mul_of_nonneg_left (by linarith) (hpos i).le
  have h2 : w i * (1 + θ / ((∑ k, w k) * κ)) ≤ rstep θ κ v w j * (1 + θ / ((∑ k, w k) * κ)) :=
    mul_le_mul_of_nonneg_right (le_trans hij hrj) (by linarith)
  rw [sub_le_iff_le_add, div_le_iff₀ hrj0]
  linarith

omit [Nonempty H] in
theorem pair_step {w : H → ℝ} (hpos : ∀ k, 0 < w k) (hθ : 0 ≤ θ) (hκ : 0 < κ)
    (hv : 0 ≤ v) (i j : H) :
    ex (rstep θ κ v w) i j ≤
      max (ex w i j * (1 - min (Bf θ κ v w i) (Bf θ κ v w j))) (θ / ((∑ k, w k) * κ)) := by
  have he := ex_nonneg hpos i j
  rcases le_total (w i) (w j) with h | h
  · refine le_trans (pair_step_ord hpos hθ hκ hv h) (max_le_max ?_ le_rfl)
    exact mul_le_mul_of_nonneg_left (by linarith [min_le_left (Bf θ κ v w i) (Bf θ κ v w j)]) he
  · rw [ex_symm, ex_symm w]
    refine le_trans (pair_step_ord hpos hθ hκ hv h) (max_le_max ?_ le_rfl)
    rw [← ex_symm w]
    exact mul_le_mul_of_nonneg_left (by linarith [min_le_right (Bf θ κ v w i) (Bf θ κ v w j)])
      he

omit [Nonempty H] in
theorem sum_step_ge {w : H → ℝ} (hpos : ∀ k, 0 < w k) (hθ : 0 ≤ θ) (hκ : 0 < κ) (hv : 0 ≤ v)
    (i : H) : ∑ k, w k + θ / (κ + v) ≤ ∑ k, rstep θ κ v w k := by
  have hN : 0 < ∑ k, w k := Finset.sum_pos (fun k _ => hpos k) ⟨i, Finset.mem_univ i⟩
  simp only [rstep]
  rw [Finset.sum_add_distrib]
  have hle : ∑ k, θ * x w k / (κ + v) ≤ ∑ k, rcontrib θ κ v w k := Finset.sum_le_sum fun k _ => by
    unfold rcontrib
    have h0 := x_nonneg hpos k
    have h1 := x_le_one hpos k
    have : x w k ^ 2 ≤ 1 := pow_le_one₀ h0 h1
    exact div_le_div_of_nonneg_left (mul_nonneg hθ h0) (by positivity) (by nlinarith)
  have hx1 : ∑ k, x w k = 1 := by unfold x; rw [← Finset.sum_div, div_self hN.ne']
  have hs : ∑ k, θ * x w k / (κ + v) = θ / (κ + v) := by
    rw [← Finset.sum_div, ← Finset.mul_sum, hx1, mul_one]
  linarith

omit [Nonempty H] in
theorem sum_iter_ge {u : H → ℝ} (hpos : ∀ k, 0 < u k) (hθ : 0 ≤ θ) (hκ : 0 < κ) (hv : 0 ≤ v)
    (i : H) (t : ℕ) :
    ∑ k, u k + t * (θ / (κ + v)) ≤ ∑ k, (rstep θ κ v)^[t] u k := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [Function.iterate_succ_apply']
    have := sum_step_ge (pos_iter hpos hθ hκ hv t) hθ hκ hv i
    push_cast
    linarith

omit [Nonempty H] in
/-- Inequality stays bounded. -/
theorem ex_bound {u : H → ℝ} (hpos : ∀ k, 0 < u k) (hθ : 0 ≤ θ) (hκ : 0 < κ) (hv : 0 ≤ v)
    (i j : H) (t : ℕ) :
    ex ((rstep θ κ v)^[t] u) i j ≤ max (ex u i j) (θ / ((∑ k, u k) * κ)) := by
  have hN : 0 < ∑ k, u k := Finset.sum_pos (fun k _ => hpos k) ⟨i, Finset.mem_univ i⟩
  induction t with
  | zero => exact le_max_left _ _
  | succ t ih =>
    rw [Function.iterate_succ_apply']
    have hp := pos_iter hpos hθ hκ hv t
    refine le_trans (pair_step hp hθ hκ hv i j) (max_le ?_ ?_)
    · have hm : 0 ≤ min (Bf θ κ v ((rstep θ κ v)^[t] u) i) (Bf θ κ v ((rstep θ κ v)^[t] u) j) :=
        le_min (Bf_nonneg hp hθ hκ hv i) (Bf_nonneg hp hθ hκ hv j)
      have := ex_nonneg hp i j
      nlinarith
    · have hs := sum_iter_ge hpos hθ hκ hv i t
      have : 0 ≤ (t : ℝ) * (θ / (κ + v)) := by positivity
      refine le_trans (div_le_div_of_nonneg_left hθ (by positivity)
        (mul_le_mul_of_nonneg_right (by linarith) hκ.le)) (le_max_right _ _)

/-- The share-bound constant. -/
def Kc (θ κ : ℝ) (u : H → ℝ) (i : H) : ℝ := ∑ k, (1 + max (ex u i k) (θ / ((∑ k, u k) * κ)))

omit [Nonempty H] in
theorem Kc_pos {u : H → ℝ} (hpos : ∀ k, 0 < u k) (_hθ : 0 ≤ θ) (_hκ : 0 < κ) (i : H) :
    0 < Kc θ κ u i :=
  Finset.sum_pos (fun k _ => by
    have := le_trans (ex_nonneg hpos i k) (le_max_left (ex u i k) (θ / ((∑ k, u k) * κ)))
    linarith) ⟨i, Finset.mem_univ i⟩

omit [Nonempty H] in
/-- Every share stays bounded away from zero. -/
theorem share_lower {u : H → ℝ} (hpos : ∀ k, 0 < u k) (hθ : 0 ≤ θ) (hκ : 0 < κ) (hv : 0 ≤ v)
    (i : H) (t : ℕ) : 1 / Kc θ κ u i ≤ x ((rstep θ κ v)^[t] u) i := by
  set w := (rstep θ κ v)^[t] u with hw
  have hp : ∀ k, 0 < w k := pos_iter hpos hθ hκ hv t
  have hN : 0 < ∑ k, w k := Finset.sum_pos (fun k _ => hp k) ⟨i, Finset.mem_univ i⟩
  have hs : ∑ k, w k / w i ≤ Kc θ κ u i := Finset.sum_le_sum fun k _ => by
    have h1 : w k / w i ≤ ex w i k + 1 := by unfold ex; linarith [le_max_left (w k / w i) (w i / w k)]
    have h2 := ex_bound hpos hθ hκ hv i k t
    rw [← hw] at h2
    linarith
  rw [← Finset.sum_div, div_le_iff₀ (hp i)] at hs
  unfold x
  rw [div_le_div_iff₀ (Kc_pos hpos hθ hκ i) hN]
  linarith

omit [Nonempty H] in
theorem Bf_lower {u : H → ℝ} (hpos : ∀ k, 0 < u k) (hθ : 0 < θ) (hκ : 0 < κ) (hv : 0 < v)
    {K : ℝ} (hK : 0 < K) (i : H) (hKi : Kc θ κ u i ≤ K) (t : ℕ) :
    2 * θ * v * (1 / K) ^ 2 / ((((∑ k, u k) + θ / κ) * (κ + v) + θ) * (κ + v)) / ((t : ℝ) + 1)
      ≤ Bf θ κ v ((rstep θ κ v)^[t] u) i := by
  set N0 := ∑ k, u k with hN0
  have hN : 0 < N0 := Finset.sum_pos (fun k _ => hpos k) ⟨i, Finset.mem_univ i⟩
  set M := ((N0 + θ / κ) * (κ + v) + θ) * (κ + v) with hM
  set w := (rstep θ κ v)^[t] u with hw
  have hp : ∀ k, 0 < w k := pos_iter hpos hθ.le hκ hv.le t
  have hNt0 : 0 < ∑ k, w k := Finset.sum_pos (fun k _ => hp k) ⟨i, Finset.mem_univ i⟩
  have hNt := sum_iter_le hpos hθ.le hκ hv.le i t
  rw [← hw] at hNt
  have ht0 : (0 : ℝ) ≤ t := Nat.cast_nonneg t
  have hD0 : 0 < ((∑ k, w k) * (κ + v) + θ) * (κ + v) := by positivity
  have hDle : ((∑ k, w k) * (κ + v) + θ) * (κ + v) ≤ M * ((t : ℝ) + 1) := by
    have hθκ : 0 ≤ θ / κ := div_nonneg hθ.le hκ.le
    have h1 : ∑ k, w k ≤ ((t : ℝ) + 1) * (N0 + θ / κ) := by nlinarith
    have h2 : (∑ k, w k) * (κ + v) + θ ≤ ((t : ℝ) + 1) * ((N0 + θ / κ) * (κ + v) + θ) := by
      nlinarith
    simp only [hM]
    nlinarith
  have hx := share_lower hpos hθ.le hκ hv.le i t
  rw [← hw] at hx
  have hKx : 1 / K ≤ x w i :=
    le_trans (one_div_le_one_div_of_le (Kc_pos hpos hθ.le hκ i) hKi) hx
  have hxx : (1 / K) ^ 2 ≤ x w i ^ 2 := pow_le_pow_left₀ (by positivity) hKx 2
  have hM0 : 0 < M := by positivity
  unfold Bf
  rw [div_div]
  calc 2 * θ * v * (1 / K) ^ 2 / (M * ((t : ℝ) + 1))
      ≤ 2 * θ * v * x w i ^ 2 / (M * ((t : ℝ) + 1)) :=
        div_le_div_of_nonneg_right (by nlinarith [mul_pos hθ hv]) (by positivity)
    _ ≤ _ := div_le_div_of_nonneg_left (by positivity) hD0 hDle

omit [Nonempty H] in
/-- (iv) Pairwise inequality vanishes for every `v > 0`. -/
theorem ex_tendsto {u : H → ℝ} (hpos : ∀ k, 0 < u k) (hθ : 0 < θ) (hκ : 0 < κ) (hv : 0 < v)
    (i j : H) : Tendsto (fun t => ex ((rstep θ κ v)^[t] u) i j) atTop (𝓝 0) := by
  set N0 := ∑ k, u k with hN0
  have hN : 0 < N0 := Finset.sum_pos (fun k _ => hpos k) ⟨i, Finset.mem_univ i⟩
  set K := Kc θ κ u i + Kc θ κ u j with hK
  have hKi := Kc_pos hpos hθ.le hκ i
  have hKj := Kc_pos hpos hθ.le hκ j
  have hK0 : 0 < K := by linarith
  set C := 2 * θ * v * (1 / K) ^ 2 / (((N0 + θ / κ) * (κ + v) + θ) * (κ + v)) with hC
  have hC0 : 0 < C := by positivity
  set c := min C (1 / 2) with hc
  have hc0 : 0 < c := lt_min hC0 (by norm_num)
  have hc1 : c < 1 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
  set D : ℕ → ℝ := fun t => θ / ((N0 + (t : ℝ) * (θ / (κ + v))) * κ) with hD
  have hDt : Tendsto D atTop (𝓝 0) := by
    have h1 : Tendsto (fun t : ℕ => (t : ℝ) * (θ / (κ + v))) atTop atTop :=
      tendsto_natCast_atTop_atTop.atTop_mul_const (by positivity)
    have h2 := (tendsto_atTop_add_const_left atTop N0 h1).atTop_mul_const hκ
    exact tendsto_const_nhds.div_atTop h2
  refine BoundedMixedLimit.max_contract_tendsto _ D hc0 hc1
    (fun t => ex_nonneg (pos_iter hpos hθ.le hκ hv.le t) i j) hDt fun t => ?_
  have hp := pos_iter hpos hθ.le hκ hv.le t
  rw [Function.iterate_succ_apply']
  refine le_trans (pair_step hp hθ.le hκ hv.le i j) (max_le_max ?_ ?_)
  · have ht : (0 : ℝ) < (t : ℝ) + 1 := by positivity
    have hbi := Bf_lower hpos hθ hκ hv hK0 i (by linarith) t
    have hbj := Bf_lower hpos hθ hκ hv hK0 j (by linarith) t
    have hcC : c / ((t : ℝ) + 1) ≤ C / ((t : ℝ) + 1) :=
      div_le_div_of_nonneg_right (min_le_left _ _) ht.le
    have hm : c / ((t : ℝ) + 1)
        ≤ min (Bf θ κ v ((rstep θ κ v)^[t] u) i) (Bf θ κ v ((rstep θ κ v)^[t] u) j) :=
      le_min (le_trans hcC hbi) (le_trans hcC hbj)
    exact mul_le_mul_of_nonneg_left (by linarith) (ex_nonneg hp i j)
  · have hs := sum_iter_ge hpos hθ.le hκ hv.le i t
    have : 0 ≤ (t : ℝ) * (θ / (κ + v)) := by positivity
    exact div_le_div_of_nonneg_left hθ.le (by positivity)
      (mul_le_mul_of_nonneg_right hs hκ.le)

omit [Fintype H] [Nonempty H] in
theorem abs_ratio_le {w : H → ℝ} (hpos : ∀ k, 0 < w k) (i j : H) :
    |w j / w i - 1| ≤ ex w i j := by
  rcases le_total (w i) (w j) with h | h
  · rw [ex_of_le hpos h, abs_of_nonneg (by have := (one_le_div (hpos i)).2 h; linarith)]
  · rw [ex_symm, ex_of_le hpos h]
    have hr : 0 < w j / w i := div_pos (hpos j) (hpos i)
    have hrs : w j / w i * (w i / w j) = 1 := by
      have := (hpos i).ne'; have := (hpos j).ne'; field_simp
    have hr1 : w j / w i ≤ 1 := (div_le_one (hpos i)).2 h
    rw [abs_of_nonpos (by linarith)]
    nlinarith [sq_nonneg (w j / w i - 1)]

omit [Nonempty H] in
/-- (v) Every holdings ratio converges to 1, for every `v > 0`. -/
theorem ratio_tendsto_one {u : H → ℝ} (hpos : ∀ k, 0 < u k) (hθ : 0 < θ) (hκ : 0 < κ)
    (hv : 0 < v) (i j : H) :
    Tendsto (fun t => (rstep θ κ v)^[t] u j / (rstep θ κ v)^[t] u i) atTop (𝓝 1) := by
  have h0 : Tendsto (fun t => (rstep θ κ v)^[t] u j / (rstep θ κ v)^[t] u i - 1) atTop (𝓝 0) :=
    squeeze_zero_norm (fun t => by
      rw [Real.norm_eq_abs]; exact abs_ratio_le (pos_iter hpos hθ.le hκ hv.le t) i j)
      (ex_tendsto hpos hθ hκ hv i j)
  have := h0.add_const 1
  simp only [zero_add, sub_add_cancel] at this
  exact this

/-- (v) Every share converges to `1/n`, for every `v > 0`. -/
theorem share_tendsto {u : H → ℝ} (hpos : ∀ k, 0 < u k) (hθ : 0 < θ) (hκ : 0 < κ)
    (hv : 0 < v) (i : H) :
    Tendsto (fun t => x ((rstep θ κ v)^[t] u) i) atTop (𝓝 (1 / Fintype.card H)) := by
  have hs : Tendsto (fun t => ∑ k, (rstep θ κ v)^[t] u k / (rstep θ κ v)^[t] u i) atTop
      (𝓝 (∑ _k : H, (1 : ℝ))) :=
    tendsto_finsetSum _ fun k _ => ratio_tendsto_one hpos hθ hκ hv i k
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one] at hs
  have hcard : (Fintype.card H : ℝ) ≠ 0 := (Nat.cast_pos.2 Fintype.card_pos).ne'
  have := hs.inv₀ hcard
  rw [← one_div] at this
  refine this.congr fun t => ?_
  unfold x
  rw [← Finset.sum_div, inv_div]

end HighRiskLimit

end

#print axioms HighRiskLimit.pair_step
#print axioms HighRiskLimit.sum_iter_ge
#print axioms HighRiskLimit.ex_bound
#print axioms HighRiskLimit.share_lower
#print axioms HighRiskLimit.ex_tendsto
#print axioms HighRiskLimit.ratio_tendsto_one
#print axioms HighRiskLimit.share_tendsto
