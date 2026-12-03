import HoldingsFeedback

/-! Stage 468 (draft): non-quadratic (power) contribution costs in the holdings-feedback dynamic.

Cost `κ c^p / p` with `p > 1` replaces the quadratic `κc²/2` (the case `p = 2`).

(i) `power_best`: a contributor who values a unit of contribution at `w > 0` maximises
    `w c − κ c^p/p` over `c ≥ 0` at `c* = (w/κ)^(1/(p−1))` (proved from Bernoulli's inequality).
(ii) In stage 462's pure pro-rata dynamic, household `i` keeps fraction `x_i` of output `θc`,
     so `w = θx_i` and it contributes `(θx_i/κ)^r` with `r = 1/(p−1)`.
(iii) `order_step`, `pos_iter`, `order_iter`: holdings stay positive and the ranking is kept.
(iv) `ratio_step_le` / `ratio_antitone` (`r ≤ 1`, i.e. `p ≥ 2`): the larger-to-smaller holdings
     ratio never rises (costs at least quadratic are equalising or neutral).
(v) `ratio_step_ge` / `ratio_monotone` (`r ≥ 1`, i.e. `1 < p ≤ 2`): the ratio never falls
    (costs flatter than quadratic are concentrating or neutral).
(vi) `p_two_iff`: `r ≤ 1 ↔ 2 ≤ p` for `p > 1`. At `p = 2` both hold and ratios are frozen (462).

Not proved: strict monotonicity and limits of the ratio; other cost families. -/
noncomputable section
open scoped BigOperators
open Real

namespace PowerCostFeedback
open HoldingsFeedback

/-- The optimal contribution under power cost. -/
def cstar (κ p w : ℝ) : ℝ := (w / κ) ^ (1 / (p - 1))

theorem power_best {κ p w c : ℝ} (hκ : 0 < κ) (hp : 1 < p) (hw : 0 < w) (hc : 0 ≤ c) :
    w * c - κ * c ^ p / p ≤ w * cstar κ p w - κ * cstar κ p w ^ p / p := by
  have hb : 0 < w / κ := div_pos hw hκ
  have hp1 : (p - 1) ≠ 0 := by linarith
  set s := cstar κ p w with hs
  have hs0 : 0 < s := rpow_pos_of_pos hb _
  -- s^(p-1) = w/κ, hence κ s^p = w s
  have hsp1 : s ^ (p - 1) = w / κ := by
    rw [hs, cstar, ← rpow_mul hb.le, one_div, inv_mul_cancel₀ hp1, rpow_one]
  have hsp : s ^ p = w / κ * s := by
    rw [← hsp1, ← rpow_add_one hs0.ne']; ring_nf
  have hks : κ * s ^ p = w * s := by rw [hsp]; field_simp
  -- Bernoulli at 1 + t = c/s
  set t := c / s - 1 with ht
  have ht1 : -1 ≤ t := by have : 0 ≤ c / s := div_nonneg hc hs0.le; linarith
  have hbern := one_add_mul_self_le_rpow_one_add ht1 hp.le
  have hcs : c = s * (1 + t) := by rw [ht]; field_simp; ring
  have hcp : c ^ p = s ^ p * (1 + t) ^ p := by
    rw [hcs, mul_rpow hs0.le (by linarith)]
  have hsp0 : 0 ≤ s ^ p := (rpow_pos_of_pos hs0 p).le
  have hpp : 0 < p := by linarith
  rw [hcp]
  have key : κ * (s ^ p * (1 + p * t)) ≤ κ * (s ^ p * (1 + t) ^ p) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hbern hsp0) hκ.le
  have : κ * (s ^ p * (1 + p * t)) / p ≤ κ * (s ^ p * (1 + t) ^ p) / p :=
    div_le_div_of_nonneg_right key hpp.le
  have e : w * (s * (1 + t)) - κ * (s ^ p * (1 + p * t)) / p = w * s - κ * s ^ p / p := by
    have : κ * (s ^ p * (1 + p * t)) / p = κ * s ^ p / p + κ * s ^ p * t := by
      field_simp
    rw [this, hks]; ring
  rw [hcs]
  calc w * (s * (1 + t)) - κ * (s ^ p * (1 + t) ^ p) / p
      ≤ w * (s * (1 + t)) - κ * (s ^ p * (1 + p * t)) / p := by linarith
    _ = w * s - κ * s ^ p / p := e

variable {H : Type*} [Fintype H]

def pstep (b r : ℝ) (u : H → ℝ) : H → ℝ := fun i => u i + (b * x u i) ^ r

variable {b r : ℝ}

theorem x_pos {u : H → ℝ} (hpos : ∀ k, 0 < u k) (i : H) : 0 < x u i := by
  unfold x; exact div_pos (hpos i) (Finset.sum_pos (fun k _ => hpos k) ⟨i, Finset.mem_univ i⟩)

theorem xN {u : H → ℝ} (hpos : ∀ k, 0 < u k) (i : H) : x u i * (∑ k, u k) = u i := by
  have hN : 0 < ∑ k, u k := Finset.sum_pos (fun k _ => hpos k) ⟨i, Finset.mem_univ i⟩
  unfold x; field_simp

theorem x_mono {u : H → ℝ} (hpos : ∀ k, 0 < u k) {i j : H} (hij : u i ≤ u j) : x u i ≤ x u j := by
  have hN : 0 < ∑ k, u k := Finset.sum_pos (fun k _ => hpos k) ⟨i, Finset.mem_univ i⟩
  unfold x; exact div_le_div_of_nonneg_right hij hN.le

/-- Core comparison: `(b·xj)^r·xi` versus `(b·xi)^r·xj`. -/
theorem rpow_ratio_le {xi xj : ℝ} (hb : 0 < b) (hxi : 0 < xi) (hij : xi ≤ xj) (_hr0 : 0 ≤ r)
    (hr1 : r ≤ 1) : (b * xj) ^ r * xi ≤ (b * xi) ^ r * xj := by
  have hq : 1 ≤ xj / xi := (one_le_div hxi).2 hij
  have e : b * xj = b * xi * (xj / xi) := by field_simp
  rw [e, mul_rpow (x := b * xi) (y := xj / xi) (by positivity) (by positivity)]
  have h1 : (xj / xi) ^ r ≤ (xj / xi) ^ (1 : ℝ) := rpow_le_rpow_of_exponent_le hq hr1
  rw [rpow_one] at h1
  have hc : 0 ≤ (b * xi) ^ r := rpow_nonneg (by positivity) _
  have := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h1 hxi.le) hc
  have e2 : xj / xi * xi = xj := by field_simp
  rw [e2] at this
  linarith [show (b * xi) ^ r * (xj / xi) ^ r * xi = (b * xi) ^ r * ((xj / xi) ^ r * xi) by ring]

theorem rpow_ratio_ge {xi xj : ℝ} (hb : 0 < b) (hxi : 0 < xi) (hij : xi ≤ xj) (hr1 : 1 ≤ r) :
    (b * xi) ^ r * xj ≤ (b * xj) ^ r * xi := by
  have hq : 1 ≤ xj / xi := (one_le_div hxi).2 hij
  have e : b * xj = b * xi * (xj / xi) := by field_simp
  rw [e, mul_rpow (x := b * xi) (y := xj / xi) (by positivity) (by positivity)]
  have h1 : (xj / xi) ^ (1 : ℝ) ≤ (xj / xi) ^ r := rpow_le_rpow_of_exponent_le hq hr1
  rw [rpow_one] at h1
  have hc : 0 ≤ (b * xi) ^ r := rpow_nonneg (by positivity) _
  have := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h1 hxi.le) hc
  have e2 : xj / xi * xi = xj := by field_simp
  rw [e2] at this
  linarith [show (b * xi) ^ r * (xj / xi) ^ r * xi = (b * xi) ^ r * ((xj / xi) ^ r * xi) by ring]

theorem pstep_pos {u : H → ℝ} (hpos : ∀ k, 0 < u k) (hb : 0 < b) (k : H) : 0 < pstep b r u k := by
  have := rpow_nonneg (mul_nonneg hb.le (x_pos hpos k).le) r
  unfold pstep; linarith [hpos k]

theorem order_step {u : H → ℝ} (hpos : ∀ k, 0 < u k) (hb : 0 < b) (hr0 : 0 ≤ r) {i j : H}
    (hij : u i ≤ u j) : pstep b r u i ≤ pstep b r u j := by
  have h := rpow_le_rpow (mul_nonneg hb.le (x_pos hpos i).le)
    (mul_le_mul_of_nonneg_left (x_mono hpos hij) hb.le) hr0
  unfold pstep; linarith

theorem ratio_step_le {u : H → ℝ} (hpos : ∀ k, 0 < u k) (hb : 0 < b) (hr0 : 0 ≤ r) (hr1 : r ≤ 1)
    {i j : H} (hij : u i ≤ u j) : pstep b r u j * u i ≤ pstep b r u i * u j := by
  have hN : 0 < ∑ k, u k := Finset.sum_pos (fun k _ => hpos k) ⟨i, Finset.mem_univ i⟩
  have key := mul_le_mul_of_nonneg_right
    (rpow_ratio_le hb (x_pos hpos i) (x_mono hpos hij) hr0 hr1) hN.le
  have e1 : (b * x u j) ^ r * u i = (b * x u j) ^ r * x u i * (∑ k, u k) := by
    rw [mul_assoc, xN hpos i]
  have e2 : (b * x u i) ^ r * u j = (b * x u i) ^ r * x u j * (∑ k, u k) := by
    rw [mul_assoc, xN hpos j]
  unfold pstep; nlinarith

theorem ratio_step_ge {u : H → ℝ} (hpos : ∀ k, 0 < u k) (hb : 0 < b) (hr1 : 1 ≤ r)
    {i j : H} (hij : u i ≤ u j) : pstep b r u i * u j ≤ pstep b r u j * u i := by
  have hN : 0 < ∑ k, u k := Finset.sum_pos (fun k _ => hpos k) ⟨i, Finset.mem_univ i⟩
  have key := mul_le_mul_of_nonneg_right
    (rpow_ratio_ge hb (x_pos hpos i) (x_mono hpos hij) hr1) hN.le
  have e1 : (b * x u j) ^ r * u i = (b * x u j) ^ r * x u i * (∑ k, u k) := by
    rw [mul_assoc, xN hpos i]
  have e2 : (b * x u i) ^ r * u j = (b * x u i) ^ r * x u j * (∑ k, u k) := by
    rw [mul_assoc, xN hpos j]
  unfold pstep; nlinarith

theorem pos_iter {u : H → ℝ} (hpos : ∀ k, 0 < u k) (hb : 0 < b) (t : ℕ) :
    ∀ k, 0 < (pstep b r)^[t] u k := by
  induction t with
  | zero => exact hpos
  | succ t ih => rw [Function.iterate_succ_apply']; exact pstep_pos ih hb

theorem order_iter {u : H → ℝ} (hpos : ∀ k, 0 < u k) (hb : 0 < b) (hr0 : 0 ≤ r) {i j : H}
    (hij : u i ≤ u j) (t : ℕ) : (pstep b r)^[t] u i ≤ (pstep b r)^[t] u j := by
  induction t with
  | zero => exact hij
  | succ t ih =>
    rw [Function.iterate_succ_apply']
    exact order_step (pos_iter hpos hb t) hb hr0 ih

theorem ratio_antitone {u : H → ℝ} (hpos : ∀ k, 0 < u k) (hb : 0 < b) (hr0 : 0 ≤ r)
    (hr1 : r ≤ 1) {i j : H} (hij : u i ≤ u j) (t : ℕ) :
    (pstep b r)^[t + 1] u j / (pstep b r)^[t + 1] u i ≤ (pstep b r)^[t] u j / (pstep b r)^[t] u i := by
  have hp := pos_iter (r := r) hpos hb t
  have hp1 := pos_iter (r := r) hpos hb (t + 1)
  rw [div_le_div_iff₀ (hp1 i) (hp i)]
  have := ratio_step_le hp hb hr0 hr1 (order_iter hpos hb hr0 hij t)
  rw [Function.iterate_succ_apply']
  linarith

theorem ratio_monotone {u : H → ℝ} (hpos : ∀ k, 0 < u k) (hb : 0 < b) (hr1 : 1 ≤ r) {i j : H}
    (hij : u i ≤ u j) (t : ℕ) :
    (pstep b r)^[t] u j / (pstep b r)^[t] u i ≤ (pstep b r)^[t + 1] u j / (pstep b r)^[t + 1] u i := by
  have hr0 : 0 ≤ r := by linarith
  have hp := pos_iter (r := r) hpos hb t
  have hp1 := pos_iter (r := r) hpos hb (t + 1)
  rw [div_le_div_iff₀ (hp i) (hp1 i)]
  have := ratio_step_ge hp hb hr1 (order_iter hpos hb hr0 hij t)
  rw [Function.iterate_succ_apply']
  linarith

theorem p_two_iff {p : ℝ} (hp : 1 < p) : 1 / (p - 1) ≤ 1 ↔ 2 ≤ p := by
  rw [div_le_one (by linarith)]; constructor <;> intro h <;> linarith

end PowerCostFeedback

#print axioms PowerCostFeedback.power_best
#print axioms PowerCostFeedback.rpow_ratio_le
#print axioms PowerCostFeedback.rpow_ratio_ge
#print axioms PowerCostFeedback.order_step
#print axioms PowerCostFeedback.ratio_step_le
#print axioms PowerCostFeedback.ratio_step_ge
#print axioms PowerCostFeedback.order_iter
#print axioms PowerCostFeedback.ratio_antitone
#print axioms PowerCostFeedback.ratio_monotone
#print axioms PowerCostFeedback.p_two_iff
