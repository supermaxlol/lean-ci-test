import PowerCostLimit

/-! Stage 481 (draft): power costs flatter than quadratic concentrate ownership.

Stage 468: with contribution cost `κc^p/p` household `i` adds `(b x_i)^r` to its holdings each
date (`b = θ/κ`, `r = 1/(p−1)`) under pure pro-rata payout, and for `r ≥ 1` (`1 < p ≤ 2`) the
larger-to-smaller holdings ratio never falls. Stage 474 proved equalisation for `r < 1`. The
limit for `r > 1` was open.

(i) `ratio_step_eq`: exactly, with `ρ = w_L/w_f` and `a_f = (b x_f)^r`,
    `ρ' − ρ = (ρ^r − ρ) · a_f / (w_f + a_f)`.
(ii) `gap_mono`: `ρ ↦ ρ^r − ρ` is nondecreasing on `[1, ∞)` for `r ≥ 1`.
(iii) `harmonic_unbounded`: a sequence whose increments are at least `K/(A + (t+1)B)`
      (`K, A, B > 0`) is unbounded.
(iv) `ratio_tendsto_atTop`: for `b > 0` and `r > 1` (`1 < p < 2`), if `L` holds the most and
     `u_f < u_L`, then `w_L(t)/w_f(t) → ∞`. If the ratio stayed below `R`, `f`'s share would
     stay above `1/(nR)`, its increments above a constant, and the ratio's increments above a
     harmonic term, which diverges.
(v) `share_tendsto_zero`: so every household strictly below the initial leader has share → 0.
(vi) `leader_share_tendsto_one`: with a unique initial leader its share → 1.
(vii) `tie_stays`: equal holdings stay equal (so tied leaders share the top equally).

So under pure pro-rata payout, contribution costs flatter than quadratic concentrate ownership
completely on the initial leaders; `p = 2` freezes shares (462) and `p > 2` equalises (474).
Not proved: rates; what any `lam > 0` does when `lam (lam^{−r} − 1) ≥ 1` (stage 479 covers the
complementary case). -/
noncomputable section
open scoped BigOperators
open Filter Topology

namespace PowerConcentration
open HoldingsFeedback PowerCostFeedback

variable {H : Type*} [Fintype H] {b r : ℝ}

theorem ratio_step_eq {w : H → ℝ} (hpos : ∀ k, 0 < w k) (hb : 0 < b) (f L : H) :
    pstep b r w L / pstep b r w f - w L / w f
      = ((w L / w f) ^ r - w L / w f) * ((b * x w f) ^ r / pstep b r w f) := by
  have hf := hpos f
  have hN : 0 < ∑ k, w k := Finset.sum_pos (fun k _ => hpos k) ⟨f, Finset.mem_univ f⟩
  have hxL : x w L = x w f * (w L / w f) := by
    unfold x
    rw [eq_comm, div_mul_div_comm, mul_comm (w f) (w L), mul_div_mul_right _ _ hf.ne']
  have ha : (b * x w L) ^ r = (b * x w f) ^ r * (w L / w f) ^ r := by
    rw [hxL, ← mul_assoc, Real.mul_rpow (mul_nonneg hb.le (x_pos hpos f).le)
      (div_nonneg (hpos L).le hf.le)]
  have hp := pstep_pos (r := r) hpos hb f
  unfold pstep at hp ⊢
  rw [ha]
  generalize (b * x w f) ^ r = a at hp ⊢
  generalize (w L / w f) ^ r = q
  field_simp
  ring

theorem gap_mono {s ρ : ℝ} (hr : 1 ≤ r) (hs : 1 ≤ s) (hsρ : s ≤ ρ) :
    s ^ r - s ≤ ρ ^ r - ρ := by
  have hs0 : 0 < s := by linarith
  have hq : 1 ≤ ρ / s := (one_le_div hs0).2 hsρ
  have e : ρ = s * (ρ / s) := by field_simp
  have h1 : ρ / s ≤ (ρ / s) ^ r := by
    calc ρ / s = (ρ / s) ^ (1 : ℝ) := (Real.rpow_one _).symm
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hq hr
  have h2 : s ≤ s ^ r := by
    calc s = s ^ (1 : ℝ) := (Real.rpow_one _).symm
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hs hr
  have h3 : ρ ^ r = s ^ r * (ρ / s) ^ r := by
    conv_lhs => rw [e]
    exact Real.mul_rpow hs0.le (by linarith)
  have h4 : s * (ρ / s - 1) ≤ s ^ r * ((ρ / s) ^ r - 1) :=
    mul_le_mul h2 (by linarith) (by linarith) (by linarith)
  have h5 : s * (ρ / s - 1) = ρ - s := by field_simp
  nlinarith

theorem harmonic_unbounded {ρ : ℕ → ℝ} {K A B R : ℝ} (hK : 0 < K) (hA : 0 < A) (hB : 0 < B)
    (hstep : ∀ t : ℕ, K / (A + ((t : ℝ) + 1) * B) ≤ ρ (t + 1) - ρ t)
    (hR : ∀ t, ρ t ≤ R) : False := by
  have hM : 0 < A + B := by linarith
  have hs : ∀ t : ℕ, K / (A + B) * (1 / ((t : ℝ) + 1)) ≤ ρ (t + 1) - ρ t := by
    intro t
    refine le_trans ?_ (hstep t)
    have ht : (0 : ℝ) ≤ t := Nat.cast_nonneg t
    rw [div_mul_div_comm, mul_one]
    have hden : 0 < A + ((t : ℝ) + 1) * B := by
      have := mul_pos (by linarith : (0 : ℝ) < t + 1) hB; linarith
    exact div_le_div_of_nonneg_left hK.le hden (by nlinarith)
  have hsum : ∀ t : ℕ, ρ 0 + K / (A + B) * ∑ i ∈ Finset.range t, (1 / ((i : ℝ) + 1)) ≤ ρ t := by
    intro t
    induction t with
    | zero => simp
    | succ t ih =>
      rw [Finset.sum_range_succ, mul_add]
      have := hs t
      linarith
  obtain ⟨t, ht⟩ :=
    (Real.tendsto_sum_range_one_div_nat_succ_atTop.eventually_gt_atTop
      ((R - ρ 0) * (A + B) / K)).exists
  have h1 := hsum t
  have h2 := hR t
  have h3 : (R - ρ 0) * (A + B) / K * (K / (A + B)) = R - ρ 0 := by field_simp
  have h4 := mul_lt_mul_of_pos_right ht (div_pos hK hM)
  rw [h3] at h4
  linarith

theorem ratio_ge_init {u : H → ℝ} (hpos : ∀ k, 0 < u k) (hb : 0 < b) (hr1 : 1 ≤ r)
    {L f : H} (hfL : u f ≤ u L) (t : ℕ) :
    u L / u f ≤ (pstep b r)^[t] u L / (pstep b r)^[t] u f := by
  induction t with
  | zero => simp
  | succ t ih => exact ih.trans (ratio_monotone hpos hb hr1 hfL t)

theorem step_gain {w : H → ℝ} (hp : ∀ k, 0 < w k) (hb : 0 < b) {L f : H} {c D δ : ℝ}
    (hδ : 0 ≤ δ) (hgap : δ ≤ (w L / w f) ^ r - w L / w f) (hc0 : 0 ≤ c)
    (hc : c ≤ (b * x w f) ^ r) (hD : pstep b r w f ≤ D) :
    δ * (c / D) ≤ pstep b r w L / pstep b r w f - w L / w f := by
  rw [ratio_step_eq hp hb f L]
  have hpf := pstep_pos (r := r) hp hb f
  have h1 : c / D ≤ (b * x w f) ^ r / pstep b r w f :=
    (div_le_div_of_nonneg_left hc0 hpf hD).trans (div_le_div_of_nonneg_right hc hpf.le)
  exact mul_le_mul hgap h1 (div_nonneg hc0 (hpf.le.trans hD)) (hδ.trans hgap)

theorem ratio_tendsto_atTop {u : H → ℝ} (hpos : ∀ k, 0 < u k) (hb : 0 < b) (hr : 1 < r)
    {L f : H} (hL : ∀ k, u k ≤ u L) (hfL : u f < u L) :
    Tendsto (fun t => (pstep b r)^[t] u L / (pstep b r)^[t] u f) atTop atTop := by
  have hr1 : 1 ≤ r := hr.le
  have hr0 : 0 ≤ r := by linarith
  refine tendsto_atTop_atTop_of_monotone
    (monotone_nat_of_le_succ fun t => ratio_monotone hpos hb hr1 hfL.le t) ?_
  intro R
  by_contra hcon
  push Not at hcon
  have hρ1 : 1 < u L / u f := (one_lt_div (hpos f)).2 hfL
  have hR0 : u L / u f < R := by simpa using hcon 0
  have hRpos : 0 < R := by linarith
  have hn : (0 : ℝ) < Fintype.card H := Nat.cast_pos.2 (Fintype.card_pos_iff.2 ⟨f⟩)
  have hδ : 0 < (u L / u f) ^ r - u L / u f := by
    have := Real.rpow_lt_rpow_of_exponent_lt hρ1 hr
    rw [Real.rpow_one] at this
    linarith
  have hnR : 0 < (Fintype.card H : ℝ) * R := mul_pos hn hRpos
  have hc : 0 < (b / ((Fintype.card H : ℝ) * R)) ^ r := Real.rpow_pos_of_pos (div_pos hb hnR) r
  have hN0 : 0 < ∑ k, u k := Finset.sum_pos (fun k _ => hpos k) ⟨f, Finset.mem_univ f⟩
  have hB : 0 < (Fintype.card H : ℝ) * b ^ r := mul_pos hn (Real.rpow_pos_of_pos hb r)
  refine harmonic_unbounded (mul_pos hδ hc) hN0 hB (fun t => ?_) (fun t => (hcon t).le)
  have hp := pos_iter (r := r) hpos hb t
  have hord : ∀ k, (pstep b r)^[t] u k ≤ (pstep b r)^[t] u L :=
    fun k => order_iter hpos hb hr0 (hL k) t
  have hρt := ratio_ge_init hpos hb hr1 hfL.le t
  have hwLR : (pstep b r)^[t] u L ≤ R * (pstep b r)^[t] u f := by
    have := (hcon t).le
    rwa [div_le_iff₀ (hp f)] at this
  have hN : ∑ k, (pstep b r)^[t] u k ≤ (Fintype.card H : ℝ) * (pstep b r)^[t] u L := by
    calc ∑ k, (pstep b r)^[t] u k ≤ ∑ _k : H, (pstep b r)^[t] u L :=
          Finset.sum_le_sum fun k _ => hord k
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hNt : 0 < ∑ k, (pstep b r)^[t] u k :=
    Finset.sum_pos (fun k _ => hp k) ⟨f, Finset.mem_univ f⟩
  have hxf : 1 / ((Fintype.card H : ℝ) * R) ≤ x ((pstep b r)^[t] u) f := by
    unfold x
    rw [div_le_div_iff₀ hnR hNt]
    have := mul_le_mul_of_nonneg_left hwLR hn.le
    nlinarith
  have hcx : (b / ((Fintype.card H : ℝ) * R)) ^ r ≤ (b * x ((pstep b r)^[t] u) f) ^ r := by
    refine Real.rpow_le_rpow (div_nonneg hb.le hnR.le) ?_ hr0
    rw [div_eq_mul_one_div]
    exact mul_le_mul_of_nonneg_left hxf hb.le
  have hD : pstep b r ((pstep b r)^[t] u) f
      ≤ ∑ k, u k + ((t : ℝ) + 1) * ((Fintype.card H : ℝ) * b ^ r) := by
    have h1 := PowerCostLimit.sum_iter_le (r := r) hpos hb hr0 (t + 1)
    have h2 : (pstep b r)^[t + 1] u f ≤ ∑ k, (pstep b r)^[t + 1] u k :=
      Finset.single_le_sum (fun k _ => (pos_iter hpos hb (t + 1) k).le) (Finset.mem_univ f)
    rw [Function.iterate_succ_apply'] at h1 h2
    push_cast at h1
    linarith
  have hgap := gap_mono hr1 hρ1.le hρt
  have := step_gain hp hb hδ.le hgap hc.le hcx hD
  rw [mul_div_assoc]
  simp only [Function.iterate_succ_apply']
  exact this

theorem share_tendsto_zero {u : H → ℝ} (hpos : ∀ k, 0 < u k) (hb : 0 < b) (hr : 1 < r)
    {L f : H} (hL : ∀ k, u k ≤ u L) (hfL : u f < u L) :
    Tendsto (fun t => x ((pstep b r)^[t] u) f) atTop (𝓝 0) := by
  have hinv := (ratio_tendsto_atTop hpos hb hr hL hfL).inv_tendsto_atTop
  refine squeeze_zero (fun t => (x_pos (pos_iter hpos hb t) f).le) (fun t => ?_) hinv
  have hp := pos_iter (r := r) hpos hb t
  simp only [Pi.inv_apply, inv_div]
  unfold x
  exact div_le_div_of_nonneg_left (hp f).le (hp L)
    (Finset.single_le_sum (fun k _ => (hp k).le) (Finset.mem_univ L))

theorem leader_share_tendsto_one [DecidableEq H] {u : H → ℝ} (hpos : ∀ k, 0 < u k)
    (hb : 0 < b) (hr : 1 < r) {L : H} (hLs : ∀ k, k ≠ L → u k < u L) :
    Tendsto (fun t => x ((pstep b r)^[t] u) L) atTop (𝓝 1) := by
  have hL : ∀ k, u k ≤ u L := fun k => by
    by_cases h : k = L
    · rw [h]
    · exact (hLs k h).le
  have hsum : ∀ t, x ((pstep b r)^[t] u) L
      = 1 - ∑ k ∈ Finset.univ.erase L, x ((pstep b r)^[t] u) k := by
    intro t
    have hp := pos_iter (r := r) hpos hb t
    have h1 : ∑ k, x ((pstep b r)^[t] u) k = 1 := by
      unfold x
      rw [← Finset.sum_div]
      exact div_self (Finset.sum_pos (fun k _ => hp k) ⟨L, Finset.mem_univ L⟩).ne'
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ L)] at h1
    linarith
  have hz : Tendsto (fun t => ∑ k ∈ Finset.univ.erase L, x ((pstep b r)^[t] u) k)
      atTop (𝓝 0) := by
    have := tendsto_finsetSum (Finset.univ.erase L) fun k hk =>
      share_tendsto_zero hpos hb hr hL (hLs k (Finset.ne_of_mem_erase hk))
    simpa using this
  have h := hz.const_sub 1
  rw [sub_zero] at h
  exact h.congr fun t => (hsum t).symm

theorem tie_stays {u : H → ℝ} (hpos : ∀ k, 0 < u k) (hb : 0 < b) (hr0 : 0 ≤ r) {i j : H}
    (hij : u i = u j) (t : ℕ) : (pstep b r)^[t] u i = (pstep b r)^[t] u j :=
  le_antisymm (order_iter hpos hb hr0 hij.le t) (order_iter hpos hb hr0 hij.ge t)

end PowerConcentration

end

#print axioms PowerConcentration.ratio_step_eq
#print axioms PowerConcentration.gap_mono
#print axioms PowerConcentration.harmonic_unbounded
#print axioms PowerConcentration.ratio_ge_init
#print axioms PowerConcentration.step_gain
#print axioms PowerConcentration.ratio_tendsto_atTop
#print axioms PowerConcentration.share_tendsto_zero
#print axioms PowerConcentration.leader_share_tendsto_one
#print axioms PowerConcentration.tie_stays
