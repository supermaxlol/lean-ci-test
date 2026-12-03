import MixedWelfarePath

/-! Stage 465 (draft): individual households' surplus paths under mixed payout rules.

Stage 464 tracked TOTAL surplus. Here each household's own contribution surplus
`θ c_i − κ c_i²/2 = (θ²/κ)(k_i − k_i²/2)`, with `k_i = lam + (1−lam)x_i` the fraction of its
contribution's output it keeps.

(i) `isurplus_eq`: the closed form above.
(ii) `kval_iter`: `k_i(t) = m + (1−lam)(x_i(0) − 1/n)P_t` with `m = lam + (1−lam)/n`.
(iii) `P_bounds`, `P_succ_le`: `0 ≤ P_t ≤ 1` and `P_t` is non-increasing.
(iv) `below_rises`: a household starting at or below the equal share sees its own surplus rise
     (weakly) every date.
(v) `above_falls`: a household starting at or above the equal share sees it fall (weakly)
    every date.
(vi) `individual_limit`: with `lam > 0`, every household's surplus converges to the
     equal-holdings level `(θ²/κ)(m − m²/2)`.

So equalisation under `lam > 0` is not a Pareto improvement: total surplus rises (464), but
above-average holders lose incentive surplus every date. Who should bear that is a normative
question; the mathematics identifies who gains and who loses.

Not proved: risk aversion; non-quadratic costs; payouts (rather than contribution surplus)
paths. -/
noncomputable section
open scoped BigOperators
open Filter Topology

namespace IndividualWelfarePath
open HoldingsFeedback MixedPayoutFeedback MixedWelfarePath

variable {H : Type*} [Fintype H] [Nonempty H]

def kval (lam : ℝ) (u : H → ℝ) (i : H) : ℝ := lam + (1 - lam) * x u i

def isurplus (θ κ lam : ℝ) (u : H → ℝ) (i : H) : ℝ :=
  θ * MixedPayoutFeedback.contrib θ κ lam u i - κ * MixedPayoutFeedback.contrib θ κ lam u i ^ 2 / 2

def f (k : ℝ) : ℝ := k - k ^ 2 / 2

variable {θ κ lam : ℝ}

omit [Nonempty H] in
theorem isurplus_eq (hκ : 0 < κ) (u : H → ℝ) (i : H) :
    isurplus θ κ lam u i = θ ^ 2 / κ * f (kval lam u i) := by
  unfold isurplus MixedPayoutFeedback.contrib f kval; field_simp

theorem f_mono {a b : ℝ} (hab : a ≤ b) (hb : b ≤ 1) : f a ≤ f b := by
  unfold f; nlinarith [mul_nonneg (sub_nonneg.2 hab) (by linarith : (0 : ℝ) ≤ 2 - a - b)]

theorem m_le_one (_hl0 : 0 ≤ lam) (hl1 : lam ≤ 1) : m H lam ≤ 1 := by
  have hn : (1 : ℝ) ≤ Fintype.card H := Nat.one_le_cast.2 Fintype.card_pos
  have := div_le_self (by linarith : (0 : ℝ) ≤ 1 - lam) hn
  unfold m; linarith

theorem setup (hθ : 0 < θ) (hκ : 0 < κ) (hl0 : 0 ≤ lam) (hl1 : lam ≤ 1) :
    0 ≤ A θ κ lam ∧ A θ κ lam ≤ D H θ κ lam := by
  have hn : (0 : ℝ) < Fintype.card H := Nat.cast_pos.2 Fintype.card_pos
  refine ⟨div_nonneg (mul_nonneg hθ.le (by linarith)) hκ.le, ?_⟩
  have : 0 ≤ (Fintype.card H : ℝ) * θ * lam / κ := by positivity
  unfold D A; linarith

omit [Nonempty H] in
theorem P_bounds {u : H → ℝ} (hN : 0 < ∑ j, u j) (hA : 0 ≤ A θ κ lam)
    (hAD : A θ κ lam ≤ D H θ κ lam) (t : ℕ) : 0 ≤ P θ κ lam u t ∧ P θ κ lam u t ≤ 1 := by
  have hD : 0 ≤ D H θ κ lam := le_trans hA hAD
  induction t with
  | zero => unfold P; simp
  | succ t ih =>
    have hsD : (0 : ℝ) ≤ t * D H θ κ lam := mul_nonneg (Nat.cast_nonneg t) hD
    have hden : 0 < ∑ j, u j + t * D H θ κ lam + D H θ κ lam := by linarith
    have hf0 : 0 ≤ (∑ j, u j + t * D H θ κ lam + A θ κ lam) /
        (∑ j, u j + t * D H θ κ lam + D H θ κ lam) := div_nonneg (by linarith) hden.le
    have hf1 : (∑ j, u j + t * D H θ κ lam + A θ κ lam) /
        (∑ j, u j + t * D H θ κ lam + D H θ κ lam) ≤ 1 := (div_le_one hden).2 (by linarith)
    have e : P θ κ lam u (t + 1) = P θ κ lam u t *
        ((∑ j, u j + t * D H θ κ lam + A θ κ lam) /
          (∑ j, u j + t * D H θ κ lam + D H θ κ lam)) := by
      unfold P; rw [Finset.prod_range_succ]
    rw [e]
    exact ⟨mul_nonneg ih.1 hf0, le_trans (mul_le_mul ih.2 hf1 hf0 zero_le_one) (by norm_num)⟩

omit [Nonempty H] in
theorem P_succ_le {u : H → ℝ} (hN : 0 < ∑ j, u j) (hA : 0 ≤ A θ κ lam)
    (hAD : A θ κ lam ≤ D H θ κ lam) (t : ℕ) : P θ κ lam u (t + 1) ≤ P θ κ lam u t := by
  have hD : 0 ≤ D H θ κ lam := le_trans hA hAD
  have hsD : (0 : ℝ) ≤ t * D H θ κ lam := mul_nonneg (Nat.cast_nonneg t) hD
  have hden : 0 < ∑ j, u j + t * D H θ κ lam + D H θ κ lam := by linarith
  have hf1 : (∑ j, u j + t * D H θ κ lam + A θ κ lam) /
      (∑ j, u j + t * D H θ κ lam + D H θ κ lam) ≤ 1 := (div_le_one hden).2 (by linarith)
  have e : P θ κ lam u (t + 1) = P θ κ lam u t *
      ((∑ j, u j + t * D H θ κ lam + A θ κ lam) /
        (∑ j, u j + t * D H θ κ lam + D H θ κ lam)) := by
    unfold P; rw [Finset.prod_range_succ]
  rw [e]; exact mul_le_of_le_one_right (P_bounds hN hA hAD t).1 hf1

theorem kval_iter {u : H → ℝ} (hN : 0 < ∑ j, u j) (hκ : 0 < κ) (hD : 0 ≤ D H θ κ lam)
    (t : ℕ) (i : H) :
    kval lam ((step θ κ lam)^[t] u) i
      = m H lam + (1 - lam) * (x u i - 1 / Fintype.card H) * P θ κ lam u t := by
  have h := (MixedPayoutFeedback.iterate hN hκ hD t).2 i
  unfold kval m P
  rw [show x ((step θ κ lam)^[t] u) i = 1 / Fintype.card H + (x u i - 1 / Fintype.card H) *
      ∏ s ∈ Finset.range t, (∑ j, u j + s * D H θ κ lam + A θ κ lam) /
        (∑ j, u j + s * D H θ κ lam + D H θ κ lam) by linarith]
  ring

theorem below_rises {u : H → ℝ} (hN : 0 < ∑ j, u j) (hθ : 0 < θ) (hκ : 0 < κ)
    (hl0 : 0 ≤ lam) (hl1 : lam ≤ 1) {i : H} (hb : x u i ≤ 1 / Fintype.card H) (t : ℕ) :
    isurplus θ κ lam ((step θ κ lam)^[t] u) i ≤ isurplus θ κ lam ((step θ κ lam)^[t + 1] u) i := by
  obtain ⟨hA, hAD⟩ := setup (H := H) hθ hκ hl0 hl1
  have hD : 0 ≤ D H θ κ lam := le_trans hA hAD
  rw [isurplus_eq hκ, isurplus_eq hκ, kval_iter hN hκ hD, kval_iter hN hκ hD]
  have hP := P_succ_le hN hA hAD t
  have hP1 := (P_bounds hN hA hAD (t + 1)).1
  have hg : (1 - lam) * (x u i - 1 / Fintype.card H) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)
  have hm := m_le_one (H := H) hl0 hl1
  refine mul_le_mul_of_nonneg_left (f_mono ?_ ?_) (by positivity)
  · nlinarith
  · nlinarith

theorem above_falls {u : H → ℝ} (hN : 0 < ∑ j, u j) (hθ : 0 < θ) (hκ : 0 < κ)
    (hl0 : 0 ≤ lam) (hl1 : lam ≤ 1) {i : H} (ha : 1 / Fintype.card H ≤ x u i)
    (hx1 : x u i ≤ 1) (t : ℕ) :
    isurplus θ κ lam ((step θ κ lam)^[t + 1] u) i ≤ isurplus θ κ lam ((step θ κ lam)^[t] u) i := by
  obtain ⟨hA, hAD⟩ := setup (H := H) hθ hκ hl0 hl1
  have hD : 0 ≤ D H θ κ lam := le_trans hA hAD
  rw [isurplus_eq hκ, isurplus_eq hκ, kval_iter hN hκ hD, kval_iter hN hκ hD]
  have hP := P_succ_le hN hA hAD t
  have hPb := P_bounds hN hA hAD t
  have hg : 0 ≤ (1 - lam) * (x u i - 1 / Fintype.card H) := mul_nonneg (by linarith) (by linarith)
  have hid : m H lam + (1 - lam) * (x u i - 1 / Fintype.card H) = lam + (1 - lam) * x u i := by
    unfold m; ring
  have hk0 : m H lam + (1 - lam) * (x u i - 1 / Fintype.card H) ≤ 1 := by
    rw [hid]; nlinarith [mul_le_mul_of_nonneg_left hx1 (by linarith : (0 : ℝ) ≤ 1 - lam)]
  have h1 := mul_le_mul_of_nonneg_left hP hg
  have h2 := mul_le_mul_of_nonneg_left hPb.2 hg
  refine mul_le_mul_of_nonneg_left (f_mono ?_ ?_) (by positivity)
  · linarith
  · linarith

theorem individual_limit {u : H → ℝ} (hN : 0 < ∑ j, u j) (hθ : 0 < θ) (hκ : 0 < κ)
    (hl0 : 0 < lam) (hl1 : lam ≤ 1) (i : H) :
    Tendsto (fun t => isurplus θ κ lam ((step θ κ lam)^[t] u) i) atTop
      (𝓝 (θ ^ 2 / κ * f (m H lam))) := by
  obtain ⟨hA, -⟩ := setup (H := H) hθ hκ hl0.le hl1
  have hAD := lam_pos (H := H) hθ hκ hl0
  have hD : 0 ≤ D H θ κ lam := by linarith
  have hp : Tendsto (P θ κ lam u) atTop (𝓝 0) := prod_tendsto_zero hN hA hAD
  simp only [isurplus_eq hκ, kval_iter hN hκ hD]
  have hk : Tendsto (fun t => m H lam + (1 - lam) * (x u i - 1 / Fintype.card H) *
      P θ κ lam u t) atTop (𝓝 (m H lam)) := by
    simpa using (tendsto_const_nhds (x := m H lam)).add
      ((tendsto_const_nhds (x := (1 - lam) * (x u i - 1 / (Fintype.card H : ℝ)))).mul hp)
  have hf : Continuous f := by unfold f; fun_prop
  exact tendsto_const_nhds.mul ((hf.tendsto _).comp hk)

end IndividualWelfarePath

#print axioms IndividualWelfarePath.isurplus_eq
#print axioms IndividualWelfarePath.f_mono
#print axioms IndividualWelfarePath.m_le_one
#print axioms IndividualWelfarePath.P_bounds
#print axioms IndividualWelfarePath.P_succ_le
#print axioms IndividualWelfarePath.kval_iter
#print axioms IndividualWelfarePath.below_rises
#print axioms IndividualWelfarePath.above_falls
#print axioms IndividualWelfarePath.individual_limit
