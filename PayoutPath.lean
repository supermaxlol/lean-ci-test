import IndividualWelfarePath

/-! Stage 466 (draft): the path of payouts received under mixed payout rules.

In stage 463's dynamic household `i` receives `lam·θc_i` (the contributor share of its own
output) plus `(1−lam)x_i` of the pooled output `θΣc_j`.

(i) `payout_total`: payouts sum to total output `θΣc_j` (output is fully distributed).
(ii) `payout_eq`: payout `= (θ²/κ)(m + (1−lam)(lam + n·m)(x_i − 1/n))`, `m = lam + (1−lam)/n`.
(iii) `payout_iter`: along the dynamic, the gap term scales by stage 463's `P_t`.
(iv) `payout_below_rises`, `payout_above_falls`: for `lam ∈ [0, 1]` a household starting at or
     below the equal share never receives less than at the previous date; one at or above it
     never receives more.
(v) `payout_limit`: for `lam ∈ (0, 1]` every household's payout converges to `(θ²/κ)m`, the
    equal-holdings payout.

Not proved: risk aversion; non-quadratic costs. -/
noncomputable section
open scoped BigOperators
open Filter Topology

namespace PayoutPath
open HoldingsFeedback MixedPayoutFeedback MixedWelfarePath IndividualWelfarePath

variable {H : Type*} [Fintype H] [Nonempty H]

def payout (θ κ lam : ℝ) (u : H → ℝ) (i : H) : ℝ :=
  lam * θ * MixedPayoutFeedback.contrib θ κ lam u i
    + (1 - lam) * x u i * (θ * ∑ j, MixedPayoutFeedback.contrib θ κ lam u j)

variable {θ κ lam : ℝ}

omit [Nonempty H] in
theorem payout_total {u : H → ℝ} (hN : 0 < ∑ j, u j) :
    ∑ i, payout θ κ lam u i = θ * ∑ j, MixedPayoutFeedback.contrib θ κ lam u j := by
  unfold payout
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul, ← Finset.mul_sum, shares_sum hN]
  ring

theorem payout_eq {u : H → ℝ} (hN : 0 < ∑ j, u j) (hκ : 0 < κ) (i : H) :
    payout θ κ lam u i = θ ^ 2 / κ * (m H lam + (1 - lam) * (lam + Fintype.card H * m H lam)
      * (x u i - 1 / Fintype.card H)) := by
  have hn : (0 : ℝ) < Fintype.card H := Nat.cast_pos.2 Fintype.card_pos
  have hc : ∀ j, MixedPayoutFeedback.contrib θ κ lam u j = θ / κ * lam + θ / κ * (1 - lam) * x u j :=
    fun j => by unfold MixedPayoutFeedback.contrib; ring
  have hs : ∑ j, MixedPayoutFeedback.contrib θ κ lam u j
      = θ / κ * (Fintype.card H * lam + (1 - lam)) := by
    simp only [hc]
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum,
      shares_sum hN]
    ring
  unfold payout; rw [hs, hc]; unfold m; field_simp; ring

theorem payout_iter {u : H → ℝ} (hN : 0 < ∑ j, u j) (hκ : 0 < κ) (hD : 0 ≤ D H θ κ lam)
    (t : ℕ) (i : H) :
    payout θ κ lam ((step θ κ lam)^[t] u) i = θ ^ 2 / κ * (m H lam + (1 - lam) *
      (lam + Fintype.card H * m H lam) * (x u i - 1 / Fintype.card H) * P θ κ lam u t) := by
  have hpos : 0 < ∑ j, (step θ κ lam)^[t] u j := by
    rw [(MixedPayoutFeedback.iterate hN hκ hD t).1]
    have : (0 : ℝ) ≤ t * D H θ κ lam := mul_nonneg (Nat.cast_nonneg t) hD
    linarith
  have hk := kval_iter hN hκ hD t i
  unfold kval m at hk
  have key : (1 - lam) * (x ((step θ κ lam)^[t] u) i - 1 / Fintype.card H)
      = (1 - lam) * (x u i - 1 / Fintype.card H) * P θ κ lam u t := by linear_combination hk
  rw [payout_eq hpos hκ,
    show (1 - lam) * (lam + Fintype.card H * m H lam) * (x ((step θ κ lam)^[t] u) i - 1 / Fintype.card H)
      = (lam + Fintype.card H * m H lam) * ((1 - lam) * (x ((step θ κ lam)^[t] u) i - 1 / Fintype.card H))
      by ring, key]
  ring

theorem coef_nonneg (hl0 : 0 ≤ lam) (hl1 : lam ≤ 1) :
    0 ≤ (1 - lam) * (lam + Fintype.card H * m H lam) := by
  have hn : (0 : ℝ) < Fintype.card H := Nat.cast_pos.2 Fintype.card_pos
  have hm : 0 ≤ m H lam := by unfold m; have := div_nonneg (by linarith : (0:ℝ) ≤ 1 - lam) hn.le; linarith
  exact mul_nonneg (by linarith) (by positivity)

theorem payout_below_rises {u : H → ℝ} (hN : 0 < ∑ j, u j) (hθ : 0 < θ) (hκ : 0 < κ)
    (hl0 : 0 ≤ lam) (hl1 : lam ≤ 1) {i : H} (hb : x u i ≤ 1 / Fintype.card H) (t : ℕ) :
    payout θ κ lam ((step θ κ lam)^[t] u) i ≤ payout θ κ lam ((step θ κ lam)^[t + 1] u) i := by
  obtain ⟨hA, hAD⟩ := setup (H := H) hθ hκ hl0 hl1
  have hD : 0 ≤ D H θ κ lam := le_trans hA hAD
  rw [payout_iter hN hκ hD, payout_iter hN hκ hD]
  have hg : (1 - lam) * (lam + Fintype.card H * m H lam) * (x u i - 1 / Fintype.card H) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (coef_nonneg hl0 hl1) (by linarith)
  have := mul_le_mul_of_nonpos_left (P_succ_le hN hA hAD t) hg
  exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)

theorem payout_above_falls {u : H → ℝ} (hN : 0 < ∑ j, u j) (hθ : 0 < θ) (hκ : 0 < κ)
    (hl0 : 0 ≤ lam) (hl1 : lam ≤ 1) {i : H} (ha : 1 / Fintype.card H ≤ x u i) (t : ℕ) :
    payout θ κ lam ((step θ κ lam)^[t + 1] u) i ≤ payout θ κ lam ((step θ κ lam)^[t] u) i := by
  obtain ⟨hA, hAD⟩ := setup (H := H) hθ hκ hl0 hl1
  have hD : 0 ≤ D H θ κ lam := le_trans hA hAD
  rw [payout_iter hN hκ hD, payout_iter hN hκ hD]
  have hg : 0 ≤ (1 - lam) * (lam + Fintype.card H * m H lam) * (x u i - 1 / Fintype.card H) :=
    mul_nonneg (coef_nonneg hl0 hl1) (by linarith)
  have := mul_le_mul_of_nonneg_left (P_succ_le hN hA hAD t) hg
  exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)

theorem payout_limit {u : H → ℝ} (hN : 0 < ∑ j, u j) (hθ : 0 < θ) (hκ : 0 < κ)
    (hl0 : 0 < lam) (hl1 : lam ≤ 1) (i : H) :
    Tendsto (fun t => payout θ κ lam ((step θ κ lam)^[t] u) i) atTop
      (𝓝 (θ ^ 2 / κ * m H lam)) := by
  obtain ⟨hA, -⟩ := setup (H := H) hθ hκ hl0.le hl1
  have hAD := lam_pos (H := H) hθ hκ hl0
  have hD : 0 ≤ D H θ κ lam := by linarith
  have hp : Tendsto (P θ κ lam u) atTop (𝓝 0) := prod_tendsto_zero hN hA hAD
  simp only [payout_iter hN hκ hD]
  simpa using (tendsto_const_nhds (x := θ ^ 2 / κ)).mul ((tendsto_const_nhds (x := m H lam)).add
    ((tendsto_const_nhds (x := (1 - lam) * (lam + Fintype.card H * m H lam) *
      (x u i - 1 / (Fintype.card H : ℝ)))).mul hp))

end PayoutPath

#print axioms PayoutPath.payout_total
#print axioms PayoutPath.payout_eq
#print axioms PayoutPath.payout_iter
#print axioms PayoutPath.coef_nonneg
#print axioms PayoutPath.payout_below_rises
#print axioms PayoutPath.payout_above_falls
#print axioms PayoutPath.payout_limit
