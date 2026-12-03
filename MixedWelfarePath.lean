import MixedPayoutFeedback

/-! Stage 464 (draft): the welfare path under mixed payout rules.

In stage 463's dynamic (fraction `lam` of output to contributors, `1 − lam` pro rata to
holdings), household `i` keeps `k_i = lam + (1−lam)x_i` of what its contribution produces. Total
surplus `Σ (θ c_i − κ c_i²/2)` with `c_i = θk_i/κ`:

(i) `msurplus_formula`: total surplus `= Seq − (θ²(1−lam)²/(2κ)) Σ (x_i − 1/n)²`, where `Seq`
    is the surplus at equal holdings. Surplus is lower the further holdings are from equal.
(ii) `gapsq_iterate`: along the dynamic, `Σ (x_i(t) − 1/n)² = P_t² Σ (x_i(0) − 1/n)²`, with
     `P_t` the product of stage 463.
(iii) `welfare_mono`: for `lam ∈ [0, 1]`, total surplus never falls from one date to the next.
(iv) `welfare_limit`: for `lam ∈ (0, 1]`, total surplus converges to `Seq`, the equal-holdings
     level.

So under any mixed rule with `lam > 0` output rises over time towards the equal-holdings
benchmark; with `lam = 0` (462) it stays at its initial level forever.

Not proved: risk aversion; non-quadratic costs; household (not total) welfare paths. -/
noncomputable section
open scoped BigOperators
open Filter Topology

namespace MixedWelfarePath
open HoldingsFeedback MixedPayoutFeedback

variable {H : Type*} [Fintype H] [Nonempty H]

def msurplus (θ κ lam : ℝ) (u : H → ℝ) : ℝ :=
  ∑ i, (θ * contrib θ κ lam u i - κ * contrib θ κ lam u i ^ 2 / 2)

def gapsq (u : H → ℝ) : ℝ := ∑ i, (x u i - 1 / Fintype.card H) ^ 2

def m (H : Type*) [Fintype H] (lam : ℝ) : ℝ := lam + (1 - lam) / Fintype.card H

def Seq (H : Type*) [Fintype H] (θ κ lam : ℝ) : ℝ :=
  θ ^ 2 / κ * (Fintype.card H * (m H lam - m H lam ^ 2 / 2))

def P (θ κ lam : ℝ) (u : H → ℝ) (t : ℕ) : ℝ :=
  ∏ s ∈ Finset.range t, (∑ j, u j + s * D H θ κ lam + A θ κ lam) /
    (∑ j, u j + s * D H θ κ lam + D H θ κ lam)

variable {θ κ lam : ℝ}

theorem msurplus_formula {u : H → ℝ} (hN : 0 < ∑ j, u j) (hκ : 0 < κ) :
    msurplus θ κ lam u = Seq H θ κ lam - θ ^ 2 * (1 - lam) ^ 2 / (2 * κ) * gapsq u := by
  have hn : (0 : ℝ) < Fintype.card H := Nat.cast_pos.2 Fintype.card_pos
  have e : ∀ i, θ * contrib θ κ lam u i - κ * contrib θ κ lam u i ^ 2 / 2
      = θ ^ 2 / κ * (m H lam - m H lam ^ 2 / 2)
        + θ ^ 2 / κ * (1 - lam) * (1 - m H lam) * (x u i - 1 / Fintype.card H)
        - θ ^ 2 * (1 - lam) ^ 2 / (2 * κ) * (x u i - 1 / Fintype.card H) ^ 2 := fun i => by
    unfold MixedPayoutFeedback.contrib m; field_simp; ring
  have hg0 : ∑ i, (x u i - 1 / (Fintype.card H : ℝ)) = 0 := by
    rw [Finset.sum_sub_distrib, shares_sum hN, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      mul_one_div_cancel hn.ne', sub_self]
  unfold msurplus gapsq Seq
  simp only [e]
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, ← Finset.mul_sum, ← Finset.mul_sum, hg0]
  ring

theorem gapsq_iterate {u : H → ℝ} (hN : 0 < ∑ j, u j) (hκ : 0 < κ) (hD : 0 ≤ D H θ κ lam)
    (t : ℕ) : gapsq ((step θ κ lam)^[t] u) = P θ κ lam u t ^ 2 * gapsq u := by
  unfold gapsq P
  simp only [(MixedPayoutFeedback.iterate hN hκ hD t).2, mul_pow]
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring

theorem msurplus_iterate {u : H → ℝ} (hN : 0 < ∑ j, u j) (hκ : 0 < κ) (hD : 0 ≤ D H θ κ lam)
    (t : ℕ) : msurplus θ κ lam ((step θ κ lam)^[t] u)
      = Seq H θ κ lam - θ ^ 2 * (1 - lam) ^ 2 / (2 * κ) * (P θ κ lam u t ^ 2 * gapsq u) := by
  have hpos : 0 < ∑ j, (step θ κ lam)^[t] u j := by
    rw [(MixedPayoutFeedback.iterate hN hκ hD t).1]
    have : (0 : ℝ) ≤ t * D H θ κ lam := mul_nonneg (Nat.cast_nonneg t) hD
    linarith
  rw [msurplus_formula hpos hκ, gapsq_iterate hN hκ hD t]

theorem welfare_mono {u : H → ℝ} (hN : 0 < ∑ j, u j) (hθ : 0 < θ) (hκ : 0 < κ)
    (hl0 : 0 ≤ lam) (hl1 : lam ≤ 1) (t : ℕ) :
    msurplus θ κ lam ((step θ κ lam)^[t] u) ≤ msurplus θ κ lam ((step θ κ lam)^[t + 1] u) := by
  have hn : (0 : ℝ) < Fintype.card H := Nat.cast_pos.2 Fintype.card_pos
  have hA : 0 ≤ A θ κ lam := div_nonneg (mul_nonneg hθ.le (by linarith)) hκ.le
  have hAD : A θ κ lam ≤ D H θ κ lam := by
    have : 0 ≤ (Fintype.card H : ℝ) * θ * lam / κ := by positivity
    unfold D A; linarith
  have hD : 0 ≤ D H θ κ lam := le_trans hA hAD
  rw [msurplus_iterate hN hκ hD, msurplus_iterate hN hκ hD]
  have hsD : (0 : ℝ) ≤ t * D H θ κ lam := mul_nonneg (Nat.cast_nonneg t) hD
  have hden : 0 < ∑ j, u j + t * D H θ κ lam + D H θ κ lam := by linarith
  have hf0 : 0 ≤ (∑ j, u j + t * D H θ κ lam + A θ κ lam) /
      (∑ j, u j + t * D H θ κ lam + D H θ κ lam) := div_nonneg (by linarith) hden.le
  have hf1 : (∑ j, u j + t * D H θ κ lam + A θ κ lam) /
      (∑ j, u j + t * D H θ κ lam + D H θ κ lam) ≤ 1 := (div_le_one hden).2 (by linarith)
  have hP0 : 0 ≤ P θ κ lam u t := Finset.prod_nonneg fun s _ => by
    have : (0 : ℝ) ≤ s * D H θ κ lam := mul_nonneg (Nat.cast_nonneg s) hD
    exact div_nonneg (by linarith) (by linarith)
  have hsucc : P θ κ lam u (t + 1) = P θ κ lam u t *
      ((∑ j, u j + t * D H θ κ lam + A θ κ lam) /
        (∑ j, u j + t * D H θ κ lam + D H θ κ lam)) := by
    unfold P; rw [Finset.prod_range_succ]
  have hle : P θ κ lam u (t + 1) ≤ P θ κ lam u t := by
    rw [hsucc]; exact mul_le_of_le_one_right hP0 hf1
  have hle2 : P θ κ lam u (t + 1) ^ 2 ≤ P θ κ lam u t ^ 2 :=
    pow_le_pow_left₀ (by rw [hsucc]; exact mul_nonneg hP0 hf0) hle 2
  have hg : 0 ≤ gapsq u := Finset.sum_nonneg fun i _ => sq_nonneg _
  have hc : 0 ≤ θ ^ 2 * (1 - lam) ^ 2 / (2 * κ) := by positivity
  have := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hle2 hg) hc
  linarith

theorem welfare_limit {u : H → ℝ} (hN : 0 < ∑ j, u j) (hθ : 0 < θ) (hκ : 0 < κ)
    (hl0 : 0 < lam) (hl1 : lam ≤ 1) :
    Tendsto (fun t => msurplus θ κ lam ((step θ κ lam)^[t] u)) atTop (𝓝 (Seq H θ κ lam)) := by
  have hAD := lam_pos (H := H) hθ hκ hl0
  have hA : 0 ≤ A θ κ lam := div_nonneg (mul_nonneg hθ.le (by linarith)) hκ.le
  have hD : 0 ≤ D H θ κ lam := by linarith
  have hp : Tendsto (P θ κ lam u) atTop (𝓝 0) := prod_tendsto_zero hN hA hAD
  simp only [msurplus_iterate hN hκ hD]
  simpa using (tendsto_const_nhds (x := Seq H θ κ lam)).sub
    ((tendsto_const_nhds (x := θ ^ 2 * (1 - lam) ^ 2 / (2 * κ))).mul
      ((hp.pow 2).mul (tendsto_const_nhds (x := gapsq u))))

end MixedWelfarePath

#print axioms MixedWelfarePath.msurplus_formula
#print axioms MixedWelfarePath.gapsq_iterate
#print axioms MixedWelfarePath.msurplus_iterate
#print axioms MixedWelfarePath.welfare_mono
#print axioms MixedWelfarePath.welfare_limit
