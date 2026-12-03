import MixedWelfarePath

/-! Stage 475 (draft): the rate of convergence under mixed payout rules.

Stages 463–464: under a mixed rule (fraction `lam` of output to contributors), the distance of
holdings from equal shares is `P_t` times its initial value, and the welfare shortfall is
`c·G₀·P_t²`, where `P_t = Π_{s<t} (N₀ + sD + A)/(N₀ + sD + D)`. `P_t → 0` was proved; the rate
was open.

With `α = (D − A)/D` (in the model `α = n·lam / ((1 − lam) + n·lam)`, `alpha_eq`):

(i) `fac_lower`, `fac_upper`: each factor lies between `((M)/(M + D))^α` and
    `((M + D)/(M + 2D))^α`, with `M = N₀ + sD` (both from Bernoulli's inequality for
    exponents in `[0, 1]`).
(ii) `prod_lower`, `prod_upper`, `P_bounds`: `(N₀/(N₀ + tD))^α ≤ P_t ≤ ((N₀ + D)/(N₀ + (t+1)D))^α`.
     So `P_t` decays like `t^(−α)`: a power law, not exponentially.
(iii) `shortfall_bounds`: the welfare shortfall `Seq − W_t` lies between
     `c·G₀·(N₀/(N₀ + tD))^(2α)` and `c·G₀·((N₀ + D)/(N₀ + (t+1)D))^(2α)`.

So the approach to the equal-holdings benchmark is slow: polynomial with exponent `2α`, and
slower the smaller `lam` (as `lam → 0`, `α → 0`). Not proved: the exact constant in
`P_t ~ C·t^(−α)` (a Gamma-function ratio); a closed form for `Σ β^t P_t²`. -/
noncomputable section
open scoped BigOperators
open Real

namespace MixedRate
open HoldingsFeedback MixedPayoutFeedback MixedWelfarePath

section General
variable {N0 Dv Av : ℝ}

/-- The decay exponent. -/
def alpha (Dv Av : ℝ) : ℝ := (Dv - Av) / Dv

theorem alpha_nonneg (hD : 0 < Dv) (hAD : Av ≤ Dv) : 0 ≤ alpha Dv Av :=
  div_nonneg (by linarith) hD.le

theorem alpha_le_one (hD : 0 < Dv) (hA : 0 ≤ Av) : alpha Dv Av ≤ 1 := by
  unfold alpha; rw [div_le_one hD]; linarith

theorem fac_eq {M : ℝ} (hD : 0 < Dv) (hM : 0 ≤ M) :
    (M + Av) / (M + Dv) = 1 - alpha Dv Av * (Dv / (M + Dv)) := by
  have : 0 < M + Dv := by linarith
  unfold alpha; field_simp; ring

theorem fac_lower {M : ℝ} (hD : 0 < Dv) (hA : 0 ≤ Av) (hAD : Av ≤ Dv) (hM : 0 ≤ M) :
    (M / (M + Dv)) ^ alpha Dv Av ≤ (M + Av) / (M + Dv) := by
  have hMD : 0 < M + Dv := by linarith
  have hz : M / (M + Dv) = 1 + -(Dv / (M + Dv)) := by field_simp; ring
  have hz1 : -1 ≤ -(Dv / (M + Dv)) := by
    rw [neg_le_neg_iff, div_le_one hMD]; linarith
  rw [hz, fac_eq hD hM]
  have := rpow_one_add_le_one_add_mul_self hz1 (alpha_nonneg hD hAD) (alpha_le_one hD hA)
  linarith

theorem fac_upper {M : ℝ} (hD : 0 < Dv) (hA : 0 ≤ Av) (hAD : Av ≤ Dv) (hM : 0 < M) :
    (M + Av) / (M + Dv) ≤ ((M + Dv) / (M + Dv + Dv)) ^ alpha Dv Av := by
  have hMD : 0 < M + Dv := by linarith
  set z := Dv / (M + Dv) with hzdef
  have hz0 : 0 ≤ z := div_nonneg hD.le hMD.le
  have hq : (M + Dv + Dv) / (M + Dv) = 1 + z := by rw [hzdef]; field_simp
  have hinv : (M + Dv) / (M + Dv + Dv) = ((M + Dv + Dv) / (M + Dv))⁻¹ := (inv_div _ _).symm
  set a := alpha Dv Av with ha
  have ha0 : 0 ≤ a := alpha_nonneg hD hAD
  have ha1 : a ≤ 1 := alpha_le_one hD hA
  have hb := rpow_one_add_le_one_add_mul_self (s := z) (by linarith) ha0 ha1
  have hpos : 0 < (1 + z) ^ a := rpow_pos_of_pos (by linarith) a
  rw [hinv, hq, inv_rpow (by linarith), fac_eq hD hM.le, ← hzdef, ← ha]
  have hz1 : z < 1 := by rw [hzdef, div_lt_one hMD]; linarith
  have haz' : a * z ≤ 1 * z := mul_le_mul_of_nonneg_right ha1 hz0
  rw [le_inv_comm₀ (by linarith) hpos]
  · calc (1 + z) ^ a ≤ 1 + a * z := hb
      _ ≤ (1 - a * z)⁻¹ := by
        have haz : 0 ≤ a * z := mul_nonneg ha0 hz0
        have haz1 : a * z < 1 := by
          have : z < 1 := by rw [hzdef, div_lt_one hMD]; linarith
          nlinarith
        rw [le_inv_comm₀ (by linarith) (by linarith)]
        rw [inv_eq_one_div, le_div_iff₀ (by linarith)]
        nlinarith

theorem prod_lower (hN : 0 < N0) (hD : 0 < Dv) (hA : 0 ≤ Av) (hAD : Av ≤ Dv) (t : ℕ) :
    (N0 / (N0 + t * Dv)) ^ alpha Dv Av
      ≤ ∏ s ∈ Finset.range t, (N0 + s * Dv + Av) / (N0 + s * Dv + Dv) := by
  induction t with
  | zero => simp [div_self hN.ne']
  | succ t ih =>
    rw [Finset.prod_range_succ]
    have ht : (0 : ℝ) ≤ t := Nat.cast_nonneg t
    have hM : 0 ≤ N0 + t * Dv := by positivity
    have e : N0 / (N0 + ((t + 1 : ℕ) : ℝ) * Dv)
        = N0 / (N0 + t * Dv) * ((N0 + t * Dv) / (N0 + t * Dv + Dv)) := by
      push_cast
      have : 0 < N0 + t * Dv := by positivity
      field_simp; ring
    rw [e, mul_rpow (by positivity) (by positivity)]
    exact mul_le_mul ih (fac_lower hD hA hAD hM) (rpow_nonneg (by positivity) _)
      (Finset.prod_nonneg fun s _ => by
        have : (0 : ℝ) ≤ s := Nat.cast_nonneg s
        exact div_nonneg (by positivity) (by positivity))

theorem prod_upper (hN : 0 < N0) (hD : 0 < Dv) (hA : 0 ≤ Av) (hAD : Av ≤ Dv) (t : ℕ) :
    ∏ s ∈ Finset.range t, (N0 + s * Dv + Av) / (N0 + s * Dv + Dv)
      ≤ ((N0 + Dv) / (N0 + t * Dv + Dv)) ^ alpha Dv Av := by
  induction t with
  | zero => simp [div_self (by linarith : N0 + Dv ≠ 0)]
  | succ t ih =>
    rw [Finset.prod_range_succ]
    have ht : (0 : ℝ) ≤ t := Nat.cast_nonneg t
    have hM : 0 < N0 + t * Dv := by positivity
    have e : (N0 + Dv) / (N0 + ((t + 1 : ℕ) : ℝ) * Dv + Dv)
        = (N0 + Dv) / (N0 + t * Dv + Dv) * ((N0 + t * Dv + Dv) / (N0 + t * Dv + Dv + Dv)) := by
      push_cast
      have : 0 < N0 + t * Dv + Dv := by positivity
      field_simp; ring
    rw [e, mul_rpow (by positivity) (by positivity)]
    have hf0 : 0 ≤ (N0 + t * Dv + Av) / (N0 + t * Dv + Dv) := by positivity
    exact mul_le_mul ih (fac_upper hD hA hAD hM) hf0 (rpow_nonneg (by positivity) _)

end General

variable {H : Type*} [Fintype H] [Nonempty H] {θ κ lam : ℝ}

theorem alpha_eq (hθ : 0 < θ) (hκ : 0 < κ) (hl0 : 0 ≤ lam) (_hl1 : lam ≤ 1) :
    alpha (D H θ κ lam) (A θ κ lam)
      = Fintype.card H * lam / ((1 - lam) + Fintype.card H * lam) := by
  have hn : (1 : ℝ) ≤ Fintype.card H := Nat.one_le_cast.2 Fintype.card_pos
  have hden : 0 < (1 - lam) + Fintype.card H * lam := by
    rcases eq_or_lt_of_le hl0 with h | h
    · rw [← h]; norm_num
    · nlinarith
  unfold alpha D A
  have : θ * (1 - lam) / κ + (Fintype.card H : ℝ) * θ * lam / κ
      = θ / κ * ((1 - lam) + Fintype.card H * lam) := by ring
  rw [this]
  field_simp
  ring

theorem P_bounds {u : H → ℝ} (hN : 0 < ∑ j, u j) (hθ : 0 < θ) (hκ : 0 < κ)
    (hl0 : 0 ≤ lam) (hl1 : lam ≤ 1) (t : ℕ) :
    ((∑ j, u j) / ((∑ j, u j) + t * D H θ κ lam)) ^ alpha (D H θ κ lam) (A θ κ lam)
        ≤ P θ κ lam u t ∧
      P θ κ lam u t ≤ ((∑ j, u j + D H θ κ lam) / ((∑ j, u j) + t * D H θ κ lam
        + D H θ κ lam)) ^ alpha (D H θ κ lam) (A θ κ lam) := by
  have hn : (1 : ℝ) ≤ Fintype.card H := Nat.one_le_cast.2 Fintype.card_pos
  have hA : 0 ≤ A θ κ lam := div_nonneg (mul_nonneg hθ.le (by linarith)) hκ.le
  have hAD : A θ κ lam ≤ D H θ κ lam := by
    unfold D A
    have : 0 ≤ (Fintype.card H : ℝ) * θ * lam / κ := by positivity
    linarith
  have hD : 0 < D H θ κ lam := by
    unfold D
    rcases eq_or_lt_of_le hl0 with h | h
    · rw [← h]; simp; positivity
    · have : 0 < (Fintype.card H : ℝ) * θ * lam / κ := by positivity
      have : 0 ≤ θ * (1 - lam) / κ := div_nonneg (mul_nonneg hθ.le (by linarith)) hκ.le
      linarith
  exact ⟨prod_lower hN hD hA hAD t, prod_upper hN hD hA hAD t⟩

theorem shortfall_bounds {u : H → ℝ} (hN : 0 < ∑ j, u j) (hθ : 0 < θ) (hκ : 0 < κ)
    (hl0 : 0 ≤ lam) (hl1 : lam ≤ 1) (t : ℕ) :
    θ ^ 2 * (1 - lam) ^ 2 / (2 * κ) * gapsq u
        * ((∑ j, u j) / ((∑ j, u j) + t * D H θ κ lam)) ^ (2 * alpha (D H θ κ lam) (A θ κ lam))
        ≤ Seq H θ κ lam - msurplus θ κ lam ((step θ κ lam)^[t] u) ∧
      Seq H θ κ lam - msurplus θ κ lam ((step θ κ lam)^[t] u)
        ≤ θ ^ 2 * (1 - lam) ^ 2 / (2 * κ) * gapsq u
          * ((∑ j, u j + D H θ κ lam) / ((∑ j, u j) + t * D H θ κ lam + D H θ κ lam))
            ^ (2 * alpha (D H θ κ lam) (A θ κ lam)) := by
  have hD0 : 0 ≤ D H θ κ lam := by
    unfold D
    have hn : (0 : ℝ) ≤ Fintype.card H := Nat.cast_nonneg _
    have : 0 ≤ θ * (1 - lam) / κ := div_nonneg (mul_nonneg hθ.le (by linarith)) hκ.le
    have : 0 ≤ (Fintype.card H : ℝ) * θ * lam / κ := by positivity
    linarith
  obtain ⟨hlo, hhi⟩ := P_bounds hN hθ hκ hl0 hl1 t
  have ht : (0 : ℝ) ≤ t := Nat.cast_nonneg t
  have hb1 : 0 ≤ (∑ j, u j) / ((∑ j, u j) + t * D H θ κ lam) := by positivity
  have hb2 : 0 ≤ (∑ j, u j + D H θ κ lam) / ((∑ j, u j) + t * D H θ κ lam + D H θ κ lam) := by
    positivity
  have hg : 0 ≤ gapsq u := Finset.sum_nonneg fun i _ => sq_nonneg _
  have hc : 0 ≤ θ ^ 2 * (1 - lam) ^ 2 / (2 * κ) * gapsq u := by positivity
  rw [msurplus_iterate hN hκ hD0 t]
  have sq1 : ((∑ j, u j) / ((∑ j, u j) + t * D H θ κ lam)) ^ (2 * alpha (D H θ κ lam) (A θ κ lam))
      = (((∑ j, u j) / ((∑ j, u j) + t * D H θ κ lam)) ^ alpha (D H θ κ lam) (A θ κ lam)) ^ 2 := by
    rw [show (2 : ℝ) * alpha (D H θ κ lam) (A θ κ lam) = alpha (D H θ κ lam) (A θ κ lam) * 2 by
      ring, rpow_mul hb1, rpow_two]
  have sq2 : ((∑ j, u j + D H θ κ lam) / ((∑ j, u j) + t * D H θ κ lam + D H θ κ lam))
        ^ (2 * alpha (D H θ κ lam) (A θ κ lam))
      = (((∑ j, u j + D H θ κ lam) / ((∑ j, u j) + t * D H θ κ lam + D H θ κ lam))
        ^ alpha (D H θ κ lam) (A θ κ lam)) ^ 2 := by
    rw [show (2 : ℝ) * alpha (D H θ κ lam) (A θ κ lam) = alpha (D H θ κ lam) (A θ κ lam) * 2 by
      ring, rpow_mul hb2, rpow_two]
  rw [sq1, sq2]
  have hl0' := rpow_nonneg hb1 (alpha (D H θ κ lam) (A θ κ lam))
  have e1 := pow_le_pow_left₀ hl0' hlo 2
  have e2 := pow_le_pow_left₀ (hl0'.trans hlo) hhi 2
  constructor
  · nlinarith [mul_le_mul_of_nonneg_left e1 hc]
  · nlinarith [mul_le_mul_of_nonneg_left e2 hc]

end MixedRate

end

#print axioms MixedRate.fac_lower
#print axioms MixedRate.fac_upper
#print axioms MixedRate.prod_lower
#print axioms MixedRate.prod_upper
#print axioms MixedRate.alpha_eq
#print axioms MixedRate.P_bounds
#print axioms MixedRate.shortfall_bounds
