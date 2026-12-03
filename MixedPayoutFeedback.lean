import HoldingsFeedback

/-! Stage 463 (draft): mixed payout rules in the holdings-feedback dynamic.

Stage 462 paid all output pro rata to holdings, and shares were frozen forever. Here a fraction
`lam ∈ [0, 1]` of the output of each contribution goes to its contributor and `1 − lam` is paid
pro rata to holdings. Household `i` with share `x_i` keeps `lam + (1−lam) x_i` of what its
contribution produces, contributes `c_i = θ(lam + (1−lam)x_i)/κ`, and buys units one for one.
Write `A = θ(1−lam)/κ`, `D = A + nθ lam/κ`.

(i) `total_step`: total units grow by exactly `D` per date.
(ii) `gap_step`: each household's gap from the equal share shrinks by a common factor:
     `x_i' − 1/n = (x_i − 1/n)(N + A)/(N + D)`.
(iii) `iterate`: after `t` dates, `N_t = N₀ + tD` and
      `x_i(t) − 1/n = (x_i(0) − 1/n) ∏_{s<t} (N₀ + sD + A)/(N₀ + sD + D)`.
(iv) `lam_zero`: with `lam = 0`, `A = D`, every factor is 1, and shares are frozen (stage 462).
(v) `prod_tendsto_zero`, `shares_converge`: with ANY `lam > 0` (so `A < D`), the product tends
    to 0 (each factor is at most `exp(−c/(s+1))` and the harmonic series diverges), so every
    household's share converges to the equal share `1/n`.

So the share of output paid to contributors, however small, decides whether initial inequality
is permanent (`lam = 0`) or washes out (`lam > 0`). Convergence is slow (like a power of `t`),
not geometric. With 462 (`equal_best`) this also means the per-period surplus is not frozen at
its initial level when `lam > 0`.

Not proved: the welfare path under `lam > 0`; risk aversion; non-quadratic costs. -/
noncomputable section
open scoped BigOperators
open Filter Topology

namespace MixedPayoutFeedback
open HoldingsFeedback

variable {H : Type*} [Fintype H] [Nonempty H]

def contrib (θ κ lam : ℝ) (u : H → ℝ) (i : H) : ℝ := θ * (lam + (1 - lam) * x u i) / κ
def step (θ κ lam : ℝ) (u : H → ℝ) (i : H) : ℝ := u i + contrib θ κ lam u i
def A (θ κ lam : ℝ) : ℝ := θ * (1 - lam) / κ
def D (H : Type*) [Fintype H] (θ κ lam : ℝ) : ℝ :=
  θ * (1 - lam) / κ + (Fintype.card H : ℝ) * θ * lam / κ

variable {θ κ lam : ℝ}

omit [Nonempty H] in
theorem total_step {u : H → ℝ} (hN : 0 < ∑ j, u j) :
    ∑ i, step θ κ lam u i = ∑ j, u j + D H θ κ lam := by
  have e : ∀ i, θ * (lam + (1 - lam) * x u i) / κ = θ * lam / κ + θ * (1 - lam) / κ * x u i :=
    fun i => by ring
  unfold step contrib
  rw [Finset.sum_add_distrib]
  simp only [e]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, shares_sum hN, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul]
  unfold D; ring

theorem gap_step {u : H → ℝ} (hN : 0 < ∑ j, u j) (hκ : 0 < κ)
    (hS : 0 < ∑ j, u j + D H θ κ lam) (i : H) :
    x (step θ κ lam u) i - 1 / Fintype.card H
      = (x u i - 1 / Fintype.card H) * ((∑ j, u j + A θ κ lam) / (∑ j, u j + D H θ κ lam)) := by
  have hn : (0 : ℝ) < Fintype.card H := Nat.cast_pos.2 Fintype.card_pos
  have hx : x (step θ κ lam u) i = step θ κ lam u i / (∑ j, u j + D H θ κ lam) := by
    unfold x; rw [total_step hN]
  rw [hx, ← mul_div_assoc, eq_div_iff hS.ne', sub_mul, div_mul_cancel₀ _ hS.ne']
  unfold step contrib x D A
  field_simp
  ring

theorem iterate {u : H → ℝ} (hN : 0 < ∑ j, u j) (hκ : 0 < κ) (hD : 0 ≤ D H θ κ lam) (t : ℕ) :
    ∑ j, (step θ κ lam)^[t] u j = ∑ j, u j + t * D H θ κ lam ∧
      ∀ i, x ((step θ κ lam)^[t] u) i - 1 / Fintype.card H
        = (x u i - 1 / Fintype.card H) * ∏ s ∈ Finset.range t,
            (∑ j, u j + s * D H θ κ lam + A θ κ lam) /
              (∑ j, u j + s * D H θ κ lam + D H θ κ lam) := by
  induction t with
  | zero => exact ⟨by simp, fun i => by simp⟩
  | succ t ih =>
    have hpos : 0 < ∑ j, (step θ κ lam)^[t] u j := by
      rw [ih.1]; have : (0 : ℝ) ≤ t * D H θ κ lam := mul_nonneg (Nat.cast_nonneg t) hD
      linarith
    have hS : 0 < ∑ j, (step θ κ lam)^[t] u j + D H θ κ lam := by linarith
    rw [Function.iterate_succ_apply']
    refine ⟨?_, fun i => ?_⟩
    · rw [total_step hpos, ih.1]; push_cast; ring
    · rw [gap_step hpos hκ hS i, ih.2 i, ih.1, Finset.prod_range_succ]; ring

omit [Nonempty H] in
theorem lam_zero : D H θ κ 0 = A θ κ 0 := by unfold D A; ring

theorem lam_pos (hθ : 0 < θ) (hκ : 0 < κ) (hl : 0 < lam) : A θ κ lam < D H θ κ lam := by
  have hn : (0 : ℝ) < Fintype.card H := Nat.cast_pos.2 Fintype.card_pos
  have : 0 < (Fintype.card H : ℝ) * θ * lam / κ := by positivity
  unfold D A; linarith

theorem prod_tendsto_zero {N0 Dv Av : ℝ} (hN : 0 < N0) (hA : 0 ≤ Av) (hAD : Av < Dv) :
    Tendsto (fun t : ℕ => ∏ s ∈ Finset.range t, (N0 + s * Dv + Av) / (N0 + s * Dv + Dv))
      atTop (𝓝 0) := by
  have hDv : 0 < Dv := by linarith
  set c := (Dv - Av) / (N0 + Dv) with hc
  have hc0 : 0 < c := div_pos (by linarith) (by linarith)
  have hf0 : ∀ s : ℕ, 0 ≤ (N0 + s * Dv + Av) / (N0 + s * Dv + Dv) := fun s => by
    have : (0 : ℝ) ≤ s * Dv := mul_nonneg (Nat.cast_nonneg s) hDv.le
    exact div_nonneg (by linarith) (by linarith)
  have hf1 : ∀ s : ℕ, (N0 + s * Dv + Av) / (N0 + s * Dv + Dv)
      ≤ Real.exp (-(c * (1 / ((s : ℝ) + 1)))) := fun s => by
    have hs : (0 : ℝ) ≤ s := Nat.cast_nonneg s
    have hsD : (0 : ℝ) ≤ s * Dv := mul_nonneg hs hDv.le
    have hden : 0 < N0 + s * Dv + Dv := by linarith
    have h1 : c * (1 / ((s : ℝ) + 1)) ≤ (Dv - Av) / (N0 + s * Dv + Dv) := by
      have e : c * (1 / ((s : ℝ) + 1)) = (Dv - Av) / ((N0 + Dv) * ((s : ℝ) + 1)) := by
        rw [hc]; field_simp
      rw [e]
      exact div_le_div_of_nonneg_left (by linarith) hden (by nlinarith)
    have h2 : (N0 + s * Dv + Av) / (N0 + s * Dv + Dv) = 1 - (Dv - Av) / (N0 + s * Dv + Dv) := by
      field_simp; ring
    have h3 := Real.add_one_le_exp (-(c * (1 / ((s : ℝ) + 1))))
    linarith
  have hup : ∀ t : ℕ, ∏ s ∈ Finset.range t, (N0 + s * Dv + Av) / (N0 + s * Dv + Dv)
      ≤ Real.exp (-(c * ∑ s ∈ Finset.range t, 1 / ((s : ℝ) + 1))) := fun t => by
    have hle : ∀ t : ℕ, ∏ s ∈ Finset.range t, (N0 + s * Dv + Av) / (N0 + s * Dv + Dv)
        ≤ ∏ s ∈ Finset.range t, Real.exp (-(c * (1 / ((s : ℝ) + 1)))) := by
      intro t
      induction t with
      | zero => simp
      | succ t ih =>
        rw [Finset.prod_range_succ, Finset.prod_range_succ]
        exact mul_le_mul ih (hf1 t) (hf0 t)
          (Finset.prod_nonneg fun s _ => (Real.exp_pos _).le)
    calc _ ≤ ∏ s ∈ Finset.range t, Real.exp (-(c * (1 / ((s : ℝ) + 1)))) := hle t
      _ = _ := by rw [← Real.exp_sum, Finset.sum_neg_distrib, ← Finset.mul_sum]
  have hg : Tendsto (fun t : ℕ => Real.exp (-(c * ∑ s ∈ Finset.range t, 1 / ((s : ℝ) + 1))))
      atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp
      (Real.tendsto_sum_range_one_div_nat_succ_atTop.const_mul_atTop hc0))
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hg
    (fun t => Finset.prod_nonneg fun s _ => hf0 s) hup

theorem shares_converge {u : H → ℝ} (hN : 0 < ∑ j, u j) (hθ : 0 < θ) (hκ : 0 < κ)
    (hl0 : 0 < lam) (hl1 : lam ≤ 1) (i : H) :
    Tendsto (fun t => x ((step θ κ lam)^[t] u) i) atTop (𝓝 (1 / Fintype.card H)) := by
  have hAD := lam_pos (H := H) hθ hκ hl0
  have hA : 0 ≤ A θ κ lam := div_nonneg (mul_nonneg hθ.le (by linarith)) hκ.le
  have hD : 0 ≤ D H θ κ lam := by linarith
  have hp := prod_tendsto_zero hN hA hAD
  have e : ∀ t, x ((step θ κ lam)^[t] u) i = 1 / Fintype.card H + (x u i - 1 / Fintype.card H) *
      ∏ s ∈ Finset.range t, (∑ j, u j + s * D H θ κ lam + A θ κ lam) /
        (∑ j, u j + s * D H θ κ lam + D H θ κ lam) := fun t => by
    rw [← (iterate hN hκ hD t).2 i]; ring
  simp only [e]
  simpa using (tendsto_const_nhds (x := 1 / (Fintype.card H : ℝ))).add
    ((tendsto_const_nhds (x := x u i - 1 / (Fintype.card H : ℝ))).mul hp)

end MixedPayoutFeedback

#print axioms MixedPayoutFeedback.total_step
#print axioms MixedPayoutFeedback.gap_step
#print axioms MixedPayoutFeedback.iterate
#print axioms MixedPayoutFeedback.lam_zero
#print axioms MixedPayoutFeedback.lam_pos
#print axioms MixedPayoutFeedback.prod_tendsto_zero
#print axioms MixedPayoutFeedback.shares_converge
