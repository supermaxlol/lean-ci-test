import MixedRate

/-! Stage 487 (draft): the exact constant in the mixed-payout convergence rate.

Stage 475 proved `(N₀/(N₀ + tD))^α ≤ P_t ≤ ((N₀ + D)/(N₀ + (t+1)D))^α` for the stage-463
product `P_t = Π_{s<t} (N₀ + sD + A)/(N₀ + sD + D)`, so gaps decay like `t^(−α)`; the exact
constant was open.

(i) `ratio_tendsto`: for `a, b > 0`,
    `n^(b − a) · Π_{j ≤ n} (a + j)/(b + j) → Γ(b)/Γ(a)`, from Euler's limit formula
    (`Real.GammaSeq_tendsto_Gamma`).
(ii) `P_rescaled`: `P_t = Π_{s<t} (a + s)/(b + s)` with `a = (N₀ + A)/D`, `b = (N₀ + D)/D`, and
     `b − a = α`.
(iii) `P_asymptotic`: `n^α · P_{n+1} → Γ((N₀ + D)/D) / Γ((N₀ + A)/D)`. So
      `P_t ~ C · t^(−α)` with the exact constant `C = Γ((N₀ + D)/D)/Γ((N₀ + A)/D) > 0`
      (`C_pos`); the welfare shortfall of stage 464 behaves like `c·G₀·C²·t^(−2α)`.

The constant depends on initial total holdings `N₀` (through `a`, `b`) as well as on the rule;
it is a statement about the stage-463 model only. -/
noncomputable section
open scoped BigOperators
open Filter Topology

namespace GammaRate
open HoldingsFeedback MixedPayoutFeedback MixedWelfarePath MixedRate

/-- (i) Ratio of Euler products. -/
theorem ratio_tendsto {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    Tendsto (fun n : ℕ => (n : ℝ) ^ (b - a) *
      ∏ j ∈ Finset.range (n + 1), (a + j) / (b + j)) atTop
      (𝓝 (Real.Gamma b / Real.Gamma a)) := by
  have hlim := (Real.GammaSeq_tendsto_Gamma b).div (Real.GammaSeq_tendsto_Gamma a)
    (Real.Gamma_pos_of_pos ha).ne'
  refine hlim.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hPa : (∏ j ∈ Finset.range (n + 1), (a + (j : ℝ))) ≠ 0 := by
    apply Finset.prod_ne_zero_iff.2
    intro j _
    have hj : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg j
    linarith
  have hPb : (∏ j ∈ Finset.range (n + 1), (b + (j : ℝ))) ≠ 0 := by
    apply Finset.prod_ne_zero_iff.2
    intro j _
    have hj : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg j
    linarith
  have hf : (Nat.factorial n : ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos n).ne'
  have hna : (n : ℝ) ^ a ≠ 0 := (Real.rpow_pos_of_pos hn0 a).ne'
  have hnb : (n : ℝ) ^ b ≠ 0 := (Real.rpow_pos_of_pos hn0 b).ne'
  unfold Real.GammaSeq
  simp only [Pi.div_apply]
  rw [Finset.prod_div_distrib, Real.rpow_sub hn0]
  field_simp

/-- (ii) `P_t` as a ratio of shifted products. -/
theorem P_rescaled {H : Type*} [Fintype H] {θ κ lam : ℝ} (u : H → ℝ)
    (hD : 0 < D H θ κ lam) (t : ℕ) :
    P θ κ lam u t = ∏ s ∈ Finset.range t,
      ((∑ j, u j + A θ κ lam) / D H θ κ lam + s) /
        ((∑ j, u j + D H θ κ lam) / D H θ κ lam + s) := by
  unfold P
  refine Finset.prod_congr rfl fun s _ => ?_
  have hD' := hD.ne'
  rw [div_add' _ _ _ hD', div_add' _ _ _ hD', div_div_div_cancel_right₀ hD']
  ring_nf

theorem gap_alpha {N Dv Av : ℝ} (hD : 0 < Dv) :
    (N + Dv) / Dv - (N + Av) / Dv = alpha Dv Av := by
  unfold alpha; field_simp; ring

/-- The rate constant is positive. -/
theorem C_pos {N Dv Av : ℝ} (hN : 0 < N) (hD : 0 < Dv) (hA : 0 ≤ Av) :
    0 < Real.Gamma ((N + Dv) / Dv) / Real.Gamma ((N + Av) / Dv) :=
  div_pos (Real.Gamma_pos_of_pos (by positivity)) (Real.Gamma_pos_of_pos (by positivity))

/-- (iii) Exact asymptotics: `n^α · P_{n+1} → Γ((N₀+D)/D) / Γ((N₀+A)/D)`. -/
theorem P_asymptotic {H : Type*} [Fintype H] [Nonempty H] {θ κ lam : ℝ} {u : H → ℝ}
    (hN : 0 < ∑ j, u j) (hθ : 0 < θ) (hκ : 0 < κ) (hl0 : 0 ≤ lam) (hl1 : lam ≤ 1) :
    Tendsto (fun n : ℕ => (n : ℝ) ^ alpha (D H θ κ lam) (A θ κ lam) * P θ κ lam u (n + 1))
      atTop (𝓝 (Real.Gamma ((∑ j, u j + D H θ κ lam) / D H θ κ lam) /
        Real.Gamma ((∑ j, u j + A θ κ lam) / D H θ κ lam))) := by
  have hA : 0 ≤ A θ κ lam := div_nonneg (mul_nonneg hθ.le (by linarith)) hκ.le
  have hD : 0 < D H θ κ lam := by
    unfold D
    rcases eq_or_lt_of_le hl0 with h | h
    · rw [← h]; simp; positivity
    · have : 0 < (Fintype.card H : ℝ) * θ * lam / κ := by positivity
      have : 0 ≤ θ * (1 - lam) / κ := div_nonneg (mul_nonneg hθ.le (by linarith)) hκ.le
      linarith
  have ha : 0 < (∑ j, u j + A θ κ lam) / D H θ κ lam := by positivity
  have hb : 0 < (∑ j, u j + D H θ κ lam) / D H θ κ lam := by positivity
  have h := ratio_tendsto ha hb
  rw [gap_alpha hD] at h
  refine h.congr fun n => ?_
  rw [P_rescaled u hD]

end GammaRate

end

#print axioms GammaRate.ratio_tendsto
#print axioms GammaRate.P_rescaled
#print axioms GammaRate.gap_alpha
#print axioms GammaRate.C_pos
#print axioms GammaRate.P_asymptotic
