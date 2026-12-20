import ShareConvergence

/-! Stage 442: endogenous contribution responses to the payout rule.

Each of `n` households chooses a contribution `y ∈ [0, C]` at private cost `k` per unit; output
is `θ` per unit contributed. Output is paid out by the stage-435 mixed rule: a fraction `lam`
pro rata to contribution, `1 − lam` split equally. With the others contributing `O` in total, a
household's payoff is

  `pay y O = lam θ y + (1 − lam) θ (y + O)/n − k y = m · y + (1 − lam) θ O / n`,
  `m = θ (lam + (1 − lam)/n) − k`  (the private marginal return).

(i) `pay_eq`: the payoff is linear in own contribution, with slope `m` independent of others.
(ii) `best_full`, `best_zero`: if `m > 0`, contributing the maximum `C` is the strictly best
     choice whatever the others do; if `m < 0`, contributing nothing is.
(iii) `equal_free_ride`: under equal split (`lam = 0`) with `θ < n k`, `m < 0`, so no
      household contributes even though each unit creates `θ > k` (when `k < θ`): the
      free-rider outcome. `pro_rata_contributes`: under pro rata (`lam = 1`) with `k < θ`,
      `m > 0`, so everyone contributes fully.
(iv) `tradeoff`: for `n > 1`, `θ > 0` and `γ > 0`, raising `lam` strictly raises the incentive
     `m` AND strictly raises the stage-435 contraction factor `ρ(γ, lam)`, so it slows the
     convergence of shares to equality. Incentives and deconcentration pull in opposite
     directions; the mathematics states the trade-off, it does not choose `lam`.

Not proved: nonlinear costs, risk aversion, or contributions that change ownership in later
periods (here contributions are one-shot). -/
noncomputable section

namespace EndogenousContribution
open ShareConvergence

def m (θ k lam n : ℝ) : ℝ := θ * (lam + (1 - lam) / n) - k

def pay (θ k lam n y O : ℝ) : ℝ := lam * θ * y + (1 - lam) * θ * (y + O) / n - k * y

theorem pay_eq (θ k lam n y O : ℝ) :
    pay θ k lam n y O = m θ k lam n * y + (1 - lam) * θ * O / n := by
  unfold pay m; ring

theorem best_full {θ k lam n y O C : ℝ} (hm : 0 < m θ k lam n) (hy : y < C) :
    pay θ k lam n y O < pay θ k lam n C O := by
  rw [pay_eq, pay_eq]; nlinarith

theorem best_zero {θ k lam n y O : ℝ} (hm : m θ k lam n < 0) (hy : 0 < y) :
    pay θ k lam n y O < pay θ k lam n 0 O := by
  rw [pay_eq, pay_eq]; nlinarith

theorem equal_free_ride {θ k n : ℝ} (hn : 0 < n) (h : θ < n * k) : m θ k 0 n < 0 := by
  unfold m
  rw [show θ * (0 + (1 - 0) / n) - k = (θ - n * k) / n by field_simp; ring]
  exact div_neg_of_neg_of_pos (by linarith) hn

theorem pro_rata_contributes {θ k n : ℝ} (h : k < θ) : 0 < m θ k 1 n := by
  unfold m; simp; linarith

theorem m_strictMono {θ k n lam lam' : ℝ} (hθ : 0 < θ) (hn : 1 < n) (h : lam < lam') :
    m θ k lam n < m θ k lam' n := by
  unfold m
  have hn0 : 0 < n := by linarith
  have : lam + (1 - lam) / n < lam' + (1 - lam') / n := by
    have e : ∀ x : ℝ, x + (1 - x) / n = x * (1 - 1 / n) + 1 / n := fun x => by
      field_simp; ring
    rw [e, e]
    have : 0 < 1 - 1 / n := by rw [sub_pos, div_lt_one hn0]; exact hn
    nlinarith
  nlinarith

theorem rho_strictMono {γ lam lam' : ℝ} (hγ : 0 < γ) (h : lam < lam') :
    rho γ lam < rho γ lam' := by
  unfold rho
  apply div_lt_div_of_pos_right _ (by linarith)
  nlinarith

/-- (iv) More pro rata: stronger incentives, slower deconcentration. -/
theorem tradeoff {θ k n γ lam lam' : ℝ} (hθ : 0 < θ) (hn : 1 < n) (hγ : 0 < γ)
    (h : lam < lam') :
    m θ k lam n < m θ k lam' n ∧ rho γ lam < rho γ lam' :=
  ⟨m_strictMono hθ hn h, rho_strictMono hγ h⟩

/-- Exact example: n = 3, θ = 2, k = 1. Equal split: nobody contributes; pro rata: all do;
`lam = 1/2` gives `m = 1/3 > 0` (contribute) with `ρ(1, 1/2) = 3/4 < 1` (shares still
deconcentrate). -/
theorem example3 :
    m 2 1 0 3 < 0 ∧ 0 < m 2 1 1 3 ∧ m 2 1 (1 / 2) 3 = 1 / 3 ∧ rho 1 (1 / 2) = 3 / 4 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> norm_num [m, rho]


/-- Witness (Stage 442): `tradeoff` with output `θ = 2`, cost `k = 1`,
`n = 3` households, issuance `γ = 1`, raising the pro-rata weight from
`lam = 0` to `lam = 1 / 2`: the contribution incentive `m` rises and the
share contraction factor `rho` rises with it. -/
theorem stage442_witness_tradeoff :
    m (2 : ℝ) (1 : ℝ) (0 : ℝ) (3 : ℝ) < m (2 : ℝ) (1 : ℝ) ((1 : ℝ) / 2) (3 : ℝ) ∧
      rho (1 : ℝ) (0 : ℝ) < rho (1 : ℝ) ((1 : ℝ) / 2) := by
  exact tradeoff (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- NEGATIVE (Stage 442): dropping the named hypothesis `hn` (`1 < n`) of
`tradeoff` in the same model with `n = 1` household: raising `lam` from
`0` to `1 / 2` does not raise the incentive `m`, which stays at `1`. -/
theorem stage442_negative_drop_n_gt_one :
    ¬ m (2 : ℝ) (1 : ℝ) (0 : ℝ) (1 : ℝ) <
        m (2 : ℝ) (1 : ℝ) ((1 : ℝ) / 2) (1 : ℝ) ∧
      m (2 : ℝ) (1 : ℝ) (0 : ℝ) (1 : ℝ) = 1 ∧
      m (2 : ℝ) (1 : ℝ) ((1 : ℝ) / 2) (1 : ℝ) = 1 := by
  refine ⟨?_, ?_, ?_⟩ <;> norm_num [m]

end EndogenousContribution

#print axioms EndogenousContribution.pay_eq
#print axioms EndogenousContribution.best_full
#print axioms EndogenousContribution.best_zero
#print axioms EndogenousContribution.equal_free_ride
#print axioms EndogenousContribution.pro_rata_contributes
#print axioms EndogenousContribution.m_strictMono
#print axioms EndogenousContribution.rho_strictMono
#print axioms EndogenousContribution.tradeoff
#print axioms EndogenousContribution.example3
#print axioms EndogenousContribution.stage442_witness_tradeoff
#print axioms EndogenousContribution.stage442_negative_drop_n_gt_one
