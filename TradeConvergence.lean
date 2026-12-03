import FundedIssuance

/-! Stage 441 (draft): long-run ownership with secondary trading.

Stage 439 proved convergence of shares to `1/n` only when the market step leaves holdings
unchanged. Here secondary trade at each date may move a household's share by any amount
`e_t` with `|e_t| ≤ E`; it need not follow any rule. With issuance rule `lam < 1` and rates
`γ t ≥ g0 > 0`, and `ρ = ρ(g0) < 1`:

(i) `perturbed_bound`: `|x_t − 1/n| ≤ ρ^t |x_0 − 1/n| + E ρ / (1 − ρ)`;
(ii) `grow_trade_bound`: the same bound holds for the actual shares of the stage-439 growing
     economy (409 market step with any inputs, then issuance), with `e_t` the change in the
     share caused by that date's market step.

So trade can keep shares away from equality only by an amount proportional to the size of
trade, `E ρ/(1 − ρ)`. With no trade (`E = 0`) this gives the 439 convergence. With pure pro rata
(`lam = 1`, `ρ = 1`) no such bound holds (stage 435 `pro_rata_fixed`). -/
noncomputable section
open scoped BigOperators

namespace TradeConvergence
open ShareConvergence GrowingState CanonicalState

theorem perturbed_bound (γ e y : ℕ → ℝ) {g0 lam n E : ℝ} (hg0 : 0 < g0)
    (hγ : ∀ t, g0 ≤ γ t) (hl0 : 0 ≤ lam) (hl1 : lam < 1) (hn : n ≠ 0)
    (hy : ∀ t, y (t + 1) = step (γ t) lam n (y t + e t)) (hE : ∀ t, |e t| ≤ E) :
    ∀ t, |y t - 1 / n| ≤ rho g0 lam ^ t * |y 0 - 1 / n|
      + E * rho g0 lam / (1 - rho g0 lam)
  | 0 => by
    have hE0 : 0 ≤ E := (abs_nonneg _).trans (hE 0)
    have hr0 := rho_nonneg hg0.le hl0
    have hr1 := rho_lt_one hg0 hl1
    have : 0 ≤ E * rho g0 lam / (1 - rho g0 lam) :=
      div_nonneg (mul_nonneg hE0 hr0) (by linarith)
    simp; linarith
  | t + 1 => by
    have ih := perturbed_bound γ e y hg0 hγ hl0 hl1 hn hy hE t
    have hγt : 0 ≤ γ t := hg0.le.trans (hγ t)
    have hr0 := rho_nonneg hg0.le hl0
    have hr1 := rho_lt_one hg0 hl1
    have hrt := rho_anti hg0.le (hγ t) hl1.le
    have hrt0 := rho_nonneg hγt hl0
    rw [hy t, step_dev hγt hn, abs_mul, abs_of_nonneg hrt0]
    have htri : |y t + e t - 1 / n| ≤ |y t - 1 / n| + E := by
      have := abs_add_le (y t - 1 / n) (e t)
      rw [show y t - 1 / n + e t = y t + e t - 1 / n by ring] at this
      linarith [hE t]
    set ρ := rho g0 lam
    have h1r : 0 < 1 - ρ := by linarith
    calc rho (γ t) lam * |y t + e t - 1 / n|
        ≤ ρ * (|y t - 1 / n| + E) :=
          mul_le_mul hrt htri (abs_nonneg _) hr0
      _ ≤ ρ * (ρ ^ t * |y 0 - 1 / n| + E * ρ / (1 - ρ) + E) := by
          have := mul_le_mul_of_nonneg_left ih hr0; nlinarith
      _ = ρ ^ (t + 1) * |y 0 - 1 / n| + E * ρ / (1 - ρ) := by
          field_simp; ring

variable {H J S : Type*} [Fintype H] [Fintype J] [Fintype S] [Nonempty H]

theorem grow_trade_bound (γ : ℕ → ℝ) (hγ : ∀ t, 0 ≤ γ t) (lam : ℝ) (hl0 : 0 ≤ lam)
    (hl1 : lam ≤ 1) (x : ℕ → Inputs H J S) (g0 : GState H J) (j : J) (i : H)
    {g0' E : ℝ} (hg0 : 0 < g0') (hg : ∀ t, g0' ≤ γ t) (hlt : lam < 1)
    (hE : ∀ t, |sh (mstep (x t) (grow γ hγ lam hl0 hl1 x g0 t)) j i
      - sh (grow γ hγ lam hl0 hl1 x g0 t) j i| ≤ E) (t : ℕ) :
    |sh (grow γ hγ lam hl0 hl1 x g0 t) j i - 1 / Fintype.card H|
      ≤ rho g0' lam ^ t * |sh g0 j i - 1 / Fintype.card H|
        + E * rho g0' lam / (1 - rho g0' lam) := by
  have hn : (Fintype.card H : ℝ) ≠ 0 := (Nat.cast_pos.2 Fintype.card_pos).ne'
  exact perturbed_bound γ
    (fun t => sh (mstep (x t) (grow γ hγ lam hl0 hl1 x g0 t)) j i
      - sh (grow γ hγ lam hl0 hl1 x g0 t) j i)
    (fun t => sh (grow γ hγ lam hl0 hl1 x g0 t) j i) hg0 hg hl0 hlt hn
    (fun t => by
      simp only [add_sub_cancel]
      exact grow_share γ hγ lam hl0 hl1 x g0 t j i) hE t

end TradeConvergence

#print axioms TradeConvergence.perturbed_bound
#print axioms TradeConvergence.grow_trade_bound
