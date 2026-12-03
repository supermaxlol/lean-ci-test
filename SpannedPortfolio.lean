import LogPortfolio

/-! Stage 544 (draft): from firm shares to state claims, under spanning.

Stage 536 derives the log-utility rule in a market for state-contingent claims; stage 522's households instead buy
firm shares `v j` at prices `q j`, with payoff `∑ j R s j v j` in state `s`. This stage gives the bridge.

(i) `cost_eq`: if share prices are state prices applied to payoffs, `q j = ∑ s p s R s j` (no arbitrage in a spanned
    market), a portfolio costs exactly the state-price value of its payoff.
(ii) `shares_optimal`: so no portfolio on the budget with positive payoffs beats the claims plan `opt` of stage 536.
(iii) `spanned_attains`: if every payoff profile is the payoff of some portfolio (spanning), some portfolio on the
      budget pays exactly `opt`; the share optimum and the claims optimum coincide.
(iv) `market_shares`: with stage 528's state prices `P s / R s`, some portfolio delivers stage 528's wealth `W h s`.

Status: PROVED under two assumptions: share prices are given by state prices (`q = p R`) and the payoff matrix
spans. Stage 551 (`StatePrices`) derives `q = p R` with `p > 0` at any household optimum when there are as many firms as
states with independent payoffs. With fewer firms than states (allowed in stage 522) spanning fails and (iii) does not
apply. -/
noncomputable section
open scoped BigOperators

namespace SpannedPortfolio
open LogPortfolio

variable {Sx J : Type*} [Fintype Sx] [Fintype J]

/-- Payoff of a portfolio. -/
def pay (R : Sx → J → ℝ) (v : J → ℝ) (s : Sx) : ℝ := ∑ j, R s j * v j

/-- (i) A portfolio costs the state-price value of its payoff. -/
theorem cost_eq {R : Sx → J → ℝ} {p : Sx → ℝ} {q : J → ℝ} (hq : ∀ j, q j = ∑ s, p s * R s j)
    (v : J → ℝ) : ∑ j, q j * v j = ∑ s, p s * pay R v s := by
  unfold pay
  simp_rw [hq, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun j _ => by ring

/-- (ii) No portfolio beats the claims optimum. -/
theorem shares_optimal {R : Sx → J → ℝ} {p π : Sx → ℝ} {q : J → ℝ} {S : ℝ}
    (hq : ∀ j, q j = ∑ s, p s * R s j) (hS : 0 < S) (hπ : ∀ s, 0 < π s) (hπ1 : ∑ s, π s = 1)
    (hp : ∀ s, 0 < p s) {v : J → ℝ} (hv : ∀ s, 0 < pay R v s) (hbud : ∑ j, q j * v j = S) :
    EU π (pay R v) ≤ EU π (opt S π p) :=
  log_optimal hS hπ hπ1 hp hv (by rw [← cost_eq hq]; exact hbud)

/-- (iii) Under spanning the claims optimum is bought with shares. -/
theorem spanned_attains {R : Sx → J → ℝ} {p π : Sx → ℝ} {q : J → ℝ} {S : ℝ}
    (hq : ∀ j, q j = ∑ s, p s * R s j) (hspan : ∀ x : Sx → ℝ, ∃ v, pay R v = x)
    (hp : ∀ s, 0 < p s) (hπ1 : ∑ s, π s = 1) :
    ∃ v, pay R v = opt S π p ∧ ∑ j, q j * v j = S := by
  obtain ⟨v, hv⟩ := hspan (opt S π p)
  refine ⟨v, hv, ?_⟩
  rw [cost_eq hq, hv]
  exact opt_budget hp hπ1

/-- (iv) Stage 528's wealth is bought with shares at state prices `P / R`. -/
theorem market_shares {Hh : Type*} [Fintype Hh] [Nonempty Hh] {Sh : Hh → ℝ} {πh : Hh → Sx → ℝ}
    (hS : ∀ h, 0 < Sh h) (hπ : ∀ h s, 0 < πh h s) (hπ1 : ∀ h, ∑ s, πh h s = 1) {Rg : Sx → ℝ}
    (hR : ∀ s, 0 < Rg s) {A : Sx → J → ℝ} {q : J → ℝ}
    (hq : ∀ j, q j = ∑ s, BeliefGrowth.P Sh πh s / Rg s * A s j)
    (hspan : ∀ x : Sx → ℝ, ∃ v, pay A v = x) (h : Hh) :
    ∃ v, pay A v = BeliefGrowth.W Rg Sh πh h ∧ ∑ j, q j * v j = Sh h := by
  have hp : ∀ s, 0 < BeliefGrowth.P Sh πh s / Rg s := fun s =>
    div_pos (BeliefGrowth.P_pos hS hπ s) (hR s)
  obtain ⟨v, hv, hb⟩ := spanned_attains (S := Sh h) hq hspan hp (hπ1 h)
  exact ⟨v, by rw [hv, market_rule hS hπ hR h], hb⟩

end SpannedPortfolio

end

#print axioms SpannedPortfolio.cost_eq
#print axioms SpannedPortfolio.shares_optimal
#print axioms SpannedPortfolio.spanned_attains
#print axioms SpannedPortfolio.market_shares
