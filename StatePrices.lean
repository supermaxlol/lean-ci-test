import SpannedPortfolio

/-! Stage 551 (draft): where stage 544's state prices come from.

Stage 544 assumes firm-share prices of the form `q j = ∑ s, p s * R s j` with `p > 0`. Here, with as many firms as
states and linearly independent payoffs (`R` invertible), this form is derived.

(i) `arrow_pay`: for each state `s` there is a portfolio of firm shares paying one in `s` and nothing elsewhere.
(ii) `prices_rep`: `p := q R⁻¹` (the cost of these portfolios) satisfies `q j = ∑ s, p s R s j`, for any prices `q`.
(iii) `prices_pos`: if no portfolio with a nonnegative, somewhere positive payoff is free or better (no arbitrage),
      every `p s` is positive.
(iv) `optimum_no_arb`: if some household with strictly increasing preferences is at an optimum at prices `q` (as in
     any equilibrium of stage 522), there is no arbitrage.
(v) `state_prices`: so at such prices, positive state prices exist and stage 544 applies.

Status: PROVED when payoffs span the states with exactly as many firms as states. With fewer firms than states
(incomplete markets) this fails in general; with more firms, stage 555 (`RedundantFirms`) prices the redundant firms
by replication. The link to stage 522's structures is by hypothesis (an optimum at prices `q`). -/
noncomputable section
open scoped BigOperators
open Matrix

namespace StatePrices
open SpannedPortfolio

variable {Sx : Type*} [Fintype Sx] [DecidableEq Sx]

/-- Portfolio paying one in state `s`. -/
def arrow (R : Matrix Sx Sx ℝ) (s : Sx) : Sx → ℝ := R⁻¹ *ᵥ Pi.single s 1

/-- State prices implied by share prices. -/
def sp (R : Matrix Sx Sx ℝ) (q : Sx → ℝ) : Sx → ℝ := q ᵥ* R⁻¹

omit [DecidableEq Sx] in
theorem pay_eq (R : Matrix Sx Sx ℝ) (v : Sx → ℝ) : pay R v = R *ᵥ v := by
  ext s; simp [pay, mulVec, dotProduct]

/-- (i) The state-`s` portfolio pays one in `s` only. -/
theorem arrow_pay {R : Matrix Sx Sx ℝ} (hR : IsUnit R.det) (s : Sx) :
    pay R (arrow R s) = Pi.single s 1 := by
  rw [pay_eq, arrow, mulVec_mulVec, mul_nonsing_inv _ hR, one_mulVec]

/-- Its cost is the state price. -/
theorem arrow_cost (R : Matrix Sx Sx ℝ) (q : Sx → ℝ) (s : Sx) :
    ∑ j, q j * arrow R s j = sp R q s := by
  have : ∑ j, q j * arrow R s j = q ⬝ᵥ arrow R s := rfl
  rw [this, arrow, dotProduct_mulVec, dotProduct_single, mul_one]
  rfl

/-- (ii) Share prices are state prices times payoffs. -/
theorem prices_rep {R : Matrix Sx Sx ℝ} (hR : IsUnit R.det) (q : Sx → ℝ) (j : Sx) :
    q j = ∑ s, sp R q s * R s j := by
  have h : sp R q ᵥ* R = q := by
    unfold sp; rw [vecMul_vecMul, nonsing_inv_mul _ hR, vecMul_one]
  conv_lhs => rw [← h]
  simp [vecMul, dotProduct]

/-- No arbitrage: a nonnegative, somewhere positive payoff has positive cost. -/
def NoArb (R : Matrix Sx Sx ℝ) (q : Sx → ℝ) : Prop :=
  ∀ v : Sx → ℝ, (∀ s, 0 ≤ pay R v s) → (∃ s, 0 < pay R v s) → 0 < ∑ j, q j * v j

/-- (iii) No arbitrage makes state prices positive. -/
theorem prices_pos {R : Matrix Sx Sx ℝ} (hR : IsUnit R.det) {q : Sx → ℝ} (hna : NoArb R q)
    (s : Sx) : 0 < sp R q s := by
  rw [← arrow_cost]
  refine hna _ (fun s' => ?_) ⟨s, ?_⟩
  · rw [arrow_pay hR]
    by_cases h : s' = s
    · subst h; simp
    · simp [h]
  · rw [arrow_pay hR]; simp

omit [DecidableEq Sx] in
/-- (iv) A household optimum with strictly increasing preferences rules out arbitrage. -/
theorem optimum_no_arb {R : Matrix Sx Sx ℝ} {q : Sx → ℝ} {U : (Sx → ℝ) → ℝ}
    (hU : ∀ x y : Sx → ℝ, (∀ s, x s ≤ y s) → (∃ s, x s < y s) → U x < U y)
    {W : ℝ} {v₀ : Sx → ℝ} (hv₀ : ∑ j, q j * v₀ j ≤ W)
    (hopt : ∀ v, ∑ j, q j * v j ≤ W → U (pay R v) ≤ U (pay R v₀)) : NoArb R q := by
  intro v hnn ⟨s, hs⟩
  by_contra hc
  push Not at hc
  have hlin : ∀ t, pay R (v₀ + v) t = pay R v₀ t + pay R v t := fun t => by
    simp [pay, mul_add, Finset.sum_add_distrib]
  have hcost : ∑ j, q j * (v₀ + v) j ≤ W := by
    simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]; linarith
  have hlt : U (pay R v₀) < U (pay R (v₀ + v)) :=
    hU _ _ (fun t => by rw [hlin]; linarith [hnn t]) ⟨s, by rw [hlin]; linarith⟩
  exact absurd (hopt _ hcost) (not_le.2 hlt)

/-- (v) At an optimum, positive state prices exist and price every firm. -/
theorem state_prices {R : Matrix Sx Sx ℝ} (hR : IsUnit R.det) {q : Sx → ℝ} {U : (Sx → ℝ) → ℝ}
    (hU : ∀ x y : Sx → ℝ, (∀ s, x s ≤ y s) → (∃ s, x s < y s) → U x < U y)
    {W : ℝ} {v₀ : Sx → ℝ} (hv₀ : ∑ j, q j * v₀ j ≤ W)
    (hopt : ∀ v, ∑ j, q j * v j ≤ W → U (pay R v) ≤ U (pay R v₀)) :
    ∃ p : Sx → ℝ, (∀ s, 0 < p s) ∧ ∀ j, q j = ∑ s, p s * R s j :=
  ⟨sp R q, prices_pos hR (optimum_no_arb hU hv₀ hopt), prices_rep hR q⟩

end StatePrices

end

#print axioms StatePrices.arrow_pay
#print axioms StatePrices.prices_rep
#print axioms StatePrices.prices_pos
#print axioms StatePrices.optimum_no_arb
#print axioms StatePrices.state_prices
