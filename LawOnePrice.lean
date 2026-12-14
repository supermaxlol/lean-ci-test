import RedundantFirms

/-! Stage 559 (draft): the law of one price from a household optimum.

Stage 555 assumes the law of one price. Here a household values final payoffs and leftover cash, more of either being
strictly better, and chooses firm shares within its budget. If it is at an optimum at prices `q`:

(i) `zero_cost`: every portfolio with zero payoff in every state costs zero.
(ii) `lop`: a firm costs exactly what its replicating portfolio of basis firms costs (the hypothesis of stage 555).
(iii) `no_arb`: there is no arbitrage (stage 551's `NoArb`).
(iv) `prices_from_optimum`: so with one independent basis firm per state, positive state prices price every firm.

Status: PROVED. Leftover cash is held at no interest. The household is a price-taker with a budget `W`. -/
noncomputable section
open scoped BigOperators
open Matrix

namespace LawOnePrice
open SpannedPortfolio StatePrices RedundantFirms

variable {Sx J : Type*} [Fintype Sx] [DecidableEq Sx] [Fintype J] [DecidableEq J]

/-- Cost of a portfolio. -/
def cost (q v : J → ℝ) : ℝ := ∑ j, q j * v j

/-- At an optimum: preferences strictly increasing in payoffs and cash. -/
structure Opt (R : Sx → J → ℝ) (q : J → ℝ) (W : ℝ) (v₀ : J → ℝ) (U : (Sx → ℝ) → ℝ → ℝ) : Prop where
  budget : cost q v₀ ≤ W
  mono : ∀ x y : Sx → ℝ, ∀ m m' : ℝ, (∀ s, x s ≤ y s) → m ≤ m' → ((∃ s, x s < y s) ∨ m < m') →
    U x m < U y m'
  best : ∀ v, cost q v ≤ W → U (pay R v) (W - cost q v) ≤ U (pay R v₀) (W - cost q v₀)

omit [Fintype Sx] [DecidableEq Sx] [DecidableEq J] in
theorem pay_add (R : Sx → J → ℝ) (v w : J → ℝ) (s : Sx) : pay R (v + w) s = pay R v s + pay R w s := by
  simp [pay, mul_add, Finset.sum_add_distrib]

omit [Fintype Sx] [DecidableEq Sx] [DecidableEq J] in
theorem pay_sub (R : Sx → J → ℝ) (v w : J → ℝ) (s : Sx) : pay R (v - w) s = pay R v s - pay R w s := by
  simp [pay, mul_sub, Finset.sum_sub_distrib]

omit [DecidableEq J] in
theorem cost_add (q v w : J → ℝ) : cost q (v + w) = cost q v + cost q w := by
  simp [cost, mul_add, Finset.sum_add_distrib]

omit [DecidableEq J] in
theorem cost_sub (q v w : J → ℝ) : cost q (v - w) = cost q v - cost q w := by
  simp [cost, mul_sub, Finset.sum_sub_distrib]

variable {R : Sx → J → ℝ} {q : J → ℝ} {W : ℝ} {v₀ : J → ℝ} {U : (Sx → ℝ) → ℝ → ℝ}

omit [Fintype Sx] [DecidableEq Sx] [DecidableEq J] in
/-- (i) Zero payoff, zero cost. -/
theorem zero_cost (o : Opt R q W v₀ U) {v : J → ℝ} (hv : ∀ s, pay R v s = 0) : cost q v = 0 := by
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hb : cost q (v₀ + v) ≤ W := by rw [cost_add]; linarith [o.budget]
    have := o.mono (pay R v₀) (pay R (v₀ + v)) (W - cost q v₀) (W - cost q (v₀ + v))
      (fun s => by rw [pay_add, hv]; simp) (by rw [cost_add]; linarith) (Or.inr (by rw [cost_add]; linarith))
    exact absurd (o.best _ hb) (not_le.2 this)
  · have hb : cost q (v₀ - v) ≤ W := by rw [cost_sub]; linarith [o.budget]
    have := o.mono (pay R v₀) (pay R (v₀ - v)) (W - cost q v₀) (W - cost q (v₀ - v))
      (fun s => by rw [pay_sub, hv]; simp) (by rw [cost_sub]; linarith) (Or.inr (by rw [cost_sub]; linarith))
    exact absurd (o.best _ hb) (not_le.2 this)

/-- Long firm `j`, short its replicating portfolio. -/
def hedge (b : Sx → J) (j : J) (c : Sx → ℝ) : J → ℝ :=
  fun j' => (if j' = j then 1 else 0) - ∑ s', if j' = b s' then c s' else 0

omit [DecidableEq Sx] in
theorem hedge_pay (b : Sx → J) (j : J) (c : Sx → ℝ) (s : Sx) :
    pay R (hedge b j c) s = R s j - ∑ s', R s (b s') * c s' := by
  simp only [pay, hedge, mul_sub, Finset.sum_sub_distrib, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true, Finset.mul_sum]
  rw [Finset.sum_comm]
  simp [Finset.sum_ite_eq']

omit [DecidableEq Sx] in
theorem hedge_cost (b : Sx → J) (j : J) (c : Sx → ℝ) :
    cost q (hedge b j c) = q j - ∑ s', q (b s') * c s' := by
  simp only [cost, hedge, mul_sub, Finset.sum_sub_distrib, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true, Finset.mul_sum]
  rw [Finset.sum_comm]
  simp [Finset.sum_ite_eq']

omit [DecidableEq Sx] in
/-- (ii) The law of one price. -/
theorem lop (o : Opt R q W v₀ U) (b : Sx → J) (j : J) (c : Sx → ℝ)
    (hc : ∀ s, R s j = ∑ s', R s (b s') * c s') : q j = ∑ s', q (b s') * c s' := by
  have := zero_cost o (v := hedge b j c) fun s => by rw [hedge_pay, hc, sub_self]
  rw [hedge_cost] at this
  linarith

omit [Fintype Sx] [DecidableEq Sx] [DecidableEq J] in
/-- (iii) No arbitrage. -/
theorem no_arb (o : Opt R q W v₀ U) {v : J → ℝ} (hnn : ∀ s, 0 ≤ pay R v s)
    (hpos : ∃ s, 0 < pay R v s) : 0 < cost q v := by
  by_contra hc
  push Not at hc
  obtain ⟨s, hs⟩ := hpos
  have hb : cost q (v₀ + v) ≤ W := by rw [cost_add]; linarith [o.budget]
  have := o.mono (pay R v₀) (pay R (v₀ + v)) (W - cost q v₀) (W - cost q (v₀ + v))
    (fun t => by rw [pay_add]; linarith [hnn t]) (by rw [cost_add]; linarith)
    (Or.inl ⟨s, by rw [pay_add]; linarith⟩)
  exact absurd (o.best _ hb) (not_le.2 this)

/-- (iv) State prices from an optimum, any number of firms. -/
theorem prices_from_optimum (o : Opt R q W v₀ U) {b : Sx → J} (hR : IsUnit (Rb R b).det) :
    ∃ p : Sx → ℝ, (∀ s, 0 < p s) ∧ ∀ j, q j = ∑ s, p s * R s j := by
  refine state_prices_all hR (fun j c hc => lop o b j c hc) ?_
  intro v hnn hpos
  -- a basis portfolio `v` is the firm portfolio placing `v s` on firm `b s`
  let V : J → ℝ := fun j' => ∑ s', if j' = b s' then v s' else 0
  have hpay : ∀ s, pay (Rb R b) v s = pay R V s := fun s => by
    simp only [pay, Rb, V, Finset.mul_sum, mul_ite, mul_zero]
    rw [Finset.sum_comm]; simp [Finset.sum_ite_eq']
  have hcost : ∑ j, (q ∘ b) j * v j = cost q V := by
    simp only [cost, V, Finset.mul_sum, mul_ite, mul_zero, Function.comp]
    rw [Finset.sum_comm]; simp [Finset.sum_ite_eq']
  rw [hcost]
  exact no_arb o (fun s => hpay s ▸ hnn s) (let ⟨s, hs⟩ := hpos; ⟨s, hpay s ▸ hs⟩)

end LawOnePrice

end

#print axioms LawOnePrice.zero_cost
#print axioms LawOnePrice.lop
#print axioms LawOnePrice.no_arb
#print axioms LawOnePrice.prices_from_optimum
