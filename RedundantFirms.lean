import StatePrices

/-! Stage 555 (draft): state prices with more firms than states.

Stage 551 needs exactly as many firms as states. Here there are any number of firms `J`, of which some `b s`
(one per state) have linearly independent payoffs. Every other firm's payoff is then a combination of theirs.

(i) `replicates`: each firm's payoff is replicated by the basis firms with weights `c = Rb⁻¹ R_j`.
(ii) `prices_all`: under the law of one price (a firm costs what its replicating portfolio costs), every firm's
     price is `∑ s, p s R s j` with `p` the basis state prices.
(iii) `state_prices_all`: if moreover the basis firms admit no arbitrage, every `p s > 0` (stage 551 (iii)).

Status: PROVED under the law of one price and no arbitrage among the basis firms, both taken as hypotheses here; the law
of one price follows from no arbitrage when leftover cash has value, which stage 559 (`LawOnePrice`) shows from a household optimum. With fewer
independent payoffs than states (incomplete markets), state prices are not unique and this argument does not apply. -/
noncomputable section
open scoped BigOperators
open Matrix

namespace RedundantFirms
open SpannedPortfolio StatePrices

variable {Sx J : Type*} [Fintype Sx] [DecidableEq Sx] [Fintype J]

/-- Payoffs of the basis firms. -/
def Rb (R : Sx → J → ℝ) (b : Sx → J) : Matrix Sx Sx ℝ := fun s s' => R s (b s')

/-- Replicating weights for firm `j`. -/
def weights (R : Sx → J → ℝ) (b : Sx → J) (j : J) : Sx → ℝ := (Rb R b)⁻¹ *ᵥ fun s => R s j

omit [Fintype J] in
/-- (i) Basis firms replicate every firm. -/
theorem replicates {R : Sx → J → ℝ} {b : Sx → J} (hR : IsUnit (Rb R b).det) (j : J) (s : Sx) :
    R s j = ∑ s', R s (b s') * weights R b j s' := by
  have h : Rb R b *ᵥ weights R b j = fun s => R s j := by
    unfold weights; rw [mulVec_mulVec, mul_nonsing_inv _ hR, one_mulVec]
  have := congrFun h s
  rw [← this]
  simp [mulVec, dotProduct, Rb]

omit [Fintype J] in
/-- (ii) Under the law of one price, every firm is priced by the basis state prices. -/
theorem prices_all {R : Sx → J → ℝ} {b : Sx → J} (hR : IsUnit (Rb R b).det) {q : J → ℝ}
    (hlop : ∀ j (c : Sx → ℝ), (∀ s, R s j = ∑ s', R s (b s') * c s') → q j = ∑ s', q (b s') * c s')
    (j : J) : q j = ∑ s, sp (Rb R b) (q ∘ b) s * R s j := by
  rw [hlop j _ (replicates hR j)]
  have e1 : ∑ s', q (b s') * weights R b j s' = (q ∘ b) ⬝ᵥ weights R b j := rfl
  rw [e1, weights, dotProduct_mulVec]
  simp [sp, dotProduct, mul_comm]

omit [Fintype J] in
/-- (iii) With no arbitrage among the basis firms, the state prices are positive. -/
theorem state_prices_all {R : Sx → J → ℝ} {b : Sx → J} (hR : IsUnit (Rb R b).det) {q : J → ℝ}
    (hlop : ∀ j (c : Sx → ℝ), (∀ s, R s j = ∑ s', R s (b s') * c s') → q j = ∑ s', q (b s') * c s')
    (hna : NoArb (Rb R b) (q ∘ b)) :
    ∃ p : Sx → ℝ, (∀ s, 0 < p s) ∧ ∀ j, q j = ∑ s, p s * R s j :=
  ⟨sp (Rb R b) (q ∘ b), prices_pos hR hna, prices_all hR hlop⟩

end RedundantFirms

end

#print axioms RedundantFirms.replicates
#print axioms RedundantFirms.prices_all
#print axioms RedundantFirms.state_prices_all
