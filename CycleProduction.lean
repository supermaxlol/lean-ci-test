import CycleIterate

/-! Stage 407 (draft): production as a choice that responds to price, inside the cycle.

At each date the enterprise chooses capacity `k` from a finite nonempty menu to maximise
`q * k − cost k` at the date's unit price `q` (taken as given: price-taking,
sequential, not a simultaneous fixed point). Proved:

(i) an optimal capacity exists at every price;
(ii) law of supply: if `q < q'`, every optimum at `q` is at most every optimum at `q'`;
(iii) the optimal profit is nonnegative when the menu contains zero at zero cost
     (shutdown is always available);
(iv) inside the repeated cycle: given any price sequence, a capacity choice at every date
     is optimal, and the per-unit output it implies (`k · y / N` for unit yield `y ≥ 0`)
     is a nonnegative net distribution, so the stage-400 cycle runs with production
     chosen at every date.

Not proved: that the price used for the choice equals the market price of the same date
(joint equilibrium), costs that depend on the ownership structure, investment lags. -/
noncomputable section
open scoped BigOperators

namespace CycleProduction

structure Menu where
  caps : Finset ℕ
  nonempty : caps.Nonempty
  cost : ℕ → ℝ

def profit (M : Menu) (q : ℝ) (k : ℕ) : ℝ := q * k - M.cost k

def Optimal (M : Menu) (q : ℝ) (k : ℕ) : Prop :=
  k ∈ M.caps ∧ ∀ k' ∈ M.caps, profit M q k' ≤ profit M q k

theorem optimal_exists (M : Menu) (q : ℝ) : ∃ k, Optimal M q k := by
  obtain ⟨k, hk, hmax⟩ := Finset.exists_max_image M.caps (profit M q) M.nonempty
  exact ⟨k, hk, hmax⟩

/-- Law of supply (monotone comparative statics). -/
theorem law_of_supply (M : Menu) {q q' : ℝ} (hlt : q < q') {k k' : ℕ}
    (hk : Optimal M q k) (hk' : Optimal M q' k') : k ≤ k' := by
  have h1 := hk.2 k' hk'.1
  have h2 := hk'.2 k hk.1
  unfold profit at h1 h2
  have : (q' - q) * ((k' : ℝ) - k) ≥ 0 := by nlinarith
  have hk_le : (k : ℝ) ≤ k' := by
    by_contra hc
    rw [not_le] at hc
    have : (q' - q) * ((k' : ℝ) - k) < 0 := mul_neg_of_pos_of_neg (by linarith) (by linarith)
    linarith
  exact_mod_cast hk_le

theorem optimal_profit_nonneg (M : Menu) (h0 : 0 ∈ M.caps) (hc0 : M.cost 0 = 0)
    {q : ℝ} {k : ℕ} (hk : Optimal M q k) : 0 ≤ profit M q k := by
  have := hk.2 0 h0
  simpa [profit, hc0] using this

/-- An optimal choice, selected classically. -/
def choose (M : Menu) (q : ℝ) : ℕ := (optimal_exists M q).choose

theorem choose_spec (M : Menu) (q : ℝ) : Optimal M q (choose M q) :=
  (optimal_exists M q).choose_spec

/-- Per-unit distribution from the chosen capacity. -/
def produced (M : Menu) (q y N : ℝ) : ℝ := (choose M q : ℝ) * y / N

theorem produced_nonneg (M : Menu) (q : ℝ) {y N : ℝ} (hy : 0 ≤ y) (hN : 0 < N) :
    0 ≤ produced M q y N := by
  unfold produced
  exact div_nonneg (mul_nonneg (Nat.cast_nonneg _) hy) hN.le

/-- The repeated cycle with an optimal production choice at every date. -/
theorem production_cycle {H J S : Type*} [Fintype H] [Fintype J] [Fintype S] [Nonempty H]
    (D : ℕ → H → OwnershipCRRA.Data J S) (N : J → ℝ) (hN : ∀ j, 0 < N j)
    (inc : ℕ → H → ℝ) (hinc : ∀ t i, 0 < inc t i)
    (M : J → Menu) (price yield : ℕ → J → ℝ) (hy : ∀ t j, 0 ≤ yield t j)
    (e0 : H → ℝ) (a00 : H → J → ℝ) (h0 : CycleIterate.Admissible N e0 a00) :
    ∃ e : ℕ → H → ℝ, ∃ a0 : ℕ → H → J → ℝ, ∃ q : ℕ → J → ℝ, ∃ c : ℕ → H → ℝ,
      ∃ a : ℕ → H → J → ℝ, ∃ k : ℕ → J → ℕ,
        e 0 = e0 ∧ a0 0 = a00 ∧
        ∀ t, (∀ j, Optimal (M j) (price t j) (k t j)) ∧
          OwnershipPositive.IsEquilibrium (D t) (e t) (a0 t) N (q t) (c t) (a t) ∧
          a0 (t + 1) = a t ∧
          e (t + 1) = CycleIterate.next (inc t)
            (fun j => (k t j : ℝ) * yield t j / N j) (a t) := by
  obtain ⟨e, a0, q, c, a, he0, ha0, h⟩ :=
    CycleIterate.perpetual_cycle D N hN inc
      (fun t j => produced (M j) (price t j) (yield t j) (N j)) hinc
      (fun t j => produced_nonneg (M j) _ (hy t j) (hN j)) e0 a00 h0
  exact ⟨e, a0, q, c, a, fun t j => choose (M j) (price t j), he0, ha0,
    fun t => ⟨fun j => choose_spec (M j) (price t j), (h t).1, (h t).2.1, (h t).2.2.1⟩⟩

end CycleProduction

#print axioms CycleProduction.optimal_exists
#print axioms CycleProduction.law_of_supply
#print axioms CycleProduction.optimal_profit_nonneg
#print axioms CycleProduction.produced_nonneg
#print axioms CycleProduction.production_cycle
