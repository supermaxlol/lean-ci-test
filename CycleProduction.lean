import CycleIterate

/-! Stage 407: production as a choice that responds to price, inside the cycle.
Status: PROVED. Capacity is optimal at the supplied price sequence. That price is not shown to equal the cycle equilibrium price. Price taking and sequential. No investment lags.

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


/-- Non-vacuity witness for `production_cycle`: two households, one
enterprise of supply `2`, unit CRRA data, income `1`, initial resources
`3` and ownership `1` each, and a capacity menu `{0, 1}` where capacity
`1` costs `1 / 2`, at price `1` and yield `2` per unit of capacity at
every date. The headline gives an optimal capacity choice at every
date inside the cycle. -/
theorem witness_production_cycle :
    ∃ (M : Menu) (D : ℕ → Fin 2 → OwnershipCRRA.Data Unit (Fin 2)),
      (∀ k : ℕ, M.cost k = if k = 1 then (1 / 2 : ℝ) else 0) ∧
      0 ∈ M.caps ∧ 1 ∈ M.caps ∧
      ∃ e : ℕ → Fin 2 → ℝ, ∃ a0 : ℕ → Fin 2 → Unit → ℝ, ∃ q : ℕ → Unit → ℝ,
        ∃ c : ℕ → Fin 2 → ℝ, ∃ a : ℕ → Fin 2 → Unit → ℝ, ∃ k : ℕ → Unit → ℕ,
          e 0 = (fun _ : Fin 2 => (3 : ℝ)) ∧
          a0 0 = (fun (_ : Fin 2) (_ : Unit) => (1 : ℝ)) ∧
          ∀ t : ℕ, (∀ j : Unit, Optimal M 1 (k t j)) ∧
            OwnershipPositive.IsEquilibrium (D t) (e t) (a0 t)
              (fun _ : Unit => (2 : ℝ)) (q t) (c t) (a t) ∧
            a0 (t + 1) = a t ∧
            e (t + 1) = CycleIterate.next (fun _ : Fin 2 => (1 : ℝ))
              (fun j : Unit => (k t j : ℝ) * 2 / 2) (a t) := by
  refine ⟨⟨{0, 1}, ⟨0, by simp⟩, fun k : ℕ => if k = 1 then (1 / 2 : ℝ) else 0⟩,
    fun (_ : ℕ) (_ : Fin 2) =>
      ⟨1, 1, fun _ : Fin 2 => (1 : ℝ), fun _ : Fin 2 => (1 : ℝ),
        fun _ : Fin 2 => (1 : ℝ), fun (_ : Fin 2) (_ : Unit) => (1 : ℝ),
        by norm_num, by norm_num, fun _ => by norm_num, fun _ => by norm_num,
        fun _ => by norm_num, fun _ _ => by norm_num, by
          intro a b h
          funext j
          cases j
          have h0 := congrFun h 0
          simpa using h0⟩,
    fun _ => rfl, by simp, by simp, ?_⟩
  exact production_cycle _ (fun _ : Unit => (2 : ℝ)) (fun _ => by norm_num)
    (fun (_ : ℕ) (_ : Fin 2) => (1 : ℝ)) (fun _ _ => by norm_num)
    (fun _ : Unit => (⟨{0, 1}, ⟨0, by simp⟩,
      fun k : ℕ => if k = 1 then (1 / 2 : ℝ) else 0⟩ : Menu))
    (fun (_ : ℕ) (_ : Unit) => (1 : ℝ)) (fun (_ : ℕ) (_ : Unit) => (2 : ℝ))
    (fun _ _ => by norm_num)
    (fun _ : Fin 2 => (3 : ℝ)) (fun (_ : Fin 2) (_ : Unit) => (1 : ℝ))
    ⟨fun _ => by norm_num, fun _ _ => by norm_num,
      fun _ => by norm_num [Fin.sum_univ_two]⟩

/-- NEGATIVE for `production_cycle`, dropping the named hypothesis
`hy : ∀ t j, 0 ≤ yield t j`. The same menu, price and model with yield
`-100`: at price `1` capacity `1` is the unique optimum (profit
`1 - 1 / 2 = 1 / 2 > 0`), so the per-unit distribution is
`1 * (-100) / 2 = -50`, date-1 resources sum to `2 - 50 * 2 = -98`,
and date-1 consumption cannot clear against them. No path satisfies
the conclusion, for any data `D`. -/
theorem production_cycle_NEGATIVE :
    ∃ M : Menu,
      (∀ k : ℕ, M.cost k = if k = 1 then (1 / 2 : ℝ) else 0) ∧
      0 ∈ M.caps ∧ 1 ∈ M.caps ∧
      ¬ (∀ _t : ℕ, ∀ _j : Unit, 0 ≤ (-100 : ℝ)) ∧
      ∀ D : ℕ → Fin 2 → OwnershipCRRA.Data Unit (Fin 2),
        ¬ ∃ e : ℕ → Fin 2 → ℝ, ∃ a0 : ℕ → Fin 2 → Unit → ℝ, ∃ q : ℕ → Unit → ℝ,
          ∃ c : ℕ → Fin 2 → ℝ, ∃ a : ℕ → Fin 2 → Unit → ℝ, ∃ k : ℕ → Unit → ℕ,
            e 0 = (fun _ : Fin 2 => (3 : ℝ)) ∧
            a0 0 = (fun (_ : Fin 2) (_ : Unit) => (1 : ℝ)) ∧
            ∀ t : ℕ, (∀ j : Unit, Optimal M 1 (k t j)) ∧
              OwnershipPositive.IsEquilibrium (D t) (e t) (a0 t)
                (fun _ : Unit => (2 : ℝ)) (q t) (c t) (a t) ∧
              a0 (t + 1) = a t ∧
              e (t + 1) = CycleIterate.next (fun _ : Fin 2 => (1 : ℝ))
                (fun j : Unit => (k t j : ℝ) * (-100) / 2) (a t) := by
  refine ⟨⟨{0, 1}, ⟨0, by simp⟩, fun k : ℕ => if k = 1 then (1 / 2 : ℝ) else 0⟩,
    fun _ => rfl, by simp, by simp, by norm_num, ?_⟩
  rintro D ⟨e, a0, q, c, a, k, -, -, ht⟩
  have hk : k 0 () = 1 := by
    have hopt := (ht 0).1 ()
    have hmem : k 0 () = 0 ∨ k 0 () = 1 := by
      have h := hopt.1
      simpa using h
    rcases hmem with h0 | h1
    · have hle := hopt.2 1 (by simp)
      rw [h0] at hle
      norm_num [profit] at hle
    · exact h1
  have hclear : a 0 0 () + a 0 1 () = 2 := by
    have h := (ht 0).2.1.ownership_clears ()
    simpa [Fin.sum_univ_two] using h
  have he1 : ∀ i : Fin 2, e 1 i = 1 - 50 * a 0 i () := by
    intro i
    have h := congrFun (ht 0).2.2.2 i
    have h2 : e 1 i = 1 + a 0 i () * (-100 / 2) := by
      simpa [CycleIterate.next, hk] using h
    linarith
  have hcons : c 1 0 + c 1 1 = e 1 0 + e 1 1 := by
    have h := (ht 1).2.1.consumption_clears
    simpa [Fin.sum_univ_two] using h
  have hp0 := (ht 1).2.1.consumption_positive 0
  have hp1 := (ht 1).2.1.consumption_positive 1
  rw [he1 0, he1 1] at hcons
  linarith
end CycleProduction

#print axioms CycleProduction.optimal_exists
#print axioms CycleProduction.law_of_supply
#print axioms CycleProduction.optimal_profit_nonneg
#print axioms CycleProduction.produced_nonneg
#print axioms CycleProduction.production_cycle
#print axioms CycleProduction.witness_production_cycle
#print axioms CycleProduction.production_cycle_NEGATIVE
