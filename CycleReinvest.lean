import CycleIterate

/-! Stage 403: reinvestment. Cycle resources finance the next formation.

A new issue (plan `P`) is offered at date `t` to buyers whose cash is their date-`t`
cycle resources `e t i`; preferences, outside income and the new asset's output are
supplied. Proved:

(i) actual CRRA demand is monotone in cash (new; uses only the accepted KKT and
strict-score lemmas);
(ii) hence aggregate demand and the accepted formation condition are monotone in cash;
(iii) reinvestment: if the new issue could form at the cash profile `c0` and the cycle has
left every household at least as much resource (`c0 i ≤ e t i`), the new issue forms
at date `t` by voluntary actual optimisation;
(iv) applied to the repeated cycle of stage 400: whenever date-`t` resources dominate
the profile at which the plan was financeable, a new enterprise forms from them.

Not proved: that resources grow (this depends on supplied income, output and losses),
joint equilibrium of the new issue with the existing market at the same date, or
any optimal choice of which projects to finance. -/
noncomputable section
open scoped BigOperators

namespace CycleReinvest
open PrimaryCRRA VoluntaryPrimaryMarket PrimaryCRRAFormation

variable {S : Type*} [Fintype S]

/-- The same household with a different cash endowment. -/
def withCash (H : Household S) (c : ℝ) (hc : 0 < c) : Household S :=
  { H with cash := c, cash_pos := hc }

theorem demand_mono_cash (H : Household S) {c : ℝ} (hc : 0 < c) (hle : H.cash ≤ c)
    {q : ℝ} (hq : 0 < q) : demand H q ≤ demand (withCash H c hc) q := by
  set H' := withCash H c hc
  by_contra hn
  rw [not_le] at hn
  set a := demand H q
  have hK := demand_kkt H hq
  have hK' := demand_kkt H' hq
  -- `a` is feasible for the richer household.
  have hfa : Feasible H' q a := by
    refine ⟨hK.1.1, ?_⟩
    have := hK.1.2
    simp only [current, H', withCash] at this ⊢
    linarith
  -- `a > 0`, so the score of `H` at `a` is zero.
  have hapos : 0 < a := lt_of_le_of_lt (demand_nonnegative H' q) hn
  have hz : score H q a = 0 := owned_score_zero H hq hapos
  -- Richer cash lowers the current-marginal cost, so the score rises.
  have hcur : current H q a ≤ current H' q a := by
    simp only [current, H', withCash]; linarith
  have hpow : (current H' q a) ^ (-H.gamma) ≤ (current H q a) ^ (-H.gamma) :=
    Real.rpow_le_rpow_of_nonpos hK.1.2 hcur (by linarith [H.gamma_pos])
  have hsc : score H q a ≤ score H' q a := by
    have hm : marginal H' a = marginal H a := rfl
    have hg : H'.gamma = H.gamma := rfl
    unfold score
    rw [hm, hg]
    nlinarith [mul_le_mul_of_nonneg_left hpow hq.le]
  -- But above the richer household's demand the score is negative.
  have hs := score_strictAnti H' hq hK'.1 hfa hn
  linarith [hK'.2.1]

variable {I : Type*} [Fintype I]

/-- An economy whose buyers have the cash profile `c`. -/
def withCashes (E : Economy I S) (c : I → ℝ) (hc : ∀ i, 0 < c i) : Economy I S :=
  ⟨fun i => withCash (E.buyers i) (c i) (hc i), E.output, E.output_nonneg,
    fun i s => E.commonOutput i s⟩

theorem aggregate_mono_cash (E : Economy I S) (c c' : I → ℝ)
    (hc : ∀ i, 0 < c i) (hc' : ∀ i, 0 < c' i) (hle : ∀ i, c i ≤ c' i) {q : ℝ} (hq : 0 < q) :
    PrimaryCRRAFormation.aggregate (withCashes E c hc) q ≤ PrimaryCRRAFormation.aggregate (withCashes E c' hc') q := by
  unfold PrimaryCRRAFormation.aggregate
  apply Finset.sum_le_sum
  intro i _
  have h := demand_mono_cash (withCash (E.buyers i) (c i) (hc i)) (hc' i) (hle i) hq
  simpa [withCashes, withCash] using h

theorem floorPrice_pos (P : Plan) : 0 < floorPrice P :=
  div_pos P.total_pos (by unfold supply; exact_mod_cast P.cap_pos)

/-- Reinvestment: financeable at `c`, then financeable at any larger cash profile. -/
theorem reinvestment_forms (P : Plan) (E : Economy I S) (c c' : I → ℝ)
    (hc : ∀ i, 0 < c i) (hc' : ∀ i, 0 < c' i) (hle : ∀ i, c i ≤ c' i)
    (hfin : supply P ≤ PrimaryCRRAFormation.aggregate (withCashes E c hc) (floorPrice P)) :
    ∃ q a, Equilibrium P (withCashes E c' hc') q a :=
  voluntary_formation_exists P _ (le_trans hfin
    (aggregate_mono_cash E c c' hc hc' hle (floorPrice_pos P)))

/-- Applied to the repeated cycle: a date whose resources dominate a financeable profile
finances the new enterprise. -/
theorem cycle_reinvests {H J S2 : Type*} [Fintype H] [Fintype J] [Fintype S2] [Nonempty H]
    (D : ℕ → H → OwnershipCRRA.Data J S2) (N : J → ℝ) (hN : ∀ j, 0 < N j)
    (inc : ℕ → H → ℝ) (net : ℕ → J → ℝ)
    (hinc : ∀ t i, 0 < inc t i) (hnet : ∀ t j, 0 ≤ net t j)
    (e0 : H → ℝ) (a00 : H → J → ℝ) (h0 : CycleIterate.Admissible N e0 a00)
    (P : Plan) (E : Economy H S) (c : H → ℝ) (hc : ∀ i, 0 < c i)
    (hfin : supply P ≤ PrimaryCRRAFormation.aggregate (withCashes E c hc) (floorPrice P)) :
    ∃ e : ℕ → H → ℝ, ∃ a0 : ℕ → H → J → ℝ, ∃ q : ℕ → J → ℝ, ∃ cc : ℕ → H → ℝ,
      ∃ a : ℕ → H → J → ℝ,
        e 0 = e0 ∧ a0 0 = a00 ∧
        (∀ t, OwnershipPositive.IsEquilibrium (D t) (e t) (a0 t) N (q t) (cc t) (a t) ∧
          a0 (t + 1) = a t ∧ e (t + 1) = CycleIterate.next (inc t) (net t) (a t)) ∧
        ∀ t (hpos : ∀ i, 0 < e t i), (∀ i, c i ≤ e t i) →
          ∃ q' a', Equilibrium P (withCashes E (e t) hpos) q' a' := by
  obtain ⟨e, a0, q, cc, a, he0, ha0, h⟩ :=
    CycleIterate.perpetual_cycle D N hN inc net hinc hnet e0 a00 h0
  exact ⟨e, a0, q, cc, a, he0, ha0, fun t => ⟨(h t).1, (h t).2.1, (h t).2.2.1⟩,
    fun t hpos hle => reinvestment_forms P E c (e t) hc hpos hle hfin⟩


/-- Non-vacuity witness for `cycle_reinvests`: the stage-400 model (two
households, one issue of supply `2`, unit CRRA data, income `1`, net
distribution `1 / 2`, initial resources `3` and ownership `1` each)
together with a new plan of cap `2`, physical cost `1`, buffer `1`,
outside option `0`, offered to two buyers with cash `3` and unit
curvatures, income, weight and output. At the floor price `1` each
buyer's score at holding `1` is `1 - 1 / 2 = 1 / 2 > 0`, so each demand
exceeds `1` and the plan is financeable at cash profile `3`; the
headline then gives the cycle and formation at every date whose
resources dominate `3`. -/
theorem witness_cycle_reinvests :
    ∃ (P : Plan) (E : Economy (Fin 2) (Fin 2))
      (D : ℕ → Fin 2 → OwnershipCRRA.Data Unit (Fin 2)),
      P.cap = 2 ∧ P.physicalCost = 1 ∧ P.buffer = 1 ∧ P.outside = 0 ∧
      (∀ i : Fin 2, (E.buyers i).cash = 3) ∧
      ∃ e : ℕ → Fin 2 → ℝ, ∃ a0 : ℕ → Fin 2 → Unit → ℝ, ∃ q : ℕ → Unit → ℝ,
        ∃ cc : ℕ → Fin 2 → ℝ, ∃ a : ℕ → Fin 2 → Unit → ℝ,
          e 0 = (fun _ : Fin 2 => (3 : ℝ)) ∧
          a0 0 = (fun (_ : Fin 2) (_ : Unit) => (1 : ℝ)) ∧
          (∀ t : ℕ, OwnershipPositive.IsEquilibrium (D t) (e t) (a0 t)
              (fun _ : Unit => (2 : ℝ)) (q t) (cc t) (a t) ∧
            a0 (t + 1) = a t ∧
            e (t + 1) = CycleIterate.next (fun _ : Fin 2 => (1 : ℝ))
              (fun _ : Unit => (1 / 2 : ℝ)) (a t)) ∧
          ∀ t : ℕ, ∀ hpos : ∀ i : Fin 2, 0 < e t i,
            (∀ i : Fin 2, (3 : ℝ) ≤ e t i) →
              ∃ q' a', Equilibrium P (withCashes E (e t) hpos) q' a' := by
  refine ⟨⟨2, 1, 1, 0, by norm_num, by norm_num, by norm_num, by norm_num,
      by norm_num⟩,
    ⟨fun _ : Fin 2 =>
          ⟨3, 1, fun _ : Fin 2 => (1 : ℝ), fun _ : Fin 2 => (1 : ℝ),
            fun _ : Fin 2 => (1 : ℝ), fun _ : Fin 2 => (1 : ℝ), by norm_num,
            by norm_num, fun _ => by norm_num, fun _ => by norm_num,
            fun _ => by norm_num, fun _ => by norm_num⟩,
        fun _ : Fin 2 => (1 : ℝ), fun _ => by norm_num, fun _ _ => rfl⟩,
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
    rfl, rfl, rfl, rfl, fun _ => rfl, ?_⟩
  refine cycle_reinvests _ (fun _ : Unit => (2 : ℝ)) (fun _ => by norm_num)
    (fun (_ : ℕ) (_ : Fin 2) => (1 : ℝ)) (fun (_ : ℕ) (_ : Unit) => (1 / 2 : ℝ))
    (fun _ _ => by norm_num) (fun _ _ => by norm_num)
    (fun _ : Fin 2 => (3 : ℝ)) (fun (_ : Fin 2) (_ : Unit) => (1 : ℝ))
    ⟨fun _ => by norm_num, fun _ _ => by norm_num,
      fun _ => by norm_num [Fin.sum_univ_two]⟩
    _ _ (fun _ : Fin 2 => (3 : ℝ)) (fun _ => by norm_num) ?_
  have hfloor : floorPrice
      (⟨2, 1, 1, 0, by norm_num, by norm_num, by norm_num, by norm_num,
      by norm_num⟩ : Plan) = 1 := by
    norm_num [floorPrice, supply]
  rw [hfloor]
  have hdem : ∀ i : Fin 2, 1 < demand
      ((withCashes
        ⟨fun _ : Fin 2 =>
          ⟨3, 1, fun _ : Fin 2 => (1 : ℝ), fun _ : Fin 2 => (1 : ℝ),
            fun _ : Fin 2 => (1 : ℝ), fun _ : Fin 2 => (1 : ℝ), by norm_num,
            by norm_num, fun _ => by norm_num, fun _ => by norm_num,
            fun _ => by norm_num, fun _ => by norm_num⟩,
        fun _ : Fin 2 => (1 : ℝ), fun _ => by norm_num, fun _ _ => rfl⟩
        (fun _ : Fin 2 => (3 : ℝ)) (fun _ => by norm_num)).buyers i) 1 := by
    intro i
    refine positive_score_below _ (by norm_num) ⟨by norm_num, ?_⟩ ?_
    · norm_num [current, withCashes, withCash]
    · norm_num [score, marginal, future, current, withCashes, withCash,
        Fin.sum_univ_two, Real.rpow_neg_one]
  have hsupply : supply
      (⟨2, 1, 1, 0, by norm_num, by norm_num, by norm_num, by norm_num,
      by norm_num⟩ : Plan) = 2 := by
    norm_num [supply]
  rw [hsupply]
  unfold PrimaryCRRAFormation.aggregate
  rw [Fin.sum_univ_two]
  linarith [hdem 0, hdem 1]

/-- NEGATIVE for `cycle_reinvests`, dropping the named hypothesis
`hnet : ∀ t j, 0 ≤ net t j`. The same plan, economy and financeable
cash profile `3` as in the witness (the financeability hypothesis is
checked again below), the same income `1` and initial state, but net
distribution `-2` per unit: date-1 resources sum to `-2` at any date-0
equilibrium, while date-1 consumption is positive and clears against
them, so no path satisfies the conclusion, for any data `D`. -/
theorem cycle_reinvests_NEGATIVE :
    ∃ (P : Plan) (E : Economy (Fin 2) (Fin 2)),
      P.cap = 2 ∧ P.physicalCost = 1 ∧ P.buffer = 1 ∧ P.outside = 0 ∧
      (∀ i : Fin 2, (E.buyers i).cash = 3) ∧
      supply P ≤ PrimaryCRRAFormation.aggregate
        (withCashes E (fun _ : Fin 2 => (3 : ℝ)) (fun _ => by norm_num))
        (floorPrice P) ∧
      ¬ (∀ _t : ℕ, ∀ _j : Unit, 0 ≤ (-2 : ℝ)) ∧
      ∀ D : ℕ → Fin 2 → OwnershipCRRA.Data Unit (Fin 2),
        ¬ ∃ e : ℕ → Fin 2 → ℝ, ∃ a0 : ℕ → Fin 2 → Unit → ℝ, ∃ q : ℕ → Unit → ℝ,
          ∃ cc : ℕ → Fin 2 → ℝ, ∃ a : ℕ → Fin 2 → Unit → ℝ,
            e 0 = (fun _ : Fin 2 => (3 : ℝ)) ∧
            a0 0 = (fun (_ : Fin 2) (_ : Unit) => (1 : ℝ)) ∧
            (∀ t : ℕ, OwnershipPositive.IsEquilibrium (D t) (e t) (a0 t)
                (fun _ : Unit => (2 : ℝ)) (q t) (cc t) (a t) ∧
              a0 (t + 1) = a t ∧
              e (t + 1) = CycleIterate.next (fun _ : Fin 2 => (1 : ℝ))
                (fun _ : Unit => (-2 : ℝ)) (a t)) ∧
            ∀ t : ℕ, ∀ hpos : ∀ i : Fin 2, 0 < e t i,
              (∀ i : Fin 2, (3 : ℝ) ≤ e t i) →
                ∃ q' a', Equilibrium P (withCashes E (e t) hpos) q' a' := by
  refine ⟨⟨2, 1, 1, 0, by norm_num, by norm_num, by norm_num, by norm_num,
      by norm_num⟩,
    ⟨fun _ : Fin 2 =>
          ⟨3, 1, fun _ : Fin 2 => (1 : ℝ), fun _ : Fin 2 => (1 : ℝ),
            fun _ : Fin 2 => (1 : ℝ), fun _ : Fin 2 => (1 : ℝ), by norm_num,
            by norm_num, fun _ => by norm_num, fun _ => by norm_num,
            fun _ => by norm_num, fun _ => by norm_num⟩,
        fun _ : Fin 2 => (1 : ℝ), fun _ => by norm_num, fun _ _ => rfl⟩,
    rfl, rfl, rfl, rfl, fun _ => rfl, ?_, by norm_num, ?_⟩
  · have hfloor : floorPrice
        (⟨2, 1, 1, 0, by norm_num, by norm_num, by norm_num, by norm_num,
      by norm_num⟩ : Plan) = 1 := by
      norm_num [floorPrice, supply]
    rw [hfloor]
    have hdem : ∀ i : Fin 2, 1 < demand
        ((withCashes
          ⟨fun _ : Fin 2 =>
          ⟨3, 1, fun _ : Fin 2 => (1 : ℝ), fun _ : Fin 2 => (1 : ℝ),
            fun _ : Fin 2 => (1 : ℝ), fun _ : Fin 2 => (1 : ℝ), by norm_num,
            by norm_num, fun _ => by norm_num, fun _ => by norm_num,
            fun _ => by norm_num, fun _ => by norm_num⟩,
        fun _ : Fin 2 => (1 : ℝ), fun _ => by norm_num, fun _ _ => rfl⟩
          (fun _ : Fin 2 => (3 : ℝ)) (fun _ => by norm_num)).buyers i) 1 := by
      intro i
      refine positive_score_below _ (by norm_num) ⟨by norm_num, ?_⟩ ?_
      · norm_num [current, withCashes, withCash]
      · norm_num [score, marginal, future, current, withCashes, withCash,
          Fin.sum_univ_two, Real.rpow_neg_one]
    have hsupply : supply
        (⟨2, 1, 1, 0, by norm_num, by norm_num, by norm_num, by norm_num,
      by norm_num⟩ : Plan) = 2 := by
      norm_num [supply]
    rw [hsupply]
    unfold PrimaryCRRAFormation.aggregate
    rw [Fin.sum_univ_two]
    linarith [hdem 0, hdem 1]
  · rintro D ⟨e, a0, q, cc, a, -, -, ht, -⟩
    have hclear : a 0 0 () + a 0 1 () = 2 := by
      have h := (ht 0).1.ownership_clears ()
      simpa [Fin.sum_univ_two] using h
    have he1 : ∀ i : Fin 2, e 1 i = 1 - 2 * a 0 i () := by
      intro i
      have h := congrFun (ht 0).2.2 i
      have h2 : e 1 i = 1 + -(a 0 i () * 2) := by
        simpa [CycleIterate.next] using h
      linarith
    have hcons : cc 1 0 + cc 1 1 = e 1 0 + e 1 1 := by
      have h := (ht 1).1.consumption_clears
      simpa [Fin.sum_univ_two] using h
    have hp0 := (ht 1).1.consumption_positive 0
    have hp1 := (ht 1).1.consumption_positive 1
    rw [he1 0, he1 1] at hcons
    linarith
end CycleReinvest

#print axioms CycleReinvest.demand_mono_cash
#print axioms CycleReinvest.aggregate_mono_cash
#print axioms CycleReinvest.floorPrice_pos
#print axioms CycleReinvest.reinvestment_forms
#print axioms CycleReinvest.cycle_reinvests
#print axioms CycleReinvest.witness_cycle_reinvests
#print axioms CycleReinvest.cycle_reinvests_NEGATIVE
