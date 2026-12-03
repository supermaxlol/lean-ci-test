import CycleIterate

/-! Stage 403 (draft): reinvestment. Cycle resources finance the next formation.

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

end CycleReinvest

#print axioms CycleReinvest.demand_mono_cash
#print axioms CycleReinvest.aggregate_mono_cash
#print axioms CycleReinvest.floorPrice_pos
#print axioms CycleReinvest.reinvestment_forms
#print axioms CycleReinvest.cycle_reinvests
