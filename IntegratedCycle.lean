import CRRALotsExecution
import CycleResolution

/-! Stage 404: the integrated productive-ownership cycle.
Status: PARTIAL. Formation equilibrium, whole lots, consent and settlement evidence, cash safe flows, incomes and losses are supplied. Formation optimality and evidence are not derived. Later markets are sequential.

One theorem composes accepted and new stages, each output state being the next input:

1. voluntary formation by actual CRRA optima (`PrimaryCRRAFormation`, accepted);
2. escrow execution to release, with units equal to optimal holdings, the operating
   account holding exactly the reserve `B`, and dated cash safety for every supplied
   operating-flow path (`CRRALotsExecution.actual_formation_lifecycle`, accepted);
3. a realised state and operating loss `L`, absorbed by the ledger reserve first, the rest
   by owners under limited liability, with any excess written off (stages 399, 402);
4. period-1 holdings become date-0 ownership of the next market, and the ownership cycle
   then runs at every later date with the loss order of stage 401 under limited
   liability (stages 400–402).

External facts are explicit hypotheses, never proved by the software: buyer consent and
settlement (`consent`, `settled`, `hevidence`), the operating-flow paths (`flows`), whole
lots (`hn`), and every date's income, output, loss and pool resources.

Not proved: production as a choice (output is supplied), joint simultaneous
equilibrium of formation with the later market, that the evidence predicates are true
in the world, legal or Shariah validity. -/
noncomputable section
open scoped BigOperators

namespace IntegratedCycle
open PrimaryCRRA VoluntaryPrimaryMarket PrimaryCRRAFormation CycleHandoff

variable {I S : Type*} [Fintype I] [Fintype S]

/-- Loss left to owners after the reserve, under limited liability (capped at gross output). -/
def firstLoss (P : Plan) (E : Economy I S) (s : S) (L : ℝ) : ℝ :=
  min (max (L - P.buffer) 0) (supply P * E.output s)

/-- Written off at the first date. -/
def firstWriteOff (P : Plan) (E : Economy I S) (s : S) (L : ℝ) : ℝ :=
  max (max (L - P.buffer) 0 - supply P * E.output s) 0

/-- Date-0 resources of the ongoing market under limited liability. -/
def firstResources (P : Plan) (E : Economy I S) (a : I → ℝ) (s : S) (L : ℝ) (i : I) : ℝ :=
  (E.buyers i).income s + a i * (E.output s - firstLoss P E s L / supply P)

omit [Fintype I] [Fintype S] in
theorem first_accounting (P : Plan) (E : Economy I S) (s : S) (L : ℝ) :
    min L P.buffer + firstLoss P E s L + firstWriteOff P E s L = L := by
  unfold firstLoss firstWriteOff
  simp only [min_def, max_def]
  split_ifs <;> linarith

theorem firstResources_pos (P : Plan) (E : Economy I S) {q : ℝ} {a : I → ℝ}
    (he : Equilibrium P E q a) (s : S) (L : ℝ) (i : I) :
    0 < firstResources P E a s L i := by
  unfold firstResources
  have ha : 0 ≤ a i := (he.feasible i).1
  have hu : firstLoss P E s L / supply P ≤ E.output s := by
    rw [div_le_iff₀ (CycleHandoff.supply_pos P)]
    unfold firstLoss
    rw [mul_comm (E.output s)]
    exact min_le_right _ _
  nlinarith [mul_nonneg ha (sub_nonneg.mpr hu), (E.buyers i).income_pos s]

variable [Nonempty I] [DecidableEq I]

/-- The integrated productive-ownership cycle. -/
theorem integrated_cycle {T : Type*} {S2 : Type*} [Fintype S2]
    (P : Plan) (E : Economy I S) (q : ℝ) (a : I → ℝ) (he : Equilibrium P E q a)
    (n : I → ℕ) (hn : ∀ i, a i = (n i : ℝ))
    (consent settled : CRRALotsExecution.Actors I → ℕ → ℕ → Prop)
    (hevidence : ∀ i, 0 < n i →
      consent (.inl i) (n i)
        (ManyBuyerEscrow.receiptId (Sum.inl i : CRRALotsExecution.Actors I)) ∧
      settled (.inl i) (n i)
        (ManyBuyerEscrow.receiptId (Sum.inl i : CRRALotsExecution.Actors I)))
    (flows : T → List ℝ)
    (hb : ∀ st, FormationLedgerCore.bufferNeeded (flows st) ≤ P.buffer)
    (s : S) (L : ℝ)
    (D : ℕ → I → OwnershipCRRA.Data Unit S2) (inc : ℕ → I → ℝ) (hinc : ∀ t i, 0 < inc t i)
    (Lt Bt out : ℕ → Unit → ℝ) (R : ℕ → ℝ) (hR : ∀ t, 0 ≤ R t) :
    -- execution facts (accepted)
    (∃ st, PrimaryEscrow.Reachable (CRRALotsExecution.termsFor P E q a he) consent settled
        (CRRALotsExecution.initialCash E) st ∧
      st.phase = .released ∧
      (∀ i, (PrimaryEscrow.activeUnits st (.inl i) : ℝ) = a i) ∧
      st.funds.operating = P.buffer ∧
      (∀ x, FormationLedgerCore.CashSafe st.funds.operating (flows x))) ∧
    -- first-date loss accounting
    min L P.buffer + firstLoss P E s L + firstWriteOff P E s L = L ∧
    -- the ongoing ownership cycle
    (∃ e : ℕ → I → ℝ, ∃ a0 : ℕ → I → Unit → ℝ, ∃ qq : ℕ → Unit → ℝ, ∃ c : ℕ → I → ℝ,
      ∃ aa : ℕ → I → Unit → ℝ,
        e 0 = firstResources P E a s L ∧ a0 0 = handoffOwnership a ∧
        ∀ t, OwnershipPositive.IsEquilibrium (D t) (e t) (a0 t) (fun _ => supply P)
            (qq t) (c t) (aa t) ∧
          a0 (t + 1) = aa t ∧
          e (t + 1) = CycleIterate.next (inc t)
            (CycleResolution.netLimited (Lt t) (Bt t) (out t) (fun _ => supply P) (R t) (hR t))
            (aa t) ∧
          (∀ j, ∑ i, a0 t i j = supply P) ∧ (∀ i, 0 < e t i)) := by
  obtain ⟨st, hr, _, hp, hstock, _, _, hbuf, _, _, _, hflows⟩ :=
    CRRALotsExecution.actual_formation_lifecycle P E q a he n hn consent settled hevidence flows hb
  refine ⟨⟨st, hr, hp, hstock, hbuf, fun x => (hflows x).1⟩, first_accounting P E s L, ?_⟩
  exact CycleResolution.limited_liability_cycle D (fun _ => supply P) (fun _ => CycleHandoff.supply_pos P)
    inc hinc Lt Bt out R hR (firstResources P E a s L) (handoffOwnership a)
    ⟨fun i => firstResources_pos P E he s L i, fun i _ => (he.feasible i).1,
      fun _ => by simpa [handoffOwnership] using he.clearing⟩


/-- Non-vacuity witness for `integrated_cycle`: plan cap `2`, physical
cost `1`, buffer `1`, outside option `0`; two buyers with cash `3` and
unit curvatures, income, weight and output, in formation equilibrium at
price `3 / 2` with `1` unit each (score `1 - (3 / 2) / (3 / 2) = 0`, so
the KKT condition holds); whole lots `1` each, evidence predicates
`True` (a fixture, not a claim about real consent), operating flows
`[-1, 2]` needing buffer `1`, realised state `0` with loss `3`, unit
later data, income `1`, and later loss `3`, reserve `1`, output `2`,
pool `1` at every date. The headline is applied. -/
theorem witness_integrated_cycle :
    ∃ (P : Plan) (E : Economy (Fin 2) (Fin 2))
      (D : ℕ → Fin 2 → OwnershipCRRA.Data Unit (Fin 2)),
      P.cap = 2 ∧ P.physicalCost = 1 ∧ P.buffer = 1 ∧ P.outside = 0 ∧
      (∀ i : Fin 2, (E.buyers i).cash = 3) ∧
      ∃ he : Equilibrium P E (3 / 2) (fun _ : Fin 2 => (1 : ℝ)),
        (∃ st, PrimaryEscrow.Reachable
            (CRRALotsExecution.termsFor P E (3 / 2) (fun _ : Fin 2 => (1 : ℝ)) he)
            (fun _ _ _ => True) (fun _ _ _ => True)
            (CRRALotsExecution.initialCash E) st ∧
          st.phase = .released ∧
          (∀ i : Fin 2, (PrimaryEscrow.activeUnits st (.inl i) : ℝ) = 1) ∧
          st.funds.operating = P.buffer ∧
          (∀ x : Fin 2, FormationLedgerCore.CashSafe st.funds.operating
            ((fun _ : Fin 2 => [(-1 : ℝ), 2]) x))) ∧
        min (3 : ℝ) P.buffer + firstLoss P E 0 3 + firstWriteOff P E 0 3 = 3 ∧
        ∃ e : ℕ → Fin 2 → ℝ, ∃ a0 : ℕ → Fin 2 → Unit → ℝ, ∃ qq : ℕ → Unit → ℝ,
          ∃ c : ℕ → Fin 2 → ℝ, ∃ aa : ℕ → Fin 2 → Unit → ℝ,
            e 0 = firstResources P E (fun _ : Fin 2 => (1 : ℝ)) 0 3 ∧
            a0 0 = handoffOwnership (fun _ : Fin 2 => (1 : ℝ)) ∧
            ∀ t : ℕ, OwnershipPositive.IsEquilibrium (D t) (e t) (a0 t)
                (fun _ : Unit => supply P) (qq t) (c t) (aa t) ∧
              a0 (t + 1) = aa t ∧
              e (t + 1) = CycleIterate.next (fun _ : Fin 2 => (1 : ℝ))
                (CycleResolution.netLimited (fun _ : Unit => (3 : ℝ))
                  (fun _ : Unit => (1 : ℝ)) (fun _ : Unit => (2 : ℝ))
                  (fun _ : Unit => supply P) 1 (by norm_num)) (aa t) ∧
              (∀ j : Unit, ∑ i : Fin 2, a0 t i j = supply P) ∧
              (∀ i : Fin 2, 0 < e t i) := by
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
    rfl, rfl, rfl, rfl, fun _ => rfl, ?_, ?_⟩
  · refine ⟨by norm_num, fun i => ⟨by norm_num, by norm_num [current]⟩,
      fun i x hx => kkt_globally_optimal _ ⟨⟨by norm_num,
        by norm_num [current]⟩,
        by norm_num [score, marginal, future, current, Fin.sum_univ_two,
          Real.rpow_neg_one],
        by norm_num [score, marginal, future, current, Fin.sum_univ_two,
          Real.rpow_neg_one]⟩ hx,
      by norm_num [supply, Fin.sum_univ_two], by norm_num [supply],
      fun enter => by
        cases enter <;> norm_num [issuerUtility, constructionQuote, supply]⟩
  · exact integrated_cycle _ _ (3 / 2) (fun _ : Fin 2 => (1 : ℝ)) _
      (fun _ : Fin 2 => 1) (fun _ => by norm_num)
      (fun _ _ _ => True) (fun _ _ _ => True) (fun _ _ => ⟨trivial, trivial⟩)
      (fun _ : Fin 2 => [(-1 : ℝ), 2])
      (fun _ => by norm_num [FormationLedgerCore.bufferNeeded])
      0 3 _ (fun (_ : ℕ) (_ : Fin 2) => (1 : ℝ)) (fun _ _ => by norm_num)
      (fun (_ : ℕ) (_ : Unit) => (3 : ℝ)) (fun (_ : ℕ) (_ : Unit) => (1 : ℝ))
      (fun (_ : ℕ) (_ : Unit) => (2 : ℝ)) (fun _ : ℕ => (1 : ℝ))
      (fun _ => by norm_num)

/-- NEGATIVE for `integrated_cycle`, dropping the named hypothesis
`hinc : ∀ t i, 0 < inc t i`. The same plan, economy and formation
equilibrium at price `3 / 2` as in the witness, the same flows, loss
and later waterfall (net distribution `3 / 2` per unit), but income
`-100`: date-1 resources of the ongoing cycle sum to
`-200 + (3 / 2) * 2 = -197`, so the cycle part of the conclusion
cannot hold, for any later data `D`. -/
theorem integrated_cycle_NEGATIVE :
    ∃ (P : Plan) (E : Economy (Fin 2) (Fin 2)),
      P.cap = 2 ∧ P.physicalCost = 1 ∧ P.buffer = 1 ∧ P.outside = 0 ∧
      (∀ i : Fin 2, (E.buyers i).cash = 3) ∧
      ∃ he : Equilibrium P E (3 / 2) (fun _ : Fin 2 => (1 : ℝ)),
        ¬ (∀ _t : ℕ, ∀ _i : Fin 2, 0 < (-100 : ℝ)) ∧
        ∀ D : ℕ → Fin 2 → OwnershipCRRA.Data Unit (Fin 2),
          ¬ ((∃ st, PrimaryEscrow.Reachable
                (CRRALotsExecution.termsFor P E (3 / 2)
                  (fun _ : Fin 2 => (1 : ℝ)) he)
                (fun _ _ _ => True) (fun _ _ _ => True)
                (CRRALotsExecution.initialCash E) st ∧
              st.phase = .released ∧
              (∀ i : Fin 2, (PrimaryEscrow.activeUnits st (.inl i) : ℝ) = 1) ∧
              st.funds.operating = P.buffer ∧
              (∀ x : Fin 2, FormationLedgerCore.CashSafe st.funds.operating
                ((fun _ : Fin 2 => [(-1 : ℝ), 2]) x))) ∧
            min (3 : ℝ) P.buffer + firstLoss P E 0 3 + firstWriteOff P E 0 3 = 3 ∧
            ∃ e : ℕ → Fin 2 → ℝ, ∃ a0 : ℕ → Fin 2 → Unit → ℝ,
              ∃ qq : ℕ → Unit → ℝ, ∃ c : ℕ → Fin 2 → ℝ,
              ∃ aa : ℕ → Fin 2 → Unit → ℝ,
                e 0 = firstResources P E (fun _ : Fin 2 => (1 : ℝ)) 0 3 ∧
                a0 0 = handoffOwnership (fun _ : Fin 2 => (1 : ℝ)) ∧
                ∀ t : ℕ, OwnershipPositive.IsEquilibrium (D t) (e t) (a0 t)
                    (fun _ : Unit => supply P) (qq t) (c t) (aa t) ∧
                  a0 (t + 1) = aa t ∧
                  e (t + 1) = CycleIterate.next (fun _ : Fin 2 => (-100 : ℝ))
                    (CycleResolution.netLimited (fun _ : Unit => (3 : ℝ))
                      (fun _ : Unit => (1 : ℝ)) (fun _ : Unit => (2 : ℝ))
                      (fun _ : Unit => supply P) 1 (by norm_num)) (aa t) ∧
                  (∀ j : Unit, ∑ i : Fin 2, a0 t i j = supply P) ∧
                  (∀ i : Fin 2, 0 < e t i)) := by
  refine ⟨⟨2, 1, 1, 0, by norm_num, by norm_num, by norm_num, by norm_num,
      by norm_num⟩,
    ⟨fun _ : Fin 2 =>
        ⟨3, 1, fun _ : Fin 2 => (1 : ℝ), fun _ : Fin 2 => (1 : ℝ),
          fun _ : Fin 2 => (1 : ℝ), fun _ : Fin 2 => (1 : ℝ), by norm_num,
          by norm_num, fun _ => by norm_num, fun _ => by norm_num,
          fun _ => by norm_num, fun _ => by norm_num⟩,
      fun _ : Fin 2 => (1 : ℝ), fun _ => by norm_num, fun _ _ => rfl⟩,
    rfl, rfl, rfl, rfl, fun _ => rfl, ?_, by norm_num, ?_⟩
  · refine ⟨by norm_num, fun i => ⟨by norm_num, by norm_num [current]⟩,
      fun i x hx => kkt_globally_optimal _ ⟨⟨by norm_num,
        by norm_num [current]⟩,
        by norm_num [score, marginal, future, current, Fin.sum_univ_two,
          Real.rpow_neg_one],
        by norm_num [score, marginal, future, current, Fin.sum_univ_two,
          Real.rpow_neg_one]⟩ hx,
      by norm_num [supply, Fin.sum_univ_two], by norm_num [supply],
      fun enter => by
        cases enter <;> norm_num [issuerUtility, constructionQuote, supply]⟩
  · intro D h
    obtain ⟨-, -, e, a0, qq, c, aa, -, -, ht⟩ := h
    have hnet : CycleResolution.netLimited (fun _ : Unit => (3 : ℝ))
        (fun _ : Unit => (1 : ℝ)) (fun _ : Unit => (2 : ℝ))
        (fun _ : Unit => supply
          (⟨2, 1, 1, 0, by norm_num, by norm_num, by norm_num, by norm_num,
            by norm_num⟩ : Plan)) 1 (by norm_num) () = 3 / 2 := by
      norm_num [CycleResolution.netLimited, CycleResolution.limitedLoss,
        CycleWaterfall.ownerLoss, CycleWaterfall.excess, CycleWaterfall.pool,
        FundedProtection.payout, FundedProtection.total, supply]
    have hclear : aa 0 0 () + aa 0 1 () = 2 := by
      have h := (ht 0).1.ownership_clears ()
      simpa [Fin.sum_univ_two, supply] using h
    have he1 : ∀ i : Fin 2, e 1 i = -100 + 3 / 2 * aa 0 i () := by
      intro i
      have h := congrFun (ht 0).2.2.1 i
      have h2 : e 1 i = -100 + aa 0 i () * (3 / 2) := by
        simpa [CycleIterate.next, hnet] using h
      linarith
    have h0 := (ht 1).2.2.2.2 0
    have h1 := (ht 1).2.2.2.2 1
    rw [he1 0] at h0
    rw [he1 1] at h1
    linarith
end IntegratedCycle

#print axioms IntegratedCycle.first_accounting
#print axioms IntegratedCycle.firstResources_pos
#print axioms IntegratedCycle.integrated_cycle
#print axioms IntegratedCycle.witness_integrated_cycle
#print axioms IntegratedCycle.integrated_cycle_NEGATIVE
