import CRRALotsExecution
import CycleResolution

/-! Stage 404 (draft): the integrated productive-ownership cycle.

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

end IntegratedCycle

#print axioms IntegratedCycle.first_accounting
#print axioms IntegratedCycle.firstResources_pos
#print axioms IntegratedCycle.integrated_cycle
