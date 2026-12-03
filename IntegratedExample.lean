import IntegratedCycle

/-! Stage 405 (draft): an exact two-household, multi-period instance of stage 404.

Formation data are the accepted `ConnectedEnterpriseDemo` fixture, restated here so the
example does not depend on the persistent-database modules: two CRRA buyers with cash
16 and 20, plan cap 6, physical cost 7, reserve 5, risky output (2 in state 0, 0 in
state 1), equilibrium price 2 with 3 units each.

A realised operating loss of 8 exceeds the reserve by 3. Then:
* good state (output 2): owners bear 3 (0.5 per unit), nothing is written off, and each
  household starts the ongoing market with resources 11/2;
* bad state (output 0): owners cannot bear anything under limited liability, 3 is
  written off, and each household starts with its income 1.
In both states the integrated cycle runs at every later date, for any later loss,
reserve and pool sequence. The evidence predicates are set to `True`: this is a test
fixture, not a claim about any real consent or settlement. -/
noncomputable section
open scoped BigOperators

namespace IntegratedExample
open IntegratedCycle

def output (s : Fin 2) : ℝ := if s = 0 then 2 else 0
def beta (i : Fin 2) : ℝ := if i = 0 then 7/9 else 5/9
def buyer (i : Fin 2) : PrimaryCRRA.Household (Fin 2) where
  cash := if i = 0 then 16 else 20
  gamma := 1
  income := fun _ => 1
  eta := fun _ => 1
  weight := fun s => (if s = 0 then 9/10 else 1/10) * beta i
  output := output
  cash_pos := by split_ifs <;> norm_num
  gamma_pos := by norm_num
  income_pos := by intro s; norm_num
  eta_pos := by intro s; norm_num
  weight_nonneg := by intro s; fin_cases s <;> fin_cases i <;> norm_num [beta]
  output_nonneg := by intro s; fin_cases s <;> norm_num [output]

def economy : PrimaryCRRAFormation.Economy (Fin 2) (Fin 2) :=
  ⟨buyer, output, (by intro s; fin_cases s <;> norm_num [output]), fun _ _ => rfl⟩
def plan : VoluntaryPrimaryMarket.Plan :=
  ⟨6, 7, 5, 0, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩

theorem buyer_kkt (i : Fin 2) : PrimaryCRRA.KKT (buyer i) 2 3 := by
  fin_cases i <;>
    norm_num [PrimaryCRRA.KKT, PrimaryCRRA.Feasible, PrimaryCRRA.score,
      PrimaryCRRA.current, PrimaryCRRA.marginal, PrimaryCRRA.future, buyer,
      Fin.sum_univ_two, output, beta, Real.rpow_neg_one]

theorem formation : PrimaryCRRAFormation.Equilibrium plan economy 2 (fun _ => 3) := by
  refine ⟨by norm_num, fun i => (buyer_kkt i).1, ?_, ?_, ?_, ?_⟩
  · intro i a ha
    exact PrimaryCRRA.kkt_globally_optimal (buyer i) (buyer_kkt i) ha
  · norm_num [VoluntaryPrimaryMarket.supply, plan, Fin.sum_univ_two]
  · norm_num [plan, VoluntaryPrimaryMarket.supply]
  · intro enter
    cases enter <;> norm_num [VoluntaryPrimaryMarket.issuerUtility,
      VoluntaryPrimaryMarket.constructionQuote, VoluntaryPrimaryMarket.supply, plan]

def flows (s : Fin 2) : List ℝ := if s = 0 then [-5, 12] else [-5, 0]
theorem flows_buffer (s : Fin 2) : FormationLedgerCore.bufferNeeded (flows s) ≤ plan.buffer := by
  fin_cases s <;> norm_num [flows, FormationLedgerCore.bufferNeeded, plan]

/-- The later ownership market: one enterprise share, two states. -/
def later : OwnershipCRRA.Data Unit (Fin 2) where
  delta := 1
  gamma := 1
  eta := fun _ => 1
  income := fun _ => 1
  weight := fun _ => 1/2
  payoff := fun s _ => output s
  delta_pos := by norm_num
  gamma_pos := by norm_num
  eta_pos := by intro; norm_num
  income_pos := by intro; norm_num
  weight_pos := by intro; norm_num
  payoff_nonneg := by intro s _; fin_cases s <;> norm_num [output]
  payoff_injective := by
    intro a b h
    funext u
    have := congrFun h 0
    simp [output] at this
    cases u; exact this

theorem good_state_numbers :
    firstLoss plan economy 0 8 = 3 ∧ firstWriteOff plan economy 0 8 = 0 ∧
      firstResources plan economy (fun _ => 3) 0 8 = fun _ => 11/2 := by
  refine ⟨?_, ?_, ?_⟩
  · norm_num [firstLoss, plan, VoluntaryPrimaryMarket.supply, economy, output]
  · norm_num [firstWriteOff, plan, VoluntaryPrimaryMarket.supply, economy, output]
  · funext i
    norm_num [firstResources, firstLoss, plan, VoluntaryPrimaryMarket.supply, economy,
      output, buyer]

theorem bad_state_numbers :
    firstLoss plan economy 1 8 = 0 ∧ firstWriteOff plan economy 1 8 = 3 ∧
      firstResources plan economy (fun _ => 3) 1 8 = fun _ => 1 := by
  refine ⟨?_, ?_, ?_⟩
  · norm_num [firstLoss, plan, VoluntaryPrimaryMarket.supply, economy, output]
  · norm_num [firstWriteOff, plan, VoluntaryPrimaryMarket.supply, economy, output]
  · funext i
    norm_num [firstResources, firstLoss, plan, VoluntaryPrimaryMarket.supply, economy,
      output, buyer]

/-- The full integrated cycle holds for this economy in either realised state, for any
later loss, reserve, output and pool sequences: there is an ownership-market equilibrium
at every later date, starting from the computed date-0 resources, with every household's
resources strictly positive at every date. -/
theorem example_cycle (s : Fin 2) (Lt Bt out : ℕ → Unit → ℝ) (R : ℕ → ℝ)
    (hR : ∀ t, 0 ≤ R t) :
    ∃ e : ℕ → Fin 2 → ℝ, e 0 = firstResources plan economy (fun _ => 3) s 8 ∧
      ∀ t, (∃ a0 c aa qq, OwnershipPositive.IsEquilibrium (fun _ => later) (e t) a0
        (fun _ => VoluntaryPrimaryMarket.supply plan) qq c aa) ∧ ∀ i, 0 < e t i := by
  obtain ⟨_, _, e, a0, qq, c, aa, h0, _, ht⟩ :=
    integrated_cycle plan economy 2 (fun _ => 3) formation (fun _ => 3) (fun _ => by norm_num)
      (fun _ _ _ => True) (fun _ _ _ => True) (fun _ _ => ⟨trivial, trivial⟩)
      flows flows_buffer s 8 (fun _ _ => later) (fun _ _ => 1) (fun _ _ => one_pos)
      Lt Bt out R hR
  exact ⟨e, h0, fun t => ⟨⟨a0 t, c t, aa t, qq t, (ht t).1⟩, (ht t).2.2.2.2⟩⟩

end IntegratedExample

#print axioms IntegratedExample.formation
#print axioms IntegratedExample.good_state_numbers
#print axioms IntegratedExample.bad_state_numbers
#print axioms IntegratedExample.example_cycle
