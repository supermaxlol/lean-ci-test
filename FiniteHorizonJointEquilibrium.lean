/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Shehzad Ahmed
-/
import DeterministicEndogenousEquilibrium
import FiniteHorizonEndogenousExistence
import EquilibriumCorrespondenceRegularity
import HouseholdOptimalityBinding
import IssuanceSettlement

/-!
# Finite-horizon joint equilibrium (Stage 1647)

Roadmap Joint Endogenous Equilibrium 1617--1666, Stage 1647:
`FiniteHorizonJointEquilibrium`. Separate draft; not integrated into
the formal library and not published. Classified COMPOSE by the
overlap audit, with the highest duplicate risk in the programme:
finite-horizon endogenous existence at a same-legs tuple is already
proved in the compute regime (Stages 1256, 1321, 1326), and
correspondence regularity with its Kakutani readiness is already
assembled (Stage 1325, folded from dropped Stage 1625). This file
therefore does not restate existence. Its headline joins, in one
statement, what those stages hold separately: a deterministic
equilibrium family at every finite horizon from one initial state,
with the Stage 1318 household binding package and derived aggregate
saving, funding, settlement-equals-investment, unit-cost clearing,
simplex shares and both accumulation legs at every date before
every horizon; the same existence reached through the characterised
viability kernel of Stage 1326, so the supplied good set is shown
inside a canonical set; the infinite path Stage 1256 constructs
alongside; a Kakutani fixed point of the Stage 1325 economic
best-response correspondence; and, on the Stage 1024 side at full
sale, settled bids equal to investment, to `e.s` times output, and
reproducing next shares, joined to the tuple's investment cash at
every date by one named identification family. No state, selection,
saving concept, successor map, correspondence or settlement amount
is redefined.

**What is derived, and what is not.** Aggregate saving at every
date of every horizon is derived, not supplied: `savingsAt` is the
mass-weighted sum of type saving, each type saving its marginal
rate at its own patience and the tuple's goods return times its
derived income (Stage 1318). That derived saving plus retained
cash funds the allocation and settlement with no external term,
settlement cash equals investment cash, the price is the unit-cost
pin with a clearing selection at that price, shares are on the
simplex and reproduce by the saving-then-issuance step alongside
both capital legs (Stage 1321). The initial state lies in the
characterised `ViableForever` kernel and finite equilibria exist
from kernel membership alone (Stage 1326). The Kakutani choice is
a best response to its own identified signal (Stage 1325). What
remains supplied is exactly the boundary the audit names: the good
set whose closure Stage 1256 assumes (its whole-domain form is
open), the identification family joining Stage 1024 settled bids
to tuple settlement cash at every horizon and date, the supplied
share `e.s` inside the settled amount, the retained-earnings and
distribution coordinates, and every Kakutani input Stage 1325
names as supplied -- the compact convex container, the continuous
choice-to-signal identification landing in the truncated domain,
and containment of best-response values. Price formation beyond
the unit-cost pin, derivation of `e.s`, `e.κ`, `e.m` in the
Stage 1024 economy, and governance inside the fixed point are not
claimed; the NEGATIVE shows the governed product can be empty
however regular the economic factor is.

**Supplied vs derived.**

| Object | Status in this stage |
| --- | --- |
| Parameters `par` (including fields `par.s`, `par.κ`, `par.m`, `par.βi`, `par.μ`), validity `V`, menu, domain bounds `b`, floors `hbK`, `hbKc` | Supplied |
| Good set `Good`, its closure `hGood`, initial state `s0 ∈ Good` | Supplied hypothesis (Stage 1256); whole-domain closure open, kernel maximality derived below |
| Stage 1024 economy `e` (including supplied `e.s`, `e.κ`, `e.m`), validity `Ve`, equilibrium paths, full sale `e.lam = 1` | Supplied; grant regime excluded, its shortfall is Stage 1646's NEGATIVE |
| Identification family `hid`: at every horizon, tuple from `s0` and date, Stage 1024 settled bids equal tuple settlement cash | Supplied hypothesis; this is the join, and it is not derived |
| Kakutani data `cpar`, `trunc`, `hreg`, container `K` with convexity, compactness, nonemptiness, identification `signalOf` with continuity, domain landing and value containment | Supplied, exactly as Stage 1325 names them |
| Retained earnings, distribution, issuance rate and used rule coordinates of each selection | Supplied selection coordinates; retention choice is Stage 1645 |
| Equilibrium family at every finite horizon from `s0`, per-date binding package, derived aggregate saving and its non-negativity, funding, settlement equals investment, unit-cost price with clearing selection, spending identity at positive output, simplex, successor shares, both accumulations | Derived (Stages 1321, 1318) |
| `s0 ∈ ViableForever`; finite equilibria at every horizon from kernel membership | Derived (Stage 1326 `good_subset_viableForever`, `finite_existence_from_kernel`) |
| Infinite path from `s0` with per-date domain, regime, consistency, clearing at unit cost and derived steps | Derived (Stage 1256 `endogenous_equilibrium_exists`); limit preservation is Stage 1648 |
| Kakutani choice `x ∈ K` with `x.1 ∈ economicBR cpar (signalOf x.1)` | Derived (Stage 1325 `kakutani_ready_of_supplied_identification`, folded Stage 1625) |
| Settled bids equal Stage 1024 investment, issue price times issuance rate, and `e.s` times output, positive; priced issue gives next shares; settled bids equal tuple investment cash at every date | Derived (Stage 1121, conditional on `hid` for the last); `e.s` inside it remains supplied |
| Derivation of `hid`, of `e.s`, `e.κ`, `e.m`, of the good-set closure, of the Kakutani container, identification and containment; price formation beyond the pin; governance in the fixed point | Not claimed; Stages 1630, 1634, 1656, 1657 and the NEGATIVE |

**NEGATIVE.** `governed_product_empty_menu_NEGATIVE`: with empty
amendment and access menus the Stage 1325 governed product is
empty at every signal, however regular the economic factor. A
finite-horizon joint equilibrium with institutions inside the
same fixed point cannot be obtained by adjoining governance to
this headline for free; agenda power is supplied, not derived.

**Non-vacuity.** `witness_concrete` reuses Stage 1321
`deterministic_witness`: an equilibrium tuple exists at concrete
coordinates (labour `1 / 4`, compute quantity `1`, output `4`,
capitals `1`) with settlement, simplex and unit-cost price legs.
The good set, the Stage 1024 economy, full sale, the
identification family and the Kakutani data are not witnessed
there and remain supplied.

**Status: PARTIAL (COMPOSE).** Finite-horizon joint equilibrium
is proved in the conditional form tabled above: existence at
every horizon with derived household saving, funding, settlement,
clearing and ownership reproduction at every date, kernel-sourced
existence, the Stage 1256 infinite path, a Kakutani best-response
fixed point, and Stage 1024 settlement joined to investment cash
under the named identification. This is not an unconditional
joint fixed point in the Stage 1024 economy, and it is
differentiated from Stages 1256/1321 only by the derived-saving,
kernel, Kakutani and Stage 1024 legs joined here; the supplied
objects above keep the label PARTIAL.
-/

namespace FiniteHorizonJointEquilibrium

/-- **Headline (COMPOSE, PARTIAL).** From one initial state in a
closed good set, joined to a full-sale Stage 1024 equilibrium by
the named identification family and to the Stage 1325
correspondence by its named supplied Kakutani data: a
deterministic equilibrium exists at every finite horizon from
`s0` and at every date before every horizon the household binding
package holds, aggregate saving is the mass-weighted sum of
derived type saving and is non-negative, derived saving plus
retained cash funds allocation and settlement, settlement cash
equals investment cash, the price is unit cost with a clearing
selection and the spending identity at positive output, shares
are on the simplex and reproduce with both capitals, and Stage
1024 settled bids equal investment, the priced issue and `e.s`
times output, are positive, reproduce next shares, and equal the
tuple's investment cash; `s0` lies in the characterised
viability kernel and finite equilibria exist from kernel
membership; an infinite path from `s0` carries domain, regime,
consistency, clearing and derived steps at every date; and a
Kakutani choice is a best response to its own identified
signal. -/
theorem finite_horizon_joint_equilibrium {I κ J P ι : Type*}
    [Fintype I] [DecidableEq I] [Fintype κ] [Fintype J]
    [DecidableEq J] [Fintype ι] [Nonempty I] [Nonempty J]
    (par : DynamicComputeEquilibriumState.ComputeEquilibriumParams
      I κ J)
    (V : DynamicComputeEquilibriumState.ParamsValid par)
    (menu : GovernanceFeedbackAndAmendment.GovernanceMenu I)
    (b : InvariantDomainAndTruncation.DomainBounds)
    (Good : Set (ESCBookBudgetDynamics.EndogenousState I P J))
    (hGood : EndogenousFiniteHorizonExistence.GoodStates par menu b
      Good)
    (s0 : ESCBookBudgetDynamics.EndogenousState I P J)
    (hs0 : s0 ∈ Good) (hbK : 0 < b.Kmin) (hbKc : 0 ≤ b.Kcmin)
    (e : ProductiveOwnershipEconomy I) (Ve : e.Valid)
    (hl : e.lam = 1)
    {Kpath Lpath wpath rpath γpath : ℕ → ℝ}
    {ell xsh : ℕ → I → ℝ}
    (E : e.Equilibrium Kpath Lpath wpath rpath γpath ell xsh)
    (hid : ∀ (T : ℕ)
        (eq : DeterministicEndogenousEquilibrium.DeterministicEquilibrium
          (P := P) par menu b T),
        eq.eq.state 0 = s0 → ∀ t : ℕ, t < T →
          IssuanceSettlement.settled e Kpath xsh t
            = DeterministicEndogenousEquilibrium.settlementCash par
                (eq.eq.state t) (eq.eq.sel t))
    (cpar : EquilibriumCorrespondenceRegularity.CanonicalParameters
      J ι)
    (trunc : EquilibriumCorrespondenceRegularity.Truncation)
    (hreg : EquilibriumCorrespondenceRegularity.SuppliedRegularity
      cpar trunc)
    (K : Set (EquilibriumCorrespondenceRegularity.Choice J))
    (hKcvx : Convex ℝ K) (hKcmp : IsCompact K)
    (hKne : K.Nonempty)
    (signalOf : EquilibriumCorrespondenceRegularity.Choice J
      → EquilibriumCorrespondenceRegularity.Signal J)
    (hsignal_continuous : Continuous signalOf)
    (hsignal_domain : ∀ x ∈ K, signalOf x
      ∈ EquilibriumCorrespondenceRegularity.SignalDomain
          (J := J) trunc)
    (hcontained : ∀ x : K,
      EquilibriumCorrespondenceRegularity.economicBR cpar
          (signalOf x.1) ⊆ K) :
    (∃ eqFam : ∀ T : ℕ,
        DeterministicEndogenousEquilibrium.DeterministicEquilibrium
          (P := P) par menu b T,
      ∀ T : ℕ, (eqFam T).eq.state 0 = s0 ∧
        ∀ t : ℕ, t < T →
          HouseholdOptimalityBinding.Binding par
              ((eqFam T).eq.state t) ((eqFam T).eq.sel t) ∧
          EndogenousDateConsistency.savingsAt par
                ((eqFam T).eq.state t) ((eqFam T).eq.sel t)
            = ∑ i, par.μ i
                * (EndogenousIncomeExpenditureSaving.marginalSavingRate
                      (par.βi i)
                      (EndogenousDateConsistency.goodsReturn par
                        ((eqFam T).eq.state t)
                        ((eqFam T).eq.sel t).L)
                    * EndogenousIncomeExpenditureSaving.incomeOf par
                        ((eqFam T).eq.state t).toDynamicState
                        ((eqFam T).eq.sel t).L
                        (EndogenousDateConsistency.computeQty par
                          ((eqFam T).eq.state t)
                          ((eqFam T).eq.sel t).L)
                        ((eqFam T).eq.sel t).D i) ∧
          0 ≤ EndogenousDateConsistency.savingsAt par
              ((eqFam T).eq.state t) ((eqFam T).eq.sel t) ∧
          FirmComputeInvestmentFunding.Funding
            (EndogenousDateConsistency.savingsAt par
              ((eqFam T).eq.state t) ((eqFam T).eq.sel t))
            ((eqFam T).eq.sel t).retained
            ((eqFam T).eq.sel t).alloc
            (DeterministicEndogenousEquilibrium.settlementCash par
              ((eqFam T).eq.state t) ((eqFam T).eq.sel t)) ∧
          DeterministicEndogenousEquilibrium.settlementCash par
                ((eqFam T).eq.state t) ((eqFam T).eq.sel t)
            = DeterministicEndogenousEquilibrium.investmentCash par
                ((eqFam T).eq.state t) ((eqFam T).eq.sel t) ∧
          (eqFam T).eq.price t
            = JointComputeFactorChoice.unitCost par.q par.a ∧
          ComputeMarketClearingMap.ClearingSelection par
            (InvariantDomainAndTruncation.truncationOf par b)
            (EndogenousDateConsistency.ctxOf par
              ((eqFam T).eq.state t) ((eqFam T).eq.sel t))
            ((eqFam T).eq.state t).toDynamicState
            ((eqFam T).eq.price t) ∧
          par.θ * EndogenousDateConsistency.expenditureAt par
                ((eqFam T).eq.state t) ((eqFam T).eq.sel t)
            = par.γ * EndogenousDateConsistency.outputAt par
                ((eqFam T).eq.state t) ((eqFam T).eq.sel t) ∧
          0 < EndogenousDateConsistency.outputAt par
              ((eqFam T).eq.state t) ((eqFam T).eq.sel t) ∧
          VotedOwnership.Simplex ((eqFam T).eq.state t).x ∧
          ((eqFam T).eq.state (t + 1)).x
            = ConstrainedShares.stepK ((eqFam T).eq.sel t).γi
                ((eqFam T).eq.sel t).lamUsed par.κ
                ((eqFam T).eq.state t).x ∧
          ((eqFam T).eq.state (t + 1)).K
            = (1 - par.δ) * ((eqFam T).eq.state t).K
              + ((eqFam T).eq.sel t).alloc ∧
          ((eqFam T).eq.state (t + 1)).Kc
            = (1 - DynamicComputeEquilibriumState.outflowRate par)
                * ((eqFam T).eq.state t).Kc
              + FundingPortfolioAndGoodsClosure.invCOf par.ph
                  (FundingPortfolioAndGoodsClosure.fundsOf
                    (EndogenousDateConsistency.savingsAt par
                      ((eqFam T).eq.state t) ((eqFam T).eq.sel t))
                    ((eqFam T).eq.sel t).retained)
                  ((eqFam T).eq.sel t).alloc ∧
          IssuanceSettlement.settled e Kpath xsh t
            = EnterpriseInvest.invest e.δ (Kpath t) (Kpath (t + 1)) ∧
          IssuanceSettlement.settled e Kpath xsh t
            = IntegratedIssuance.price e.δ (Kpath t) * γpath t ∧
          IssuanceSettlement.settled e Kpath xsh t
            = e.s * FactorPrices.output e.A e.α (Kpath t)
                (Lpath t) ∧
          0 < IssuanceSettlement.settled e Kpath xsh t ∧
          PricedVote.pricedIssue (γpath t) 1
              (ConstrainedShares.saveStep e.κ (xsh t))
              (IssuanceSettlement.bid e Kpath xsh t)
            = xsh (t + 1) ∧
          IssuanceSettlement.settled e Kpath xsh t
            = DeterministicEndogenousEquilibrium.investmentCash par
                ((eqFam T).eq.state t) ((eqFam T).eq.sel t)) ∧
    (s0 ∈ FiniteHorizonEndogenousExistence.ViableForever par menu b ∧
      ∀ T : ℕ, ∃ eq :
            EndogenousFiniteHorizonExistence.EndogenousEquilibrium
              (P := P) par menu b T,
          eq.state 0 = s0) ∧
    (∃ (state : ℕ → ESCBookBudgetDynamics.EndogenousState I P J)
        (sel : ℕ → EndogenousDateConsistency.DerivedSelection J),
      state 0 = s0 ∧
      ∀ t : ℕ,
        state t ∈ InvariantDomainAndTruncation.InvariantStates
            par menu b ∧
        EndogenousDateConsistency.DerivedRegime par b (state t)
            (sel t) ∧
        FiniteHorizonComputeEquilibriumExistence.DateConsistency par
          (InvariantDomainAndTruncation.truncationOf par b)
          (EndogenousDateConsistency.ctxOf par (state t) (sel t))
          (state t).toDynamicState ∧
        ComputeMarketClearingMap.ClearingSelection par
          (InvariantDomainAndTruncation.truncationOf par b)
          (EndogenousDateConsistency.ctxOf par (state t) (sel t))
          (state t).toDynamicState
          (JointComputeFactorChoice.unitCost par.q par.a) ∧
        EndogenousFiniteHorizonExistence.Step' par (sel t)
          (state t) (state (t + 1))) ∧
    ∃ x : K, x.1
      ∈ EquilibriumCorrespondenceRegularity.economicBR cpar
          (signalOf x.1) := by
  obtain ⟨hdet, -⟩ :=
    DeterministicEndogenousEquilibrium.deterministic_exists par V
      menu b Good hGood s0 hs0 hbK hbKc
  choose eqFam heq0 _hlegs using hdet
  obtain ⟨-, hinf⟩ :=
    EndogenousFiniteHorizonExistence.endogenous_equilibrium_exists
      par V menu b Good hGood s0 hs0 hbK hbKc
  have hviable : s0
      ∈ FiniteHorizonEndogenousExistence.ViableForever par menu b :=
    FiniteHorizonEndogenousExistence.good_subset_viableForever par
      menu b Good hGood hs0
  have hkernel :=
    (FiniteHorizonEndogenousExistence.finite_existence_from_kernel
      par V menu b hbK hbKc s0).2
    hviable
  have hkakutani :=
    EquilibriumCorrespondenceRegularity.kakutani_ready_of_supplied_identification
      cpar trunc hreg K
      hKcvx hKcmp hKne signalOf hsignal_continuous hsignal_domain
      hcontained
  refine ⟨⟨eqFam, ?_⟩, ⟨hviable, hkernel⟩, hinf, hkakutani⟩
  intro T
  refine ⟨heq0 T, ?_⟩
  intro t ht
  obtain ⟨hbind, -, -, -⟩ :=
    HouseholdOptimalityBinding.equilibrium_household_binding par V
      menu b T (eqFam T).eq hbK hbKc t ht
  obtain ⟨-, hsettle, hfund, hprice, hspend, hYpos, hsimplex, -,
    -, -, -, -, hclear, -, -, hsuccK, hsuccKc, hsuccX⟩ :=
    DeterministicEndogenousEquilibrium.same_tuple_legs par V menu b
      T (eqFam T) hbK hbKc t ht
  obtain ⟨hinvest, -, hpriced⟩ :=
    IssuanceSettlement.settled_is_invest Ve hl E t
  obtain ⟨hpriceγ, hsoutput, hpos⟩ :=
    IssuanceSettlement.settlement_derived Ve hl E t
  have hsavings : EndogenousDateConsistency.savingsAt par
        ((eqFam T).eq.state t) ((eqFam T).eq.sel t)
      = ∑ i, par.μ i
          * (EndogenousIncomeExpenditureSaving.marginalSavingRate
              (par.βi i)
              (EndogenousDateConsistency.goodsReturn par
                ((eqFam T).eq.state t) ((eqFam T).eq.sel t).L)
            * EndogenousIncomeExpenditureSaving.incomeOf par
                ((eqFam T).eq.state t).toDynamicState
                ((eqFam T).eq.sel t).L
                (EndogenousDateConsistency.computeQty par
                  ((eqFam T).eq.state t) ((eqFam T).eq.sel t).L)
                ((eqFam T).eq.sel t).D i) := by
    unfold EndogenousDateConsistency.savingsAt
      EndogenousIncomeExpenditureSaving.savingsAgg
    apply Finset.sum_congr rfl
    intro i _
    rw [(hbind.income_saving i).2]
  exact ⟨hbind, hsavings, hbind.aggregate_saving_nonneg, hfund,
    hsettle, hprice, hclear, hspend, hYpos, hsimplex, hsuccX,
    hsuccK, hsuccKc, hinvest, hpriceγ, hsoutput, hpos, hpriced,
    (hid T (eqFam T) (heq0 T) t ht).trans hsettle⟩

/-- **NEGATIVE.** Empty amendment and access menus empty the
governed product at every signal (Stage 1325
`governedBR_empty_menu`): institutions cannot be adjoined to the
finite-horizon headline for free. -/
theorem governed_product_empty_menu_NEGATIVE {κ J ι : Type*}
    [Fintype κ] [DecidableEq κ] [Fintype J] [Fintype ι]
    (w : κ → ℝ)
    (r : ContractGovernanceCorrespondence.RuleSpace κ)
    (cpar : EquilibriumCorrespondenceRegularity.CanonicalParameters
      J ι)
    (s : EquilibriumCorrespondenceRegularity.Signal J) :
    EquilibriumCorrespondenceRegularity.governedBR κ ∅ ∅ w r cpar s
      = ∅ :=
  EquilibriumCorrespondenceRegularity.governedBR_empty_menu κ w r
    cpar s

/-- **Non-vacuity witness.** Stage 1321 `deterministic_witness`
inhabits the equilibrium tuple at concrete coordinates with its
settlement, simplex and unit-cost price legs. -/
theorem witness_concrete :
    ∃ (par : DynamicComputeEquilibriumState.ComputeEquilibriumParams
          (Fin 1) (Fin 1) (Fin 1))
      (menu : GovernanceFeedbackAndAmendment.GovernanceMenu (Fin 1))
      (b : InvariantDomainAndTruncation.DomainBounds)
      (s0 : ESCBookBudgetDynamics.EndogenousState (Fin 1) Unit
        (Fin 1))
      (sel : EndogenousDateConsistency.DerivedSelection (Fin 1))
      (eq : DeterministicEndogenousEquilibrium.DeterministicEquilibrium
        (P := Unit) par menu b 1),
      eq.eq.state 0 = s0 ∧
      DeterministicEndogenousEquilibrium.settlementCash par
            (eq.eq.state 0) (eq.eq.sel 0)
        = DeterministicEndogenousEquilibrium.investmentCash par
            (eq.eq.state 0) (eq.eq.sel 0) ∧
      VotedOwnership.Simplex (eq.eq.state 0).x ∧
      eq.eq.price 0 = JointComputeFactorChoice.unitCost par.q par.a ∧
      sel.L = 1 / 4 ∧
      EndogenousDateConsistency.computeQty par s0 sel.L = 1 ∧
      EndogenousDateConsistency.outputAt par s0 sel = 4 ∧
      s0.K = 1 ∧ s0.Kc = 1 := by
  obtain ⟨par, -, menu, b, s0, sel, eq, hstate0, hsettle, hsimplex,
    hprice, hL, hCqty, hY, hK, hKc⟩ :=
    DeterministicEndogenousEquilibrium.deterministic_witness
  exact ⟨par, menu, b, s0, sel, eq, hstate0, hsettle, hsimplex,
    hprice, hL, hCqty, hY, hK, hKc⟩

end FiniteHorizonJointEquilibrium

#print axioms FiniteHorizonJointEquilibrium.finite_horizon_joint_equilibrium
#print axioms FiniteHorizonJointEquilibrium.governed_product_empty_menu_NEGATIVE
#print axioms FiniteHorizonJointEquilibrium.witness_concrete
