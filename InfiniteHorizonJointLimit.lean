/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Shehzad Ahmed
-/
import InfiniteReproducingEconomy
import UniformFiniteHorizonBounds
import TransversalityNoBubble
import FiniteToInfinite
import HouseholdOptimalityBinding

/-!
# Infinite-horizon joint limit (Stage 1648)

Roadmap Joint Endogenous Equilibrium 1617--1666, Stage 1648:
`InfiniteHorizonJointLimit`. Separate draft; not integrated into
the formal library and not published. Classified COMPOSE by the
overlap audit: diagonal-limit machinery (Stage 1327), the
finite-to-infinite limit (Stage 1271), the infinite reproducing
economy with its same-tuple legs and viability criterion
(Stage 1331) and derived transversality (Stage 1272, folded from
dropped Stage 1633) all exist separately. The new join is
preservation in the limit: the Stage 1318 household binding
package and the derived aggregate saving formula, proved at
finite horizons, are transported to every date of the infinite
path through the finite restrictions of Stage 1331, and held in
one statement with the same-tuple legs, transversality derived
from bounded holdings, the diagonal subsequence of the truncated
finite family identified with the limit capital, the Stage 1271
coherent finite family converging componentwise to an infinite
equilibrium identified with this path, and the Stage 1331
viability criterion. No state, selection, kernel, saving concept
or transversality notion is redefined.

**What is derived, and what is not.** At every date of the
infinite path the binding package holds and aggregate saving is
the mass-weighted sum of derived type saving: both are read at
horizon `t + 1` on the finite restriction, whose state and
selection paths are literally the infinite paths (Stage 1331
fields), so preservation is transport, not a new limit argument
for the household block. Domain membership, derived regime,
literal consistency, clearing at the unit-cost price, the
spending identity, simplex shares and both accumulation legs
with the ownership successor hold at the same dates
(Stage 1331 `same_tuple_legs`). Transversality for every type
and for the claim itself is derived from simplex-bounded
holdings and geometric discounting, at the corner as in the
interior (Stage 1272 `tvc_derived`); the bubble NEGATIVE below
is the boundary when bounded positions are dropped. The
truncated finite family's capital has a diagonal subsequence
converging at every date to the infinite path's capital
(Stage 1327). What remains supplied is named: the infinite
reproducing economy `E` itself, carrying Stage 1276 assumptions
with their stationary tuple, basin and three interface
hypotheses; the good set, its closure and the selection rule
Stage 1271 coherence is quantified over; membership of the
initial infinite state in that good set; and the identification
of the Stage 1271 limit with `E.inf`, which is a uniqueness
assertion no landed stage proves -- coherence across selection
rules is false in general (Stage 1271 `selection_dependence`).
Uniform convergence in date, price formation beyond the
unit-cost pin, derivation of `e.s`, `e.κ`, `e.m` in the
Stage 1024 economy and Euler supergradient existence are not
claimed.

**Supplied vs derived.**

| Object | Status in this stage |
| --- | --- |
| Infinite reproducing economy `E`: Stage 1276 assumptions `E.A` (parameters including `par.s`, `par.κ`, `par.m`, validity, menu, bounds, floors, stationary tuple, basin), infinite path, finite restrictions, interface hypotheses | Supplied structure; its same-tuple and viability content is Stage 1331 |
| Good set `Good`, closure `hGood`, selection rule `rule`, initial membership `hs0 : E.inf.state 0 ∈ Good` | Supplied (Stage 1271); coherence is conditional on the rule |
| Identification `hid`: every Stage 1271 infinite limit from `E.inf.state 0` has state and selection paths equal to `E.inf` | Supplied hypothesis; uniqueness across rules is not derived and is false without it |
| Retained earnings, distribution, issuance rate and used rule coordinates along the path | Supplied selection coordinates |
| Binding package at every infinite date; aggregate saving as mass-weighted derived type saving, non-negative | Derived here by transport from Stage 1318 at horizon `t + 1` through Stage 1331 finite restrictions |
| Domain, regime, consistency, clearing, unit-cost price, spending identity, simplex, successor shares, both accumulations at every infinite date | Derived (Stage 1331 `same_tuple_legs`) |
| Household transversality every type; claim transversality | Derived (Stage 1272 `tvc_derived`, folded Stage 1633); bounded holdings are the mechanism, see NEGATIVE |
| Diagonal subsequence of truncated finite capital converging datewise to infinite capital | Derived (Stage 1327 `truncated_diagonal_limit` on `E.finite`, agreement from Stage 1331 fields) |
| Coherent finite family from `E.inf.state 0`, projection agreement, componentwise convergence to the identified infinite path | Derived (Stage 1271 `finite_to_infinite_limit`, conditional on `hid` for the identification) |
| Viability criterion quantified over budgets: forever viability iff clearing, bounded cumulative shortfall, solvent cumulative cash, reserve inside cash | Derived (Stage 1331 `viability_criterion`); joining a budget to the dated stocks is not asserted there or here |
| Derivation of `E`, of good-set closure, of `hid`, of `e.s`, `e.κ`, `e.m`; uniform-in-date convergence; supergradients | Not claimed; Stages 1630, 1634, 1656 |

**NEGATIVE.** `bubble_without_bounded_positions_NEGATIVE`: at
discount `1 / 2` a positive zero-dividend price path satisfies
the Euler pricing equation at every date and violates
transversality, while with transversality imposed the same
claim is worth zero (Stage 1272 `bubble_without_tvc`).
Transversality in the headline is therefore exactly as strong
as the bounded-holdings domain that derives it; dropping the
domain reopens the bubble.

**Non-vacuity.** `witness_concrete` reuses Stage 1331
`infinite_reproducing_witness`: an infinite reproducing economy
exists at concrete stationary coordinates (labour `1 / 4`,
capitals `1`, compute quantity `1`, output `4`) whose finite
restrictions equal its infinite path at every horizon and date.
The good set, selection rule, initial membership and
identification `hid` are not witnessed there and remain
supplied.

**Status: PARTIAL (COMPOSE).** The infinite-horizon limit
preserves the derived household block, the same-tuple legs,
transversality and viability in the conditional form tabled
above, with diagonal and coherent-family convergence to the
identified path. This is not an unconditional infinite-horizon
joint equilibrium in the Stage 1024 economy: `E`, the selection
rule and the limit identification remain supplied exactly as
tabled, and the capstone label waits on Stages 1630 and 1634.
-/

namespace InfiniteHorizonJointLimit

/-- **Headline (COMPOSE, PARTIAL).** For an infinite reproducing
economy `E`, a supplied good set and selection rule containing
its initial state, and the named identification of Stage 1271
limits with `E.inf`: at every date of the infinite path the
household binding package holds, aggregate saving is the
mass-weighted sum of derived type saving and is non-negative,
and domain, regime, consistency, clearing at unit cost, the
spending identity, simplex shares, successor shares and both
accumulations hold at the same tuple; transversality holds for
every type and for the claim; the truncated finite capital
family has a diagonal subsequence converging at every date to
the infinite capital; a coherent finite family from the initial
state agrees in projection with, and converges componentwise
to, the identified infinite path; and the viability criterion
holds quantified over budgets. -/
theorem infinite_horizon_joint_limit {I κ J P : Type*}
    [Fintype I] [DecidableEq I] [Fintype κ] [Fintype J]
    [DecidableEq J] [Nonempty I] [Nonempty J]
    (E : InfiniteReproducingEconomy (I := I) (κ := κ) (J := J)
      (P := P))
    (Good : Set (ESCBookBudgetDynamics.EndogenousState I P J))
    (hGood : EndogenousFiniteHorizonExistence.GoodStates E.A.par
      E.A.menu E.A.b Good)
    (rule : FiniteToInfinite.SelectionRule E.A.par E.A.b Good)
    (hs0 : E.inf.state 0 ∈ Good)
    (hid : ∀ inf : FiniteToInfinite.InfiniteEndogenousEquilibrium
          (P := P) E.A.par E.A.menu E.A.b,
        inf.state 0 = E.inf.state 0 →
          inf.state = E.inf.state ∧ inf.sel = E.inf.sel) :
    (∀ t : ℕ,
      HouseholdOptimalityBinding.Binding E.A.par (E.inf.state t)
          (E.inf.sel t) ∧
      EndogenousDateConsistency.savingsAt E.A.par (E.inf.state t)
            (E.inf.sel t)
        = ∑ i, E.A.par.μ i
            * (EndogenousIncomeExpenditureSaving.marginalSavingRate
                (E.A.par.βi i)
                (EndogenousDateConsistency.goodsReturn E.A.par
                  (E.inf.state t) (E.inf.sel t).L)
              * EndogenousIncomeExpenditureSaving.incomeOf E.A.par
                  (E.inf.state t).toDynamicState (E.inf.sel t).L
                  (EndogenousDateConsistency.computeQty E.A.par
                    (E.inf.state t) (E.inf.sel t).L)
                  (E.inf.sel t).D i) ∧
      0 ≤ EndogenousDateConsistency.savingsAt E.A.par
          (E.inf.state t) (E.inf.sel t) ∧
      E.inf.state t
        ∈ InvariantDomainAndTruncation.InvariantStates (P := P)
            E.A.par E.A.menu E.A.b ∧
      EndogenousDateConsistency.DerivedRegime E.A.par E.A.b
          (E.inf.state t) (E.inf.sel t) ∧
      FiniteHorizonComputeEquilibriumExistence.DateConsistency
          E.A.par
          (InvariantDomainAndTruncation.truncationOf E.A.par E.A.b)
          (EndogenousDateConsistency.ctxOf E.A.par (E.inf.state t)
            (E.inf.sel t))
          (E.inf.state t).toDynamicState ∧
      ComputeMarketClearingMap.ClearingSelection E.A.par
        (InvariantDomainAndTruncation.truncationOf E.A.par E.A.b)
        (EndogenousDateConsistency.ctxOf E.A.par (E.inf.state t)
          (E.inf.sel t))
        (E.inf.state t).toDynamicState (E.inf.price t) ∧
      E.inf.price t
        = JointComputeFactorChoice.unitCost E.A.par.q E.A.par.a ∧
      E.A.par.θ * EndogenousDateConsistency.expenditureAt E.A.par
            (E.inf.state t) (E.inf.sel t)
        = E.A.par.γ * EndogenousDateConsistency.outputAt E.A.par
            (E.inf.state t) (E.inf.sel t) ∧
      VotedOwnership.Simplex (E.inf.state t).x ∧
      (E.inf.state (t + 1)).x
        = ConstrainedShares.stepK (E.inf.sel t).γi
            (E.inf.sel t).lamUsed E.A.par.κ (E.inf.state t).x ∧
      (E.inf.state (t + 1)).K
        = (1 - E.A.par.δ) * (E.inf.state t).K
          + (E.inf.sel t).alloc ∧
      (E.inf.state (t + 1)).Kc
        = (1 - DynamicComputeEquilibriumState.outflowRate E.A.par)
            * (E.inf.state t).Kc
          + FundingPortfolioAndGoodsClosure.invCOf E.A.par.ph
              (FundingPortfolioAndGoodsClosure.fundsOf
                (EndogenousDateConsistency.savingsAt E.A.par
                  (E.inf.state t) (E.inf.sel t))
                (E.inf.sel t).retained)
              (E.inf.sel t).alloc) ∧
    ((∀ i : I, TransversalityNoBubble.HouseholdTVC E.A.par
        E.A.menu E.A.b E.inf i) ∧
      ∀ i : I, FiatNoBubble.TVC
        (TransversalityNoBubble.sdfOf E.A.par i)
        (TransversalityNoBubble.claimPrice E.A.par E.A.menu E.A.b
          E.inf)) ∧
    (∃ (φ : ℕ → ℕ) (L : ℕ → ℝ), StrictMono φ ∧
      ∀ t : ℕ,
        Filter.Tendsto
          (fun n : ℕ =>
            if t ≤ φ n then ((E.finite (φ n)).state t).K
            else E.A.b.Kmin)
          Filter.atTop (nhds (L t)) ∧
        L t = (E.inf.state t).K) ∧
    (∃ (eq : ∀ T : ℕ,
          EndogenousFiniteHorizonExistence.EndogenousEquilibrium
            (P := P) E.A.par E.A.menu E.A.b T)
        (inf : FiniteToInfinite.InfiniteEndogenousEquilibrium
          (P := P) E.A.par E.A.menu E.A.b),
      inf.state 0 = E.inf.state 0 ∧
      inf.state = E.inf.state ∧ inf.sel = E.inf.sel ∧
      (∀ (T t : ℕ), t ≤ T →
        FiniteToInfinite.projState ((eq T).state t)
          = FiniteToInfinite.projState (inf.state t)) ∧
      ∀ t : ℕ,
        Filter.Tendsto (fun T : ℕ => ((eq T).state t).K)
          Filter.atTop (nhds (inf.state t).K) ∧
        Filter.Tendsto (fun T : ℕ => ((eq T).state t).Kc)
          Filter.atTop (nhds (inf.state t).Kc) ∧
        Filter.Tendsto
          (fun T : ℕ => ((eq T).state t).stocks.cash)
          Filter.atTop (nhds (inf.state t).stocks.cash) ∧
        Filter.Tendsto
          (fun T : ℕ => ((eq T).state t).stocks.reserve)
          Filter.atTop (nhds (inf.state t).stocks.reserve) ∧
        Filter.Tendsto (fun T : ℕ => ((eq T).state t).x)
          Filter.atTop (nhds (inf.state t).x) ∧
        Filter.Tendsto (fun T : ℕ => ((eq T).state t).ℓ)
          Filter.atTop (nhds (inf.state t).ℓ) ∧
        Filter.Tendsto
          (fun T : ℕ => ((eq T).state t).stocks.serviceable)
          Filter.atTop (nhds (inf.state t).stocks.serviceable)) ∧
    ∀ (bud : ComputeFirmBudgetPath.Budget)
        (Kc I' δw δr δo : ℕ → ℝ) (Clearing : ℕ → Prop)
        (Bnd : ℝ),
      (∀ t : ℕ, Kc (t + 1)
        = (1 - (δw t + δr t + δo t)) * Kc t + I' t) →
      (ViabilityForever.ViableForever bud Kc I' δw δr δo
          Clearing Bnd ↔
        (∀ t : ℕ, Clearing t) ∧
        (∀ t : ℕ, ∑ s ∈ Finset.range t,
            ComputeReplacementPolicy.shortfall Kc I' δw δr δo s
          ≤ Kc 0 - Bnd) ∧
        (∀ t : ℕ, 0 ≤ bud.cash0
          + ∑ s ∈ Finset.range t, bud.net s) ∧
        ∀ t : ℕ, bud.reserve t ≤ bud.cash t) := by
  have hagree : ∀ (T t : ℕ), t ≤ T →
      FiniteToInfinite.projState ((E.finite T).state t)
        = FiniteToInfinite.projState (E.inf.state t) := by
    intro T t _
    rw [E.finite_state T]
  obtain ⟨eq, inf, hinf0, hagree1271, hconv⟩ :=
    FiniteToInfinite.finite_to_infinite_limit E.A.par E.A.V
      E.A.menu E.A.b Good hGood rule (E.inf.state 0) hs0 E.A.hbK
      E.A.hbKc
  obtain ⟨hstate_id, hsel_id⟩ := hid inf hinf0
  refine ⟨?_, TransversalityNoBubble.tvc_derived E.A.par E.A.V
      E.A.menu E.A.b E.inf,
    UniformFiniteHorizonBounds.truncated_diagonal_limit E.A.par
      E.A.menu E.A.b E.finite E.inf hagree,
    ⟨eq, inf, hinf0, hstate_id, hsel_id, hagree1271, hconv⟩,
    (InfiniteReproducingEconomy.viability_criterion E).1⟩
  intro t
  obtain ⟨hbind_fin, -, -, -⟩ :=
    HouseholdOptimalityBinding.equilibrium_household_binding
      E.A.par E.A.V E.A.menu E.A.b (t + 1) (E.finite (t + 1))
      E.A.hbK E.A.hbKc t (Nat.lt_succ_self t)
  have hbind : HouseholdOptimalityBinding.Binding E.A.par
      (E.inf.state t) (E.inf.sel t) := by
    simpa [E.finite_state (t + 1), E.finite_sel (t + 1)]
      using hbind_fin
  obtain ⟨hdom, hregime, hcons, hclear, hprice, -, hspend, -,
    -, -, -, hsuccK, hsuccKc, hsuccX, hsimplex, -, -⟩ :=
    InfiniteReproducingEconomy.same_tuple_legs E t
  have hsavings : EndogenousDateConsistency.savingsAt E.A.par
        (E.inf.state t) (E.inf.sel t)
      = ∑ i, E.A.par.μ i
          * (EndogenousIncomeExpenditureSaving.marginalSavingRate
              (E.A.par.βi i)
              (EndogenousDateConsistency.goodsReturn E.A.par
                (E.inf.state t) (E.inf.sel t).L)
            * EndogenousIncomeExpenditureSaving.incomeOf E.A.par
                (E.inf.state t).toDynamicState (E.inf.sel t).L
                (EndogenousDateConsistency.computeQty E.A.par
                  (E.inf.state t) (E.inf.sel t).L)
                (E.inf.sel t).D i) := by
    unfold EndogenousDateConsistency.savingsAt
      EndogenousIncomeExpenditureSaving.savingsAgg
    apply Finset.sum_congr rfl
    intro i _
    rw [(hbind.income_saving i).2]
  exact ⟨hbind, hsavings, hbind.aggregate_saving_nonneg, hdom,
    hregime, hcons, hclear, hprice, hspend, hsimplex, hsuccX,
    hsuccK, hsuccKc⟩

/-- **NEGATIVE.** Without bounded positions the bubble clears:
a positive zero-dividend price path at discount `1 / 2` meets
Euler pricing at every date and violates transversality, while
transversality imposed forces the claim to zero (Stage 1272
`bubble_without_tvc`). -/
theorem bubble_without_bounded_positions_NEGATIVE :
    FiatNoBubble.Prices (fun t => (1 / 2 : ℝ) ^ t)
        (fun t => (1 : ℝ) * (1 / 2 : ℝ)⁻¹ ^ t) (fun _ => 0) ∧
    ¬ FiatNoBubble.TVC (fun t => (1 / 2 : ℝ) ^ t)
        (fun t => (1 : ℝ) * (1 / 2 : ℝ)⁻¹ ^ t) ∧
    ∀ p : ℕ → ℝ,
      FiatNoBubble.Prices (fun t => (1 / 2 : ℝ) ^ t) p
          (fun _ => 0) →
        FiatNoBubble.TVC (fun t => (1 / 2 : ℝ) ^ t) p →
        ∀ t, p t = 0 := by
  obtain ⟨hprices, hnotvc, -, hzero⟩ :=
    TransversalityNoBubble.bubble_without_tvc
      (β := (1 / 2 : ℝ)) (p0 := (1 : ℝ))
      (by norm_num) (by norm_num) (by norm_num)
  exact ⟨hprices, hnotvc, hzero⟩

/-- **Non-vacuity witness.** Stage 1331
`infinite_reproducing_witness` inhabits the infinite economy at
concrete stationary coordinates, finite restrictions equal to
the infinite path at every horizon and date. -/
theorem witness_concrete :
    ∃ E : InfiniteReproducingEconomy (I := Fin 1) (κ := Fin 1)
        (J := Fin 1) (P := Unit),
      E.A.st.sel.L = 1 / 4 ∧ E.A.st.sStar.K = 1 ∧
      E.A.st.sStar.Kc = 1 ∧
      EndogenousDateConsistency.computeQty E.A.par E.A.st.sStar
          E.A.st.sel.L = 1 ∧
      EndogenousDateConsistency.outputAt E.A.par E.A.st.sStar
          E.A.st.sel = 4 ∧
      ∀ (T t : ℕ), (E.finite T).state t = E.inf.state t ∧
        (E.finite T).sel t = E.inf.sel t ∧
        (E.finite T).price t = E.inf.price t := by
  obtain ⟨E, hL, hK, hKc, hCqty, hY, hfinite, -, -, -, -, -⟩ :=
    InfiniteReproducingEconomy.infinite_reproducing_witness
  exact ⟨E, hL, hK, hKc, hCqty, hY, hfinite⟩

end InfiniteHorizonJointLimit

#print axioms InfiniteHorizonJointLimit.infinite_horizon_joint_limit
#print axioms InfiniteHorizonJointLimit.bubble_without_bounded_positions_NEGATIVE
#print axioms InfiniteHorizonJointLimit.witness_concrete
