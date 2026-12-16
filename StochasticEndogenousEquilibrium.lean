/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import StochasticCapstone
import IncompleteMarketsComputeGE
import StochasticComputeSolvency
import StochasticOwnershipLimit
import CRRAMultiplicity

/-!
# Stochastic endogenous equilibrium (Stage 1336)

Milestone 4 (stochastic closure), target 1336. The base is three capstone
assemblies that do not yet share one economy: Stage 1196
(`StochasticProductiveComputeGE`, restricted log worker-owner economy under
finite Markov shocks), Stage 1200 (`IncompleteMarketsComputeGE`, restricted
claim markets clearing beside spot clearing, price indeterminacy for untraded
state risk), and Stage 1284 (`StochasticCapstone`, general CRRA under shocks:
finite-state existence on a truncated state-price domain, context derived from
choices statewise, infinite-horizon dated equilibrium, invariant grid law,
ownership luck, Stage 1283 scalar zeros). The gap named for this stage is one
stochastic economy joining shocks, clearing, ownership and reserves, with
general-equilibrium price multiplicity at curvature `σ > 1` OPEN after the
Stage 1283 downgrade.

**Route.** `JoinedEconomy` is that one package, stated honestly: the Stage
1284 `Assumptions` object carries the dated CRRA economies and kernels,
validity, uniform bound, canonical parameters, menu, domain bounds, per-state
derived selection and regimes, and grid data; beside it, at the same state
type `S` and household type `I`, sit a reserve law, reserve cash on histories
and by state with its link, state-contingent ownership returns and initial
shares on the simplex, a reserve blend weight `lam`, and a reserve floor.
Every field is supplied and named; no field is a conclusion.
`JoinedConclusion` is the joined statement over that package, and
`stochastic_endogenous_equilibrium` derives it leg by leg: shocks and validity
at every date; clearing state prices at date zero with pathwise consistency
and a derived clearing selection in every state; infinite-horizon equilibrium
with uniform bounds; invariant grid law with mean bound; next ownership shares
on the simplex in every state; the reserve solvency quantifier chain; two
distinct scalar excess-demand zeros with non-canonical selection; and the
adequacy implication, adequacy itself not assumed. Ownership and reserve legs
are derived here from package fields (Stage 1282 share map, Stage 1192
implication chain); the rest are Stage 1284's, cited in landed form, not
re-proved.

**Supplied vs derived.** Supplied: everything inside the Stage 1284
assumptions (dated economies, kernels, validity, uniform bound, per-state
domain membership with successor adequacy, regimes, grid projection), the
reserve law, cash paths and link, ownership returns and initial shares, blend
weight and floor, and adequacy as an implication antecedent. The coupling is
only the shared index types `S` and `I`: reserve cash is not derived from
dated-economy budgets, ownership returns are not derived from clearing prices
or dividends, and the reserve law is not identified with the grid law or any
kernel row. Deriving those couplings is the remaining content of the target
and is not claimed. Derived here: the joined conclusion and its leg
extractions, ownership simplex preservation and the equal-returns freeze
inside the package, the reserve quantifier chain and blend accounting,
worst-run reserve sizing in joined form, and the NEGATIVE bundle below.

**Results.**

* `JoinedEconomy`, `nextShares`, `blendedReserve`, `JoinedConclusion`: the
  package and the joined statement.
* `shocks_and_validity_readback`, `clearing_leg`, `infinite_and_grid_leg`:
  shock, clearing, infinite-horizon and stationary-law legs of the package
  (Stage 1284).
* `ownership_next_simplex`, `ownership_equal_returns_frozen`: ownership shares
  stay on the simplex state by state, and equal realised returns freeze them
  (Stage 1282).
* `reserve_quantifier_chain`, `reserve_blend_accounting`,
  `reserve_worst_run_sizing`: pathwise, law and expected reserve solvency
  chained (Stage 1192); blend weight accounting against the floor; reserve
  sized by the worst cumulative prefix deficit, not the mean.
* `stochastic_endogenous_equilibrium` (headline),
  `floor_inessential_extracted`: the joined conclusion, and floor-inessential
  clearing at every date under supplied adequacy (Stage 1278 via Stage 1284).
* NEGATIVEs: `negative_zeros_not_equilibria` (two scalar zeros at `σ = 2`,
  Walras gap `p / 2 > 0` at each, selection not canonical; equilibrium
  multiplicity OPEN, Stage 1283); `negative_sigma_threshold` (share rising in
  price for `σ > 1`, invariant at `σ = 1`, excess-demand sign pattern `+ -
  +`); `negative_expected_reserve_not_pathwise` (expected and law reserve
  solvency do not give pathwise solvency, insolvent mass `1 / 2`, Stage 1192
  via Stage 1196); `negative_price_indeterminacy` (traded claim prices do not
  determine untraded state-risk prices, Stage 1200);
  `negative_luck_concentrates` (equal-start ownership concentrates on every
  realised path, expected shares frozen, any floor above `1 / 3` violated,
  Stage 1282).
* `deterministic_regression`: identity kernel recovers evaluation and the
  deterministic shape; Stage 1284's deterministic and governed witnesses stand
  unchanged.
* `acceptance_tests`: quantified headline legs in landed form.
* `joined_witness`: non-vacuity; see its doc comment.

**Built on.** Stage 1284 (`Assumptions`, `stochastic_crra_capstone`,
`floor_inessential_of_adequacy`, `deterministic_regression`,
`capstone_witness`, `no_complete_stochastic_claim`); Stage 1278 via Stage 1284
(`Economy`, `Valid`, `aggregateExcessDemand`,
`stochastic_crra_equilibrium_exists`, `witnessEconomy`); Stage 1279 via Stage
1284 (`PathwiseConsistent`, `ctxOfStochastic`); Stage 1280 via Stage 1284
(`InfiniteEquilibrium`); Stage 1281 via Stage 1284 (`gridKernel`); Stage 1282
(`returnStep`, `luckReturns`, `luckStart`, `share_map_stochastic_simplex`,
`equal_returns_frozen`, `luck_concentrates`, `expected_share_frozen`,
`floor_blocks_luck`); Stage 1283 (`exhibitExcess`, `goodsExcess`,
`multiplicity_exhibit`, `walras_gap`, `sigma_threshold`,
`selection_not_canonical`, `multiplicity_witness`); Stage 1192
(`PathwiseSolvent`, `LawSolvent`, `ExpectedSolvent`, `insolventMass`,
`implication_chain`, `budgetOf`, `reserve_sizing_worst_run`,
`expected_solvent_not_pathwise`, `law_solvent_not_pathwise`); Stage 1196
(`no_complete_stochastic_economy_claim`, retained through Stage 1284); Stage
1200 (`price_indeterminacy_real`). All citations with section-implicit
parameters supply named arguments.

**Status: PARTIAL.** One package and one joined conclusion are proved, but the
couplings that would make it one economy in the strong sense remain supplied
or open: reserve cash, ownership returns and the reserve law are package
fields at shared index types, not derived from budgets, dividends or kernels;
clearing is on the truncated state-price domain with adequacy supplied as an
antecedent; the invariant law is on a finite grid with a supplied projection,
the continuum capital law OPEN; dated economies carry no intertemporal budget
linkage across dates; and general-equilibrium price multiplicity at `σ > 1` is
OPEN — the two Stage 1283 zeros are not equilibria, by the Walras gap.

**Not claimed.** Equilibrium price multiplicity or uniqueness at any
curvature; canonical selection among equilibria or zeros; continuum invariant
law on `ℝ`; pathwise reserve solvency from expected or law solvency; insurance
of wage risk by ownership; identification of reserve cash, ownership returns
or the reserve law with budget, dividend or kernel objects of the dated
economies; stochastic governance joined to clearing; any number about a real
economy.
-/

noncomputable section

open DynamicComputeEquilibriumState
open EndogenousDateConsistency

namespace StochasticEndogenousEquilibrium

variable {S I κ J P SG G : Type*} [Fintype S] [Nonempty S]
  [Fintype I] [DecidableEq I] [Fintype κ] [Fintype J]
  [DecidableEq J] [Nonempty I] [Nonempty J] [Fintype SG]
  [Nonempty SG] [Fintype G] [Nonempty G] [DecidableEq G]

/-- **The joined stochastic economy package.** The Stage 1284
assumptions (dated CRRA economies with kernels and validity,
uniform bound, canonical parameters, menu, domain bounds,
per-state derived selection and regimes, grid data) beside, at
the same state and household types, a reserve law, reserve cash
on histories and by state with its link, state-contingent
ownership returns and initial shares, a reserve blend weight
`lam` in `[0, 1]`, and a nonnegative reserve floor. Every field
is supplied; the coupling between the reserve and ownership
fields and the dated economies is the shared index types only,
named here rather than derived. Each field carries its own type
on its own line. -/
structure JoinedEconomy (S I κ J P SG G : Type*) [Fintype S]
    [Nonempty S] [Fintype I] [DecidableEq I] [Fintype κ]
    [Fintype J] [DecidableEq J] [Nonempty I] [Nonempty J]
    [Fintype SG] [Nonempty SG] [Fintype G] [Nonempty G]
    [DecidableEq G] where
  cap : StochasticCapstone.Assumptions S I κ J P SG G
  mu : S → ℝ
  mu_law : MarkovStationary.Law mu
  cash : (ℕ → S) → ℕ → ℝ
  cashState : S → ℝ
  cash_link : ∀ s : S, ∃ h t, cashState s = cash h t
  returns : S → I → ℝ
  shares : I → ℝ
  shares_simplex : VotedOwnership.Simplex shares
  returns_pos : ∀ (s : S) (i : I), 0 < returns s i
  denom_pos : ∀ s : S, 0 < ∑ i : I, shares i * returns s i
  lam : ℝ
  lam_nonneg : 0 ≤ lam
  lam_le_one : lam ≤ 1
  reserveFloor : ℝ
  reserveFloor_nonneg : 0 ≤ reserveFloor

#print axioms StochasticEndogenousEquilibrium.JoinedEconomy

/-- Next-period ownership shares in state `s`: the Stage 1282
stochastic share map at the package's realised returns. -/
def nextShares (E : JoinedEconomy S I κ J P SG G) (s : S) :
    I → ℝ :=
  StochasticOwnershipLimit.returnStep (E.returns s) E.shares

#print axioms StochasticEndogenousEquilibrium.nextShares

/-- Blended reserve in state `s`: weight `lam` on realised state
cash, weight `1 - lam` on the reserve floor. Accounting object
only; no optimality or funding claim is attached. -/
def blendedReserve (E : JoinedEconomy S I κ J P SG G) (s : S) :
    ℝ :=
  E.lam * E.cashState s + (1 - E.lam) * E.reserveFloor

#print axioms StochasticEndogenousEquilibrium.blendedReserve

/-- **The joined conclusion over one package.** Shocks and
validity at every date; date-zero clearing with pathwise
consistency and a derived clearing selection in every state;
infinite-horizon equilibrium with uniform bounds; invariant grid
law with mean bound; next ownership shares on the simplex in
every state; the reserve solvency quantifier chain; two distinct
scalar excess-demand zeros; non-canonical selection; and adequacy
at every date implying floor-inessential clearing at every date,
adequacy not assumed. Pathwise, in-expectation and
stationary-law legs are kept distinct. -/
def JoinedConclusion (E : JoinedEconomy S I κ J P SG G) : Prop :=
  (∀ t : ℕ, StochasticEconomy.Stochastic (E.cap.E t).P
      ∧ (∀ i : I, 0 < (E.cap.E t).σ i ∧ 0 < (E.cap.E t).θ i
          ∧ (E.cap.E t).θ i < 1)
      ∧ 0 < (E.cap.E t).qmin)
    ∧ ((∃ q : ↥(MaximumTheorem.simplex S),
          ∃ x ∈ StochasticFiniteCRRA.aggregateExcessDemand
              (E.cap.E 0) q,
            (∀ s : S, x s ≤ 0)
              ∧ ((∀ s : S, (E.cap.E 0).qmin < q.1 s)
                ∨ (∃ s : S, q.1 s ≤ (E.cap.E 0).qmin)))
        ∧ StochasticContextFromChoices.PathwiseConsistent
            E.cap.par E.cap.b E.cap.sd
        ∧ ∀ s : S,
            ComputeMarketClearingMap.ClearingSelection E.cap.par
              (InvariantDomainAndTruncation.truncationOf E.cap.par
                E.cap.b)
              (StochasticContextFromChoices.ctxOfStochastic
                E.cap.par E.cap.sd s)
              (E.cap.sd.state s).toDynamicState
              (JointComputeFactorChoice.unitCost E.cap.par.q
                E.cap.par.a))
    ∧ (∃ eq : StochasticCRRAInfinite.InfiniteEquilibrium
          E.cap.E,
        (∀ (t : ℕ) (s : S), 0 ≤ eq.q t s ∧ eq.q t s ≤ 1)
          ∧ ∀ (t : ℕ) (s : S),
            |eq.x t s| ≤ 2 * (Fintype.card I : ℝ) * E.cap.B)
    ∧ (∃ nu : SG × G → ℝ, MarkovStationary.Law nu
        ∧ InvariantLaws.Stationary
            (ComputeCapitalInvariantLaw.gridKernel E.cap.tech
              E.cap.policy E.cap.grid) nu
        ∧ ∀ B' : ℝ, (∀ g : G, |E.cap.grid.point g| ≤ B') →
            |∑ a : SG × G, nu a * E.cap.grid.point a.2| ≤ B')
    ∧ (∀ s : S, VotedOwnership.Simplex (nextShares E s))
    ∧ ((StochasticComputeSolvency.PathwiseSolvent E.cash →
          StochasticComputeSolvency.LawSolvent E.mu E.cashState)
        ∧ (StochasticComputeSolvency.LawSolvent E.mu E.cashState →
            StochasticComputeSolvency.ExpectedSolvent E.mu
              E.cashState)
        ∧ (StochasticComputeSolvency.LawSolvent E.mu E.cashState →
            StochasticComputeSolvency.insolventMass E.mu
              E.cashState = 0))
    ∧ (∃ p₁ p₂ : ℝ, 0 < p₁ ∧ 0 < p₂ ∧ p₁ ≠ p₂
        ∧ CRRAMultiplicity.exhibitExcess p₁ = 0
        ∧ CRRAMultiplicity.exhibitExcess p₂ = 0)
    ∧ (¬ ∃! p : ℝ, 0 < p ∧ CRRAMultiplicity.exhibitExcess p = 0)
    ∧ ((∀ t : ℕ, ∀ q : ↥(MaximumTheorem.simplex S),
          ∀ x ∈ StochasticFiniteCRRA.aggregateExcessDemand
              (E.cap.E t) q,
            ∀ s : S, q.1 s ≤ (E.cap.E t).qmin → 0 < x s)
        → ∀ t : ℕ, ∃ q : ↥(MaximumTheorem.simplex S),
            ∃ x ∈ StochasticFiniteCRRA.aggregateExcessDemand
                (E.cap.E t) q,
              (∀ s : S, x s ≤ 0)
                ∧ ∀ s : S, (E.cap.E t).qmin < q.1 s)

#print axioms StochasticEndogenousEquilibrium.JoinedConclusion

/-- **Shocks and validity read back at every date.** Each dated
kernel is stochastic, curvature is positive, taste is interior,
and the state-price floor is positive: the supplied shock
structure of the package, explicit in the conclusion rather
than buried in the assumptions object (Stage 1284). -/
theorem shocks_and_validity_readback
    (E : JoinedEconomy S I κ J P SG G) :
    ∀ t : ℕ, StochasticEconomy.Stochastic (E.cap.E t).P
      ∧ (∀ i : I, 0 < (E.cap.E t).σ i ∧ 0 < (E.cap.E t).θ i
          ∧ (E.cap.E t).θ i < 1)
      ∧ 0 < (E.cap.E t).qmin :=
  (StochasticCapstone.stochastic_crra_capstone E.cap).1

#print axioms StochasticEndogenousEquilibrium.shocks_and_validity_readback

/-- **Clearing leg.** Clearing state prices at date zero with the
floor regime split retained, pathwise consistency of the derived
context, and a derived clearing selection in every state at unit
cost (Stages 1278 and 1279 via Stage 1284). The state prices and
the unit-cost slack price are distinct objects; no identification
is claimed. -/
theorem clearing_leg (E : JoinedEconomy S I κ J P SG G) :
    (∃ q : ↥(MaximumTheorem.simplex S),
        ∃ x ∈ StochasticFiniteCRRA.aggregateExcessDemand
            (E.cap.E 0) q,
          (∀ s : S, x s ≤ 0)
            ∧ ((∀ s : S, (E.cap.E 0).qmin < q.1 s)
              ∨ (∃ s : S, q.1 s ≤ (E.cap.E 0).qmin)))
      ∧ StochasticContextFromChoices.PathwiseConsistent
          E.cap.par E.cap.b E.cap.sd
      ∧ ∀ s : S,
          ComputeMarketClearingMap.ClearingSelection E.cap.par
            (InvariantDomainAndTruncation.truncationOf E.cap.par
              E.cap.b)
            (StochasticContextFromChoices.ctxOfStochastic
              E.cap.par E.cap.sd s)
            (E.cap.sd.state s).toDynamicState
            (JointComputeFactorChoice.unitCost E.cap.par.q
              E.cap.par.a) :=
  (StochasticCapstone.stochastic_crra_capstone E.cap).2.1

#print axioms StochasticEndogenousEquilibrium.clearing_leg

/-- **Infinite-horizon and stationary-law legs.** The dated
equilibrium with prices in `[0, 1]` and excess bounded by the
uniform bound at every date and state (Stage 1280), and an
invariant law on the finite capital grid with its mean bound
(Stage 1281), both via Stage 1284. The grid law is not a capital
law on `ℝ`; the continuum law remains OPEN. -/
theorem infinite_and_grid_leg
    (E : JoinedEconomy S I κ J P SG G) :
    (∃ eq : StochasticCRRAInfinite.InfiniteEquilibrium E.cap.E,
        (∀ (t : ℕ) (s : S), 0 ≤ eq.q t s ∧ eq.q t s ≤ 1)
          ∧ ∀ (t : ℕ) (s : S),
            |eq.x t s| ≤ 2 * (Fintype.card I : ℝ) * E.cap.B)
      ∧ (∃ nu : SG × G → ℝ, MarkovStationary.Law nu
          ∧ InvariantLaws.Stationary
              (ComputeCapitalInvariantLaw.gridKernel E.cap.tech
                E.cap.policy E.cap.grid) nu
          ∧ ∀ B' : ℝ, (∀ g : G, |E.cap.grid.point g| ≤ B') →
              |∑ a : SG × G, nu a * E.cap.grid.point a.2| ≤ B') :=
  ⟨(StochasticCapstone.stochastic_crra_capstone E.cap).2.2.1,
    (StochasticCapstone.stochastic_crra_capstone
      E.cap).2.2.2.1⟩

#print axioms StochasticEndogenousEquilibrium.infinite_and_grid_leg

/-- **Ownership shares stay on the simplex in every state.**
Positive realised returns and a positive aggregate growth
denominator send the package's shares to shares state by state
(Stage 1282 `share_map_stochastic_simplex`). Concentration
inside the simplex is not excluded; see
`negative_luck_concentrates`. -/
theorem ownership_next_simplex
    (E : JoinedEconomy S I κ J P SG G) :
    ∀ s : S, VotedOwnership.Simplex (nextShares E s) :=
  fun s => StochasticOwnershipLimit.share_map_stochastic_simplex
    (I := I) (R := E.returns s) (x := E.shares)
    (E.returns_pos s) E.shares_simplex (E.denom_pos s)

#print axioms StochasticEndogenousEquilibrium.ownership_next_simplex

/-- **Equal realised returns freeze ownership.** If every type
earns the same gross return `c > 0` in state `s`, next shares
equal current shares: stochasticity alone does not concentrate
ownership, return dispersion does (Stage 1282
`equal_returns_frozen`). -/
theorem ownership_equal_returns_frozen
    (E : JoinedEconomy S I κ J P SG G) (s : S) {c : ℝ}
    (hc : 0 < c) (hret : E.returns s = fun _ => c) :
    nextShares E s = E.shares := by
  unfold nextShares
  rw [hret]
  exact StochasticOwnershipLimit.equal_returns_frozen (I := I)
    (c := c) (x := E.shares) hc E.shares_simplex

#print axioms StochasticEndogenousEquilibrium.ownership_equal_returns_frozen

/-- **Reserve solvency quantifier chain.** Pathwise reserve
solvency implies law solvency under the package law, which
implies expected solvency and zero insolvent mass (Stage 1192
`implication_chain`). The converses fail; see
`negative_expected_reserve_not_pathwise`. -/
theorem reserve_quantifier_chain
    (E : JoinedEconomy S I κ J P SG G) :
    (StochasticComputeSolvency.PathwiseSolvent E.cash →
        StochasticComputeSolvency.LawSolvent E.mu E.cashState)
      ∧ (StochasticComputeSolvency.LawSolvent E.mu E.cashState →
          StochasticComputeSolvency.ExpectedSolvent E.mu
            E.cashState)
      ∧ (StochasticComputeSolvency.LawSolvent E.mu E.cashState →
          StochasticComputeSolvency.insolventMass E.mu
            E.cashState = 0) :=
  StochasticComputeSolvency.implication_chain (S := S) E.cash
    E.cashState E.cash_link E.mu E.mu_law

#print axioms StochasticEndogenousEquilibrium.reserve_quantifier_chain

/-- **Reserve blend accounting.** The blended reserve exceeds
the floor exactly by `lam` times the state-cash surplus over
the floor: at or above the floor in state cash, the blend is at
or above the floor; below it, the blend is below it whenever
`lam > 0`. The blend weight rescales the gap, it never changes
its sign and never funds a shortfall by itself. -/
theorem reserve_blend_accounting
    (E : JoinedEconomy S I κ J P SG G) (s : S) :
    blendedReserve E s - E.reserveFloor
        = E.lam * (E.cashState s - E.reserveFloor)
      ∧ (E.reserveFloor ≤ E.cashState s →
          E.reserveFloor ≤ blendedReserve E s)
      ∧ (E.cashState s ≤ E.reserveFloor →
          blendedReserve E s ≤ E.reserveFloor)
      ∧ (0 < E.lam → E.cashState s < E.reserveFloor →
          blendedReserve E s < E.reserveFloor) := by
  have hid : blendedReserve E s - E.reserveFloor
      = E.lam * (E.cashState s - E.reserveFloor) := by
    unfold blendedReserve
    ring
  refine ⟨hid, fun h => ?_, fun h => ?_, fun hlam h => ?_⟩
  · have hprod : 0 ≤ E.lam * (E.cashState s - E.reserveFloor) :=
      mul_nonneg E.lam_nonneg (by linarith)
    linarith
  · have hprod : E.lam * (E.cashState s - E.reserveFloor) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos E.lam_nonneg (by linarith)
    linarith
  · have hprod : E.lam * (E.cashState s - E.reserveFloor) < 0 :=
      mul_neg_of_pos_of_neg hlam (by linarith)
    linarith

#print axioms StochasticEndogenousEquilibrium.reserve_blend_accounting

omit [Fintype S] [Nonempty S] in
/-- **Reserve sized by the worst run, not the mean.** Pathwise
solvency to horizon `T` for a net flow `f` on histories holds
exactly when opening reserve `R0` covers every cumulative prefix
deficit on every history (Stage 1192
`reserve_sizing_worst_run`, first leg). Expected funding does
not size a reserve. -/
theorem reserve_worst_run_sizing
    (f : (ℕ → S) → ℕ → ℝ) (R0 : ℝ) (hR0 : 0 ≤ R0) (T : ℕ) :
    (∀ h : ℕ → S,
        (StochasticComputeSolvency.budgetOf (f h) R0).Solvent T)
      ↔ ∀ (h : ℕ → S) (t : ℕ), t ≤ T →
          -(∑ u ∈ Finset.range t, f h u) ≤ R0 :=
  (StochasticComputeSolvency.reserve_sizing_worst_run (S := S)
    f R0 hR0 T 0).1

#print axioms StochasticEndogenousEquilibrium.reserve_worst_run_sizing

/-- **Headline: the joined stochastic endogenous equilibrium.**
One supplied package, every leg derived together: shocks and
validity at every date, clearing with pathwise consistency and
derived selections, infinite-horizon equilibrium, invariant
grid law, ownership shares on the simplex in every state, the
reserve quantifier chain, two distinct scalar zeros with
non-canonical selection, and the adequacy implication. This is
an assembly over supplied couplings, not a derivation of them;
see the module doc comment for the exact boundary. -/
theorem stochastic_endogenous_equilibrium
    (E : JoinedEconomy S I κ J P SG G) : JoinedConclusion E := by
  obtain ⟨hread, hclear, hinf, hgrid, -, hzeros, hsel, hadeq⟩ :=
    StochasticCapstone.stochastic_crra_capstone E.cap
  unfold JoinedConclusion
  exact ⟨hread, hclear, hinf, hgrid, ownership_next_simplex E,
    reserve_quantifier_chain E, hzeros, hsel, hadeq⟩

#print axioms StochasticEndogenousEquilibrium.stochastic_endogenous_equilibrium

/-- **Floor inessential under supplied adequacy, extracted.**
If adequacy holds at every date, clearing prices exceed the
floor at every date and the Stage 1278 truncation is
inessential (Stage 1284). Adequacy is supplied by the caller;
without it the joined conclusion is about truncated economies. -/
theorem floor_inessential_extracted
    (E : JoinedEconomy S I κ J P SG G)
    (hAdeq : ∀ t : ℕ, ∀ q : ↥(MaximumTheorem.simplex S),
      ∀ x ∈ StochasticFiniteCRRA.aggregateExcessDemand
          (E.cap.E t) q,
        ∀ s : S, q.1 s ≤ (E.cap.E t).qmin → 0 < x s) :
    ∀ t : ℕ, ∃ q : ↥(MaximumTheorem.simplex S),
      ∃ x ∈ StochasticFiniteCRRA.aggregateExcessDemand
          (E.cap.E t) q,
        (∀ s : S, x s ≤ 0) ∧ ∀ s : S, (E.cap.E t).qmin < q.1 s :=
  StochasticCapstone.floor_inessential_of_adequacy E.cap hAdeq

#print axioms StochasticEndogenousEquilibrium.floor_inessential_extracted

/-- **NEGATIVE: the two scalar zeros are not equilibria.**
At curvature `σ = 2` the scalar excess demand has two distinct
positive zeros, their normalised state prices are distinct and
inside the truncated domain with the floor binding at neither,
yet at each zero goods excess demand against the stated
endowments is exactly `p / 2 > 0`: Walras' law fails for the
stated economy, so neither zero is an equilibrium price and
general-equilibrium price multiplicity at `σ > 1` remains OPEN
(Stage 1283, downgrade retained). Selection among the zeros is
not canonical. -/
theorem negative_zeros_not_equilibria :
    ∃ p₁ p₂ : ℝ, 0 < p₁ ∧ 0 < p₂ ∧ p₁ ≠ p₂
      ∧ CRRAMultiplicity.exhibitExcess p₁ = 0
      ∧ CRRAMultiplicity.exhibitExcess p₂ = 0
      ∧ CRRAMultiplicity.goodsExcess p₁ = p₁ / 2
      ∧ 0 < CRRAMultiplicity.goodsExcess p₁
      ∧ CRRAMultiplicity.goodsExcess p₂ = p₂ / 2
      ∧ 0 < CRRAMultiplicity.goodsExcess p₂
      ∧ (¬ ∃! p : ℝ, 0 < p ∧ CRRAMultiplicity.exhibitExcess p = 0) := by
  obtain ⟨p₁, p₂, hp₁, hp₂, hne, h₁, h₂, -, -, -, -, -⟩ :=
    CRRAMultiplicity.multiplicity_exhibit
  obtain ⟨hg₁, hpos₁⟩ :=
    CRRAMultiplicity.walras_gap (p := p₁) hp₁ h₁
  obtain ⟨hg₂, hpos₂⟩ :=
    CRRAMultiplicity.walras_gap (p := p₂) hp₂ h₂
  exact ⟨p₁, p₂, hp₁, hp₂, hne, h₁, h₂, hg₁, hpos₁, hg₂, hpos₂,
    CRRAMultiplicity.selection_not_canonical⟩

#print axioms StochasticEndogenousEquilibrium.negative_zeros_not_equilibria

/-- **NEGATIVE: the curvature threshold mechanism.** For
`σ > 1` the expenditure share rises in price, at `σ = 1` it is
invariant, and the scalar excess demand has sign pattern
`+ - +` at prices `1 / 16, 1, 16`, hence is non-monotone: the
mechanism that allows two zeros. No general multiplicity or
uniqueness theorem at any curvature is asserted (Stage 1283). -/
theorem negative_sigma_threshold :
    (∀ σ θ p₁ p₂ : ℝ, 0 < σ → 0 < θ → θ < 1 → 0 < p₁ → 0 < p₂
        → p₁ < p₂ → 1 < σ
        → CRRAComputeHouseholds.share σ θ p₁
          < CRRAComputeHouseholds.share σ θ p₂)
      ∧ (∀ θ p₁ p₂ : ℝ, 0 < θ → θ < 1 → 0 < p₁ → 0 < p₂
          → p₁ < p₂
          → CRRAComputeHouseholds.share 1 θ p₁
            = CRRAComputeHouseholds.share 1 θ p₂)
      ∧ 0 < CRRAMultiplicity.exhibitExcess (1 / 16)
      ∧ CRRAMultiplicity.exhibitExcess 1 < 0
      ∧ 0 < CRRAMultiplicity.exhibitExcess 16 :=
  CRRAMultiplicity.sigma_threshold

#print axioms StochasticEndogenousEquilibrium.negative_sigma_threshold

/-- **NEGATIVE: expected or law reserve solvency is not
pathwise solvency.** Cash `3` and `-1` in equally likely states
is solvent in expectation with insolvent mass `1 / 2`, yet
neither law-solvent nor pathwise solvent; and a law concentrated
on the good state certifies law and expected solvency while the
zero-mass bad history is insolvent (Stage 1192, retained through
Stages 1196 and 1284). A reserve certificate in a weaker
quantifier says nothing about the realised history. -/
theorem negative_expected_reserve_not_pathwise :
    (StochasticComputeSolvency.ExpectedSolvent
        (fun _ : Fin 2 => 1 / 2)
        (fun s => if s = 0 then 3 else -1)
      ∧ StochasticComputeSolvency.insolventMass
          (fun _ : Fin 2 => 1 / 2)
          (fun s => if s = 0 then 3 else -1) = 1 / 2
      ∧ ¬ StochasticComputeSolvency.LawSolvent
          (fun _ : Fin 2 => 1 / 2)
          (fun s => if s = 0 then 3 else -1)
      ∧ ¬ StochasticComputeSolvency.PathwiseSolvent
          (fun (h : ℕ → Fin 2) _ =>
            if h 0 = 0 then (3 : ℝ) else -1))
      ∧ (StochasticComputeSolvency.LawSolvent
          (fun s : Fin 2 => if s = 0 then 1 else 0)
          (fun s => if s = 0 then 3 else -1)
        ∧ StochasticComputeSolvency.ExpectedSolvent
            (fun s : Fin 2 => if s = 0 then 1 else 0)
            (fun s => if s = 0 then 3 else -1)
        ∧ ¬ StochasticComputeSolvency.PathwiseSolvent
            (fun (h : ℕ → Fin 2) _ =>
              if h 0 = 0 then (3 : ℝ) else -1)) := by
  obtain ⟨hexp, -, hmass, hnotlaw, hnotpath⟩ :=
    StochasticComputeSolvency.expected_solvent_not_pathwise
  obtain ⟨hlaw, hexp2, -, hnotpath2⟩ :=
    StochasticComputeSolvency.law_solvent_not_pathwise
  exact ⟨⟨hexp, hmass, hnotlaw, hnotpath⟩,
    ⟨hlaw, hexp2, hnotpath2⟩⟩

#print axioms StochasticEndogenousEquilibrium.negative_expected_reserve_not_pathwise

omit [Nonempty S] [Fintype J] [DecidableEq J] [Nonempty J] in
/-- **NEGATIVE: traded prices do not determine untraded
state-risk prices.** Adding any state-price perturbation pricing
every traded claim at zero leaves all traded prices unchanged,
and the low-state claim is outside the span of the safe claim:
clearing in restricted claim markets is not completeness, and
wage risk remains partially uninsured at a clearing equilibrium
(Stage 1200 `price_indeterminacy_real`). -/
theorem negative_price_indeterminacy :
    (∀ (d : J → StateContingentComputeClaims.Claim S)
        (ψ η : S → ℝ),
      (∀ j : J,
          StateContingentComputeClaims.priceOf η (d j) = 0) →
      ∀ j : J,
        StateContingentComputeClaims.priceOf
            (fun s => ψ s + η s) (d j)
          = StateContingentComputeClaims.priceOf ψ (d j))
      ∧ (fun s => if s = (0 : Fin 2) then (1 : ℝ) else 0)
          ∉ StateContingentComputeClaims.Span
            (fun _ _ => (1 : ℝ) :
              Fin 1 → StateContingentComputeClaims.Claim
                (Fin 2)) :=
  IncompleteMarketsComputeGE.price_indeterminacy_real (S := S)
    (J := J)

#print axioms StochasticEndogenousEquilibrium.negative_price_indeterminacy

/-- **NEGATIVE: luck concentrates ownership at equal start.**
Identical initial shares, no grant, no floor: on every realised
path the Herfindahl index rises from `1 / 2` to `5 / 9` and some
type holds `2 / 3`, while expected shares are frozen at the
initial split and any share floor strictly above `1 / 3` is
violated in every state (Stage 1282). Averaging over states
hides the concentration every path exhibits; a binding floor
must change the share map, not be appended to it. -/
theorem negative_luck_concentrates :
    (CaptureConcentration.herf
        StochasticOwnershipLimit.luckStart = 1 / 2
      ∧ ∀ s : Fin 2,
        CaptureConcentration.herf
            (StochasticOwnershipLimit.returnStep
              (StochasticOwnershipLimit.luckReturns s)
              StochasticOwnershipLimit.luckStart) = 5 / 9
          ∧ 1 / 2 < CaptureConcentration.herf
              (StochasticOwnershipLimit.returnStep
                (StochasticOwnershipLimit.luckReturns s)
                StochasticOwnershipLimit.luckStart)
          ∧ ∃ i : Fin 2,
            StochasticOwnershipLimit.returnStep
                (StochasticOwnershipLimit.luckReturns s)
                StochasticOwnershipLimit.luckStart i = 2 / 3)
      ∧ ((fun i => (1 / 2 : ℝ)
            * StochasticOwnershipLimit.returnStep
                (StochasticOwnershipLimit.luckReturns 0)
                StochasticOwnershipLimit.luckStart i
            + (1 / 2 : ℝ)
              * StochasticOwnershipLimit.returnStep
                  (StochasticOwnershipLimit.luckReturns 1)
                  StochasticOwnershipLimit.luckStart i)
          = StochasticOwnershipLimit.luckStart)
      ∧ ∀ f : ℝ, 1 / 3 < f → ∀ s : Fin 2,
          ¬ ∀ i : Fin 2, f ≤ StochasticOwnershipLimit.returnStep
              (StochasticOwnershipLimit.luckReturns s)
              StochasticOwnershipLimit.luckStart i :=
  ⟨StochasticOwnershipLimit.luck_concentrates,
    StochasticOwnershipLimit.expected_share_frozen.1,
    fun f hf => StochasticOwnershipLimit.floor_blocks_luck
      (f := f) hf⟩

#print axioms StochasticEndogenousEquilibrium.negative_luck_concentrates

/-- **Deterministic regression.** The identity kernel is
stochastic with expectation equal to evaluation, so the
single-reachable-state case is the deterministic shape (Stage
1278); equal returns freeze package ownership; and Stage 1284's
deterministic endogenous and governed witness economies stand
unchanged. The stochastic join contains the deterministic
governed economy and alters none of its statements; stochastic
governance joined to clearing is a later milestone. -/
theorem deterministic_regression [DecidableEq S]
    (E : JoinedEconomy S I κ J P SG G) :
    (StochasticEconomy.Stochastic
        (fun s s' : S => if s = s' then (1 : ℝ) else 0)
      ∧ ∀ (f : S → ℝ) (s : S),
        StochasticEconomy.expect
            (fun s s' : S => if s = s' then (1 : ℝ) else 0)
            f s = f s)
      ∧ (∀ (c : ℝ) (s : S), 0 < c →
          (E.returns s = fun _ => c) → nextShares E s = E.shares)
      ∧ (∃ (par : ComputeEquilibriumParams (Fin 1) (Fin 1)
              (Fin 1))
            (_V : ParamsValid par)
            (menu : GovernanceFeedbackAndAmendment.GovernanceMenu
              (Fin 1))
            (b : InvariantDomainAndTruncation.DomainBounds)
            (Good : Set (ESCBookBudgetDynamics.EndogenousState
              (Fin 1) Unit (Fin 1)))
            (s0 : ESCBookBudgetDynamics.EndogenousState (Fin 1)
              Unit (Fin 1))
            (sel : DerivedSelection (Fin 1)),
          EndogenousFiniteHorizonExistence.GoodStates par menu b
              Good
            ∧ s0 ∈ Good
            ∧ 0 < b.Kmin ∧ 0 ≤ b.Kcmin
            ∧ s0 ∈ InvariantDomainAndTruncation.InvariantStates
                par menu b
            ∧ DerivedRegime par b s0 sel
            ∧ EndogenousFiniteHorizonExistence.Step' par sel s0 s0
            ∧ (∀ T : ℕ, ∃ eq :
                EndogenousFiniteHorizonExistence.EndogenousEquilibrium
                  par menu b T,
                eq.state 0 = s0)
            ∧ sel.L = 1 / 4 ∧ computeQty par s0 sel.L = 1
            ∧ outputAt par s0 sel = 4 ∧ s0.K = 1 ∧ s0.Kc = 1) :=
  ⟨StochasticFiniteCRRA.degenerate_kernel_regression (S := S),
    fun _c s hc hret => ownership_equal_returns_frozen E s hc hret,
    StochasticCapstone.deterministic_regression.2.1⟩

#print axioms StochasticEndogenousEquilibrium.deterministic_regression

omit [Nonempty S] [DecidableEq I] [Nonempty I] in
/-- **Acceptance tests.** Quantified headline legs in landed
form: finite-state CRRA clearing existence at general curvature
(Stage 1278); the reserve quantifier chain for every cash, link
and law (Stage 1192); ownership simplex preservation for every
positive return profile (Stage 1282); the scalar-zero witness
inside the truncated domain beside a valid witness economy
(Stage 1283); and the untraded-claim span boundary (Stage 1200). -/
theorem acceptance_tests :
    (∀ {S' I' : Type*} [Fintype S'] [Nonempty S'] [Fintype I']
        {E : StochasticFiniteCRRA.Economy S' I'},
        StochasticFiniteCRRA.Valid E →
        ∃ q : ↥(MaximumTheorem.simplex S'),
          ∃ x ∈ StochasticFiniteCRRA.aggregateExcessDemand E q,
            (∀ s : S', x s ≤ 0)
              ∧ ((∀ s : S', E.qmin < q.1 s)
                ∨ (∃ s : S', q.1 s ≤ E.qmin)))
      ∧ (∀ (cash : (ℕ → S) → ℕ → ℝ) (cashState : S → ℝ),
          (∀ s : S, ∃ h t, cashState s = cash h t) →
          ∀ (mu : S → ℝ), MarkovStationary.Law mu →
            (StochasticComputeSolvency.PathwiseSolvent cash →
                StochasticComputeSolvency.LawSolvent mu cashState)
              ∧ (StochasticComputeSolvency.LawSolvent mu cashState →
                  StochasticComputeSolvency.ExpectedSolvent mu
                    cashState)
              ∧ (StochasticComputeSolvency.LawSolvent mu cashState →
                  StochasticComputeSolvency.insolventMass mu
                    cashState = 0))
      ∧ (∀ (R x : I → ℝ), (∀ i : I, 0 < R i) →
          VotedOwnership.Simplex x →
          0 < ∑ i : I, x i * R i →
          VotedOwnership.Simplex
            (StochasticOwnershipLimit.returnStep R x))
      ∧ (StochasticFiniteCRRA.Valid
            StochasticFiniteCRRA.witnessEconomy
          ∧ ∃ p₁ p₂ : ℝ, 0 < p₁ ∧ 0 < p₂ ∧ p₁ ≠ p₂
            ∧ CRRAMultiplicity.exhibitExcess p₁ = 0
            ∧ CRRAMultiplicity.exhibitExcess p₂ = 0
            ∧ (∀ s : Fin 2, (1 : ℝ) / 50
                < CRRAMultiplicity.statePrices p₁ s)
            ∧ ∀ s : Fin 2, (1 : ℝ) / 50
                < CRRAMultiplicity.statePrices p₂ s)
      ∧ ((fun s => if s = (0 : Fin 2) then (1 : ℝ) else 0)
          ∉ StateContingentComputeClaims.Span
            (fun _ _ => (1 : ℝ) :
              Fin 1 → StateContingentComputeClaims.Claim
                (Fin 2))) :=
  ⟨fun hV =>
      StochasticFiniteCRRA.stochastic_crra_equilibrium_exists hV,
    fun cash cashState hlink mu hmu =>
      StochasticComputeSolvency.implication_chain (S := S) cash
        cashState hlink mu hmu,
    fun R x hR hx hden =>
      StochasticOwnershipLimit.share_map_stochastic_simplex
        (I := I) (R := R) (x := x) hR hx hden,
    CRRAMultiplicity.multiplicity_witness,
    (IncompleteMarketsComputeGE.price_indeterminacy_real
      (S := Fin 2) (J := Fin 1)).2⟩

#print axioms StochasticEndogenousEquilibrium.acceptance_tests

/-- **Non-vacuity witness.** The Stage 1284 two-state instance
(dated witness economies, `σ = 2`, `θ = 1 / 4`, cap `M = 5`,
floor `qmin = 1 / 4`, uniform bound `B = 5`) extended with
explicit reserve and ownership fields: uniform reserve law
`1 / 2`, constant reserve cash `1` on every history and state,
constant gross returns `2`, the single type holding share `1`,
blend weight `lam = 1 / 2`, reserve floor `1`. Every hypothesis
of the headline is discharged at these values, pathwise
consistency and luck concentration hold, and the joined
conclusion itself is obtained from the headline theorem.
Adequacy, the one item not assumed, remains the implication leg
inside that conclusion. -/
theorem joined_witness :
    ∃ E : JoinedEconomy (Fin 2) (Fin 1) (Fin 1) (Fin 1) Unit
        (Fin 2) (Fin 2),
      E.cap.B = 5
        ∧ E.lam = 1 / 2
        ∧ E.reserveFloor = 1
        ∧ (∀ t : ℕ, (E.cap.E t).qmin = 1 / 4
            ∧ (E.cap.E t).M = 5
            ∧ ∀ i : Fin 1, (E.cap.E t).σ i = 2
              ∧ (E.cap.E t).θ i = 1 / 4)
        ∧ StochasticContextFromChoices.PathwiseConsistent
            E.cap.par E.cap.b E.cap.sd
        ∧ JoinedConclusion E
        ∧ CaptureConcentration.herf
            StochasticOwnershipLimit.luckStart = 1 / 2 := by
  obtain ⟨A, hB, hparams, hpath, -, -, hluck⟩ :=
    StochasticCapstone.capstone_witness
  refine ⟨{ cap := A
            mu := fun _ => 1 / 2
            mu_law := ⟨fun _ => by norm_num, by
              rw [Fin.sum_univ_two]; norm_num⟩
            cash := fun _ _ => 1
            cashState := fun _ => 1
            cash_link := fun _ => ⟨fun _ => 0, 0, rfl⟩
            returns := fun _ _ => 2
            shares := fun _ => 1
            shares_simplex := ⟨fun _ => by norm_num, by
              rw [Fin.sum_univ_one]⟩
            returns_pos := fun _ _ =>
              show (0 : ℝ) < 2 by norm_num
            denom_pos := fun _ => by
              rw [Fin.sum_univ_one]; norm_num
            lam := 1 / 2
            lam_nonneg := by norm_num
            lam_le_one := by norm_num
            reserveFloor := 1
            reserveFloor_nonneg := by norm_num },
    hB, rfl, rfl, hparams, hpath,
    stochastic_endogenous_equilibrium _, hluck⟩

#print axioms StochasticEndogenousEquilibrium.joined_witness

end StochasticEndogenousEquilibrium

end
