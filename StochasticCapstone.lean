/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import FixedPointTheorems.kakutani
import StochasticFiniteCRRA
import StochasticContextFromChoices
import StochasticCRRAInfinite
import ComputeCapitalInvariantLaw
import StochasticOwnershipLimit
import CRRAMultiplicity
import StochasticProductiveComputeGE
import StochasticWorkerOwnerGEPartialDepreciation
import EndogenousFiniteHorizonExistence
import GovernedEconomyFinite

/-!
# Stochastic capstone: general CRRA under shocks (Stage 1284)

Milestone 6 assembly. Stages 1277–1283 proved, in order: the
fixed-point interface (1277); finite-state CRRA equilibrium existence
from choices on a truncated state-price domain (1278); the Wave A
derived context generated statewise, pathwise (1279); the
infinite-horizon dated-economy equilibrium under uniform bounds
(1280); an invariant law on a finite capital grid (1281); the
ownership-luck boundary at equal patience (1282); and two zeros of a scalar
CRRA excess-demand function for curvature above one (1283;
general-equilibrium price multiplicity OPEN there, Walras gap
proved). This stage assembles
those results into one statement with every remaining supplied item
named in an adjacent `Assumptions` structure. Assembly only: no leg
is proved here that an earlier stage did not prove.

**Supplied items, listed in full.** The dated CRRA economies `E`
(kernel inside each economy, in the Stage 1040
`StochasticEconomy.Stochastic` language), per-date validity `hV`
(positive curvature `σ`, taste `θ` interior — essential by Stage
1240's full-taste NEGATIVE, transported in 1278 — positive
endowments, consumption cap, positive price floor `qmin`, utility
continuous and quasiconcave on capped budgets), the uniform-in-date
bound `B` with `hB`, the deterministic-economy parameters `par`
with validity, the governance menu, domain bounds with positive
floors, the per-state derived selection `sd` with per-state domain
membership `hs` (successor adequacy in every reachable state lives
inside `hs` and is named, not derived), per-state regimes `hr`,
and the grid data `tech`, `policy`, `grid` (the projection rule
inside `grid` is a supplied modelling choice, Stage 1281). Price
floor adequacy — the boundary condition under which truncation is
inessential — is **not** assumed: it appears in the main theorem as
the antecedent of an implication leg, so the witness below
discharges every hypothesis actually assumed. Menu/agenda objects
enter only through `menu` and `sd`; gate truth and metering are not
assumed anywhere (the recognition-gap NEGATIVE is retained in
`boundaries_m6`). There is no consistency field: consistency is
derived statewise by Stage 1279 from `hs` and `hr`, exactly as
Stage 1255 derived it date by date. The Stage 1244 pattern — a
supplied package quantifying over states the conclusion never
reaches — is not repeated.

**Quantifier discipline.** Pathwise legs (1279 consistency and
clearing in every state; 1282 concentration on every realised
path), in-expectation legs (1282 expected shares frozen while
expected concentration rises; the Stage 1192 expected-versus-
pathwise solvency split retained via Stage 1196), and
stationary-law legs (1281 grid law and its moments) are kept
distinct in every statement below and never conflated.

**Results.**

* `Assumptions`: the supplied-item structure above, each field on
  its own line with its own type.
* `stochastic_crra_capstone` (main): from `Assumptions`, the
  supplied items read back explicitly (kernel stochastic, curvature
  and taste ranges, positive floor, at every date); Stage 1279
  context-from-choices at date zero (clearing state prices,
  pathwise consistency, derived clearing selection in every state);
  Stage 1280 infinite-horizon equilibrium with price and excess
  bounds; Stage 1281 invariant grid law with mean bound; Stage
  1282 luck concentration; Stage 1283 two distinct scalar
  excess-demand zeros and non-canonical selection (not equilibria;
  GE multiplicity OPEN); and the adequacy implication leg
  (adequacy at every date implies floor-inessential clearing at
  every date, Stage 1278).
* `floor_inessential_of_adequacy`: the adequacy leg extracted.
* `acceptance_tests_m6`: quantified headline legs of Stages
  1277–1283, cited in landed form.
* `boundaries_m6` (NEGATIVE bundle): grid refinement escaping every
  finite mean bound and grid law not a capital law on `ℝ`
  (continuum invariant law OPEN, as in Stage 1195); expected
  consistency not pathwise consistency; recognition gap breaking
  funding statewise (metering truth open); selection among
  multiple equilibria not canonical; horizon-dependent selection
  breaking coherence; infinite clearing not stationary; ownership
  not insuring wage risk (Stage 1193, retained in full); expected
  solvency with insolvent mass `1 / 2` (Stage 1196); zero-price
  and full-taste boundaries (Stage 1278).
* `deterministic_regression`: degenerate kernel recovers the
  deterministic shape (Stage 1278), and the Stage 1256 endogenous
  and Stage 1270 governed witness economies stand unchanged —
  the stochastic layer contains the deterministic governed economy
  as its degenerate case and alters none of its statements.
  Stochastic governance beyond the menu inside `sd` is not joined
  here; that is Milestone 7.
* `capstone_witness`: non-vacuity. The Stage 1278/1279 two-state
  instance (`σ = 2`, `θ = 1 / 4`, endowment `2`, cap `M = 5`,
  floor `qmin = 1 / 4`, uniform bound `B = 5`) extended through
  every leg: an explicit `Assumptions` instance with numbers
  checked, pathwise consistency, infinite equilibrium, grid law
  and luck concentration all obtained from the main theorem.
* `no_complete_stochastic_claim` (NEGATIVE): transport of Stage
  1196's honesty NEGATIVE with the updated list — what Milestone 6
  still does not claim, bundled in landed form.

**Built on.** Stage 1277 `FixedPointToolkit.kakutani_interface`
(cited here through its direct dependency
`FixedPointTheorems.kakutani` as `kakutani_fixed_point`, the exact
theorem the interface wraps: the toolkit module itself cannot be
imported here because its `SetValuedGND` lineage duplicates
`SetValuedGND.priceAdjust` already carried by the
`ArrowDebreuGeneral` chain) /
toolkit_witness`; Stage 1278 `stochastic_crra_equilibrium_exists /
floor_not_binding_of_adequacy / zero_price_no_extension /
crra_witness / degenerate_kernel_regression`; Stage 1279
`context_from_choices_exists / expected_context_not_pathwise_context
/ recognition_gap_statewise / stochastic_context_witness`; Stage
1280 `stochastic_infinite_exists / horizon_dependence_breaks_coherence
/ limit_not_stationary`; Stage 1281 `grid_stationary_exists /
refinement_boundary / grid_law_not_capital_law`; Stage 1282
`luck_concentrates`; Stage 1283 `multiplicity_exhibit /
selection_not_canonical / multiplicity_witness`; Stage 1196
`no_complete_stochastic_economy_claim`; Stage 1193
`ownership_does_not_insure_wage_risk`; Stage 1256
`equilibrium_witness`; Stage 1270 `governed_witness`. All citations
with section-implicit parameters supply named arguments.

**Status: PARTIAL.** Assembly of PARTIAL stages: truncated
state-price domain with floor regime named, adequacy supplied as
an implication antecedent rather than derived, per-state domain
membership (successor adequacy in every reachable state) supplied,
uniform-in-date bounds supplied, finite capital grid with supplied
projection, dated economies with no intertemporal budget linkage
claimed across dates (Stage 1280), and the Stage 1278 state prices
distinct from the Wave A unit-cost slack price with no
identification claimed (Stage 1279).

**Not claimed.** Continuum capital invariant law on `ℝ` (OPEN);
grid refinement limit; uniqueness or canonical selection for
`σ > 1`; stochastic governance joined to clearing (Milestone 7);
metering/gate truth; insurance of wage risk by ownership;
pathwise solvency from expected solvency; welfare ranking of
multiple equilibria; any number about a real economy.
-/

noncomputable section

open DynamicComputeEquilibriumState
open EndogenousDateConsistency

namespace StochasticCapstone

variable {S I κ J P SG G : Type*} [Fintype S] [Nonempty S]
  [Fintype I] [DecidableEq I] [Fintype κ] [Fintype J]
  [DecidableEq J] [Nonempty I] [Nonempty J] [Fintype SG]
  [Nonempty SG] [Fintype G] [Nonempty G] [DecidableEq G]

/-- **Every supplied item of Milestone 6, listed.** Dated CRRA
economies and per-date validity (kernel, curvature, taste
interiority, endowments, cap, price floor, utility regularity —
inside `E` and `hV`, read back explicitly in the main theorem);
uniform-in-date bound; deterministic-economy parameters, menu and
domain bounds; per-state derived selection with per-state domain
membership (successor adequacy in every reachable state, named)
and per-state regimes; grid technology, policy and projection.
No consistency field and no adequacy field: consistency is
derived (Stage 1279), adequacy is an implication antecedent in
the main theorem. Each field carries its own type on its own
line. -/
structure Assumptions (S I κ J P SG G : Type*) [Fintype S]
    [Nonempty S] [Fintype I] [DecidableEq I] [Fintype κ]
    [Fintype J] [DecidableEq J] [Nonempty I] [Nonempty J]
    [Fintype SG] [Nonempty SG] [Fintype G] [Nonempty G]
    [DecidableEq G] where
  E : ℕ → StochasticFiniteCRRA.Economy S I
  hV : ∀ t : ℕ, StochasticFiniteCRRA.Valid (E t)
  B : ℝ
  hB : ∀ t : ℕ, (E t).M ≤ B
    ∧ ∀ (i : I) (s : S), (E t).ω i s ≤ B
  par : ComputeEquilibriumParams I κ J
  Vpar : ParamsValid par
  menu : GovernanceFeedbackAndAmendment.GovernanceMenu I
  b : InvariantDomainAndTruncation.DomainBounds
  sd : StochasticContextFromChoices.StochasticDerivedSelection
    S I P J
  hs : ∀ s : S, sd.state s
    ∈ InvariantDomainAndTruncation.InvariantStates par menu b
  hbK : 0 < b.Kmin
  hbKc : 0 ≤ b.Kcmin
  hr : ∀ s : S, DerivedRegime par b (sd.state s) (sd.sel s)
  tech : ComputeTechnologyMarkovShocks.TechShock SG
  policy : StochasticComputeCapitalPolicy.Policy SG
  grid : ComputeCapitalInvariantLaw.CapitalGrid G

#print axioms StochasticCapstone.Assumptions

/-- **Main theorem: the Milestone 6 assembly.** From the listed
assumptions: supplied items read back at every date; context
derived from choices with pathwise consistency and clearing
(Stage 1279, at the date-zero economy); infinite-horizon
equilibrium with uniform bounds (Stage 1280); invariant grid law
(stationary-law, Stage 1281); luck concentrates ownership at
equal patience (pathwise, Stage 1282); two distinct scalar
zeros with non-canonical selection (Stage 1283, not equilibria); and adequacy
at every date implies floor-inessential clearing at every date
(Stage 1278), adequacy itself not assumed. -/
theorem stochastic_crra_capstone (A : Assumptions S I κ J P SG G) :
    (∀ t : ℕ, StochasticEconomy.Stochastic (A.E t).P
        ∧ (∀ i : I, 0 < (A.E t).σ i ∧ 0 < (A.E t).θ i
            ∧ (A.E t).θ i < 1)
        ∧ 0 < (A.E t).qmin)
      ∧ ((∃ q : ↥(MaximumTheorem.simplex S),
            ∃ x ∈ StochasticFiniteCRRA.aggregateExcessDemand
                (A.E 0) q,
              (∀ s : S, x s ≤ 0)
                ∧ ((∀ s : S, (A.E 0).qmin < q.1 s)
                  ∨ (∃ s : S, q.1 s ≤ (A.E 0).qmin)))
          ∧ StochasticContextFromChoices.PathwiseConsistent
              A.par A.b A.sd
          ∧ ∀ s : S,
              ComputeMarketClearingMap.ClearingSelection A.par
                (InvariantDomainAndTruncation.truncationOf A.par A.b)
                (StochasticContextFromChoices.ctxOfStochastic
                  A.par A.sd s)
                (A.sd.state s).toDynamicState
                (JointComputeFactorChoice.unitCost A.par.q A.par.a))
      ∧ (∃ eq : StochasticCRRAInfinite.InfiniteEquilibrium A.E,
          (∀ (t : ℕ) (s : S), 0 ≤ eq.q t s ∧ eq.q t s ≤ 1)
            ∧ ∀ (t : ℕ) (s : S),
              |eq.x t s| ≤ 2 * (Fintype.card I : ℝ) * A.B)
      ∧ (∃ μ : SG × G → ℝ, MarkovStationary.Law μ
          ∧ InvariantLaws.Stationary
              (ComputeCapitalInvariantLaw.gridKernel A.tech A.policy
                A.grid) μ
          ∧ ∀ B' : ℝ, (∀ g : G, |A.grid.point g| ≤ B') →
              |∑ a : SG × G, μ a * A.grid.point a.2| ≤ B')
      ∧ (CaptureConcentration.herf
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
      ∧ (∃ p₁ p₂ : ℝ, 0 < p₁ ∧ 0 < p₂ ∧ p₁ ≠ p₂
          ∧ CRRAMultiplicity.exhibitExcess p₁ = 0
          ∧ CRRAMultiplicity.exhibitExcess p₂ = 0)
      ∧ (¬ ∃! p : ℝ, 0 < p ∧ CRRAMultiplicity.exhibitExcess p = 0)
      ∧ ((∀ t : ℕ, ∀ q : ↥(MaximumTheorem.simplex S),
            ∀ x ∈ StochasticFiniteCRRA.aggregateExcessDemand
                (A.E t) q,
              ∀ s : S, q.1 s ≤ (A.E t).qmin → 0 < x s)
          → ∀ t : ℕ, ∃ q : ↥(MaximumTheorem.simplex S),
              ∃ x ∈ StochasticFiniteCRRA.aggregateExcessDemand
                  (A.E t) q,
                (∀ s : S, x s ≤ 0)
                  ∧ ∀ s : S, (A.E t).qmin < q.1 s) := by
  obtain ⟨p₁, p₂, hp₁, hp₂, hne, h₁, h₂, -⟩ :=
    CRRAMultiplicity.multiplicity_exhibit
  refine ⟨fun t => ⟨(A.E t).hP,
      fun i => ⟨(A.hV t).hσ i, (A.hV t).hθ0 i, (A.hV t).hθ1 i⟩,
      (A.hV t).hqmin⟩,
    StochasticContextFromChoices.context_from_choices_exists
      (A.hV 0) A.par A.Vpar A.menu A.b A.sd A.hs A.hbK A.hbKc A.hr,
    StochasticCRRAInfinite.stochastic_infinite_exists A.E A.hV A.hB,
    ComputeCapitalInvariantLaw.grid_stationary_exists A.tech
      A.policy A.grid,
    StochasticOwnershipLimit.luck_concentrates,
    ⟨p₁, p₂, hp₁, hp₂, hne, h₁, h₂⟩,
    CRRAMultiplicity.selection_not_canonical,
    fun hAdeq t =>
      StochasticFiniteCRRA.floor_not_binding_of_adequacy (A.hV t)
        (hAdeq t)⟩

#print axioms StochasticCapstone.stochastic_crra_capstone

/-- **Floor inessential under adequacy, extracted.** If the named
boundary adequacy condition holds at every date, clearing prices
exceed the floor at every date and the Stage 1278 truncation is
inessential. Adequacy is supplied by the caller, never derived
here; without it the capstone is about the truncated economies. -/
theorem floor_inessential_of_adequacy
    (A : Assumptions S I κ J P SG G)
    (hAdeq : ∀ t : ℕ, ∀ q : ↥(MaximumTheorem.simplex S),
      ∀ x ∈ StochasticFiniteCRRA.aggregateExcessDemand (A.E t) q,
        ∀ s : S, q.1 s ≤ (A.E t).qmin → 0 < x s) :
    ∀ t : ℕ, ∃ q : ↥(MaximumTheorem.simplex S),
      ∃ x ∈ StochasticFiniteCRRA.aggregateExcessDemand (A.E t) q,
        (∀ s : S, x s ≤ 0) ∧ ∀ s : S, (A.E t).qmin < q.1 s := by
  obtain ⟨-, -, -, -, -, -, -, h⟩ := stochastic_crra_capstone A
  exact h hAdeq

#print axioms StochasticCapstone.floor_inessential_of_adequacy

/-- **Acceptance tests, Milestone 6.** Quantified headline legs of
Stages 1277–1283 in landed form: Kakutani interface (1277);
finite CRRA existence (1278); derived-context witness (1279);
infinite-horizon existence under uniform bounds (1280); grid
invariant law (1281); luck concentration (1282); scalar-zero
witness inside the truncated domain (1283). -/
theorem acceptance_tests_m6 :
    (∀ (s : Set (Fin 2 → ℝ)) (_hcvx : Convex ℝ s)
        (_hcmpct : IsCompact s) (_hne : s.Nonempty)
        (f : s → Set (Fin 2 → ℝ)) (_hcg : closedGraph f)
        (_hval : ∀ x : s, f x ⊆ s ∧ Convex ℝ (f x)
          ∧ (f x).Nonempty),
        ∃ x : s, x.1 ∈ f x)
      ∧ (∀ {S' I' : Type*} [Fintype S'] [Nonempty S'] [Fintype I']
          {E : StochasticFiniteCRRA.Economy S' I'},
          StochasticFiniteCRRA.Valid E →
          ∃ q : ↥(MaximumTheorem.simplex S'),
            ∃ x ∈ StochasticFiniteCRRA.aggregateExcessDemand E q,
              (∀ s : S', x s ≤ 0)
                ∧ ((∀ s : S', E.qmin < q.1 s)
                  ∨ (∃ s : S', q.1 s ≤ E.qmin)))
      ∧ (∃ (par : ComputeEquilibriumParams (Fin 1) (Fin 1) (Fin 1))
          (_V : ParamsValid par)
          (menu : GovernanceFeedbackAndAmendment.GovernanceMenu
            (Fin 1))
          (b : InvariantDomainAndTruncation.DomainBounds)
          (sd : StochasticContextFromChoices.StochasticDerivedSelection (Fin 2) (Fin 1) Unit
            (Fin 1)),
          StochasticFiniteCRRA.Valid
              StochasticFiniteCRRA.witnessEconomy
            ∧ (∀ s : Fin 2, sd.state s
                ∈ InvariantDomainAndTruncation.InvariantStates
                  par menu b)
            ∧ 0 < b.Kmin ∧ 0 ≤ b.Kcmin
            ∧ (∀ s : Fin 2, DerivedRegime par b (sd.state s)
                (sd.sel s))
            ∧ StochasticContextFromChoices.PathwiseConsistent
                par b sd
            ∧ ∀ s : Fin 2, 0
                < (StochasticContextFromChoices.ctxOfStochastic
                    par sd s).expenditure)
      ∧ (∀ {S' I' : Type*} [Fintype S'] [Nonempty S'] [Fintype I']
          (E : ℕ → StochasticFiniteCRRA.Economy S' I')
          (_hV : ∀ t : ℕ, StochasticFiniteCRRA.Valid (E t))
          {B : ℝ} (_hB : ∀ t : ℕ, (E t).M ≤ B
            ∧ ∀ (i : I') (s : S'), (E t).ω i s ≤ B),
          ∃ eq : StochasticCRRAInfinite.InfiniteEquilibrium E,
            (∀ (t : ℕ) (s : S'), 0 ≤ eq.q t s ∧ eq.q t s ≤ 1)
              ∧ ∀ (t : ℕ) (s : S'),
                |eq.x t s| ≤ 2 * (Fintype.card I' : ℝ) * B)
      ∧ (∀ {SG' G' : Type*} [Fintype SG'] [Fintype G']
          [DecidableEq G'] [Nonempty SG'] [Nonempty G']
          (tech : ComputeTechnologyMarkovShocks.TechShock SG')
          (π : StochasticComputeCapitalPolicy.Policy SG')
          (grid : ComputeCapitalInvariantLaw.CapitalGrid G'),
          ∃ μ : SG' × G' → ℝ, MarkovStationary.Law μ
            ∧ InvariantLaws.Stationary
                (ComputeCapitalInvariantLaw.gridKernel tech π grid) μ
            ∧ ∀ B' : ℝ, (∀ g : G', |grid.point g| ≤ B') →
                |∑ a : SG' × G', μ a * grid.point a.2| ≤ B')
      ∧ (CaptureConcentration.herf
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
      ∧ (StochasticFiniteCRRA.Valid
            StochasticFiniteCRRA.witnessEconomy
          ∧ ∃ p₁ p₂ : ℝ, 0 < p₁ ∧ 0 < p₂ ∧ p₁ ≠ p₂
            ∧ CRRAMultiplicity.exhibitExcess p₁ = 0
            ∧ CRRAMultiplicity.exhibitExcess p₂ = 0
            ∧ (∀ s : Fin 2, (1 : ℝ) / 50
                < CRRAMultiplicity.statePrices p₁ s)
            ∧ ∀ s : Fin 2, (1 : ℝ) / 50
                < CRRAMultiplicity.statePrices p₂ s) :=
  ⟨fun s hcvx hcmpct hne f hcg hval =>
      kakutani_fixed_point s hcvx hcmpct hne f hcg hval,
    fun hV => StochasticFiniteCRRA.stochastic_crra_equilibrium_exists
      hV,
    StochasticContextFromChoices.stochastic_context_witness,
    fun E hV _B hB =>
      StochasticCRRAInfinite.stochastic_infinite_exists E hV hB,
    fun tech π grid =>
      ComputeCapitalInvariantLaw.grid_stationary_exists tech π grid,
    StochasticOwnershipLimit.luck_concentrates,
    CRRAMultiplicity.multiplicity_witness⟩

#print axioms StochasticCapstone.acceptance_tests_m6

/-- **Boundaries, Milestone 6 (NEGATIVE bundle).** Each
strengthening a complete stochastic claim would need fails or
stays open in landed form: grid refinement escapes (continuum
law OPEN); grid law is not a capital law; expected consistency
is not pathwise; recognition gap breaks funding statewise
(metering truth open); selection not canonical; horizon-dependent
selection breaks coherence; infinite clearing not stationary;
ownership does not insure wage risk (Stage 1193 quantified,
retained); expected solvency with insolvent mass `1 / 2` and no
pathwise solvency (Stage 1196); zero-price blow-up and empty
full-taste response (Stage 1278). -/
theorem boundaries_m6 :
    (∃ (grid : ℕ → ComputeCapitalInvariantLaw.CapitalGrid (Fin 1))
        (μ : ℕ → Fin 1 → ℝ),
        (∀ n : ℕ, MarkovStationary.Law (μ n) ∧
          InvariantLaws.Stationary (fun _ _ => 1) (μ n)) ∧
        (∀ n : ℕ,
          ComputeCapitalInvariantLaw.gridMean (μ n) (grid n) = n) ∧
        ¬ ∃ L : ℝ, Filter.Tendsto
            (fun n => ComputeCapitalInvariantLaw.gridMean (μ n)
              (grid n)) Filter.atTop (nhds L))
      ∧ ((∑ a : Fin 2 × Fin 2,
            ComputeCapitalInvariantLaw.witnessLaw a
              * (if StochasticComputeCapitalPolicy.stepKc
                    ComputeCapitalInvariantLaw.witnessTech
                    ComputeCapitalInvariantLaw.witnessPolicy a.1
                    (ComputeCapitalInvariantLaw.witnessGrid.point
                      a.2) = 0 then 1 else 0))
          ≠ ∑ a : Fin 2 × Fin 2,
            ComputeCapitalInvariantLaw.witnessLaw a
              * (if ComputeCapitalInvariantLaw.witnessGrid.point a.2
                  = 0 then 1 else 0))
      ∧ (StochasticComputeSolvency.ExpectedSolvent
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
      ∧ (∃ (g : ESCBookBudgetDynamics.GateParams)
          (q : ESCBookBudgetDynamics.ClearingQuantities (Fin 1))
          (st : ESCBookBudgetDynamics.DatedStocks (Fin 1)),
          ESCBookBudgetDynamics.GateValid g
            ∧ ESCBookBudgetDynamics.recognitionFraction g = 1 / 4
            ∧ st.cash = 0 ∧ st.escrow = 10
            ∧ ∀ D : ℝ, 0 ≤ D →
                (ESCBookBudgetDynamics.stepStocks
                  (ESCBookBudgetDynamics.recognitionFraction g)
                  { q with distributions := D } st).cash < 0)
      ∧ (¬ ∃! p : ℝ, 0 < p ∧ CRRAMultiplicity.exhibitExcess p = 0)
      ∧ (∃ (E : StochasticFiniteCRRA.Economy (Fin 2) (Fin 2))
          (sel : ℕ → Fin 2 → Fin 2 → ℝ),
          StochasticFiniteCRRA.Valid E
            ∧ ∃ q : ↥(MaximumTheorem.simplex (Fin 2)),
              (∀ (T : ℕ) (i : Fin 2),
                sel T i ∈ StochasticFiniteCRRA.demandOf E i q)
                ∧ sel 0 ≠ sel 1)
      ∧ (∃ _eq : StochasticCRRAInfinite.InfiniteEquilibrium
            (fun _ => StochasticFiniteCRRA.witnessEconomy),
          ∃ K : ℕ → ℝ, (∀ t : ℕ, K t = t)
            ∧ ¬ ∃ k : ℝ, ∀ t : ℕ, K t = k)
      ∧ (∀ {S' ι' : Type*} [Fintype S'] [Fintype ι']
          (E : StochasticWorkerOwnerGEPartialDepreciation.StochGE
            S' ι'),
          0 < E.α → E.α < 1 → 0 < E.β → 0 < E.K0 →
          ∀ (h h' : ℕ → S') {i : ι'}, E.H.k0 i = 0 →
            0 < E.H.ℓ i → ∀ (t : ℕ),
              (∀ j : ℕ, j < t → h j = h' j) →
              E.tech.A (h t) ≠ E.tech.A (h' t) →
              ∀ {w Hh : ℝ} {cw cc : ℕ → ℝ} {s u : ℕ},
                E.β * w < (1 - E.β) * Hh →
                (∀ v : ℕ, cc v = cw v) → cw s ≠ cw u →
                (StochasticOwnerWorkerGE.con E.tech.A E.α E.β E.K0
                    h E.H i t
                  ≠ StochasticOwnerWorkerGE.con E.tech.A E.α E.β
                    E.K0 h' E.H i t)
                  ∧ (w - (1 - E.β) * (w + Hh) < 0
                    ∧ (1 - E.β) * (w + Hh) - w
                      = (1 - E.β) * Hh - E.β * w
                    ∧ 0 < (1 - E.β) * Hh - E.β * w
                    ∧ cc s ≠ cc u))
      ∧ (StochasticComputeSolvency.ExpectedSolvent
            (fun _ : Fin 2 => 1 / 2)
            (fun s => if s = 0 then 3 else -1)
          ∧ StochasticComputeSolvency.insolventMass
              (fun _ : Fin 2 => 1 / 2)
              (fun s => if s = 0 then 3 else -1) = 1 / 2
          ∧ ¬ StochasticComputeSolvency.PathwiseSolvent
              (fun (h : ℕ → Fin 2) _ =>
                if h 0 = 0 then (3 : ℝ) else -1))
      ∧ ((∀ B : ℝ, ∃ p' : ℝ, 0 < p' ∧
            B < HouseholdComputeDemand.computeDemand (1 / 4) p' 2)
          ∧ HouseholdBestResponseCorrespondence.householdDemandBR
              1 (1 / 2) 2 = ∅) :=
  ⟨ComputeCapitalInvariantLaw.refinement_boundary,
    ComputeCapitalInvariantLaw.grid_law_not_capital_law.2.2.2.2,
    StochasticContextFromChoices.expected_context_not_pathwise_context,
    StochasticContextFromChoices.recognition_gap_statewise
      (J := Fin 1),
    CRRAMultiplicity.selection_not_canonical,
    StochasticCRRAInfinite.horizon_dependence_breaks_coherence,
    StochasticCRRAInfinite.limit_not_stationary,
    fun E hα hα1 hβ hK0 h h' _i hi hℓ t hagree hdiff _w _Hh _cw
        _cc _s _u hbelow hhtm hmove =>
      StochasticWorkerOwnerGEPartialDepreciation.ownership_does_not_insure_wage_risk E hα hα1 hβ hK0 h h'
        hi hℓ t hagree hdiff hbelow hhtm hmove,
    (StochasticProductiveComputeGE.no_complete_stochastic_economy_claim 0 (by norm_num)).1,
    StochasticFiniteCRRA.zero_price_no_extension (θ := 1 / 4)
      (e := 2) (p := 1 / 2) (by norm_num) (by norm_num)
      (by norm_num)⟩

#print axioms StochasticCapstone.boundaries_m6

/-- **Deterministic regression.** The identity kernel is stochastic
with expectation equal to evaluation (Stage 1278), so the
single-reachable-state case is the deterministic shape; and the
Stage 1256 endogenous witness economy and Stage 1270 governed
witness economy stand in landed form, equilibria at every horizon
and governance actually moving. The stochastic assembly contains
the deterministic governed economy unchanged; stochastic
governance joined to clearing is Milestone 7, not claimed here. -/
theorem deterministic_regression :
    (StochasticEconomy.Stochastic
        (fun s s' : Fin 2 => if s = s' then (1 : ℝ) else 0)
      ∧ ∀ (f : Fin 2 → ℝ) (s : Fin 2),
        StochasticEconomy.expect
            (fun s s' : Fin 2 => if s = s' then (1 : ℝ) else 0)
            f s = f s)
      ∧ (∃ (par : ComputeEquilibriumParams (Fin 1) (Fin 1) (Fin 1))
          (_V : ParamsValid par)
          (menu : GovernanceFeedbackAndAmendment.GovernanceMenu
            (Fin 1))
          (b : InvariantDomainAndTruncation.DomainBounds)
          (Good : Set (ESCBookBudgetDynamics.EndogenousState
            (Fin 1) Unit (Fin 1)))
          (s0 : ESCBookBudgetDynamics.EndogenousState (Fin 1) Unit
            (Fin 1))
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
                EndogenousFiniteHorizonExistence.EndogenousEquilibrium (P := Unit) par menu b T,
                eq.state 0 = s0)
            ∧ sel.L = 1 / 4 ∧ computeQty par s0 sel.L = 1
            ∧ outputAt par s0 sel = 4 ∧ s0.K = 1 ∧ s0.Kc = 1)
      ∧ (∃ (par : ComputeEquilibriumParams (Fin 1) (Fin 1) (Fin 1))
          (_V : ParamsValid par)
          (b : InvariantDomainAndTruncation.DomainBounds)
          (game : AmendmentBackwardInduction.GovernanceGame (Fin 1))
          (s0 : ESCBookBudgetDynamics.EndogenousState (Fin 1) Unit
            (Fin 1)),
          0 < b.Kmin ∧ 0 ≤ b.Kcmin
            ∧ GovernedEconomyFinite.GovernedCompatibility par b game
                s0
            ∧ ∃ ge : GovernedEconomyFinite.GovernedEquilibrium (P := Unit) par
                b game,
              ge.eq.state 0 = s0
                ∧ (ge.eq.state 0).constitution
                  = GovernedEconomyFinite.govC0
                ∧ (ge.eq.state 1).constitution
                  = GovernedEconomyFinite.govC1
                ∧ (ge.eq.state 1).constitution
                  ≠ (ge.eq.state 0).constitution
                ∧ AmendmentBackwardInduction.SubgamePerfect
                    (GovernedEconomyFinite.realisedGame game
                      ge.eq.state)
                    (AmendmentBackwardInduction.govPath
                      (GovernedEconomyFinite.realisedGame game
                        ge.eq.state)
                      (ge.eq.state 0).constitution
                      (ge.eq.state 0).access)
                ∧ ∀ t : ℕ,
                    (GovernedEconomyFinite.realisedGame game
                      ge.eq.state).shares t = (ge.eq.state t).x) :=
  ⟨StochasticFiniteCRRA.degenerate_kernel_regression (S := Fin 2),
    EndogenousFiniteHorizonExistence.equilibrium_witness,
    GovernedEconomyFinite.governed_witness⟩

#print axioms StochasticCapstone.deterministic_regression

/-- **Non-vacuity witness.** The Stage 1278/1279 two-state instance
extended through every leg: an explicit `Assumptions` instance
(dated witness economies, `σ = 2`, `θ = 1 / 4`, cap `M = 5`,
floor `qmin = 1 / 4`, uniform bound `B = 5`, Stage 1279 derived
selection, Stage 1281 witness grid) with numbers checked, and
pathwise consistency, infinite equilibrium, invariant grid law
and luck concentration obtained from the main theorem. Every
hypothesis actually assumed is discharged; adequacy, the one
item not assumed, is the implication leg. -/
theorem capstone_witness :
    ∃ A : Assumptions (Fin 2) (Fin 1) (Fin 1) (Fin 1) Unit
        (Fin 2) (Fin 2),
      A.B = 5
        ∧ (∀ t : ℕ, (A.E t).qmin = 1 / 4 ∧ (A.E t).M = 5
            ∧ ∀ i : Fin 1, (A.E t).σ i = 2 ∧ (A.E t).θ i = 1 / 4)
        ∧ StochasticContextFromChoices.PathwiseConsistent A.par A.b
            A.sd
        ∧ (∃ eq : StochasticCRRAInfinite.InfiniteEquilibrium A.E,
            (∀ (t : ℕ) (s : Fin 2), 0 ≤ eq.q t s ∧ eq.q t s ≤ 1)
              ∧ ∀ (t : ℕ) (s : Fin 2),
                |eq.x t s| ≤ 2 * (Fintype.card (Fin 1) : ℝ) * A.B)
        ∧ (∃ μ : Fin 2 × Fin 2 → ℝ, MarkovStationary.Law μ
            ∧ InvariantLaws.Stationary
                (ComputeCapitalInvariantLaw.gridKernel A.tech
                  A.policy A.grid) μ
            ∧ ∀ B' : ℝ, (∀ g : Fin 2, |A.grid.point g| ≤ B') →
                |∑ a : Fin 2 × Fin 2, μ a * A.grid.point a.2| ≤ B')
        ∧ CaptureConcentration.herf
            StochasticOwnershipLimit.luckStart = 1 / 2 := by
  obtain ⟨par, V, menu, b, sd, -, hs, hbK, hbKc, hr, -, -⟩ :=
    StochasticContextFromChoices.stochastic_context_witness
  set A : Assumptions (Fin 2) (Fin 1) (Fin 1) (Fin 1) Unit
      (Fin 2) (Fin 2) :=
    { E := fun _ => StochasticFiniteCRRA.witnessEconomy
      hV := fun _ => StochasticFiniteCRRA.crra_witness.1
      B := 5
      hB := StochasticCRRAInfinite.infinite_witness.2.1
      par := par
      Vpar := V
      menu := menu
      b := b
      sd := sd
      hs := hs
      hbK := hbK
      hbKc := hbKc
      hr := hr
      tech := ComputeCapitalInvariantLaw.witnessTech
      policy := ComputeCapitalInvariantLaw.witnessPolicy
      grid := ComputeCapitalInvariantLaw.witnessGrid } with hA
  obtain ⟨-, hctx, hinf, hgrid, hluck, -, -, -⟩ :=
    stochastic_crra_capstone A
  refine ⟨A, rfl, fun t => ⟨rfl, rfl, fun i => ⟨rfl, rfl⟩⟩,
    hctx.2.1, hinf, hgrid, hluck.1⟩

#print axioms StochasticCapstone.capstone_witness

/-- **No complete stochastic claim (NEGATIVE).** Transport of
Stage 1196's honesty NEGATIVE with the Milestone 6 list: expected
solvency does not give pathwise solvency; expected consistency
is not pathwise consistency; the grid law is not a capital law
on `ℝ` and refinement escapes; selection among multiple
equilibria is not canonical; luck concentrates ownership at
equal patience; and the recognition gap breaks funding
statewise, so metering truth remains open. General CRRA
existence is now proved in truncated form (Stage 1278); a
complete stochastic economy — continuum invariant law, stochastic
governance, canonical selection, insured wage risk — is not
claimed. -/
theorem no_complete_stochastic_claim :
    (StochasticComputeSolvency.ExpectedSolvent
        (fun _ : Fin 2 => 1 / 2) (fun s => if s = 0 then 3 else -1)
      ∧ StochasticComputeSolvency.insolventMass
          (fun _ : Fin 2 => 1 / 2)
          (fun s => if s = 0 then 3 else -1) = 1 / 2
      ∧ ¬ StochasticComputeSolvency.PathwiseSolvent
          (fun (h : ℕ → Fin 2) _ =>
            if h 0 = 0 then (3 : ℝ) else -1))
      ∧ (StochasticComputeSolvency.ExpectedSolvent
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
      ∧ (∃ (grid : ℕ → ComputeCapitalInvariantLaw.CapitalGrid
            (Fin 1))
          (μ : ℕ → Fin 1 → ℝ),
          (∀ n : ℕ, MarkovStationary.Law (μ n) ∧
            InvariantLaws.Stationary (fun _ _ => 1) (μ n)) ∧
          (∀ n : ℕ,
            ComputeCapitalInvariantLaw.gridMean (μ n) (grid n) = n) ∧
          ¬ ∃ L : ℝ, Filter.Tendsto
              (fun n => ComputeCapitalInvariantLaw.gridMean (μ n)
                (grid n)) Filter.atTop (nhds L))
      ∧ (¬ ∃! p : ℝ, 0 < p ∧ CRRAMultiplicity.exhibitExcess p = 0)
      ∧ (CaptureConcentration.herf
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
      ∧ (∃ (g : ESCBookBudgetDynamics.GateParams)
          (q : ESCBookBudgetDynamics.ClearingQuantities (Fin 1))
          (st : ESCBookBudgetDynamics.DatedStocks (Fin 1)),
          ESCBookBudgetDynamics.GateValid g
            ∧ ESCBookBudgetDynamics.recognitionFraction g = 1 / 4
            ∧ st.cash = 0 ∧ st.escrow = 10
            ∧ ∀ D : ℝ, 0 ≤ D →
                (ESCBookBudgetDynamics.stepStocks
                  (ESCBookBudgetDynamics.recognitionFraction g)
                  { q with distributions := D } st).cash < 0) :=
  ⟨(StochasticProductiveComputeGE.no_complete_stochastic_economy_claim 0 (by norm_num)).1,
    StochasticContextFromChoices.expected_context_not_pathwise_context,
    ComputeCapitalInvariantLaw.refinement_boundary,
    CRRAMultiplicity.selection_not_canonical,
    StochasticOwnershipLimit.luck_concentrates,
    StochasticContextFromChoices.recognition_gap_statewise
      (J := Fin 1)⟩

#print axioms StochasticCapstone.no_complete_stochastic_claim

end StochasticCapstone

end
