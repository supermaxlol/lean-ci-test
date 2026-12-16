/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import ComputeLossIncidence
import StochasticCapstone

/-!
# Pathwise solvency and risk sharing (Stage 1334)

Milestone 4 (stochastic closure), target 1334, recorded in the
closure map as covered: Stage 1192 separated the solvency
quantifiers, Stage 1194 characterised state-contingent risk
sharing, Stage 1201 proved statewise loss-incidence exhaustion,
and Stage 1284 retained the quantifier tags in the stochastic
capstone. This stage does not rebuild those results. It binds
them at one state type `S`, one household type `ι`, one bearer
type `κ` and one law, states exactly which leg each covering
stage discharges, and proves the small amount of glue the
separate statements do not contain. The only remainder named
by the map is a canonical-state restatement; Stage 1317 is a
separate draft and is not imported here, so that obligation is
carried as a named supplied interface field, following Stage
1331, and is never a conclusion.

**Coverage audit: what the covering stages discharge.**

* Stage 1192 (`StochasticComputeSolvency`): `implication_chain`
  (pathwise implies law solvency for every law, which implies
  expected solvency and zero insolvent mass),
  `reserve_sizing_worst_run` (solvency to a horizon exactly
  when opening cash covers every cumulative prefix deficit;
  refill reserve characterised separately),
  `ownership_no_default_stochastic` (ownership has no default
  state; fixed claims default exactly on `{s | R s < D}`),
  `degenerate_recovers`, and the NEGATIVEs
  `expected_solvent_not_pathwise`, `law_solvent_not_pathwise`,
  `refill_reserve_strict`, retained in `boundaries_negative`.
* Stage 1194 (`ComputeIncomeRiskSharing`):
  `wage_risk_insurable_only_contingently` (transfer `c₀ - w s`
  makes consumption constant, contingency necessary,
  state-independent transfers do not insure), `floor_capacity`
  (a floor is delivered with zero default exactly within
  worst-state resources; expected funding does not fund it),
  `aggregate_risk_unshareable`, `linear_equity_not_insurance`,
  `constant_income_no_risk`. Its Borch, nonlinear-dominance,
  convex-order and log-benchmark legs characterise optimal
  contracts and are not restated: this target needs no
  optimality content.
* Stage 1201 (`ComputeLossIncidence`): `incidence_exhausts`
  (statewise exhaustion implies expected bearer incidence
  summing to expected loss, total and bearer by bearer),
  `equity_incidence_proportional`,
  `fixed_claim_incidence_concentrated`,
  `equal_expected_incidence_not_equal_risk`. Its obsolescence,
  wage-channel, rationing and reserve-intertemporal legs assign
  incidence to specific channels and are not restated; the
  exhaustion identity they feed is what this target composes.
* Stage 1284 (`StochasticCapstone`): the retained tags.
  `boundaries_m6` keeps expected solvency with insolvent mass
  `1 / 2`, no law solvency and no pathwise solvency in the
  Milestone 6 boundary bundle; that leg is cited in
  `boundaries_negative`. The rest of Stage 1284 is equilibrium
  assembly belonging to Stages 1335 and 1336, not restated.

**What is genuinely new here.** Only the binding and its glue:
one package (`SolvencyRiskSharingPackage`) in which law, cash
path, income, balanced transfer and exhausting incidence live
on the same `S`, `ι` and `κ`; the headline composition at that
package; a statewise sharing floor implying law and expected
solvency with zero insolvent mass (`sharing_floor_solvency`);
a floor shortfall in a positive-mass state forcing positive
insolvent mass (`floor_shortfall_positive_mass`); bearer
capacities covering exhausting incidence covering the loss
(`incidence_capacity_covers`); a statewise loss bound bounding
expected loss (`expected_loss_bound`); and a new NEGATIVE,
`balanced_transfer_not_solvency`: budget balance alone does
not keep any household solvent, so the floor hypothesis cannot
be dropped. Everything else is citation in landed form.

**Results.**

* `SolvencyRiskSharingPackage`, `package_solvency_chain`,
  `package_accounting`: the supplied binding data (each field
  own line and type, Stage 1317 interface as supplied `Prop`
  field) and its solvency chain and accounting.
* `pathwise_solvency_and_risk_sharing` (headline): pathwise
  solvency of the package cash path implies law and expected
  solvency with zero insolvent mass, aggregate conservation
  with the some-household form, statewise and expected
  incidence exhaustion, canonical interface passed through.
* `reserve_sizing_binding`, `floor_capacity_binding`,
  `wage_risk_binding`: Stages 1192/1194 cited at the common
  state type; the wage leg adds solvency of the constant
  consumption when `0 ≤ c₀`.
* `sharing_floor_solvency`, `floor_shortfall_positive_mass`,
  `incidence_capacity_covers`, `expected_loss_bound`: the new
  glue named above.
* `ownership_vs_fixed_claim`, `equity_incidence_binding`:
  Stage 1192 ownership legs with Stage 1201 fixed-claim
  concentration at the same revenue and face value (leverage
  and low/high-state legs not restated), and proportional
  equity incidence with expected exhaustion.
* `boundaries_negative` (NEGATIVE bundle, retained) and
  `balanced_transfer_not_solvency` (NEGATIVE, new).
* `degenerate_regression`: constant cash and income recover
  the deterministic statements.
* `witnessPackage`, `witness_pathwise`,
  `pathwise_risk_sharing_witness` (non-vacuity): two states,
  households and bearers, law `1 / 2` each state, cash `3` and
  `1`, income `2` and `4`, balanced transfer moving `1`
  against the state, loss `2` and `4` split evenly, canonical
  interface instantiated by a concrete proved cash bound,
  headline applied there.

**Built on.** Stage 1192 (`PathwiseSolvent`, `LawSolvent`,
`ExpectedSolvent`, `insolventMass`, `budgetOf`,
`implication_chain`, `reserve_sizing_worst_run`,
`ownership_no_default_stochastic`, `degenerate_recovers`, its
three NEGATIVEs), Stage 1194 (`Income`, `Transfer`, `Balanced`,
`wage_risk_insurable_only_contingently`, `floor_capacity`,
`aggregate_risk_unshareable`, `linear_equity_not_insurance`,
`constant_income_no_risk`), Stage 1201 (`Incidence`,
`Exhausts`, `equityIncidence`, `cappedIncidence`,
`incidence_exhausts`, `equity_incidence_proportional`,
`fixed_claim_incidence_concentrated`,
`equal_expected_incidence_not_equal_risk`), Stage 1284
(`boundaries_m6` tag leg), Stage 1110 (`MarkovStationary.Law`,
through the covering stages). Citations with section-implicit
parameters supply named arguments.

**Status: PARTIAL.** The covered content is composed at one
package and the glue is proved, but the package data are
supplied, not derived: law, cash path and its state-cash link,
income process, balanced transfer and incidence assignment are
fields, and pathwise solvency is a headline hypothesis, not
derived from an equilibrium. Stage 1317 canonical coherence is
a supplied interface field, not imported or proved; when
Stage 1317 integrates, that field is instantiated by its
coherence statement and discharged by its theorem. Draft, not
yet compiled; CI is the first compiler. Manifest, lakefile and
axiom-log entries follow CI confirmation.

**Not claimed.** Expected or law solvency implying pathwise
solvency (the separation is retained). Balanced transfers,
dividends or ownership shares insuring any household.
Aggregate risk removed by sharing or financing structure.
Existence of a pathwise-solvent equilibrium or optimal
contract market (Stages 1335, 1336). Canonical-state coherence
(Stage 1317 interface). Continuum capital state space or
invariant law on it (Stages 1332, 1333). Any almost-sure
statement: no measure on histories in this wave. Any number
about a real economy.
-/

namespace PathwiseSolvencyAndRiskSharing

open scoped BigOperators

variable {S ι κ : Type*} [Fintype S] [Fintype ι] [Fintype κ]

/-- **The supplied data of the binding.** One law, one cash path
with its state-cash link, one income process with a balanced
transfer, and one exhausting incidence, all on the same state,
household and bearer types. Every field is supplied, not
derived; `canonical1317` is the Stage 1317 canonical-state
interface carried as a hypothesis, in the pattern of Stage
1331. Each field carries its own type on its own line. -/
structure SolvencyRiskSharingPackage (S ι κ : Type*)
    [Fintype S] [Fintype ι] [Fintype κ] where
  law : S → ℝ
  law_is_law : MarkovStationary.Law law
  cashPath : (ℕ → S) → ℕ → ℝ
  cashState : S → ℝ
  cash_link : ∀ s : S, ∃ h : ℕ → S, ∃ t : ℕ,
    cashState s = cashPath h t
  income : ComputeIncomeRiskSharing.Income S ι
  transfer : ComputeIncomeRiskSharing.Transfer S ι
  transfer_balanced : ComputeIncomeRiskSharing.Balanced transfer
  loss : S → ℝ
  incidence : ComputeLossIncidence.Incidence S κ
  incidence_exhausts_loss :
    ComputeLossIncidence.Exhausts loss incidence
  canonical1317 : Prop
  canonical1317_holds : canonical1317

/-- **The solvency chain at one package.** Pathwise solvency of
the package cash path (supplied hypothesis) implies law
solvency, expected solvency and zero insolvent mass for the
package state cash under the package law: Stage 1192
`implication_chain` at the package data, with the cash link
field supplying the realisation of each state's cash on a
history. -/
theorem package_solvency_chain
    (pkg : SolvencyRiskSharingPackage S ι κ)
    (hpath : StochasticComputeSolvency.PathwiseSolvent
      pkg.cashPath) :
    StochasticComputeSolvency.LawSolvent pkg.law pkg.cashState
      ∧ StochasticComputeSolvency.ExpectedSolvent pkg.law
        pkg.cashState
      ∧ StochasticComputeSolvency.insolventMass pkg.law
        pkg.cashState = 0 := by
  obtain ⟨hpath_law, hlaw_expected, hlaw_mass⟩ :=
    StochasticComputeSolvency.implication_chain (S := S)
      pkg.cashPath pkg.cashState pkg.cash_link pkg.law
      pkg.law_is_law
  have hlaw : StochasticComputeSolvency.LawSolvent pkg.law
      pkg.cashState := hpath_law hpath
  exact ⟨hlaw, hlaw_expected hlaw, hlaw_mass hlaw⟩

/-- **Sharing and incidence accounting at one package.**
Balanced transfers conserve aggregate income in every state and
cannot lift every household in a lower-aggregate state
(Stage 1194 `aggregate_risk_unshareable`); the package
incidence exhausts the package loss statewise and in
expectation under the package law, in total and bearer by
bearer (Stage 1201 `incidence_exhausts`); the supplied
canonical interface is passed through. -/
theorem package_accounting
    (pkg : SolvencyRiskSharingPackage S ι κ) :
    (∀ s : S, ∑ i, (pkg.income i s + pkg.transfer i s)
        = ∑ i, pkg.income i s)
      ∧ (∀ s₁ s₂ : S, ∑ i, pkg.income i s₁
          < ∑ i, pkg.income i s₂ →
          ∃ i : ι, pkg.income i s₁ + pkg.transfer i s₁
            < pkg.income i s₂ + pkg.transfer i s₂)
      ∧ (∀ s : S, ∑ k, pkg.incidence k s = pkg.loss s)
      ∧ (∑ s, pkg.law s * ∑ k, pkg.incidence k s
          = ∑ s, pkg.law s * pkg.loss s)
      ∧ (∑ k, ∑ s, pkg.law s * pkg.incidence k s
          = ∑ s, pkg.law s * pkg.loss s)
      ∧ pkg.canonical1317 := by
  obtain ⟨hconserve, hsome⟩ :=
    ComputeIncomeRiskSharing.aggregate_risk_unshareable
      (S := S) (ι := ι) pkg.income pkg.transfer
      pkg.transfer_balanced
  obtain ⟨hstate, hexpected, hbearer⟩ :=
    ComputeLossIncidence.incidence_exhausts (S := S) (κ := κ)
      pkg.loss pkg.incidence pkg.incidence_exhausts_loss pkg.law
  exact ⟨hconserve, hsome, hstate, hexpected, hbearer,
    pkg.canonical1317_holds⟩

/-- **Headline: pathwise solvency and risk sharing, composed.**
At one package, pathwise solvency of the cash path implies law
and expected solvency with zero insolvent mass, balanced
sharing conserves aggregate income statewise with the
some-household form, incidence exhausts the loss statewise and
in expectation, and the supplied Stage 1317 interface is
carried through. Pathwise solvency, the package data and the
canonical interface are supplied; the implications and the
accounting are the covering stages composed, not rebuilt. -/
theorem pathwise_solvency_and_risk_sharing
    (pkg : SolvencyRiskSharingPackage S ι κ)
    (hpath : StochasticComputeSolvency.PathwiseSolvent
      pkg.cashPath) :
    StochasticComputeSolvency.LawSolvent pkg.law pkg.cashState
      ∧ StochasticComputeSolvency.ExpectedSolvent pkg.law
        pkg.cashState
      ∧ StochasticComputeSolvency.insolventMass pkg.law
        pkg.cashState = 0
      ∧ (∀ s : S, ∑ i, (pkg.income i s + pkg.transfer i s)
          = ∑ i, pkg.income i s)
      ∧ (∀ s₁ s₂ : S, ∑ i, pkg.income i s₁
          < ∑ i, pkg.income i s₂ →
          ∃ i : ι, pkg.income i s₁ + pkg.transfer i s₁
            < pkg.income i s₂ + pkg.transfer i s₂)
      ∧ (∀ s : S, ∑ k, pkg.incidence k s = pkg.loss s)
      ∧ (∑ s, pkg.law s * ∑ k, pkg.incidence k s
          = ∑ s, pkg.law s * pkg.loss s)
      ∧ (∑ k, ∑ s, pkg.law s * pkg.incidence k s
          = ∑ s, pkg.law s * pkg.loss s)
      ∧ pkg.canonical1317 := by
  obtain ⟨hlaw, hexpected, hmass⟩ :=
    package_solvency_chain (S := S) (ι := ι) (κ := κ) pkg hpath
  obtain ⟨hconserve, hsome, hstate, hexp_inc, hbearer,
    hcanonical⟩ :=
    package_accounting (S := S) (ι := ι) (κ := κ) pkg
  exact ⟨hlaw, hexpected, hmass, hconserve, hsome, hstate,
    hexp_inc, hbearer, hcanonical⟩

omit [Fintype S] in
/-- **Reserve sizing, cited at the common state type.** Stage
1192 `reserve_sizing_worst_run` in landed form: solvency to
horizon `T` on every history holds exactly when opening cash
covers every cumulative prefix deficit, the refill reserve is
the largest window deficit, and refill solvency implies plain
solvency. The last leg is the deficit bound read as
non-negative cash `R0` plus cumulative net flow, which is the
form the headline's pathwise hypothesis takes for a budget
path. The reserve requirement is derived from the worst run,
not supplied and not sized from the mean. -/
theorem reserve_sizing_binding (f : (ℕ → S) → ℕ → ℝ) (R0 : ℝ)
    (hR0 : 0 ≤ R0) (T N : ℕ) :
    ((∀ h : ℕ → S,
        (StochasticComputeSolvency.budgetOf (f h) R0).Solvent T)
      ↔ ∀ h : ℕ → S, ∀ t : ℕ, t ≤ T →
        -(∑ s ∈ Finset.range t, f h s) ≤ R0)
      ∧ ((∀ h : ℕ → S, ∀ t : ℕ, t < N →
          max (- f h t) 0 ≤
            R0 - RepeatedShocks.d (fun s : ℕ => - f h s) t)
        ↔ ∀ h : ℕ → S, ∀ t : ℕ, t ≤ N →
          RepeatedShocks.d (fun s : ℕ => - f h s) t ≤ R0)
      ∧ ((∀ h : ℕ → S, ∀ t : ℕ, t ≤ N →
          RepeatedShocks.d (fun s : ℕ => - f h s) t ≤ R0) →
        ∀ h : ℕ → S,
          (StochasticComputeSolvency.budgetOf (f h) R0).Solvent N)
      ∧ ((∀ h : ℕ → S, ∀ t : ℕ, t ≤ T →
          -(∑ s ∈ Finset.range t, f h s) ≤ R0) →
        ∀ h : ℕ → S, ∀ t : ℕ, t ≤ T →
          0 ≤ R0 + ∑ s ∈ Finset.range t, f h s) := by
  obtain ⟨hiff, hrefill, himplies⟩ :=
    StochasticComputeSolvency.reserve_sizing_worst_run (S := S)
      f R0 hR0 T N
  refine ⟨hiff, hrefill, himplies, fun hdef h t ht => ?_⟩
  have hbound := hdef h t ht
  linarith

/-- **Floor capacity, cited at the common state type.** Stage
1194 `floor_capacity` in landed form: statewise coverage
`F ≤ Y s + B s` delivers exact payout `F` with zero default, a
shortfall state gives a strict shortfall there, and the
two-state example is solvent in expectation in the Stage 1192
sense while short in the bad state. The floor is funded
statewise or not at all; expected funding is the NEGATIVE
content of the third leg. -/
theorem floor_capacity_binding (Y B : S → ℝ)
    (hY : ∀ s : S, 0 ≤ Y s) (hB : ∀ s : S, 0 ≤ B s)
    {F : ℝ} (hF0 : 0 ≤ F) :
    ((∀ s : S, F ≤ Y s + B s) →
      (∀ s : S, min F (Y s + B s) = F) ∧
      (∀ s : S, 0 ≤ min F (Y s + B s)
        ∧ min F (Y s + B s) ≤ Y s + B s))
      ∧ (∀ s₀ : S, Y s₀ + B s₀ < F →
        min F (Y s₀ + B s₀) = Y s₀ + B s₀
          ∧ 0 < F - min F (Y s₀ + B s₀))
      ∧ (StochasticComputeSolvency.ExpectedSolvent
            (fun _ : Fin 2 => 1 / 2)
            (fun s : Fin 2 =>
              (if s = 0 then (0 : ℝ) else 10) + 0 - 4)
          ∧ (if (0 : Fin 2) = 0 then (0 : ℝ) else 10) + 0 < 4) :=
  ComputeIncomeRiskSharing.floor_capacity (S := S) Y B hY hB hF0

/-- **A floor shortfall in a positive-mass state is positive
insolvent mass (new glue).** If resources `Y s₀ + B s₀` fall
short of the floor `F` in a state `s₀` carrying positive law
mass, then cash measured as payout minus floor,
`min F (Y s + B s) - F`, has strictly positive insolvent mass
in the Stage 1192 sense, and law solvency of that cash fails.
Stage 1194 gives the strict shortfall; the mass conclusion is
the binding to Stage 1192's `insolventMass` that neither
statement contains alone. -/
theorem floor_shortfall_positive_mass (μ Y B : S → ℝ)
    (hμ : MarkovStationary.Law μ) {F : ℝ} (s₀ : S)
    (hμs₀ : 0 < μ s₀) (hshort : Y s₀ + B s₀ < F) :
    0 < StochasticComputeSolvency.insolventMass μ
        (fun s : S => min F (Y s + B s) - F)
      ∧ ¬ StochasticComputeSolvency.LawSolvent μ
        (fun s : S => min F (Y s + B s) - F) := by
  have hneg : min F (Y s₀ + B s₀) - F < 0 := by
    rw [min_eq_right hshort.le]
    linarith
  have hterm : (if min F (Y s₀ + B s₀) - F < 0 then μ s₀ else 0)
      ≤ StochasticComputeSolvency.insolventMass μ
        (fun s : S => min F (Y s + B s) - F) :=
    Finset.single_le_sum
      (f := fun s : S =>
        if min F (Y s + B s) - F < 0 then μ s else 0)
      (fun (s : S) (_ : s ∈ Finset.univ) => by
        by_cases hs : min F (Y s + B s) - F < 0
        · rw [ite_eq_left hs]
          exact hμ.1 s
        · rw [ite_eq_right hs])
      (Finset.mem_univ s₀)
  rw [ite_eq_left hneg] at hterm
  refine ⟨lt_of_lt_of_le hμs₀ hterm, fun hlaw => ?_⟩
  have hge := hlaw s₀ (ne_of_gt hμs₀)
  dsimp only at hge
  linarith

/-- **Wage risk insurable only contingently, with solvency of
the insured consumption.** Stage 1194
`wage_risk_insurable_only_contingently` in landed form, plus
the binding to Stage 1192: when the constant consumption level
satisfies `0 ≤ c₀`, the insured consumption `w s + (c₀ - w s)`
is non-negative in every state, law solvent and expected
solvent under `μ`. Contingency is necessary, a
state-independent transfer does not insure, and what the
contingent transfer delivers is solvency in every quantifier,
not merely in expectation. -/
theorem wage_risk_binding (μ w : S → ℝ)
    (hμ : MarkovStationary.Law μ) (c₀ : ℝ) (hc₀ : 0 ≤ c₀) :
    (∀ s : S, w s + (c₀ - w s) = c₀)
      ∧ CorrelatedComputeShockLaw.cov μ w (fun s : S => c₀ - w s)
        = (∑ s, μ s * w s) ^ 2 - ∑ s, μ s * w s ^ 2
      ∧ CorrelatedComputeShockLaw.cov μ w (fun s : S => c₀ - w s)
        ≤ 0
      ∧ (∀ τ : S → ℝ, ∀ s₁ s₂ : S,
          w s₁ + τ s₁ = w s₂ + τ s₂ → τ s₁ - τ s₂ = w s₂ - w s₁)
      ∧ (∀ (τ : S → ℝ) (t : ℝ), (∀ s : S, τ s = t) →
          ∀ s₁ s₂ : S, w s₁ ≠ w s₂ →
            w s₁ + τ s₁ ≠ w s₂ + τ s₂)
      ∧ (∀ s : S, 0 ≤ w s + (c₀ - w s))
      ∧ StochasticComputeSolvency.LawSolvent μ
        (fun s : S => w s + (c₀ - w s))
      ∧ StochasticComputeSolvency.ExpectedSolvent μ
        (fun s : S => w s + (c₀ - w s)) := by
  obtain ⟨hconst, hcov, hcov_le, hnecessary, hshare⟩ :=
    ComputeIncomeRiskSharing.wage_risk_insurable_only_contingently
      (S := S) μ w hμ c₀
  have hnonneg : ∀ s : S, 0 ≤ w s + (c₀ - w s) := by
    intro s
    rw [hconst s]
    exact hc₀
  have hlaw : StochasticComputeSolvency.LawSolvent μ
      (fun s : S => w s + (c₀ - w s)) :=
    fun s _ => hnonneg s
  have hexpected : StochasticComputeSolvency.ExpectedSolvent μ
      (fun s : S => w s + (c₀ - w s)) := by
    unfold StochasticComputeSolvency.ExpectedSolvent
    apply Finset.sum_nonneg
    intro s _
    exact mul_nonneg (hμ.1 s) (hnonneg s)
  exact ⟨hconst, hcov, hcov_le, hnecessary, hshare, hnonneg,
    hlaw, hexpected⟩

omit [Fintype ι] in
/-- **A statewise sharing floor gives solvency in every
quantifier (new glue).** If post-transfer consumption
`income i s + transfer i s` is bounded below by a non-negative
floor in every state, for every household, then each
household's consumption is law solvent and expected solvent
under `μ` with zero insolvent mass, by Stage 1192
`implication_chain`. The floor hypothesis is supplied, and
`balanced_transfer_not_solvency` shows it cannot be replaced
by budget balance of the transfer: balance reallocates, the
floor is what keeps households solvent. -/
theorem sharing_floor_solvency (μ : S → ℝ)
    (hμ : MarkovStationary.Law μ)
    (income : ComputeIncomeRiskSharing.Income S ι)
    (transfer : ComputeIncomeRiskSharing.Transfer S ι)
    (floor : ℝ) (hfloor0 : 0 ≤ floor)
    (hfloor : ∀ i : ι, ∀ s : S,
      floor ≤ income i s + transfer i s) :
    ∀ i : ι,
      StochasticComputeSolvency.LawSolvent μ
          (fun s : S => income i s + transfer i s)
        ∧ StochasticComputeSolvency.ExpectedSolvent μ
          (fun s : S => income i s + transfer i s)
        ∧ StochasticComputeSolvency.insolventMass μ
          (fun s : S => income i s + transfer i s) = 0 := by
  intro i
  have hlaw : StochasticComputeSolvency.LawSolvent μ
      (fun s : S => income i s + transfer i s) := by
    intro s _
    have hbound := hfloor i s
    dsimp only
    linarith
  obtain ⟨-, hlaw_expected, hlaw_mass⟩ :=
    StochasticComputeSolvency.implication_chain (S := S)
      (fun (h : ℕ → S) (_ : ℕ) =>
        income i (h 0) + transfer i (h 0))
      (fun s : S => income i s + transfer i s)
      (fun s : S => ⟨fun _ : ℕ => s, 0, rfl⟩) μ hμ
  exact ⟨hlaw, hlaw_expected hlaw, hlaw_mass hlaw⟩

omit [Fintype S] in
/-- **Bearer capacities covering incidence cover the loss (new
glue).** If an incidence structure exhausts the loss statewise
(Stage 1201 `Exhausts`) and each bearer's incidence is within
that bearer's capacity in a state, then total capacity in that
state covers the loss. This is the solvency reading of
exhaustion: a loss is funded exactly when the bearers it is
assigned to can carry it, and no assignment to bearers without
capacity funds it, whatever the expected incidence. -/
theorem incidence_capacity_covers (L : S → ℝ)
    (inc : ComputeLossIncidence.Incidence S κ)
    (hExhausts : ComputeLossIncidence.Exhausts L inc)
    (capacity : κ → S → ℝ)
    (hcapacity : ∀ k : κ, ∀ s : S, inc k s ≤ capacity k s)
    (s : S) :
    L s ≤ ∑ k, capacity k s := by
  rw [← hExhausts s]
  exact Finset.sum_le_sum
    (fun (k : κ) (_ : k ∈ Finset.univ) => hcapacity k s)

/-- **A statewise loss bound bounds expected loss (new glue).**
If `L s ≤ M` in every state, expected loss under any law `μ`
is at most `M`. The direction matters: this is the statewise
statement implying the expectation statement, as in Stage 1192
`implication_chain`; the converse is the retained NEGATIVE
`expected_solvent_not_pathwise`, and no expected bound is
promoted to a statewise one anywhere in this stage. -/
theorem expected_loss_bound (μ L : S → ℝ)
    (hμ : MarkovStationary.Law μ) (M : ℝ)
    (hL : ∀ s : S, L s ≤ M) :
    ∑ s, μ s * L s ≤ M := by
  calc ∑ s, μ s * L s ≤ ∑ s, μ s * M :=
        Finset.sum_le_sum
          (fun (s : S) (_ : s ∈ Finset.univ) =>
            mul_le_mul_of_nonneg_left (hL s) (hμ.1 s))
    _ = M := by
        rw [← Finset.sum_mul, hμ.2, one_mul]

/-- **Ownership has no default state; fixed claims concentrate
incidence.** Stage 1192 `ownership_no_default_stochastic`
composed with the concentration legs of Stage 1201
`fixed_claim_incidence_concentrated` at the same revenue `R`
and face value `D`: an ownership share `α ≤ 1` of realised
revenue has zero shortfall in every state and an empty default
set; expected shortfall and insolvent mass for the fixed claim
are positive exactly when a positive-mass state has `R s < D`;
against capital `D + E` the owners bear loss first up to the
cushion `E`, claimants bear exactly the shortfall beyond it,
positive exactly in the default states, and total incidence
exhausts the loss. Risk is moved to the owner, not removed;
what ownership removes is the default state. The
leverage-amplification and low/high-state comparison legs of
Stage 1201 are not restated. -/
theorem ownership_vs_fixed_claim (α D E : ℝ) (hα1 : α ≤ 1)
    (hE : 0 ≤ E) (R μ : S → ℝ) (hR : ∀ s : S, 0 ≤ R s)
    (hμ : MarkovStationary.Law μ) :
    (∀ s : S, ShockIncidence.shortfall (α * R s) (R s) = 0)
      ∧ Finset.univ.filter (fun s : S => R s < α * R s) = ∅
      ∧ (0 < ShockIncidence.E μ
            (fun s : S => ShockIncidence.shortfall D (R s))
          ↔ ∃ s : S, 0 < μ s ∧ R s < D)
      ∧ (0 < StochasticComputeSolvency.insolventMass μ
            (fun s : S => R s - D)
          ↔ ∃ s : S, 0 < μ s ∧ R s < D)
      ∧ ComputeLossIncidence.Exhausts
          (fun s : S => max ((D + E) - R s) 0)
          (ComputeLossIncidence.cappedIncidence E
            (fun s : S => max ((D + E) - R s) 0))
      ∧ (∀ s : S, ComputeLossIncidence.cappedIncidence E
            (fun s : S => max ((D + E) - R s) 0) 1 s
          = ShockIncidence.shortfall D (R s))
      ∧ (∀ s : S, 0 < ComputeLossIncidence.cappedIncidence E
            (fun s : S => max ((D + E) - R s) 0) 1 s
          ↔ s ∈ ShockIncidence.defaults D R)
      ∧ (∀ s : S, ComputeLossIncidence.cappedIncidence E
            (fun s : S => max ((D + E) - R s) 0) 0 s ≤ E) := by
  obtain ⟨hown_shortfall, hown_default, hfixed_expected,
    hfixed_mass⟩ :=
    StochasticComputeSolvency.ownership_no_default_stochastic
      (S := S) (α := α) (D := D) (R := R) (μ := μ) hα1 hR hμ
  obtain ⟨hexhausts, hclaimant, hpositive, howner, -, -, -⟩ :=
    ComputeLossIncidence.fixed_claim_incidence_concentrated
      (S := S) D E hE R
  exact ⟨hown_shortfall, hown_default, hfixed_expected,
    hfixed_mass, hexhausts, hclaimant, hpositive, howner⟩

/-- **Proportional equity incidence, statewise and in
expectation.** Stage 1201 `equity_incidence_proportional`
composed with `incidence_exhausts` at a supplied law `π`: loss
split in proportion to shares exhausts the loss, is
non-negative, has zero shortfall against the loss itself, is
strictly positive for a positive share of a positive loss, has
state ratio equal to the loss ratio whatever the share, and
has expected bearer incidence summing to expected loss in
total and bearer by bearer. Proportional incidence tracks the
loss state by state, which is exactly why ownership alone does
not insure. -/
theorem equity_incidence_binding (w : κ → ℝ)
    (hw1 : ∑ k, w k = 1) (hw0 : ∀ k : κ, 0 ≤ w k)
    (L : S → ℝ) (hL : ∀ s : S, 0 < L s) (π : S → ℝ) :
    ComputeLossIncidence.Exhausts L
        (ComputeLossIncidence.equityIncidence w L)
      ∧ (∀ k : κ, ∀ s : S,
          ComputeLossIncidence.equityIncidence w L k s
            = w k * L s
          ∧ 0 ≤ ComputeLossIncidence.equityIncidence w L k s)
      ∧ (∀ k : κ, ∀ s : S,
          ShockIncidence.shortfall (w k * L s) (L s) = 0)
      ∧ (∀ k : κ, ∀ s : S, 0 < w k →
          0 < ComputeLossIncidence.equityIncidence w L k s)
      ∧ (∀ k : κ, ∀ s s' : S, 0 < w k →
          ComputeLossIncidence.equityIncidence w L k s
            / ComputeLossIncidence.equityIncidence w L k s'
          = L s / L s')
      ∧ (∑ s, π s
            * ∑ k, ComputeLossIncidence.equityIncidence w L k s
          = ∑ s, π s * L s)
      ∧ (∑ k, ∑ s, π s
            * ComputeLossIncidence.equityIncidence w L k s
          = ∑ s, π s * L s) := by
  obtain ⟨hexhausts, hproportional, hshortfall, hpositive,
    hratio⟩ :=
    ComputeLossIncidence.equity_incidence_proportional
      (S := S) (κ := κ) w hw1 hw0 L hL
  obtain ⟨-, hexpected, hbearer⟩ :=
    ComputeLossIncidence.incidence_exhausts (S := S) (κ := κ)
      L (ComputeLossIncidence.equityIncidence w L) hexhausts π
  exact ⟨hexhausts, hproportional, hshortfall, hpositive,
    hratio, hexpected, hbearer⟩

/-- **Boundaries (NEGATIVE bundle, retained in landed form).**
Each strengthening of the headline that a complete
pathwise-solvency and risk-sharing claim would need fails at
exhibited numbers or in quantified form: expected solvency
with expected cash `1 > 0` and insolvent mass `1 / 2` is
neither law nor pathwise solvency (Stage 1192
`expected_solvent_not_pathwise`); law solvency on the support
of one law does not cover a zero-mass insolvent state (Stage
1192 `law_solvent_not_pathwise`); a path solvent at every date
can fail the refill reserve, because early surpluses are not
banked above target (Stage 1192 `refill_reserve_strict`);
linear equity payouts covary with the dividend pool and can
amplify wage risk (Stage 1194 `linear_equity_not_insurance`,
quantified); equal expected incidence is ranked strictly by
every strictly concave utility in favour of the flat profile
(Stage 1201 `equal_expected_incidence_not_equal_risk`,
quantified); and the Stage 1284 capstone retains the same
quantifier split in `boundaries_m6`, cited here as the tag
leg. No leg is reproved; the bundle is the boundary of the
headline stated in one place. -/
theorem boundaries_negative :
    (StochasticComputeSolvency.ExpectedSolvent
          (fun _ : Fin 2 => 1 / 2)
          (fun s : Fin 2 => if s = 0 then 3 else -1)
        ∧ (0 : ℝ) < ∑ s : Fin 2, (1 / 2 : ℝ)
            * (if s = 0 then (3 : ℝ) else -1)
        ∧ StochasticComputeSolvency.insolventMass
            (fun _ : Fin 2 => 1 / 2)
            (fun s : Fin 2 => if s = 0 then 3 else -1) = 1 / 2
        ∧ ¬ StochasticComputeSolvency.LawSolvent
            (fun _ : Fin 2 => 1 / 2)
            (fun s : Fin 2 => if s = 0 then 3 else -1)
        ∧ ¬ StochasticComputeSolvency.PathwiseSolvent
            (fun (h : ℕ → Fin 2) (_ : ℕ) =>
              if h 0 = 0 then (3 : ℝ) else -1))
      ∧ (StochasticComputeSolvency.LawSolvent
            (fun s : Fin 2 => if s = 0 then 1 else 0)
            (fun s : Fin 2 => if s = 0 then 3 else -1)
          ∧ StochasticComputeSolvency.ExpectedSolvent
            (fun s : Fin 2 => if s = 0 then 1 else 0)
            (fun s : Fin 2 => if s = 0 then 3 else -1)
          ∧ StochasticComputeSolvency.insolventMass
              (fun s : Fin 2 => if s = 0 then 1 else 0)
              (fun s : Fin 2 => if s = 0 then 3 else -1) = 0
          ∧ ¬ StochasticComputeSolvency.PathwiseSolvent
              (fun (h : ℕ → Fin 2) (_ : ℕ) =>
                if h 0 = 0 then (3 : ℝ) else -1))
      ∧ (∃ (f : (ℕ → Fin 1) → ℕ → ℝ) (R0 : ℝ),
          (∀ h : ℕ → Fin 1,
            (StochasticComputeSolvency.budgetOf (f h) R0).Solvent
              2)
          ∧ ¬ (∀ h : ℕ → Fin 1, ∀ t : ℕ, t ≤ 2 →
              RepeatedShocks.d (fun s : ℕ => - f h s) t ≤ R0))
      ∧ (∀ (μ w D : S → ℝ) (β : ℝ),
          CorrelatedComputeShockLaw.cov μ w (fun s : S => β * D s)
            = β * CorrelatedComputeShockLaw.cov μ w D
          ∧ 0 < CorrelatedComputeShockLaw.cov
              (fun _ : Fin 2 => 1 / 2)
              (fun s : Fin 2 => if s = 0 then (0 : ℝ) else 2)
              (fun s : Fin 2 => if s = 0 then (0 : ℝ) else 2)
          ∧ ∀ s₁ s₂ : S, 0 < β → D s₁ < D s₂ →
              w s₂ - w s₁
                < (w s₂ + β * D s₂) - (w s₁ + β * D s₁))
      ∧ (∀ c : ℝ, ((1 : ℝ) + 1) / 2 = (0 + 2) / 2
          ∧ ∀ u : ℝ → ℝ, StrictConcaveOn ℝ Set.univ u →
              (u (c - 0) + u (c - 2)) / 2 < u (c - 1))
      ∧ (StochasticComputeSolvency.ExpectedSolvent
            (fun _ : Fin 2 => 1 / 2)
            (fun s : Fin 2 => if s = 0 then 3 else -1)
          ∧ StochasticComputeSolvency.insolventMass
              (fun _ : Fin 2 => 1 / 2)
              (fun s : Fin 2 => if s = 0 then 3 else -1) = 1 / 2
          ∧ ¬ StochasticComputeSolvency.LawSolvent
              (fun _ : Fin 2 => 1 / 2)
              (fun s : Fin 2 => if s = 0 then 3 else -1)
          ∧ ¬ StochasticComputeSolvency.PathwiseSolvent
              (fun (h : ℕ → Fin 2) (_ : ℕ) =>
                if h 0 = 0 then (3 : ℝ) else -1)) :=
  ⟨StochasticComputeSolvency.expected_solvent_not_pathwise,
    StochasticComputeSolvency.law_solvent_not_pathwise,
    StochasticComputeSolvency.refill_reserve_strict,
    fun (μ w D : S → ℝ) (β : ℝ) =>
      ComputeIncomeRiskSharing.linear_equity_not_insurance
        (S := S) μ w D β,
    fun (c : ℝ) =>
      ComputeLossIncidence.equal_expected_incidence_not_equal_risk
        c,
    StochasticCapstone.boundaries_m6.{0, 0}.2.2.1⟩

/-- **NEGATIVE (new): balanced transfers are not solvency.**
Two households with constant unit income in both states and
the balanced transfer `+2` to household `0`, `-2` to household
`1` in every state: transfers sum to zero statewise, aggregate
income is conserved, and household `1` consumes `-1` in every
state. Budget balance is an accounting identity, not a
solvency condition; the statewise floor hypothesis of
`sharing_floor_solvency`, and the worst-state funding of
`floor_capacity_binding`, are exactly what balance alone does
not supply. -/
theorem balanced_transfer_not_solvency :
    ∃ (y : ComputeIncomeRiskSharing.Income (Fin 2) (Fin 2))
      (τ : ComputeIncomeRiskSharing.Transfer (Fin 2) (Fin 2)),
      ComputeIncomeRiskSharing.Balanced τ
        ∧ (∀ i : Fin 2, ∀ s : Fin 2, y i s = 1)
        ∧ (∃ i : Fin 2, ∃ s : Fin 2, y i s + τ i s < 0)
        ∧ ¬ (∀ i : Fin 2, ∀ s : Fin 2, 0 ≤ y i s + τ i s) := by
  refine ⟨fun (_ : Fin 2) (_ : Fin 2) => 1,
    fun (i : Fin 2) (_ : Fin 2) => if i = 0 then 2 else -2,
    fun (s : Fin 2) => by norm_num [Fin.sum_univ_two],
    fun (i : Fin 2) (s : Fin 2) => rfl,
    ⟨1, 0, by norm_num⟩, fun hall => ?_⟩
  have hge := hall 1 0
  norm_num at hge

/-- **Degenerate regression.** Constant cash `c` collapses the
three solvency quantifiers to `0 ≤ c` with insolvent mass `1`
exactly when `c < 0` (Stage 1192 `degenerate_recovers`), and
constant income with zero transfers is balanced with constant
consumption (Stage 1194 `constant_income_no_risk`): the
stochastic layer contains the deterministic solvency and
sharing statements, it does not merely resemble them. -/
theorem degenerate_regression (μ : S → ℝ)
    (hμ : MarkovStationary.Law μ) (c : ℝ) (s₀ : S)
    (y₀ : ι → ℝ) :
    (StochasticComputeSolvency.ExpectedSolvent μ
          (fun _ : S => c) ↔ 0 ≤ c)
      ∧ (StochasticComputeSolvency.LawSolvent μ
          (fun _ : S => c) ↔ 0 ≤ c)
      ∧ (StochasticComputeSolvency.PathwiseSolvent
          (fun (_ : ℕ → S) (_ : ℕ) => c) ↔ 0 ≤ c)
      ∧ StochasticComputeSolvency.insolventMass μ
          (fun _ : S => c) = (if c < 0 then 1 else 0)
      ∧ ComputeIncomeRiskSharing.Balanced
          (fun (_ : ι) (_ : S) => 0 :
            ComputeIncomeRiskSharing.Transfer S ι)
      ∧ ∀ i : ι, ∀ s₁ s₂ : S,
          (fun (_ : ι) (_ : S) => y₀ i :
              ComputeIncomeRiskSharing.Income S ι) i s₁
            + (fun (_ : ι) (_ : S) => 0 :
              ComputeIncomeRiskSharing.Transfer S ι) i s₁
          = (fun (_ : ι) (_ : S) => y₀ i :
              ComputeIncomeRiskSharing.Income S ι) i s₂
            + (fun (_ : ι) (_ : S) => 0 :
              ComputeIncomeRiskSharing.Transfer S ι) i s₂ := by
  obtain ⟨hexpected, hlaw, hpath, hmass⟩ :=
    StochasticComputeSolvency.degenerate_recovers (S := S)
      μ hμ c s₀
  obtain ⟨hbalanced, hconstant⟩ :=
    ComputeIncomeRiskSharing.constant_income_no_risk
      (S := S) (ι := ι) y₀
  exact ⟨hexpected, hlaw, hpath, hmass, hbalanced, hconstant⟩

/-- **Non-vacuity witness package.** Two states, two households,
two bearers. Law `1 / 2` in each state; cash `3` in state `0`
and `1` in state `1`, on every history through the realised
state; income `2` in state `0` and `4` in state `1` for each
household; transfer `+1` to the household matching the state
index and `-1` to the other, balanced in each state, so
post-transfer consumption is `3, 1` in state `0` and `3, 5` in
state `1`, non-negative throughout; loss `2` and `4` split
evenly between the two bearers, exhausting the loss statewise.
The canonical interface field is instantiated by the concrete
proved statement that state cash is non-negative in both
states: that discharges the interface at the witness only, and
is not Stage 1317 coherence. -/
noncomputable def witnessPackage :
    SolvencyRiskSharingPackage (Fin 2) (Fin 2) (Fin 2) where
  law := fun _ : Fin 2 => 1 / 2
  law_is_law := ⟨fun _ : Fin 2 => by norm_num,
    by norm_num [Fin.sum_univ_two]⟩
  cashPath := fun (h : ℕ → Fin 2) (_ : ℕ) =>
    if h 0 = 0 then 3 else 1
  cashState := fun s : Fin 2 => if s = 0 then 3 else 1
  cash_link := fun s : Fin 2 => ⟨fun _ : ℕ => s, 0, rfl⟩
  income := fun (_ : Fin 2) (s : Fin 2) =>
    if s = 0 then 2 else 4
  transfer := fun (i : Fin 2) (s : Fin 2) =>
    if i = s then 1 else -1
  transfer_balanced := fun s : Fin 2 => by
    fin_cases s <;> norm_num [Fin.sum_univ_two]
  loss := fun s : Fin 2 => if s = 0 then 2 else 4
  incidence := fun (_ : Fin 2) (s : Fin 2) =>
    (1 / 2) * (if s = 0 then 2 else 4)
  incidence_exhausts_loss := fun s : Fin 2 => by
    rw [Fin.sum_univ_two]
    dsimp only
    ring
  canonical1317 := ∀ s : Fin 2,
    0 ≤ (if s = 0 then (3 : ℝ) else 1)
  canonical1317_holds := fun s : Fin 2 => by
    fin_cases s <;> norm_num

/-- **The witness cash path is pathwise solvent.** Cash is `3`
or `1` according to the realised state at date zero, hence
non-negative on every history at every date: the headline
hypothesis holds at the witness, with non-degenerate values. -/
theorem witness_pathwise :
    StochasticComputeSolvency.PathwiseSolvent
      witnessPackage.cashPath := by
  intro h t
  show 0 ≤ (if h 0 = 0 then (3 : ℝ) else 1)
  by_cases hh : h 0 = 0 <;> simp [hh]

/-- **Non-vacuity: the headline applies at the witness.** The
witness package has law `1 / 2` in each state, state cash `3`
and `1`, loss `2` and `4`; its cash path is pathwise solvent;
and the headline conclusions hold there: law and expected
solvency with zero insolvent mass, aggregate conservation,
incidence exhaustion statewise and in expectation, and the
concrete canonical interface statement. Every hypothesis of
the headline is discharged at explicit numbers, so the
composition is not vacuous. -/
theorem pathwise_risk_sharing_witness :
    witnessPackage.law = (fun _ : Fin 2 => 1 / 2)
      ∧ witnessPackage.cashState
        = (fun s : Fin 2 => if s = 0 then 3 else 1)
      ∧ witnessPackage.loss
        = (fun s : Fin 2 => if s = 0 then 2 else 4)
      ∧ StochasticComputeSolvency.PathwiseSolvent
        witnessPackage.cashPath
      ∧ StochasticComputeSolvency.LawSolvent witnessPackage.law
        witnessPackage.cashState
      ∧ StochasticComputeSolvency.ExpectedSolvent
        witnessPackage.law witnessPackage.cashState
      ∧ StochasticComputeSolvency.insolventMass
        witnessPackage.law witnessPackage.cashState = 0
      ∧ (∀ s : Fin 2,
          ∑ i, (witnessPackage.income i s
            + witnessPackage.transfer i s)
          = ∑ i, witnessPackage.income i s)
      ∧ (∀ s : Fin 2, ∑ k, witnessPackage.incidence k s
          = witnessPackage.loss s)
      ∧ (∑ s, witnessPackage.law s
            * ∑ k, witnessPackage.incidence k s
          = ∑ s, witnessPackage.law s * witnessPackage.loss s)
      ∧ witnessPackage.canonical1317 := by
  obtain ⟨hlaw, hexpected, hmass, hconserve, -, hstate,
    hexp_inc, -, hcanonical⟩ :=
    pathwise_solvency_and_risk_sharing (S := Fin 2)
      (ι := Fin 2) (κ := Fin 2) witnessPackage witness_pathwise
  exact ⟨rfl, rfl, rfl, witness_pathwise, hlaw, hexpected,
    hmass, hconserve, hstate, hexp_inc, hcanonical⟩

end PathwiseSolvencyAndRiskSharing

#print axioms PathwiseSolvencyAndRiskSharing.SolvencyRiskSharingPackage
#print axioms PathwiseSolvencyAndRiskSharing.package_solvency_chain
#print axioms PathwiseSolvencyAndRiskSharing.package_accounting
#print axioms PathwiseSolvencyAndRiskSharing.pathwise_solvency_and_risk_sharing
#print axioms PathwiseSolvencyAndRiskSharing.reserve_sizing_binding
#print axioms PathwiseSolvencyAndRiskSharing.floor_capacity_binding
#print axioms PathwiseSolvencyAndRiskSharing.floor_shortfall_positive_mass
#print axioms PathwiseSolvencyAndRiskSharing.wage_risk_binding
#print axioms PathwiseSolvencyAndRiskSharing.sharing_floor_solvency
#print axioms PathwiseSolvencyAndRiskSharing.incidence_capacity_covers
#print axioms PathwiseSolvencyAndRiskSharing.expected_loss_bound
#print axioms PathwiseSolvencyAndRiskSharing.ownership_vs_fixed_claim
#print axioms PathwiseSolvencyAndRiskSharing.equity_incidence_binding
#print axioms PathwiseSolvencyAndRiskSharing.boundaries_negative
#print axioms PathwiseSolvencyAndRiskSharing.balanced_transfer_not_solvency
#print axioms PathwiseSolvencyAndRiskSharing.degenerate_regression
#print axioms PathwiseSolvencyAndRiskSharing.witnessPackage
#print axioms PathwiseSolvencyAndRiskSharing.witness_pathwise
#print axioms PathwiseSolvencyAndRiskSharing.pathwise_risk_sharing_witness
