/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import StochasticOwnerWorkerGE
import StochasticOwnerSaving
import WorkerSavingPartialDepreciation
import NoBorrowingComputeEquilibrium
import PartialDepreciationHouseholdSaving
import TransitionDividendLabour
import CRRAPrecaution
import ComputeDemandMarkovProcess
import ComputeTechnologyMarkovShocks
import CorrelatedComputeShockLaw
import StochasticComputeCapitalPolicy

/-!
# Stochastic worker-owner general equilibrium, partial depreciation (Stage 1193)

Milestone C core. Wave 4 closed at Stage 1186 with the first complete
endogenous reproducing economy, deterministic. Wave 5 puts that economy
under finite-state Markov shocks: Stage 1187 made compute demand
state-contingent, Stage 1188 made technology and the compute outflow
rates state-contingent, Stage 1189 joined the two shock laws, Stage 1190
made the compute replacement policy state-contingent, Stage 1191 dispatch,
Stage 1192 solvency. This stage joins owners and workers in one economy
under those shocks, with partial depreciation `δ, δc ∈ (0, 1)` and compute
as a productive input, in the restricted form of the wave discipline:
log utility for pathwise optimality (optimal even knowing the history,
hence optimal under any law on histories), CRRA entering only through
saving-share and precautionary signs, never as a general CRRA stochastic
general-equilibrium existence claim.

The object is `StochGE`: a Stage 1188 technology shock process and a
Stage 1187 demand shock process on one finite state space, parameters,
the Stage 1130 household population `Households ι K0` (extended, not
replaced — no competing household definition), and capital, compute,
labour and compute-service paths indexed by history. The paths are
constructed from the policy rules of Stages 1123, 1177, 1179 and 1180;
this stage proves the equilibrium properties of that construction. It is
not a general fixed-point existence theorem: Stage 1046's open item
(dynamic production existence in general) stays open and is named.

Quantifiers are labelled throughout and never conflated: *pathwise*
(every history, every date), *in expectation* (a supplied probability
over histories, or Stage 1040's one-step `expect` inside cited results),
*stationary-law* (only inside cited Stage 1189/1190 legs). No measure on
histories is constructed; "almost surely" is not used.

**Supplied:** the kernel and state-contingent productivity, outflow rates
and expenditure (inside `tech` and `demand`), parameters `α γ β δ δc`,
initial capital `K0` and the household population, the history-indexed
paths, and the leg-specific plans, prices and bounds in each theorem.
Nothing about the shock law is derived. **Derived:** statewise factor
exhaustion with the compute bill, owner optimality pathwise and in
expectation, the worker Euler forms, the saving feedback and threshold,
the state-contingent saving share and its regressions, the precautionary
sign, state-contingent labour, and the retained NEGATIVE below.

* `clearing_every_history` (pathwise): at every date of every history,
  rent, wage and compute payments exhaust compute-augmented output
  `Y (A (h t)) α γ K L C` in the shares `α`, `1 - α - γ`, `γ`
  (Stage 1167 `factor_shares` at the realised state; compare Stage 1188
  `output_shares_statewise`), so the compute bill is `γ * Y` in every
  state, and household compute demand clears state by state at price `p`
  (Stage 1187 `clearing_statewise`). Clearing at mean demand is not
  claimed; Stage 1187's NEGATIVE stands.
* `incomes_exhaust_every_history` (pathwise, full-depreciation
  regression leg): Stage 1132's capital clearing, income exhaustion and
  goods clearing at productivity `A (h t)`. This is the `δ = 1`, no
  compute leg of the join, retained exactly so the generalisation is
  visible against it.
* `owner_optimal_pathwise` (pathwise, then in expectation): owners
  following Stage 1123's policy are optimal along every history among
  no-borrowing plans that may know the history (`owner_pathwise_optimal`
  at partial depreciation `δ`), hence optimal in expectation under any
  supplied probability over histories (`expected_gain`); and the
  compute-augmented return leg satisfies Stage 1177's Euler identity
  `euler_partial` at `grossReturn`. Dividends share return risk
  proportionally; nothing here phrases them as insurance.
* `worker_euler_statewise` (pathwise): interior workers satisfy Stage
  1132's `boundary` Euler equality state by state, whatever the next
  shock; constrained workers are hand-to-mouth and optimal as such
  (Stage 1183 `constrained_worker_hand_to_mouth`, the KKT inequality
  form, not equality); and where the constraint binds, the unconstrained
  Euler equation is false (Stage 1183 `unconstrained_euler_false`,
  retained, not repaired).
* `worker_saving_feedback_stochastic` (pathwise): the Stage 1180
  accumulation threshold trichotomy (`accumulation_threshold`: a worker
  accumulates exactly when `1 < β * Rc`), the funding identity with
  worker saving inside it and next date's capital read off it
  (`saving_feedback` along the history), and hand-to-mouth optimality
  below the threshold on the history (`hand_to_mouth_optimal_path`).
  Worker saving moves next date's capital and wage; it does not insure
  the wage.
* `saving_share_state_contingent` (pathwise): the aggregate saving share
  is Stage 1123's `saving_share` form at the realised state —
  `α * β - (1 - β) * (1 - δ) * K / Y`, state-contingent through
  `A (h t)` and `K h t`, not the constant `α * β` — with the resource
  identity `resources`, and `δ = 1` recovering `α * β` exactly
  (regression to Stage 1132).
* `precautionary_leg` (in expectation, saving-share comparison only):
  at CRRA curvature `σ > 1` return risk raises the optimal saving share
  (Stage 1190 `precautionary_replacement`, i.e. Stage 1111
  `precautionary` at the state-contingent compute return; curvature is
  written `σ` here, `γ` being the compute exponent), while at log
  utility the optimal saving split is the same under any return law
  (Stage 1111 `log_neutral`). This is a sign comparison of saving
  shares, not CRRA general-equilibrium existence.
* `labour_state_contingent` (pathwise): hours respond to
  state-contingent dividend income — larger shares, larger dividends,
  weakly fewer hours (Stage 1179 `dividend_income_effect` along the
  history) — and idle-corner states are characterised exactly
  (`idle_corner_path`: hours zero iff the wage does not cover the
  dividend-income term).
* `degenerate_and_independent_regression`: constant productivity and
  history-independent paths collapse output to the deterministic
  Stage 1167 form (the stochastic layer contains the Wave 4 economy),
  and an independent joint shock law recovers zero covariance and
  factorising means (Stage 1189 `independence_recovers`), so correlation
  is exactly the extra content of the joint law.
* `ownership_does_not_insure_wage_risk` (NEGATIVE, headline, retained
  line): a household with labour and no capital consumes its wage, and
  two histories agreeing before `t` and differing in the shock at `t`
  give it different consumption (Stage 1132 `wage_risk`, now read inside
  the partial-depreciation compute economy); and below the accumulation
  threshold the household cannot self-insure by saving either —
  consumption moves one-for-one with the wage state (Stage 1180
  `ownership_not_insurance`). Ownership shares return risk
  proportionally; it does not share wage risk. Insurance requires
  Stage 1194's state-contingent instruments, not shares alone.

* `taste_above_one_no_household_demand_NEGATIVE` (NEGATIVE):
  dropping `θ < 1` makes goods demand negative. The household
  clearing leg fails in the same economy.

**Built on.** Stage 1132 (`boundary`, `capital_clears`, `goods_clear`,
`incomes_exhaust`, `wage_risk`; full depreciation, no compute, workers
consume wages — partial depreciation with workers under shocks was named
open there and is this stage), Stage 1123 (`owner_pathwise_optimal`,
`expected_gain`, `saving_share`, `resources`; owners only), Stage 1180
(`saving_feedback`, `accumulation_threshold`, `hand_to_mouth_optimal_path`,
`ownership_not_insurance`; deterministic), Stage 1183
(`constrained_worker_hand_to_mouth`, `unconstrained_euler_false`),
Stage 1177 (`grossReturn`, `euler_partial`), Stage 1179
(`dividend_income_effect`, `idle_corner_path`), Stage 1111
(`precautionary` via Stage 1190, `log_neutral`), Stages 1187–1190
(`DemandShock`, `clearing_statewise`, `TechShock`, `independence_recovers`,
`precautionary_replacement`), Stage 1167 (`Y`, `rentC`, `wageC`, `rC`,
`factor_shares`), Stage 1130 (`Households`), Stage 1040 (the kernel
language `StochasticEconomy.Stochastic`, inside `tech` and `demand`).
All citations with section-implicit parameters supply named arguments.

**Status: PARTIAL.** Restricted form, as designed: log-utility pathwise
core, CRRA only as a saving-sign leg, paths constructed from policy rules
rather than a general fixed-point existence theorem (Stage 1046's open
item stays open), finite shock states only, no measure on histories, no
stationary law for capital (Stage 1195), no risk-sharing instruments
(Stage 1194). The wage-risk NEGATIVE is retained in full.

**Not claimed.** That ownership or dividends insure wage risk. General
stochastic general-equilibrium existence. Any number about a real
economy.
-/

namespace StochasticWorkerOwnerGEPartialDepreciation

open scoped BigOperators
open Finset

variable {S ι : Type*} [Fintype S] [Fintype ι]

/-- The restricted stochastic worker-owner economy: Stage 1188 technology
shocks and Stage 1187 demand shocks on one finite state space, parameters
with partial depreciation `δ` (goods) and `δc` (compute), the Stage 1130
household population, and goods-capital, compute-capital, labour and
compute-service paths indexed by history. Shock objects and paths are
supplied (the paths by the policy constructions of Stages 1123, 1177,
1179, 1180); the theorems derive their equilibrium properties. -/
structure StochGE (S ι : Type*) [Fintype S] [Fintype ι] where
  tech : ComputeTechnologyMarkovShocks.TechShock S
  demand : ComputeDemandMarkovProcess.DemandShock S
  α : ℝ
  γ : ℝ
  β : ℝ
  δ : ℝ
  δc : ℝ
  K0 : ℝ
  H : JointHouseholdSaving.Households ι K0
  K : (ℕ → S) → ℕ → ℝ
  Kc : (ℕ → S) → ℕ → ℝ
  L : (ℕ → S) → ℕ → ℝ
  C : (ℕ → S) → ℕ → ℝ

/-- Output along history `h` at date `t`: Stage 1167's compute-augmented
production at the realised productivity and stocks. -/
noncomputable def outPath (E : StochGE S ι) (h : ℕ → S) (t : ℕ) : ℝ :=
  ComputeAugmentedProduction.Y (E.tech.A (h t)) E.α E.γ
    (E.K h t) (E.L h t) (E.C h t)

/-- **Clearing on every history (pathwise).** Rent, wage and compute
payments exhaust output in shares `α`, `1 - α - γ`, `γ` at every date of
every history, the compute bill is `γ * Y` state by state, and household
compute demand clears in every state. -/
theorem clearing_every_history (E : StochGE S ι) {θ p : ℝ}
    (hθ0 : 0 < θ) (hθ1 : θ < 1) (hp : 0 < p)
    (hK : ∀ h t, 0 < E.K h t) (hL : ∀ h t, 0 < E.L h t)
    (hC : ∀ h t, 0 < E.C h t) :
    (∀ h t,
      ComputeAugmentedProduction.rentC (E.tech.A (h t)) E.α E.γ
          (E.K h t) (E.L h t) (E.C h t) * E.K h t = E.α * outPath E h t ∧
      ComputeAugmentedProduction.wageC (E.tech.A (h t)) E.α E.γ
          (E.K h t) (E.L h t) (E.C h t) * E.L h t
        = (1 - E.α - E.γ) * outPath E h t ∧
      ComputeAugmentedProduction.rC (E.tech.A (h t)) E.α E.γ
          (E.K h t) (E.L h t) (E.C h t) * E.C h t = E.γ * outPath E h t ∧
      ComputeAugmentedProduction.rentC (E.tech.A (h t)) E.α E.γ
          (E.K h t) (E.L h t) (E.C h t) * E.K h t
        + ComputeAugmentedProduction.wageC (E.tech.A (h t)) E.α E.γ
          (E.K h t) (E.L h t) (E.C h t) * E.L h t
        + ComputeAugmentedProduction.rC (E.tech.A (h t)) E.α E.γ
          (E.K h t) (E.L h t) (E.C h t) * E.C h t = outPath E h t) ∧
    ∀ s, HouseholdComputeDemand.HouseholdDemand θ p (E.demand.e s)
        (HouseholdComputeDemand.goodsDemand θ (E.demand.e s))
        (ComputeDemandMarkovProcess.qty θ p E.demand s) ∧
      p * ComputeDemandMarkovProcess.qty θ p E.demand s
        = ComputeDemandMarkovProcess.spend θ E.demand s := by
  refine ⟨fun h t => ?_, fun s =>
    ComputeDemandMarkovProcess.clearing_statewise (S := S) (θ := θ)
      (p := p) hθ0 hθ1 hp E.demand s⟩
  obtain ⟨h₁, h₂, h₃⟩ := ComputeAugmentedProduction.factor_shares
    (E.tech.A (h t)) E.α E.γ (E.K h t) (E.L h t) (E.C h t)
    (hK h t) (hL h t) (hC h t)
  refine ⟨h₁, h₂, h₃, ?_⟩
  rw [h₁, h₂, h₃]
  unfold outPath
  ring

/-- **Income exhaustion on every history (pathwise, regression leg).**
Stage 1132's capital clearing, income exhaustion and goods clearing at
productivity `E.tech.A`: the full-depreciation, no-compute leg of the
join, retained exactly. -/
theorem incomes_exhaust_every_history (E : StochGE S ι)
    (hα : 0 < E.α) (hβ : 0 < E.β) (hK0 : 0 < E.K0)
    (h : ℕ → S) (t : ℕ) :
    ∑ i, StochasticOwnerWorkerGE.kap E.tech.A E.α E.β E.K0 h E.H i t
        = StochasticOwnerWorkerGE.Kh E.tech.A E.α E.β E.K0 h t ∧
      ∑ i, StochasticOwnerWorkerGE.inc E.tech.A E.α E.β E.K0 h E.H i t
        = StochasticOwnerWorkerGE.Yh E.tech.A E.α E.β E.K0 h t ∧
      ∑ i, StochasticOwnerWorkerGE.con E.tech.A E.α E.β E.K0 h E.H i t
          + StochasticOwnerWorkerGE.Kh E.tech.A E.α E.β E.K0 h (t + 1)
        = StochasticOwnerWorkerGE.Yh E.tech.A E.α E.β E.K0 h t :=
  ⟨StochasticOwnerWorkerGE.capital_clears (Z := E.tech.A) (α := E.α)
      (β := E.β) (K0 := E.K0) h E.tech.hA hα hβ hK0 E.H t,
    StochasticOwnerWorkerGE.incomes_exhaust (Z := E.tech.A) (α := E.α)
      (β := E.β) (K0 := E.K0) h E.tech.hA hα hβ hK0 E.H t,
    StochasticOwnerWorkerGE.goods_clear (Z := E.tech.A) (α := E.α)
      (β := E.β) (K0 := E.K0) h E.tech.hA hα hβ hK0 E.H t⟩

/-- **Owners optimal on every history, hence in expectation.** Stage
1123's pathwise optimality at partial depreciation `E.δ`, its expected
form under any supplied probability over histories, and Stage 1177's
Euler identity for the compute-augmented return leg. -/
theorem owner_optimal_pathwise (E : StochGE S ι) {k0 a0 : ℝ}
    (hδ1 : E.δ ≤ 1) (hα : 0 < E.α) (hβ : 0 < E.β) (hβ1 : E.β < 1)
    (hk0 : 0 < k0) (h : ℕ → S) {W c : ℕ → ℝ}
    (P : OwnerTransition.Plan
      (StochasticOwnerSaving.R E.tech.A E.δ E.α E.β h k0)
      (StochasticOwnerSaving.wealth E.δ E.α (E.tech.A (h 0)) k0) W c)
    {J : Type*} [Fintype J] (p : J → ℝ) (hp : ∀ j, 0 ≤ p j)
    (hp1 : ∑ j, p j = 1) (Hhist : J → ℕ → S) (W' c' : J → ℕ → ℝ)
    (P' : ∀ j, OwnerTransition.Plan
      (StochasticOwnerSaving.R E.tech.A E.δ E.α E.β (Hhist j) k0)
      (StochasticOwnerSaving.wealth E.δ E.α (E.tech.A (Hhist j 0)) k0)
      (W' j) (c' j))
    (t n : ℕ) :
    (∑ t ∈ range n, E.β ^ t * (Real.log (c t) -
        Real.log ((1 - E.β) * StochasticOwnerSaving.wealth E.δ E.α
          (E.tech.A (h t))
          (StochasticOwnerSaving.kpath E.tech.A E.δ E.α E.β h k0 t)))
      ≤ E.β ^ n / (1 - E.β)) ∧
    (∑ j, p j * ∑ t ∈ range n, E.β ^ t * (Real.log (c' j t) -
        Real.log ((1 - E.β) * StochasticOwnerSaving.wealth E.δ E.α
          (E.tech.A (Hhist j t))
          (StochasticOwnerSaving.kpath E.tech.A E.δ E.α E.β (Hhist j)
            k0 t)))
      ≤ E.β ^ n / (1 - E.β)) ∧
    PartialDepreciationHouseholdSaving.policyCons (E.tech.A (h t)) E.α
        E.γ E.β E.δ a0 (fun s => E.L h s) (fun s => E.C h s) (t + 1)
      = E.β * PartialDepreciationHouseholdSaving.grossReturn
          (E.tech.A (h t)) E.α E.γ E.δ
          (PartialDepreciationHouseholdSaving.policyWealth (E.tech.A (h t))
            E.α E.γ E.β E.δ a0 (fun s => E.L h s) (fun s => E.C h s) t)
          (E.L h t) (E.C h t)
        * PartialDepreciationHouseholdSaving.policyCons (E.tech.A (h t))
          E.α E.γ E.β E.δ a0 (fun s => E.L h s) (fun s => E.C h s) t :=
  ⟨StochasticOwnerSaving.owner_pathwise_optimal (S := S) (Z := E.tech.A)
      (δ := E.δ) (α := E.α) (β := E.β) (k0 := k0) (h := h)
      E.tech.hA hδ1 hα hβ hβ1 hk0 P n,
    StochasticOwnerSaving.expected_gain (S := S) (Z := E.tech.A)
      (δ := E.δ) (α := E.α) (β := E.β) (k0 := k0) (J := J)
      p hp hp1 Hhist E.tech.hA hδ1 hα hβ hβ1 hk0 W' c' P' n,
    PartialDepreciationHouseholdSaving.euler_partial (E.tech.A (h t))
      E.α E.γ E.β E.δ a0 (fun s => E.L h s) (fun s => E.C h s) t⟩

/-- **Worker Euler forms, state by state (pathwise).** Interior workers
satisfy Stage 1132's `boundary` equality whatever the next shock;
constrained workers are hand-to-mouth optimal (Stage 1183, KKT inequality
form); where the constraint binds the unconstrained Euler equation is
false, retained. -/
theorem worker_euler_statewise (E : StochGE S ι)
    (hα : 0 < E.α) (hβ : 0 < E.β) (hK0 : 0 < E.K0)
    (h : ℕ → S) (ℓ : ℝ) (t n : ℕ)
    (R w a c : ℕ → ℝ) (hR : ∀ t, 0 < R t) (hw : ∀ t, 0 < w t)
    (ha0 : a 0 = w 0)
    (ha : ∀ t, a (t + 1) = R (t + 1) * (a t - c t) + w (t + 1))
    (hc : ∀ t, 0 < c t) (hnb : ∀ t, c t ≤ a t)
    (hcond : ∀ t, E.β * R (t + 1) * w t ≤ w (t + 1))
    (Rb W y c₀ c₁ ab : ℝ) (hRb : 0 < Rb) (hW : 0 < W) (hy : 0 < y)
    (hbind : E.β * Rb * W < y) :
    (E.β * WorkerCapital.R E.α
          (StochasticOwnerWorkerGE.Yh E.tech.A E.α E.β E.K0 h)
          (StochasticOwnerWorkerGE.Kh E.tech.A E.α E.β E.K0 h) (t + 1) *
        WorkerCapital.wage E.α
          (StochasticOwnerWorkerGE.Yh E.tech.A E.α E.β E.K0 h) ℓ t
      = WorkerCapital.wage E.α
          (StochasticOwnerWorkerGE.Yh E.tech.A E.α E.β E.K0 h) ℓ (t + 1)) ∧
    (∑ t ∈ range n, E.β ^ t * (Real.log (c t) - Real.log (w t)) ≤ 0) ∧
    (NoBorrowingComputeEquilibrium.desiredSaving E.β Rb W y < 0 ∧
      W < W - NoBorrowingComputeEquilibrium.desiredSaving E.β Rb W y ∧
      ¬ (c₀ + ab = W ∧ c₁ = Rb * ab + y ∧ 0 ≤ ab ∧
        c₁ = E.β * Rb * c₀)) :=
  ⟨StochasticOwnerWorkerGE.boundary (Z := E.tech.A) (α := E.α)
      (β := E.β) (K0 := E.K0) h E.tech.hA hα hβ hK0 ℓ t,
    NoBorrowingComputeEquilibrium.constrained_worker_hand_to_mouth
      E.β R w a c hβ hR hw ha0 ha hc hnb hcond n,
    NoBorrowingComputeEquilibrium.unconstrained_euler_false
      E.β Rb W y c₀ c₁ ab hβ hRb hW hy hbind⟩

/-- **Worker saving feedback along histories (pathwise).** The Stage 1180
accumulation threshold trichotomy, the funding identity with worker
saving inside it and next date's capital read off it along the history,
and hand-to-mouth optimality below the threshold. -/
theorem worker_saving_feedback_stochastic (E : StochGE S ι)
    {Rc wc A₀ : ℝ} (hRc : 1 < Rc) (hwc : 0 < wc)
    {J : Type*} [Fintype J] (b : J → ComputeFirmBudgetPath.Budget)
    (h : ℕ → S) (t n : ℕ)
    {ownerSaving workerSaving invGoods invComputeCash : ℝ}
    (hfin : (∑ j, (b j).financeIn t)
      = (ownerSaving + workerSaving) - invGoods)
    (hcash : (∑ j, (b j).cash (t + 1)) = ∑ j, (b j).cash t)
    (hcapex : (∑ j, (b j).capex t) = invComputeCash)
    (hsav : 0 ≤ ownerSaving + workerSaving)
    (hret : 0 ≤ ∑ j, FirmComputeInvestmentFunding.retainedOf (b j) t)
    (hKstep : E.K h (t + 1) = (1 - E.δ) * E.K h t + invGoods)
    (hKt : 0 < E.K h t) (hLt : 0 < E.L h t) (hCt : 0 < E.C h t)
    {a c : ℕ → ℝ}
    (hRpos : ∀ t, 0 < WorkerSavingPartialDepreciation.retPath A₀ E.α E.γ
      E.δ (fun s => E.K h s) (fun s => E.L h s) (fun s => E.C h s) t)
    (hwpos : ∀ t, 0 < WorkerSavingPartialDepreciation.wagePath A₀ E.α E.γ
      (fun s => E.K h s) (fun s => E.L h s) (fun s => E.C h s) t)
    (ha0 : a 0 = WorkerSavingPartialDepreciation.wagePath A₀ E.α E.γ
      (fun s => E.K h s) (fun s => E.L h s) (fun s => E.C h s) 0)
    (ha : ∀ t, a (t + 1)
      = WorkerSavingPartialDepreciation.retPath A₀ E.α E.γ E.δ
          (fun s => E.K h s) (fun s => E.L h s) (fun s => E.C h s) (t + 1)
        * (a t - c t)
        + WorkerSavingPartialDepreciation.wagePath A₀ E.α E.γ
          (fun s => E.K h s) (fun s => E.L h s) (fun s => E.C h s) (t + 1))
    (hc : ∀ t, 0 < c t) (hnb : ∀ t, c t ≤ a t)
    (hcond : ∀ t, E.β
        * WorkerSavingPartialDepreciation.retPath A₀ E.α E.γ E.δ
          (fun s => E.K h s) (fun s => E.L h s) (fun s => E.C h s) (t + 1)
        * WorkerSavingPartialDepreciation.wagePath A₀ E.α E.γ
          (fun s => E.K h s) (fun s => E.L h s) (fun s => E.C h s) t
      ≤ WorkerSavingPartialDepreciation.wagePath A₀ E.α E.γ
          (fun s => E.K h s) (fun s => E.L h s) (fun s => E.C h s) (t + 1))
    (hβ : 0 < E.β) :
    ((0 < wc - (1 - E.β) * (wc + wc / (Rc - 1)) ↔ 1 < E.β * Rc) ∧
      (wc - (1 - E.β) * (wc + wc / (Rc - 1)) = 0 ↔ E.β * Rc = 1) ∧
      (wc - (1 - E.β) * (wc + wc / (Rc - 1)) < 0 ↔ E.β * Rc < 1) ∧
      (E.β * Rc * wc ≤ wc ↔ E.β * Rc ≤ 1)) ∧
    (invGoods + invComputeCash
        = ownerSaving + workerSaving
          + ∑ j, FirmComputeInvestmentFunding.retainedOf (b j) t ∧
      E.K h (t + 1) = (1 - E.δ) * E.K h t
        + (ownerSaving + workerSaving
          + ∑ j, FirmComputeInvestmentFunding.retainedOf (b j) t
          - invComputeCash)) ∧
    (∑ t ∈ range n, E.β ^ t * (Real.log (c t)
        - Real.log (WorkerSavingPartialDepreciation.wagePath A₀ E.α E.γ
          (fun s => E.K h s) (fun s => E.L h s) (fun s => E.C h s) t))
      ≤ 0) := by
  obtain ⟨-, hfund, hKnext, -, -⟩ :=
    WorkerSavingPartialDepreciation.saving_feedback (J := J) b t
      (A := E.tech.A (h t)) (α := E.α) (γ := E.γ) (δ := E.δ)
      (ownerSaving := ownerSaving) (workerSaving := workerSaving)
      (invGoods := invGoods) (invComputeCash := invComputeCash)
      (K := fun s => E.K h s) (L := fun s => E.L h s)
      (C := fun s => E.C h s)
      hfin hcash hcapex hsav hret hKstep hKt hLt hCt
  exact ⟨WorkerSavingPartialDepreciation.accumulation_threshold
      (β := E.β) (Rc := Rc) (wc := wc) hRc hwc,
    ⟨hfund, hKnext⟩,
    WorkerSavingPartialDepreciation.hand_to_mouth_optimal_path
      (A := A₀) (α := E.α) (γ := E.γ) (β := E.β) (δ := E.δ)
      (K := fun s => E.K h s) (L := fun s => E.L h s)
      (C := fun s => E.C h s) (a := a) (c := c)
      hβ hRpos hwpos ha0 ha hc hnb hcond n⟩

/-- **The saving share is state-contingent (pathwise).** Stage 1123's
share form at the realised state, the resource identity, and the
`δ = 1` regression to the constant `α * β` of Stage 1132. -/
theorem saving_share_state_contingent (E : StochGE S ι)
    (h : ℕ → S) (t : ℕ) (hKt : 0 < E.K h t) :
    (E.β * StochasticOwnerSaving.wealth E.δ E.α (E.tech.A (h t))
          (E.K h t) - (1 - E.δ) * E.K h t
        = E.α * E.β * FactorPrices.output (E.tech.A (h t)) E.α
            (E.K h t) 1
          - (1 - E.β) * (1 - E.δ) * E.K h t ∧
      (E.β * StochasticOwnerSaving.wealth E.δ E.α (E.tech.A (h t))
            (E.K h t) - (1 - E.δ) * E.K h t)
          / FactorPrices.output (E.tech.A (h t)) E.α (E.K h t) 1
        = E.α * E.β - (1 - E.β) * (1 - E.δ) * E.K h t
            / FactorPrices.output (E.tech.A (h t)) E.α
              (E.K h t) 1 ∧
      (E.δ = 1 → (E.β * StochasticOwnerSaving.wealth E.δ E.α
            (E.tech.A (h t)) (E.K h t) - (1 - E.δ) * E.K h t)
          / FactorPrices.output (E.tech.A (h t)) E.α (E.K h t) 1
        = E.α * E.β)) ∧
    (1 - E.β) * StochasticOwnerSaving.wealth E.δ E.α (E.tech.A (h t))
          (E.K h t)
        + (1 - E.α) * FactorPrices.output (E.tech.A (h t)) E.α
            (E.K h t) 1
        + E.β * StochasticOwnerSaving.wealth E.δ E.α (E.tech.A (h t))
            (E.K h t)
      = FactorPrices.output (E.tech.A (h t)) E.α (E.K h t) 1
        + (1 - E.δ) * E.K h t := by
  have hshare := StochasticOwnerSaving.saving_share (δ := E.δ)
    (α := E.α) (β := E.β) (Z := E.tech.A (h t)) (k := E.K h t)
    (E.tech.hA (h t)) hKt
  exact ⟨hshare, StochasticOwnerSaving.resources E.δ E.α E.β
    (E.tech.A (h t)) (E.K h t)⟩

/-- **Precautionary leg (in expectation, saving-share comparison).** At
CRRA curvature `σ > 1` return risk raises the optimal saving share
(Stage 1190, i.e. Stage 1111 `precautionary`); at log utility the optimal
saving split is the same under any return law (Stage 1111
`log_neutral`). Not a CRRA equilibrium existence claim. -/
theorem precautionary_leg (E : StochGE S ι) {p q σ F W : ℝ} (s s₀ : S)
    (hF : 0 ≤ F)
    (H : CRRAValueIteration.Hyp σ E.β 1 (E.tech.P s)
      (StochasticComputeCapitalPolicy.grossReturnC p q E.tech))
    (Hs : CRRAValueIteration.Hyp σ E.β 1 (E.tech.P s)
      (CRRAPrecaution.sure (E.tech.P s)
        (StochasticComputeCapitalPolicy.grossReturnC p q E.tech)))
    {R R' : S → ℝ} (hβ : 0 < E.β) (hW : 0 < W)
    (hR : ∀ s, 0 < R s) (hR' : ∀ s, 0 < R' s) :
    (1 < σ → CRRAVerification.sstar σ E.β 1 (E.tech.P s)
          (CRRAPrecaution.sure (E.tech.P s)
            (StochasticComputeCapitalPolicy.grossReturnC p q E.tech))
        ≤ CRRAVerification.sstar σ E.β 1 (E.tech.P s)
          (StochasticComputeCapitalPolicy.grossReturnC p q E.tech)) ∧
    (∀ c, 0 < c → c < W →
        UncertainChoice.U E.tech.P s₀ E.β W R c
          ≤ UncertainChoice.U E.tech.P s₀ E.β W R (W / (1 + E.β))) ∧
      ∀ c, 0 < c → c < W →
        UncertainChoice.U E.tech.P s₀ E.β W R' c
          ≤ UncertainChoice.U E.tech.P s₀ E.β W R' (W / (1 + E.β)) :=
  ⟨(StochasticComputeCapitalPolicy.precautionary_replacement (S := S)
      E.tech p q E.β σ F s hF H Hs).1,
    CRRAPrecaution.log_neutral (S := S) (P := E.tech.P) (β := E.β)
      (W := W) (R := R) (R' := R') E.tech.hP s₀ hβ hW hR hR'⟩

/-- **Labour is state-contingent (pathwise).** Larger ownership shares
pay larger dividends and weakly reduce chosen hours along the history,
and idle-corner states are characterised exactly (Stage 1179). -/
theorem labour_state_contingent (E : StochGE S ι)
    {μ φ : ι → ℝ} {w ρ : ℕ → ℝ} {x x' : ℕ → ι → ℝ}
    {m m' : ℕ → ι → ℝ}
    (h : ℕ → S) (t : ℕ) (i : ι)
    (hw : ∀ t, 0 < w t) (hφ : ∀ i, 0 < φ i)
    (hρ : ∀ t, 0 ≤ ρ t) (hKh : ∀ s, 0 ≤ E.K h s)
    (hμ : ∀ i, 0 < μ i) (hx : ∀ t i, x t i ≤ x' t i)
    (hm : ∀ t i, m t i ≤ m' t i) (hm0 : ∀ t i, 0 ≤ m t i)
    (hj : ∃ j, φ j * m t j < w t) :
    (TransitionDividendLabour.dividend ρ x (fun s => E.K h s) μ i t
        ≤ TransitionDividendLabour.dividend ρ x' (fun s => E.K h s)
          μ i t ∧
      TransitionDividendLabour.hours w m' φ i t
        ≤ TransitionDividendLabour.hours w m φ i t) ∧
    (TransitionDividendLabour.hours w m φ i t = 0
        ↔ w t ≤ φ i * m t i) ∧
      0 < TransitionDividendLabour.labourAgg μ w m φ t := by
  exact ⟨TransitionDividendLabour.dividend_income_effect (I := ι)
      (μ := μ) (φ := φ) (w := w) (ρ := ρ) (K := fun s => E.K h s)
      (x := x) (x' := x') (m := m) (m' := m')
      hw hφ hρ hKh hμ hx hm t i,
    TransitionDividendLabour.idle_corner_path (I := ι)
      (μ := μ) (φ := φ) (w := w) (m := m)
      hw hm0 hφ hμ t i hj⟩


/-- **Degenerate and independent regressions.** Constant productivity and
history-independent paths collapse output to the deterministic Stage 1167
form — the stochastic layer contains the Wave 4 economy — and an
independent joint shock law recovers zero covariance and factorising
means (Stage 1189), so correlation is exactly the joint law's extra
content. -/
theorem degenerate_and_independent_regression (E : StochGE S ι)
    {A₀ : ℝ} {K₀ L₀ C₀ : ℕ → ℝ}
    (hA : ∀ s, E.tech.A s = A₀)
    (hK : ∀ h t, E.K h t = K₀ t) (hL : ∀ h t, E.L h t = L₀ t)
    (hC : ∀ h t, E.C h t = C₀ t)
    {μ : S × S → ℝ} {μS μT : S → ℝ}
    (hμ : CorrelatedComputeShockLaw.Independent μ μS μT)
    (hμS : MarkovStationary.Law μS) (hμT : MarkovStationary.Law μT)
    (f g : S → ℝ) :
    (∀ h t, outPath E h t
      = ComputeAugmentedProduction.Y A₀ E.α E.γ (K₀ t) (L₀ t) (C₀ t)) ∧
    (CorrelatedComputeShockLaw.cov μ (fun x => f x.1) (fun x => g x.2)
        = 0 ∧
      (∑ x, μ x * (f x.1 * g x.2))
        = (∑ s, μS s * f s) * (∑ t, μT t * g t)) := by
  refine ⟨fun h t => ?_,
    (CorrelatedComputeShockLaw.independence_recovers (S := S) (T := S)
      (μ := μ) (μS := μS) (μT := μT) hμ hμS hμT).1 f g⟩
  unfold outPath
  rw [hA (h t), hK h t, hL h t, hC h t]

/-- **Ownership does not insure wage risk (NEGATIVE, headline, retained
line).** A household with labour and no capital consumes its wage: two
histories agreeing before `t` and differing in the shock at `t` give it
different consumption (Stage 1132 `wage_risk`, read inside the
partial-depreciation compute economy). Below the accumulation threshold
it cannot self-insure by saving either: consumption moves one-for-one
with the wage state (Stage 1180 `ownership_not_insurance`). Ownership
shares return risk proportionally; it does not share wage risk.
Insurance requires Stage 1194's state-contingent instruments. -/
theorem ownership_does_not_insure_wage_risk (E : StochGE S ι)
    (hα : 0 < E.α) (hα1 : E.α < 1) (hβ : 0 < E.β) (hK0 : 0 < E.K0)
    (h h' : ℕ → S) {i : ι} (hi : E.H.k0 i = 0) (hℓ : 0 < E.H.ℓ i)
    (t : ℕ) (hagree : ∀ j < t, h j = h' j)
    (hdiff : E.tech.A (h t) ≠ E.tech.A (h' t))
    {w Hh : ℝ} {cw cc : ℕ → ℝ} {s u : ℕ}
    (hbelow : E.β * w < (1 - E.β) * Hh)
    (hhtm : ∀ v, cc v = cw v) (hmove : cw s ≠ cw u) :
    (StochasticOwnerWorkerGE.con E.tech.A E.α E.β E.K0 h E.H i t
      ≠ StochasticOwnerWorkerGE.con E.tech.A E.α E.β E.K0 h' E.H i t) ∧
    (w - (1 - E.β) * (w + Hh) < 0 ∧
      (1 - E.β) * (w + Hh) - w = (1 - E.β) * Hh - E.β * w ∧
      0 < (1 - E.β) * Hh - E.β * w ∧
      cc s ≠ cc u) :=
  ⟨StochasticOwnerWorkerGE.wage_risk (Z := E.tech.A) (α := E.α)
      (β := E.β) (K0 := E.K0) (i := i) h E.tech.hA hα hα1 hβ hK0 E.H hi hℓ
      h' t hagree hdiff,
    WorkerSavingPartialDepreciation.ownership_not_insurance (β := E.β)
      (w := w) (H := Hh) (cw := cw) (cc := cc) (s := s) (t := u)
      hbelow hhtm hmove⟩

/-- **NEGATIVE: taste above one breaks household clearing.**
`clearing_every_history` needs the taste hypothesis `hθ1 : θ < 1`.
Positive taste, positive price and the same `StochGE` economy are
retained. At `1 < θ` goods demand is negative in every state.
The household-demand leg of clearing fails. -/
theorem taste_above_one_no_household_demand_NEGATIVE
    (E : StochGE S ι) {θ p : ℝ}
    (_hθ0 : 0 < θ) (_hp : 0 < p) (hθ : 1 < θ) (s : S) :
    ¬ HouseholdComputeDemand.HouseholdDemand θ p (E.demand.e s)
      (HouseholdComputeDemand.goodsDemand θ (E.demand.e s))
      (ComputeDemandMarkovProcess.qty θ p E.demand s) := by
  intro h
  have hg := h.g_pos
  unfold HouseholdComputeDemand.goodsDemand at hg
  have he := E.demand.he s
  nlinarith [mul_pos (show (0 : ℝ) < θ - 1 by linarith) he]

#print axioms StochasticWorkerOwnerGEPartialDepreciation.StochGE
#print axioms StochasticWorkerOwnerGEPartialDepreciation.outPath
#print axioms StochasticWorkerOwnerGEPartialDepreciation.clearing_every_history
#print axioms StochasticWorkerOwnerGEPartialDepreciation.incomes_exhaust_every_history
#print axioms StochasticWorkerOwnerGEPartialDepreciation.owner_optimal_pathwise
#print axioms StochasticWorkerOwnerGEPartialDepreciation.worker_euler_statewise
#print axioms StochasticWorkerOwnerGEPartialDepreciation.worker_saving_feedback_stochastic
#print axioms StochasticWorkerOwnerGEPartialDepreciation.saving_share_state_contingent
#print axioms StochasticWorkerOwnerGEPartialDepreciation.precautionary_leg
#print axioms StochasticWorkerOwnerGEPartialDepreciation.labour_state_contingent
#print axioms StochasticWorkerOwnerGEPartialDepreciation.degenerate_and_independent_regression
#print axioms StochasticWorkerOwnerGEPartialDepreciation.ownership_does_not_insure_wage_risk
#print axioms StochasticWorkerOwnerGEPartialDepreciation.taste_above_one_no_household_demand_NEGATIVE

end StochasticWorkerOwnerGEPartialDepreciation
