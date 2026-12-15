/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import ComputeDemandMarkovProcess
import ComputeTechnologyMarkovShocks
import CorrelatedComputeShockLaw
import StochasticComputeCapitalPolicy
import StochasticComputeDispatch
import StochasticComputeSolvency
import StochasticWorkerOwnerGEPartialDepreciation
import ComputeIncomeRiskSharing
import EndogenousReproducingEconomy
import StochasticOwnerWorkerGE

/-!
# Stochastic productive compute general equilibrium (Stage 1196, Wave 5 capstone)

Assembly stage: the stochastic counterpart of Stage 1186's endogenous
reproducing economy, and the v2.33 gate stage. Wave 4 closed at Stage
1186 with a deterministic economy that reproduces itself from its own
saving and retained cash. Wave 5 put that economy under finite-state
Markov shocks: compute demand as a Markov process (Stage 1187),
state-contingent technology and compute outflow rates (Stage 1188), the
joint correlated shock law (Stage 1189), state-contingent compute
capital policy with precautionary replacement (Stage 1190), statewise
dispatch (Stage 1191), the three solvency quantifiers proved distinct
(Stage 1192), the restricted worker-owner general equilibrium with
partial depreciation (Stage 1193), and income risk sharing with its
insurability boundary (Stage 1194). This stage joins those legs into
one structure, `StochasticComputeEconomy`, and proves the acceptance
table for milestone C in its restricted form.

Wave discipline, kept throughout: finite shock states only, with Stage
1040's kernel language; every claim labelled *pathwise* (every
history), *in expectation*, or *stationary-law*, never conflated;
pathwise optimality is log-utility (optimal even knowing the history,
hence optimal under any law), with CRRA entering only through
saving-share and precautionary signs, never as a general CRRA
stochastic general-equilibrium existence claim; the wage-risk NEGATIVE
line is retained, not repaired — dividends share return risk
proportionally and are never phrased as insurance; degenerate-kernel
regressions recover the deterministic Stage 1186 aggregates and the
full-depreciation Stage 1132 results, so the stochastic layer is
proved to contain the deterministic economy, not merely resemble it.
Everything shock-related (kernels, correlation, states) is supplied;
nothing about the shock law is derived except stationary laws and
means.

**Supplied:** the demand and technology shock processes, the joint
kernel and its correlation, the Stage 1193 economy with its
history-indexed paths, the stationary-law, cash, dispatch and
risk-sharing leg data carried as fields, and the leg-specific plans,
prices and bounds in each theorem. **Derived:** the assembly, the
acceptance table, the worked two-state example, and the regressions.

* `stochastic_economy_exists_restricted`: in the restricted form —
  log households, partial depreciation, finite Markov shocks — the
  supplied Stage 1193 construction assembles into a
  `StochasticComputeEconomy` whose dispatch is cost-minimal in every
  state and whose solvency quantifiers chain pathwise, then
  stationary-law, then in expectation. Existence is by the explicit
  policy construction of Stage 1193, not by a fixed-point theorem.
* `acceptance_tests_stochastic`: the milestone C acceptance table.
  Clearing on every history with the compute bill `γ * Y` state by
  state (pathwise), the state-contingent saving share (pathwise),
  dispatch optimal statewise and in expectation, the solvency
  implication chain with zero insolvent mass under law solvency, a
  stationary law with mean demand and mean depreciation, and balanced
  transfers conserving aggregate income in every state.
* `euler_and_precautionary_leg`: interior worker Euler equality state
  by state, constrained workers hand-to-mouth and optimal as such,
  the unconstrained Euler equation false where the constraint binds
  (Stage 1193, retained), and the precautionary sign at curvature
  `σ > 1` with log neutrality (Stages 1190, 1111; curvature is `σ`
  here, `γ` being the compute exponent).
* `boundaries_stochastic` (NEGATIVE bundle): ownership does not
  insure wage risk inside the partial-depreciation compute economy
  (Stage 1193); expected solvency and law solvency each fail to imply
  pathwise solvency, with positive insolvent mass (Stage 1192);
  clearing at mean demand is not statewise clearing (Stage 1187);
  correlation with identical marginals raises expected shortfall
  (Stage 1189); aggregate risk is unshareable and linear equity is
  not insurance (Stage 1194); the flip kernel has a stationary law
  but no convergence (Stage 1041).
* `worked_example_two_state`: explicit two-state numbers continuing
  Stage 1186's worked example (good-state output `16`, compute stock
  `4`, shares `α = 1/2`, `γ = 1/4`): stationary law `(2/3, 1/3)`,
  mean output `40/3`, mean wage bill and mean compute bill `10/3`
  each, mean rent `20/3`, mean required replacement `7/3` against a
  bad-state requirement of `3` (gap `2/3`), mean compute spending
  `10/3`, and insolvent mass `1/3` at cash `(3, -1)` with expected
  solvency holding and law solvency failing. Exact rational
  arithmetic throughout.
* `regressions`: constant productivity and history-independent paths
  collapse output to the deterministic Stage 1167 form and the Stage
  1186 worked aggregates (`K = 8`, `C = 4`, `Kc = 4`) are recovered;
  an independent joint law recovers zero covariance and factorising
  means, so correlation is exactly the extra content of the joint
  law; full depreciation recovers the constant saving share `α * β`
  and Stage 1132's wage-risk NEGATIVE; at log utility the optimal
  saving split is the same under any return law (Stage 1111).
* `welfare_leg`: expected welfare under full sharing of a
  state-contingent consumption profile is at least the unshared
  expected welfare for concave utility (Stage 1194's convex-order /
  Jensen leg), with equality when consumption is state-independent.
  The gain from contingent contracts is quantified, not asserted.
* `no_complete_stochastic_economy_claim` (NEGATIVE): the strengthenings
  that a complete stochastic economy claim would need are each false
  in general — expected solvency does not give pathwise solvency,
  mean demand does not clear state by state, expected dispatch is
  not a feasible dispatch, correlation is not a hedge by default,
  and stationary laws need not attract. General CRRA existence with
  production (Stage 1046's open item), an invariant law for capital,
  almost-sure ruin or survival probabilities, and insurance of wage
  risk by ownership remain open or false, each named in the stage
  note with the stage that would close it.

**Built on.** Stages 1187–1194 as above; Stage 1186
(`worked_example_wave4`, the deterministic assembly this stage
generalises); Stage 1184 (`Wave4Eq`, inside Stage 1186); Stage 1132
(`wage_risk`, full depreciation); Stage 1111 (`log_neutral`, via
Stage 1193); Stage 1041 (`no_convergence_flip`); Stage 1040 (the
kernel language). All citations with section-implicit parameters
supply named arguments.

**Status: PARTIAL.** Assembly in restricted form, as designed: log
pathwise core, CRRA only as saving-sign legs, finite states, no
measure on histories, no invariant law for capital, no general CRRA
stochastic existence. The stationary-aggregate leg is carried by
Stages 1187 and 1188 stationary means joined to the supplied law;
Stage 1195's stationary-distribution module is not yet drafted, so it
is not imported here and its aggregates slot into this structure when
it lands.

**Not claimed.** That ownership or dividends insure wage risk.
General stochastic general-equilibrium existence. An invariant
distribution for capital. Any number about a real economy.
-/

namespace StochasticProductiveComputeGE

open scoped BigOperators
open Finset

variable {S ι J : Type*} [Fintype S] [Fintype ι] [Fintype J]

/-- The stochastic productive compute economy: Stage 1187 demand
shocks, Stage 1188 technology shocks, the Stage 1189 joint kernel
(correlation supplied), the Stage 1193 restricted worker-owner
economy, and the stationary-law, solvency, dispatch and risk-sharing
legs carried as fields. Shock objects and paths are supplied; the
theorems derive the equilibrium properties of the assembly. -/
structure StochasticComputeEconomy (S ι J : Type*) [Fintype S] [Fintype ι]
    [Fintype J] where
  demand : ComputeDemandMarkovProcess.DemandShock S
  tech : ComputeTechnologyMarkovShocks.TechShock S
  joint : S × S → S × S → ℝ
  joint_stochastic : StochasticEconomy.Stochastic joint
  ge : StochasticWorkerOwnerGEPartialDepreciation.StochGE S ι
  demand_eq : demand = ge.demand
  tech_eq : tech = ge.tech
  μ : S → ℝ
  μ_law : MarkovStationary.Law μ
  cash : (ℕ → S) → ℕ → ℝ
  cashS : S → ℝ
  cash_link : ∀ s, ∃ h t, cashS s = cash h t
  c : J → S → ℝ
  cap : J → S → ℝ
  x : J → S → ℝ
  y : J → S → ℝ
  M : S → ℝ
  lamS : S → ℝ
  dispatch_opt : StochasticComputeDispatch.dispatchS c cap M x lamS
  x_bounds : ∀ s j, 0 ≤ x j s ∧ x j s ≤ cap j s
  y_bounds : ∀ s j, 0 ≤ y j s ∧ y j s ≤ cap j s
  y_demand : ∀ s, ∑ j, y j s = min (M s) (∑ j, cap j s)
  income : ComputeIncomeRiskSharing.Income S ι
  transfer : ComputeIncomeRiskSharing.Transfer S ι
  balanced : ComputeIncomeRiskSharing.Balanced transfer
  θ : ℝ
  p : ℝ
  hθ0 : 0 < θ
  hθ1 : θ < 1
  hp : 0 < p
  K_pos : ∀ h t, 0 < ge.K h t
  L_pos : ∀ h t, 0 < ge.L h t
  C_pos : ∀ h t, 0 < ge.C h t

/-- **Existence in restricted form.** Given the Stage 1193 policy
construction (log households, partial depreciation, finite Markov
shocks) and supplied joint kernel, law, cash, dispatch and sharing
data, the assembly exists, its dispatch is cost-minimal in every
state, and its solvency quantifiers chain pathwise, then
stationary-law, then in expectation. Existence is by explicit
construction, not by a fixed-point theorem; Stage 1046's general
existence item stays open. -/
theorem stochastic_economy_exists_restricted
    (ge : StochasticWorkerOwnerGEPartialDepreciation.StochGE S ι)
    (joint : S × S → S × S → ℝ)
    (hjoint : StochasticEconomy.Stochastic joint)
    (μ : S → ℝ) (hμ : MarkovStationary.Law μ)
    (cash : (ℕ → S) → ℕ → ℝ) (cashS : S → ℝ)
    (hlink : ∀ s, ∃ h t, cashS s = cash h t)
    (c cap x y : J → S → ℝ) (M lamS : S → ℝ)
    (hx : StochasticComputeDispatch.dispatchS c cap M x lamS)
    (hxb : ∀ s j, 0 ≤ x j s ∧ x j s ≤ cap j s)
    (hyb : ∀ s j, 0 ≤ y j s ∧ y j s ≤ cap j s)
    (hyD : ∀ s, ∑ j, y j s = min (M s) (∑ j, cap j s))
    (income : ComputeIncomeRiskSharing.Income S ι)
    (transfer : ComputeIncomeRiskSharing.Transfer S ι)
    (hbal : ComputeIncomeRiskSharing.Balanced transfer)
    (θ p : ℝ) (hθ0 : 0 < θ) (hθ1 : θ < 1) (hp : 0 < p)
    (hK : ∀ h t, 0 < ge.K h t) (hL : ∀ h t, 0 < ge.L h t)
    (hC : ∀ h t, 0 < ge.C h t) :
    ∃ econ : StochasticComputeEconomy S ι J,
      econ.ge = ge ∧ econ.μ = μ ∧ econ.cash = cash ∧
      (∀ s, CostBasedComputeDispatch.dispatchCost (fun j => econ.c j s)
          (fun j => econ.x j s)
        ≤ CostBasedComputeDispatch.dispatchCost (fun j => econ.c j s)
          (fun j => econ.y j s)) ∧
      (StochasticComputeSolvency.PathwiseSolvent econ.cash →
        StochasticComputeSolvency.LawSolvent econ.μ econ.cashS) ∧
      (StochasticComputeSolvency.LawSolvent econ.μ econ.cashS →
        StochasticComputeSolvency.ExpectedSolvent econ.μ econ.cashS) := by
  refine ⟨⟨ge.demand, ge.tech, joint, hjoint, ge, rfl, rfl, μ, hμ,
    cash, cashS, hlink, c, cap, x, y, M, lamS, hx, hxb, hyb, hyD,
    income, transfer, hbal, θ, p, hθ0, hθ1, hp, hK, hL, hC⟩,
    rfl, rfl, rfl, ?_, ?_, ?_⟩
  · classical
    exact (StochasticComputeDispatch.dispatch_optimal_statewise
      (c := c) (cap := cap) (M := M) (x := x) (y := y) (lam := lamS)
      hx hxb hyb hyD).1
  · exact (StochasticComputeSolvency.implication_chain cash cashS hlink
      μ hμ).1
  · exact (StochasticComputeSolvency.implication_chain cash cashS hlink
      μ hμ).2.1

/-- **Acceptance table for milestone C (restricted form).** Clearing
on every history with factor shares `α`, `1 - α - γ`, `γ` and the
compute bill state by state (pathwise, Stage 1193); the
state-contingent saving share (pathwise, Stage 1193); dispatch
optimal statewise and in expectation (Stage 1191); the solvency
implication chain with zero insolvent mass under law solvency
(Stage 1192); stationary laws carrying mean demand and mean
depreciation (stationary-law, Stages 1187 and 1188); balanced
transfers conserving aggregate income in every state (Stage 1194). -/
theorem acceptance_tests_stochastic [Nonempty S]
    (econ : StochasticComputeEconomy S ι J) :
    (∀ h t,
      ComputeAugmentedProduction.rentC (econ.ge.tech.A (h t)) econ.ge.α
          econ.ge.γ (econ.ge.K h t) (econ.ge.L h t) (econ.ge.C h t)
        * econ.ge.K h t
      + ComputeAugmentedProduction.wageC (econ.ge.tech.A (h t)) econ.ge.α
          econ.ge.γ (econ.ge.K h t) (econ.ge.L h t) (econ.ge.C h t)
        * econ.ge.L h t
      + ComputeAugmentedProduction.rC (econ.ge.tech.A (h t)) econ.ge.α
          econ.ge.γ (econ.ge.K h t) (econ.ge.L h t) (econ.ge.C h t)
        * econ.ge.C h t
      = StochasticWorkerOwnerGEPartialDepreciation.outPath econ.ge h t) ∧
    (∀ s, econ.p
        * ComputeDemandMarkovProcess.qty econ.θ econ.p econ.ge.demand s
      = ComputeDemandMarkovProcess.spend econ.θ econ.ge.demand s) ∧
    (∀ h t, 0 < econ.ge.K h t →
      (econ.ge.β * StochasticOwnerSaving.wealth econ.ge.δ econ.ge.α
            (econ.ge.tech.A (h t)) (econ.ge.K h t)
          - (1 - econ.ge.δ) * econ.ge.K h t)
        / FactorPrices.output (econ.ge.tech.A (h t)) econ.ge.α
            (econ.ge.K h t) 1
      = econ.ge.α * econ.ge.β
        - (1 - econ.ge.β) * (1 - econ.ge.δ) * econ.ge.K h t
          / FactorPrices.output (econ.ge.tech.A (h t)) econ.ge.α
              (econ.ge.K h t) 1) ∧
    (∀ s, CostBasedComputeDispatch.dispatchCost (fun j => econ.c j s)
        (fun j => econ.x j s)
      ≤ CostBasedComputeDispatch.dispatchCost (fun j => econ.c j s)
        (fun j => econ.y j s)) ∧
    (∀ (P : S → S → ℝ), StochasticEconomy.Stochastic P → ∀ s₀,
      StochasticEconomy.expect P
          (fun s => CostBasedComputeDispatch.dispatchCost
            (fun j => econ.c j s) (fun j => econ.x j s)) s₀
        ≤ StochasticEconomy.expect P
          (fun s => CostBasedComputeDispatch.dispatchCost
            (fun j => econ.c j s) (fun j => econ.y j s)) s₀) ∧
    (StochasticComputeSolvency.PathwiseSolvent econ.cash →
      StochasticComputeSolvency.LawSolvent econ.μ econ.cashS) ∧
    (StochasticComputeSolvency.LawSolvent econ.μ econ.cashS →
      StochasticComputeSolvency.ExpectedSolvent econ.μ econ.cashS
      ∧ StochasticComputeSolvency.insolventMass econ.μ econ.cashS = 0) ∧
    (∃ μ : S → ℝ, MarkovStationary.Law μ
      ∧ InvariantLaws.Stationary econ.demand.P μ
      ∧ ComputeDemandMarkovProcess.meanSpend μ econ.θ econ.demand
        = econ.θ * ∑ s, μ s * econ.demand.e s) ∧
    (∃ μ : S → ℝ, MarkovStationary.Law μ
      ∧ InvariantLaws.Stationary econ.tech.P μ
      ∧ 0 ≤ ComputeTechnologyMarkovShocks.meanUnder μ
          (ComputeTechnologyMarkovShocks.δcS econ.tech)
      ∧ ComputeTechnologyMarkovShocks.meanUnder μ
          (ComputeTechnologyMarkovShocks.δcS econ.tech) < 1
      ∧ 0 < ComputeTechnologyMarkovShocks.meanUnder μ econ.tech.A) ∧
    (∀ s, ∑ i, (econ.income i s + econ.transfer i s)
      = ∑ i, econ.income i s) := by
  have hclear := StochasticWorkerOwnerGEPartialDepreciation.clearing_every_history
    econ.ge econ.hθ0 econ.hθ1 econ.hp econ.K_pos econ.L_pos econ.C_pos
  classical
  have hdisp := StochasticComputeDispatch.dispatch_optimal_statewise
    (c := econ.c) (cap := econ.cap) (M := econ.M) (x := econ.x)
    (y := econ.y) (lam := econ.lamS)
    econ.dispatch_opt econ.x_bounds econ.y_bounds econ.y_demand
  have hsolv := StochasticComputeSolvency.implication_chain econ.cash
    econ.cashS econ.cash_link econ.μ econ.μ_law
  refine ⟨fun h t => (hclear.1 h t).2.2.2, fun s => (hclear.2 s).2,
    fun h t hKt =>
      (StochasticWorkerOwnerGEPartialDepreciation.saving_share_state_contingent
        econ.ge h t hKt).1.2.1,
    hdisp.1, hdisp.2.1, hsolv.1,
    fun h => ⟨hsolv.2.1 h, hsolv.2.2 h⟩,
    ComputeDemandMarkovProcess.stationary_mean_demand econ.θ econ.demand,
    ?_,
    (ComputeIncomeRiskSharing.aggregate_risk_unshareable econ.income
      econ.transfer econ.balanced).1⟩
  obtain ⟨μ, hμ, hstat, h0, h1, hA, -⟩ :=
    ComputeTechnologyMarkovShocks.stationary_mean_depreciation econ.tech
  exact ⟨μ, hμ, hstat, h0, h1, hA⟩

/-- **Euler forms and the precautionary sign.** Interior workers
satisfy the Euler equality state by state, constrained workers are
hand-to-mouth and optimal as such, and the unconstrained Euler
equation is false where the constraint binds (Stage 1193); at CRRA
curvature `σ > 1` return risk raises the optimal saving share, while
at log utility the optimal saving split is the same under any return
law (Stages 1190 and 1111, curvature written `σ`). -/
theorem euler_and_precautionary_leg
    (econ : StochasticComputeEconomy S ι J)
    (hα : 0 < econ.ge.α) (hβ : 0 < econ.ge.β) (hK0 : 0 < econ.ge.K0)
    (h : ℕ → S) (ℓ : ℝ) (t n : ℕ) (R w a c : ℕ → ℝ)
    (hR : ∀ t, 0 < R t) (hw : ∀ t, 0 < w t) (ha0 : a 0 = w 0)
    (ha : ∀ t, a (t + 1) = R (t + 1) * (a t - c t) + w (t + 1))
    (hc : ∀ t, 0 < c t) (hnb : ∀ t, c t ≤ a t)
    (hcond : ∀ t, econ.ge.β * R (t + 1) * w t ≤ w (t + 1))
    (Rb W y c₀ c₁ ab : ℝ) (hRb : 0 < Rb) (hW : 0 < W) (hy : 0 < y)
    (hbind : econ.ge.β * Rb * W < y)
    {p q σ F W' : ℝ} (s s₀ : S) (hF : 0 ≤ F)
    (H : CRRAValueIteration.Hyp σ econ.ge.β 1 (econ.ge.tech.P s)
      (StochasticComputeCapitalPolicy.grossReturnC p q econ.ge.tech))
    (Hs : CRRAValueIteration.Hyp σ econ.ge.β 1 (econ.ge.tech.P s)
      (CRRAPrecaution.sure (econ.ge.tech.P s)
        (StochasticComputeCapitalPolicy.grossReturnC p q econ.ge.tech)))
    {R' R'' : S → ℝ} (hW' : 0 < W') (hR' : ∀ s, 0 < R' s)
    (hR'' : ∀ s, 0 < R'' s) :
    (econ.ge.β * WorkerCapital.R econ.ge.α
        (StochasticOwnerWorkerGE.Yh econ.ge.tech.A econ.ge.α econ.ge.β
          econ.ge.K0 h)
        (StochasticOwnerWorkerGE.Kh econ.ge.tech.A econ.ge.α econ.ge.β
          econ.ge.K0 h) (t + 1)
      * WorkerCapital.wage econ.ge.α
        (StochasticOwnerWorkerGE.Yh econ.ge.tech.A econ.ge.α econ.ge.β
          econ.ge.K0 h) ℓ t
      = WorkerCapital.wage econ.ge.α
        (StochasticOwnerWorkerGE.Yh econ.ge.tech.A econ.ge.α econ.ge.β
          econ.ge.K0 h) ℓ (t + 1))
    ∧ (∑ t ∈ Finset.range n, econ.ge.β ^ t * (Real.log (c t)
        - Real.log (w t)) ≤ 0)
    ∧ (1 < σ →
        CRRAVerification.sstar σ econ.ge.β 1 (econ.ge.tech.P s)
            (CRRAPrecaution.sure (econ.ge.tech.P s)
              (StochasticComputeCapitalPolicy.grossReturnC p q econ.ge.tech))
          ≤ CRRAVerification.sstar σ econ.ge.β 1 (econ.ge.tech.P s)
            (StochasticComputeCapitalPolicy.grossReturnC p q econ.ge.tech))
    ∧ (∀ c, 0 < c → c < W' →
        UncertainChoice.U econ.ge.tech.P s₀ econ.ge.β W' R' c
          ≤ UncertainChoice.U econ.ge.tech.P s₀ econ.ge.β W' R'
            (W' / (1 + econ.ge.β)))
    ∧ ∀ c, 0 < c → c < W' →
        UncertainChoice.U econ.ge.tech.P s₀ econ.ge.β W' R'' c
          ≤ UncertainChoice.U econ.ge.tech.P s₀ econ.ge.β W' R''
            (W' / (1 + econ.ge.β)) := by
  have heuler := StochasticWorkerOwnerGEPartialDepreciation.worker_euler_statewise
    econ.ge hα hβ hK0 h ℓ t n R w a c hR hw ha0 ha hc hnb hcond
    Rb W y c₀ c₁ ab hRb hW hy hbind
  have hprec := StochasticWorkerOwnerGEPartialDepreciation.precautionary_leg
    econ.ge (p := p) (q := q) (σ := σ) (F := F) (W := W') s s₀ hF H Hs
    (R := R') (R' := R'') hβ hW' hR' hR''
  exact ⟨heuler.1, heuler.2.1, hprec.1, hprec.2.1, hprec.2.2⟩

/-- **Boundaries (NEGATIVE bundle).** Ownership does not insure wage
risk in the partial-depreciation compute economy, and below the
accumulation threshold saving does not self-insure either
(Stage 1193); expected and law solvency do not imply pathwise
solvency (Stage 1192); mean demand does not clear state by state
(Stage 1187); correlation with identical marginals raises expected
shortfall (Stage 1189); aggregate risk is unshareable and linear
equity is not insurance (Stage 1194); the flip kernel does not
converge (Stage 1041). Dividends share return risk proportionally;
nothing here phrases them as insurance. -/
theorem boundaries_stochastic
    (econ : StochasticComputeEconomy S ι J)
    (hα : 0 < econ.ge.α) (hα1 : econ.ge.α < 1) (hβ : 0 < econ.ge.β)
    (hK0 : 0 < econ.ge.K0) (h h' : ℕ → S) {i : ι}
    (hi : econ.ge.H.k0 i = 0) (hℓ : 0 < econ.ge.H.ℓ i) (t : ℕ)
    (hagree : ∀ j < t, h j = h' j)
    (hdiff : econ.ge.tech.A (h t) ≠ econ.ge.tech.A (h' t))
    {w Hh : ℝ} {cw cc : ℕ → ℝ} {s u : ℕ}
    (hbelow : econ.ge.β * w < (1 - econ.ge.β) * Hh)
    (hhtm : ∀ v, cc v = cw v) (hmove : cw s ≠ cw u)
    (wD D : S → ℝ) (βshare : ℝ) (xflip : ℝ) (hxflip : xflip ≠ 1 / 2) :
    (StochasticOwnerWorkerGE.con econ.ge.tech.A econ.ge.α econ.ge.β
        econ.ge.K0 h econ.ge.H i t
      ≠ StochasticOwnerWorkerGE.con econ.ge.tech.A econ.ge.α econ.ge.β
        econ.ge.K0 h' econ.ge.H i t)
    ∧ (StochasticComputeSolvency.ExpectedSolvent
          (fun _ : Fin 2 => 1 / 2) (fun s => if s = 0 then 3 else -1)
        ∧ StochasticComputeSolvency.insolventMass
            (fun _ : Fin 2 => 1 / 2) (fun s => if s = 0 then 3 else -1)
          = 1 / 2
        ∧ ¬ StochasticComputeSolvency.PathwiseSolvent
            (fun (h : ℕ → Fin 2) _ => if h 0 = 0 then (3 : ℝ) else -1))
    ∧ (StochasticComputeSolvency.LawSolvent
          (fun s : Fin 2 => if s = 0 then 1 else 0)
          (fun s => if s = 0 then 3 else -1)
        ∧ ¬ StochasticComputeSolvency.PathwiseSolvent
            (fun (h : ℕ → Fin 2) _ => if h 0 = 0 then (3 : ℝ) else -1))
    ∧ (∃ (d : ComputeDemandMarkovProcess.DemandShock (Fin 2))
          (μ : Fin 2 → ℝ), MarkovStationary.Law μ
          ∧ ComputeDemandMarkovProcess.meanSpend μ 1 d = 1 * 2
          ∧ ∀ s, ComputeDemandMarkovProcess.spend 1 d s ≠ 1 * 2)
    ∧ (∀ s₁ s₂ : S, ∑ i, econ.income i s₁ < ∑ i, econ.income i s₂ →
        ∃ i, econ.income i s₁ + econ.transfer i s₁
          < econ.income i s₂ + econ.transfer i s₂)
    ∧ (∀ s₁ s₂ : S, 0 < βshare → D s₁ < D s₂ →
        wD s₂ - wD s₁ < (wD s₂ + βshare * D s₂) - (wD s₁ + βshare * D s₁))
    ∧ ¬ ∃ L, Filter.Tendsto (fun n => (MarkovShocks.step 1 1)^[n] xflip)
        Filter.atTop (nhds L) := by
  have hwage := StochasticWorkerOwnerGEPartialDepreciation.ownership_does_not_insure_wage_risk
    econ.ge hα hα1 hβ hK0 h h' hi hℓ t hagree hdiff
    (w := w) (Hh := Hh) (cw := cw) (cc := cc) (s := s) (u := u)
    hbelow hhtm hmove
  have hexp := StochasticComputeSolvency.expected_solvent_not_pathwise
  have hlaw := StochasticComputeSolvency.law_solvent_not_pathwise
  exact ⟨hwage.1, ⟨hexp.1, hexp.2.2.1, hexp.2.2.2.2⟩,
    ⟨hlaw.1, hlaw.2.2.2⟩,
    ComputeDemandMarkovProcess.mean_demand_not_demand,
    (ComputeIncomeRiskSharing.aggregate_risk_unshareable econ.income
      econ.transfer econ.balanced).2,
    (ComputeIncomeRiskSharing.linear_equity_not_insurance econ.μ wD D
      βshare).2.2,
    MarkovShocks.no_convergence_flip hxflip⟩

/-- **Worked two-state example.** Continuing Stage 1186's worked
example (good-state output `16` at `K = 8`, `C = 4`, `Kc = 4`, shares
`α = 1/2`, `γ = 1/4`, taste share `θ = 1/4`): the kernel with
good-to-bad probability `1/4` and bad-to-good probability `1/2` has
stationary law `(2/3, 1/3)`; mean output is `40/3`, mean wage bill
and mean compute bill `10/3` each, mean rent `20/3`, exhausting mean
output; mean required replacement at compute stock `4` is `7/3`
against a bad-state requirement of `3`, a gap of `2/3`; mean compute
spending is `10/3`; and at cash `(3, -1)` expected solvency holds
while law solvency fails with insolvent mass `1/3`. All identities
are exact rational arithmetic, verified by unfolding. -/
theorem worked_example_two_state :
    MarkovStationary.Law (fun s : Fin 2 => if s = 0 then 2 / 3 else 1 / 3)
    ∧ InvariantLaws.Stationary
        (fun s s' : Fin 2 =>
          if s = 0 then (if s' = 0 then 3 / 4 else 1 / 4)
          else (if s' = 0 then 1 / 2 else 1 / 2))
        (fun s : Fin 2 => if s = 0 then 2 / 3 else 1 / 3)
    ∧ (∑ s : Fin 2, (if s = 0 then (2 / 3 : ℝ) else 1 / 3)
        * (if s = 0 then 16 else 8)) = 40 / 3
    ∧ (∑ s : Fin 2, (if s = 0 then (2 / 3 : ℝ) else 1 / 3)
        * ((1 / 4) * (if s = 0 then 16 else 8))) = 10 / 3
    ∧ (∑ s : Fin 2, (if s = 0 then (2 / 3 : ℝ) else 1 / 3)
        * ((1 / 2) * (if s = 0 then 16 else 8))) = 20 / 3
    ∧ (10 / 3 : ℝ) + 20 / 3 + 10 / 3 = 40 / 3
    ∧ (∑ s : Fin 2, (if s = 0 then (2 / 3 : ℝ) else 1 / 3)
        * ((if s = 0 then (1 / 2 : ℝ) else 3 / 4) * 4)) = 7 / 3
    ∧ (3 / 4 : ℝ) * 4 - 7 / 3 = 2 / 3
    ∧ (∑ s : Fin 2, (if s = 0 then (2 / 3 : ℝ) else 1 / 3)
        * ((1 / 4) * (if s = 0 then 16 else 8))) = 10 / 3
    ∧ StochasticComputeSolvency.ExpectedSolvent
        (fun s : Fin 2 => if s = 0 then 2 / 3 else 1 / 3)
        (fun s : Fin 2 => if s = 0 then 3 else -1)
    ∧ ¬ StochasticComputeSolvency.LawSolvent
        (fun s : Fin 2 => if s = 0 then 2 / 3 else 1 / 3)
        (fun s : Fin 2 => if s = 0 then 3 else -1)
    ∧ StochasticComputeSolvency.insolventMass
        (fun s : Fin 2 => if s = 0 then 2 / 3 else 1 / 3)
        (fun s : Fin 2 => if s = 0 then 3 else -1) = 1 / 3 := by
  refine ⟨⟨fun s => by fin_cases s <;> norm_num, by
      norm_num [Fin.sum_univ_two]⟩,
    fun s' => by fin_cases s' <;> simp [Fin.sum_univ_two] <;> norm_num,
    by norm_num [Fin.sum_univ_two],
    by norm_num [Fin.sum_univ_two],
    by norm_num [Fin.sum_univ_two],
    by norm_num,
    by norm_num [Fin.sum_univ_two],
    by norm_num,
    by norm_num [Fin.sum_univ_two],
    by unfold StochasticComputeSolvency.ExpectedSolvent
       norm_num [Fin.sum_univ_two],
    by intro hcon
       have := hcon 1 (by norm_num)
       norm_num at this,
    by unfold StochasticComputeSolvency.insolventMass
       norm_num [Fin.sum_univ_two]⟩

/-- **Regressions.** The stochastic layer contains the deterministic
economy: constant productivity and history-independent paths collapse
output to the Stage 1167 form on every history, and Stage 1186's
worked aggregates are recovered; an independent joint law recovers
zero covariance and factorising means (Stage 1189), so correlation is
exactly the extra content of the joint law; full depreciation
recovers the constant saving share `α * β` (Stage 1193) and Stage
1132's wage-risk NEGATIVE; at log utility the optimal saving split is
the same under any return law (Stage 1111 `log_neutral`). -/
theorem regressions
    (econ : StochasticComputeEconomy S ι J)
    {A₀ : ℝ} {K₀ L₀ C₀ : ℕ → ℝ}
    (hA : ∀ s, econ.ge.tech.A s = A₀)
    (hK : ∀ h t, econ.ge.K h t = K₀ t)
    (hL : ∀ h t, econ.ge.L h t = L₀ t)
    (hC : ∀ h t, econ.ge.C h t = C₀ t)
    {μ : S × S → ℝ} {μS μT : S → ℝ}
    (hμ : CorrelatedComputeShockLaw.Independent μ μS μT)
    (hμS : MarkovStationary.Law μS) (hμT : MarkovStationary.Law μT)
    (f g : S → ℝ) (h : ℕ → S) (t : ℕ) (hKt : 0 < econ.ge.K h t)
    (hδ1 : econ.ge.δ = 1)
    {Z : S → ℝ} {α β K0 : ℝ} (hZ : ∀ s, 0 < Z s) (hα : 0 < α)
    (hα1 : α < 1) (hβ : 0 < β) (hK0 : 0 < K0)
    (H : JointHouseholdSaving.Households ι K0) {i : ι}
    (hi : H.k0 i = 0) (hℓ : 0 < H.ℓ i) (h' : ℕ → S)
    (hagree : ∀ j < t, h j = h' j) (hdiff : Z (h t) ≠ Z (h' t))
    (s₀ : S) {βlog W : ℝ} {R R' : S → ℝ}
    (hβlog : 0 < βlog) (hW : 0 < W) (hR : ∀ s, 0 < R s)
    (hR' : ∀ s, 0 < R' s) :
    (∀ h t, StochasticWorkerOwnerGEPartialDepreciation.outPath econ.ge h t
      = ComputeAugmentedProduction.Y A₀ econ.ge.α econ.ge.γ
          (K₀ t) (L₀ t) (C₀ t))
    ∧ (∃ econ1186 : EndogenousReproducingEconomy.ReproducingEconomy
          4 (1 / 2) (1 / 4) 1 (2 / 3) (1 / 2) (1 / 2) (1 / 2) 1 1 2
          (1 / 4) (fun _ => 1) (fun _ => 1)
          (fun b : Bool => if b then 5 / 6 else 1 / 2) (fun _ => 1 / 2)
          (fun _ => 1 / 2) (fun _ => 0)
          (fun _ : Fin 1 => 1) (fun _ : Fin 1 => 1),
        econ1186.eq.K = 8 ∧ econ1186.eq.C = 4 ∧ econ1186.eq.Kc = 4
        ∧ econ1186.eq.cons = 8
        ∧ econ1186.eq.savings + econ1186.eq.retained = 6)
    ∧ (CorrelatedComputeShockLaw.cov μ (fun x => f x.1) (fun x => g x.2)
        = 0
      ∧ (∑ x, μ x * (f x.1 * g x.2))
        = (∑ s, μS s * f s) * (∑ t, μT t * g t))
    ∧ ((econ.ge.β * StochasticOwnerSaving.wealth econ.ge.δ econ.ge.α
            (econ.ge.tech.A (h t)) (econ.ge.K h t)
          - (1 - econ.ge.δ) * econ.ge.K h t)
        / FactorPrices.output (econ.ge.tech.A (h t)) econ.ge.α
            (econ.ge.K h t) 1
      = econ.ge.α * econ.ge.β)
    ∧ (StochasticOwnerWorkerGE.con Z α β K0 h H i t
      ≠ StochasticOwnerWorkerGE.con Z α β K0 h' H i t)
    ∧ (∀ c, 0 < c → c < W →
        UncertainChoice.U econ.ge.tech.P s₀ βlog W R c
          ≤ UncertainChoice.U econ.ge.tech.P s₀ βlog W R (W / (1 + βlog)))
    ∧ ∀ c, 0 < c → c < W →
        UncertainChoice.U econ.ge.tech.P s₀ βlog W R' c
          ≤ UncertainChoice.U econ.ge.tech.P s₀ βlog W R'
            (W / (1 + βlog)) := by
  have hdeg := StochasticWorkerOwnerGEPartialDepreciation.degenerate_and_independent_regression
    econ.ge hA hK hL hC hμ hμS hμT f g
  have hshare := StochasticWorkerOwnerGEPartialDepreciation.saving_share_state_contingent
    econ.ge h t hKt
  have hlog := CRRAPrecaution.log_neutral (P := econ.ge.tech.P)
    econ.ge.tech.hP s₀ (β := βlog) (W := W) (R := R) (R' := R')
    hβlog hW hR hR'
  obtain ⟨econ1186, hK8, hC4, hKc4, hcons, hfund, -⟩ :=
    EndogenousReproducingEconomy.worked_example_wave4.2.2.2.2.2.2
  exact ⟨hdeg.1, ⟨econ1186, hK8, hC4, hKc4, hcons, hfund⟩, hdeg.2,
    hshare.1.2.2 hδ1,
    StochasticOwnerWorkerGE.wage_risk (Z := Z) (α := α) (β := β)
      (K0 := K0) (h := h) hZ hα hα1 hβ hK0 H hi hℓ h' t hagree hdiff,
    hlog.1, hlog.2⟩

/-- **Welfare leg.** For concave utility, expected welfare under full
sharing of a state-contingent consumption profile is at least the
unshared expected welfare (Stage 1194's convex-order / Jensen leg:
the shared profile is the constant mean consumption), with equality
when consumption is state-independent. The welfare gain from
contingent contracts is thereby quantified; the converse equality
condition would need strict concavity and support hypotheses not in
Stage 1194 and is not claimed. -/
theorem welfare_leg
    {μs μu : MeasureTheory.Measure ℝ}
    (hord : ConvexOrderRiskSharing.IsConvexOrderLe μs μu)
    {u : ℝ → ℝ} (hu : ConcaveOn ℝ Set.univ u)
    (huμs : MeasureTheory.Integrable u μs)
    (huμu : MeasureTheory.Integrable u μu)
    (π c : S → ℝ) (hπ0 : ∀ s, 0 ≤ π s) (hπ : ∑ s, π s = 1)
    (c₀ : ℝ) :
    (∑ s, π s * u (c s) ≤ u (∑ s, π s * c s))
    ∧ (∑ s, π s * u ((fun _ => c₀) s)
        = u (∑ s, π s * (fun _ => c₀) s)) := by
  refine ⟨(ComputeIncomeRiskSharing.convex_order_ranking hord hu huμs
    huμu π c hπ0 hπ).2.2, ?_⟩
  show (∑ s, π s * u c₀) = u (∑ s, π s * c₀)
  rw [← Finset.sum_mul, ← Finset.sum_mul, hπ]
  simp

/-- **No complete stochastic economy claim (NEGATIVE).** Each
strengthening a complete claim would need fails in general: expected
solvency with positive insolvent mass does not give pathwise
solvency (Stage 1192); mean demand does not clear state by state
(Stage 1187); expected dispatch is not a feasible dispatch, costing
five times the statewise optimum in the Stage 1191 example;
correlation with identical marginals is not a hedge by default,
doubling expected shortfall in the Stage 1189 example; and the flip
kernel's stationary law does not attract (Stage 1041). General CRRA
existence with production, an invariant law for capital,
almost-sure ruin probabilities, and insurance of wage risk by
ownership are open or false; see the stage note. -/
theorem no_complete_stochastic_economy_claim (xflip : ℝ)
    (hxflip : xflip ≠ 1 / 2) :
    (StochasticComputeSolvency.ExpectedSolvent
        (fun _ : Fin 2 => 1 / 2) (fun s => if s = 0 then 3 else -1)
      ∧ StochasticComputeSolvency.insolventMass
          (fun _ : Fin 2 => 1 / 2) (fun s => if s = 0 then 3 else -1)
        = 1 / 2
      ∧ ¬ StochasticComputeSolvency.PathwiseSolvent
          (fun (h : ℕ → Fin 2) _ => if h 0 = 0 then (3 : ℝ) else -1))
    ∧ (∃ (d : ComputeDemandMarkovProcess.DemandShock (Fin 2))
          (μ : Fin 2 → ℝ), MarkovStationary.Law μ
          ∧ ComputeDemandMarkovProcess.meanSpend μ 1 d = 1 * 2
          ∧ ∀ s, ComputeDemandMarkovProcess.spend 1 d s ≠ 1 * 2)
    ∧ (let c : Fin 2 → Fin 2 → ℝ := ![![1, 9], ![9, 1]]
       let cap : Fin 2 → Fin 2 → ℝ := ![![10, 10], ![10, 10]]
       let M : Fin 2 → ℝ := ![10, 10]
       let x : Fin 2 → Fin 2 → ℝ := ![![10, 0], ![0, 10]]
       let lamS : Fin 2 → ℝ := ![5, 5]
       let μ : Fin 2 → ℝ := ![1 / 2, 1 / 2]
       StochasticComputeDispatch.dispatchS c cap M x lamS ∧
       (∀ s, CostBasedComputeDispatch.dispatchCost (fun j => c j s)
           (fun j => x j s) = 10) ∧
       (∀ j, ∑ s, μ s * x j s = 5) ∧
       ∀ s, CostBasedComputeDispatch.dispatchCost (fun j => c j s)
           (fun j => ∑ s', μ s' * x j s') = 50)
    ∧ (let μind : Fin 2 × Fin 2 → ℝ := fun _ => 1 / 4
       let μadv : Fin 2 × Fin 2 → ℝ := fun x => if x.1 = x.2 then 1 / 2 else 0
       let hshort : Fin 2 × Fin 2 → ℝ :=
         fun x => max ((x.1 : ℝ) + (x.2 : ℝ) - 1) 0
       (∀ s, CorrelatedComputeShockLaw.margLawL μind s
         = CorrelatedComputeShockLaw.margLawL μadv s) ∧
       (∀ t, CorrelatedComputeShockLaw.margLawR μind t
         = CorrelatedComputeShockLaw.margLawR μadv t) ∧
       (∑ x, μind x * (x.1 : ℝ)) = (∑ x, μadv x * (x.1 : ℝ)) ∧
       (∑ x, μind x * hshort x) = 1 / 4
       ∧ (∑ x, μadv x * hshort x) = 1 / 2
       ∧ (∑ x, μind x * (if hshort x = 0 then 1 else 0)) = 3 / 4
       ∧ (∑ x, μadv x * (if hshort x = 0 then 1 else 0)) = 1 / 2)
    ∧ ¬ ∃ L, Filter.Tendsto (fun n => (MarkovShocks.step 1 1)^[n] xflip)
        Filter.atTop (nhds L) := by
  have hexp := StochasticComputeSolvency.expected_solvent_not_pathwise
  obtain ⟨hd1, hd2, hd3, hd4⟩ :=
    StochasticComputeDispatch.expected_dispatch_not_feasible_dispatch
  exact ⟨⟨hexp.1, hexp.2.2.1, hexp.2.2.2.2⟩,
    ComputeDemandMarkovProcess.mean_demand_not_demand,
    ⟨hd1, hd2, hd3, fun s => (hd4 s).1⟩,
    CorrelatedComputeShockLaw.correlation_not_hedge_by_default,
    MarkovShocks.no_convergence_flip hxflip⟩

end StochasticProductiveComputeGE

#print axioms StochasticProductiveComputeGE.stochastic_economy_exists_restricted
#print axioms StochasticProductiveComputeGE.acceptance_tests_stochastic
#print axioms StochasticProductiveComputeGE.euler_and_precautionary_leg
#print axioms StochasticProductiveComputeGE.boundaries_stochastic
#print axioms StochasticProductiveComputeGE.worked_example_two_state
#print axioms StochasticProductiveComputeGE.regressions
#print axioms StochasticProductiveComputeGE.welfare_leg
#print axioms StochasticProductiveComputeGE.no_complete_stochastic_economy_claim
