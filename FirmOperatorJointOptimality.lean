/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import OperatorSupplyAttainability
import FirmComputeInvestmentFunding
import JointComputeFactorChoice
import ComputeAugmentedProduction

/-!
# Firm-operator joint optimality (Stage 1319)

Milestone 1 of the closure programme: production, input demand,
operator dispatch, capacity and replacement choices derived jointly
in one tuple, instead of one subsystem at a time. The base already
has each leg separately — Stage 1169 firm derived demand `Cstar`
(profit maximality, marginal product equal to price, expenditure
share), Stage 1136 joint input choice at the frontier, Stage 1153
heterogeneous unit costs, Stage 1154 merit-order dispatch, Stage
1161 capacity Nash, Stage 1239 supply and dispatch best-response
correspondences, Stage 1250 heterogeneous supply attainability as
the exact supply interval, Stage 1150 replacement requirement and
Stage 1173 investment funding. No landed stage states one choice
tuple satisfying all of those legs at once with the same compute
quantity, the same dispatch, the same capacity profile and the same
replacement quantity. That joint tuple is this stage.

`Environment` collects the supplied data: production parameters and
fixed factors, the compute price, heterogeneous requirements
`req : J → ι → ℝ` and common input prices `q : ι → ℝ` (the
heterogeneous-requirement leg the closure map names as missing),
shared input supplies, the capacity-game spending and unit charges,
the capacity price and funding sources, and the dated stock,
investment and depreciation paths. `Choice` is the tuple: output,
compute, dispatch by operator, input demand by operator and input,
capacity by operator, replacement. `JointOptimal` is the
conjunction of the original legs, each stated with the original
definitions: Stage 1167 output at the chosen compute, Stage 1169
profit maximality, Stage 1239 supply best response aggregating to
the chosen compute within shared inputs, frontier input demand
`req j k * dispatch j`, Stage 1161 capacity Nash at the capacity
profile the dispatch is bounded by, Stage 1150 replacement equal
to the requirement and to the investment path at the date, and
Stage 1173 funding of goods investment plus the replacement bill.
Nothing is restated: every leg is the original predicate or the
original quantity, imported.

**Results.**

* `compute_eq_cstar`: the compute leg is pinned. Any jointly
  optimal tuple has `compute = Cstar … p`, by Stage 1169 strict
  profit maximality against the tuple's own profit maximality and
  non-negativity of compute read off the dispatch bounds.
* `joint_pinned`: the joint derivation. From `JointOptimal` and
  positivity: compute is `Cstar`, output is Stage 1167 output at
  `Cstar`, expenditure is the compute share `p * compute =
  γ * output` (Stage 1169 `demand_derived`), marginal product
  equals price (Stage 1169 `marginal_at_cstar`), dispatch is a
  feasible merit-order dispatch (Stages 1154/1239) and a Stage 1239
  dispatch best response at unit costs, input demand is the unique
  cost-minimal frontier plan for each operator's dispatch at
  positive input prices (Stages 1136/1153), capacity satisfies the
  Stage 1161 corner-or-marginal-revenue dichotomy operator by
  operator, replacement equals the Stage 1150 requirement and the
  compute stock is preserved across the date (Stage 1150
  `trichotomy`), and the funding identity bounds goods investment
  plus the replacement bill by saving plus retained cash (Stage
  1173). Production, input demand, dispatch, capacity and
  replacement are read off one tuple, not five separate ones.
* `joint_exists_of_attainable`: construction. Given a capacity
  Nash profile, a supply best response at that profile aggregating
  to `Cstar` within shared inputs, investment meeting the
  replacement requirement, and the funding identity at the
  replacement bill, the tuple built from `Cstar`, that dispatch,
  frontier inputs, that capacity and the requirement is jointly
  optimal, with each component identified.
* `joint_exists_of_interval`: the dispatch leg derived rather
  than supplied, through Stage 1250: if `Cstar` lies in the exact
  heterogeneous supply interval at the capacity profile and every
  supply best response aggregating to `Cstar` respects the shared
  inputs, a jointly optimal tuple exists. The shared-input clause
  is a hypothesis, not derived: Stage 1250's merit-order
  infeasibility example is exactly the obstruction.
* `witness_joint`: an explicit non-vacuity witness. Two operators
  with heterogeneous requirements `1` and `2` at unit input price,
  compute price `1` (a tie for the cheap operator, shutdown for
  the dear one), derived demand and dispatch total `1`, output
  `2`, symmetric Nash capacity `2` per operator at spending `8`
  (Stage 1161 `symmetric_nash_exists`), replacement `1` holding a
  stock of `4` against total depreciation rate `1 / 4`, funded
  with goods investment `2`, replacement bill `3`, saving `4` and
  retained cash `1`. Every leg non-degenerate, hypotheses
  discharged.

**NEGATIVE.**

* `capacity_inadequacy_no_joint`: if total capacity is below
  derived demand `Cstar`, no jointly optimal tuple exists at that
  capacity profile. Firm optimality pins compute at `Cstar` and
  dispatch bounds aggregate to at most total capacity, so the
  legs are jointly inconsistent; raising price or demand-side
  adjustment is not optional. This is the joint-tuple form of
  Stage 1250 capacity adequacy.
* `joint_not_pinned_at_tie`: the joint tuple is not unique at a
  cost tie. With both operators at unit cost equal to price, two
  jointly optimal tuples share environment, compute, output,
  capacity and replacement and differ in dispatch and in input
  demand. Dispatch and the input split are genuinely set-valued
  at ties (Stage 1239); joint optimality does not manufacture a
  selection.

**Built on.** Stage 1169 (`Cstar`, `profit`, `profit_max`,
`demand_derived`, `marginal_at_cstar`, `cstar_pos`), Stage 1167
(`Y`, `rC`), Stage 1136 (`Feasible`, `unitCost`, `cost_bound`),
Stage 1153 (`unitCostOp`, `FeasibleOp`, `frontier_unique`), Stage
1154 (`FeasibleDispatch`, `MeritOrder`), Stage 1161 (`InvestNash`,
`best_response_iff`, `symmetric_nash_exists`), Stage 1239
(`supplyBR`, `dispatchBR`, `supplyBR_characterisation`,
`dispatchBR_identification`), Stage 1250 (`supplyInterval`,
`heterogeneous_interval_exact`), Stage 1150 (`required`,
`trichotomy`), Stage 1173 (`Funding`). Stage 1317's canonical
state is not imported: binding this tuple to that state is the
Stage 1321 assembly, and no identification is claimed here.

**Status: PARTIAL.** The joint tuple, its pinning and its
construction from attainability are proved as stated. What remains
supplied: the compute price and input prices (price formation is
Stage 1320); fixed factors `K`, `L` and factor prices (joint
factor choice with clearing is not derived here); the capacity
Nash profile in the construction (existence is Stage 1161's
symmetric profile or a supplied asymmetric one; asymmetric
existence is not claimed); shared-input feasibility of the
attaining dispatch (the Stage 1250 obstruction above); the stock,
investment and depreciation paths and the funding sources; and
binding to the Stage 1317 canonical state and to household choices
(Stages 1318/1321). Draft, not yet compiled; CI is the first
compiler. Manifest, lakefile and axiom-log entries follow CI
confirmation.

**Not claimed.** Any equilibrium existence for the whole economy;
uniqueness of the joint tuple (the tie NEGATIVE is the opposite);
price clearing; entry or exit stability of the capacity profile;
any number about a real economy.
-/

noncomputable section

namespace FirmOperatorJointOptimality

open Finset

variable {J ι : Type*} [Fintype J] [DecidableEq J] [Fintype ι]

/-- Supplied environment for one date of joint firm-operator
choice. Production parameters and fixed factors, compute price,
heterogeneous requirements and common input prices, shared input
supplies, capacity-game spending and charges, capacity price and
funding sources, and the dated stock, investment and depreciation
paths. Each field carries its own type on its own line. -/
structure Environment (J ι : Type*) where
  A : ℝ
  α : ℝ
  γ : ℝ
  K : ℝ
  L : ℝ
  rent : ℝ
  wage : ℝ
  p : ℝ
  q : ι → ℝ
  req : J → ι → ℝ
  X : ι → ℝ
  M : ℝ
  c : ℝ
  u : ℝ
  capPrice : ℝ
  savings : ℝ
  retained : ℝ
  invGoods : ℝ
  Kc : ℕ → ℝ
  I : ℕ → ℝ
  δw : ℕ → ℝ
  δr : ℕ → ℝ
  δo : ℕ → ℝ
  t : ℕ

#print axioms FirmOperatorJointOptimality.Environment

/-- The joint choice tuple: output, compute, dispatch by operator,
input demand by operator and input, capacity by operator, and
replacement. Each field carries its own type on its own line. -/
structure Choice (J ι : Type*) where
  output : ℝ
  compute : ℝ
  dispatch : J → ℝ
  inputs : J → ι → ℝ
  capacity : J → ℝ
  replacement : ℝ

#print axioms FirmOperatorJointOptimality.Choice

/-- Joint optimality of one tuple in one environment: Stage 1167
output at the chosen compute; Stage 1169 profit maximality; Stage
1239 supply best response at the chosen capacity aggregating to
the chosen compute within shared inputs; frontier input demand;
Stage 1161 capacity Nash at the same capacity profile; Stage 1150
replacement equal to the requirement and to the investment path;
Stage 1173 funding of goods investment plus the replacement bill.
Each leg is the original predicate or quantity. -/
structure JointOptimal (e : Environment J ι) (ch : Choice J ι) : Prop where
  output_eq : ch.output
    = ComputeAugmentedProduction.Y e.A e.α e.γ e.K e.L ch.compute
  firm_max : ∀ D : ℝ, 0 ≤ D →
    FirmOptimalComputeDemand.profit e.A e.α e.γ e.K e.L e.p e.rent
        e.wage D
      ≤ FirmOptimalComputeDemand.profit e.A e.α e.γ e.K e.L e.p
        e.rent e.wage ch.compute
  dispatch_supply : ch.dispatch
    ∈ OperatorBestResponseCorrespondence.supplyBR e.q e.req
      ch.capacity e.p
  dispatch_total : (∑ j, ch.dispatch j) = ch.compute
  dispatch_inputs : ∀ k : ι,
    (∑ j, e.req j k * ch.dispatch j) ≤ e.X k
  input_frontier : ∀ j : J,
    ch.inputs j = fun k : ι => e.req j k * ch.dispatch j
  capacity_nash : OperatorCapacityInvestment.InvestNash e.M e.c e.u
    ch.capacity
  replacement_eq : ch.replacement
    = ComputeReplacementPolicy.required e.Kc e.δw e.δr e.δo e.t
  replacement_path : ch.replacement = e.I e.t
  funding : FirmComputeInvestmentFunding.Funding e.savings
    e.retained e.invGoods (e.capPrice * ch.replacement)

#print axioms FirmOperatorJointOptimality.JointOptimal

/-- **The compute leg is pinned.** Any jointly optimal tuple
chooses exactly Stage 1169 derived demand. Compute is
non-negative through the dispatch bounds and total; any other
feasible quantity earns strictly less than `Cstar`, contradicting
the tuple's profit maximality. -/
theorem compute_eq_cstar (e : Environment J ι) (ch : Choice J ι)
    (hjoint : JointOptimal e ch)
    (hA : 0 < e.A) (hK : 0 < e.K) (hL : 0 < e.L)
    (hγ : 0 < e.γ) (hγ1 : e.γ < 1) (hp : 0 < e.p) :
    ch.compute
      = FirmOptimalComputeDemand.Cstar e.A e.α e.γ e.K e.L e.p := by
  have hb : ∀ j, 0 ≤ ch.dispatch j ∧ ch.dispatch j ≤ ch.capacity j :=
    ((OperatorBestResponseCorrespondence.supplyBR_characterisation
      e.q e.req ch.capacity e.p ch.dispatch).mp
      hjoint.dispatch_supply).1
  have hcompute : 0 ≤ ch.compute := by
    rw [← hjoint.dispatch_total]
    exact Finset.sum_nonneg fun j _ => (hb j).1
  by_contra hne
  have hstrict := (FirmOptimalComputeDemand.profit_max e.A e.α e.γ
    e.K e.L e.p e.rent e.wage hA hK hL hγ hγ1 hp).2 ch.compute
    hcompute hne
  have hmax := hjoint.firm_max
    (FirmOptimalComputeDemand.Cstar e.A e.α e.γ e.K e.L e.p)
    (FirmOptimalComputeDemand.cstar_pos e.A e.α e.γ e.K e.L e.p
      hA hK hL hγ hp).le
  linarith

#print axioms FirmOperatorJointOptimality.compute_eq_cstar

/-- **Joint derivation.** One jointly optimal tuple yields, at the
same quantities: derived demand and output, expenditure share,
marginal product equal to price, feasible merit-order dispatch
that is also a dispatch best response, unique cost-minimal
frontier input demand per operator, the capacity
corner-or-marginal-revenue dichotomy per operator, replacement
holding the compute stock, and the funding bound. -/
theorem joint_pinned (e : Environment J ι) (ch : Choice J ι)
    (hjoint : JointOptimal e ch)
    (hA : 0 < e.A) (hK : 0 < e.K) (hL : 0 < e.L)
    (hγ : 0 < e.γ) (hγ1 : e.γ < 1) (hp : 0 < e.p)
    (hq : ∀ k, 0 < e.q k)
    (hM : 0 < e.M) (hw : 0 < e.c + e.u)
    (hstock : ∀ s, e.Kc (s + 1)
      = (1 - (e.δw s + e.δr s + e.δo s)) * e.Kc s + e.I s) :
    ch.compute
        = FirmOptimalComputeDemand.Cstar e.A e.α e.γ e.K e.L e.p ∧
      ch.output = ComputeAugmentedProduction.Y e.A e.α e.γ e.K e.L
        (FirmOptimalComputeDemand.Cstar e.A e.α e.γ e.K e.L e.p) ∧
      e.p * ch.compute = e.γ * ch.output ∧
      ComputeAugmentedProduction.rC e.A e.α e.γ e.K e.L ch.compute
        = e.p ∧
      CostBasedComputeDispatch.FeasibleDispatch ch.capacity e.req
        e.X ch.compute ch.dispatch ∧
      CostBasedComputeDispatch.MeritOrder
        (fun j => HeterogeneousComputeOperators.unitCostOp e.q e.req j)
        ch.capacity ch.dispatch e.p ∧
      ch.dispatch ∈ OperatorBestResponseCorrespondence.dispatchBR
        (fun j => HeterogeneousComputeOperators.unitCostOp e.q e.req j)
        ch.capacity e.req e.X ch.compute ∧
      (∀ (j : J) (Y : ι → ℝ),
        JointComputeFactorChoice.Feasible (e.req j) (ch.dispatch j) Y →
        (∑ k, e.q k * ch.inputs j k) ≤ ∑ k, e.q k * Y k ∧
        ((∑ k, e.q k * Y k) = ∑ k, e.q k * ch.inputs j k →
          Y = ch.inputs j)) ∧
      (∀ j : J,
        (ch.capacity j = 0 ∧ e.M ≤ (e.c + e.u) * ∑ i, ch.capacity i) ∨
        (0 < ch.capacity j ∧
          e.M * (∑ i ∈ Finset.univ.erase j, ch.capacity i)
            = (e.c + e.u) * (∑ i, ch.capacity i) ^ 2)) ∧
      ch.replacement
        = ComputeReplacementPolicy.required e.Kc e.δw e.δr e.δo e.t ∧
      e.Kc (e.t + 1) = e.Kc e.t ∧
      e.invGoods + e.capPrice * ch.replacement
        = e.savings + e.retained ∧
      e.invGoods + e.capPrice * ch.replacement
        ≤ e.savings + e.retained := by
  have hcompute := compute_eq_cstar e ch hjoint hA hK hL hγ hγ1 hp
  have hchar := (OperatorBestResponseCorrespondence.supplyBR_characterisation
    e.q e.req ch.capacity e.p ch.dispatch).mp hjoint.dispatch_supply
  have hfeas : CostBasedComputeDispatch.FeasibleDispatch ch.capacity
      e.req e.X ch.compute ch.dispatch :=
    ⟨hchar.1, hjoint.dispatch_total, hjoint.dispatch_inputs⟩
  have hmerit : CostBasedComputeDispatch.MeritOrder
      (fun j => HeterogeneousComputeOperators.unitCostOp e.q e.req j)
      ch.capacity ch.dispatch e.p :=
    fun j => ⟨fun hlt => (hchar.2 j).1 hlt,
      fun hgt => (hchar.2 j).2 hgt⟩
  refine ⟨hcompute, ?_, ?_, ?_, hfeas, hmerit, ?_, ?_, ?_,
    hjoint.replacement_eq, ?_, hjoint.funding.identity,
    le_of_eq hjoint.funding.identity⟩
  · rw [hjoint.output_eq, hcompute]
  · rw [hjoint.output_eq, hcompute]
    exact FirmOptimalComputeDemand.demand_derived e.A e.α e.γ e.K
      e.L e.p hA hK hL hγ hγ1 hp
  · rw [hcompute]
    exact FirmOptimalComputeDemand.marginal_at_cstar e.A e.α e.γ e.K
      e.L e.p hA hK hL hγ hγ1 hp
  · exact (OperatorBestResponseCorrespondence.dispatchBR_identification
      (J := J) (ι := ι)
      (fun j => HeterogeneousComputeOperators.unitCostOp e.q e.req j)
      ch.capacity e.req e.X ch.compute).2.1 ch.dispatch e.p hmerit
      hfeas
  · intro j Y hY
    have hcost : (∑ k, e.q k * ch.inputs j k)
        = JointComputeFactorChoice.unitCost e.q (e.req j)
          * ch.dispatch j := by
      rw [hjoint.input_frontier j]
      unfold JointComputeFactorChoice.unitCost
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun k _ => by ring
    have hbound := JointComputeFactorChoice.cost_bound
      (a := e.req j) (q := e.q) (Q := ch.dispatch j) (X := Y)
      (fun k => (hq k).le) hY
    refine ⟨by rw [hcost]; exact hbound, fun heq => ?_⟩
    have hfrontier := HeterogeneousComputeOperators.frontier_unique
      (J := J) (ι := ι) (a := e.req) (q := e.q)
      (cap := fun j _ => ch.capacity j) (j := j) (t := 0)
      (Q := ch.dispatch j) (X := Y) hq
      ⟨(hchar.1 j).1, (hchar.1 j).2, hY⟩
      (by show (∑ k, e.q k * Y k)
            = JointComputeFactorChoice.unitCost e.q (e.req j)
              * ch.dispatch j
          rw [← hcost]; exact heq)
    funext k
    rw [hjoint.input_frontier j]
    exact hfrontier k
  · intro j
    exact (OperatorCapacityInvestment.best_response_iff
      (J := J) (M := e.M) (c := e.c) (u := e.u) hM hw
      (K := ch.capacity) hjoint.capacity_nash.1 j).mp
      (hjoint.capacity_nash.2.2 j)
  · exact (ComputeReplacementPolicy.trichotomy
      (Kc := e.Kc) (I := e.I) (δw := e.δw) (δr := e.δr)
      (δo := e.δo) hstock e.t).1.mpr
      (by rw [← hjoint.replacement_path, hjoint.replacement_eq])

#print axioms FirmOperatorJointOptimality.joint_pinned

/-- **Construction from attainability.** A capacity Nash profile,
a supply best response there aggregating to derived demand within
shared inputs, investment meeting the replacement requirement and
the funding identity at the replacement bill assemble into one
jointly optimal tuple with identified components. -/
theorem joint_exists_of_attainable (e : Environment J ι)
    (cap : J → ℝ) (x : J → ℝ)
    (hA : 0 < e.A) (hK : 0 < e.K) (hL : 0 < e.L)
    (hγ : 0 < e.γ) (hγ1 : e.γ < 1) (hp : 0 < e.p)
    (hNash : OperatorCapacityInvestment.InvestNash e.M e.c e.u cap)
    (hsupply : x ∈ OperatorBestResponseCorrespondence.supplyBR
      e.q e.req cap e.p)
    (htotal : (∑ j, x j)
      = FirmOptimalComputeDemand.Cstar e.A e.α e.γ e.K e.L e.p)
    (hinputs : ∀ k : ι, (∑ j, e.req j k * x j) ≤ e.X k)
    (hrepl : e.I e.t
      = ComputeReplacementPolicy.required e.Kc e.δw e.δr e.δo e.t)
    (hfund : e.invGoods + e.capPrice
        * ComputeReplacementPolicy.required e.Kc e.δw e.δr e.δo e.t
      = e.savings + e.retained)
    (hsav : 0 ≤ e.savings) (hret : 0 ≤ e.retained) :
    ∃ ch : Choice J ι, JointOptimal e ch ∧
      ch.compute
        = FirmOptimalComputeDemand.Cstar e.A e.α e.γ e.K e.L e.p ∧
      ch.dispatch = x ∧ ch.capacity = cap ∧
      ch.replacement
        = ComputeReplacementPolicy.required e.Kc e.δw e.δr e.δo e.t := by
  refine ⟨⟨ComputeAugmentedProduction.Y e.A e.α e.γ e.K e.L
        (FirmOptimalComputeDemand.Cstar e.A e.α e.γ e.K e.L e.p),
      FirmOptimalComputeDemand.Cstar e.A e.α e.γ e.K e.L e.p,
      x, fun j k => e.req j k * x j, cap,
      ComputeReplacementPolicy.required e.Kc e.δw e.δr e.δo e.t⟩,
    ⟨rfl, ?_, hsupply, htotal, hinputs, fun j => rfl, hNash, rfl,
      hrepl.symm, ⟨hfund, hsav, hret⟩⟩, rfl, rfl, rfl, rfl⟩
  exact (FirmOptimalComputeDemand.profit_max e.A e.α e.γ e.K e.L
    e.p e.rent e.wage hA hK hL hγ hγ1 hp).1

#print axioms FirmOperatorJointOptimality.joint_exists_of_attainable

/-- **Construction from the supply interval.** The dispatch leg is
derived through Stage 1250 exact heterogeneous attainability:
derived demand in the supply interval at a capacity Nash profile
gives a supply best response aggregating to it. Shared-input
feasibility of every such response remains a hypothesis, as Stage
1250's merit-order infeasibility example requires. -/
theorem joint_exists_of_interval (e : Environment J ι)
    (cap : J → ℝ)
    (hA : 0 < e.A) (hK : 0 < e.K) (hL : 0 < e.L)
    (hγ : 0 < e.γ) (hγ1 : e.γ < 1) (hp : 0 < e.p)
    (hNash : OperatorCapacityInvestment.InvestNash e.M e.c e.u cap)
    (hinterval : FirmOptimalComputeDemand.Cstar e.A e.α e.γ e.K e.L
        e.p
      ∈ OperatorSupplyAttainability.supplyInterval
        (fun j => HeterogeneousComputeOperators.unitCostOp e.q e.req j)
        cap e.p)
    (hinputs : ∀ x : J → ℝ,
      x ∈ OperatorBestResponseCorrespondence.supplyBR e.q e.req cap
          e.p →
      (∑ j, x j)
          = FirmOptimalComputeDemand.Cstar e.A e.α e.γ e.K e.L e.p →
      ∀ k : ι, (∑ j, e.req j k * x j) ≤ e.X k)
    (hrepl : e.I e.t
      = ComputeReplacementPolicy.required e.Kc e.δw e.δr e.δo e.t)
    (hfund : e.invGoods + e.capPrice
        * ComputeReplacementPolicy.required e.Kc e.δw e.δr e.δo e.t
      = e.savings + e.retained)
    (hsav : 0 ≤ e.savings) (hret : 0 ≤ e.retained) :
    ∃ ch : Choice J ι, JointOptimal e ch ∧ ch.capacity = cap := by
  obtain ⟨x, hxsupply, hxtotal⟩ :=
    (OperatorSupplyAttainability.heterogeneous_interval_exact
      (J := J) (ι := ι) e.q e.req cap e.p
      (FirmOptimalComputeDemand.Cstar e.A e.α e.γ e.K e.L e.p)
      hNash.1).1.mpr hinterval
  obtain ⟨ch, hjoint, -, -, hcap, -⟩ := joint_exists_of_attainable
    e cap x hA hK hL hγ hγ1 hp hNash hxsupply hxtotal
    (hinputs x hxsupply hxtotal) hrepl hfund hsav hret
  exact ⟨ch, hjoint, hcap⟩

#print axioms FirmOperatorJointOptimality.joint_exists_of_interval

/-- **NEGATIVE: capacity inadequacy allows no joint tuple.** Below
derived demand, total capacity cannot carry a dispatch aggregating
to the compute quantity firm optimality pins. -/
theorem capacity_inadequacy_no_joint (e : Environment J ι)
    (ch : Choice J ι) (hjoint : JointOptimal e ch)
    (hA : 0 < e.A) (hK : 0 < e.K) (hL : 0 < e.L)
    (hγ : 0 < e.γ) (hγ1 : e.γ < 1) (hp : 0 < e.p)
    (hlt : (∑ j, ch.capacity j)
      < FirmOptimalComputeDemand.Cstar e.A e.α e.γ e.K e.L e.p) :
    False := by
  have hb : ∀ j, 0 ≤ ch.dispatch j ∧ ch.dispatch j ≤ ch.capacity j :=
    ((OperatorBestResponseCorrespondence.supplyBR_characterisation
      e.q e.req ch.capacity e.p ch.dispatch).mp
      hjoint.dispatch_supply).1
  have hle : (∑ j, ch.dispatch j) ≤ ∑ j, ch.capacity j :=
    Finset.sum_le_sum fun j _ => (hb j).2
  rw [hjoint.dispatch_total,
    compute_eq_cstar e ch hjoint hA hK hL hγ hγ1 hp] at hle
  exact not_lt_of_ge hle hlt

#print axioms FirmOperatorJointOptimality.capacity_inadequacy_no_joint

/-- Witness environment: two operators, one input, heterogeneous
requirements `1` and `2` at unit input price, compute price `1`,
derived demand `1` and output `2` at `γ = 1 / 2`, capacity
spending `8` at unit charges `1 / 2 + 1 / 2`, replacement bill at
capacity price `3`, stock `4` against total depreciation `1 / 4`. -/
def witnessEnv : Environment (Fin 2) (Fin 1) where
  A := 1
  α := 0
  γ := 1 / 2
  K := 4
  L := 4
  rent := 1 / 4
  wage := 1 / 2
  p := 1
  q := fun _ => 1
  req := fun j _ => if j = 0 then 1 else 2
  X := fun _ => 1
  M := 8
  c := 1 / 2
  u := 1 / 2
  capPrice := 3
  savings := 4
  retained := 1
  invGoods := 2
  Kc := fun _ => 4
  I := fun _ => 1
  δw := fun _ => 1 / 8
  δr := fun _ => 1 / 16
  δo := fun _ => 1 / 16
  t := 0

#print axioms FirmOperatorJointOptimality.witnessEnv

theorem witness_cstar :
    FirmOptimalComputeDemand.Cstar 1 0 (1 / 2) 4 4 1 = 1 := by
  have h4 : (4 : ℝ) ^ ((1 : ℝ) / 2) = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, ← Real.rpow_natCast,
      ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  unfold FirmOptimalComputeDemand.Cstar FirmOptimalComputeDemand.base
  have hexp : (1 : ℝ) - 0 - 1 / 2 = 1 / 2 := by norm_num
  simp only [hexp, Real.rpow_zero, h4]
  norm_num

#print axioms FirmOperatorJointOptimality.witness_cstar

theorem witness_nash :
    OperatorCapacityInvestment.InvestNash 8 (1 / 2) (1 / 2)
      (fun _ : Fin 2 => 2) := by
  have h := (OperatorCapacityInvestment.symmetric_nash_exists
    (J := Fin 2) (M := 8) (c := 1 / 2) (u := 1 / 2)
    (by norm_num) (by norm_num) (by simp)).1
  have hcap : (fun _ : Fin 2 => (8 : ℝ) * ((Fintype.card (Fin 2) : ℝ) - 1)
        / ((Fintype.card (Fin 2) : ℝ) ^ 2 * (1 / 2 + 1 / 2)))
      = fun _ : Fin 2 => 2 := by
    funext j
    simp only [Fintype.card_fin]
    norm_num
  rw [hcap] at h
  exact h

#print axioms FirmOperatorJointOptimality.witness_nash

/-- **Non-vacuity witness.** The witness environment carries a
jointly optimal tuple with compute `1`, output `2`, dispatch
concentrated on the cheap operator at the tie price, capacity `2`
per operator, replacement `1`, and every hypothesis discharged
through the construction theorem. -/
theorem witness_joint :
    ∃ ch : Choice (Fin 2) (Fin 1), JointOptimal witnessEnv ch ∧
      ch.compute = 1 ∧ ch.output = 2 ∧
      ch.dispatch = (fun j => if j = 0 then 1 else 0) ∧
      ch.capacity = (fun _ => 2) ∧ ch.replacement = 1 ∧
      ch.dispatch 0 = 1 ∧ ch.dispatch 1 = 0 ∧
      ch.inputs 0 0 = 1 ∧ ch.inputs 1 0 = 0 ∧
      (∑ j, ch.capacity j) = 4 := by
  obtain ⟨ch, hjoint, hcompute, hdispatch, hcapacity, hreplacement⟩ :=
    joint_exists_of_attainable witnessEnv (fun _ => 2)
      (fun j => if j = 0 then 1 else 0)
      (by norm_num [witnessEnv]) (by norm_num [witnessEnv])
      (by norm_num [witnessEnv]) (by norm_num [witnessEnv])
      (by norm_num [witnessEnv]) (by norm_num [witnessEnv])
      witness_nash
      (by
        refine (OperatorBestResponseCorrespondence.supplyBR_characterisation
          witnessEnv.q witnessEnv.req (fun _ => 2) witnessEnv.p _).mpr
          ⟨fun j => ?_, fun j => ⟨fun hlt => ?_, fun hgt => ?_⟩⟩
        · fin_cases j <;> norm_num [witnessEnv]
        · have hcost : HeterogeneousComputeOperators.unitCostOp
              witnessEnv.q witnessEnv.req j
              = if j = 0 then 1 else 2 := by
            unfold HeterogeneousComputeOperators.unitCostOp
              JointComputeFactorChoice.unitCost
            simp [witnessEnv]
          rw [hcost] at hlt
          fin_cases j <;> norm_num [witnessEnv] at hlt
        · have hcost : HeterogeneousComputeOperators.unitCostOp
              witnessEnv.q witnessEnv.req j
              = if j = 0 then 1 else 2 := by
            unfold HeterogeneousComputeOperators.unitCostOp
              JointComputeFactorChoice.unitCost
            simp [witnessEnv]
          rw [hcost] at hgt
          fin_cases j
          · norm_num [witnessEnv] at hgt
          · norm_num [witnessEnv])
      (by
        show (∑ j : Fin 2, (if j = 0 then (1 : ℝ) else 0))
            = FirmOptimalComputeDemand.Cstar 1 0 (1 / 2) 4 4 1
        rw [witness_cstar, Fin.sum_univ_two]
        norm_num)
      (by
        intro k
        show (∑ j : Fin 2, (if j = 0 then (1 : ℝ) else 2)
            * (if j = 0 then (1 : ℝ) else 0)) ≤ 1
        rw [Fin.sum_univ_two]
        norm_num)
      (by norm_num [witnessEnv, ComputeReplacementPolicy.required])
      (by norm_num [witnessEnv, ComputeReplacementPolicy.required])
      (by norm_num [witnessEnv]) (by norm_num [witnessEnv])
  have houtput : ch.output = 2 := by
    have h4 : (4 : ℝ) ^ ((1 : ℝ) / 2) = 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, ← Real.rpow_natCast,
        ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
      norm_num
    rw [hjoint.output_eq, hcompute]
    show ComputeAugmentedProduction.Y 1 0 (1 / 2) 4 4
        (FirmOptimalComputeDemand.Cstar 1 0 (1 / 2) 4 4 1) = 2
    rw [witness_cstar]
    unfold ComputeAugmentedProduction.Y
    have hexp : (1 : ℝ) - 0 - 1 / 2 = 1 / 2 := by norm_num
    simp only [hexp, Real.rpow_zero, Real.one_rpow, h4]
    norm_num
  refine ⟨ch, hjoint, ?_, houtput, hdispatch, hcapacity, ?_,
    by rw [hdispatch]; norm_num, by rw [hdispatch]; norm_num,
    ?_, ?_, by rw [hcapacity, Fin.sum_univ_two]; norm_num⟩
  · rw [hcompute]
    exact witness_cstar
  · rw [hreplacement]
    norm_num [witnessEnv, ComputeReplacementPolicy.required]
  · rw [hjoint.input_frontier 0]
    norm_num [witnessEnv, hdispatch]
  · rw [hjoint.input_frontier 1]
    norm_num [witnessEnv, hdispatch]

#print axioms FirmOperatorJointOptimality.witness_joint

/-- Tied-cost variant of the witness environment: both operators
require one unit of input per unit of compute, so both unit costs
equal the price. -/
def tieEnv : Environment (Fin 2) (Fin 1) where
  A := 1
  α := 0
  γ := 1 / 2
  K := 4
  L := 4
  rent := 1 / 4
  wage := 1 / 2
  p := 1
  q := fun _ => 1
  req := fun _ _ => 1
  X := fun _ => 1
  M := 8
  c := 1 / 2
  u := 1 / 2
  capPrice := 3
  savings := 4
  retained := 1
  invGoods := 2
  Kc := fun _ => 4
  I := fun _ => 1
  δw := fun _ => 1 / 8
  δr := fun _ => 1 / 16
  δo := fun _ => 1 / 16
  t := 0

#print axioms FirmOperatorJointOptimality.tieEnv

/-- **NEGATIVE: joint optimality does not pin dispatch at a tie.**
Two jointly optimal tuples in the tied environment agree on
compute, capacity and replacement and differ in dispatch: the
whole unit of derived demand can sit on either operator. Input
demand differs with it. -/
theorem joint_not_pinned_at_tie :
    ∃ ch₁ ch₂ : Choice (Fin 2) (Fin 1),
      JointOptimal tieEnv ch₁ ∧ JointOptimal tieEnv ch₂ ∧
      ch₁.compute = ch₂.compute ∧ ch₁.capacity = ch₂.capacity ∧
      ch₁.replacement = ch₂.replacement ∧ ch₁.dispatch ≠ ch₂.dispatch := by
  have hsupply : ∀ x : Fin 2 → ℝ,
      (∀ j, 0 ≤ x j ∧ x j ≤ 2) →
      x ∈ OperatorBestResponseCorrespondence.supplyBR tieEnv.q
        tieEnv.req (fun _ => 2) tieEnv.p := by
    intro x hx
    refine (OperatorBestResponseCorrespondence.supplyBR_characterisation
      tieEnv.q tieEnv.req (fun _ => 2) tieEnv.p x).mpr
      ⟨hx, fun j => ⟨fun hlt => ?_, fun hgt => ?_⟩⟩
    · have hcost : HeterogeneousComputeOperators.unitCostOp
          tieEnv.q tieEnv.req j = 1 := by
        unfold HeterogeneousComputeOperators.unitCostOp
          JointComputeFactorChoice.unitCost
        simp [tieEnv]
      rw [hcost] at hlt
      norm_num [tieEnv] at hlt
    · have hcost : HeterogeneousComputeOperators.unitCostOp
          tieEnv.q tieEnv.req j = 1 := by
        unfold HeterogeneousComputeOperators.unitCostOp
          JointComputeFactorChoice.unitCost
        simp [tieEnv]
      rw [hcost] at hgt
      norm_num [tieEnv] at hgt
  obtain ⟨ch₁, hj₁, hcomp₁, hdisp₁, hcap₁, hrepl₁⟩ :=
    joint_exists_of_attainable tieEnv (fun _ => 2)
      (fun j => if j = 0 then 1 else 0)
      (by norm_num [tieEnv]) (by norm_num [tieEnv])
      (by norm_num [tieEnv]) (by norm_num [tieEnv])
      (by norm_num [tieEnv]) (by norm_num [tieEnv])
      witness_nash
      (hsupply _ fun j => by fin_cases j <;> norm_num)
      (by show (∑ j : Fin 2, (if j = 0 then (1 : ℝ) else 0))
            = FirmOptimalComputeDemand.Cstar 1 0 (1 / 2) 4 4 1
          rw [witness_cstar, Fin.sum_univ_two]; norm_num)
      (by intro k
          show (∑ j : Fin 2, (1 : ℝ)
              * (if j = 0 then (1 : ℝ) else 0)) ≤ 1
          rw [Fin.sum_univ_two]; norm_num)
      (by norm_num [tieEnv, ComputeReplacementPolicy.required])
      (by norm_num [tieEnv, ComputeReplacementPolicy.required])
      (by norm_num [tieEnv]) (by norm_num [tieEnv])
  obtain ⟨ch₂, hj₂, hcomp₂, hdisp₂, hcap₂, hrepl₂⟩ :=
    joint_exists_of_attainable tieEnv (fun _ => 2)
      (fun j => if j = 1 then 1 else 0)
      (by norm_num [tieEnv]) (by norm_num [tieEnv])
      (by norm_num [tieEnv]) (by norm_num [tieEnv])
      (by norm_num [tieEnv]) (by norm_num [tieEnv])
      witness_nash
      (hsupply _ fun j => by fin_cases j <;> norm_num)
      (by show (∑ j : Fin 2, (if j = 1 then (1 : ℝ) else 0))
            = FirmOptimalComputeDemand.Cstar 1 0 (1 / 2) 4 4 1
          rw [witness_cstar, Fin.sum_univ_two]; norm_num)
      (by intro k
          show (∑ j : Fin 2, (1 : ℝ)
              * (if j = 1 then (1 : ℝ) else 0)) ≤ 1
          rw [Fin.sum_univ_two]; norm_num)
      (by norm_num [tieEnv, ComputeReplacementPolicy.required])
      (by norm_num [tieEnv, ComputeReplacementPolicy.required])
      (by norm_num [tieEnv]) (by norm_num [tieEnv])
  refine ⟨ch₁, ch₂, hj₁, hj₂, by rw [hcomp₁, hcomp₂],
    by rw [hcap₁, hcap₂], by rw [hrepl₁, hrepl₂], fun hEq => ?_⟩
  have h0 : ch₁.dispatch 0 = ch₂.dispatch 0 := by rw [hEq]
  rw [hdisp₁, hdisp₂] at h0
  norm_num at h0

#print axioms FirmOperatorJointOptimality.joint_not_pinned_at_tie

end FirmOperatorJointOptimality

end
