/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import FiniteHorizonComputeEquilibriumExistence
import ComputeFeasibleStateInvariant
import ComputeMarketClearingMap
import DynamicComputeEquilibriumState
import OperatorBestResponseCorrespondence
import FirmOptimalComputeDemand
import ComputeAugmentedProduction
import HeterogeneousComputeOperators
import JointComputeFactorChoice
import TransitionDividendLabour

/-!
# Supplied consistency audit (Stage 1247)

Wave 11 eliminates Stage 1244's supplied `DateConsistency` and
context path: households, firms, operators, suppliers, ownership
holders and governance are to generate the consistency conditions
themselves. This stage proves no existence. It puts on record, as
theorems, the two defects in Stage 1244 as landed that the wave
must repair first, and states the exact supply interval and
crossing-price boundary that force the route choice. Building the
rest of the wave on a vacuous base without saying so would be
dishonest; the NEGATIVEs here are the content.

**Finding 1: the horizon hypothesis is unsatisfiable.**
`finite_horizon_equilibrium_of_unsatisfiable_consistency` assumes consistency at every
feasible state with the initial constitution and access, together
with `0 < s.K`. But Stage 1238 `FeasibleStates` constrains only
the share simplex, `0 ≤ K ≤ Kmax`, `0 ≤ Kc ≤ Kcmax`, budget
receipts equal to book receipts, cumulative solvency, governance
ranges and positive saving weights. It allows `K = 0` and does not
constrain hours at all. Given any feasible `s0`, the state
`{s0 with K := 0}` is feasible with the initial rule, so the
hypothesis yields `0 < 0`; and no `DateConsistency` holds at
`{s0 with ℓ := 0}`, since `labour_eq` then forces aggregate
labour to zero against `labour_pos`. The hypothesis package of
the principal theorem is contradictory, so as landed it proves
nothing about any economy. Stage 1244's per-date lemma is not
impugned; the repair is domain restriction — consistency on an
invariant subset closed under the successor construction, with
the context defined from parameters, state and selections —
which is the work of Stages 1254–1255.

**Finding 2: the boundary signs force a degenerate price box.**
Firm compute spending `p * Cstar p` is strictly decreasing in
price: expenditure at the optimum is the compute share `γ` of
output (Stage 1169 `demand_derived`) and optimal output is
strictly antitone in price (firm elasticity `1 / (1 - γ) > 1`
beats household elasticity `1`). Stage 1244's `boundary_low` and
`boundary_high` therefore force `pmin = pmax` with expenditure
pinned to `γ * Y / θ` at every date. The intermediate-value step
is not a wide-box argument and cannot be made one by choosing
the box cleverly. The honest replacement, taken by this wave, is
to fix the price by an equation — the slack regime
`p = unitCost par.q par.a`, the only regime compatible with
Stage 1174 joint-clearing identification and with supply
attainability at predetermined capacity — and to make
expenditure the derived quantity meeting `θ * expenditure = γ * Y`
through the distribution margin.

**Results.**
* `supplyInterval`: the exact aggregate supply interval
  `[∑_{c j < p} cap j, ∑_{c j ≤ p} cap j]` at unit costs `c`.
* `hcons_unsatisfiable` (NEGATIVE, headline): the Stage 1244
  horizon hypothesis shape is false at every feasible initial
  state, and no `DateConsistency` holds at zero hours.
* `finite_horizon_hypotheses_contradictory` (NEGATIVE): there is
  no context path and feasible initial state meeting the
  hypothesis package — the vacuity stated as a theorem, not as
  prose criticism.
* `spending_strictAntiOn`: firm compute spending strictly
  decreasing in price on `Ioi 0`, for reuse in Stage 1255.
* `boundary_signs_degenerate` (NEGATIVE): Stage 1244's boundary
  signs with `pmin ≤ pmax` imply `pmin = pmax` and expenditure
  pinned at the single price.
* `supply_aggregate_interval`: aggregate profit-maximal supply
  is exactly `supplyInterval` — necessity from Stage 1239
  `supplyBR_characterisation`, sufficiency by proportional fill
  in the tied group — with the below-all-costs `{0}` and
  above-all-costs `{∑ cap}` corollaries recovering Stage 1242
  `boundary_price_not_clearing` legs as special cases.
* `attainability_characterised`: the attainable supply leg at
  price `p` holds iff firm demand lies in the supply interval;
  under identical technology at the slack price, iff firm demand
  does not exceed total capacity.
* `crossing_price_unique`: for positive household compute
  spending `θe` there is a unique positive crossing price with
  `θe = p * Cstar p` — spending diverges at low price and
  vanishes at high price, and is strictly antitone.
* `crossing_price_supply_boundary` (NEGATIVE): at a crossing
  price different from unit cost, identical-technology supply
  attainability forces price above unit cost and total capacity
  exactly equal to firm demand — the rejected crossing-price
  route, priced. Below unit cost supply is zero; exact clearing
  generically fails.
* `consistency_domain_necessary` (NEGATIVE bundle): exhibited
  feasible states and parameter regimes violating each would-be
  derivation — zero compute capital is feasible while capacity
  adequacy fails at positive stocks and labour; all-idle hours
  give aggregate labour exactly zero (Stage 1179
  `fixed_labour_overstates` form); and `θ < γ` makes the
  required portfolio allocation negative. Consistency cannot be
  derived on the whole feasible set; an invariant domain is
  necessary, not a convenience.

**Built on.** Stage 1244 (`DateConsistency`,
`finite_horizon_equilibrium_of_unsatisfiable_consistency` hypothesis shape); Stage 1238
(`FeasibleStates`, `Truncation`); Stage 1237
(`ComputeEquilibriumParams`, `DynamicState`, `ParamsValid`);
Stage 1242 (`ClearingContext`); Stage 1239
(`supplyBR_characterisation`); Stage 1169 (`Cstar`,
`demand_derived`, `output_strictAntiOn_price`, `cstar_pos`,
`base_pos`, `demand_unbounded_low_price`,
`demand_vanishes_high_price`); Stage 1167 (`Y` through Stage
1169); Stage 1153 (`unitCostOp`); Stage 1137 (`unitCost`);
Stage 1179 (`labourAgg`, `fixed_labour_overstates`).

**Status: PARTIAL.** Audit and boundary mathematics only; no
existence claim. Supplied, as objects of audit: parameters,
truncation, context path, capacities. Derived: vacuity,
degeneracy, the supply interval, crossing uniqueness, and the
domain-necessity exhibits. Retained opens, named for the wave:
the invariant domain and its preservation (Stage 1254), the
defined context and strengthened existence theorem (Stages
1255–1256), heterogeneous operator technology and vector
input-price formation, metering truth, identity uniqueness in
the world.

**Not claimed.** Any repair of Stage 1244 in this stage, any
existence, uniqueness, identification or viability theorem, or
any number about a real economy. Integrated in the integrated library, compiled in the library; CI is
the integrated library build. Manifest, lakefile and axiom-log entries
follow CI confirmation.
-/

namespace SuppliedConsistencyAudit

open Finset Filter Topology
open scoped Classical

variable {I κ J P ι : Type*} [Fintype I] [DecidableEq I] [Fintype κ]
  [Fintype J] [DecidableEq J] [Fintype ι]

/-- The exact aggregate supply interval at unit costs `c`,
capacities `cap` and price `p`: operators below price run at
capacity, operators above price shut down, and the tied group
fills proportionally, so every total between the two bounds is
attainable and no total outside them is. The filter predicates
elaborate under `open scoped Classical`, matching the instance
form of the cited correspondence modules. -/
def supplyInterval {J : Type*} [Fintype J] (c cap : J → ℝ)
    (p : ℝ) : Set ℝ :=
  Set.Icc (∑ j ∈ Finset.univ.filter (fun j => c j < p), cap j)
    (∑ j ∈ Finset.univ.filter (fun j => c j ≤ p), cap j)

#print axioms SuppliedConsistencyAudit.supplyInterval

omit [DecidableEq I] [DecidableEq J] in
/-- **NEGATIVE, headline: the Stage 1244 horizon hypothesis is
unsatisfiable.** At every feasible initial state, consistency at
every feasible state with the initial constitution and access —
the `hcons` shape of `finite_horizon_equilibrium_of_unsatisfiable_consistency` is
false: `{s0 with K := 0}` is feasible with the initial rule and
violates `0 < s.K`. And no `DateConsistency` holds at zero
hours, where `labour_eq` forces aggregate labour to zero against
`labour_pos`. Feasibility constrains neither `K` away from zero
nor hours at all; the hypothesis package is contradictory as
landed. -/
theorem hcons_unsatisfiable
    (par : DynamicComputeEquilibriumState.ComputeEquilibriumParams
      I κ J)
    (tr : ComputeFeasibleStateInvariant.Truncation)
    (ctx : ℕ → ComputeMarketClearingMap.ClearingContext J ι)
    (s0 : DynamicComputeEquilibriumState.DynamicState I P)
    (hs0 : s0 ∈ ComputeFeasibleStateInvariant.FeasibleStates
      par tr) :
    (¬ ∀ (t : ℕ)
      (s : DynamicComputeEquilibriumState.DynamicState I P),
      s ∈ ComputeFeasibleStateInvariant.FeasibleStates par tr →
      s.constitution = s0.constitution →
      s.access = s0.access →
      0 < s.K ∧
        FiniteHorizonComputeEquilibriumExistence.DateConsistency
          par tr (ctx t) s) ∧
    (∀ c : ComputeMarketClearingMap.ClearingContext J ι,
      ¬ FiniteHorizonComputeEquilibriumExistence.DateConsistency
        par tr c {s0 with ℓ := fun _ => 0}) := by
  have hfeas0 : {s0 with K := 0} ∈
      ComputeFeasibleStateInvariant.FeasibleStates par tr := by
    unfold ComputeFeasibleStateInvariant.FeasibleStates
    exact ⟨hs0.1, le_refl 0, le_trans hs0.2.1 hs0.2.2.1,
      hs0.2.2.2.1, hs0.2.2.2.2.1, hs0.2.2.2.2.2.1,
      hs0.2.2.2.2.2.2.1, hs0.2.2.2.2.2.2.2.1,
      hs0.2.2.2.2.2.2.2.2⟩
  refine ⟨fun hcons => ?_, fun c hc => ?_⟩
  · have h0 := (hcons 0 {s0 with K := 0} hfeas0 rfl rfl).1
    exact (lt_irrefl (0 : ℝ)) h0
  · have hlab : c.labour = 0 := by
      rw [hc.labour_eq]
      simp
    linarith [hc.labour_pos]

#print axioms SuppliedConsistencyAudit.hcons_unsatisfiable

omit [DecidableEq I] [DecidableEq J] in
/-- **NEGATIVE: the principal theorem's hypothesis package is
contradictory.** There is no context path and no feasible
initial state at which Stage 1244's `hcons` holds. The
per-date lemma of Stage 1244 is untouched; the horizon theorem
as landed is vacuous, and the repair is domain restriction,
not a cleverer choice of context. -/
theorem finite_horizon_hypotheses_contradictory
    (par : DynamicComputeEquilibriumState.ComputeEquilibriumParams
      I κ J)
    (tr : ComputeFeasibleStateInvariant.Truncation) :
    ¬ ∃ (ctx : ℕ → ComputeMarketClearingMap.ClearingContext J ι)
      (s0 : DynamicComputeEquilibriumState.DynamicState I P),
      s0 ∈ ComputeFeasibleStateInvariant.FeasibleStates par tr ∧
      ∀ (t : ℕ)
        (s : DynamicComputeEquilibriumState.DynamicState I P),
        s ∈ ComputeFeasibleStateInvariant.FeasibleStates par tr →
        s.constitution = s0.constitution →
        s.access = s0.access →
        0 < s.K ∧
          FiniteHorizonComputeEquilibriumExistence.DateConsistency
            par tr (ctx t) s := by
  rintro ⟨ctx, s0, hs0, hcons⟩
  exact (hcons_unsatisfiable par tr ctx s0 hs0).1 hcons

#print axioms SuppliedConsistencyAudit.finite_horizon_hypotheses_contradictory

/-- **Firm compute spending is strictly decreasing in price.**
Expenditure at derived demand is the compute share of output
(Stage 1169 `demand_derived`) and optimal output is strictly
antitone in price, so spending inherits strict antitonicity on
positive prices. Firm elasticity `1 / (1 - γ) > 1` beats
household elasticity `1`; this sign is what degenerates Stage
1244's boundary conditions and what makes the crossing price
unique. -/
theorem spending_strictAntiOn (A α γ K L : ℝ) (hA : 0 < A)
    (hK : 0 < K) (hL : 0 < L) (hγ : 0 < γ) (hγ1 : γ < 1) :
    StrictAntiOn
      (fun p => p * FirmOptimalComputeDemand.Cstar A α γ K L p)
      (Set.Ioi 0) := by
  intro p hp q hq hpq
  dsimp only
  rw [FirmOptimalComputeDemand.demand_derived A α γ K L q hA hK
      hL hγ hγ1 (Set.mem_Ioi.mp hq),
    FirmOptimalComputeDemand.demand_derived A α γ K L p hA hK
      hL hγ hγ1 (Set.mem_Ioi.mp hp)]
  exact mul_lt_mul_of_pos_left
    (FirmOptimalComputeDemand.output_strictAntiOn_price A α γ K L
      hA hK hL hγ hγ1 hp hq hpq) hγ

#print axioms SuppliedConsistencyAudit.spending_strictAntiOn

omit [DecidableEq I] [DecidableEq J] in
/-- **NEGATIVE: the boundary signs force a degenerate price
box.** Stage 1244's `boundary_low` and `boundary_high`, with a
positive price floor and `pmin ≤ pmax`, imply `pmin = pmax` and
household compute spending pinned to firm spending at that
single price. Since the truncation is fixed across dates and
states, the landed theorem only ever applies at one price with
expenditure pinned at every date; the intermediate-value step
is not a wide-box argument. -/
theorem boundary_signs_degenerate
    (par : DynamicComputeEquilibriumState.ComputeEquilibriumParams
      I κ J)
    (V : DynamicComputeEquilibriumState.ParamsValid par)
    (tr : ComputeFeasibleStateInvariant.Truncation)
    (ctx : ComputeMarketClearingMap.ClearingContext J ι)
    (s : DynamicComputeEquilibriumState.DynamicState I P)
    (hK : 0 < s.K) (hpmin : 0 < tr.pmin) (hp : tr.pmin ≤ tr.pmax)
    (hc : FiniteHorizonComputeEquilibriumExistence.DateConsistency
      par tr ctx s) :
    tr.pmin = tr.pmax ∧
    par.θ * ctx.expenditure
      = tr.pmin * FirmOptimalComputeDemand.Cstar par.A par.α par.γ
          s.K ctx.labour tr.pmin := by
  have hpmax : 0 < tr.pmax := lt_of_lt_of_le hpmin hp
  have hlow : tr.pmin * FirmOptimalComputeDemand.Cstar par.A par.α
        par.γ s.K ctx.labour tr.pmin
      ≤ par.θ * ctx.expenditure := by
    have h := mul_le_mul_of_nonneg_left hc.boundary_low hpmin.le
    rwa [mul_comm tr.pmin (par.θ * ctx.expenditure / tr.pmin),
      div_mul_cancel₀ _ hpmin.ne'] at h
  have hhigh : par.θ * ctx.expenditure
      ≤ tr.pmax * FirmOptimalComputeDemand.Cstar par.A par.α par.γ
          s.K ctx.labour tr.pmax := by
    have h := mul_le_mul_of_nonneg_left hc.boundary_high hpmax.le
    rwa [mul_comm tr.pmax (par.θ * ctx.expenditure / tr.pmax),
      div_mul_cancel₀ _ hpmax.ne'] at h
  have heq : tr.pmin = tr.pmax := by
    refine le_antisymm hp (le_of_not_gt fun hlt => ?_)
    have hanti := spending_strictAntiOn par.A par.α par.γ s.K
      ctx.labour V.toValid.hA hK hc.labour_pos V.hγ V.hγ1
      (Set.mem_Ioi.mpr hpmin) (Set.mem_Ioi.mpr hpmax) hlt
    dsimp only at hanti
    linarith
  refine ⟨heq, le_antisymm ?_ hlow⟩
  rw [heq]
  exact hhigh

#print axioms SuppliedConsistencyAudit.boundary_signs_degenerate

/-- **Aggregate profit-maximal supply is exactly the supply
interval.** Necessity is Stage 1239
`supplyBR_characterisation`: below price every operator runs at
capacity, above price every operator is shut down. Sufficiency
is proportional fill in the tied group at a common fill rate.
Corollaries: below every unit cost aggregate supply is `{0}`,
above every unit cost it is `{∑ cap}` — Stage 1242
`boundary_price_not_clearing` legs as special cases. -/
theorem supply_aggregate_interval (q : ι → ℝ) (a : J → ι → ℝ)
    (cap : J → ℝ) (p : ℝ) (hcap : ∀ j, 0 ≤ cap j) :
    {t | ∃ x ∈ OperatorBestResponseCorrespondence.supplyBR
        q a cap p, ∑ j, x j = t}
      = supplyInterval
          (HeterogeneousComputeOperators.unitCostOp q a) cap p ∧
    (∀ p' : ℝ, (∀ j,
        p' < HeterogeneousComputeOperators.unitCostOp q a j) →
      {t | ∃ x ∈ OperatorBestResponseCorrespondence.supplyBR
          q a cap p', ∑ j, x j = t} = {0}) ∧
    (∀ p' : ℝ, (∀ j,
        HeterogeneousComputeOperators.unitCostOp q a j < p') →
      {t | ∃ x ∈ OperatorBestResponseCorrespondence.supplyBR
          q a cap p', ∑ j, x j = t} = {∑ j, cap j}) := by
  have key : ∀ p' : ℝ,
      {t | ∃ x ∈ OperatorBestResponseCorrespondence.supplyBR
          q a cap p', ∑ j, x j = t}
        = supplyInterval
            (HeterogeneousComputeOperators.unitCostOp q a) cap p' := by
    intro p'
    ext t
    constructor
    · rintro ⟨x, hx, rfl⟩
      have hchar := (OperatorBestResponseCorrespondence.supplyBR_characterisation q a cap p' x).mp hx
      refine ⟨?_, ?_⟩
      · have heq : ∑ j ∈ Finset.univ.filter
              (fun j =>
                HeterogeneousComputeOperators.unitCostOp q a j < p'),
              cap j
            = ∑ j ∈ Finset.univ.filter
              (fun j =>
                HeterogeneousComputeOperators.unitCostOp q a j < p'),
              x j :=
          Finset.sum_congr rfl fun j hj =>
            ((hchar.2 j).1 (Finset.mem_filter.mp hj).2).symm
        rw [heq]
        exact Finset.sum_le_sum_of_subset_of_nonneg
          (Finset.filter_subset _ _)
          fun j _ _ => (hchar.1 j).1
      · have hsplit := Finset.sum_filter_add_sum_filter_not
          Finset.univ
          (fun j =>
            HeterogeneousComputeOperators.unitCostOp q a j ≤ p') x
        have hzero : ∑ j ∈ Finset.univ.filter
              (fun j => ¬
                HeterogeneousComputeOperators.unitCostOp q a j ≤ p'),
              x j = 0 :=
          Finset.sum_eq_zero fun j hj => (hchar.2 j).2
            (lt_of_not_ge (Finset.mem_filter.mp hj).2)
        have hle : ∑ j ∈ Finset.univ.filter
              (fun j =>
                HeterogeneousComputeOperators.unitCostOp q a j ≤ p'),
              x j
            ≤ ∑ j ∈ Finset.univ.filter
              (fun j =>
                HeterogeneousComputeOperators.unitCostOp q a j ≤ p'),
              cap j :=
          Finset.sum_le_sum fun j _ => (hchar.1 j).2
        linarith
    · intro ht
      obtain ⟨hlo, hhi⟩ := ht
      set lo := ∑ j ∈ Finset.univ.filter
        (fun j => HeterogeneousComputeOperators.unitCostOp q a j < p'),
        cap j with hlo_def
      set hi := ∑ j ∈ Finset.univ.filter
        (fun j => HeterogeneousComputeOperators.unitCostOp q a j ≤ p'),
        cap j with hhi_def
      set T := ∑ j ∈ Finset.univ.filter
        (fun j => HeterogeneousComputeOperators.unitCostOp q a j = p'),
        cap j with hT_def
      have hhi_eq : hi = lo + T := by
        have hpoint : ∀ j : J,
            (if HeterogeneousComputeOperators.unitCostOp q a j ≤ p'
                then cap j else 0)
              = (if HeterogeneousComputeOperators.unitCostOp q a j
                    < p' then cap j else 0)
                + (if HeterogeneousComputeOperators.unitCostOp q a j
                    = p' then cap j else 0) := by
          intro j
          by_cases h1 :
              HeterogeneousComputeOperators.unitCostOp q a j < p'
          · rw [ite_eq_left h1.le, ite_eq_left h1, ite_eq_right (ne_of_lt h1)]
            simp
          · by_cases h2 :
                HeterogeneousComputeOperators.unitCostOp q a j = p'
            · rw [ite_eq_left h2.le, ite_eq_right h1, ite_eq_left h2]
              simp
            · have h3 : ¬ HeterogeneousComputeOperators.unitCostOp
                  q a j ≤ p' :=
                fun h => h1 (lt_of_le_of_ne h h2)
              rw [ite_eq_right h3, ite_eq_right h1, ite_eq_right h2]
              simp
        calc hi = ∑ j, (if HeterogeneousComputeOperators.unitCostOp
                q a j ≤ p' then cap j else 0) := by
              rw [hhi_def, Finset.sum_filter]
          _ = ∑ j, ((if HeterogeneousComputeOperators.unitCostOp
                  q a j < p' then cap j else 0)
                + (if HeterogeneousComputeOperators.unitCostOp q a j
                    = p' then cap j else 0)) :=
              Finset.sum_congr rfl fun j _ => hpoint j
          _ = lo + T := by
              rw [Finset.sum_add_distrib, hlo_def, hT_def,
                Finset.sum_filter, Finset.sum_filter]
      have hT : 0 ≤ T :=
        Finset.sum_nonneg fun j _ => hcap j
      set r : ℝ := if T = 0 then 0 else (t - lo) / T with hr_def
      have hr0 : 0 ≤ r := by
        rw [hr_def]
        split_ifs with hT0
        · exact le_refl 0
        · exact div_nonneg (by linarith) hT
      have hr1 : r ≤ 1 := by
        rw [hr_def]
        split_ifs with hT0
        · norm_num
        · rw [div_le_one (lt_of_le_of_ne hT (Ne.symm hT0))]
          linarith
      have hrT : r * T = t - lo := by
        rw [hr_def]
        split_ifs with hT0
        · have htlo : t = lo := by linarith
          simp [htlo]
        · exact div_mul_cancel₀ (t - lo) hT0
      refine ⟨fun j =>
        if HeterogeneousComputeOperators.unitCostOp q a j < p'
          then cap j
          else if HeterogeneousComputeOperators.unitCostOp q a j = p'
            then r * cap j else 0, ?_, ?_⟩
      · refine (OperatorBestResponseCorrespondence.supplyBR_characterisation q a cap p' _).mpr
          ⟨fun j => ?_, fun j => ⟨fun hlt => ?_, fun hgt => ?_⟩⟩
        · by_cases h1 :
              HeterogeneousComputeOperators.unitCostOp q a j < p'
          · rw [ite_eq_left h1]
            exact ⟨hcap j, le_refl _⟩
          · by_cases h2 :
                HeterogeneousComputeOperators.unitCostOp q a j = p'
            · rw [ite_eq_right h1, ite_eq_left h2]
              refine ⟨mul_nonneg hr0 (hcap j), ?_⟩
              calc r * cap j ≤ 1 * cap j :=
                    mul_le_mul_of_nonneg_right hr1 (hcap j)
                _ = cap j := one_mul _
            · rw [ite_eq_right h1, ite_eq_right h2]
              exact ⟨le_refl 0, hcap j⟩
        · rw [ite_eq_left hlt]
        · rw [ite_eq_right (not_lt.mpr hgt.le), ite_eq_right (ne_of_gt hgt)]
      · have hpoint : ∀ j : J,
            (if HeterogeneousComputeOperators.unitCostOp q a j < p'
                then cap j
                else if HeterogeneousComputeOperators.unitCostOp
                    q a j = p' then r * cap j else 0)
              = (if HeterogeneousComputeOperators.unitCostOp q a j
                    < p' then cap j else 0)
                + (if HeterogeneousComputeOperators.unitCostOp q a j
                    = p' then r * cap j else 0) := by
          intro j
          by_cases h1 :
              HeterogeneousComputeOperators.unitCostOp q a j < p'
          · rw [ite_eq_left h1, ite_eq_left h1, ite_eq_right (ne_of_lt h1)]
            simp
          · by_cases h2 :
                HeterogeneousComputeOperators.unitCostOp q a j = p'
            · rw [ite_eq_right h1, ite_eq_left h2, ite_eq_right h1]
              simp
            · rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right h1]
              simp
        calc ∑ j, (if HeterogeneousComputeOperators.unitCostOp
                q a j < p' then cap j
                else if HeterogeneousComputeOperators.unitCostOp
                    q a j = p' then r * cap j else 0)
            = ∑ j, ((if HeterogeneousComputeOperators.unitCostOp
                  q a j < p' then cap j else 0)
                + (if HeterogeneousComputeOperators.unitCostOp q a j
                    = p' then r * cap j else 0)) :=
              Finset.sum_congr rfl fun j _ => hpoint j
          _ = lo + r * T := by
              have hmul : r * T = ∑ j,
                  (if HeterogeneousComputeOperators.unitCostOp q a j
                      = p' then r * cap j else 0) := by
                rw [hT_def, Finset.mul_sum, Finset.sum_filter]
              rw [Finset.sum_add_distrib, hlo_def,
                Finset.sum_filter, hmul]
          _ = t := by linarith
  refine ⟨key p, fun p' hbelow => ?_, fun p' habove => ?_⟩
  · rw [key p']
    have h1 : Finset.univ.filter
        (fun j => HeterogeneousComputeOperators.unitCostOp q a j
          < p') = ∅ :=
      Finset.filter_false_of_mem fun j _ =>
        not_lt.mpr (hbelow j).le
    have h2 : Finset.univ.filter
        (fun j => HeterogeneousComputeOperators.unitCostOp q a j
          ≤ p') = ∅ :=
      Finset.filter_false_of_mem fun j _ =>
        not_le.mpr (hbelow j)
    unfold supplyInterval
    rw [h1, h2]
    simp
  · rw [key p']
    have h1 : Finset.univ.filter
        (fun j => HeterogeneousComputeOperators.unitCostOp q a j
          < p') = Finset.univ :=
      Finset.filter_true_of_mem fun j _ => habove j
    have h2 : Finset.univ.filter
        (fun j => HeterogeneousComputeOperators.unitCostOp q a j
          ≤ p') = Finset.univ :=
      Finset.filter_true_of_mem fun j _ => (habove j).le
    unfold supplyInterval
    rw [h1, h2]
    simp

#print axioms SuppliedConsistencyAudit.supply_aggregate_interval

omit [DecidableEq I] in
/-- **Attainability is exactly interval membership.** The
attainable supply leg of Stage 1244 at price `p` — a supply
best response aggregating to firm demand — holds iff firm
demand lies in the supply interval. Under identical operator
technology at the slack price `unitCost par.q par.a`, every
operator is tied, the interval is `[0, ∑ cap]`, and the leg
reduces to capacity adequacy: firm demand does not exceed total
capacity. That adequacy is false at zero compute capital and
becomes an invariant-domain condition in Stage 1254, not a
derivation. -/
theorem attainability_characterised
    (par : DynamicComputeEquilibriumState.ComputeEquilibriumParams
      I κ J)
    (V : DynamicComputeEquilibriumState.ParamsValid par)
    (ctx : ComputeMarketClearingMap.ClearingContext J ι)
    (s : DynamicComputeEquilibriumState.DynamicState I P)
    (hK : 0 < s.K) (hcap : ∀ j, 0 ≤ ctx.cap j) :
    (∀ p : ℝ,
      (∃ x ∈ OperatorBestResponseCorrespondence.supplyBR
          ctx.inputPrice ctx.req ctx.cap p,
        ∑ j, x j = FirmOptimalComputeDemand.Cstar par.A par.α
          par.γ s.K ctx.labour p)
        ↔ FirmOptimalComputeDemand.Cstar par.A par.α par.γ s.K
            ctx.labour p
          ∈ supplyInterval
              (HeterogeneousComputeOperators.unitCostOp
                ctx.inputPrice ctx.req) ctx.cap p) ∧
    (∀ cap : J → ℝ, (∀ j, 0 ≤ cap j) →
      0 < ctx.labour →
      0 < JointComputeFactorChoice.unitCost par.q par.a →
      ((∃ x ∈ OperatorBestResponseCorrespondence.supplyBR
          par.q (fun _ => par.a) cap
          (JointComputeFactorChoice.unitCost par.q par.a),
        ∑ j, x j = FirmOptimalComputeDemand.Cstar par.A par.α
          par.γ s.K ctx.labour
          (JointComputeFactorChoice.unitCost par.q par.a))
        ↔ FirmOptimalComputeDemand.Cstar par.A par.α par.γ s.K
            ctx.labour
            (JointComputeFactorChoice.unitCost par.q par.a)
          ≤ ∑ j, cap j)) := by
  refine ⟨fun p => ?_, fun cap hcap' hL huc => ?_⟩
  · have h := (supply_aggregate_interval ctx.inputPrice ctx.req
      ctx.cap p hcap).1
    constructor
    · intro hex
      rw [← h]
      exact hex
    · intro hmem
      rw [← h] at hmem
      exact hmem
  · have h := (supply_aggregate_interval par.q (fun _ => par.a)
      cap (JointComputeFactorChoice.unitCost par.q par.a)
      hcap').1
    have hCpos : 0 < FirmOptimalComputeDemand.Cstar par.A par.α
        par.γ s.K ctx.labour
        (JointComputeFactorChoice.unitCost par.q par.a) :=
      FirmOptimalComputeDemand.cstar_pos par.A par.α par.γ s.K
        ctx.labour _ V.toValid.hA hK hL V.hγ huc
    have hinterval : supplyInterval
          (HeterogeneousComputeOperators.unitCostOp par.q
            (fun _ => par.a)) cap
          (JointComputeFactorChoice.unitCost par.q par.a)
        = Set.Icc 0 (∑ j, cap j) := by
      have h1 : Finset.univ.filter
          (fun j : J => HeterogeneousComputeOperators.unitCostOp par.q
              (fun _ => par.a) j
            < JointComputeFactorChoice.unitCost par.q par.a) = ∅ :=
        Finset.filter_false_of_mem fun j _ => lt_irrefl _
      have h2 : Finset.univ.filter
          (fun j : J => HeterogeneousComputeOperators.unitCostOp par.q
              (fun _ => par.a) j
            ≤ JointComputeFactorChoice.unitCost par.q par.a)
          = Finset.univ :=
        Finset.filter_true_of_mem fun j _ => le_refl _
      unfold supplyInterval
      rw [h1, h2]
      simp
    constructor
    · intro hex
      have hmem : FirmOptimalComputeDemand.Cstar par.A par.α par.γ
            s.K ctx.labour
            (JointComputeFactorChoice.unitCost par.q par.a)
          ∈ supplyInterval
            (HeterogeneousComputeOperators.unitCostOp par.q
              (fun _ => par.a)) cap
            (JointComputeFactorChoice.unitCost par.q par.a) := by
        rw [← h]
        exact hex
      rw [hinterval] at hmem
      exact hmem.2
    · intro hle
      have hmem : FirmOptimalComputeDemand.Cstar par.A par.α par.γ
            s.K ctx.labour
            (JointComputeFactorChoice.unitCost par.q par.a)
          ∈ supplyInterval
            (HeterogeneousComputeOperators.unitCostOp par.q
              (fun _ => par.a)) cap
            (JointComputeFactorChoice.unitCost par.q par.a) := by
        rw [hinterval]
        exact ⟨hCpos.le, hle⟩
      rw [← h] at hmem
      exact hmem

#print axioms SuppliedConsistencyAudit.attainability_characterised

/-- **The crossing price exists and is unique.** For positive
household compute spending `θe`, firm spending `p * Cstar p`
diverges as price falls to zero and vanishes as price grows, is
continuous on every positive price box, and is strictly
antitone; so exactly one positive price equates household and
firm compute spending. Existence is not the problem — Stage
1244's boundary signs were. Whether supply can meet demand at
the crossing price is the next theorem's boundary. -/
theorem crossing_price_unique (A α γ K L θe : ℝ) (hA : 0 < A)
    (hK : 0 < K) (hL : 0 < L) (hγ : 0 < γ) (hγ1 : γ < 1)
    (hθe : 0 < θe) :
    ∃! p : ℝ, 0 < p ∧
      θe = p * FirmOptimalComputeDemand.Cstar A α γ K L p := by
  have hform : ∀ p : ℝ, 0 < p →
      p * FirmOptimalComputeDemand.Cstar A α γ K L p
        = γ * (FirmOptimalComputeDemand.base A α γ K L
            * FirmOptimalComputeDemand.Cstar A α γ K L p ^ γ) := by
    intro p hp
    rw [FirmOptimalComputeDemand.demand_derived A α γ K L p hA hK
      hL hγ hγ1 hp]
    congr 1
  have hlow : Tendsto
      (fun p => p * FirmOptimalComputeDemand.Cstar A α γ K L p)
      (𝓝[>] 0) atTop := by
    have h1 := (tendsto_rpow_atTop hγ).comp
      (FirmOptimalComputeDemand.demand_unbounded_low_price
        A α γ K L hA hK hL hγ hγ1)
    have h2 := h1.const_mul_atTop
      (mul_pos hγ
        (FirmOptimalComputeDemand.base_pos A α γ K L hA hK hL))
    have h3 : Tendsto
        (fun p => γ * (FirmOptimalComputeDemand.base A α γ K L
            * FirmOptimalComputeDemand.Cstar A α γ K L p ^ γ))
        (𝓝[>] 0) atTop :=
      h2.congr fun p => by dsimp only [Function.comp_apply]; ring
    refine h3.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with p hp
    exact (hform p (Set.mem_Ioi.mp hp)).symm
  have hhigh : Tendsto
      (fun p => p * FirmOptimalComputeDemand.Cstar A α γ K L p)
      atTop (𝓝 0) := by
    have h := (FirmOptimalComputeDemand.demand_vanishes_high_price
      A α γ K L hA hK hL hγ hγ1).2.const_mul γ
    rw [mul_zero] at h
    refine h.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with p hp
    exact (FirmOptimalComputeDemand.demand_derived A α γ K L p
      hA hK hL hγ hγ1 hp).symm
  obtain ⟨a, ha_gt, ha_mem⟩ :=
    ((tendsto_atTop.mp hlow (θe + 1)).and
      self_mem_nhdsWithin).exists
  have ha_pos : 0 < a := Set.mem_Ioi.mp ha_mem
  obtain ⟨b, hb_lt, hb_gt⟩ :=
    ((hhigh.eventually (gt_mem_nhds hθe)).and
      (eventually_gt_atTop a)).exists
  have hcont : ContinuousOn
      (fun p => p * FirmOptimalComputeDemand.Cstar A α γ K L p)
      (Set.Icc a b) :=
    continuousOn_id.mul
      (OperatorBestResponseCorrespondence.firmDemandBR_singleton_continuous A α γ K L 0 0 a b hA hK
        hL hγ hγ1 ha_pos).2.1
  obtain ⟨p, hpbox, hp_eq⟩ := intermediate_value_Icc' hb_gt.le
    hcont ⟨hb_lt.le, by linarith⟩
  have hp_pos : 0 < p := lt_of_lt_of_le ha_pos hpbox.1
  refine ⟨p, ⟨hp_pos, hp_eq.symm⟩, fun q hq => ?_⟩
  by_contra hne
  have hanti := spending_strictAntiOn A α γ K L hA hK hL hγ hγ1
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have h := hanti (Set.mem_Ioi.mpr hq.1)
      (Set.mem_Ioi.mpr hp_pos) hlt
    dsimp only at h
    linarith [hq.2, hp_eq]
  · have h := hanti (Set.mem_Ioi.mpr hp_pos)
      (Set.mem_Ioi.mpr hq.1) hgt
    dsimp only at h
    linarith [hq.2, hp_eq]

#print axioms SuppliedConsistencyAudit.crossing_price_unique

omit [DecidableEq I] in
/-- **NEGATIVE: the crossing-price route is priced.** At a
crossing price different from unit cost, identical-technology
supply attainability forces the price above unit cost and total
capacity exactly equal to firm demand, with household spending
then equal to price times total capacity. Below unit cost
aggregate supply is zero while firm demand is positive, so
exact clearing fails; above unit cost it holds only at exact
full capacity. The slack regime `p = unitCost`, where the whole
interval `[0, ∑ cap]` is attainable, is the only robust exact
clearing regime at predetermined capacity. -/
theorem crossing_price_supply_boundary
    (par : DynamicComputeEquilibriumState.ComputeEquilibriumParams
      I κ J)
    (V : DynamicComputeEquilibriumState.ParamsValid par)
    (s : DynamicComputeEquilibriumState.DynamicState I P)
    (cap : J → ℝ)
    (L θe pstar : ℝ) (hK : 0 < s.K) (hL : 0 < L)
    (hpstar : 0 < pstar)
    (hne : pstar ≠ JointComputeFactorChoice.unitCost par.q par.a)
    (hcross : θe = pstar * FirmOptimalComputeDemand.Cstar par.A
      par.α par.γ s.K L pstar)
    (hatt : ∃ x ∈ OperatorBestResponseCorrespondence.supplyBR
        par.q (fun _ => par.a) cap pstar,
      ∑ j, x j = FirmOptimalComputeDemand.Cstar par.A par.α par.γ
        s.K L pstar) :
    JointComputeFactorChoice.unitCost par.q par.a < pstar ∧
    (∑ j, cap j) = FirmOptimalComputeDemand.Cstar par.A par.α
      par.γ s.K L pstar ∧
    θe = pstar * ∑ j, cap j := by
  obtain ⟨x, hx, hxsum⟩ := hatt
  have hchar := (OperatorBestResponseCorrespondence.supplyBR_characterisation par.q (fun _ => par.a) cap pstar
    x).mp hx
  have hCpos : 0 < FirmOptimalComputeDemand.Cstar par.A par.α
      par.γ s.K L pstar :=
    FirmOptimalComputeDemand.cstar_pos par.A par.α par.γ s.K L
      pstar V.toValid.hA hK hL V.hγ hpstar
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exfalso
    have hx0 : ∀ j, x j = 0 := fun j => (hchar.2 j).2 hlt
    have hsum0 : ∑ j, x j = 0 :=
      Finset.sum_eq_zero fun j _ => hx0 j
    linarith
  · have hxcap : ∀ j, x j = cap j := fun j => (hchar.2 j).1 hgt
    have hsumcap : ∑ j, x j = ∑ j, cap j :=
      Finset.sum_congr rfl fun j _ => hxcap j
    have hcap_eq : (∑ j, cap j)
        = FirmOptimalComputeDemand.Cstar par.A par.α par.γ s.K L
          pstar := by linarith
    refine ⟨hgt, hcap_eq, by rw [hcross, hcap_eq]⟩

#print axioms SuppliedConsistencyAudit.crossing_price_supply_boundary

omit [DecidableEq I] [Fintype J] [DecidableEq J] in
/-- **NEGATIVE bundle: an invariant domain is necessary.**
Zero compute capital is feasible, while capacity adequacy at
the slack price fails there whenever goods capital, labour and
unit cost are positive. All-idle hours give aggregate labour
exactly zero, in Stage 1179 `fixed_labour_overstates` form, so
labour positivity cannot be derived without interiority. And
`θ < γ` makes the required portfolio allocation
`(1 - γ / θ) * Y` negative at positive output, so the goods
identity cannot be absorbed by the portfolio margin in that
regime. Consistency is derivable, if at all, on a named
invariant domain — never on the whole feasible set. -/
theorem consistency_domain_necessary
    (par : DynamicComputeEquilibriumState.ComputeEquilibriumParams
      I κ J)
    (V : DynamicComputeEquilibriumState.ParamsValid par)
    (tr : ComputeFeasibleStateInvariant.Truncation)
    (s0 : DynamicComputeEquilibriumState.DynamicState I P)
    (hs0 : s0 ∈ ComputeFeasibleStateInvariant.FeasibleStates
      par tr) :
    ({s0 with Kc := 0} ∈
      ComputeFeasibleStateInvariant.FeasibleStates par tr) ∧
    (∀ L : ℝ, 0 < s0.K → 0 < L →
      0 < JointComputeFactorChoice.unitCost par.q par.a →
      ¬ FirmOptimalComputeDemand.Cstar par.A par.α par.γ s0.K L
          (JointComputeFactorChoice.unitCost par.q par.a)
        ≤ ({s0 with Kc := 0}).Kc) ∧
    (TransitionDividendLabour.labourAgg par.μ (fun _ => 1)
      (fun _ _ => 1) (fun _ => 1) 0 = 0) ∧
    (∀ θ γ Y : ℝ, 0 < θ → θ < γ → 0 < Y →
      (1 - γ / θ) * Y < 0) := by
  refine ⟨by
      unfold ComputeFeasibleStateInvariant.FeasibleStates
      exact ⟨hs0.1, hs0.2.1, hs0.2.2.1, le_refl 0,
        le_trans hs0.2.2.2.1 hs0.2.2.2.2.1, hs0.2.2.2.2.2.1,
        hs0.2.2.2.2.2.2.1, hs0.2.2.2.2.2.2.2.1,
        hs0.2.2.2.2.2.2.2.2⟩, fun L hK hL huc hle => ?_,
    ?_, fun θ γ Y hθ hθγ hY => ?_⟩
  · have hCpos : 0 < FirmOptimalComputeDemand.Cstar par.A par.α
        par.γ s0.K L
        (JointComputeFactorChoice.unitCost par.q par.a) :=
      FirmOptimalComputeDemand.cstar_pos par.A par.α par.γ s0.K L
        _ V.toValid.hA hK hL V.hγ huc
    change FirmOptimalComputeDemand.Cstar par.A par.α par.γ s0.K L
        (JointComputeFactorChoice.unitCost par.q par.a) ≤ 0 at hle
    linarith
  · exact (TransitionDividendLabour.fixed_labour_overstates
      (μ := par.μ) (φ := fun _ => 1) (w := fun _ => 1)
      (m := fun _ _ => 1) (A := par.A) (α := par.α) (γ := par.γ)
      (K := 1) (C := 1) (fun _ => one_pos) (fun _ => one_pos)
      V.toValid.hA one_pos one_pos V.hαγ 0
      (fun _ => by norm_num)).2.1
  · have h1 : (1 : ℝ) < γ / θ := (one_lt_div hθ).mpr hθγ
    exact mul_neg_of_neg_of_pos (by linarith) hY

#print axioms SuppliedConsistencyAudit.consistency_domain_necessary


/-- **Crossing witness.** Concrete numbers satisfy every
hypothesis. The headline gives a unique positive crossing price. -/
theorem crossing_price_unique_witness :
    ∃! p : ℝ, 0 < p ∧
      (1 : ℝ) = p * FirmOptimalComputeDemand.Cstar 8 (1 / 4)
        (1 / 4) 1 (1 / 4) p :=
  crossing_price_unique 8 (1 / 4) (1 / 4) 1 (1 / 4) 1
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)

#print axioms SuppliedConsistencyAudit.crossing_price_unique_witness

/-- **Attainability witness.** The concrete witness economy and
context satisfy every hypothesis. The headline characterisation
holds there. -/
theorem attainability_characterised_witness :
    ∃ (par : DynamicComputeEquilibriumState.ComputeEquilibriumParams
        (Fin 1) (Fin 1) (Fin 1))
      (_V : DynamicComputeEquilibriumState.ParamsValid par)
      (ctx : ComputeMarketClearingMap.ClearingContext (Fin 1) (Fin 1))
      (s : DynamicComputeEquilibriumState.DynamicState (Fin 1) Unit),
      0 < s.K ∧ (∀ j, 0 ≤ ctx.cap j) ∧
      (∀ p : ℝ,
        (∃ x ∈ OperatorBestResponseCorrespondence.supplyBR
            ctx.inputPrice ctx.req ctx.cap p,
          ∑ j, x j = FirmOptimalComputeDemand.Cstar par.A par.α
            par.γ s.K ctx.labour p)
          ↔ FirmOptimalComputeDemand.Cstar par.A par.α par.γ s.K
              ctx.labour p
            ∈ supplyInterval
                (HeterogeneousComputeOperators.unitCostOp
                  ctx.inputPrice ctx.req) ctx.cap p) := by
  refine ⟨DynamicComputeEquilibriumState.witnessParamsFin1,
    DynamicComputeEquilibriumState.witnessParamsFin1_valid,
    ⟨fun _ => 1, fun _ => 1, fun _ _ => 1, fun _ => 1, fun _ => 1,
      1 / 4, 0, 0, 0, 0, 0, 0, 0⟩,
    DynamicComputeEquilibriumState.witnessStateFin1,
    by norm_num [DynamicComputeEquilibriumState.witnessStateFin1],
    fun _ => by norm_num, ?_⟩
  exact (attainability_characterised
    DynamicComputeEquilibriumState.witnessParamsFin1
    DynamicComputeEquilibriumState.witnessParamsFin1_valid
    ⟨fun _ => 1, fun _ => 1, fun _ _ => 1, fun _ => 1, fun _ => 1,
      1 / 4, 0, 0, 0, 0, 0, 0, 0⟩
    DynamicComputeEquilibriumState.witnessStateFin1
    (by norm_num [DynamicComputeEquilibriumState.witnessStateFin1])
    (fun _ => by norm_num)).1

#print axioms SuppliedConsistencyAudit.attainability_characterised_witness

/-- **NEGATIVE: `hs0` cannot be dropped.** Parameter validity
holds at the witness economy. The state has goods capital `-1`.
It is not feasible. Zeroing compute capital does not repair it.
The first leg of `consistency_domain_necessary` therefore needs
feasibility of the initial state. -/
theorem consistency_domain_hs0_necessary :
    ∃ (par : DynamicComputeEquilibriumState.ComputeEquilibriumParams
        (Fin 1) (Fin 1) (Fin 1))
      (_V : DynamicComputeEquilibriumState.ParamsValid par)
      (tr : ComputeFeasibleStateInvariant.Truncation)
      (s0 : DynamicComputeEquilibriumState.DynamicState (Fin 1) Unit),
      s0.K = -1 ∧
      s0 ∉ ComputeFeasibleStateInvariant.FeasibleStates par tr ∧
      ({s0 with Kc := 0} ∉
        ComputeFeasibleStateInvariant.FeasibleStates par tr) := by
  refine ⟨DynamicComputeEquilibriumState.witnessParamsFin1,
    DynamicComputeEquilibriumState.witnessParamsFin1_valid,
    ⟨8, 4, 1 / 2, 2⟩,
    {DynamicComputeEquilibriumState.witnessStateFin1 with K := -1},
    rfl, fun h => absurd h.2.1 (by norm_num),
    fun h => absurd h.2.1 (by norm_num)⟩

#print axioms SuppliedConsistencyAudit.consistency_domain_hs0_necessary

end SuppliedConsistencyAudit
