/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Shehzad Ahmed
-/
import PartialDepreciationHouseholdSaving

/-!
# Transition saving rule bridge (Stage 1629)

Roadmap Joint Endogenous Equilibrium 1617--1666, Milestone 42,
Stage 1629: `TransitionSavingRule1117Bridge`. Integrated stage; not
integrated into the formal library. Classified
BRIDGE by the overlap audit: the nonconstant transition saving rule
already exists (Stage 1117), its log-policy engine already exists
(Stage 1116), feeding that rule into household budgets and aggregate
capital clearing already exists under full depreciation with fixed
labour (Stages 1129--1130), and the partial-depreciation,
compute-augmented reading already exists (Stage 1177). This file
redefines no saving rule, policy path or household object. It only
reads those existing results at shared parameters `A`, `α`, `β`,
`δ`, `K0` in one supplied_bundle_projection: the Stage 1117 owner rule and its moving
share, the Stage 1177 partial-depreciation policy and its moving
share, and the Stage 1130 many-household equilibrium in which every
household is optimal and capital, goods and incomes clear. The
genuinely new joins -- aggregate saving derived from heterogeneous
rules along the transition, and returns derived from clearing
prices at the joint tuple -- are Stages 1631 and 1641/1643/1646,
not this bridge.

**Results.** `transition_saving_rule_budget_and_aggregate_supplied_bundle`
composes, inside its proof, `OwnerSavingPath.owner_plan_optimal_at_generated_returns` and
`OwnerSavingPath.saving_share` (Stage 1117),
`PartialDepreciationHouseholdSaving.policy_optimal_partial` and
`PartialDepreciationHouseholdSaving.saving_share_partial`
(Stage 1177), and `JointHouseholdSaving.equilibrium`
(Stage 1130). Stage 1116 `OwnerTransition.policy_optimal` is the
optimality engine inside both Stage 1117 and Stage 1177, and
Stage 1129 `WorkerCapital.worker_optimal` is the household
optimality engine inside Stage 1130; neither is re-applied or
restated here. No identification is supplied or claimed between
the Stage 1117 owner path `Ko`, the Stage 1177 policy wealth path
and the Stage 1130 capital path `Kp`: they are three readings of
the same log saving rule at shared parameters, and proving they
coincide at one joint tuple with derived returns is later work.

**Built on.** Stage 1117 (`OwnerSavingPath.Ko`, `Rk`, `Yk`,
`owner_plan_optimal_at_generated_returns`, `saving_share`, `constant_share_negative`),
Stage 1177 (`PartialDepreciationHouseholdSaving.grossReturn`,
`policyWealth`, `policyCons`, `saveShare`,
`policy_optimal_partial`, `saving_share_partial`,
`policy_not_constant`), Stage 1130 (`JointHouseholdSaving.Households`,
`Kp`, `Yp`, `kap`, `con`, `inc`, `equilibrium`), and through them
Stage 1116 (`OwnerTransition.Plan`, `policy_optimal`) and
Stage 1129 (`WorkerCapital.worker_optimal`).

**Supplied vs derived.**

| Object | Status in this stage |
| --- | --- |
| Technology and patience `A`, `α`, `γ`, `β`, depreciation `δ`, initial capital `K0`, initial policy wealth `a0` | Supplied, in the base ranges; `α + γ < 1` for the Stage 1177 reading |
| Stage 1117 hypothesis package `H` (masses, supplied incomes `m`, tastes, wage-only type) | Supplied; feeding Stage 1628 dividend income into `m` at the joint tuple is Stage 1636, not done here |
| Labour and compute paths `Lpath`, `Cpath` for Stage 1177, and positivity of its policy wealth path | Supplied paths, not chosen hours; chosen-hours consistency is Stages 1628/1632/1636 |
| Many-household data `hh` (labour endowments summing to one, initial capital summing to `K0`) | Supplied; hours are endowments here, as in Stage 1130 |
| Feasible plans `P`, `Pp` and convergence of both discounted utilities in each reading | Supplied hypotheses of Stages 1117 and 1177 |
| Owner optimality along the generated return path `Rk`, and the moving share `α * β - (1 - β) * (1 - δ) * K / Y` | Derived (Stage 1117 `owner_plan_optimal_at_generated_returns`, `saving_share`) |
| Partial-depreciation policy optimality at the dated gross returns, and net investment as the same moving share of compute-augmented output plus surviving capital | Derived (Stage 1177 `policy_optimal_partial`, `saving_share_partial`) |
| Marginal-product rent, capital clearing, goods clearing, income exhaustion, every household optimal among no-borrowing plans | Derived (Stage 1130 `equilibrium`) |
| Coincidence of `Ko`, policy wealth and `Kp` at one tuple; aggregate share from heterogeneous patience; returns from clearing prices; derived `κ` | Not claimed; Stages 1630, 1631, 1635, 1641, 1643, 1646 |

**NEGATIVE.** `constant_share_fails_at_second_state_NEGATIVE`: one
constant saving share cannot satisfy the Stage 1177 saving rule at
two states with different capital-output ratios, by
`PartialDepreciationHouseholdSaving.policy_not_constant` (Stage 1117
`constant_share_negative` read against compute-augmented output).
Off the stationary state the transition share genuinely moves; the
constant share of the earlier transition is not the households'
choice when `δ < 1`.

**Non-vacuity.** `witness_concrete` inhabits the Stage 1117
hypothesis package on `Fin 1` (unit mass, zero supplied income, unit
taste, `A = 1`, `α = 1 / 2`) and a Stage 1130 household population
on `Fin 1` with unit labour and unit initial capital, at which
capital and goods clear. The feasible plans, utility convergence
and Stage 1177 labour/compute paths remain supplied hypotheses and
are not witnessed here.

**Status: PARTIAL (BRIDGE).** The shared-parameter reading of the
Stage 1117 rule, its Stage 1177 partial-depreciation form and the
Stage 1130 many-household aggregate is proved as stated from the
named base theorems. This is not a derivation of aggregate saving
from heterogeneous household rules, not chosen hours, and not the
joint fixed point: incomes, labour paths, returns and the
coincidence of the three capital paths remain supplied or
later-stage objects exactly as tabled above.
-/

namespace TransitionSavingRule1117Bridge

open scoped BigOperators

/-- **Headline (BRIDGE).** At shared parameters, the Stage 1117
owners' saving is optimal along the return path the economy
generates and implies the moving share
`α * β - (1 - β) * (1 - δ) * K / Y`; the Stage 1177
partial-depreciation policy is optimal at its dated gross returns
and its net investment is the same moving share of
compute-augmented output plus surviving capital; and the Stage 1130
many-household economy at the same `A`, `α`, `β`, `K0` has
marginal-product rent, clearing capital and goods, exhausting
incomes and every household optimal. No coincidence of the three
capital paths at one tuple is claimed. -/
theorem transition_saving_rule_budget_and_aggregate_supplied_bundle
    {I ι : Type*} [Fintype I] [Fintype ι] {μ m φ : I → ℝ}
    {A α γ β δ K0 a0 : ℝ} {i0 : I}
    (H : LabourCorners.Hyp μ m φ A α i0)
    (hγ : 0 < γ) (hαγ : α + γ < 1) (hβ : 0 < β) (hβ1 : β < 1)
    (hδ1 : δ ≤ 1) (hK0 : 0 < K0) (ha0 : 0 < a0)
    (Lpath Cpath : ℕ → ℝ) (hL : ∀ t, 0 < Lpath t)
    (hC : ∀ t, 0 < Cpath t)
    (hKpol : ∀ t, 0 < PartialDepreciationHouseholdSaving.policyWealth
      A α γ β δ a0 Lpath Cpath t)
    (hh : JointHouseholdSaving.Households ι K0)
    {W c : ℕ → ℝ}
    (P : OwnerTransition.Plan (OwnerSavingPath.Rk μ m φ A α β δ K0)
      (OwnerSavingPath.Rk μ m φ A α β δ K0 0 * K0) W c)
    {U U' : ℝ}
    (hU : Filter.Tendsto (fun n => ∑ t ∈ Finset.range n, β ^ t
        * Real.log (OwnerSavingPath.Rk μ m φ A α β δ K0 t
          * OwnerSavingPath.Ko μ m φ A α β δ K0 t
          - OwnerSavingPath.Ko μ m φ A α β δ K0 (t + 1)))
      Filter.atTop (nhds U))
    (hU' : Filter.Tendsto (fun n => ∑ t ∈ Finset.range n, β ^ t
        * Real.log (c t)) Filter.atTop (nhds U'))
    {Wp cp : ℕ → ℝ}
    (Pp : OwnerTransition.Plan
      (fun s => PartialDepreciationHouseholdSaving.grossReturn
        A α γ δ
        (PartialDepreciationHouseholdSaving.policyWealth
          A α γ β δ a0 Lpath Cpath (s - 1))
        (Lpath (s - 1)) (Cpath (s - 1))) a0 Wp cp)
    {Up Up' : ℝ}
    (hUp : Filter.Tendsto (fun n => ∑ t ∈ Finset.range n, β ^ t
        * Real.log (PartialDepreciationHouseholdSaving.policyCons
          A α γ β δ a0 Lpath Cpath t)) Filter.atTop (nhds Up))
    (hUp' : Filter.Tendsto (fun n => ∑ t ∈ Finset.range n, β ^ t
        * Real.log (cp t)) Filter.atTop (nhds Up'))
    (t : ℕ) :
    U' ≤ U ∧
    (let K := OwnerSavingPath.Ko μ m φ A α β δ K0 t
     let Y := OwnerSavingPath.Yk μ m φ A α K
     OwnerSavingPath.Ko μ m φ A α β δ K0 (t + 1)
       = (α * β - (1 - β) * (1 - δ) * K / Y) * Y + (1 - δ) * K) ∧
    Up' ≤ Up ∧
    PartialDepreciationHouseholdSaving.policyWealth
        A α γ β δ a0 Lpath Cpath (t + 1)
      = PartialDepreciationHouseholdSaving.saveShare α β δ
          (PartialDepreciationHouseholdSaving.policyWealth
            A α γ β δ a0 Lpath Cpath t)
          (ComputeAugmentedProduction.Y A α γ
            (PartialDepreciationHouseholdSaving.policyWealth
              A α γ β δ a0 Lpath Cpath t) (Lpath t) (Cpath t))
        * ComputeAugmentedProduction.Y A α γ
            (PartialDepreciationHouseholdSaving.policyWealth
              A α γ β δ a0 Lpath Cpath t) (Lpath t) (Cpath t)
        + (1 - δ) * PartialDepreciationHouseholdSaving.policyWealth
            A α γ β δ a0 Lpath Cpath t ∧
    (∀ s, WorkerCapital.R α (JointHouseholdSaving.Yp A α β K0)
        (JointHouseholdSaving.Kp A α β K0) s
      = FactorPrices.rent A α (JointHouseholdSaving.Kp A α β K0 s) 1) ∧
    (∀ s, ∑ i, JointHouseholdSaving.kap A α β K0 hh i s
      = JointHouseholdSaving.Kp A α β K0 s) ∧
    (∀ s, ∑ i, JointHouseholdSaving.con A α β K0 hh i s
        + JointHouseholdSaving.Kp A α β K0 (s + 1)
      = JointHouseholdSaving.Yp A α β K0 s) ∧
    (∀ s, ∑ i, JointHouseholdSaving.inc A α β K0 hh i s
      = JointHouseholdSaving.Yp A α β K0 s) ∧
    (∀ i {a' c' : ℕ → ℝ},
      a' 0 = JointHouseholdSaving.inc A α β K0 hh i 0 →
      (∀ s, a' (s + 1)
        = FactorPrices.rent A α
            (JointHouseholdSaving.Kp A α β K0 (s + 1)) 1
          * (a' s - c' s)
          + hh.ℓ i * FactorPrices.wage A α
            (JointHouseholdSaving.Kp A α β K0 (s + 1)) 1) →
      (∀ s, 0 < c' s) → (∀ s, c' s ≤ a' s) → ∀ n,
      ∑ u ∈ Finset.range n, β ^ u
          * (Real.log (c' u)
            - Real.log (JointHouseholdSaving.con A α β K0 hh i u))
        ≤ β ^ n / (1 - β)) := by
  have howner :=
    OwnerSavingPath.owner_plan_optimal_at_generated_returns H hβ hβ1 hδ1 hK0 P hU hU'
  have hshare := OwnerSavingPath.saving_share H hβ hδ1 hK0 t
  have hpolicy :=
    PartialDepreciationHouseholdSaving.policy_optimal_partial H.hα hγ
      hαγ H.hA hβ hβ1 hδ1 ha0 hL hC hKpol Pp hUp hUp'
  have hpolicyshare :=
    PartialDepreciationHouseholdSaving.saving_share_partial H.hA hKpol
      hL hC t
  have hequilibrium :=
    JointHouseholdSaving.equilibrium H.hA H.hα H.hα1 hβ hβ1 hK0 hh
  exact ⟨howner, hshare, hpolicy, hpolicyshare, hequilibrium⟩

/-- **NEGATIVE.** A constant share satisfying the saving rule at one
state fails it at a second state with a different capital-output
ratio (Stage 1177 `policy_not_constant`, Stage 1117
`constant_share_negative`). -/
theorem constant_share_fails_at_second_state_NEGATIVE
    {A α γ s β δ K₁ L₁ C₁ K₂ L₂ C₂ : ℝ}
    (hβ1 : β < 1) (hδ1 : δ < 1) (hA : 0 < A)
    (hK₁ : 0 < K₁) (hL₁ : 0 < L₁) (hC₁ : 0 < C₁)
    (hK₂ : 0 < K₂) (hL₂ : 0 < L₂) (hC₂ : 0 < C₂)
    (e₁ : s * ComputeAugmentedProduction.Y A α γ K₁ L₁ C₁
        + (1 - δ) * K₁
      = β * PartialDepreciationHouseholdSaving.grossReturn
          A α γ δ K₁ L₁ C₁ * K₁)
    (hne : K₁ / ComputeAugmentedProduction.Y A α γ K₁ L₁ C₁
      ≠ K₂ / ComputeAugmentedProduction.Y A α γ K₂ L₂ C₂) :
    ¬ (s * ComputeAugmentedProduction.Y A α γ K₂ L₂ C₂
        + (1 - δ) * K₂
      = β * PartialDepreciationHouseholdSaving.grossReturn
          A α γ δ K₂ L₂ C₂ * K₂) := by
  intro e₂
  exact hne
    (PartialDepreciationHouseholdSaving.policy_not_constant hβ1 hδ1 hA
      hK₁ hL₁ hC₁ hK₂ hL₂ hC₂ e₁ e₂)

/-- **Non-vacuity witness.** The Stage 1117 hypothesis package and a
Stage 1130 household population are inhabited on `Fin 1` at
`A = 1`, `α = β = 1 / 2`, `K0 = 1`, with capital and goods clearing
there. -/
theorem witness_concrete :
    ∃ hh : JointHouseholdSaving.Households (Fin 1) 1,
      ∃ _H : LabourCorners.Hyp (fun _ => 1) (fun _ => 0) (fun _ => 1)
          1 (1 / 2) (0 : Fin 1),
        (∀ s, ∑ i, JointHouseholdSaving.kap 1 (1 / 2) (1 / 2) 1 hh i s
          = JointHouseholdSaving.Kp 1 (1 / 2) (1 / 2) 1 s) ∧
        (∀ s, ∑ i, JointHouseholdSaving.con 1 (1 / 2) (1 / 2) 1 hh i s
            + JointHouseholdSaving.Kp 1 (1 / 2) (1 / 2) 1 (s + 1)
          = JointHouseholdSaving.Yp 1 (1 / 2) (1 / 2) 1 s) := by
  set hh : JointHouseholdSaving.Households (Fin 1) 1 :=
    { ℓ := fun _ => 1,
            k0 := fun _ => 1,
            ℓ_nonneg := fun _ => by norm_num,
            k0_nonneg := fun _ => by norm_num,
            has := fun _ => Or.inl (by norm_num),
            ℓ_sum := by simp,
            k0_sum := by simp } with hhh
  refine ⟨hh,
    { hμ := fun _ => by norm_num
      hm := fun _ => by norm_num
      hφ := fun _ => by norm_num
      hα := by norm_num
      hα1 := by norm_num
      hA := by norm_num
      hm0 := rfl
      hμ0 := by norm_num }, ?_⟩
  have hequilibrium :=
    JointHouseholdSaving.equilibrium (ι := Fin 1) (A := 1) (α := 1 / 2)
      (β := 1 / 2) (K0 := 1) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) hh
  exact ⟨hequilibrium.2.1, hequilibrium.2.2.1⟩

end TransitionSavingRule1117Bridge

#print axioms TransitionSavingRule1117Bridge.transition_saving_rule_budget_and_aggregate_supplied_bundle
#print axioms TransitionSavingRule1117Bridge.constant_share_fails_at_second_state_NEGATIVE
#print axioms TransitionSavingRule1117Bridge.witness_concrete
