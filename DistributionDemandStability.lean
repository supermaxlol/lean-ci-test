/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import AutomationOwnership
import OwnershipDistribution

/-!
# Distribution and demand stability (Stage 1439)

Roadmap 1417--1466, Milestone 25 (1437--1441), Stage 1439: characterise
demand stability under alternative ownership distributions. Two groups
hold stated shares of a dividend pool and consume at stated, possibly
different, shares of their income. This is the layer where distribution
starts to matter for aggregate demand: with one common consumption
share it cannot (the ownership-neutrality leg of Stage 250), and with
different shares a transfer of ownership income between groups moves
demand by exactly the share difference times the transfer. Stability is
stated as a bound: no redistribution of a stated size can move demand
by more than the share gap times that size.

**Results.**

* `demand_formula`: aggregate consumption is the share-weighted sum of
  the two groups' dividend incomes.
* `equal_shares_neutral`: at a common consumption share, aggregate
  consumption is that share of the whole pool, whatever the split --
  distribution is demand-neutral, matching the landed neutrality leg.
* `transfer_effect`: moving a stated amount of dividend income from
  group two to group one changes aggregate consumption by exactly the
  consumption-share difference times the amount moved.
* `transfer_bound`: the absolute demand change from a transfer is at
  most the absolute share gap times the absolute transfer -- the
  stability bound.
* `concentrated_demand_lower`: if group one consumes at the higher
  share, shifting income toward group two strictly lowers demand.
* `distribution_demand_stability` (headline): neutrality at equal
  shares, the exact transfer effect and its bound jointly.
* `concentration_NEGATIVE` (NEGATIVE): pool `100`, shares `9/10` and
  `1/2`; an equal split gives consumption `70`, full concentration on
  the low-share group gives `50`. The same pool, the same technology,
  demand short by `20` purely through distribution.
* `neutrality_boundary_NEGATIVE` (NEGATIVE): at equal shares `3/5`, an
  equal split and full concentration both give consumption `60` on a
  pool of `100`. Distribution does not always matter; it matters
  exactly through unequal consumption shares, and claiming otherwise in
  either direction is false in this layer.
* `cited_stability_legs`: landed legs cited whole -- aggregate demand
  depends only on total wealth under identical homothetic demand, and
  clearing is ownership-neutral there (`OwnershipDistribution`, Stage
  250); an ownership floor gives an income floor
  (`AutomationOwnership`, Stage 251).
* `witness_concrete`: pool `100` split `60`/`40`, shares `9/10` and
  `1/2`: consumption `74`; moving `10` to group one raises it by `4`
  to `78`, inside the bound `4`.

**Supplied:** the dividend pool, the two income amounts and the two
consumption shares. No reason for the shares to differ, and no dynamics
of the split, is supplied in this layer.
**Derived:** aggregate consumption, neutrality at equal shares, the
exact transfer effect, its stability bound, the concentration
comparison and both NEGATIVEs.

**Built on.** `OwnershipDistribution` (Stage 250),
`AutomationOwnership` (Stage 251), cited as proved there, not
re-derived. Stages 1437--1438 are prose-cited only; drafts are separate.

**Status: PARTIAL.** The two-group, stated-share stability arithmetic is
complete as stated. Not yet joined: many groups, endogenous consumption
shares, saving and wealth dynamics, price responses to demand shifts,
and the ownership dynamics of Stages 1432--1436.

**Not claimed.** No claim that any real group consumes at these shares,
that redistribution raises demand in fact, or that concentration caused
any observed shortfall. No number about any real household or economy.
-/

namespace DistributionDemandStability

noncomputable section

/-- One stated two-group distribution system. Each field on its own
line with its own type. -/
structure DistributionSystem where
  dividendPool : ℝ
  incomeOne : ℝ
  incomeTwo : ℝ
  shareOne : ℝ
  shareTwo : ℝ
#print axioms DistributionDemandStability.DistributionSystem

/-- Aggregate consumption of the two groups. -/
def aggregateConsumption (s : DistributionSystem) : ℝ :=
  s.shareOne * s.incomeOne + s.shareTwo * s.incomeTwo
#print axioms DistributionDemandStability.aggregateConsumption

/-- The system after moving a stated amount of income to group one. -/
def afterTransfer (s : DistributionSystem) (amount : ℝ) :
    DistributionSystem :=
  ⟨s.dividendPool, s.incomeOne + amount, s.incomeTwo - amount,
    s.shareOne, s.shareTwo⟩
#print axioms DistributionDemandStability.afterTransfer

theorem demand_formula (s : DistributionSystem) :
    aggregateConsumption s =
      s.shareOne * s.incomeOne + s.shareTwo * s.incomeTwo :=
  rfl
#print axioms DistributionDemandStability.demand_formula

theorem equal_shares_neutral (s : DistributionSystem)
    (hsplit : s.incomeOne + s.incomeTwo = s.dividendPool)
    (hshare : s.shareOne = s.shareTwo) :
    aggregateConsumption s = s.shareOne * s.dividendPool := by
  simp [aggregateConsumption, hshare, ← mul_add, hsplit]
#print axioms DistributionDemandStability.equal_shares_neutral

theorem transfer_effect (s : DistributionSystem) (amount : ℝ) :
    aggregateConsumption (afterTransfer s amount) -
        aggregateConsumption s =
      (s.shareOne - s.shareTwo) * amount := by
  simp [aggregateConsumption, afterTransfer]
  ring
#print axioms DistributionDemandStability.transfer_effect

theorem transfer_bound (s : DistributionSystem) (amount : ℝ) :
    |aggregateConsumption (afterTransfer s amount) -
        aggregateConsumption s| ≤
      |s.shareOne - s.shareTwo| * |amount| := by
  rw [transfer_effect, abs_mul]
#print axioms DistributionDemandStability.transfer_bound

theorem concentrated_demand_lower (s : DistributionSystem)
    (amount : ℝ)
    (hshare : s.shareTwo < s.shareOne)
    (hamount : 0 < amount) :
    aggregateConsumption (afterTransfer s (-amount)) <
      aggregateConsumption s := by
  have h := transfer_effect s (-amount)
  have hneg : (s.shareOne - s.shareTwo) * (-amount) < 0 :=
    mul_neg_of_pos_of_neg (by linarith) (by linarith)
  linarith
#print axioms DistributionDemandStability.concentrated_demand_lower

/-- Headline: neutrality, exact transfer effect and stability bound. -/
theorem distribution_demand_stability (s : DistributionSystem)
    (amount : ℝ)
    (hsplit : s.incomeOne + s.incomeTwo = s.dividendPool)
    (hshare : s.shareOne = s.shareTwo) :
    (aggregateConsumption s = s.shareOne * s.dividendPool) ∧
    (aggregateConsumption (afterTransfer s amount) -
        aggregateConsumption s =
      (s.shareOne - s.shareTwo) * amount) ∧
    (|aggregateConsumption (afterTransfer s amount) -
        aggregateConsumption s| ≤
      |s.shareOne - s.shareTwo| * |amount|) := by
  exact ⟨equal_shares_neutral s hsplit hshare,
    transfer_effect s amount, transfer_bound s amount⟩
#print axioms DistributionDemandStability.distribution_demand_stability

/-- NEGATIVE: concentration on the low-share group cuts demand by a
fifth of the pool at unchanged pool size. -/
theorem concentration_NEGATIVE :
    aggregateConsumption ⟨100, 50, 50, 9 / 10, 1 / 2⟩ = 70 ∧
    aggregateConsumption ⟨100, 0, 100, 9 / 10, 1 / 2⟩ = 50 := by
  norm_num [aggregateConsumption]
#print axioms DistributionDemandStability.concentration_NEGATIVE

/-- NEGATIVE: at equal consumption shares, concentration changes
nothing; distribution matters only through unequal shares here. -/
theorem neutrality_boundary_NEGATIVE :
    aggregateConsumption ⟨100, 50, 50, 3 / 5, 3 / 5⟩ = 60 ∧
    aggregateConsumption ⟨100, 0, 100, 3 / 5, 3 / 5⟩ = 60 := by
  norm_num [aggregateConsumption]
#print axioms DistributionDemandStability.neutrality_boundary_NEGATIVE

/-- Landed legs, cited whole and not re-derived. -/
theorem cited_stability_legs :
    (∀ (L θ : Fin 2 → ℝ) (π : ℝ), (∑ h, θ h = 1) →
      ∑ h, OwnershipDistribution.wealth L θ π h = (∑ h, L h) + π) ∧
    (∀ (wsh θ : Fin 2 → ℝ) (R lam : ℝ),
      (∑ h, wsh h = 1) → (∑ h, θ h = 1) →
      ∑ h, AutomationOwnership.income wsh θ R lam h = R) := by
  constructor
  · intro L θ π hθ
    exact OwnershipDistribution.total_wealth L θ π hθ
  · intro wsh θ R lam hw hθ
    exact AutomationOwnership.income_total wsh θ R lam hw hθ
#print axioms DistributionDemandStability.cited_stability_legs

/-- Non-vacuity witness: a transfer toward the high-share group raises
demand by exactly the share gap times the amount. -/
def witnessSystem : DistributionSystem :=
  ⟨100, 60, 40, 9 / 10, 1 / 2⟩
#print axioms DistributionDemandStability.witnessSystem

theorem witness_concrete :
    aggregateConsumption witnessSystem = 74 ∧
    aggregateConsumption (afterTransfer witnessSystem 10) = 78 ∧
    (9 / 10 - 1 / 2 : ℝ) * 10 = 4 := by
  norm_num [witnessSystem, aggregateConsumption, afterTransfer]
#print axioms DistributionDemandStability.witness_concrete

end

end DistributionDemandStability
