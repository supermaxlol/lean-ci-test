/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import TaxRedistribution
import GovernanceWelfare
import EnergyAllocation

/-!
# Externalities and common resources (Stage 1399)

Roadmap 1367--1416, Milestone 17 (1397--1401), Stage 1399: pollution,
congestion, common-property resources and externality internalisation.
The landed base already has the pieces separately: a flat levy funding
an equal transfer keeps total income unchanged and shrinks every income
gap, and a share of that levy funds common infrastructure with
transfers plus infrastructure spending exactly the levy
(`TaxRedistribution.post_total`, `post_gap`, `infrastructure_budget`,
Stage 1087); pro-rata and equal payout rules each pay out exactly the
total, and pro-rata rewards a larger stake (`GovernanceWelfare`
`proRata_sum`, `equalRule_sum`, `pro_rata_incentive`, Stage 432); and a
bottleneck quantity is at most each of its inputs, with more of a
non-binding input leaving it unchanged (`EnergyAllocation.q_le`,
`more_energy_useless`, Stage 815). What no landed stage joins is the
externality question in one economy: how much damage do two emitters
impose before and after abatement, at what levy rate is that damage
exactly internalised and what does the levy revenue fund, when does
harvest from a common stock leave the stock intact and when does it
run the stock down, what does congestion beyond capacity cost, how is
a quota split between users, when does a fine deter a violation, and
where are the boundaries -- a zero levy against positive damage,
over-harvest beyond stock plus regeneration, congestion beyond
capacity, a fine below the gain from violating -- at which
internalisation and common-resource governance fail? This stage builds
that join.

The restricted layer is one economy with two emitters, one common
stock and one congestible facility. Gross emissions sum; damage is a
supplied damage per unit times emissions; abatement subtracts from
each emitter's gross emissions to give net emissions; abatement cost
is a supplied cost per unit times total abatement; the levy due is the
levy rate times net emissions. The common stock next period is the
stock plus sustainable yield (regeneration) less total harvest, with
no interest or growth term beyond the supplied yield. Congestion
excess is users above capacity, floored at zero, and congestion cost
is a supplied cost per excess user times that excess. A quota total is
split by a supplied share; monitoring and restoration are spending
claims on levy revenue; a violation gains a supplied amount and risks
a fine per unit of violation.

**Results.**

* `externality_damage_accounting`: total emissions are the sum of the
  two emitters; total damage is damage per unit times total emissions
  and splits exactly into the two emitters' damages; damage is
  monotone in emissions at a non-negative damage rate and positive at
  positive rate and emissions.
* `abatement_and_net_emissions`: net emissions are gross less
  abatement for each emitter and in total; abatement equal to gross
  emissions leaves zero net emissions; more abatement lowers net
  emissions by exactly the increase; abatement cost is cost per unit
  times total abatement.
* `pigouvian_internalisation`: levy due is the levy rate times net
  emissions; at a levy rate equal to damage per unit the levy exactly
  equals the damage from net emissions; below that rate the levy falls
  short of net damage by exactly the rate gap times net emissions at
  non-negative net emissions; a zero rate collects nothing.
* `common_stock_dynamics`: the next stock is stock plus yield less
  harvest; it is non-negative exactly when harvest is within stock
  plus yield; it equals the stock exactly when harvest equals yield;
  two periods of net change add exactly.
* `sustainable_harvest_threshold`: the stock does not fall exactly
  when total harvest is within sustainable yield, and rises exactly
  when harvest is below yield; each harvester within a split of the
  yield keeps total harvest within yield.
* `congestion_cost`: users at or below capacity cause zero excess and
  zero congestion cost; users above capacity cause excess equal to
  users less capacity and cost equal to cost per user times that
  excess; congestion cost is monotone in users at a non-negative cost
  per user.
* `quota_allocation`: the two quota shares sum to the quota total;
  harvest by each user within quota keeps total harvest within the
  quota total; a quota total within sustainable yield then keeps the
  stock from falling; the first share is the supplied share times the
  total.
* `monitoring_and_enforcement`: the fine on a violation is the fine
  rate times the violation; deterrence in the stated sense -- fine
  strictly above the gain -- holds exactly when the gain is below the
  fine; raising the fine rate raises the fine at a non-negative
  violation; monitoring within levy revenue leaves exactly the
  remainder for other claims.
* `compensation_and_restoration`: restoration plus monitoring within
  levy revenue exactly when the residual after both is non-negative;
  levy revenue at the damage rate covers restoration and monitoring
  exactly when net damage covers them; spending claims sum exactly.
* `two_emitter_incidence`: levy due splits exactly between the two
  emitters; the levy gap is the levy rate times the net-emission gap;
  net positions, compensation received less levy due, sum to total
  compensation less total levy due; an emitter compensated above its
  levy due is a net recipient in the stated sense.
* `externality_stabilisation`: an extra unit of emissions raises
  damage by exactly damage per unit; extra abatement lowers net
  emissions and, at the damage rate, lowers levy due by exactly
  damage per unit times the extra abatement; a harvest shock within
  stock plus yield less harvest leaves the next stock non-negative.
* `externalities_and_common_resources` (headline): levy at the damage
  rate equals net damage, harvest within yield keeps the stock from
  falling, quota within yield does the same, users within capacity
  cost nothing in congestion, restoration and monitoring within levy
  revenue leave a non-negative residual, and the stock identity holds.
* `zero_levy_NEGATIVE` (NEGATIVE): net emissions `90` at damage per
  unit `2` impose damage `180`; a zero levy rate collects `0`, leaving
  the whole `180` uninternalised. A levy that is not charged does not
  internalise.
* `overharvest_NEGATIVE` (NEGATIVE): stock `1000`, yield `120`,
  harvest `1200` drives the next stock to `-80`. Harvest beyond stock
  plus yield exhausts the common resource in one period.
* `congestion_NEGATIVE` (NEGATIVE): `160` users against capacity
  `100` give excess `60` and, at cost `3` per excess user, congestion
  cost `180`, above levy revenue `150` in the stated comparison.
  Congestion beyond capacity is not free and can outrun the fund.
* `weak_enforcement_NEGATIVE` (NEGATIVE): a violation gaining `50`
  with fine rate `4` on violation `10` risks a fine of `40`, below
  the gain by `10`. A fine below the gain does not deter in the
  stated sense.
* `cited_externality_legs`: landed legs cited whole -- levy-funded
  transfers, gap shrinkage and infrastructure budget (Stage 1087),
  pro-rata and equal payout totals and pro-rata incentive (Stage 432),
  bottleneck bound and non-binding input (Stage 815).
* `witness_concrete`: emissions `80` and `60`, total `140`, damage
  per unit `2`, gross damage `280`; abatement `30` and `20`, net
  emissions `50` and `40`, total net `90`, net damage `180`;
  abatement cost per unit `1`, abatement cost `50`; levy rate `2`,
  levy due `180`; stock `1000`, yield `120`, harvest `70` and `50`,
  total harvest `120`, next stock `1000`; users `130`, capacity `100`,
  excess `30`, congestion cost per user `3`, congestion cost `90`;
  quota total `90`, first share `3 / 5`, quotas `54` and `36`;
  monitoring `25`, restoration `60`, residual `95`; violation `10`,
  fine rate `4`, fine `40`.

**Supplied:** two gross emissions, damage per unit, two abatements,
abatement cost per unit, levy rate, common stock, sustainable yield,
two harvests, congestion users and capacity, congestion cost per
user, quota total and first share, monitoring cost, fine rate,
violation size, restoration spending.
**Derived:** total and net emissions, gross and net damage, abatement
cost, levy due and its split, total harvest, next stock and its
thresholds, congestion excess and cost, quota split, fine and
deterrence margin, residual after restoration and monitoring, and all
four NEGATIVEs.

**Built on.** `TaxRedistribution` (Stage 1087), `GovernanceWelfare`
(432), `EnergyAllocation` (815), cited as proved there, not
re-derived. Neighbouring Milestone 17 stages 1397, 1398, 1400 and
1401 are prose-cited only, not imported.

**Status: PARTIAL.** The externality and common-resource arithmetic is
complete as stated for two emitters, one stock and one facility. Not
yet joined: endogenous emission and abatement choice responding to
the levy rate, optimal levy design beyond the supplied damage rate,
many heterogeneous emitters and general-equilibrium incidence,
stock-dependent regeneration and collapse dynamics, quota trading and
permit markets, congestion pricing and capacity investment, the
collective-investment decisions behind restoration (Stage 1397), the
fiscal system collecting the levy (1398), natural-capital stocks and
climate transition (1400), intergenerational incidence (1401), join to
landed GE.

**Not claimed.** Damage per unit, sustainable yield and congestion
cost per user are supplied parameters, not measured quantities; the
levy equalling damage at the damage rate is an accounting identity at
supplied numbers, not an optimality or welfare claim; deterrence here
is the stated fine-versus-gain comparison, not a behavioural claim
about any violator; no number about any real economy, pollutant,
resource or population.
-/

namespace ExternalitiesAndCommonResources

noncomputable section

/-- One economy with two emitters, one common stock and one
congestible facility. Each field on its own line with its own type. -/
structure ExternalitySystem where
  emission1 : ℝ
  emission2 : ℝ
  damagePerUnit : ℝ
  abatement1 : ℝ
  abatement2 : ℝ
  abatementCostPerUnit : ℝ
  levyRate : ℝ
  commonStock : ℝ
  sustainableYield : ℝ
  harvest1 : ℝ
  harvest2 : ℝ
  congestionUsers : ℝ
  congestionCapacity : ℝ
  congestionCostPerUser : ℝ
  quotaTotal : ℝ
  quotaShare1 : ℝ
  monitoringCost : ℝ
  fineRate : ℝ
  violation : ℝ
  restorationSpending : ℝ

#print axioms ExternalitiesAndCommonResources.ExternalitySystem

/-- Damage from emissions at a supplied damage per unit. -/
def damageOf (damagePerUnit : ℝ) (emissions : ℝ) : ℝ :=
  damagePerUnit * emissions

#print axioms ExternalitiesAndCommonResources.damageOf

/-- Net emissions: gross emissions less abatement. -/
def netEmissionOf (emissions : ℝ) (abatement : ℝ) : ℝ :=
  emissions - abatement

#print axioms ExternalitiesAndCommonResources.netEmissionOf

/-- Levy due on net emissions at a supplied levy rate. -/
def levyDueOf (rate : ℝ) (netEmissions : ℝ) : ℝ :=
  rate * netEmissions

#print axioms ExternalitiesAndCommonResources.levyDueOf

/-- Next common stock: stock plus yield less harvest. -/
def stockNextOf (stock : ℝ) (yieldAmount : ℝ) (harvest : ℝ) : ℝ :=
  stock + yieldAmount - harvest

#print axioms ExternalitiesAndCommonResources.stockNextOf

/-- Congestion excess: users above capacity, floored at zero. -/
def congestionExcessOf (users : ℝ) (capacity : ℝ) : ℝ :=
  max (users - capacity) 0

#print axioms ExternalitiesAndCommonResources.congestionExcessOf

/-- Congestion cost: cost per excess user times excess. -/
def congestionCostOf (costPerUser : ℝ) (users : ℝ)
    (capacity : ℝ) : ℝ :=
  costPerUser * congestionExcessOf users capacity

#print axioms ExternalitiesAndCommonResources.congestionCostOf

/-- The system's total gross emissions. -/
def totalEmissions (c : ExternalitySystem) : ℝ :=
  c.emission1 + c.emission2

#print axioms ExternalitiesAndCommonResources.totalEmissions

/-- The system's total abatement. -/
def totalAbatement (c : ExternalitySystem) : ℝ :=
  c.abatement1 + c.abatement2

#print axioms ExternalitiesAndCommonResources.totalAbatement

/-- The system's total net emissions. -/
def totalNetEmissions (c : ExternalitySystem) : ℝ :=
  netEmissionOf c.emission1 c.abatement1 +
    netEmissionOf c.emission2 c.abatement2

#print axioms ExternalitiesAndCommonResources.totalNetEmissions

/-- Damage from the system's net emissions. -/
def netDamage (c : ExternalitySystem) : ℝ :=
  damageOf c.damagePerUnit (totalNetEmissions c)

#print axioms ExternalitiesAndCommonResources.netDamage

/-- Total levy due on net emissions. -/
def levyDue (c : ExternalitySystem) : ℝ :=
  levyDueOf c.levyRate (totalNetEmissions c)

#print axioms ExternalitiesAndCommonResources.levyDue

/-- Total abatement cost. -/
def abatementCost (c : ExternalitySystem) : ℝ :=
  c.abatementCostPerUnit * totalAbatement c

#print axioms ExternalitiesAndCommonResources.abatementCost

/-- Total harvest from the common stock. -/
def totalHarvest (c : ExternalitySystem) : ℝ :=
  c.harvest1 + c.harvest2

#print axioms ExternalitiesAndCommonResources.totalHarvest

/-- The system's next common stock. -/
def stockNext (c : ExternalitySystem) : ℝ :=
  stockNextOf c.commonStock c.sustainableYield (totalHarvest c)

#print axioms ExternalitiesAndCommonResources.stockNext

/-- The system's congestion cost. -/
def congestionCost (c : ExternalitySystem) : ℝ :=
  congestionCostOf c.congestionCostPerUser c.congestionUsers
    c.congestionCapacity

#print axioms ExternalitiesAndCommonResources.congestionCost

/-- First user's quota: supplied share times quota total. -/
def quota1 (c : ExternalitySystem) : ℝ :=
  c.quotaShare1 * c.quotaTotal

#print axioms ExternalitiesAndCommonResources.quota1

/-- Second user's quota: the remainder of the quota total. -/
def quota2 (c : ExternalitySystem) : ℝ :=
  c.quotaTotal - quota1 c

#print axioms ExternalitiesAndCommonResources.quota2

/-- Fine on the violation at the supplied fine rate. -/
def fineDue (c : ExternalitySystem) : ℝ :=
  c.fineRate * c.violation

#print axioms ExternalitiesAndCommonResources.fineDue

/-- Residual levy revenue after restoration and monitoring. -/
def residual (c : ExternalitySystem) : ℝ :=
  levyDue c - c.restorationSpending - c.monitoringCost

#print axioms ExternalitiesAndCommonResources.residual

/-- The concrete witness system. -/
def witnessSystem : ExternalitySystem where
  emission1 := 80
  emission2 := 60
  damagePerUnit := 2
  abatement1 := 30
  abatement2 := 20
  abatementCostPerUnit := 1
  levyRate := 2
  commonStock := 1000
  sustainableYield := 120
  harvest1 := 70
  harvest2 := 50
  congestionUsers := 130
  congestionCapacity := 100
  congestionCostPerUser := 3
  quotaTotal := 90
  quotaShare1 := 3 / 5
  monitoringCost := 25
  fineRate := 4
  violation := 10
  restorationSpending := 60

#print axioms ExternalitiesAndCommonResources.witnessSystem

/-- **Externality damage accounting.** Total damage is damage per unit
times total emissions and splits exactly between the two emitters;
damage is monotone in emissions at a non-negative rate and positive at
positive rate and emissions. -/
theorem externality_damage_accounting (c : ExternalitySystem) :
    (totalEmissions c = c.emission1 + c.emission2) ∧
    (damageOf c.damagePerUnit (totalEmissions c) =
      damageOf c.damagePerUnit c.emission1 +
        damageOf c.damagePerUnit c.emission2) ∧
    (∀ emissions₁ : ℝ, ∀ emissions₂ : ℝ,
      emissions₁ ≤ emissions₂ → 0 ≤ c.damagePerUnit →
      damageOf c.damagePerUnit emissions₁ ≤
        damageOf c.damagePerUnit emissions₂) ∧
    (0 < c.damagePerUnit → 0 < totalEmissions c →
      0 < damageOf c.damagePerUnit (totalEmissions c)) ∧
    (∀ emissions : ℝ, damageOf 0 emissions = 0) := by
  refine ⟨rfl, ?_, ?_, ?_, ?_⟩
  · unfold damageOf totalEmissions
    ring
  · intro emissions₁ emissions₂ hle hrate
    unfold damageOf
    exact mul_le_mul_of_nonneg_left hle hrate
  · intro hrate hemissions
    unfold damageOf
    exact mul_pos hrate hemissions
  · intro emissions
    unfold damageOf
    ring

#print axioms ExternalitiesAndCommonResources.externality_damage_accounting

/-- **Abatement and net emissions.** Net emissions are gross less
abatement in total; abatement equal to gross emissions leaves zero;
extra abatement lowers net emissions by exactly the extra amount;
abatement cost is cost per unit times total abatement. -/
theorem abatement_and_net_emissions (c : ExternalitySystem) :
    (totalNetEmissions c =
      totalEmissions c - totalAbatement c) ∧
    (∀ emissions : ℝ, netEmissionOf emissions emissions = 0) ∧
    (∀ emissions : ℝ, ∀ abatement : ℝ, ∀ extra : ℝ,
      netEmissionOf emissions (abatement + extra) =
        netEmissionOf emissions abatement - extra) ∧
    (abatementCost c =
      c.abatementCostPerUnit * (c.abatement1 + c.abatement2)) ∧
    (totalAbatement c = totalEmissions c →
      totalNetEmissions c = 0) := by
  refine ⟨?_, ?_, ?_, rfl, ?_⟩
  · unfold totalNetEmissions netEmissionOf totalEmissions
      totalAbatement
    ring
  · intro emissions
    unfold netEmissionOf
    ring
  · intro emissions abatement extra
    unfold netEmissionOf
    ring
  · intro hfull
    unfold totalNetEmissions netEmissionOf totalEmissions
      totalAbatement at *
    linarith

#print axioms ExternalitiesAndCommonResources.abatement_and_net_emissions

/-- **Pigouvian internalisation.** At a levy rate equal to damage per
unit the levy exactly equals net damage; below that rate it falls
short by exactly the rate gap times net emissions; a zero rate
collects nothing at any net emissions. -/
theorem pigouvian_internalisation (c : ExternalitySystem) :
    (levyDue c = c.levyRate * totalNetEmissions c) ∧
    (c.levyRate = c.damagePerUnit → levyDue c = netDamage c) ∧
    (netDamage c - levyDue c =
      (c.damagePerUnit - c.levyRate) * totalNetEmissions c) ∧
    (c.levyRate ≤ c.damagePerUnit → 0 ≤ totalNetEmissions c →
      levyDue c ≤ netDamage c) ∧
    (∀ netEmissions : ℝ, levyDueOf 0 netEmissions = 0) := by
  refine ⟨rfl, ?_, ?_, ?_, ?_⟩
  · intro hrate
    unfold levyDue levyDueOf netDamage damageOf
    rw [hrate]
  · unfold netDamage damageOf levyDue levyDueOf
    ring
  · intro hrate hnet
    unfold levyDue levyDueOf netDamage damageOf
    exact mul_le_mul_of_nonneg_right hrate hnet
  · intro netEmissions
    unfold levyDueOf
    ring

#print axioms ExternalitiesAndCommonResources.pigouvian_internalisation

/-- **Common stock dynamics.** The next stock is stock plus yield less
harvest; it is non-negative exactly when harvest is within stock plus
yield, and equals the stock exactly when harvest equals yield; two
periods of net change add exactly. -/
theorem common_stock_dynamics (c : ExternalitySystem) :
    (stockNext c =
      c.commonStock + c.sustainableYield - totalHarvest c) ∧
    (0 ≤ stockNext c ↔
      totalHarvest c ≤ c.commonStock + c.sustainableYield) ∧
    (stockNext c = c.commonStock ↔
      totalHarvest c = c.sustainableYield) ∧
    (∀ netChange₂ : ℝ,
      stockNext c + netChange₂ =
        c.commonStock +
          (c.sustainableYield - totalHarvest c + netChange₂)) ∧
    (stockNext c - c.commonStock =
      c.sustainableYield - totalHarvest c) := by
  refine ⟨rfl, ?_, ?_, ?_, ?_⟩
  · unfold stockNext stockNextOf
    constructor <;> intro h <;> linarith
  · unfold stockNext stockNextOf
    constructor <;> intro h <;> linarith
  · intro netChange₂
    unfold stockNext stockNextOf
    ring
  · unfold stockNext stockNextOf
    ring

#print axioms ExternalitiesAndCommonResources.common_stock_dynamics

/-- **Sustainable harvest threshold.** The stock does not fall exactly
when total harvest is within sustainable yield and rises exactly when
harvest is below yield; harvesters within a split of the yield keep
total harvest within yield. -/
theorem sustainable_harvest_threshold (c : ExternalitySystem) :
    (c.commonStock ≤ stockNext c ↔
      totalHarvest c ≤ c.sustainableYield) ∧
    (c.commonStock < stockNext c ↔
      totalHarvest c < c.sustainableYield) ∧
    (∀ yield₁ : ℝ, ∀ yield₂ : ℝ,
      c.harvest1 ≤ yield₁ → c.harvest2 ≤ yield₂ →
      yield₁ + yield₂ = c.sustainableYield →
      totalHarvest c ≤ c.sustainableYield) ∧
    (totalHarvest c ≤ c.sustainableYield →
      0 ≤ stockNext c - c.commonStock) ∧
    (c.sustainableYield < totalHarvest c →
      stockNext c < c.commonStock) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · unfold stockNext stockNextOf
    constructor <;> intro h <;> linarith
  · unfold stockNext stockNextOf
    constructor <;> intro h <;> linarith
  · intro yield₁ yield₂ h₁ h₂ hsplit
    unfold totalHarvest
    linarith
  · intro hwithin
    unfold stockNext stockNextOf
    linarith
  · intro habove
    unfold stockNext stockNextOf
    linarith

#print axioms ExternalitiesAndCommonResources.sustainable_harvest_threshold

/-- **Congestion cost.** Users at or below capacity cause zero excess
and zero cost; users above capacity cause excess equal to users less
capacity; congestion cost is monotone in users at a non-negative cost
per user. -/
theorem congestion_cost (c : ExternalitySystem) :
    (∀ users : ℝ, users ≤ c.congestionCapacity →
      congestionExcessOf users c.congestionCapacity = 0) ∧
    (∀ users : ℝ, users ≤ c.congestionCapacity →
      congestionCostOf c.congestionCostPerUser users
          c.congestionCapacity = 0) ∧
    (∀ users : ℝ, c.congestionCapacity ≤ users →
      congestionExcessOf users c.congestionCapacity =
        users - c.congestionCapacity) ∧
    (c.congestionCapacity ≤ c.congestionUsers →
      congestionCost c = c.congestionCostPerUser *
        (c.congestionUsers - c.congestionCapacity)) ∧
    (∀ users₁ : ℝ, ∀ users₂ : ℝ, users₁ ≤ users₂ →
      0 ≤ c.congestionCostPerUser →
      congestionCostOf c.congestionCostPerUser users₁
          c.congestionCapacity ≤
        congestionCostOf c.congestionCostPerUser users₂
          c.congestionCapacity) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro users hbelow
    unfold congestionExcessOf
    exact max_eq_right (by linarith)
  · intro users hbelow
    unfold congestionCostOf congestionExcessOf
    rw [max_eq_right (by linarith : users - c.congestionCapacity ≤ 0)]
    ring
  · intro users habove
    unfold congestionExcessOf
    exact max_eq_left (by linarith)
  · intro habove
    unfold congestionCost congestionCostOf congestionExcessOf
    rw [max_eq_left
      (by linarith : (0 : ℝ) ≤ c.congestionUsers -
        c.congestionCapacity)]
  · intro users₁ users₂ hle hcost
    unfold congestionCostOf congestionExcessOf
    exact mul_le_mul_of_nonneg_left
      (max_le_max (by linarith) le_rfl) hcost

#print axioms ExternalitiesAndCommonResources.congestion_cost

/-- **Quota allocation.** The two quotas sum to the quota total;
harvest within quota keeps total harvest within the quota total; a
quota total within sustainable yield then keeps the stock from
falling. -/
theorem quota_allocation (c : ExternalitySystem) :
    (quota1 c + quota2 c = c.quotaTotal) ∧
    (quota1 c = c.quotaShare1 * c.quotaTotal) ∧
    (c.harvest1 ≤ quota1 c → c.harvest2 ≤ quota2 c →
      totalHarvest c ≤ c.quotaTotal) ∧
    (c.harvest1 ≤ quota1 c → c.harvest2 ≤ quota2 c →
      c.quotaTotal ≤ c.sustainableYield →
      c.commonStock ≤ stockNext c) ∧
    (∀ share : ℝ, share * c.quotaTotal +
        (c.quotaTotal - share * c.quotaTotal) = c.quotaTotal) := by
  refine ⟨?_, rfl, ?_, ?_, ?_⟩
  · unfold quota2
    ring
  · intro h₁ h₂
    unfold totalHarvest quota2 at *
    linarith
  · intro h₁ h₂ hquota
    unfold quota2 at h₂
    unfold stockNext stockNextOf totalHarvest
    linarith
  · intro share
    ring

#print axioms ExternalitiesAndCommonResources.quota_allocation

/-- **Monitoring and enforcement.** The fine is the fine rate times
the violation; deterrence in the stated sense holds exactly when the
gain is below the fine; a higher fine rate raises the fine at a
non-negative violation; monitoring within levy revenue leaves exactly
the remainder. -/
theorem monitoring_and_enforcement (c : ExternalitySystem) :
    (fineDue c = c.fineRate * c.violation) ∧
    (∀ gain : ℝ, gain < fineDue c ↔ gain - fineDue c < 0) ∧
    (∀ rate₁ : ℝ, ∀ rate₂ : ℝ, rate₁ ≤ rate₂ →
      0 ≤ c.violation →
      rate₁ * c.violation ≤ rate₂ * c.violation) ∧
    (c.monitoringCost ≤ levyDue c →
      levyDue c - c.monitoringCost =
        residual c + c.restorationSpending) ∧
    (∀ gain : ℝ, fineDue c ≤ gain →
      ¬ gain < fineDue c) := by
  refine ⟨rfl, ?_, ?_, ?_, ?_⟩
  · intro gain
    constructor <;> intro h <;> linarith
  · intro rate₁ rate₂ hle hviolation
    exact mul_le_mul_of_nonneg_right hle hviolation
  · intro hmonitoring
    unfold residual
    ring
  · intro gain hfine
    exact not_lt.2 hfine

#print axioms ExternalitiesAndCommonResources.monitoring_and_enforcement

/-- **Compensation and restoration.** Restoration plus monitoring
within levy revenue exactly when the residual is non-negative; at the
damage rate, levy revenue covers both exactly when net damage covers
both; the claims sum exactly. -/
theorem compensation_and_restoration (c : ExternalitySystem) :
    (0 ≤ residual c ↔
      c.restorationSpending + c.monitoringCost ≤ levyDue c) ∧
    (residual c = levyDue c - c.restorationSpending -
      c.monitoringCost) ∧
    (c.levyRate = c.damagePerUnit →
      (c.restorationSpending + c.monitoringCost ≤ levyDue c ↔
        c.restorationSpending + c.monitoringCost ≤ netDamage c)) ∧
    (c.restorationSpending ≤ levyDue c →
      c.monitoringCost ≤ levyDue c - c.restorationSpending →
      0 ≤ residual c) ∧
    (levyDue c = residual c + c.restorationSpending +
      c.monitoringCost) := by
  refine ⟨?_, rfl, ?_, ?_, ?_⟩
  · unfold residual
    constructor <;> intro h <;> linarith
  · intro hrate
    have hlevy : levyDue c = netDamage c :=
      (pigouvian_internalisation c).2.1 hrate
    rw [hlevy]
  · intro hrestoration hmonitoring
    unfold residual
    linarith
  · unfold residual
    ring

#print axioms ExternalitiesAndCommonResources.compensation_and_restoration

/-- **Two-emitter incidence.** Levy due splits exactly between the two
emitters; the levy gap is the levy rate times the net-emission gap;
net positions sum to compensation less levy due; compensation above
levy due is a net recipient in the stated sense. -/
theorem two_emitter_incidence (c : ExternalitySystem) :
    (levyDue c =
      levyDueOf c.levyRate
          (netEmissionOf c.emission1 c.abatement1) +
        levyDueOf c.levyRate
          (netEmissionOf c.emission2 c.abatement2)) ∧
    (levyDueOf c.levyRate
          (netEmissionOf c.emission1 c.abatement1) -
        levyDueOf c.levyRate
          (netEmissionOf c.emission2 c.abatement2) =
      c.levyRate * (netEmissionOf c.emission1 c.abatement1 -
        netEmissionOf c.emission2 c.abatement2)) ∧
    (∀ compensation₁ : ℝ, ∀ compensation₂ : ℝ,
      (compensation₁ - levyDueOf c.levyRate
          (netEmissionOf c.emission1 c.abatement1)) +
        (compensation₂ - levyDueOf c.levyRate
          (netEmissionOf c.emission2 c.abatement2)) =
      (compensation₁ + compensation₂) - levyDue c) ∧
    (∀ compensation : ℝ, ∀ netEmissions : ℝ,
      levyDueOf c.levyRate netEmissions < compensation →
      0 < compensation - levyDueOf c.levyRate netEmissions) ∧
    (∀ compensation : ℝ, ∀ netEmissions : ℝ,
      compensation < levyDueOf c.levyRate netEmissions →
      compensation - levyDueOf c.levyRate netEmissions < 0) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · unfold levyDue levyDueOf totalNetEmissions
    ring
  · unfold levyDueOf
    ring
  · intro compensation₁ compensation₂
    unfold levyDue levyDueOf totalNetEmissions
    ring
  · intro compensation netEmissions hnet
    linarith
  · intro compensation netEmissions hnet
    linarith

#print axioms ExternalitiesAndCommonResources.two_emitter_incidence

/-- **Externality stabilisation.** Extra emissions raise damage by
exactly damage per unit times the extra amount; extra abatement at
the damage rate lowers levy due by exactly damage per unit times the
extra abatement; a harvest shock within the stated bound leaves the
next stock non-negative. -/
theorem externality_stabilisation (c : ExternalitySystem) :
    (∀ extra : ℝ,
      damageOf c.damagePerUnit (totalEmissions c + extra) =
        damageOf c.damagePerUnit (totalEmissions c) +
          c.damagePerUnit * extra) ∧
    (∀ extra : ℝ,
      levyDueOf c.damagePerUnit (totalNetEmissions c - extra) =
        netDamage c - c.damagePerUnit * extra) ∧
    (∀ shock : ℝ,
      shock ≤ c.commonStock + c.sustainableYield - totalHarvest c →
      0 ≤ stockNext c - shock) ∧
    (∀ extra : ℝ, extra ≤ c.sustainableYield - totalHarvest c →
      c.commonStock ≤ stockNextOf c.commonStock c.sustainableYield
        (totalHarvest c + extra)) ∧
    (∀ extra : ℝ, 0 ≤ extra → 0 ≤ c.damagePerUnit →
      damageOf c.damagePerUnit (totalEmissions c) ≤
        damageOf c.damagePerUnit (totalEmissions c + extra)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro extra
    unfold damageOf
    ring
  · intro extra
    unfold levyDueOf netDamage damageOf
    ring
  · intro shock hshock
    unfold stockNext stockNextOf
    linarith
  · intro extra hextra
    unfold stockNextOf
    linarith
  · intro extra hextra hrate
    unfold damageOf
    exact mul_le_mul_of_nonneg_left (by linarith) hrate

#print axioms ExternalitiesAndCommonResources.externality_stabilisation

/-- **Headline: externalities and common resources.** Levy at the
damage rate equals net damage; harvest within yield, and quota within
yield with harvest within quota, keep the stock from falling; users
within capacity cost nothing in congestion; restoration and monitoring
within levy revenue leave a non-negative residual; the stock identity
holds. -/
theorem externalities_and_common_resources (c : ExternalitySystem) :
    (c.levyRate = c.damagePerUnit → levyDue c = netDamage c) ∧
    (totalHarvest c ≤ c.sustainableYield →
      c.commonStock ≤ stockNext c) ∧
    (c.harvest1 ≤ quota1 c → c.harvest2 ≤ quota2 c →
      c.quotaTotal ≤ c.sustainableYield →
      c.commonStock ≤ stockNext c) ∧
    (c.congestionUsers ≤ c.congestionCapacity →
      congestionCost c = 0) ∧
    (c.restorationSpending + c.monitoringCost ≤ levyDue c →
      0 ≤ residual c) ∧
    (stockNext c =
      c.commonStock + c.sustainableYield - totalHarvest c) ∧
    (quota1 c + quota2 c = c.quotaTotal) ∧
    (totalNetEmissions c =
      totalEmissions c - totalAbatement c) := by
  have hpigou := pigouvian_internalisation c
  have hsustain := sustainable_harvest_threshold c
  have hquota := quota_allocation c
  have hcongestion := congestion_cost c
  have hrestore := compensation_and_restoration c
  have hstock := common_stock_dynamics c
  have habate := abatement_and_net_emissions c
  refine ⟨hpigou.2.1, fun hwithin : totalHarvest c ≤
      c.sustainableYield => hsustain.1.2 hwithin,
    hquota.2.2.2.1, ?_,
    fun hclaims : c.restorationSpending + c.monitoringCost ≤
        levyDue c => hrestore.1.2 hclaims,
    hstock.1, hquota.1, habate.1⟩
  intro husers
  unfold congestionCost
  exact hcongestion.2.1 c.congestionUsers husers

#print axioms ExternalitiesAndCommonResources.externalities_and_common_resources

/-- **NEGATIVE: a zero levy internalises nothing.** Net emissions `90`
at damage per unit `2` impose damage `180`; a zero levy rate collects
`0`, leaving the whole `180` uninternalised. -/
theorem zero_levy_NEGATIVE :
    (damageOf 2 90 = 180) ∧
    (levyDueOf 0 90 = 0) ∧
    (damageOf 2 90 - levyDueOf 0 90 = 180) ∧
    (levyDueOf 0 90 < damageOf 2 90) ∧
    (∀ netEmissions : ℝ, levyDueOf 0 netEmissions = 0) ∧
    (∀ rate : ℝ, ∀ netEmissions : ℝ, 0 < rate →
      0 < netEmissions → 0 < levyDueOf rate netEmissions) := by
  refine ⟨by norm_num [damageOf], by norm_num [levyDueOf],
    by norm_num [damageOf, levyDueOf],
    by norm_num [damageOf, levyDueOf], ?_, ?_⟩
  · intro netEmissions
    unfold levyDueOf
    ring
  · intro rate netEmissions hrate hnet
    unfold levyDueOf
    exact mul_pos hrate hnet

#print axioms ExternalitiesAndCommonResources.zero_levy_NEGATIVE

/-- **NEGATIVE: over-harvest exhausts the common stock.** Stock
`1000`, yield `120`, harvest `1200` drives the next stock to `-80`;
harvest exceeds stock plus yield by `80`. -/
theorem overharvest_NEGATIVE :
    (stockNextOf 1000 120 1200 = -80) ∧
    (stockNextOf 1000 120 1200 < 0) ∧
    ((1000 : ℝ) + 120 = 1120) ∧
    ((1200 : ℝ) - (1000 + 120) = 80) ∧
    (∀ stock : ℝ, ∀ yieldAmount : ℝ, ∀ harvest : ℝ,
      stock + yieldAmount < harvest →
      stockNextOf stock yieldAmount harvest < 0) ∧
    (stockNextOf 1000 120 120 = 1000) := by
  refine ⟨by norm_num [stockNextOf], by norm_num [stockNextOf],
    by norm_num, by norm_num, ?_, by norm_num [stockNextOf]⟩
  intro stock yieldAmount harvest habove
  unfold stockNextOf
  linarith

#print axioms ExternalitiesAndCommonResources.overharvest_NEGATIVE

/-- **NEGATIVE: congestion beyond capacity can outrun the fund.**
`160` users against capacity `100` give excess `60`; at cost `3` per
excess user congestion cost is `180`, above levy revenue `150` in the
stated comparison. -/
theorem congestion_NEGATIVE :
    (congestionExcessOf 160 100 = 60) ∧
    (congestionCostOf 3 160 100 = 180) ∧
    ((150 : ℝ) < congestionCostOf 3 160 100) ∧
    (congestionCostOf 3 160 100 - 150 = 30) ∧
    (congestionCostOf 3 100 100 = 0) ∧
    (∀ users : ℝ, ∀ capacity : ℝ, capacity < users →
      0 < congestionExcessOf users capacity) := by
  refine ⟨by norm_num [congestionExcessOf],
    by norm_num [congestionCostOf, congestionExcessOf],
    by norm_num [congestionCostOf, congestionExcessOf],
    by norm_num [congestionCostOf, congestionExcessOf],
    by norm_num [congestionCostOf, congestionExcessOf], ?_⟩
  intro users capacity habove
  unfold congestionExcessOf
  exact lt_max_of_lt_left (by linarith)

#print axioms ExternalitiesAndCommonResources.congestion_NEGATIVE

/-- **NEGATIVE: a fine below the gain does not deter.** A violation
gaining `50` with fine rate `4` on violation `10` risks a fine of
`40`, below the gain by `10`; deterrence in the stated sense fails. -/
theorem weak_enforcement_NEGATIVE :
    ((4 : ℝ) * 10 = 40) ∧
    ((4 : ℝ) * 10 < 50) ∧
    ((50 : ℝ) - 4 * 10 = 10) ∧
    (¬ (50 : ℝ) < 4 * 10) ∧
    (∀ gain : ℝ, ∀ fine : ℝ, fine ≤ gain → ¬ gain < fine) ∧
    ((6 : ℝ) * 10 = 60 ∧ (50 : ℝ) < 6 * 10) := by
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num,
    ?_, by norm_num⟩
  intro gain fine hfine
  exact not_lt.2 hfine

#print axioms ExternalitiesAndCommonResources.weak_enforcement_NEGATIVE

/-- **Cited landed legs.** Stage 1087: levy with equal transfer keeps
total income and shrinks gaps, and transfers plus infrastructure spend
exactly the levy. Stage 432: pro-rata and equal payout rules each pay
exactly the total, and pro-rata rewards a larger stake. Stage 815: a
bottleneck quantity is at most each input, and more of a non-binding
input leaves it unchanged. -/
theorem cited_externality_legs {ι : Type} [Fintype ι] [Nonempty ι]
    {H : Type} [Fintype H] [Nonempty H] :
    (∀ τ : ℝ, ∀ y : ι → ℝ,
      ∑ i : ι, TaxRedistribution.post τ y i = ∑ i : ι, y i) ∧
    (∀ τ : ℝ, ∀ y : ι → ℝ, ∀ i : ι, ∀ j : ι,
      TaxRedistribution.post τ y i - TaxRedistribution.post τ y j =
        (1 - τ) * (y i - y j)) ∧
    (∀ σ : ℝ, ∀ τ : ℝ, ∀ Y : ℝ,
      (1 - σ) * τ * Y + σ * τ * Y = τ * Y) ∧
    (∀ T : ℝ, ∀ x : H → ℝ, (∑ i : H, x i = 1) →
      ∑ i : H, GovernanceWelfare.proRata T x i = T) ∧
    (∀ T : ℝ,
      ∑ i : H, GovernanceWelfare.equalRule T i = T) ∧
    (∀ T : ℝ, 0 < T → ∀ x : H → ℝ, ∀ x' : H → ℝ, ∀ i : H,
      x i < x' i →
      GovernanceWelfare.proRata T x i <
        GovernanceWelfare.proRata T x' i) ∧
    (∀ Hq : ℝ, ∀ Eg : ℝ, ∀ e : ℝ, ∀ C : ℝ, ∀ N : ℝ, ∀ Dm : ℝ,
      EnergyAllocation.Q Hq Eg e C N Dm ≤ Hq ∧
        EnergyAllocation.Q Hq Eg e C N Dm ≤ Eg / e ∧
        EnergyAllocation.Q Hq Eg e C N Dm ≤ C ∧
        EnergyAllocation.Q Hq Eg e C N Dm ≤ N ∧
        EnergyAllocation.Q Hq Eg e C N Dm ≤ Dm) ∧
    (∀ Hq : ℝ, ∀ Eg : ℝ, ∀ Eg' : ℝ, ∀ e : ℝ, ∀ C : ℝ, ∀ N : ℝ,
      ∀ Dm : ℝ, 0 < e →
      EnergyAllocation.Q Hq Eg e C N Dm < Eg / e → Eg ≤ Eg' →
      EnergyAllocation.Q Hq Eg' e C N Dm =
        EnergyAllocation.Q Hq Eg e C N Dm) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro τ y
    exact TaxRedistribution.post_total (ι := ι) τ y
  · intro τ y i j
    exact TaxRedistribution.post_gap (ι := ι) τ y i j
  · intro σ τ Y
    exact TaxRedistribution.infrastructure_budget σ τ Y
  · intro T x hx
    exact GovernanceWelfare.proRata_sum (H := H) T hx
  · intro T
    exact GovernanceWelfare.equalRule_sum (H := H) T
  · intro T hT x x' i hstake
    exact GovernanceWelfare.pro_rata_incentive (H := H) (T := T) hT
      (x := x) (x' := x') (i := i) hstake
  · intro Hq Eg e C N Dm
    exact EnergyAllocation.q_le Hq Eg e C N Dm
  · intro Hq Eg Eg' e C N Dm he hb hle
    exact EnergyAllocation.more_energy_useless (H := Hq) (Eg := Eg)
      (Eg' := Eg') (e := e) (C := C) (N := N) (Dm := Dm) he hb hle

#print axioms ExternalitiesAndCommonResources.cited_externality_legs

/-- **Concrete witness.** Emissions `80` and `60`, total `140`, gross
damage `280`; abatement `30` and `20`, net `50` and `40`, total net
`90`, net damage `180`, abatement cost `50`, levy due `180`; stock
`1000`, yield `120`, harvest `120`, next stock `1000`; excess `30`,
congestion cost `90`; quotas `54` and `36`; residual `95`; fine
`40`. -/
theorem witness_concrete :
    (totalEmissions witnessSystem = 140) ∧
    (damageOf witnessSystem.damagePerUnit
      (totalEmissions witnessSystem) = 280) ∧
    (netEmissionOf witnessSystem.emission1
      witnessSystem.abatement1 = 50) ∧
    (netEmissionOf witnessSystem.emission2
      witnessSystem.abatement2 = 40) ∧
    (totalNetEmissions witnessSystem = 90) ∧
    (netDamage witnessSystem = 180) ∧
    (abatementCost witnessSystem = 50) ∧
    (levyDue witnessSystem = 180) ∧
    (levyDue witnessSystem = netDamage witnessSystem) ∧
    (totalHarvest witnessSystem = 120) ∧
    (stockNext witnessSystem = 1000) ∧
    (stockNext witnessSystem = witnessSystem.commonStock) ∧
    (congestionExcessOf witnessSystem.congestionUsers
      witnessSystem.congestionCapacity = 30) ∧
    (congestionCost witnessSystem = 90) ∧
    (quota1 witnessSystem = 54) ∧
    (quota2 witnessSystem = 36) ∧
    (quota1 witnessSystem + quota2 witnessSystem =
      witnessSystem.quotaTotal) ∧
    (residual witnessSystem = 95) ∧
    (fineDue witnessSystem = 40) ∧
    (0 < residual witnessSystem) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [totalEmissions, damageOf, netEmissionOf,
      totalNetEmissions, netDamage, abatementCost, totalAbatement,
      levyDue, levyDueOf, totalHarvest, stockNext, stockNextOf,
      congestionExcessOf, congestionCost, congestionCostOf, quota1,
      quota2, residual, fineDue, witnessSystem]

#print axioms ExternalitiesAndCommonResources.witness_concrete

end

end ExternalitiesAndCommonResources
