/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import TaxRedistribution
import GovernanceWelfare
import SelfReproduction

/-!
# Public goods and collective investment (Stage 1397)

Roadmap 1367--1416, Milestone 17 (1397--1401), Stage 1397, opening the
public-economics and ecological-constraints milestone: public
infrastructure, shared productive assets and collective investment
decisions. The landed base already has the fiscal and distributional
pieces separately: a flat levy funding an equal transfer keeps total
income unchanged and shrinks every income gap, and a share of that levy
funds common infrastructure with transfers plus infrastructure spending
exactly the levy (`TaxRedistribution.post_total`, `post_gap`,
`infrastructure_budget`, Stage 1087); pro-rata and equal payout rules
each pay out exactly the total, pro-rata rewards a larger stake and
equal split does not (`GovernanceWelfare.proRata_sum`, `equalRule_sum`,
`pro_rata_incentive`, `equal_no_incentive`, Stage 432); and a productive
technology serves any non-negative final demand and reproduces itself at
that stock, with the one-good steady stock as its scalar shadow
(`SelfReproduction.leontief_solution`, `one_good_stock`, Stages
872--877). What no landed stage joins is the collective-investment
question in one economy: when do voluntary contributions fund a shared
project whose benefits are non-rival, when is provision socially
worthwhile even though no single beneficiary will fund it alone, how
does the public capital stock reproduce once built, what do congestion,
matching grants and provision thresholds do to the funding condition,
and where are the boundaries -- free riding, congestion, unfunded
maintenance, non-pivotal contribution -- at which collective investment
fails? This stage builds that join.

The restricted layer is one economy with one shared project and one
public capital stock. Two contributors stand for the contributing
population: their contributions sum against the project cost, their
benefits sum against the same cost, and each net benefit is benefit less
contribution. The public stock depreciates, collective investment adds
to it, and the service flow is an output coefficient times the stock
less a congestion charge per user. A matching rate multiplies
contributions, an external grant adds to collective funds, a provision
threshold gates the project, and a maintenance reserve absorbs shocks
to upkeep.

**Results.**

* `provision_threshold`: the funding gap is zero exactly when total
  contributions cover the project cost and positive exactly when they
  do not; when short, contributions plus the gap equal the cost
  exactly, and any extra contribution reduces the gap by at most that
  extra amount.
* `samuelson_condition`: total benefit covers the cost exactly when the
  social surplus is non-negative; provision is worthwhile with a
  strictly positive surplus exactly when total benefit strictly exceeds
  cost; if each benefit alone is below cost while the sum is above it,
  provision is worthwhile although no single beneficiary gains by
  funding the whole project alone.
* `free_rider_and_pivotality`: a contributor is pivotal exactly when
  the other contribution alone falls short of cost while the total
  covers it; a non-contributor with positive benefit has strictly
  positive net benefit exactly when the project is funded by the other;
  raising one contribution by an amount raises the total by exactly
  that amount and lowers that contributor's net benefit by exactly that
  amount.
* `public_capital_reproduction`: next public stock is at least the
  stock exactly when collective investment covers the replacement need,
  equal exactly at equality, and below it by exactly the shortfall when
  investment falls short; investment covering replacement plus upkeep
  leaves the stock non-declining with upkeep funded.
* `service_and_congestion`: gross service is the coefficient times the
  stock and is monotone in the stock at a non-negative coefficient; net
  service is positive exactly when gross service exceeds the congestion
  charge, meets a minimum service level exactly at the stated bound,
  and falls by exactly the congestion rate per extra user.
* `collective_budget`: collective funds are contributions plus the
  external grant; funds cover collective investment plus upkeep exactly
  when the residual is non-negative; the allocation identity
  investment plus upkeep plus residual equals funds for every residual
  defined that way, so no outside inflow beyond the grant is needed
  exactly there.
* `matching_grant`: matched funds are one plus the matching rate times
  contributions; matched funds cover the cost exactly when
  contributions cover cost over one plus the rate, at a rate above
  minus one; a positive matching rate strictly lowers the contribution
  needed for a positive cost, and matching never reduces funds at a
  non-negative rate and non-negative contributions.
* `threshold_provision`: provision proceeds exactly when contributions
  reach the provision threshold; below the threshold the shortfall to
  the threshold is positive and contributions plus that shortfall equal
  the threshold; a threshold at or above cost makes threshold provision
  imply full funding.
* `benefit_incidence`: the two net benefits sum to total benefit less
  total contribution; equal contributions leave the net-benefit gap
  equal to the benefit gap; benefit-proportional contributions at a
  common share of benefit leave each net benefit the same fraction of
  benefit and sum to that fraction of total benefit.
* `maintenance_reserve`: the reserve after a shock is non-negative
  exactly when the shock is within the reserve; reserve plus one
  replenishment flow restores the stock exactly when the shock is
  within that flow; a shock within both reserve and collective residual
  is absorbed by either.
* `nonrivalry_and_scale`: the same net service flow is available to
  each user, so two users together receive twice the flow while the
  stock is unchanged; per-capita cost falls as population rises at a
  fixed positive cost; per-capita stock times population returns the
  stock at positive population; capacity headroom is non-negative
  exactly when the stock is within capacity.
* `public_goods_and_collective_investment` (headline): contributions
  covering cost close the funding gap, total benefit covering cost
  gives a non-negative social surplus, investment covering replacement
  reproduces the public stock, matched funds cover cost at the lowered
  contribution threshold, threshold provision at or above cost implies
  full funding, and a shock within the maintenance reserve leaves it
  non-negative.
* `free_rider_NEGATIVE` (NEGATIVE): benefits `70` and `70` exceed cost
  `100` jointly with surplus `40`, yet contributions `30` and `30` leave
  a funding gap of `40`, and neither benefit alone covers the cost.
  Socially worthwhile provision fails under voluntary contribution.
* `congestion_NEGATIVE` (NEGATIVE): a stock of `400` at coefficient
  `1 / 2` yields gross service `200`; at congestion rate `1 / 4`, users
  `80` leave net service `180`, but users `900` drive net service to
  `-25`. A non-rival asset becomes rival through congestion.
* `unfunded_maintenance_NEGATIVE` (NEGATIVE): a stock of `400`
  depreciating at `1 / 10` needs `40` of replacement; collective
  investment of `25` lets the stock fall to `385`, short by exactly
  `15`, even though the project was built. Building is not maintaining.
* `nonpivotal_contribution_NEGATIVE` (NEGATIVE): with the other
  contribution `120` already above cost `100`, an own contribution of
  `10` is not pivotal, the funding gap is zero with or without it, and
  the contributor's net benefit falls by exactly the contribution.
  Where provision is already assured, voluntary contribution is a pure
  private cost in this layer.
* `cited_collective_legs`: landed legs cited whole -- levy-funded
  transfers and infrastructure (Stage 1087), pro-rata and equal payout
  totals with their incentive contrast (Stage 432), productive
  technology serving non-negative demand and the one-good steady stock
  (Stages 872--877).
* `witness_concrete`: population `100`; contributions `60` and `50`,
  total `110` against cost `100`, funding gap `0`; benefits `80` and
  `70`, total `150`, social surplus `50`, net benefits `20` each;
  public stock `400`, depreciation `1 / 10`, replacement need `40`,
  collective investment `50`, next stock `410`; upkeep `30`, external
  grant `20`, collective funds `130`, residual `50`; service
  coefficient `1 / 2`, gross service `200`, congestion rate `1 / 4`,
  users `80`, net service `180` against minimum service `150`;
  matching rate `1 / 4`, matched funds `275 / 2`; provision threshold
  `100`; maintenance reserve `90`, shock `50`, reserve after `40`;
  capacity `500`, headroom `100`; per-capita cost `1`, per-capita
  stock `4`.

**Supplied:** population, two contributions, two benefits, project
cost, public stock, depreciation rate, collective investment, upkeep,
service coefficient, congestion rate, users, matching rate, provision
threshold, maintenance reserve, shock, external grant, capacity,
minimum service.
**Derived:** total contribution and benefit, social surplus, funding
gap, net benefits, pivotality, next public stock, replacement need,
gross and net service, collective funds and residual, matched funds and
lowered threshold, threshold shortfall, reserve after shock,
per-capita cost and stock, capacity headroom, and all four NEGATIVEs.

**Built on.** `TaxRedistribution` (Stage 1087), `GovernanceWelfare`
(432), `SelfReproduction` (872--877), cited as proved there, not
re-derived. Neighbouring Milestone 17 stages 1398--1401 and the
Milestone 16 capstone 1396 are prose-cited only, not imported.

**Status: PARTIAL.** The collective-investment arithmetic is complete
as stated for two contributors, one project and one public stock. Not
yet joined: many heterogeneous contributors and the strategic game
among them, endogenous benefit valuation and willingness to pay,
optimal provision and Lindahl-type pricing, voting and constitutional
choice over the project, congestion as a function of the stock itself,
externalities and common resources (Stage 1399), ecological stocks
(1400), intergenerational incidence (1401), the fiscal system that
funds the grant and the matching rate (1398), join to landed GE.

**Not claimed.** Benefits and contributions are supplied numbers, not
measured valuations or predicted behaviour; the Samuelson comparison
here is a two-beneficiary accounting test, not an optimality theorem
for a real public good; matching and thresholds are funding arithmetic,
not evidence that any real mechanism elicits contribution; no number
about any real economy, project or population.
-/

namespace PublicGoodsAndCollectiveInvestment

noncomputable section

/-- One economy with one shared project, two contributors and one public
capital stock. Each field on its own line with its own type. -/
structure CollectiveSystem where
  population : ℝ
  contribution1 : ℝ
  contribution2 : ℝ
  benefit1 : ℝ
  benefit2 : ℝ
  projectCost : ℝ
  publicStock : ℝ
  depreciationRate : ℝ
  collectiveInvestment : ℝ
  upkeep : ℝ
  serviceCoefficient : ℝ
  congestionRate : ℝ
  users : ℝ
  matchingRate : ℝ
  provisionThreshold : ℝ
  maintenanceReserve : ℝ
  shockSize : ℝ
  externalGrant : ℝ
  capacity : ℝ
  minimumService : ℝ

#print axioms PublicGoodsAndCollectiveInvestment.CollectiveSystem

/-- Funding gap: project cost above total contributions, floored at
zero. -/
def fundingGapOf (cost : ℝ) (total : ℝ) : ℝ :=
  max (cost - total) 0

#print axioms PublicGoodsAndCollectiveInvestment.fundingGapOf

/-- Next public stock: undepreciated stock plus collective
investment. -/
def nextPublicStockOf (depreciation : ℝ) (stock : ℝ)
    (investment : ℝ) : ℝ :=
  (1 - depreciation) * stock + investment

#print axioms PublicGoodsAndCollectiveInvestment.nextPublicStockOf

/-- Replacement need: depreciation rate times the public stock. -/
def replacementNeedOf (depreciation : ℝ) (stock : ℝ) : ℝ :=
  depreciation * stock

#print axioms PublicGoodsAndCollectiveInvestment.replacementNeedOf

/-- Gross service flow from the public stock. -/
def grossServiceOf (coefficient : ℝ) (stock : ℝ) : ℝ :=
  coefficient * stock

#print axioms PublicGoodsAndCollectiveInvestment.grossServiceOf

/-- Net service flow: gross service less the congestion charge. -/
def netServiceOf (coefficient : ℝ) (stock : ℝ) (congestion : ℝ)
    (users : ℝ) : ℝ :=
  coefficient * stock - congestion * users

#print axioms PublicGoodsAndCollectiveInvestment.netServiceOf

/-- Net benefit of one beneficiary: benefit less contribution. -/
def netBenefitOf (benefit : ℝ) (contribution : ℝ) : ℝ :=
  benefit - contribution

#print axioms PublicGoodsAndCollectiveInvestment.netBenefitOf

/-- Matched funds at a matching rate on total contributions. -/
def effectiveFundsOf (matching : ℝ) (total : ℝ) : ℝ :=
  (1 + matching) * total

#print axioms PublicGoodsAndCollectiveInvestment.effectiveFundsOf

/-- Per-capita amount: total over population. -/
def perCapitaOf (total : ℝ) (population : ℝ) : ℝ :=
  total / population

#print axioms PublicGoodsAndCollectiveInvestment.perCapitaOf

/-- Total contributions of the two contributors. -/
def totalContribution (c : CollectiveSystem) : ℝ :=
  c.contribution1 + c.contribution2

#print axioms PublicGoodsAndCollectiveInvestment.totalContribution

/-- Total benefit of the two beneficiaries. -/
def totalBenefit (c : CollectiveSystem) : ℝ :=
  c.benefit1 + c.benefit2

#print axioms PublicGoodsAndCollectiveInvestment.totalBenefit

/-- Social surplus: total benefit less project cost. -/
def socialSurplus (c : CollectiveSystem) : ℝ :=
  totalBenefit c - c.projectCost

#print axioms PublicGoodsAndCollectiveInvestment.socialSurplus

/-- The system's funding gap. -/
def fundingGap (c : CollectiveSystem) : ℝ :=
  fundingGapOf c.projectCost (totalContribution c)

#print axioms PublicGoodsAndCollectiveInvestment.fundingGap

/-- The system's next public stock. -/
def nextPublicStock (c : CollectiveSystem) : ℝ :=
  nextPublicStockOf c.depreciationRate c.publicStock
    c.collectiveInvestment

#print axioms PublicGoodsAndCollectiveInvestment.nextPublicStock

/-- The system's replacement need. -/
def replacementNeed (c : CollectiveSystem) : ℝ :=
  replacementNeedOf c.depreciationRate c.publicStock

#print axioms PublicGoodsAndCollectiveInvestment.replacementNeed

/-- The system's net service flow. -/
def netService (c : CollectiveSystem) : ℝ :=
  netServiceOf c.serviceCoefficient c.publicStock c.congestionRate c.users

#print axioms PublicGoodsAndCollectiveInvestment.netService

/-- Collective funds: contributions plus the external grant. -/
def collectiveFunds (c : CollectiveSystem) : ℝ :=
  totalContribution c + c.externalGrant

#print axioms PublicGoodsAndCollectiveInvestment.collectiveFunds

/-- Collective residual after investment and upkeep. -/
def collectiveResidual (c : CollectiveSystem) : ℝ :=
  collectiveFunds c - c.collectiveInvestment - c.upkeep

#print axioms PublicGoodsAndCollectiveInvestment.collectiveResidual

/-- The concrete witness system. -/
def witnessSystem : CollectiveSystem where
  population := 100
  contribution1 := 60
  contribution2 := 50
  benefit1 := 80
  benefit2 := 70
  projectCost := 100
  publicStock := 400
  depreciationRate := 1 / 10
  collectiveInvestment := 50
  upkeep := 30
  serviceCoefficient := 1 / 2
  congestionRate := 1 / 4
  users := 80
  matchingRate := 1 / 4
  provisionThreshold := 100
  maintenanceReserve := 90
  shockSize := 50
  externalGrant := 20
  capacity := 500
  minimumService := 150

#print axioms PublicGoodsAndCollectiveInvestment.witnessSystem


/-- **Provision threshold.** The funding gap is zero exactly when total
contributions cover the project cost, positive exactly when they do
not; when short, contributions plus the gap equal the cost; an extra
contribution reduces the gap by at most that extra amount. -/
theorem provision_threshold (c : CollectiveSystem) :
    (fundingGap c = 0 ↔ c.projectCost ≤ totalContribution c) ∧
    (0 < fundingGap c ↔ totalContribution c < c.projectCost) ∧
    (totalContribution c ≤ c.projectCost →
      totalContribution c + fundingGap c = c.projectCost) ∧
    (∀ extra : ℝ, 0 ≤ extra →
      fundingGapOf c.projectCost (totalContribution c + extra) ≤
        fundingGap c) ∧
    (∀ extra : ℝ, 0 ≤ extra →
      fundingGap c - extra ≤
        fundingGapOf c.projectCost (totalContribution c + extra)) := by
  have hgap : ∀ cost : ℝ, ∀ total : ℝ,
      fundingGapOf cost total = 0 ↔ cost ≤ total := by
    intro cost total
    unfold fundingGapOf
    constructor
    · intro h
      by_contra hcon
      have hlt : total < cost := lt_of_not_ge hcon
      rw [max_eq_left (by linarith : (0 : ℝ) ≤ cost - total)] at h
      linarith
    · intro h
      exact max_eq_right (by linarith : cost - total ≤ 0)
  refine ⟨hgap c.projectCost (totalContribution c), ?_, ?_, ?_, ?_⟩
  · unfold fundingGap fundingGapOf
    constructor
    · intro h
      by_contra hcon
      have hle : c.projectCost ≤ totalContribution c := le_of_not_gt hcon
      rw [max_eq_right (by linarith :
        c.projectCost - totalContribution c ≤ 0)] at h
      exact lt_irrefl 0 h
    · intro h
      rw [max_eq_left (by linarith :
        (0 : ℝ) ≤ c.projectCost - totalContribution c)]
      linarith
  · intro hshort
    unfold fundingGap fundingGapOf
    rw [max_eq_left (by linarith :
      (0 : ℝ) ≤ c.projectCost - totalContribution c)]
    ring
  · intro extra hextra
    unfold fundingGap fundingGapOf
    exact max_le_max (by linarith) le_rfl
  · intro extra hextra
    unfold fundingGap fundingGapOf
    rcases le_total (c.projectCost - totalContribution c) 0 with h | h
    · rw [max_eq_right h]
      have hmax : (0 : ℝ) ≤ max
          (c.projectCost - (totalContribution c + extra)) 0 :=
        le_max_right _ _
      linarith
    · rw [max_eq_left h]
      have hmax : c.projectCost - (totalContribution c + extra) ≤ max
          (c.projectCost - (totalContribution c + extra)) 0 :=
        le_max_left _ _
      linarith

#print axioms PublicGoodsAndCollectiveInvestment.provision_threshold

/-- **Samuelson condition, two beneficiaries.** Total benefit covers the
cost exactly when social surplus is non-negative, strictly exceeds it
exactly when surplus is positive; each benefit below cost with the sum
above cost gives worthwhile provision that neither beneficiary gains by
funding alone. -/
theorem samuelson_condition (c : CollectiveSystem) :
    (c.projectCost ≤ totalBenefit c ↔ 0 ≤ socialSurplus c) ∧
    (c.projectCost < totalBenefit c ↔ 0 < socialSurplus c) ∧
    (socialSurplus c = totalBenefit c - c.projectCost) ∧
    (c.benefit1 < c.projectCost → c.benefit2 < c.projectCost →
      c.projectCost < totalBenefit c →
      0 < socialSurplus c ∧
      netBenefitOf c.benefit1 c.projectCost < 0 ∧
      netBenefitOf c.benefit2 c.projectCost < 0) ∧
    (∀ share : ℝ, c.projectCost ≤ totalBenefit c →
      c.projectCost + share ≤ totalBenefit c + share) := by
  refine ⟨by unfold socialSurplus; constructor <;> intro h <;> linarith,
    by unfold socialSurplus; constructor <;> intro h <;> linarith,
    rfl, ?_, ?_⟩
  · intro h1 h2 hsum
    unfold socialSurplus netBenefitOf totalBenefit at *
    exact ⟨by linarith, by linarith, by linarith⟩
  · intro share hcover
    linarith

#print axioms PublicGoodsAndCollectiveInvestment.samuelson_condition

/-- **Free riding and pivotality.** The first contributor is pivotal
exactly when the second contribution alone falls short of cost while
the total covers it; a non-contributor with positive benefit gains
exactly when the other funds the project; raising one contribution
raises the total and lowers own net benefit by exactly that amount;
the second contribution covering cost alone closes the gap, and also
closes the joint gap when the first contribution is non-negative. -/
theorem free_rider_and_pivotality (c : CollectiveSystem) :
    ((c.contribution2 < c.projectCost ∧
        c.projectCost ≤ totalContribution c) ↔
      c.contribution2 < c.projectCost ∧
        c.projectCost - c.contribution2 ≤ c.contribution1) ∧
    (∀ benefit : ℝ, ∀ other : ℝ, 0 < benefit →
      c.projectCost ≤ other →
      0 < netBenefitOf benefit 0 ∧
      fundingGapOf c.projectCost other = 0) ∧
    (∀ extra : ℝ,
      (c.contribution1 + extra) + c.contribution2 =
        totalContribution c + extra) ∧
    (∀ extra : ℝ,
      netBenefitOf c.benefit1 (c.contribution1 + extra) =
        netBenefitOf c.benefit1 c.contribution1 - extra) ∧
    (c.projectCost ≤ c.contribution2 →
      (0 ≤ c.contribution1 →
        fundingGapOf c.projectCost (c.contribution1 + c.contribution2) = 0) ∧
      fundingGapOf c.projectCost c.contribution2 = 0) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · unfold totalContribution
    constructor <;> intro h <;> exact ⟨h.1, by linarith [h.2]⟩
  · intro benefit other hbenefit hother
    refine ⟨by unfold netBenefitOf; linarith, ?_⟩
    unfold fundingGapOf
    exact max_eq_right (by linarith : c.projectCost - other ≤ 0)
  · intro extra
    unfold totalContribution
    ring
  · intro extra
    unfold netBenefitOf
    ring
  · intro hother
    have hgap : ∀ total : ℝ, c.projectCost ≤ total →
        fundingGapOf c.projectCost total = 0 := by
      intro total htotal
      unfold fundingGapOf
      exact max_eq_right (by linarith : c.projectCost - total ≤ 0)
    exact ⟨fun hnonneg => hgap _ (by linarith), hgap _ hother⟩

#print axioms PublicGoodsAndCollectiveInvestment.free_rider_and_pivotality

/-- **Public capital reproduction.** Next public stock minus the stock
is collective investment minus replacement need; the stock is
non-declining exactly when investment covers replacement, unchanged
exactly at equality, and below by exactly the shortfall when short;
investment covering replacement plus non-negative upkeep leaves the
stock non-declining with the upkeep margin to spare. -/
theorem public_capital_reproduction (c : CollectiveSystem) :
    (nextPublicStock c - c.publicStock =
      c.collectiveInvestment - replacementNeed c) ∧
    (c.publicStock ≤ nextPublicStock c ↔
      replacementNeed c ≤ c.collectiveInvestment) ∧
    (nextPublicStock c = c.publicStock ↔
      c.collectiveInvestment = replacementNeed c) ∧
    (c.collectiveInvestment ≤ replacementNeed c →
      nextPublicStock c = c.publicStock -
        (replacementNeed c - c.collectiveInvestment)) ∧
    (replacementNeed c + c.upkeep ≤ c.collectiveInvestment →
      (0 ≤ c.upkeep → c.publicStock ≤ nextPublicStock c) ∧
      0 ≤ c.collectiveInvestment - replacementNeed c - c.upkeep) := by
  have hdiff : nextPublicStock c - c.publicStock =
      c.collectiveInvestment - replacementNeed c := by
    unfold nextPublicStock nextPublicStockOf replacementNeed
      replacementNeedOf
    ring
  refine ⟨hdiff, by constructor <;> intro h <;> linarith [hdiff],
    by constructor <;> intro h <;> linarith [hdiff], ?_, ?_⟩
  · intro hshort
    linarith [hdiff]
  · intro hcover
    exact ⟨fun hupkeep => by linarith [hdiff], by linarith⟩

#print axioms PublicGoodsAndCollectiveInvestment.public_capital_reproduction

/-- **Service and congestion.** Gross service is monotone in the stock
at a non-negative coefficient; net service is positive exactly when
gross service exceeds the congestion charge and meets the minimum
exactly at the stated bound; each extra user lowers net service by
exactly the congestion rate. -/
theorem service_and_congestion (c : CollectiveSystem) :
    (∀ stock₁ : ℝ, ∀ stock₂ : ℝ, stock₁ ≤ stock₂ →
      0 ≤ c.serviceCoefficient →
      grossServiceOf c.serviceCoefficient stock₁ ≤
        grossServiceOf c.serviceCoefficient stock₂) ∧
    (0 < netService c ↔
      c.congestionRate * c.users <
        grossServiceOf c.serviceCoefficient c.publicStock) ∧
    (c.minimumService ≤ netService c ↔
      c.minimumService + c.congestionRate * c.users ≤
        grossServiceOf c.serviceCoefficient c.publicStock) ∧
    (∀ extra : ℝ,
      netServiceOf c.serviceCoefficient c.publicStock c.congestionRate
          (c.users + extra) =
        netService c - c.congestionRate * extra) ∧
    (netService c = grossServiceOf c.serviceCoefficient c.publicStock -
      c.congestionRate * c.users) := by
  refine ⟨?_, ?_, ?_, ?_, rfl⟩
  · intro stock₁ stock₂ hle hcoeff
    unfold grossServiceOf
    exact mul_le_mul_of_nonneg_left hle hcoeff
  · unfold netService netServiceOf grossServiceOf
    constructor <;> intro h <;> linarith
  · unfold netService netServiceOf grossServiceOf
    constructor <;> intro h <;> linarith
  · intro extra
    unfold netService netServiceOf
    ring

#print axioms PublicGoodsAndCollectiveInvestment.service_and_congestion

/-- **Collective budget.** Collective funds cover collective investment
plus upkeep exactly when the residual is non-negative; investment plus
upkeep plus residual equals funds; funds are contributions plus grant,
so reproduction of the public stock is funded with no inflow beyond
the grant exactly there. -/
theorem collective_budget (c : CollectiveSystem) :
    (collectiveFunds c = totalContribution c + c.externalGrant) ∧
    (c.collectiveInvestment + c.upkeep ≤ collectiveFunds c ↔
      0 ≤ collectiveResidual c) ∧
    (c.collectiveInvestment + c.upkeep + collectiveResidual c =
      collectiveFunds c) ∧
    (replacementNeed c ≤ c.collectiveInvestment →
      c.collectiveInvestment + c.upkeep ≤ collectiveFunds c →
      c.publicStock ≤ nextPublicStock c ∧ 0 ≤ collectiveResidual c) ∧
    (∀ grant : ℝ, totalContribution c + grant =
      collectiveFunds c + (grant - c.externalGrant)) := by
  refine ⟨rfl, ?_, ?_, ?_, ?_⟩
  · unfold collectiveResidual
    constructor <;> intro h <;> linarith
  · unfold collectiveResidual
    ring
  · intro hreplace hfunds
    have hnext : c.publicStock ≤ nextPublicStock c :=
      (public_capital_reproduction c).2.1.2 hreplace
    exact ⟨hnext, by unfold collectiveResidual; linarith⟩
  · intro grant
    unfold collectiveFunds
    ring

#print axioms PublicGoodsAndCollectiveInvestment.collective_budget

/-- **Matching grant.** Matched funds cover the cost exactly when
contributions cover cost over one plus the matching rate, at a rate
above minus one; a positive rate strictly lowers the contribution
needed for a positive cost; matching never reduces funds at a
non-negative rate and non-negative contributions. -/
theorem matching_grant (c : CollectiveSystem) :
    (∀ total : ℝ, -1 < c.matchingRate →
      (c.projectCost ≤ effectiveFundsOf c.matchingRate total ↔
        c.projectCost / (1 + c.matchingRate) ≤ total)) ∧
    (0 < c.matchingRate → 0 < c.projectCost →
      c.projectCost / (1 + c.matchingRate) < c.projectCost) ∧
    (0 ≤ c.matchingRate → 0 ≤ totalContribution c →
      totalContribution c ≤
        effectiveFundsOf c.matchingRate (totalContribution c)) ∧
    (effectiveFundsOf c.matchingRate (totalContribution c) =
      totalContribution c + c.matchingRate * totalContribution c) ∧
    (∀ rate₁ : ℝ, ∀ rate₂ : ℝ, rate₁ ≤ rate₂ →
      0 ≤ totalContribution c →
      effectiveFundsOf rate₁ (totalContribution c) ≤
        effectiveFundsOf rate₂ (totalContribution c)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro total hrate
    unfold effectiveFundsOf
    rw [div_le_iff₀ (by linarith : (0 : ℝ) < 1 + c.matchingRate)]
    constructor <;> intro h <;>
      linarith [mul_comm total (1 + c.matchingRate)]
  · intro hrate hcost
    rw [div_lt_iff₀ (by linarith : (0 : ℝ) < 1 + c.matchingRate)]
    nlinarith [mul_pos hrate hcost]
  · intro hrate htotal
    unfold effectiveFundsOf
    nlinarith [mul_nonneg hrate htotal]
  · unfold effectiveFundsOf
    ring
  · intro rate₁ rate₂ hle htotal
    unfold effectiveFundsOf
    nlinarith [mul_nonneg (show (0 : ℝ) ≤ rate₂ - rate₁ by linarith)
      htotal]

#print axioms PublicGoodsAndCollectiveInvestment.matching_grant

/-- **Threshold provision.** Provision proceeds exactly when
contributions reach the threshold; below it the shortfall is positive
and contributions plus shortfall equal the threshold; a threshold at
or above cost makes threshold provision imply full funding with zero
gap. -/
theorem threshold_provision (c : CollectiveSystem) :
    (c.provisionThreshold ≤ totalContribution c ↔
      fundingGapOf c.provisionThreshold (totalContribution c) = 0) ∧
    (totalContribution c < c.provisionThreshold →
      0 < fundingGapOf c.provisionThreshold (totalContribution c) ∧
      totalContribution c +
          fundingGapOf c.provisionThreshold (totalContribution c) =
        c.provisionThreshold) ∧
    (c.projectCost ≤ c.provisionThreshold →
      c.provisionThreshold ≤ totalContribution c →
      c.projectCost ≤ totalContribution c ∧ fundingGap c = 0) ∧
    (c.provisionThreshold ≤ c.projectCost →
      c.projectCost ≤ totalContribution c →
      c.provisionThreshold ≤ totalContribution c) := by
  have hgap : ∀ target : ℝ, ∀ total : ℝ,
      fundingGapOf target total = 0 ↔ target ≤ total := by
    intro target total
    unfold fundingGapOf
    constructor
    · intro h
      by_contra hcon
      have hlt : total < target := lt_of_not_ge hcon
      rw [max_eq_left (by linarith : (0 : ℝ) ≤ target - total)] at h
      linarith
    · intro h
      exact max_eq_right (by linarith : target - total ≤ 0)
  refine ⟨(hgap c.provisionThreshold (totalContribution c)).symm, ?_,
    ?_, ?_⟩
  · intro hbelow
    unfold fundingGapOf
    rw [max_eq_left (by linarith :
      (0 : ℝ) ≤ c.provisionThreshold - totalContribution c)]
    exact ⟨by linarith, by ring⟩
  · intro hthreshold hreach
    exact ⟨le_trans hthreshold hreach,
      (hgap c.projectCost (totalContribution c)).2
        (le_trans hthreshold hreach)⟩
  · intro hthreshold hfunded
    exact le_trans hthreshold hfunded

#print axioms PublicGoodsAndCollectiveInvestment.threshold_provision

/-- **Benefit incidence.** Net benefits sum to total benefit less total
contribution; equal contributions leave the net-benefit gap equal to
the benefit gap; benefit-proportional contributions at a common share
leave each net benefit the complementary fraction of benefit. -/
theorem benefit_incidence (c : CollectiveSystem) :
    (netBenefitOf c.benefit1 c.contribution1 +
        netBenefitOf c.benefit2 c.contribution2 =
      totalBenefit c - totalContribution c) ∧
    (∀ equal : ℝ,
      netBenefitOf c.benefit1 equal - netBenefitOf c.benefit2 equal =
        c.benefit1 - c.benefit2) ∧
    (∀ share : ℝ,
      netBenefitOf c.benefit1 (share * c.benefit1) =
        (1 - share) * c.benefit1 ∧
      netBenefitOf c.benefit2 (share * c.benefit2) =
        (1 - share) * c.benefit2) ∧
    (∀ share : ℝ,
      netBenefitOf c.benefit1 (share * c.benefit1) +
          netBenefitOf c.benefit2 (share * c.benefit2) =
        (1 - share) * totalBenefit c) ∧
    (totalContribution c ≤ totalBenefit c →
      0 ≤ netBenefitOf c.benefit1 c.contribution1 +
        netBenefitOf c.benefit2 c.contribution2) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · unfold netBenefitOf totalBenefit totalContribution
    ring
  · intro equal
    unfold netBenefitOf
    ring
  · intro share
    unfold netBenefitOf
    exact ⟨by ring, by ring⟩
  · intro share
    unfold netBenefitOf totalBenefit
    ring
  · intro hcover
    unfold netBenefitOf totalBenefit totalContribution at *
    linarith

#print axioms PublicGoodsAndCollectiveInvestment.benefit_incidence

/-- **Maintenance reserve.** The reserve after a shock is non-negative
exactly when the shock is within the reserve; reserve after the shock
plus one replenishment flow restores the stock exactly when the shock
is within that flow; a shock within both reserve and residual is
absorbed by either. -/
theorem maintenance_reserve (c : CollectiveSystem) :
    (0 ≤ c.maintenanceReserve - c.shockSize ↔
      c.shockSize ≤ c.maintenanceReserve) ∧
    (∀ flow : ℝ,
      c.maintenanceReserve ≤
          c.maintenanceReserve - c.shockSize + flow ↔
        c.shockSize ≤ flow) ∧
    (c.shockSize ≤ c.maintenanceReserve →
      c.shockSize ≤ collectiveResidual c →
      0 ≤ c.maintenanceReserve - c.shockSize ∧
      0 ≤ collectiveResidual c - c.shockSize) ∧
    (∀ shock₁ : ℝ, ∀ shock₂ : ℝ,
      shock₁ + shock₂ ≤ c.maintenanceReserve →
      0 ≤ c.maintenanceReserve - shock₁ - shock₂) := by
  refine ⟨by constructor <;> intro h <;> linarith, ?_, ?_, ?_⟩
  · intro flow
    constructor <;> intro h <;> linarith
  · intro hreserve hresidual
    exact ⟨by linarith, by linarith⟩
  · intro shock₁ shock₂ htotal
    linarith

#print axioms PublicGoodsAndCollectiveInvestment.maintenance_reserve

/-- **Nonrivalry and scale.** The same net service flow is available to
each of two users, so together they receive twice the flow at an
unchanged stock; per-capita cost falls as population rises at fixed
positive cost; per-capita stock times population returns the stock;
headroom is non-negative exactly within capacity. -/
theorem nonrivalry_and_scale (c : CollectiveSystem) :
    (netService c + netService c = 2 * netService c) ∧
    (∀ population₁ : ℝ, ∀ population₂ : ℝ,
      0 < population₁ → population₁ < population₂ →
      0 < c.projectCost →
      perCapitaOf c.projectCost population₂ <
        perCapitaOf c.projectCost population₁) ∧
    (0 < c.population →
      perCapitaOf c.publicStock c.population * c.population =
        c.publicStock) ∧
    (0 ≤ c.capacity - c.publicStock ↔ c.publicStock ≤ c.capacity) ∧
    (∀ population : ℝ, 0 < population →
      perCapitaOf c.projectCost population * population =
        c.projectCost) := by
  refine ⟨by ring, ?_, ?_, by constructor <;> intro h <;> linarith, ?_⟩
  · intro population₁ population₂ hpop1 hpop hcost
    unfold perCapitaOf
    rw [div_lt_div_iff₀ (by linarith : (0 : ℝ) < population₂) hpop1]
    nlinarith [mul_pos hcost (show (0 : ℝ) < population₂ - population₁ by
      linarith)]
  · intro hpop
    unfold perCapitaOf
    field_simp
  · intro population hpop
    unfold perCapitaOf
    field_simp

#print axioms PublicGoodsAndCollectiveInvestment.nonrivalry_and_scale

/-- **Headline: public goods and collective investment.** Contributions
covering cost close the funding gap; total benefit covering cost gives
a non-negative social surplus; investment covering replacement
reproduces the public stock; matched funds cover cost at the lowered
contribution threshold; threshold provision at or above cost implies
full funding; a shock within the maintenance reserve leaves it
non-negative. -/
theorem public_goods_and_collective_investment (c : CollectiveSystem) :
    (c.projectCost ≤ totalContribution c → fundingGap c = 0) ∧
    (c.projectCost ≤ totalBenefit c → 0 ≤ socialSurplus c) ∧
    (replacementNeed c ≤ c.collectiveInvestment →
      c.publicStock ≤ nextPublicStock c) ∧
    (-1 < c.matchingRate →
      c.projectCost / (1 + c.matchingRate) ≤ totalContribution c →
      c.projectCost ≤
        effectiveFundsOf c.matchingRate (totalContribution c)) ∧
    (c.projectCost ≤ c.provisionThreshold →
      c.provisionThreshold ≤ totalContribution c →
      fundingGap c = 0) ∧
    (c.shockSize ≤ c.maintenanceReserve →
      0 ≤ c.maintenanceReserve - c.shockSize) ∧
    (c.minimumService + c.congestionRate * c.users ≤
        grossServiceOf c.serviceCoefficient c.publicStock →
      c.minimumService ≤ netService c) ∧
    (c.collectiveInvestment + c.upkeep ≤ collectiveFunds c →
      0 ≤ collectiveResidual c) := by
  have hprovision := provision_threshold c
  have hsamuelson := samuelson_condition c
  have hreproduce := public_capital_reproduction c
  have hmatching := matching_grant c
  have hthreshold := threshold_provision c
  have hservice := service_and_congestion c
  have hbudget := collective_budget c
  refine ⟨fun h : c.projectCost ≤ totalContribution c =>
      hprovision.1.2 h,
    fun h : c.projectCost ≤ totalBenefit c => hsamuelson.1.1 h,
    fun h : replacementNeed c ≤ c.collectiveInvestment =>
      hreproduce.2.1.2 h, ?_, ?_, ?_,
    fun h : c.minimumService + c.congestionRate * c.users ≤
        grossServiceOf c.serviceCoefficient c.publicStock =>
      hservice.2.2.1.2 h,
    fun h : c.collectiveInvestment + c.upkeep ≤ collectiveFunds c =>
      hbudget.2.1.1 h⟩
  · intro hrate htotal
    exact ((hmatching.1 (totalContribution c) hrate).2 htotal)
  · intro hthresholdcost hreach
    exact (hthreshold.2.2.1 hthresholdcost hreach).2
  · intro hshock
    linarith

#print axioms PublicGoodsAndCollectiveInvestment.public_goods_and_collective_investment

/-- **NEGATIVE: socially worthwhile provision fails voluntarily.**
Benefits `70` and `70` exceed cost `100` jointly with surplus `40`,
yet contributions `30` and `30` leave a funding gap of `40`, and
neither benefit alone covers the cost. -/
theorem free_rider_NEGATIVE :
    ((70 : ℝ) + 70 - 100 = 40) ∧
    (0 < (70 : ℝ) + 70 - 100) ∧
    (fundingGapOf 100 (30 + 30) = 40) ∧
    (0 < fundingGapOf 100 (30 + 30)) ∧
    (netBenefitOf 70 100 < 0) ∧
    (∀ benefit : ℝ, ∀ cost : ℝ, benefit < cost →
      netBenefitOf benefit cost < 0) := by
  refine ⟨by norm_num, by norm_num, by norm_num [fundingGapOf],
    by norm_num [fundingGapOf], by norm_num [netBenefitOf], ?_⟩
  intro benefit cost hbelow
  unfold netBenefitOf
  linarith

#print axioms PublicGoodsAndCollectiveInvestment.free_rider_NEGATIVE

/-- **NEGATIVE: congestion makes a non-rival asset rival.** A stock of
`400` at coefficient `1 / 2` yields gross service `200`; at congestion
rate `1 / 4`, users `80` leave net service `180`, but users `900`
drive net service to `-25`. -/
theorem congestion_NEGATIVE :
    (grossServiceOf (1 / 2) 400 = 200) ∧
    (netServiceOf (1 / 2) 400 (1 / 4) 80 = 180) ∧
    (0 < netServiceOf (1 / 2) 400 (1 / 4) 80) ∧
    (netServiceOf (1 / 2) 400 (1 / 4) 900 = -25) ∧
    (netServiceOf (1 / 2) 400 (1 / 4) 900 < 0) ∧
    ((200 : ℝ) / (1 / 4) = 800 ∧ (800 : ℝ) < 900) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [grossServiceOf, netServiceOf]

#print axioms PublicGoodsAndCollectiveInvestment.congestion_NEGATIVE

/-- **NEGATIVE: building is not maintaining.** A stock of `400`
depreciating at `1 / 10` needs `40` of replacement; collective
investment of `25` lets the stock fall to `385`, short by exactly
`15`. -/
theorem unfunded_maintenance_NEGATIVE :
    (replacementNeedOf (1 / 10) 400 = 40) ∧
    (nextPublicStockOf (1 / 10) 400 25 = 385) ∧
    (nextPublicStockOf (1 / 10) 400 25 < 400) ∧
    ((400 : ℝ) - nextPublicStockOf (1 / 10) 400 25 = 15) ∧
    ((40 : ℝ) - 25 = 15) ∧
    (∀ depreciation : ℝ, ∀ stock : ℝ, ∀ investment : ℝ,
      investment < replacementNeedOf depreciation stock →
      nextPublicStockOf depreciation stock investment < stock) := by
  refine ⟨by norm_num [replacementNeedOf],
    by norm_num [nextPublicStockOf], by norm_num [nextPublicStockOf],
    by norm_num [nextPublicStockOf], by norm_num, ?_⟩
  intro depreciation stock investment hshort
  unfold nextPublicStockOf replacementNeedOf at *
  linarith

#print axioms PublicGoodsAndCollectiveInvestment.unfunded_maintenance_NEGATIVE

/-- **NEGATIVE: non-pivotal contribution is a pure private cost.** With
the other contribution `120` already above cost `100`, an own
contribution of `10` leaves the funding gap zero with or without it,
and net benefit falls by exactly the contribution. -/
theorem nonpivotal_contribution_NEGATIVE :
    (fundingGapOf 100 120 = 0) ∧
    (fundingGapOf 100 (10 + 120) = 0) ∧
    (netBenefitOf 70 10 = 60) ∧
    (netBenefitOf 70 0 = 70) ∧
    (netBenefitOf 70 0 - netBenefitOf 70 10 = 10) ∧
    (∀ benefit : ℝ, ∀ own : ℝ, 0 < own →
      netBenefitOf benefit own < netBenefitOf benefit 0) := by
  refine ⟨by norm_num [fundingGapOf], by norm_num [fundingGapOf],
    by norm_num [netBenefitOf], by norm_num [netBenefitOf],
    by norm_num [netBenefitOf], ?_⟩
  intro benefit own hown
  unfold netBenefitOf
  linarith

#print axioms PublicGoodsAndCollectiveInvestment.nonpivotal_contribution_NEGATIVE

/-- **Cited landed legs.** Stage 1087: transfers plus infrastructure
spend exactly the levy, the levy with equal transfer keeps total income
and shrinks gaps. Stage 432: pro-rata and equal rules pay exactly the
total, pro-rata rewards a larger stake, equal split does not. Stages
872--877: productive technology serves non-negative demand; the
one-good steady stock. -/
theorem cited_collective_legs {G : Type} {ι : Type} {H : Type}
    [Fintype G] [Fintype ι] [Nonempty ι] [Fintype H] [Nonempty H] :
    (∀ σ : ℝ, ∀ τ : ℝ, ∀ Y : ℝ,
      (1 - σ) * τ * Y + σ * τ * Y = τ * Y) ∧
    (∀ τ : ℝ, ∀ y : ι → ℝ,
      ∑ i : ι, TaxRedistribution.post τ y i = ∑ i : ι, y i) ∧
    (∀ τ : ℝ, ∀ y : ι → ℝ, ∀ i : ι, ∀ j : ι,
      TaxRedistribution.post τ y i - TaxRedistribution.post τ y j =
        (1 - τ) * (y i - y j)) ∧
    (∀ T : ℝ, ∀ x : H → ℝ, (∑ i : H, x i = 1) →
      ∑ i : H, GovernanceWelfare.proRata T x i = T) ∧
    (∀ T : ℝ, ∑ i : H, GovernanceWelfare.equalRule T i = T) ∧
    (∀ T : ℝ, 0 < T → ∀ x : H → ℝ, ∀ x' : H → ℝ, ∀ i : H,
      x i < x' i →
      GovernanceWelfare.proRata T x i <
        GovernanceWelfare.proRata T x' i) ∧
    (∀ A : G → G → ℝ, (∀ g : G, ∀ j : G, 0 ≤ A g j) →
        SelfReproduction.Productive A →
        ∀ c : G → ℝ, (∀ g : G, 0 ≤ c g) →
        ∃ x : G → ℝ, (∀ g : G, 0 ≤ x g) ∧
          ∀ g : G, x g = SelfReproduction.mulVec A x g + c g) ∧
    (∀ a : ℝ, ∀ c : ℝ, a < 1 → c / (1 - a) = a * (c / (1 - a)) + c) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro σ τ Y
    exact TaxRedistribution.infrastructure_budget σ τ Y
  · intro τ y
    exact TaxRedistribution.post_total (ι := ι) τ y
  · intro τ y i j
    exact TaxRedistribution.post_gap (ι := ι) τ y i j
  · intro T x hx
    exact GovernanceWelfare.proRata_sum (H := H) T hx
  · intro T
    exact GovernanceWelfare.equalRule_sum (H := H) T
  · intro T hT x x' i hstake
    exact GovernanceWelfare.pro_rata_incentive (H := H) (T := T) hT
      (x := x) (x' := x') (i := i) hstake
  · intro A hA hP c hc
    exact SelfReproduction.leontief_solution (A := A) (c := c) hA hP hc
  · intro a c ha
    exact SelfReproduction.one_good_stock (a := a) (c := c) ha

#print axioms PublicGoodsAndCollectiveInvestment.cited_collective_legs

/-- **Concrete witness.** Contributions `60` and `50` total `110`
against cost `100`, gap `0`; benefits `80` and `70` total `150`,
surplus `50`, net benefits `20` each; stock `400`, need `40`,
investment `50`, next stock `410`; funds `130`, residual `50`; gross
service `200`, net service `180`; matched funds `275 / 2`; reserve
after shock `40`; headroom `100`; per-capita cost `1`, stock `4`. -/
theorem witness_concrete :
    (totalContribution witnessSystem = 110) ∧
    (fundingGap witnessSystem = 0) ∧
    (totalBenefit witnessSystem = 150) ∧
    (socialSurplus witnessSystem = 50) ∧
    (netBenefitOf witnessSystem.benefit1 witnessSystem.contribution1 =
      20) ∧
    (netBenefitOf witnessSystem.benefit2 witnessSystem.contribution2 =
      20) ∧
    (replacementNeed witnessSystem = 40) ∧
    (nextPublicStock witnessSystem = 410) ∧
    (collectiveFunds witnessSystem = 130) ∧
    (collectiveResidual witnessSystem = 50) ∧
    (grossServiceOf witnessSystem.serviceCoefficient
      witnessSystem.publicStock = 200) ∧
    (netService witnessSystem = 180) ∧
    (witnessSystem.minimumService ≤ netService witnessSystem) ∧
    (effectiveFundsOf witnessSystem.matchingRate
      (totalContribution witnessSystem) = 275 / 2) ∧
    (witnessSystem.maintenanceReserve - witnessSystem.shockSize = 40) ∧
    (witnessSystem.capacity - witnessSystem.publicStock = 100) ∧
    (perCapitaOf witnessSystem.projectCost witnessSystem.population =
      1) ∧
    (perCapitaOf witnessSystem.publicStock witnessSystem.population =
      4) ∧
    (witnessSystem.provisionThreshold ≤
      totalContribution witnessSystem) ∧
    (0 < socialSurplus witnessSystem) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_⟩ <;>
    norm_num [totalContribution, fundingGap, fundingGapOf, totalBenefit,
      socialSurplus, netBenefitOf, replacementNeed, replacementNeedOf,
      nextPublicStock, nextPublicStockOf, collectiveFunds,
      collectiveResidual, grossServiceOf, netService, netServiceOf,
      effectiveFundsOf, perCapitaOf, witnessSystem]

#print axioms PublicGoodsAndCollectiveInvestment.witness_concrete

/-- **Headline witness.** The concrete record below satisfies
every headline hypothesis. The last leg is the headline
conclusion at that record. It is obtained by applying the
headline theorem. It is not obtained by evaluating a
definition at numbers. -/
theorem headline_witness :
    (witnessSystem.projectCost ≤ totalContribution witnessSystem) ∧
    (fundingGap witnessSystem = 0) := by
  refine ⟨?_, ?_⟩
  · norm_num [totalContribution, witnessSystem]
  · exact (public_goods_and_collective_investment witnessSystem).1 (by norm_num [totalContribution, witnessSystem])
#print axioms PublicGoodsAndCollectiveInvestment.headline_witness

end

end PublicGoodsAndCollectiveInvestment
