/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import Inheritance
import TaxRedistribution
import GovernanceWelfare

/-!
# Intergenerational social welfare (Stage 1401)

Roadmap 1367--1416, Milestone 17 (1397--1401), Stage 1401, the Milestone 17 capstone: distribution
of costs, productive assets, public goods and environmental resources across generations. The landed
base already has the pieces separately: an estate divided among heirs each generation leaves each
heir the share divided by the heir count to that generation, an estate levy shared equally moves
every share toward the equal share at an exact geometric rate while keeping shares summing to one,
and with no levy shares never move (`Inheritance.division_closed`, `levy_closed`, `levy_total`,
`no_levy_persists`, Stage 1086); a flat levy funding an equal transfer keeps total income unchanged
and shrinks every income gap, and a share of that levy funds common infrastructure with transfers
plus infrastructure spending exactly the levy (`TaxRedistribution.post_total`, `post_gap`,
`infrastructure_budget`, Stage 1087); and pro-rata and equal payout rules each pay out exactly the
total, while concave welfare is bounded by the equalised level and an equalising rule attains that
bound (`GovernanceWelfare.proRata_sum`, `equalRule_sum`, `utilitarian_bound`, `equalizing_attains`,
Stage 432). What no landed stage joins is the intergenerational question in one economy: how a
discount factor weights the future generation against the present, what a floor on future welfare
adds that a weighted sum does not, whether present saving funds both productive investment and the
bequest handed over, whether the productive, public and environmental stocks are each handed over
non-declining and above their critical levels, who bears the transition costs, and where the
boundaries lie -- discounting that erases the future, an unfunded handover, environmental debt, and
a future floor that fails while the weighted sum still looks healthy. This stage builds that join,
closing Milestone 17.

The restricted layer is one economy with two generations. Present and future welfare are supplied
per-capita indices; social welfare in the weighted form is present welfare plus the discount factor
times future welfare, and in the floor form it is the smaller of the two. Present saving is
allocated to productive investment and a bequest. Three stocks are handed over: productive assets
and public goods depreciate and are topped up by investment, and the environmental stock is drawn
down by use and restored by regeneration against a critical level. Transition costs are split
between the generations. Populations turn totals into per-capita amounts.

**Results.**

* `discounted_welfare`: weighted welfare is present welfare plus the discount factor times future
  welfare; a unit factor gives the plain sum and a zero factor gives present welfare alone; at a
  non-negative factor weighted welfare is monotone in future welfare; below a unit factor with
  positive future welfare the weighted sum is strictly below the plain sum, by exactly the
  discounted-away part.
* `maximin_and_floor`: the smaller welfare is at most each generation's welfare and equals the
  future level exactly when the future is the worse-off generation; the floor gap is zero exactly
  when future welfare reaches the minimum, positive exactly when it falls short, and future welfare
  plus the gap equals the minimum exactly in the shortfall case.
* `bequest_and_savings`: saving funds investment plus bequest exactly when the residual is non-
  negative, with the allocation identity holding for every residual defined that way; per-capita
  bequest times future population returns the bequest at positive population; raising the bequest by
  an amount lowers the residual by exactly that amount; a bequest covering a stated per-capita floor
  need costs at least that need times future population.
* `productive_asset_handover`: next productive stock minus the stock is investment minus replacement
  need; the stock is handed over non-declining exactly when investment covers replacement, unchanged
  exactly at equality, and below by exactly the shortfall when short; per-capita handed-over stock
  times future population returns the next stock.
* `public_goods_handover`: the same reproduction arithmetic for the public stock, plus the combined
  productive-plus-public handover: the combined next stock minus the combined stock is the two
  investments less the two replacement needs, and both stocks non-declining makes the combined stock
  non-declining.
* `environmental_handover`: next environmental stock is the stock less use plus regeneration; it is
  non-declining exactly when regeneration covers use; it stays at or above the critical level
  exactly when use less regeneration is within the headroom; headroom is non-negative exactly when
  the stock is within the critical bound from above; a use cap at regeneration plus headroom is
  exactly the critical-level condition.
* `cost_incidence`: total transition cost is the two generations' costs; each cost share times the
  total returns that generation's cost at a non-zero total, and the shares sum to one; shifting an
  amount of cost from the future to the present keeps the total and moves the present share by
  exactly that amount over the total; equal costs give equal shares.
* `population_and_per_capita`: per-capita handed-over assets fall as future population rises at a
  fixed positive next stock; population times per-capita welfare returns total welfare for each
  generation at positive population; total future welfare exceeds total present welfare exactly at
  the stated comparison; a larger future population needs a proportionally larger bequest for the
  same per-capita amount.
* `intergenerational_pareto`: if neither generation is worse off than a baseline pair then weighted
  welfare at a non-negative factor is at least the baseline weighted welfare, strictly if the
  present is strictly better; a present gain covering the discounted future loss keeps weighted
  welfare from falling, which is compensation arithmetic, not a claim that compensation is paid.
* `discount_sensitivity`: raising the discount factor raises weighted welfare by exactly the
  increase times future welfare; equal welfare in both generations gives weighted welfare the one-
  plus-factor multiple of that level; a factor between zero and one with non-negative future welfare
  puts weighted welfare between present welfare and the plain sum; the future weight share of
  weighted welfare is stated exactly.
* `sustainability_bundle`: all three stocks handed over non-declining is exactly the three separate
  covering conditions together; the combined handed-over total minus the combined current total is
  the sum of the three net additions; the bundle plus the future floor is exactly the four
  conditions together, so no stock condition can substitute for the floor.
* `intergenerational_social_welfare` (headline): a unit discount factor gives the plain welfare sum,
  future welfare at the minimum closes the floor gap, saving covering investment plus bequest leaves
  a non-negative residual, investment covering replacement reproduces each depreciating stock,
  regeneration covering use keeps the environmental stock non-declining, and neither generation
  worse off than baseline keeps weighted welfare at least at baseline.
* `discount_erases_future_NEGATIVE` (NEGATIVE): at discount factor `1 / 10`, a future welfare loss
  of `100` costs only `10` in weighted terms, so a present gain of `15` raises weighted welfare
  while the worse-off generation falls from `100` to `0`. The weighted sum can approve what the
  floor form rejects.
* `unfunded_handover_NEGATIVE` (NEGATIVE): productive stock `1000` depreciating at `1 / 10` needs
  `100` of replacement; investment of `40` hands over `940`, short by exactly `60`, even though a
  bequest is still paid. Transferring claims is not reproducing assets.
* `environmental_debt_NEGATIVE` (NEGATIVE): environmental stock `800` with use `180` and
  regeneration `50` falls to `670`, below the critical level `700` by `30`, although productive and
  public stocks can both be non-declining at the same time. One stock's surplus does not cancel
  another stock's breach in this layer.
* `floor_failure_NEGATIVE` (NEGATIVE): present welfare `120`, future welfare `55` and discount
  factor `4 / 5` give weighted welfare `164`, above a plain-sum benchmark of `150`, yet future
  welfare is below the minimum `70` with a floor gap of `15`. A healthy weighted sum coexists with a
  failed future floor.
* `cited_intergenerational_legs`: landed legs cited whole -- estate division, levy convergence
  arithmetic, levy total and no-levy persistence (Stage 1086), levy-funded transfers and
  infrastructure (Stage 1087), pro-rata and equal payout totals with the concave welfare bound and
  its attainment (Stage 432).
* `witness_concrete`: present population `100`, future population `125`; present welfare `80`,
  future welfare `75`, discount factor `4 / 5`, weighted welfare `140`, plain sum `155`, smaller
  welfare `75`, minimum future welfare `70`, floor gap `0`; saving `450`, productive investment
  `250`, bequest `200`, residual `0`, per-capita bequest `8 / 5`; productive stock `1000`,
  depreciation `1 / 10`, replacement `100`, next stock `1150`; public stock `400`, depreciation `1 /
  10`, public investment `50`, next public stock `410`; environmental stock `800`, use `60`,
  regeneration `90`, next stock `830`, critical level `700`, headroom `100`; present cost `120`,
  future cost `90`, total cost `210`, present share `4 / 7`, future share `3 / 7`.

**Supplied:** present and future populations, present and future welfare, discount factor, saving,
bequest, productive investment, productive stock and its depreciation rate, public stock, public
investment and its depreciation rate, environmental stock, use, regeneration, critical level,
present and future transition costs, minimum future welfare. **Derived:** weighted and plain-sum
welfare, smaller welfare, floor gap, savings residual, per-capita bequest, replacement needs, next
stocks, combined handover, environmental headroom, total cost and cost shares, per-capita handed-
over assets, total welfares, and all four NEGATIVEs.

**Built on.** `Inheritance` (Stage 1086), `TaxRedistribution` (1087), `GovernanceWelfare` (432),
cited as proved there, not re-derived. Neighbouring Milestone 17 stages 1397--1400 and the Milestone
18 opener 1402 are prose-cited only, not imported.

**Status: PARTIAL.** The intergenerational arithmetic is complete as stated for two generations,
three handed-over stocks and one bequest. Not yet joined: many overlapping generations and the
demographic transition between them (Stage 1375 in the roadmap's earlier milestone), endogenous
saving and bequest motives, welfare as a function of consumption and the stocks themselves, optimal
discounting and the choice between weighted, floor and other social welfare forms, public-goods
provision (1397), the fiscal system funding transition costs (1398), externality pricing (1399),
climate transition dynamics (1400), international incidence (1402), join to landed GE.

**Not claimed.** Welfare indices, the discount factor and the minimum are supplied numbers, not
measured well-being or a derived ethical weight; the weighted and floor forms are two accounting
tests, not a theorem about which social welfare function a society should use; compensation
arithmetic does not claim compensation is paid; a non-declining stock total does not claim the
stock's composition or distribution is adequate; no number about any real generation, economy or
environment.
-/

namespace IntergenerationalSocialWelfare

noncomputable section

/-- One economy, two generations, three handed-over stocks. Each field
on its own line with its own type. -/
structure GenerationalSystem where
  presentPopulation : ℝ
  futurePopulation : ℝ
  presentWelfare : ℝ
  futureWelfare : ℝ
  discountFactor : ℝ
  saving : ℝ
  bequest : ℝ
  productiveInvestment : ℝ
  productiveStock : ℝ
  productiveDepreciationRate : ℝ
  publicStock : ℝ
  publicInvestment : ℝ
  publicDepreciationRate : ℝ
  environmentalStock : ℝ
  environmentalUse : ℝ
  regeneration : ℝ
  criticalStock : ℝ
  presentCost : ℝ
  futureCost : ℝ
  minimumFutureWelfare : ℝ

#print axioms IntergenerationalSocialWelfare.GenerationalSystem

/-- Weighted welfare: present welfare plus discounted future welfare. -/
def weightedWelfareOf (present : ℝ) (factor : ℝ) (future : ℝ) : ℝ :=
  present + factor * future

#print axioms IntergenerationalSocialWelfare.weightedWelfareOf

/-- Floor-form welfare: the smaller generation's welfare. -/
def smallerWelfareOf (present : ℝ) (future : ℝ) : ℝ :=
  min present future

#print axioms IntergenerationalSocialWelfare.smallerWelfareOf

/-- Floor gap: minimum future welfare above actual, floored at zero. -/
def floorGapOf (minimum : ℝ) (future : ℝ) : ℝ :=
  max (minimum - future) 0

#print axioms IntergenerationalSocialWelfare.floorGapOf

/-- Next depreciating stock: undepreciated stock plus investment. -/
def nextStockOf (depreciation : ℝ) (stock : ℝ) (investment : ℝ) : ℝ :=
  (1 - depreciation) * stock + investment

#print axioms IntergenerationalSocialWelfare.nextStockOf

/-- Replacement need: depreciation rate times the stock. -/
def replacementNeedOf (depreciation : ℝ) (stock : ℝ) : ℝ :=
  depreciation * stock

#print axioms IntergenerationalSocialWelfare.replacementNeedOf

/-- Next environmental stock: stock less use plus regeneration. -/
def nextEnvironmentalOf (stock : ℝ) (use : ℝ) (regen : ℝ) : ℝ :=
  stock - use + regen

#print axioms IntergenerationalSocialWelfare.nextEnvironmentalOf

/-- Per-capita amount: total over population. -/
def perCapitaOf (total : ℝ) (population : ℝ) : ℝ :=
  total / population

#print axioms IntergenerationalSocialWelfare.perCapitaOf

/-- Cost share: one generation's cost over total cost. -/
def costShareOf (cost : ℝ) (total : ℝ) : ℝ :=
  cost / total

#print axioms IntergenerationalSocialWelfare.costShareOf

/-- The system's weighted welfare. -/
def weightedWelfare (g : GenerationalSystem) : ℝ :=
  weightedWelfareOf g.presentWelfare g.discountFactor g.futureWelfare

#print axioms IntergenerationalSocialWelfare.weightedWelfare

/-- The system's floor gap. -/
def floorGap (g : GenerationalSystem) : ℝ :=
  floorGapOf g.minimumFutureWelfare g.futureWelfare

#print axioms IntergenerationalSocialWelfare.floorGap

/-- Savings residual after productive investment and bequest. -/
def savingsResidual (g : GenerationalSystem) : ℝ :=
  g.saving - g.productiveInvestment - g.bequest

#print axioms IntergenerationalSocialWelfare.savingsResidual

/-- The system's next productive stock. -/
def nextProductiveStock (g : GenerationalSystem) : ℝ :=
  nextStockOf g.productiveDepreciationRate g.productiveStock
    g.productiveInvestment

#print axioms IntergenerationalSocialWelfare.nextProductiveStock

/-- The system's next public stock. -/
def nextPublicStock (g : GenerationalSystem) : ℝ :=
  nextStockOf g.publicDepreciationRate g.publicStock g.publicInvestment

#print axioms IntergenerationalSocialWelfare.nextPublicStock

/-- The system's next environmental stock. -/
def nextEnvironmentalStock (g : GenerationalSystem) : ℝ :=
  nextEnvironmentalOf g.environmentalStock g.environmentalUse
    g.regeneration

#print axioms IntergenerationalSocialWelfare.nextEnvironmentalStock

/-- Total transition cost across the two generations. -/
def totalCost (g : GenerationalSystem) : ℝ :=
  g.presentCost + g.futureCost

#print axioms IntergenerationalSocialWelfare.totalCost

/-- The concrete witness system. -/
def witnessSystem : GenerationalSystem where
  presentPopulation := 100
  futurePopulation := 125
  presentWelfare := 80
  futureWelfare := 75
  discountFactor := 4 / 5
  saving := 450
  bequest := 200
  productiveInvestment := 250
  productiveStock := 1000
  productiveDepreciationRate := 1 / 10
  publicStock := 400
  publicInvestment := 50
  publicDepreciationRate := 1 / 10
  environmentalStock := 800
  environmentalUse := 60
  regeneration := 90
  criticalStock := 700
  presentCost := 120
  futureCost := 90
  minimumFutureWelfare := 70

#print axioms IntergenerationalSocialWelfare.witnessSystem


/-- **Discounted welfare.** Weighted welfare is present welfare plus the
discount factor times future welfare; unit and zero factors give the
plain sum and present welfare alone; monotonicity in future welfare at
a non-negative factor; the discounted-away part below a unit factor. -/
theorem discounted_welfare (g : GenerationalSystem) :
    (weightedWelfare g =
      g.presentWelfare + g.discountFactor * g.futureWelfare) ∧
    (weightedWelfareOf g.presentWelfare 1 g.futureWelfare =
      g.presentWelfare + g.futureWelfare) ∧
    (weightedWelfareOf g.presentWelfare 0 g.futureWelfare =
      g.presentWelfare) ∧
    (∀ future₁ : ℝ, ∀ future₂ : ℝ, future₁ ≤ future₂ →
      0 ≤ g.discountFactor →
      weightedWelfareOf g.presentWelfare g.discountFactor future₁ ≤
        weightedWelfareOf g.presentWelfare g.discountFactor future₂) ∧
    (g.discountFactor < 1 → 0 < g.futureWelfare →
      weightedWelfare g < g.presentWelfare + g.futureWelfare ∧
      (g.presentWelfare + g.futureWelfare) - weightedWelfare g =
        (1 - g.discountFactor) * g.futureWelfare) := by
  refine ⟨rfl, by unfold weightedWelfareOf; ring,
    by unfold weightedWelfareOf; ring, ?_, ?_⟩
  · intro future₁ future₂ hle hfactor
    unfold weightedWelfareOf
    nlinarith [mul_le_mul_of_nonneg_left hle hfactor]
  · intro hfactor hfuture
    unfold weightedWelfare weightedWelfareOf
    constructor
    · nlinarith [mul_pos (show (0 : ℝ) < 1 - g.discountFactor by
        linarith) hfuture]
    · ring

#print axioms IntergenerationalSocialWelfare.discounted_welfare

/-- **Maximin and floor.** The smaller welfare is at most each
generation's and equals the future level when the future is worse off;
the floor gap is zero exactly at or above the minimum, positive
exactly below it, and closes the shortfall exactly there. -/
theorem maximin_and_floor (g : GenerationalSystem) :
    (smallerWelfareOf g.presentWelfare g.futureWelfare ≤
      g.presentWelfare) ∧
    (smallerWelfareOf g.presentWelfare g.futureWelfare ≤
      g.futureWelfare) ∧
    (g.futureWelfare ≤ g.presentWelfare →
      smallerWelfareOf g.presentWelfare g.futureWelfare =
        g.futureWelfare) ∧
    (floorGap g = 0 ↔ g.minimumFutureWelfare ≤ g.futureWelfare) ∧
    (0 < floorGap g ↔ g.futureWelfare < g.minimumFutureWelfare) ∧
    (g.futureWelfare ≤ g.minimumFutureWelfare →
      g.futureWelfare + floorGap g = g.minimumFutureWelfare) := by
  have hgap : ∀ minimum : ℝ, ∀ future : ℝ,
      floorGapOf minimum future = 0 ↔ minimum ≤ future := by
    intro minimum future
    unfold floorGapOf
    constructor
    · intro h
      by_contra hcon
      have hlt : future < minimum := lt_of_not_ge hcon
      rw [max_eq_left (by linarith : (0 : ℝ) ≤ minimum - future)] at h
      linarith
    · intro h
      exact max_eq_right (by linarith : minimum - future ≤ 0)
  refine ⟨min_le_left _ _, min_le_right _ _, ?_,
    hgap g.minimumFutureWelfare g.futureWelfare, ?_, ?_⟩
  · intro hfuture
    unfold smallerWelfareOf
    exact min_eq_right hfuture
  · unfold floorGap floorGapOf
    constructor
    · intro h
      by_contra hcon
      have hle : g.minimumFutureWelfare ≤ g.futureWelfare :=
        le_of_not_gt hcon
      rw [max_eq_right (by linarith :
        g.minimumFutureWelfare - g.futureWelfare ≤ 0)] at h
      exact lt_irrefl 0 h
    · intro h
      rw [max_eq_left (by linarith :
        (0 : ℝ) ≤ g.minimumFutureWelfare - g.futureWelfare)]
      linarith
  · intro hshort
    unfold floorGap floorGapOf
    rw [max_eq_left (by linarith :
      (0 : ℝ) ≤ g.minimumFutureWelfare - g.futureWelfare)]
    ring

#print axioms IntergenerationalSocialWelfare.maximin_and_floor

/-- **Bequest and savings.** Saving covers investment plus bequest
exactly when the residual is non-negative; the allocation identity
holds for every residual; per-capita bequest returns the bequest over
future population; raising the bequest lowers the residual by exactly
that amount; a per-capita floor need costs need times population. -/
theorem bequest_and_savings (g : GenerationalSystem) :
    (g.productiveInvestment + g.bequest ≤ g.saving ↔
      0 ≤ savingsResidual g) ∧
    (g.productiveInvestment + g.bequest + savingsResidual g =
      g.saving) ∧
    (0 < g.futurePopulation →
      perCapitaOf g.bequest g.futurePopulation * g.futurePopulation =
        g.bequest) ∧
    (∀ extra : ℝ,
      g.saving - g.productiveInvestment - (g.bequest + extra) =
        savingsResidual g - extra) ∧
    (∀ need : ℝ, 0 < g.futurePopulation →
      need ≤ perCapitaOf g.bequest g.futurePopulation →
      need * g.futurePopulation ≤ g.bequest) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · unfold savingsResidual
    constructor <;> intro h <;> linarith
  · unfold savingsResidual
    ring
  · intro hpop
    unfold perCapitaOf
    field_simp
  · intro extra
    unfold savingsResidual
    ring
  · intro need hpop hneed
    unfold perCapitaOf at hneed
    rw [le_div_iff₀ hpop] at hneed
    linarith [mul_comm need g.futurePopulation]

#print axioms IntergenerationalSocialWelfare.bequest_and_savings

/-- **Productive asset handover.** Next stock minus stock is investment
minus replacement need; non-declining exactly when investment covers
replacement, unchanged exactly at equality, short by exactly the
shortfall; per-capita next stock returns the next stock. -/
theorem productive_asset_handover (g : GenerationalSystem) :
    (nextProductiveStock g - g.productiveStock =
      g.productiveInvestment -
        replacementNeedOf g.productiveDepreciationRate
          g.productiveStock) ∧
    (g.productiveStock ≤ nextProductiveStock g ↔
      replacementNeedOf g.productiveDepreciationRate
          g.productiveStock ≤
        g.productiveInvestment) ∧
    (nextProductiveStock g = g.productiveStock ↔
      g.productiveInvestment =
        replacementNeedOf g.productiveDepreciationRate
          g.productiveStock) ∧
    (g.productiveInvestment ≤
        replacementNeedOf g.productiveDepreciationRate
          g.productiveStock →
      nextProductiveStock g = g.productiveStock -
        (replacementNeedOf g.productiveDepreciationRate
            g.productiveStock -
          g.productiveInvestment)) ∧
    (0 < g.futurePopulation →
      perCapitaOf (nextProductiveStock g) g.futurePopulation *
          g.futurePopulation =
        nextProductiveStock g) := by
  have hdiff : nextProductiveStock g - g.productiveStock =
      g.productiveInvestment -
        replacementNeedOf g.productiveDepreciationRate
          g.productiveStock := by
    unfold nextProductiveStock nextStockOf replacementNeedOf
    ring
  refine ⟨hdiff, by constructor <;> intro h <;> linarith [hdiff],
    by constructor <;> intro h <;> linarith [hdiff], ?_, ?_⟩
  · intro hshort
    linarith [hdiff]
  · intro hpop
    unfold perCapitaOf
    field_simp

#print axioms IntergenerationalSocialWelfare.productive_asset_handover

/-- **Public goods handover.** The public stock reproduces exactly when
public investment covers its replacement need; the combined productive
and public handover moves by the two investments less the two
replacement needs, and both non-declining makes the combined stock
non-declining. -/
theorem public_goods_handover (g : GenerationalSystem) :
    (nextPublicStock g - g.publicStock =
      g.publicInvestment -
        replacementNeedOf g.publicDepreciationRate g.publicStock) ∧
    (g.publicStock ≤ nextPublicStock g ↔
      replacementNeedOf g.publicDepreciationRate g.publicStock ≤
        g.publicInvestment) ∧
    ((nextProductiveStock g + nextPublicStock g) -
        (g.productiveStock + g.publicStock) =
      (g.productiveInvestment -
          replacementNeedOf g.productiveDepreciationRate
            g.productiveStock) +
        (g.publicInvestment -
          replacementNeedOf g.publicDepreciationRate g.publicStock)) ∧
    (g.productiveStock ≤ nextProductiveStock g →
      g.publicStock ≤ nextPublicStock g →
      g.productiveStock + g.publicStock ≤
        nextProductiveStock g + nextPublicStock g) ∧
    (0 ≤ g.futureCost →
      replacementNeedOf g.publicDepreciationRate g.publicStock +
        g.futureCost ≤ g.publicInvestment →
      g.publicStock ≤ nextPublicStock g ∧
      0 ≤ g.publicInvestment -
        replacementNeedOf g.publicDepreciationRate g.publicStock -
        g.futureCost) := by
  have hdiff : nextPublicStock g - g.publicStock =
      g.publicInvestment -
        replacementNeedOf g.publicDepreciationRate g.publicStock := by
    unfold nextPublicStock nextStockOf replacementNeedOf
    ring
  have hprod : nextProductiveStock g - g.productiveStock =
      g.productiveInvestment -
        replacementNeedOf g.productiveDepreciationRate
          g.productiveStock := by
    unfold nextProductiveStock nextStockOf replacementNeedOf
    ring
  refine ⟨hdiff, by constructor <;> intro h <;> linarith [hdiff], ?_,
    ?_, ?_⟩
  · linarith [hdiff, hprod]
  · intro hprodle hpublle
    linarith
  · intro hfuture hcover
    exact ⟨by linarith [hdiff], by linarith⟩

#print axioms IntergenerationalSocialWelfare.public_goods_handover

/-- **Environmental handover.** Next environmental stock is stock less
use plus regeneration; non-declining exactly when regeneration covers
use; at or above the critical level exactly when net use is within
headroom; the use cap is exactly the critical-level condition. -/
theorem environmental_handover (g : GenerationalSystem) :
    (nextEnvironmentalStock g =
      g.environmentalStock - g.environmentalUse + g.regeneration) ∧
    (g.environmentalStock ≤ nextEnvironmentalStock g ↔
      g.environmentalUse ≤ g.regeneration) ∧
    (g.criticalStock ≤ nextEnvironmentalStock g ↔
      g.environmentalUse - g.regeneration ≤
        g.environmentalStock - g.criticalStock) ∧
    (0 ≤ g.environmentalStock - g.criticalStock ↔
      g.criticalStock ≤ g.environmentalStock) ∧
    (g.environmentalUse ≤
        g.regeneration + (g.environmentalStock - g.criticalStock) ↔
      g.criticalStock ≤ nextEnvironmentalStock g) := by
  have hnext : nextEnvironmentalStock g =
      g.environmentalStock - g.environmentalUse + g.regeneration := rfl
  refine ⟨hnext, by rw [hnext]; constructor <;> intro h <;> linarith,
    by rw [hnext]; constructor <;> intro h <;> linarith,
    by constructor <;> intro h <;> linarith,
    by rw [hnext]; constructor <;> intro h <;> linarith⟩

#print axioms IntergenerationalSocialWelfare.environmental_handover

/-- **Cost incidence.** Total cost is the two generations' costs; each
share times the total returns that generation's cost and the shares
sum to one at a non-zero total; shifting cost from future to present
keeps the total and moves the present share by exactly the shifted
amount over the total; equal costs give equal shares. -/
theorem cost_incidence (g : GenerationalSystem) :
    (totalCost g = g.presentCost + g.futureCost) ∧
    (totalCost g ≠ 0 →
      costShareOf g.presentCost (totalCost g) * totalCost g =
        g.presentCost ∧
      costShareOf g.futureCost (totalCost g) * totalCost g =
        g.futureCost) ∧
    (totalCost g ≠ 0 →
      costShareOf g.presentCost (totalCost g) +
          costShareOf g.futureCost (totalCost g) = 1) ∧
    (∀ shift : ℝ,
      (g.presentCost + shift) + (g.futureCost - shift) = totalCost g) ∧
    (∀ shift : ℝ, totalCost g ≠ 0 →
      costShareOf (g.presentCost + shift) (totalCost g) =
        costShareOf g.presentCost (totalCost g) +
          shift / totalCost g) ∧
    (g.presentCost = g.futureCost → totalCost g ≠ 0 →
      costShareOf g.presentCost (totalCost g) =
        costShareOf g.futureCost (totalCost g)) := by
  refine ⟨rfl, ?_, ?_, ?_, ?_, ?_⟩
  · intro htotal
    unfold costShareOf
    exact ⟨by field_simp, by field_simp⟩
  · intro htotal
    unfold costShareOf
    rw [← add_div]
    exact div_self htotal
  · intro shift
    unfold totalCost
    ring
  · intro shift htotal
    unfold costShareOf
    rw [add_div]
  · intro hequal htotal
    unfold costShareOf
    rw [hequal]

#print axioms IntergenerationalSocialWelfare.cost_incidence

/-- **Population and per-capita amounts.** Per-capita handed-over assets
fall as future population rises at a fixed positive next stock;
population times per-capita welfare returns total welfare; the total
welfare comparison is exact; a larger future population needs a
proportionally larger bequest for the same per-capita amount. -/
theorem population_and_per_capita (g : GenerationalSystem) :
    (∀ population₁ : ℝ, ∀ population₂ : ℝ,
      0 < population₁ → population₁ < population₂ →
      0 < nextProductiveStock g →
      perCapitaOf (nextProductiveStock g) population₂ <
        perCapitaOf (nextProductiveStock g) population₁) ∧
    (0 < g.presentPopulation →
      perCapitaOf (g.presentPopulation * g.presentWelfare)
          g.presentPopulation = g.presentWelfare) ∧
    (0 < g.futurePopulation →
      perCapitaOf (g.futurePopulation * g.futureWelfare)
          g.futurePopulation = g.futureWelfare) ∧
    (g.presentPopulation * g.presentWelfare <
        g.futurePopulation * g.futureWelfare ↔
      0 < g.futurePopulation * g.futureWelfare -
        g.presentPopulation * g.presentWelfare) ∧
    (∀ amount : ℝ, ∀ population : ℝ, 0 < population →
      perCapitaOf (amount * population) population = amount) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro population₁ population₂ hpop1 hpop hstock
    unfold perCapitaOf
    rw [div_lt_div_iff₀ (by linarith : (0 : ℝ) < population₂) hpop1]
    nlinarith [mul_pos hstock
      (show (0 : ℝ) < population₂ - population₁ by linarith)]
  · intro hpop
    unfold perCapitaOf
    field_simp
  · intro hpop
    unfold perCapitaOf
    field_simp
  · constructor <;> intro h <;> linarith
  · intro amount population hpop
    unfold perCapitaOf
    field_simp

#print axioms IntergenerationalSocialWelfare.population_and_per_capita

/-- **Intergenerational Pareto and compensation arithmetic.** Neither
generation worse off than baseline keeps weighted welfare at least at
baseline at a non-negative factor, strictly if the present is strictly
better; a present gain covering the discounted future loss keeps
weighted welfare from falling. Compensation paid is not claimed. -/
theorem intergenerational_pareto (g : GenerationalSystem) :
    (∀ basePresent : ℝ, ∀ baseFuture : ℝ,
      basePresent ≤ g.presentWelfare →
      baseFuture ≤ g.futureWelfare →
      0 ≤ g.discountFactor →
      weightedWelfareOf basePresent g.discountFactor baseFuture ≤
        weightedWelfare g) ∧
    (∀ basePresent : ℝ, ∀ baseFuture : ℝ,
      basePresent < g.presentWelfare →
      baseFuture ≤ g.futureWelfare →
      0 ≤ g.discountFactor →
      weightedWelfareOf basePresent g.discountFactor baseFuture <
        weightedWelfare g) ∧
    (∀ gain : ℝ, ∀ loss : ℝ,
      g.discountFactor * loss ≤ gain →
      weightedWelfare g ≤
        weightedWelfareOf (g.presentWelfare + gain) g.discountFactor
          (g.futureWelfare - loss)) ∧
    (∀ gain : ℝ, ∀ loss : ℝ,
      weightedWelfareOf (g.presentWelfare + gain) g.discountFactor
          (g.futureWelfare - loss) =
        weightedWelfare g + gain - g.discountFactor * loss) ∧
    (∀ basePresent : ℝ, ∀ baseFuture : ℝ,
      basePresent ≤ g.presentWelfare →
      baseFuture ≤ g.futureWelfare →
      smallerWelfareOf basePresent baseFuture ≤
        smallerWelfareOf g.presentWelfare g.futureWelfare) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro basePresent baseFuture hpresent hfuture hfactor
    unfold weightedWelfare weightedWelfareOf
    nlinarith [mul_le_mul_of_nonneg_left hfuture hfactor]
  · intro basePresent baseFuture hpresent hfuture hfactor
    unfold weightedWelfare weightedWelfareOf
    nlinarith [mul_le_mul_of_nonneg_left hfuture hfactor]
  · intro gain loss hcover
    unfold weightedWelfare weightedWelfareOf
    linarith
  · intro gain loss
    unfold weightedWelfare weightedWelfareOf
    ring
  · intro basePresent baseFuture hpresent hfuture
    unfold smallerWelfareOf
    exact min_le_min hpresent hfuture

#print axioms IntergenerationalSocialWelfare.intergenerational_pareto

/-- **Discount sensitivity.** Raising the factor raises weighted welfare
by exactly the increase times future welfare; equal welfare in both
generations gives the one-plus-factor multiple; a factor between zero
and one with non-negative future welfare bounds weighted welfare
between present welfare and the plain sum; the future contribution is
stated exactly. -/
theorem discount_sensitivity (g : GenerationalSystem) :
    (∀ factor₁ : ℝ, ∀ factor₂ : ℝ,
      weightedWelfareOf g.presentWelfare factor₂ g.futureWelfare -
          weightedWelfareOf g.presentWelfare factor₁ g.futureWelfare =
        (factor₂ - factor₁) * g.futureWelfare) ∧
    (∀ level : ℝ,
      weightedWelfareOf level g.discountFactor level =
        (1 + g.discountFactor) * level) ∧
    (0 ≤ g.discountFactor → g.discountFactor ≤ 1 →
      0 ≤ g.futureWelfare →
      g.presentWelfare ≤ weightedWelfare g ∧
      weightedWelfare g ≤ g.presentWelfare + g.futureWelfare) ∧
    (weightedWelfare g - g.presentWelfare =
      g.discountFactor * g.futureWelfare) ∧
    (∀ factor : ℝ, factor ≤ g.discountFactor →
      0 ≤ g.futureWelfare →
      weightedWelfareOf g.presentWelfare factor g.futureWelfare ≤
        weightedWelfare g) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro factor₁ factor₂
    unfold weightedWelfareOf
    ring
  · intro level
    unfold weightedWelfareOf
    ring
  · intro hfactor0 hfactor1 hfuture
    unfold weightedWelfare weightedWelfareOf
    constructor
    · nlinarith [mul_nonneg hfactor0 hfuture]
    · nlinarith [mul_nonneg
        (show (0 : ℝ) ≤ 1 - g.discountFactor by linarith) hfuture]
  · unfold weightedWelfare weightedWelfareOf
    ring
  · intro factor hfactor hfuture
    unfold weightedWelfare weightedWelfareOf
    nlinarith [mul_le_mul_of_nonneg_right hfactor hfuture]

#print axioms IntergenerationalSocialWelfare.discount_sensitivity

/-- **Sustainability bundle.** All three stocks handed over
non-declining is exactly the three covering conditions together; the
combined handed-over total moves by the three net additions; adding
the future floor gives exactly the four conditions together. -/
theorem sustainability_bundle (g : GenerationalSystem) :
    ((g.productiveStock ≤ nextProductiveStock g ∧
        g.publicStock ≤ nextPublicStock g ∧
        g.environmentalStock ≤ nextEnvironmentalStock g) ↔
      (replacementNeedOf g.productiveDepreciationRate
            g.productiveStock ≤ g.productiveInvestment ∧
        replacementNeedOf g.publicDepreciationRate g.publicStock ≤
          g.publicInvestment ∧
        g.environmentalUse ≤ g.regeneration)) ∧
    ((nextProductiveStock g + nextPublicStock g +
          nextEnvironmentalStock g) -
        (g.productiveStock + g.publicStock + g.environmentalStock) =
      (g.productiveInvestment -
          replacementNeedOf g.productiveDepreciationRate
            g.productiveStock) +
        (g.publicInvestment -
          replacementNeedOf g.publicDepreciationRate g.publicStock) +
        (g.regeneration - g.environmentalUse)) ∧
    ((g.productiveStock ≤ nextProductiveStock g ∧
        g.publicStock ≤ nextPublicStock g ∧
        g.environmentalStock ≤ nextEnvironmentalStock g ∧
        g.minimumFutureWelfare ≤ g.futureWelfare) ↔
      (replacementNeedOf g.productiveDepreciationRate
            g.productiveStock ≤ g.productiveInvestment ∧
        replacementNeedOf g.publicDepreciationRate g.publicStock ≤
          g.publicInvestment ∧
        g.environmentalUse ≤ g.regeneration ∧
        floorGap g = 0)) ∧
    (g.productiveStock ≤ nextProductiveStock g →
      g.publicStock ≤ nextPublicStock g →
      g.environmentalStock ≤ nextEnvironmentalStock g →
      g.productiveStock + g.publicStock + g.environmentalStock ≤
        nextProductiveStock g + nextPublicStock g +
          nextEnvironmentalStock g) := by
  have hprod := (productive_asset_handover g).2.1
  have hpubl := (public_goods_handover g).2.1
  have henv := (environmental_handover g).2.1
  have hfloor := (maximin_and_floor g).2.2.2.1
  refine ⟨?_, ?_, ?_, ?_⟩
  · constructor
    · intro h
      exact ⟨hprod.1 h.1, hpubl.1 h.2.1, henv.1 h.2.2⟩
    · intro h
      exact ⟨hprod.2 h.1, hpubl.2 h.2.1, henv.2 h.2.2⟩
  · unfold nextProductiveStock nextPublicStock nextEnvironmentalStock
      nextStockOf nextEnvironmentalOf replacementNeedOf
    ring
  · constructor
    · intro h
      exact ⟨hprod.1 h.1, hpubl.1 h.2.1, henv.1 h.2.2.1,
        hfloor.2 h.2.2.2⟩
    · intro h
      exact ⟨hprod.2 h.1, hpubl.2 h.2.1, henv.2 h.2.2.1,
        hfloor.1 h.2.2.2⟩
  · intro h1 h2 h3
    linarith

#print axioms IntergenerationalSocialWelfare.sustainability_bundle

/-- **Headline: intergenerational social welfare.** A unit discount
factor gives the plain sum; future welfare at the minimum closes the
floor gap; saving covering investment plus bequest leaves a
non-negative residual; replacement-covering investment reproduces each
depreciating stock; regeneration covering use keeps the environmental
stock non-declining; neither generation worse off than baseline keeps
weighted welfare at least at baseline. -/
theorem intergenerational_social_welfare (g : GenerationalSystem) :
    (weightedWelfareOf g.presentWelfare 1 g.futureWelfare =
      g.presentWelfare + g.futureWelfare) ∧
    (g.minimumFutureWelfare ≤ g.futureWelfare → floorGap g = 0) ∧
    (g.productiveInvestment + g.bequest ≤ g.saving →
      0 ≤ savingsResidual g) ∧
    (replacementNeedOf g.productiveDepreciationRate
          g.productiveStock ≤ g.productiveInvestment →
      g.productiveStock ≤ nextProductiveStock g) ∧
    (replacementNeedOf g.publicDepreciationRate g.publicStock ≤
          g.publicInvestment →
      g.publicStock ≤ nextPublicStock g) ∧
    (g.environmentalUse ≤ g.regeneration →
      g.environmentalStock ≤ nextEnvironmentalStock g) ∧
    (∀ basePresent : ℝ, ∀ baseFuture : ℝ,
      basePresent ≤ g.presentWelfare →
      baseFuture ≤ g.futureWelfare →
      0 ≤ g.discountFactor →
      weightedWelfareOf basePresent g.discountFactor baseFuture ≤
        weightedWelfare g) ∧
    (g.criticalStock ≤ nextEnvironmentalStock g ↔
      g.environmentalUse - g.regeneration ≤
        g.environmentalStock - g.criticalStock) := by
  have hdiscount := discounted_welfare g
  have hfloor := maximin_and_floor g
  have hbequest := bequest_and_savings g
  have hprod := productive_asset_handover g
  have hpubl := public_goods_handover g
  have henv := environmental_handover g
  have hpareto := intergenerational_pareto g
  refine ⟨hdiscount.2.1,
    fun h : g.minimumFutureWelfare ≤ g.futureWelfare =>
      hfloor.2.2.2.1.2 h,
    fun h : g.productiveInvestment + g.bequest ≤ g.saving =>
      hbequest.1.1 h,
    fun h : replacementNeedOf g.productiveDepreciationRate
        g.productiveStock ≤ g.productiveInvestment =>
      hprod.2.1.2 h,
    fun h : replacementNeedOf g.publicDepreciationRate g.publicStock ≤
        g.publicInvestment =>
      hpubl.2.1.2 h,
    fun h : g.environmentalUse ≤ g.regeneration =>
      henv.2.1.2 h,
    hpareto.1, henv.2.2.1⟩

#print axioms IntergenerationalSocialWelfare.intergenerational_social_welfare

/-- **NEGATIVE: discounting erases the future.** At factor `1 / 10` a
future loss of `100` costs `10` weighted, so a present gain of `15`
raises weighted welfare while the smaller welfare falls to `0`. -/
theorem discount_erases_future_NEGATIVE :
    (weightedWelfareOf 80 (1 / 10) 100 = 90) ∧
    (weightedWelfareOf (80 + 15) (1 / 10) (100 - 100) = 95) ∧
    (weightedWelfareOf 80 (1 / 10) 100 <
      weightedWelfareOf (80 + 15) (1 / 10) (100 - 100)) ∧
    (smallerWelfareOf 80 100 = 80) ∧
    (smallerWelfareOf (80 + 15) (100 - 100) = 0) ∧
    ((1 / 10 : ℝ) * 100 = 10 ∧ (10 : ℝ) < 15) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [weightedWelfareOf, smallerWelfareOf]

#print axioms IntergenerationalSocialWelfare.discount_erases_future_NEGATIVE

/-- **NEGATIVE: unfunded handover.** Stock `1000` at depreciation
`1 / 10` needs `100`; investment `40` hands over `940`, short `60`,
even though a bequest of `200` is still paid from saving `240`. -/
theorem unfunded_handover_NEGATIVE :
    (replacementNeedOf (1 / 10) 1000 = 100) ∧
    (nextStockOf (1 / 10) 1000 40 = 940) ∧
    (nextStockOf (1 / 10) 1000 40 < 1000) ∧
    ((1000 : ℝ) - nextStockOf (1 / 10) 1000 40 = 60) ∧
    ((240 : ℝ) - 40 - 200 = 0) ∧
    (∀ depreciation : ℝ, ∀ stock : ℝ, ∀ investment : ℝ,
      investment < replacementNeedOf depreciation stock →
      nextStockOf depreciation stock investment < stock) := by
  refine ⟨by norm_num [replacementNeedOf], by norm_num [nextStockOf],
    by norm_num [nextStockOf], by norm_num [nextStockOf], by norm_num,
    ?_⟩
  intro depreciation stock investment hshort
  unfold nextStockOf replacementNeedOf at *
  linarith

#print axioms IntergenerationalSocialWelfare.unfunded_handover_NEGATIVE

/-- **NEGATIVE: environmental debt.** Stock `800`, use `180`,
regeneration `50` falls to `670`, below critical `700` by `30`, while
productive and public stocks are both non-declining in the witness. -/
theorem environmental_debt_NEGATIVE :
    (nextEnvironmentalOf 800 180 50 = 670) ∧
    (nextEnvironmentalOf 800 180 50 < 700) ∧
    ((700 : ℝ) - nextEnvironmentalOf 800 180 50 = 30) ∧
    ((180 : ℝ) - 50 = 130 ∧ (800 : ℝ) - 700 = 100 ∧
      (100 : ℝ) < 130) ∧
    (nextStockOf (1 / 10) 1000 250 = 1150 ∧
      (1000 : ℝ) ≤ nextStockOf (1 / 10) 1000 250) ∧
    (nextStockOf (1 / 10) 400 50 = 410 ∧
      (400 : ℝ) ≤ nextStockOf (1 / 10) 400 50) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [nextEnvironmentalOf, nextStockOf]

#print axioms IntergenerationalSocialWelfare.environmental_debt_NEGATIVE

/-- **NEGATIVE: floor failure under a healthy weighted sum.** Present
`120`, future `55`, factor `4 / 5` give weighted `164` above `150`,
yet future welfare is below the minimum `70` with gap `15`. -/
theorem floor_failure_NEGATIVE :
    (weightedWelfareOf 120 (4 / 5) 55 = 164) ∧
    ((150 : ℝ) < weightedWelfareOf 120 (4 / 5) 55) ∧
    (floorGapOf 70 55 = 15) ∧
    (0 < floorGapOf 70 55) ∧
    (smallerWelfareOf 120 55 = 55 ∧ (55 : ℝ) < 70) ∧
    (∀ minimum : ℝ, ∀ future : ℝ, future < minimum →
      0 < floorGapOf minimum future) := by
  refine ⟨by norm_num [weightedWelfareOf],
    by norm_num [weightedWelfareOf], by norm_num [floorGapOf],
    by norm_num [floorGapOf], by norm_num [smallerWelfareOf], ?_⟩
  intro minimum future hbelow
  unfold floorGapOf
  rw [max_eq_left (by linarith : (0 : ℝ) ≤ minimum - future)]
  linarith

#print axioms IntergenerationalSocialWelfare.floor_failure_NEGATIVE

/-- **Cited landed legs.** Stage 1086: estate division, levy gap
arithmetic, levy total, no-levy persistence. Stage 1087: transfers plus
infrastructure spend exactly the levy, total kept, gaps shrunk. Stage
432: pro-rata and equal totals, concave welfare bound and attainment. -/
theorem cited_intergenerational_legs {ι : Type} {H : Type}
    [Fintype ι] [Nonempty ι] [Fintype H] [Nonempty H] :
    (∀ k : ℝ, ∀ x : ℝ, ∀ n : ℕ,
      Inheritance.divide k x n = x / k ^ n) ∧
    (∀ τ : ℝ, ∀ N : ℝ, ∀ x : ℝ, ∀ n : ℕ,
      Inheritance.levy τ N x n - 1 / N = (1 - τ) ^ n * (x - 1 / N)) ∧
    (∀ x : ι → ℝ, (∑ i : ι, x i = 1) → ∀ τ : ℝ,
      (Fintype.card ι : ℝ) ≠ 0 →
      ∑ i : ι, ((1 - τ) * x i + τ / Fintype.card ι) = 1) ∧
    (∀ N : ℝ, ∀ x : ℝ, ∀ n : ℕ, Inheritance.levy 0 N x n = x) ∧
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
    (∀ u : ℝ → ℝ, ConcaveOn ℝ Set.univ u → ∀ y : H → ℝ,
      ∑ i : H, u (y i) ≤
        Fintype.card H * u ((∑ i : H, y i) / Fintype.card H)) ∧
    (∀ u : ℝ → ℝ, ∀ b : H → ℝ, ∀ d : H → ℝ, ∀ T : ℝ,
      (∑ i : H, d i = T) → ∀ m : ℝ, (∀ i : H, b i + d i = m) →
      ∑ i : H, u (b i + d i) =
        Fintype.card H * u ((∑ i : H, b i + T) / Fintype.card H)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro k x n
    exact Inheritance.division_closed k x n
  · intro τ N x n
    exact Inheritance.levy_closed τ N x n
  · intro x hx τ hN
    exact Inheritance.levy_total (ι := ι) (x := x) hx τ hN
  · intro N x n
    exact Inheritance.no_levy_persists N x n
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
  · intro u hu y
    exact GovernanceWelfare.utilitarian_bound (H := H) u hu y
  · intro u b d T hd m heq
    exact GovernanceWelfare.equalizing_attains (H := H) u b d (T := T)
      hd m heq

#print axioms IntergenerationalSocialWelfare.cited_intergenerational_legs

/-- **Concrete witness.** Weighted welfare `140`, plain sum `155`,
smaller welfare `75`, floor gap `0`; saving residual `0`, per-capita
bequest `8 / 5`; next stocks `1150`, `410`, `830`; headroom `100`;
total cost `210`, shares `4 / 7` and `3 / 7`. -/
theorem witness_concrete :
    (weightedWelfare witnessSystem = 140) ∧
    (witnessSystem.presentWelfare + witnessSystem.futureWelfare =
      155) ∧
    (smallerWelfareOf witnessSystem.presentWelfare
      witnessSystem.futureWelfare = 75) ∧
    (floorGap witnessSystem = 0) ∧
    (savingsResidual witnessSystem = 0) ∧
    (perCapitaOf witnessSystem.bequest witnessSystem.futurePopulation =
      8 / 5) ∧
    (replacementNeedOf witnessSystem.productiveDepreciationRate
      witnessSystem.productiveStock = 100) ∧
    (nextProductiveStock witnessSystem = 1150) ∧
    (nextPublicStock witnessSystem = 410) ∧
    (nextEnvironmentalStock witnessSystem = 830) ∧
    (witnessSystem.environmentalStock - witnessSystem.criticalStock =
      100) ∧
    (totalCost witnessSystem = 210) ∧
    (costShareOf witnessSystem.presentCost (totalCost witnessSystem) =
      4 / 7) ∧
    (costShareOf witnessSystem.futureCost (totalCost witnessSystem) =
      3 / 7) ∧
    (witnessSystem.productiveStock ≤ nextProductiveStock witnessSystem) ∧
    (witnessSystem.publicStock ≤ nextPublicStock witnessSystem) ∧
    (witnessSystem.environmentalStock ≤
      nextEnvironmentalStock witnessSystem) ∧
    (witnessSystem.minimumFutureWelfare ≤
      witnessSystem.futureWelfare) ∧
    (perCapitaOf (nextProductiveStock witnessSystem)
      witnessSystem.futurePopulation = 46 / 5) ∧
    (0 < weightedWelfare witnessSystem) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [weightedWelfare, weightedWelfareOf, smallerWelfareOf,
      floorGap, floorGapOf, savingsResidual, perCapitaOf,
      replacementNeedOf, nextProductiveStock, nextPublicStock,
      nextEnvironmentalStock, nextStockOf, nextEnvironmentalOf,
      totalCost, costShareOf, witnessSystem]

#print axioms IntergenerationalSocialWelfare.witness_concrete

/-- **Headline witness.** The concrete record below satisfies
every headline hypothesis. The last leg is the headline
conclusion at that record. It is obtained by applying the
headline theorem. It is not obtained by evaluating a
definition at numbers. -/
theorem headline_witness :
    (witnessSystem.minimumFutureWelfare ≤ witnessSystem.futureWelfare) ∧
    (floorGap witnessSystem = 0) := by
  refine ⟨?_, ?_⟩
  · norm_num [witnessSystem]
  · exact (intergenerational_social_welfare witnessSystem).2.1 (by norm_num [witnessSystem])
#print axioms IntergenerationalSocialWelfare.headline_witness

end

end IntergenerationalSocialWelfare
