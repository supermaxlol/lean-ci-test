/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import AutomationOwnership
import BalancedGrowthPath
import ComputeNetworkShockPropagation
import HardwareObsolescenceShocks

/-!
# Endogenous innovation and R&D (Stage 1370)

Roadmap 1367--1416, Milestone 11 (general production theory),
Stage 1370: innovation, research investment, technological
adoption and productivity growth. The landed base has growth
with technology supplied as an exogenous factor
(`BalancedGrowthPath.tech`, growing at a given rate `g`),
automation incidence (`AutomationOwnership.income`), capital
loss when a cheaper technology arrives
(`HardwareObsolescenceShocks.capital_loss`), and technology
shocks transmitted through network prices
(`ComputeNetworkShockPropagation.technology_shock_transmission`).
No landed stage derives the innovation rate itself from
research incentives. This stage does that in a scalar
quality-ladder economy, and states exactly where the
derivation stops.

An `InnovationEconomy` has current productivity
`productivity`, a quality `step` (a successful innovation
multiplies productivity by `step`), an `arrival` rate per unit
of research intensity, a `spillover` fraction of the
innovation gain that leaks to rivals and is not privately
appropriable, a quadratic research-cost curvature
`researchCost`, a fixed `adoptionCost`, a `displacement`
fraction of incumbent value destroyed by an innovation, and a
`wageShare` splitting revenue between wages and owners.
Research intensity `x` succeeds with probability `arrival * x`
(the linear-hazard region, stated as a hypothesis wherever it
is used as a probability). Prices are normalised so a unit of
productivity gain is a unit of revenue.

**Results.**

* `research_optimum`: research investment is derived, not
  supplied. Private expected marginal gain is
  `(1 - spillover) * arrival * (step - 1) * productivity`;
  against quadratic cost the unique maximiser is
  `optimalResearch = privateMarginalGain / researchCost`, the
  maximised profit is `privateMarginalGain ^ 2 /
  (2 * researchCost)`, and positive research is optimal
  exactly when the private marginal gain is positive. The
  profit gap at any other intensity is exactly
  `researchCost / 2 * (x - optimalResearch) ^ 2`.
* `private_underinvestment`: with spillovers in `(0, 1)` the
  privately optimal research intensity is the fraction
  `1 - spillover` of the socially optimal intensity (the same
  maximisation at the full social marginal gain), hence
  strictly below it. Spillovers drive a wedge between private
  and social research incentives, quantified exactly.
* `adoption_threshold_iff`: adopting the new technology is
  weakly profitable exactly when the quality step clears the
  threshold `1 + adoptionCost / productivity`, and the
  threshold rises with the adoption cost. Adoption is a
  threshold decision in the step size, not an assumption.
* `spillover_gap`: after an innovation the innovator stands
  at `step * productivity`, a rival absorbing the spillover
  stands between the old productivity and the innovator's,
  and the innovator's lead is exactly
  `(1 - spillover) * (step - 1) * productivity`. Full
  spillover erases the lead entirely.
* `creative_destruction_displacement`: an innovation
  displacing the fraction `displacement` of incumbent value
  `V` leaves `(1 - displacement) * V`, destroys exactly
  `displacement * V`, and at full displacement leaves zero.
  The landed capital-loss form of the same event (the cost
  gap capitalised, scrapping when running cost exceeds the
  new price) is cited whole in `cited_technology_legs`.
* `growth_accounting`: expected next productivity is
  `productivity * (1 + growthRate)` with
  `growthRate = (arrival * x) * (step - 1)` -- the extensive
  margin (arrival probability) times the intensive margin
  (step size) -- nonnegative, and zero exactly when research
  or the arrival rate is zero (given a genuine step).
* `balanced_innovation_rate`: under the stated scaling
  hypothesis that research-cost curvature is proportional to
  productivity (`researchCost = κ * productivity`, research
  bought in units of current output), the optimal research
  intensity `(1 - spillover) * arrival * (step - 1) / κ` and
  the balanced innovation rate
  `(1 - spillover) * (arrival * (step - 1)) ^ 2 / κ` are
  independent of the productivity level: growth is sustained
  by a constant research intensity, and the productivity path
  is the landed `BalancedGrowthPath.tech` path at that rate,
  now with the rate derived from incentives instead of
  supplied. Without the scaling hypothesis the optimal
  intensity moves with the level and no constant rate is
  claimed.
* `innovation_incidence`: a productivity step raising revenue
  from `R` to `step * R` raises household income (landed
  `AutomationOwnership.income`) by the wage channel
  `wageShare * wsh h * ((step - 1) * R)` plus the ownership
  channel `(1 - wageShare) * θ h * ((step - 1) * R)`. A
  wage-only household (`θ h = 0`) receives only the first
  channel.
* `duplication_NEGATIVE` (NEGATIVE): more R&D spending need
  not raise aggregate productivity. Under perfect duplication
  (two research programmes chasing the same idea, aggregate
  arrival driven by `max x₁ x₂`), doubling research spending
  from one programme at intensity `x` to two at intensity `x`
  leaves the aggregate productivity gain exactly unchanged
  and strictly lowers net aggregate return. Spending is not
  innovation.
* `owners_capture_all_gain_NEGATIVE` (NEGATIVE): innovation
  gains need not reach wages at all. If the wage share falls
  from `wageShare` to `wageShare / step` as revenue rises
  from `R` to `step * R`, the wage bill is exactly flat and
  owners capture the entire gain `(step - 1) * R`. Who
  receives innovation returns is decided by the wage share
  and ownership shares, not by the innovation itself.
* `witness_concrete`: non-vacuity at numbers. Productivity
  `2`, step `3 / 2`, arrival `1 / 4`, spillover `1 / 2`,
  research-cost curvature `1 / 2`, adoption cost `1 / 2`,
  displacement `1 / 3`, wage share `1 / 2`: social marginal
  gain `1 / 4`, private `1 / 8`, optimal research `1 / 4`
  against a social optimum of `1 / 2`, maximised research
  profit `1 / 64`, adoption gain `1 / 2` clearing the
  threshold step `5 / 4`, growth rate `1 / 32`, expected next
  productivity `33 / 16`, innovator `3` against rival `5 / 2`,
  incumbent value `6` displaced to `4`, duplicated research
  netting `1 / 32` against `3 / 64` unduplicated at the same
  aggregate gain `1 / 16`, and revenue `8` rising to `12`
  with the wage bill flat at `4` and owners gaining the full
  `4`.

**Supplied:** the quality step, arrival rate, spillover and
displacement fractions, research-cost curvature, adoption
cost, wage share, the linear arrival hazard, quadratic
research cost, perfect duplication in the NEGATIVE, and the
cost-scaling hypothesis in the balanced-rate result.
**Derived:** the optimal research intensity and its value,
the private/social underinvestment wedge, the adoption
threshold, the innovator's lead over spillover-fed rivals,
displaced incumbent value, the growth-accounting identity,
the balanced innovation rate under scaling, the incidence
decomposition, and both NEGATIVEs.

**Built on.** `BalancedGrowthPath` (`tech`, `tech_succ`,
`tech_pos`, `tech_zero`: the exogenous technology path whose
rate this stage derives), `AutomationOwnership` (`income`,
`income_total`, `assetless_income`, `income_tendsto`: the
wage/ownership incidence split), `HardwareObsolescenceShocks`
(`V`, `capital_loss`, `loss_pos`, `scrapped`: creative
destruction as capital loss on the old vintage),
`ComputeNetworkShockPropagation`
(`technology_shock_transmission`: technology shocks through
network prices to owners' residual). Every cited statement is
used as proved there, not re-derived.

**Status: PARTIAL.** The scalar quality-ladder derivation is
complete as stated: one productivity level, one step size,
linear arrival hazard, quadratic research cost, spillover as
a fixed leaked fraction. Not yet joined: innovation inside
the general production equilibrium of Stage 1371, research
labour drawn from the same labour supply that produces output
(no resource constraint coupling `x` to production here),
patent length or licensing design that would endogenise the
spillover fraction, multi-step ladders with step size itself
chosen, and any empirical calibration of arrival or step.

**Not claimed.** No claim that the linear hazard or quadratic
cost describes any real research process, no optimal patent
or subsidy policy (the underinvestment wedge is measured, not
corrected), no welfare ranking of duplication against
coordination beyond the stated net-return comparison, no
claim that wage shares do fall as in the NEGATIVE -- only
that innovation alone does not prevent it -- and no number
about any real economy's productivity growth.
-/

namespace EndogenousInnovationAndRND

open scoped BigOperators

/-- A scalar quality-ladder innovation economy: current
`productivity`, quality `step` per successful innovation,
`arrival` rate per unit of research intensity, `spillover`
fraction of the gain leaked to rivals, quadratic
research-cost curvature `researchCost`, fixed `adoptionCost`,
`displacement` fraction of incumbent value destroyed, and
`wageShare` of revenue. Each field on its own line with its
own type. -/
structure InnovationEconomy where
  productivity : ℝ
  step : ℝ
  arrival : ℝ
  spillover : ℝ
  researchCost : ℝ
  adoptionCost : ℝ
  displacement : ℝ
  wageShare : ℝ

#print axioms EndogenousInnovationAndRND.InnovationEconomy

/-- Social expected marginal gain of research: arrival rate
times the productivity step gain. -/
def socialMarginalGain (e : InnovationEconomy) : ℝ :=
  e.arrival * (e.step - 1) * e.productivity

#print axioms EndogenousInnovationAndRND.socialMarginalGain

/-- Private expected marginal gain: the share of the social
gain the innovator appropriates after spillovers leak. -/
def privateMarginalGain (e : InnovationEconomy) : ℝ :=
  (1 - e.spillover) * socialMarginalGain e

#print axioms EndogenousInnovationAndRND.privateMarginalGain

/-- Expected private profit of research intensity `x`:
private marginal gain times intensity, less quadratic cost. -/
noncomputable def researchProfit (e : InnovationEconomy) (x : ℝ) : ℝ :=
  privateMarginalGain e * x - e.researchCost / 2 * x ^ 2

#print axioms EndogenousInnovationAndRND.researchProfit

/-- The privately optimal research intensity: private
marginal gain over cost curvature. -/
noncomputable def optimalResearch (e : InnovationEconomy) : ℝ :=
  privateMarginalGain e / e.researchCost

#print axioms EndogenousInnovationAndRND.optimalResearch

/-- The socially optimal research intensity: the same
maximisation at the full social marginal gain. -/
noncomputable def socialOptimalResearch (e : InnovationEconomy) : ℝ :=
  socialMarginalGain e / e.researchCost

#print axioms EndogenousInnovationAndRND.socialOptimalResearch

/-- Net gain from adopting the new technology: the step gain
less the fixed adoption cost. -/
def adoptionGain (e : InnovationEconomy) : ℝ :=
  (e.step - 1) * e.productivity - e.adoptionCost

#print axioms EndogenousInnovationAndRND.adoptionGain

/-- The innovator's productivity after a successful
innovation. -/
def innovatorProductivity (e : InnovationEconomy) : ℝ :=
  e.step * e.productivity

#print axioms EndogenousInnovationAndRND.innovatorProductivity

/-- A rival's productivity after absorbing the spillover
fraction of the innovator's step. -/
def rivalProductivity (e : InnovationEconomy) : ℝ :=
  (1 + e.spillover * (e.step - 1)) * e.productivity

#print axioms EndogenousInnovationAndRND.rivalProductivity

/-- Incumbent value surviving displacement by an
innovation. -/
def displacedValue (e : InnovationEconomy) (V : ℝ) : ℝ :=
  (1 - e.displacement) * V

#print axioms EndogenousInnovationAndRND.displacedValue

/-- Expected productivity growth rate at research intensity
`x`: arrival probability times step size. -/
def growthRate (e : InnovationEconomy) (x : ℝ) : ℝ :=
  e.arrival * x * (e.step - 1)

#print axioms EndogenousInnovationAndRND.growthRate

/-- Expected next productivity: no innovation with
probability `1 - arrival * x`, the step with probability
`arrival * x`. -/
def expectedNextProductivity (e : InnovationEconomy)
    (x : ℝ) : ℝ :=
  (1 - e.arrival * x) * e.productivity
    + e.arrival * x * (e.step * e.productivity)

#print axioms EndogenousInnovationAndRND.expectedNextProductivity

/-- The productivity path at constant research intensity:
the landed balanced-growth technology path at the derived
growth rate. -/
def productivityPath (e : InnovationEconomy) (x : ℝ)
    (t : ℕ) : ℝ :=
  e.productivity * BalancedGrowthPath.tech (growthRate e x) t

#print axioms EndogenousInnovationAndRND.productivityPath

/-- Aggregate productivity gain under perfect duplication:
two programmes chase the same idea, so aggregate arrival is
driven by the larger intensity, not the sum. -/
def duplicatedGain (e : InnovationEconomy) (x₁ : ℝ)
    (x₂ : ℝ) : ℝ :=
  e.arrival * max x₁ x₂ * (e.step - 1) * e.productivity

#print axioms EndogenousInnovationAndRND.duplicatedGain

/-- Net aggregate return under duplication: the duplicated
gain less both programmes' quadratic research costs. -/
noncomputable def netDuplicated (e : InnovationEconomy) (x₁ : ℝ)
    (x₂ : ℝ) : ℝ :=
  duplicatedGain e x₁ x₂
    - e.researchCost / 2 * (x₁ ^ 2 + x₂ ^ 2)

#print axioms EndogenousInnovationAndRND.netDuplicated

/-- **Research investment is derived from returns.** At
positive cost curvature, `optimalResearch` maximises expected
private research profit, the profit gap at any other
intensity is exactly `researchCost / 2` times the squared
deviation, maximised profit is
`privateMarginalGain ^ 2 / (2 * researchCost)`, and positive
research is optimal exactly when the private marginal gain
is positive. -/
theorem research_optimum {e : InnovationEconomy}
    (hc : 0 < e.researchCost) :
    (∀ x : ℝ, researchProfit e x
      ≤ researchProfit e (optimalResearch e)) ∧
    (∀ x : ℝ, researchProfit e (optimalResearch e)
        - researchProfit e x
      = e.researchCost / 2 * (x - optimalResearch e) ^ 2) ∧
    researchProfit e (optimalResearch e)
      = privateMarginalGain e ^ 2 / (2 * e.researchCost) ∧
    (0 < optimalResearch e ↔ 0 < privateMarginalGain e) := by
  have hc' : e.researchCost ≠ 0 := hc.ne'
  have hgap : ∀ x : ℝ, researchProfit e (optimalResearch e)
        - researchProfit e x
      = e.researchCost / 2 * (x - optimalResearch e) ^ 2 := by
    intro x
    unfold researchProfit optimalResearch
    field_simp
    ring
  refine ⟨fun x : ℝ => by
    have h := hgap x
    have hnonneg : 0 ≤ e.researchCost / 2
        * (x - optimalResearch e) ^ 2 :=
      mul_nonneg (by linarith) (sq_nonneg _)
    linarith, hgap, ?_, ?_⟩
  · unfold researchProfit optimalResearch
    field_simp
    ring
  · constructor
    · intro h
      have heq : privateMarginalGain e
          = optimalResearch e * e.researchCost := by
        unfold optimalResearch
        field_simp
      rw [heq]
      exact mul_pos h hc
    · intro h
      unfold optimalResearch
      exact div_pos h hc

#print axioms EndogenousInnovationAndRND.research_optimum

/-- **Spillovers wedge private research below the social
optimum.** With spillover in `(0, 1)`, positive social
marginal gain and positive cost curvature, privately optimal
research is exactly the fraction `1 - spillover` of socially
optimal research, hence strictly less. The innovator does
not internalise the leaked gain, and research is
underprovided relative to the social maximisation by exactly
the leaked fraction. -/
theorem private_underinvestment {e : InnovationEconomy}
    (hσ0 : 0 < e.spillover) (_hσ1 : e.spillover < 1)
    (hb : 0 < socialMarginalGain e)
    (hc : 0 < e.researchCost) :
    optimalResearch e
        = (1 - e.spillover) * socialOptimalResearch e ∧
    optimalResearch e < socialOptimalResearch e := by
  have heq : optimalResearch e
      = (1 - e.spillover) * socialOptimalResearch e := by
    unfold optimalResearch socialOptimalResearch
      privateMarginalGain
    ring
  have hpos : 0 < socialOptimalResearch e := by
    unfold socialOptimalResearch
    exact div_pos hb hc
  refine ⟨heq, ?_⟩
  rw [heq]
  nlinarith [mul_pos hσ0 hpos]

#print axioms EndogenousInnovationAndRND.private_underinvestment

/-- **Adoption is a threshold decision.** Adopting the new
technology is weakly profitable exactly when the quality
step clears `1 + adoptionCost / productivity`; the threshold
rises with the adoption cost. Small steps are not adopted at
any arrival rate: invention and adoption are separate
margins. -/
theorem adoption_threshold_iff {e : InnovationEconomy}
    (hA : 0 < e.productivity) :
    (0 ≤ adoptionGain e
      ↔ 1 + e.adoptionCost / e.productivity ≤ e.step) ∧
    ∀ c₁ : ℝ, ∀ c₂ : ℝ, c₁ ≤ c₂ →
      1 + c₁ / e.productivity ≤ 1 + c₂ / e.productivity := by
  constructor
  · constructor
    · intro h
      unfold adoptionGain at h
      have hle : e.adoptionCost / e.productivity
          ≤ e.step - 1 := by
        rw [div_le_iff₀ hA]
        linarith
      linarith
    · intro h
      unfold adoptionGain
      have hle : e.adoptionCost / e.productivity
          ≤ e.step - 1 := by linarith
      have hmul : e.adoptionCost
          ≤ (e.step - 1) * e.productivity :=
        (div_le_iff₀ hA).mp hle
      linarith
  · intro c₁ c₂ h
    have hdiv := (div_le_div_iff_of_pos_right hA).mpr h
    linarith

#print axioms EndogenousInnovationAndRND.adoption_threshold_iff

/-- **Spillovers set the innovator's lead.** After an
innovation a rival absorbing the spillover stands between the
old productivity and the innovator's, and the innovator's
lead is exactly
`(1 - spillover) * (step - 1) * productivity`. Full spillover
erases the lead: the rival catches up completely. -/
theorem spillover_gap {e : InnovationEconomy}
    (hA : 0 < e.productivity) (hstep : 1 ≤ e.step)
    (hσ0 : 0 ≤ e.spillover) (hσ1 : e.spillover ≤ 1) :
    e.productivity ≤ rivalProductivity e ∧
    rivalProductivity e ≤ innovatorProductivity e ∧
    innovatorProductivity e - rivalProductivity e
      = (1 - e.spillover) * (e.step - 1) * e.productivity ∧
    (e.spillover = 1 →
      rivalProductivity e = innovatorProductivity e) := by
  have hstep' : 0 ≤ e.step - 1 := by linarith
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold rivalProductivity
    nlinarith [mul_nonneg (mul_nonneg hσ0 hstep') hA.le]
  · unfold rivalProductivity innovatorProductivity
    nlinarith [mul_nonneg (mul_nonneg (by linarith : (0 : ℝ)
      ≤ 1 - e.spillover) hstep') hA.le]
  · unfold rivalProductivity innovatorProductivity
    ring
  · intro hσ
    unfold rivalProductivity innovatorProductivity
    rw [hσ]
    ring

#print axioms EndogenousInnovationAndRND.spillover_gap

/-- **Creative destruction displaces incumbent value.** An
innovation displacing the fraction `displacement` of
incumbent value `V` leaves a nonnegative surviving value no
larger than `V`, destroys exactly `displacement * V`, and at
full displacement leaves zero. The gain to the innovator and
the loss to the incumbent are the same event seen from two
sides; the landed capital-loss accounting is cited in
`cited_technology_legs`. -/
theorem creative_destruction_displacement
    {e : InnovationEconomy} {V : ℝ}
    (hd0 : 0 ≤ e.displacement) (hd1 : e.displacement ≤ 1)
    (hV : 0 ≤ V) :
    0 ≤ displacedValue e V ∧
    displacedValue e V ≤ V ∧
    V - displacedValue e V = e.displacement * V ∧
    (e.displacement = 1 → displacedValue e V = 0) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold displacedValue
    exact mul_nonneg (by linarith) hV
  · unfold displacedValue
    nlinarith [mul_nonneg hd0 hV]
  · unfold displacedValue
    ring
  · intro hd
    unfold displacedValue
    rw [hd]
    ring

#print axioms EndogenousInnovationAndRND.creative_destruction_displacement

/-- **Growth accounting.** Expected next productivity is
current productivity times one plus the growth rate, the
growth rate factors as arrival probability (extensive
margin) times step size (intensive margin), it is
nonnegative, expected productivity does not fall, and growth
is zero exactly when research intensity or the arrival rate
is zero, given a genuine step. -/
theorem growth_accounting {e : InnovationEconomy} {x : ℝ}
    (hA : 0 < e.productivity) (harr : 0 ≤ e.arrival)
    (hstep : 1 < e.step) (hx : 0 ≤ x)
    (hp : e.arrival * x ≤ 1) :
    expectedNextProductivity e x
        = e.productivity * (1 + growthRate e x) ∧
    growthRate e x = (e.arrival * x) * (e.step - 1) ∧
    0 ≤ growthRate e x ∧
    e.productivity ≤ expectedNextProductivity e x ∧
    e.arrival * x ≤ 1 ∧
    (growthRate e x = 0 ↔ x = 0 ∨ e.arrival = 0) := by
  have hstep' : 0 < e.step - 1 := by linarith
  have hg : 0 ≤ growthRate e x := by
    unfold growthRate
    exact mul_nonneg (mul_nonneg harr hx) hstep'.le
  refine ⟨?_, ?_, hg, ?_, hp, ?_⟩
  · unfold expectedNextProductivity growthRate
    ring
  · unfold growthRate
    ring
  · unfold expectedNextProductivity
    nlinarith [mul_nonneg (mul_nonneg harr hx)
      (mul_nonneg hstep'.le hA.le)]
  · have hs : e.step - 1 ≠ 0 :=
      sub_ne_zero.mpr (ne_of_gt hstep)
    unfold growthRate
    simp only [mul_eq_zero, hs, or_false]
    tauto

#print axioms EndogenousInnovationAndRND.growth_accounting

/-- **Balanced innovation rate under cost scaling.** If
research-cost curvature scales with productivity
(`researchCost = κ * productivity`: research is bought in
units of current output), the optimal research intensity and
the growth rate it delivers are pinned by arrival, step,
spillover and `κ` alone, independent of the productivity
level -- a constant research intensity sustains constant
growth, and the productivity path is the landed
balanced-growth technology path at that derived rate,
growing by the factor `1 + growthRate` each period and
staying positive. Without the scaling hypothesis no constant
rate is claimed: the optimal intensity then moves with the
level. -/
theorem balanced_innovation_rate {e : InnovationEconomy}
    {κ : ℝ} (hA : 0 < e.productivity) (hκ : 0 < κ)
    (hscale : e.researchCost = κ * e.productivity) :
    optimalResearch e
        = (1 - e.spillover) * e.arrival * (e.step - 1) / κ ∧
    growthRate e (optimalResearch e)
        = (1 - e.spillover) * (e.arrival * (e.step - 1)) ^ 2
          / κ ∧
    (∀ x : ℝ, ∀ t : ℕ, productivityPath e x (t + 1)
      = (1 + growthRate e x) * productivityPath e x t) ∧
    (∀ x : ℝ, 0 ≤ growthRate e x → ∀ t : ℕ,
      0 < productivityPath e x t) := by
  have hA' : e.productivity ≠ 0 := hA.ne'
  have hκ' : κ ≠ 0 := hκ.ne'
  have hopt : optimalResearch e
      = (1 - e.spillover) * e.arrival * (e.step - 1) / κ := by
    unfold optimalResearch privateMarginalGain
      socialMarginalGain
    rw [hscale]
    field_simp
  refine ⟨hopt, ?_, ?_, ?_⟩
  · unfold growthRate
    rw [hopt]
    field_simp
  · intro x t
    unfold productivityPath
    rw [BalancedGrowthPath.tech_succ (growthRate e x) t]
    ring
  · intro x hg t
    unfold productivityPath
    exact mul_pos hA
      (BalancedGrowthPath.tech_pos (by linarith) t)

#print axioms EndogenousInnovationAndRND.balanced_innovation_rate

/-- **Incidence of innovation returns: wages against
ownership.** A productivity step raising revenue from `R` to
`step * R` raises household income (landed
`AutomationOwnership.income`) by a wage channel proportional
to the household's wage share and an ownership channel
proportional to its ownership share `θ h`. A wage-only
household receives only the wage channel: owning none of the
innovating capital means the ownership channel of the gain
passes it by entirely. -/
theorem innovation_incidence {e : InnovationEconomy}
    {H : Type*} (wsh : H → ℝ) (θ : H → ℝ) (h : H) {R : ℝ} :
    AutomationOwnership.income wsh θ (e.step * R)
        e.wageShare h
      - AutomationOwnership.income wsh θ R e.wageShare h
      = e.wageShare * wsh h * ((e.step - 1) * R)
        + (1 - e.wageShare) * θ h * ((e.step - 1) * R) ∧
    (θ h = 0 →
      AutomationOwnership.income wsh θ (e.step * R)
          e.wageShare h
        - AutomationOwnership.income wsh θ R e.wageShare h
        = e.wageShare * wsh h * ((e.step - 1) * R)) := by
  constructor
  · unfold AutomationOwnership.income
    ring
  · intro hθ
    unfold AutomationOwnership.income
    rw [hθ]
    ring

#print axioms EndogenousInnovationAndRND.innovation_incidence

/-- **NEGATIVE: more R&D spending need not raise aggregate
productivity.** Under perfect duplication -- two programmes
chasing the same idea, aggregate arrival driven by the larger
intensity -- moving from one programme at intensity `x` to
two programmes at intensity `x` doubles research spending,
leaves the aggregate productivity gain exactly unchanged, and
strictly lowers net aggregate return. Aggregate R&D spending
is not a measure of aggregate innovation. -/
theorem duplication_NEGATIVE {e : InnovationEconomy}
    {x : ℝ} (hx : 0 < x) (hc : 0 < e.researchCost) :
    duplicatedGain e x x = duplicatedGain e x 0 ∧
    netDuplicated e x x < netDuplicated e x 0 ∧
    x < x + x := by
  have hgain : duplicatedGain e x x = duplicatedGain e x 0 := by
    unfold duplicatedGain
    rw [max_self, max_eq_left hx.le]
  refine ⟨hgain, ?_, by linarith⟩
  unfold netDuplicated
  rw [hgain]
  nlinarith [mul_pos hc (sq_pos_of_pos hx)]

#print axioms EndogenousInnovationAndRND.duplication_NEGATIVE

/-- **NEGATIVE: innovation gains can bypass wages
entirely.** If the wage share falls from `wageShare` to
`wageShare / step` as revenue rises from `R` to `step * R`,
the wage bill is exactly unchanged and owners capture the
entire innovation gain `(step - 1) * R`, which is positive.
Productivity growth alone implies nothing about wage growth;
the split is decided by shares and ownership, not by the
innovation. -/
theorem owners_capture_all_gain_NEGATIVE
    {e : InnovationEconomy} {R : ℝ}
    (hR : 0 < R) (hstep : 1 < e.step) :
    (e.wageShare / e.step) * (e.step * R)
        = e.wageShare * R ∧
    (1 - e.wageShare / e.step) * (e.step * R)
        - (1 - e.wageShare) * R
      = (e.step - 1) * R ∧
    0 < (e.step - 1) * R ∧
    e.step * R - R = (e.step - 1) * R := by
  have hstep' : e.step ≠ 0 :=
    ne_of_gt (by linarith : (0 : ℝ) < e.step)
  refine ⟨?_, ?_, mul_pos (by linarith) hR, by ring⟩
  · field_simp
  · field_simp
    ring

#print axioms EndogenousInnovationAndRND.owners_capture_all_gain_NEGATIVE

/-- **The cited legs, whole.** Landed balanced growth: the
technology path multiplies by `1 + g` each period, stays
positive, and starts at one -- the path whose rate this stage
derives. Landed automation incidence: household incomes sum
to revenue at every wage share, an assetless household
receives only its wage channel, and as the labour share
vanishes income converges to the ownership share of revenue.
Landed obsolescence: when a cheaper technology arrives the
old unit's capital loss is the cost gap capitalised, the loss
is positive, and below running cost the unit is scrapped for
its whole cost -- creative destruction on the old vintage.
Landed network transmission: a unit-cost increase at any
nodes raises the ownership price at every node, with the
final-demand value increase exactly the owners' residual
increase plus the unit-cost increase on gross output. These
are cited as proved in their stages. -/
theorem cited_technology_legs :
    (∀ g : ℝ, ∀ t : ℕ, 0 < 1 + g →
      BalancedGrowthPath.tech g (t + 1)
          = BalancedGrowthPath.tech g t * (1 + g) ∧
      0 < BalancedGrowthPath.tech g t ∧
      BalancedGrowthPath.tech g 0 = 1) ∧
    (∀ {H : Type*} [Fintype H] (wsh : H → ℝ) (θ : H → ℝ)
        (R : ℝ) (lam : ℝ),
      (∑ h : H, wsh h = 1) → (∑ h : H, θ h = 1) →
      (∑ h : H, AutomationOwnership.income wsh θ R lam h)
          = R ∧
      ∀ h : H, θ h = 0 →
        AutomationOwnership.income wsh θ R lam h
          = lam * wsh h * R) ∧
    (∀ {H : Type*} [Fintype H] (wsh : H → ℝ) (θ : H → ℝ)
        (R : ℝ) (h : H),
      Filter.Tendsto
        (fun lam : ℝ =>
          AutomationOwnership.income wsh θ R lam h)
        (nhds 0) (nhds (θ h * R))) ∧
    (∀ {q : ℝ} {u : ℝ} {δh : ℝ} {ρ : ℝ},
      0 < δh + ρ →
      (∀ c' : ℝ, HardwareObsolescenceShocks.V u δh ρ c'
        = q - ((u + q * (δh + ρ)) - c') / (δh + ρ)) ∧
      (∀ c' : ℝ, c' < u + q * (δh + ρ) →
        HardwareObsolescenceShocks.V u δh ρ c' < q) ∧
      (∀ c' : ℝ, c' < u →
        c' - u < 0 ∧
        HardwareObsolescenceShocks.V u δh ρ c' < 0 ∧
        max (HardwareObsolescenceShocks.V u δh ρ c') 0 = 0 ∧
        q - max (HardwareObsolescenceShocks.V u δh ρ c') 0
          = q)) ∧
    (∀ {J : Type*} [Fintype J] {A : J → J → ℝ}
        {π : ℝ} {w : ℝ} {w' : ℝ}
        {l : J → ℝ} {l' : J → ℝ} {p : J → ℝ} {p' : J → ℝ}
        {c : J → ℝ} {x : J → ℝ},
      (∀ g : J, ∀ j : J, 0 ≤ A g j) → 0 ≤ π →
      SelfReproduction.Productive
          (fun j : J => fun g : J => (1 + π) * A g j) →
      (∀ j : J, p j
        = (1 + π) * SelfReproduction.vecMul p A j + w * l j) →
      (∀ j : J, p' j
        = (1 + π) * SelfReproduction.vecMul p' A j
          + w' * l' j) →
      (∀ j : J, w * l j ≤ w' * l' j) →
      (∀ g : J, 0 ≤ c g) →
      ComputeNetworkShockPropagation.Serves A c x →
      (∀ j : J, p j ≤ p' j) ∧
      (∑ g : J, p g * c g ≤ ∑ g : J, p' g * c g) ∧
      (∑ g : J, p' g * c g - ∑ g : J, p g * c g
        = π * (∑ j : J,
              SelfReproduction.vecMul p' A j * x j
            - ∑ j : J,
              SelfReproduction.vecMul p A j * x j)
          + (w' * ∑ j : J, l' j * x j
            - w * ∑ j : J, l j * x j))) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro g t hg
    exact ⟨BalancedGrowthPath.tech_succ g t,
      BalancedGrowthPath.tech_pos hg t,
      BalancedGrowthPath.tech_zero g⟩
  · intro H _ wsh θ R lam hw hθ
    exact ⟨AutomationOwnership.income_total wsh θ R lam hw hθ,
      fun h : H => fun h0 : θ h = 0 =>
        AutomationOwnership.assetless_income wsh θ R lam h h0⟩
  · intro H _ wsh θ R h
    exact AutomationOwnership.income_tendsto wsh θ R h
  · intro q u δh ρ hr
    exact ⟨fun c' : ℝ =>
        HardwareObsolescenceShocks.capital_loss
          (q := q) (u := u) (δh := δh) (ρ := ρ) hr c',
      fun c' : ℝ => fun hc : c' < u + q * (δh + ρ) =>
        HardwareObsolescenceShocks.loss_pos
          (q := q) (u := u) (δh := δh) (ρ := ρ) hr hc,
      fun c' : ℝ => fun hc : c' < u =>
        HardwareObsolescenceShocks.scrapped
          (q := q) (u := u) (δh := δh) (ρ := ρ) hr hc⟩
  · intro J _ A π w w' l l' p p' c x hA hπ hPπ hp hp'
      hcost hc hx
    exact ComputeNetworkShockPropagation.technology_shock_transmission
      (J := J) (A := A) (π := π) (w := w) (w' := w')
      (l := l) (l' := l') (p := p) (p' := p') (c := c)
      (x := x) hA hπ hPπ hp hp' hcost hc hx

#print axioms EndogenousInnovationAndRND.cited_technology_legs

/-- The witness economy: productivity `2`, step `3 / 2`,
arrival `1 / 4`, spillover `1 / 2`, research-cost curvature
`1 / 2` (so `κ = 1 / 4` under the scaling hypothesis),
adoption cost `1 / 2`, displacement `1 / 3`, wage share
`1 / 2`. -/
noncomputable def witnessEconomy : InnovationEconomy where
  productivity := 2
  step := 3 / 2
  arrival := 1 / 4
  spillover := 1 / 2
  researchCost := 1 / 2
  adoptionCost := 1 / 2
  displacement := 1 / 3
  wageShare := 1 / 2

#print axioms EndogenousInnovationAndRND.witnessEconomy

/-- **Non-vacuity witness.** Every headline quantity at the
witness numbers: social marginal gain `1 / 4`, private
`1 / 8`, optimal research `1 / 4` against social optimum
`1 / 2`, maximised research profit `1 / 64`, adoption gain
`1 / 2` clearing threshold step `5 / 4`, growth rate `1 / 32`
and expected next productivity `33 / 16`, innovator `3`
against rival `5 / 2`, incumbent value `6` displaced to `4`,
duplicated research gaining the same `1 / 16` while netting
`1 / 32` against `3 / 64`, the balanced-rate formulas at
`κ = 1 / 4`, the productivity path reaching `33 / 16` after
one period, and revenue `8` rising to `12` with the wage
bill flat at `4` while owners gain the full `4`. -/
theorem witness_concrete :
    socialMarginalGain witnessEconomy = 1 / 4 ∧
    privateMarginalGain witnessEconomy = 1 / 8 ∧
    optimalResearch witnessEconomy = 1 / 4 ∧
    socialOptimalResearch witnessEconomy = 1 / 2 ∧
    optimalResearch witnessEconomy
      < socialOptimalResearch witnessEconomy ∧
    researchProfit witnessEconomy
        (optimalResearch witnessEconomy) = 1 / 64 ∧
    adoptionGain witnessEconomy = 1 / 2 ∧
    1 + witnessEconomy.adoptionCost
        / witnessEconomy.productivity = 5 / 4 ∧
    growthRate witnessEconomy
        (optimalResearch witnessEconomy) = 1 / 32 ∧
    expectedNextProductivity witnessEconomy
        (optimalResearch witnessEconomy) = 33 / 16 ∧
    innovatorProductivity witnessEconomy = 3 ∧
    rivalProductivity witnessEconomy = 5 / 2 ∧
    displacedValue witnessEconomy 6 = 4 ∧
    duplicatedGain witnessEconomy (1 / 4) (1 / 4) = 1 / 16 ∧
    duplicatedGain witnessEconomy (1 / 4) 0 = 1 / 16 ∧
    netDuplicated witnessEconomy (1 / 4) (1 / 4) = 1 / 32 ∧
    netDuplicated witnessEconomy (1 / 4) 0 = 3 / 64 ∧
    (1 - witnessEconomy.spillover) * witnessEconomy.arrival
        * (witnessEconomy.step - 1) / (1 / 4) = 1 / 4 ∧
    (1 - witnessEconomy.spillover)
        * (witnessEconomy.arrival
          * (witnessEconomy.step - 1)) ^ 2 / (1 / 4)
      = 1 / 32 ∧
    productivityPath witnessEconomy (1 / 4) 1 = 33 / 16 ∧
    (witnessEconomy.wageShare / witnessEconomy.step)
        * (witnessEconomy.step * 8) = 4 ∧
    witnessEconomy.wageShare * 8 = 4 ∧
    (1 - witnessEconomy.wageShare / witnessEconomy.step)
        * (witnessEconomy.step * 8)
      - (1 - witnessEconomy.wageShare) * 8 = 4 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [witnessEconomy, socialMarginalGain,
      privateMarginalGain, optimalResearch,
      socialOptimalResearch, researchProfit, adoptionGain,
      growthRate, expectedNextProductivity,
      innovatorProductivity, rivalProductivity,
      displacedValue, duplicatedGain, netDuplicated,
      productivityPath, BalancedGrowthPath.tech]

#print axioms EndogenousInnovationAndRND.witness_concrete

end EndogenousInnovationAndRND
