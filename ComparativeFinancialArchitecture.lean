/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import ConstitutionComparison
import GovernanceComparison
import EquityDebt
import FinancingClaims

/-!
# Comparative financial architecture (Stage 1410)

Roadmap 1367--1416, Milestone 19 (1407--1411), Stage 1410: matched
comparisons of debt-based, equity-based, ownership-based and mixed
financial architectures. The landed base already has the pieces
separately: between two mixed payout rules neither beats the other on both
the floor and the reward for holding more (`ConstitutionComparison.no_dominance`,
Stage 1094); a mixed payout rule pays out exactly the stated total, gives
every holder at least the stated floor, and separates two holders by the
stated share gap (`GovernanceComparison.mix_total`, `mix_floor`,
`mix_gap`, Stage 1088); with only equity and debt traded, shares summing
to one clear the equity side with no bond outstanding
(`EquityDebt.equity_debt_clears`, Stage 285); and claims above the assets
cannot all be paid at par, while payment at net asset value pays out
exactly the assets (`FinancingClaims.par_trilemma`, `nav_total`). The
neighbouring Milestone 19 stages state the rest of the empirical programme
in prose for this stage: the observable implications to be taken to data
(1407), identification and calibration (1408), the evidence dataset
(1409), and out-of-sample validation (1411). What no landed stage joins is
the comparison question stated before any data are consulted: given a
common matched baseline capital and population, a matching tolerance, each
architecture's baseline capital, output, investment, downside loss, claims
and broad ownership share, common assets and reserves, and a mixed
architecture weight on the ownership-based side, which differences between
the architectures the stated numbers support, which they do not, and
exactly where the boundaries lie -- an unmatched baseline, a mixed weight
outside the unit interval giving a value outside both sides, claims beyond
assets plus reserves, and an output gain bought with a larger downside
loss so that neither side dominates. This stage builds that join.

The restricted layer is four stated architectures at one matched baseline,
with no dataset in hand and none claimed. Every number is a supplied
baseline, a supplied outcome, or a supplied weight; a comparison here is a
conditional arithmetic statement of the form: if the baselines match and
the outcomes take these values, then the stated gap, ratio, cover surplus,
or mixed value must take that value. Nothing is estimated, sampled, or
attributed to an architecture as a cause in this layer, and no outcome is
asserted to occur under any real financial architecture.

**Results.**

* `matching_conditions`: each architecture's matching residual is its
  baseline capital less the common baseline capital; it is zero exactly
  when that baseline equals the common baseline, all four zero residuals
  give pairwise equal baselines, and a residual within tolerance lies
  between minus tolerance and tolerance.
* `output_comparison`: the ownership-less-debt output gap is positive
  exactly when ownership output exceeds debt output, and likewise for
  equity against debt and ownership against equity; the ownership-debt
  gap is the ownership-equity gap plus the equity-debt gap.
* `investment_comparison`: the ownership-less-debt investment gap is
  positive exactly when ownership investment exceeds debt investment, the
  three pairwise gaps add in the same chain, and extra ownership
  investment raises the gap by exactly the extra amount.
* `downside_loss_comparison`: the downside loss reduction is debt loss
  less ownership loss, positive exactly when ownership loss is below debt
  loss; equity loss between the two splits the reduction into the two
  stated parts.
* `claims_and_cover_comparison`: each architecture's cover surplus is
  assets plus reserves less its claims, non-negative exactly when its
  claims are within assets plus reserves; the ownership-less-debt cover
  surplus difference is exactly the debt-less-ownership claims reduction.
* `broad_ownership_comparison`: the broad share gap is ownership broad
  share less debt broad share, positive exactly when the ownership share
  exceeds the debt share; complements to one reverse the gap, and equal
  shares give a zero gap.
* `mixed_architecture_construction`: the mixed value at weight `w` on the
  ownership side is `w` times the ownership value plus `1 - w` times the
  debt value; at weight zero it is the debt value, at weight one the
  ownership value, and between zero and one it lies between debt and
  ownership values when debt does not exceed ownership.
* `mixed_outcomes_and_residuals`: each mixed outcome residual is the
  mixed outcome less the weighted mix of the ownership and debt outcomes;
  zero residuals give the mixed output, investment, downside loss, claims
  and broad share as exactly those weighted mixes.
* `dominance_and_tradeoff`: ownership dominates debt on the stated
  criteria exactly when output and investment and broad share are at
  least the debt values and downside loss and claims are at most the debt
  values; higher output with higher downside loss rules out dominance in
  either direction on those two criteria together.
* `ratio_and_per_capita_comparison`: the ownership-to-debt output ratio
  exceeds one exactly when ownership output exceeds positive debt output;
  per-capita outputs are outputs over the common population, and the
  per-capita gap is the output gap over population.
* `tolerance_and_material_difference`: an output gap lies within
  tolerance exactly when it is between minus tolerance and tolerance, and
  exceeds tolerance in absolute value exactly when it is below minus
  tolerance or above tolerance; a gap above tolerance is positive at
  non-negative tolerance.
* `joint_matched_comparison`: under zero matching residuals, zero mixed
  outcome residuals, and claims within cover for ownership and debt, all
  baselines equal the common baseline, mixed outcomes are the weighted
  mixes, both cover surpluses are non-negative, and the output gap chain
  adds up.
* `scale_and_units_architecture`: scaling ownership and debt outputs by
  the same non-zero factor leaves their ratio unchanged; scaling the
  mixed construction scales its value; per-capita output times population
  returns output at non-zero population.
* `comparative_financial_architecture` (headline): under the stated
  matching, mixed-construction and cover conditions, all baselines equal
  the common baseline, mixed outcomes are the weighted mixes, ownership
  and debt claims are covered, the output and investment gap chains add
  up, the cover surplus difference is the claims reduction, and the
  downside loss reduction is debt loss less ownership loss.
* `unmatched_baseline_NEGATIVE` (NEGATIVE): a debt baseline capital of
  `1800` against a common baseline of `2000` leaves a matching residual of
  `-200`, outside a tolerance of `25` by `175`. An unmatched comparison
  does not compare architectures at one baseline.
* `mixed_weight_outside_unit_NEGATIVE` (NEGATIVE): at weight `6 / 5`, the
  mix of ownership output `1000` and debt output `950` is `1010`, above
  both sides. A weight outside the unit interval is not a convex mix of
  the two architectures.
* `claims_beyond_cover_NEGATIVE` (NEGATIVE): claims of `950` against
  assets of `800` and reserves of `50` leave a cover surplus of `-100`.
  Claims beyond assets plus reserves cannot all be paid from that cover,
  under any of the compared architectures.
* `output_gain_with_loss_tradeoff_NEGATIVE` (NEGATIVE): ownership output
  `1000` exceeds debt output `950` by `50`, while ownership downside loss
  `150` exceeds debt downside loss `120` by `30`. Higher output with a
  larger downside loss is a trade-off, not dominance.
* `cited_architecture_legs`: landed legs cited whole -- neither mixed
  payout rule beating the other on both floor and reward (Stage 1094); a
  mixed rule paying out exactly the total, respecting its floor, and
  separating holders by the share gap (Stage 1088); equity shares summing
  to one clearing with no bond outstanding (Stage 285); par claims above
  assets leaving a holder short and net-asset-value payment paying exactly
  the assets (`FinancingClaims`).
* `witness_concrete`: common baseline capital `2000`, population `50`,
  tolerance `25`, all architecture baselines `2000`; outputs debt `950`,
  equity `980`, ownership `1000`, mixed `980`; investments `200`, `230`,
  `250`, `230`; downside losses `120`, `90`, `60`, `84`; claims `900`,
  `800`, `750`, `810`; assets `800`, reserves `100`, cover surpluses `0`,
  `100`, `150`, `90`; broad shares `1 / 5`, `2 / 5`, `3 / 5`, `11 / 25`;
  mixed weight `3 / 5`; ownership-debt gaps output `50`, investment `50`,
  loss reduction `60`, claims reduction `150`, broad share gap `2 / 5`;
  per-capita outputs debt `19`, ownership `20`.

**Supplied:** common baseline capital and population; matching tolerance;
each architecture's baseline capital, output, investment, downside loss,
claims and broad ownership share; common assets and reserves; and the
mixed weight on the ownership-based side. No dataset is supplied or
claimed in hand; these are the baselines and outcomes a matched comparison
would have to report, at whatever values it reports them.
**Derived:** matching residuals; output, investment, downside loss, claims
and broad share gaps and reductions; cover surpluses and their difference;
weighted mixed values and mixed outcome residuals; output ratios and
per-capita outputs and gaps; dominance on the stated criteria; and all
four NEGATIVEs.

**Built on.** `ConstitutionComparison` (Stage 1094),
`GovernanceComparison` (Stage 1088), `EquityDebt` (Stage 285),
`FinancingClaims`, cited as proved there, not re-derived. Neighbouring
Milestone 19 stages 1407--1409 and 1411 are prose-cited only, not imported.

**Status: PARTIAL.** The four-architecture, one-baseline comparison
arithmetic is complete as stated. Not yet joined: any dataset or matched
sample (1409); the observable implications behind the outcomes (1407);
identification or calibration of the outcomes (1408); out-of-sample
comparison (1411); causal attribution of any gap to an architecture;
heterogeneity within an architecture; dynamics, transition between
architectures, or general-equilibrium feedback; join to landed GE.

**Not claimed.** No data are in hand and none are claimed; supplied
numbers are not outcomes of any real architecture, estimates, or
forecasts; a positive gap at supplied numbers is not evidence an
architecture performs better anywhere; dominance on the stated criteria
is not a welfare ranking; a mixed value between two supplied values is
not a feasible mixed institution; no number about any real country,
sector, firm or household. -/

namespace ComparativeFinancialArchitecture

noncomputable section

/-- Four financial architectures at one stated matched baseline. Each field on its own line
with its own type. -/
structure ArchitectureSystem where
  baselineCapital : ℝ
  baselinePopulation : ℝ
  tolerance : ℝ
  debtBaselineCapital : ℝ
  equityBaselineCapital : ℝ
  ownershipBaselineCapital : ℝ
  mixedBaselineCapital : ℝ
  debtOutput : ℝ
  equityOutput : ℝ
  ownershipOutput : ℝ
  mixedOutput : ℝ
  debtInvestment : ℝ
  equityInvestment : ℝ
  ownershipInvestment : ℝ
  mixedInvestment : ℝ
  debtDownsideLoss : ℝ
  equityDownsideLoss : ℝ
  ownershipDownsideLoss : ℝ
  mixedDownsideLoss : ℝ
  debtClaims : ℝ
  equityClaims : ℝ
  ownershipClaims : ℝ
  mixedClaims : ℝ
  assets : ℝ
  reserves : ℝ
  debtBroadShare : ℝ
  equityBroadShare : ℝ
  ownershipBroadShare : ℝ
  mixedBroadShare : ℝ
  mixedWeight : ℝ

#print axioms ComparativeFinancialArchitecture.ArchitectureSystem

/-- Difference of a stated value against a reference value. -/
def differenceOf (stated : ℝ) (reference : ℝ) : ℝ := stated - reference

#print axioms ComparativeFinancialArchitecture.differenceOf

/-- One outcome as a ratio of another. -/
def ratioOf (part : ℝ) (whole : ℝ) : ℝ := part / whole

#print axioms ComparativeFinancialArchitecture.ratioOf

/-- Weighted mix at a stated weight on the ownership-based side. -/
def weightedMixOf (weight : ℝ) (ownershipValue : ℝ) (debtValue : ℝ) : ℝ :=
  weight * ownershipValue + (1 - weight) * debtValue

#print axioms ComparativeFinancialArchitecture.weightedMixOf

/-- Cover surplus at stated assets, reserves and claims. -/
def coverSurplusOf (assets : ℝ) (reserves : ℝ) (claims : ℝ) : ℝ :=
  assets + reserves - claims

#print axioms ComparativeFinancialArchitecture.coverSurplusOf

/-- Per-capita value at a stated population. -/
def perCapitaOf (value : ℝ) (population : ℝ) : ℝ := ratioOf value population

#print axioms ComparativeFinancialArchitecture.perCapitaOf

/-- Matching residual of an architecture baseline against the common baseline. -/
def matchingResidualOf (architectureBaseline : ℝ) (baseline : ℝ) : ℝ :=
  differenceOf architectureBaseline baseline

#print axioms ComparativeFinancialArchitecture.matchingResidualOf

/-- Ownership-less-debt output gap. -/
def outputGap (s : ArchitectureSystem) : ℝ :=
  differenceOf s.ownershipOutput s.debtOutput

#print axioms ComparativeFinancialArchitecture.outputGap

/-- Ownership-less-debt investment gap. -/
def investmentGap (s : ArchitectureSystem) : ℝ :=
  differenceOf s.ownershipInvestment s.debtInvestment

#print axioms ComparativeFinancialArchitecture.investmentGap

/-- Downside loss reduction: debt loss less ownership loss. -/
def downsideLossReduction (s : ArchitectureSystem) : ℝ :=
  differenceOf s.debtDownsideLoss s.ownershipDownsideLoss

#print axioms ComparativeFinancialArchitecture.downsideLossReduction

/-- Claims reduction: debt claims less ownership claims. -/
def claimsReduction (s : ArchitectureSystem) : ℝ :=
  differenceOf s.debtClaims s.ownershipClaims

#print axioms ComparativeFinancialArchitecture.claimsReduction

/-- Broad ownership share gap: ownership less debt broad share. -/
def broadShareGap (s : ArchitectureSystem) : ℝ :=
  differenceOf s.ownershipBroadShare s.debtBroadShare

#print axioms ComparativeFinancialArchitecture.broadShareGap

/-- Mixed output residual against the weighted mix of the two sides. -/
def mixedOutputResidual (s : ArchitectureSystem) : ℝ :=
  s.mixedOutput - weightedMixOf s.mixedWeight s.ownershipOutput s.debtOutput

#print axioms ComparativeFinancialArchitecture.mixedOutputResidual

/-- The concrete witness system. -/
def witnessSystem : ArchitectureSystem where
  baselineCapital := 2000
  baselinePopulation := 50
  tolerance := 25
  debtBaselineCapital := 2000
  equityBaselineCapital := 2000
  ownershipBaselineCapital := 2000
  mixedBaselineCapital := 2000
  debtOutput := 950
  equityOutput := 980
  ownershipOutput := 1000
  mixedOutput := 980
  debtInvestment := 200
  equityInvestment := 230
  ownershipInvestment := 250
  mixedInvestment := 230
  debtDownsideLoss := 120
  equityDownsideLoss := 90
  ownershipDownsideLoss := 60
  mixedDownsideLoss := 84
  debtClaims := 900
  equityClaims := 800
  ownershipClaims := 750
  mixedClaims := 810
  assets := 800
  reserves := 100
  debtBroadShare := 1 / 5
  equityBroadShare := 2 / 5
  ownershipBroadShare := 3 / 5
  mixedBroadShare := 11 / 25
  mixedWeight := 3 / 5

#print axioms ComparativeFinancialArchitecture.witnessSystem

/-- **Matching conditions.** Each matching residual is the architecture baseline less the
common baseline, zero exactly when they are equal; all four zero residuals give pairwise
equal baselines, and a residual within tolerance lies in its band. -/
theorem matching_conditions (s : ArchitectureSystem) :
    (matchingResidualOf s.debtBaselineCapital s.baselineCapital =
      s.debtBaselineCapital - s.baselineCapital) ∧
    (matchingResidualOf s.debtBaselineCapital s.baselineCapital = 0 ↔
      s.debtBaselineCapital = s.baselineCapital) ∧
    (matchingResidualOf s.ownershipBaselineCapital s.baselineCapital = 0 ↔
      s.ownershipBaselineCapital = s.baselineCapital) ∧
    (matchingResidualOf s.debtBaselineCapital s.baselineCapital = 0 →
      matchingResidualOf s.equityBaselineCapital s.baselineCapital = 0 →
      matchingResidualOf s.ownershipBaselineCapital s.baselineCapital = 0 →
      matchingResidualOf s.mixedBaselineCapital s.baselineCapital = 0 →
      s.debtBaselineCapital = s.baselineCapital ∧
      s.equityBaselineCapital = s.baselineCapital ∧
      s.ownershipBaselineCapital = s.baselineCapital ∧
      s.mixedBaselineCapital = s.baselineCapital ∧
      s.debtBaselineCapital = s.ownershipBaselineCapital) ∧
    (|matchingResidualOf s.debtBaselineCapital s.baselineCapital| ≤ s.tolerance ↔
      -s.tolerance ≤ matchingResidualOf s.debtBaselineCapital s.baselineCapital ∧
      matchingResidualOf s.debtBaselineCapital s.baselineCapital ≤ s.tolerance) ∧
    (∀ (extra : ℝ), matchingResidualOf (s.debtBaselineCapital + extra)
        s.baselineCapital =
        matchingResidualOf s.debtBaselineCapital s.baselineCapital + extra) := by
  refine ⟨rfl, ?_, ?_, ?_, ?_, ?_⟩
  · unfold matchingResidualOf differenceOf
    constructor <;> intro h <;> linarith
  · unfold matchingResidualOf differenceOf
    constructor <;> intro h <;> linarith
  · intro hdebt hequity hownership hmixed
    unfold matchingResidualOf differenceOf at hdebt hequity hownership hmixed
    refine ⟨by linarith, by linarith, by linarith, by linarith, by linarith⟩
  · exact abs_le
  · intro extra
    unfold matchingResidualOf differenceOf
    ring

#print axioms ComparativeFinancialArchitecture.matching_conditions

/-- **Output comparison.** The ownership-less-debt output gap is positive exactly when
ownership output exceeds debt output, zero exactly at equality, and the gap chain through
equity adds up; likewise for the equity step gaps. -/
theorem output_comparison (s : ArchitectureSystem) :
    (outputGap s = s.ownershipOutput - s.debtOutput) ∧
    (0 < outputGap s ↔ s.debtOutput < s.ownershipOutput) ∧
    (outputGap s = 0 ↔ s.ownershipOutput = s.debtOutput) ∧
    (outputGap s = (s.ownershipOutput - s.equityOutput) +
      (s.equityOutput - s.debtOutput)) ∧
    (0 < s.equityOutput - s.debtOutput ↔ s.debtOutput < s.equityOutput) ∧
    (∀ (extra : ℝ), (s.ownershipOutput + extra) - s.debtOutput =
      outputGap s + extra) := by
  refine ⟨rfl, ?_, ?_, ?_, ?_, ?_⟩
  · unfold outputGap differenceOf
    constructor <;> intro h <;> linarith
  · unfold outputGap differenceOf
    constructor <;> intro h <;> linarith
  · unfold outputGap differenceOf
    ring
  · constructor <;> intro h <;> linarith
  · intro extra
    unfold outputGap differenceOf
    ring

#print axioms ComparativeFinancialArchitecture.output_comparison

/-- **Investment comparison.** The ownership-less-debt investment gap is positive exactly
when ownership investment exceeds debt investment, zero exactly at equality, and the gap
chain through equity adds up. -/
theorem investment_comparison (s : ArchitectureSystem) :
    (investmentGap s = s.ownershipInvestment - s.debtInvestment) ∧
    (0 < investmentGap s ↔ s.debtInvestment < s.ownershipInvestment) ∧
    (investmentGap s = 0 ↔ s.ownershipInvestment = s.debtInvestment) ∧
    (investmentGap s = (s.ownershipInvestment - s.equityInvestment) +
      (s.equityInvestment - s.debtInvestment)) ∧
    (0 < s.equityInvestment - s.debtInvestment ↔
      s.debtInvestment < s.equityInvestment) ∧
    (∀ (extra : ℝ), (s.ownershipInvestment + extra) - s.debtInvestment =
      investmentGap s + extra) := by
  refine ⟨rfl, ?_, ?_, ?_, ?_, ?_⟩
  · unfold investmentGap differenceOf
    constructor <;> intro h <;> linarith
  · unfold investmentGap differenceOf
    constructor <;> intro h <;> linarith
  · unfold investmentGap differenceOf
    ring
  · constructor <;> intro h <;> linarith
  · intro extra
    unfold investmentGap differenceOf
    ring

#print axioms ComparativeFinancialArchitecture.investment_comparison

/-- **Downside loss comparison.** The downside loss reduction is debt loss less ownership
loss, positive exactly when ownership loss is below debt loss and zero exactly at equality;
the reduction splits through the equity loss. -/
theorem downside_loss_comparison (s : ArchitectureSystem) :
    (downsideLossReduction s = s.debtDownsideLoss - s.ownershipDownsideLoss) ∧
    (0 < downsideLossReduction s ↔
      s.ownershipDownsideLoss < s.debtDownsideLoss) ∧
    (downsideLossReduction s = 0 ↔
      s.debtDownsideLoss = s.ownershipDownsideLoss) ∧
    (downsideLossReduction s = (s.debtDownsideLoss - s.equityDownsideLoss) +
      (s.equityDownsideLoss - s.ownershipDownsideLoss)) ∧
    (s.ownershipDownsideLoss = s.debtDownsideLoss - downsideLossReduction s) ∧
    (∀ (extra : ℝ), (s.debtDownsideLoss + extra) - s.ownershipDownsideLoss =
      downsideLossReduction s + extra) := by
  refine ⟨rfl, ?_, ?_, ?_, ?_, ?_⟩
  · unfold downsideLossReduction differenceOf
    constructor <;> intro h <;> linarith
  · unfold downsideLossReduction differenceOf
    constructor <;> intro h <;> linarith
  · unfold downsideLossReduction differenceOf
    ring
  · unfold downsideLossReduction differenceOf
    ring
  · intro extra
    unfold downsideLossReduction differenceOf
    ring

#print axioms ComparativeFinancialArchitecture.downside_loss_comparison

/-- **Claims and cover comparison.** Each cover surplus is assets plus reserves less that
architecture's claims, non-negative exactly when claims are within cover; the
ownership-less-debt cover surplus difference is the claims reduction. -/
theorem claims_and_cover_comparison (s : ArchitectureSystem) :
    (coverSurplusOf s.assets s.reserves s.ownershipClaims =
      s.assets + s.reserves - s.ownershipClaims) ∧
    (0 ≤ coverSurplusOf s.assets s.reserves s.ownershipClaims ↔
      s.ownershipClaims ≤ s.assets + s.reserves) ∧
    (0 ≤ coverSurplusOf s.assets s.reserves s.debtClaims ↔
      s.debtClaims ≤ s.assets + s.reserves) ∧
    (coverSurplusOf s.assets s.reserves s.ownershipClaims -
        coverSurplusOf s.assets s.reserves s.debtClaims = claimsReduction s) ∧
    (claimsReduction s = s.debtClaims - s.ownershipClaims) ∧
    (coverSurplusOf s.assets s.reserves s.mixedClaims < 0 ↔
      s.assets + s.reserves < s.mixedClaims) := by
  refine ⟨rfl, ?_, ?_, ?_, rfl, ?_⟩
  · unfold coverSurplusOf
    constructor <;> intro h <;> linarith
  · unfold coverSurplusOf
    constructor <;> intro h <;> linarith
  · unfold coverSurplusOf claimsReduction differenceOf
    ring
  · unfold coverSurplusOf
    constructor <;> intro h <;> linarith

#print axioms ComparativeFinancialArchitecture.claims_and_cover_comparison

/-- **Broad ownership comparison.** The broad share gap is ownership broad share less debt
broad share, positive exactly when the ownership share exceeds the debt share; complements
to one reverse the gap, and the gap chain through equity adds up. -/
theorem broad_ownership_comparison (s : ArchitectureSystem) :
    (broadShareGap s = s.ownershipBroadShare - s.debtBroadShare) ∧
    (0 < broadShareGap s ↔ s.debtBroadShare < s.ownershipBroadShare) ∧
    (broadShareGap s = 0 ↔ s.ownershipBroadShare = s.debtBroadShare) ∧
    ((1 - s.ownershipBroadShare) - (1 - s.debtBroadShare) = -broadShareGap s) ∧
    (broadShareGap s = (s.ownershipBroadShare - s.equityBroadShare) +
      (s.equityBroadShare - s.debtBroadShare)) ∧
    (s.ownershipBroadShare = s.debtBroadShare + broadShareGap s) := by
  refine ⟨rfl, ?_, ?_, ?_, ?_, ?_⟩
  · unfold broadShareGap differenceOf
    constructor <;> intro h <;> linarith
  · unfold broadShareGap differenceOf
    constructor <;> intro h <;> linarith
  · unfold broadShareGap differenceOf
    ring
  · unfold broadShareGap differenceOf
    ring
  · unfold broadShareGap differenceOf
    ring

#print axioms ComparativeFinancialArchitecture.broad_ownership_comparison

/-- **Mixed architecture construction.** The mixed value at weight `w` on the ownership
side is `w` times the ownership value plus `1 - w` times the debt value; at weight zero it
is the debt value, at weight one the ownership value, and between zero and one it lies
between the two values when debt does not exceed ownership. -/
theorem mixed_architecture_construction (s : ArchitectureSystem) :
    (weightedMixOf s.mixedWeight s.ownershipOutput s.debtOutput =
      s.mixedWeight * s.ownershipOutput + (1 - s.mixedWeight) * s.debtOutput) ∧
    (∀ (ownershipValue : ℝ), ∀ (debtValue : ℝ),
      weightedMixOf 0 ownershipValue debtValue = debtValue) ∧
    (∀ (ownershipValue : ℝ), ∀ (debtValue : ℝ),
      weightedMixOf 1 ownershipValue debtValue = ownershipValue) ∧
    (0 ≤ s.mixedWeight → s.mixedWeight ≤ 1 → s.debtOutput ≤ s.ownershipOutput →
      s.debtOutput ≤ weightedMixOf s.mixedWeight s.ownershipOutput s.debtOutput ∧
      weightedMixOf s.mixedWeight s.ownershipOutput s.debtOutput ≤
        s.ownershipOutput) ∧
    (weightedMixOf s.mixedWeight s.ownershipOutput s.debtOutput - s.debtOutput =
      s.mixedWeight * outputGap s) ∧
    (s.ownershipOutput -
        weightedMixOf s.mixedWeight s.ownershipOutput s.debtOutput =
      (1 - s.mixedWeight) * outputGap s) := by
  refine ⟨rfl, ?_, ?_, ?_, ?_, ?_⟩
  · intro ownershipValue debtValue
    unfold weightedMixOf
    ring
  · intro ownershipValue debtValue
    unfold weightedMixOf
    ring
  · intro hweight0 hweight1 houtput
    have hgap : 0 ≤ s.ownershipOutput - s.debtOutput := by linarith
    have hlower : weightedMixOf s.mixedWeight s.ownershipOutput s.debtOutput -
        s.debtOutput = s.mixedWeight * (s.ownershipOutput - s.debtOutput) := by
      unfold weightedMixOf
      ring
    have hupper : s.ownershipOutput -
        weightedMixOf s.mixedWeight s.ownershipOutput s.debtOutput =
        (1 - s.mixedWeight) * (s.ownershipOutput - s.debtOutput) := by
      unfold weightedMixOf
      ring
    constructor
    · have hnonneg : 0 ≤ s.mixedWeight * (s.ownershipOutput - s.debtOutput) :=
        mul_nonneg hweight0 hgap
      linarith
    · have hnonneg : 0 ≤ (1 - s.mixedWeight) *
          (s.ownershipOutput - s.debtOutput) :=
        mul_nonneg (by linarith) hgap
      linarith
  · unfold weightedMixOf outputGap differenceOf
    ring
  · unfold weightedMixOf outputGap differenceOf
    ring

#print axioms ComparativeFinancialArchitecture.mixed_architecture_construction

/-- **Mixed outcomes and residuals.** Each mixed outcome residual is the mixed outcome less
the weighted mix of the ownership and debt outcomes; zero residuals give the mixed output,
investment, downside loss, claims and broad share as exactly those weighted mixes. -/
theorem mixed_outcomes_and_residuals (s : ArchitectureSystem) :
    (mixedOutputResidual s = s.mixedOutput -
      weightedMixOf s.mixedWeight s.ownershipOutput s.debtOutput) ∧
    (mixedOutputResidual s = 0 → s.mixedOutput =
      weightedMixOf s.mixedWeight s.ownershipOutput s.debtOutput) ∧
    (s.mixedInvestment - weightedMixOf s.mixedWeight s.ownershipInvestment
        s.debtInvestment = 0 → s.mixedInvestment =
      weightedMixOf s.mixedWeight s.ownershipInvestment s.debtInvestment) ∧
    (s.mixedDownsideLoss - weightedMixOf s.mixedWeight s.ownershipDownsideLoss
        s.debtDownsideLoss = 0 → s.mixedDownsideLoss =
      weightedMixOf s.mixedWeight s.ownershipDownsideLoss s.debtDownsideLoss) ∧
    (s.mixedClaims - weightedMixOf s.mixedWeight s.ownershipClaims
        s.debtClaims = 0 → s.mixedClaims =
      weightedMixOf s.mixedWeight s.ownershipClaims s.debtClaims) ∧
    (s.mixedBroadShare - weightedMixOf s.mixedWeight s.ownershipBroadShare
        s.debtBroadShare = 0 → s.mixedBroadShare =
      weightedMixOf s.mixedWeight s.ownershipBroadShare s.debtBroadShare) := by
  refine ⟨rfl, ?_, ?_, ?_, ?_, ?_⟩
  · intro hresidual
    unfold mixedOutputResidual at hresidual
    linarith
  · intro hresidual
    linarith
  · intro hresidual
    linarith
  · intro hresidual
    linarith
  · intro hresidual
    linarith

#print axioms ComparativeFinancialArchitecture.mixed_outcomes_and_residuals

/-- **Dominance and trade-off.** Ownership dominates debt on the stated criteria exactly
when output, investment and broad share are at least the debt values and downside loss and
claims are at most the debt values; higher output with higher downside loss rules out
dominance in either direction on those two criteria together. -/
theorem dominance_and_tradeoff (s : ArchitectureSystem) :
    ((s.debtOutput ≤ s.ownershipOutput ∧
        s.debtInvestment ≤ s.ownershipInvestment ∧
        s.debtBroadShare ≤ s.ownershipBroadShare ∧
        s.ownershipDownsideLoss ≤ s.debtDownsideLoss ∧
        s.ownershipClaims ≤ s.debtClaims) ↔
      (0 ≤ outputGap s ∧ 0 ≤ investmentGap s ∧ 0 ≤ broadShareGap s ∧
        0 ≤ downsideLossReduction s ∧ 0 ≤ claimsReduction s)) ∧
    (s.debtOutput < s.ownershipOutput →
      s.debtDownsideLoss < s.ownershipDownsideLoss →
      ¬ (s.debtOutput ≤ s.ownershipOutput ∧
        s.ownershipDownsideLoss ≤ s.debtDownsideLoss) ∧
      ¬ (s.ownershipOutput ≤ s.debtOutput ∧
        s.debtDownsideLoss ≤ s.ownershipDownsideLoss)) ∧
    (s.debtOutput ≤ s.ownershipOutput → s.debtInvestment ≤ s.ownershipInvestment →
      s.debtBroadShare ≤ s.ownershipBroadShare →
      s.ownershipDownsideLoss ≤ s.debtDownsideLoss →
      s.ownershipClaims ≤ s.debtClaims → 0 ≤ outputGap s ∧
      0 ≤ downsideLossReduction s) ∧
    (outputGap s < 0 → ¬ (s.debtOutput ≤ s.ownershipOutput)) ∧
    (downsideLossReduction s < 0 →
      ¬ (s.ownershipDownsideLoss ≤ s.debtDownsideLoss)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · unfold outputGap investmentGap broadShareGap downsideLossReduction
      claimsReduction differenceOf
    constructor
    · intro h
      refine ⟨by linarith, by linarith, by linarith, by linarith, by linarith⟩
    · intro h
      refine ⟨by linarith, by linarith, by linarith, by linarith, by linarith⟩
  · intro houtput hloss
    constructor
    · intro hboth
      linarith
    · intro hboth
      linarith
  · intro houtput hinvestment hshare hloss hclaims
    unfold outputGap downsideLossReduction differenceOf
    constructor <;> linarith
  · intro hgap hle
    unfold outputGap differenceOf at hgap
    linarith
  · intro hreduction hle
    unfold downsideLossReduction differenceOf at hreduction
    linarith

#print axioms ComparativeFinancialArchitecture.dominance_and_tradeoff

/-- **Ratio and per-capita comparison.** The ownership-to-debt output ratio exceeds one
exactly when ownership output exceeds positive debt output; per-capita outputs are outputs
over the common population, and the per-capita gap is the output gap over population. -/
theorem ratio_and_per_capita_comparison (s : ArchitectureSystem) :
    (ratioOf s.ownershipOutput s.debtOutput =
      s.ownershipOutput / s.debtOutput) ∧
    (0 < s.debtOutput → (1 < ratioOf s.ownershipOutput s.debtOutput ↔
      s.debtOutput < s.ownershipOutput)) ∧
    (perCapitaOf s.ownershipOutput s.baselinePopulation =
      s.ownershipOutput / s.baselinePopulation) ∧
    (perCapitaOf s.ownershipOutput s.baselinePopulation -
        perCapitaOf s.debtOutput s.baselinePopulation =
      outputGap s / s.baselinePopulation) ∧
    (0 < s.baselinePopulation → 0 < s.ownershipOutput →
      0 < perCapitaOf s.ownershipOutput s.baselinePopulation) ∧
    (s.baselinePopulation ≠ 0 →
      perCapitaOf s.ownershipOutput s.baselinePopulation *
        s.baselinePopulation = s.ownershipOutput) := by
  refine ⟨rfl, ?_, rfl, ?_, ?_, ?_⟩
  · intro hdebt
    unfold ratioOf
    rw [one_lt_div hdebt]
  · unfold perCapitaOf ratioOf outputGap differenceOf
    rw [sub_div]
  · intro hpopulation houtput
    unfold perCapitaOf ratioOf
    exact div_pos houtput hpopulation
  · intro hpopulation
    unfold perCapitaOf ratioOf
    exact div_mul_cancel₀ s.ownershipOutput hpopulation

#print axioms ComparativeFinancialArchitecture.ratio_and_per_capita_comparison

/-- **Tolerance and material difference.** An output gap lies within tolerance exactly when
it is between minus tolerance and tolerance, and exceeds tolerance in absolute value
exactly when it is below minus tolerance or above tolerance. -/
theorem tolerance_and_material_difference (s : ArchitectureSystem) :
    (|outputGap s| ≤ s.tolerance ↔
      -s.tolerance ≤ outputGap s ∧ outputGap s ≤ s.tolerance) ∧
    (s.tolerance < |outputGap s| ↔
      outputGap s < -s.tolerance ∨ s.tolerance < outputGap s) ∧
    (0 ≤ s.tolerance → s.tolerance < outputGap s → 0 < outputGap s) ∧
    (outputGap s = 0 → |outputGap s| ≤ s.tolerance ∨ s.tolerance < 0) ∧
    (∀ (extra : ℝ), differenceOf (s.ownershipOutput + extra) s.debtOutput =
      outputGap s + extra) ∧
    (differenceOf s.ownershipOutput s.ownershipOutput = 0) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact abs_le
  · constructor
    · intro h
      by_contra hcon
      have hle : |outputGap s| ≤ s.tolerance :=
        abs_le.mpr ⟨le_of_not_gt (not_or.mp hcon).1,
          le_of_not_gt (not_or.mp hcon).2⟩
      linarith
    · intro h
      rcases h with h | h
      · have hle := neg_le_abs (outputGap s)
        linarith
      · have hle := le_abs_self (outputGap s)
        linarith
  · intro htolerance hgap
    linarith
  · intro hgap
    by_cases htolerance : 0 ≤ s.tolerance
    · left
      rw [hgap]
      simp [htolerance]
    · right
      linarith
  · intro extra
    unfold outputGap differenceOf
    ring
  · unfold differenceOf
    ring

#print axioms ComparativeFinancialArchitecture.tolerance_and_material_difference

/-- **Joint matched comparison.** Under zero matching residuals, zero mixed outcome
residuals, and ownership and debt claims within cover, all baselines equal the common
baseline, mixed outcomes are the weighted mixes, both cover surpluses are non-negative, and
the output gap chain adds up. -/
theorem joint_matched_comparison (s : ArchitectureSystem) :
    (matchingResidualOf s.debtBaselineCapital s.baselineCapital = 0 →
      matchingResidualOf s.equityBaselineCapital s.baselineCapital = 0 →
      matchingResidualOf s.ownershipBaselineCapital s.baselineCapital = 0 →
      matchingResidualOf s.mixedBaselineCapital s.baselineCapital = 0 →
      mixedOutputResidual s = 0 →
      s.mixedInvestment - weightedMixOf s.mixedWeight s.ownershipInvestment
          s.debtInvestment = 0 →
      s.ownershipClaims ≤ s.assets + s.reserves →
      s.debtClaims ≤ s.assets + s.reserves →
      (s.debtBaselineCapital = s.baselineCapital ∧
        s.ownershipBaselineCapital = s.baselineCapital) ∧
      (s.mixedOutput = weightedMixOf s.mixedWeight s.ownershipOutput
        s.debtOutput) ∧
      (s.mixedInvestment = weightedMixOf s.mixedWeight s.ownershipInvestment
        s.debtInvestment) ∧
      (0 ≤ coverSurplusOf s.assets s.reserves s.ownershipClaims) ∧
      (0 ≤ coverSurplusOf s.assets s.reserves s.debtClaims) ∧
      (outputGap s = (s.ownershipOutput - s.equityOutput) +
        (s.equityOutput - s.debtOutput))) ∧
    (mixedOutputResidual s = 0 → s.mixedOutput =
      weightedMixOf s.mixedWeight s.ownershipOutput s.debtOutput) ∧
    (matchingResidualOf s.debtBaselineCapital s.baselineCapital = 0 →
      s.debtBaselineCapital = s.baselineCapital) := by
  refine ⟨?_, ?_, ?_⟩
  · intro hdebt hequity hownership hmixed houtput hinvestment howncover
      hdebtcover
    have hmatch := (matching_conditions s).2.2.2.1 hdebt hequity hownership
      hmixed
    refine ⟨⟨hmatch.1, hmatch.2.2.1⟩,
      (mixed_outcomes_and_residuals s).2.1 houtput,
      (mixed_outcomes_and_residuals s).2.2.1 hinvestment,
      (claims_and_cover_comparison s).2.1.2 howncover,
      (claims_and_cover_comparison s).2.2.1.2 hdebtcover,
      (output_comparison s).2.2.2.1⟩
  · intro houtput
    exact (mixed_outcomes_and_residuals s).2.1 houtput
  · intro hdebt
    exact (matching_conditions s).2.1.1 hdebt

#print axioms ComparativeFinancialArchitecture.joint_matched_comparison

/-- **Scale and units for an architecture comparison.** Scaling ownership and debt outputs
by the same non-zero factor leaves their ratio unchanged; scaling the mixed construction
scales its value; per-capita output times population returns output. -/
theorem scale_and_units_architecture (s : ArchitectureSystem) :
    (∀ (factor : ℝ), factor ≠ 0 →
      ratioOf (factor * s.ownershipOutput) (factor * s.debtOutput) =
        ratioOf s.ownershipOutput s.debtOutput) ∧
    (∀ (factor : ℝ), weightedMixOf s.mixedWeight (factor * s.ownershipOutput)
        (factor * s.debtOutput) =
        factor * weightedMixOf s.mixedWeight s.ownershipOutput s.debtOutput) ∧
    (s.baselinePopulation ≠ 0 →
      perCapitaOf s.ownershipOutput s.baselinePopulation *
        s.baselinePopulation = s.ownershipOutput) ∧
    (∀ (factor : ℝ), differenceOf (factor * s.ownershipOutput)
        (factor * s.debtOutput) = factor * outputGap s) ∧
    (∀ (factor : ℝ), coverSurplusOf (factor * s.assets) (factor * s.reserves)
        (factor * s.ownershipClaims) =
        factor * coverSurplusOf s.assets s.reserves s.ownershipClaims) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro factor hfactor
    unfold ratioOf
    exact mul_div_mul_left s.ownershipOutput s.debtOutput hfactor
  · intro factor
    unfold weightedMixOf
    ring
  · intro hpopulation
    exact (ratio_and_per_capita_comparison s).2.2.2.2.2 hpopulation
  · intro factor
    unfold outputGap differenceOf
    ring
  · intro factor
    unfold coverSurplusOf
    ring

#print axioms ComparativeFinancialArchitecture.scale_and_units_architecture

/-- **Headline: comparative financial architecture.** Under the stated matching,
mixed-construction and cover conditions, all baselines equal the common baseline, mixed
outcomes are the weighted mixes, ownership and debt claims are covered, the output and
investment gap chains add up, the cover surplus difference is the claims reduction, and the
downside loss reduction is debt loss less ownership loss. -/
theorem comparative_financial_architecture (s : ArchitectureSystem) :
    (matchingResidualOf s.debtBaselineCapital s.baselineCapital = 0 →
      matchingResidualOf s.equityBaselineCapital s.baselineCapital = 0 →
      matchingResidualOf s.ownershipBaselineCapital s.baselineCapital = 0 →
      matchingResidualOf s.mixedBaselineCapital s.baselineCapital = 0 →
      mixedOutputResidual s = 0 →
      s.mixedInvestment - weightedMixOf s.mixedWeight s.ownershipInvestment
          s.debtInvestment = 0 →
      s.ownershipClaims ≤ s.assets + s.reserves →
      s.debtClaims ≤ s.assets + s.reserves →
      (s.debtBaselineCapital = s.baselineCapital ∧
        s.ownershipBaselineCapital = s.baselineCapital) ∧
      (s.mixedOutput = weightedMixOf s.mixedWeight s.ownershipOutput
        s.debtOutput) ∧
      (0 ≤ coverSurplusOf s.assets s.reserves s.ownershipClaims) ∧
      (0 ≤ coverSurplusOf s.assets s.reserves s.debtClaims) ∧
      (outputGap s = (s.ownershipOutput - s.equityOutput) +
        (s.equityOutput - s.debtOutput)) ∧
      (investmentGap s = (s.ownershipInvestment - s.equityInvestment) +
        (s.equityInvestment - s.debtInvestment)) ∧
      (coverSurplusOf s.assets s.reserves s.ownershipClaims -
          coverSurplusOf s.assets s.reserves s.debtClaims =
        claimsReduction s) ∧
      (downsideLossReduction s =
        s.debtDownsideLoss - s.ownershipDownsideLoss)) ∧
    (0 < outputGap s ↔ s.debtOutput < s.ownershipOutput) ∧
    (0 < downsideLossReduction s ↔
      s.ownershipDownsideLoss < s.debtDownsideLoss) := by
  refine ⟨?_, ?_, ?_⟩
  · intro hdebt hequity hownership hmixed houtput hinvestment howncover
      hdebtcover
    have hjoint := (joint_matched_comparison s).1 hdebt hequity hownership
      hmixed houtput hinvestment howncover hdebtcover
    refine ⟨hjoint.1, hjoint.2.1, hjoint.2.2.2.1, hjoint.2.2.2.2.1,
      hjoint.2.2.2.2.2, (investment_comparison s).2.2.2.1,
      (claims_and_cover_comparison s).2.2.2.1, rfl⟩
  · exact (output_comparison s).2.1
  · exact (downside_loss_comparison s).2.1

#print axioms ComparativeFinancialArchitecture.comparative_financial_architecture

/-- **NEGATIVE: unmatched baseline.** Debt baseline `1800`, common baseline `2000`:
matching residual `-200`, outside tolerance `25` by `175`. -/
theorem unmatched_baseline_NEGATIVE :
    (matchingResidualOf 1800 2000 = -200) ∧
    (¬ (|matchingResidualOf 1800 2000| ≤ 25)) ∧
    (|matchingResidualOf 1800 2000| - 25 = 175) ∧ ((1800 : ℝ) ≠ 2000) ∧
    (∀ (baseline : ℝ), ∀ (common : ℝ), ∀ (tolerance : ℝ),
      tolerance < |matchingResidualOf baseline common| →
      matchingResidualOf baseline common ≠ 0 ∨ tolerance < 0) := by
  refine ⟨?_, ?_, ?_, by norm_num, ?_⟩
  · norm_num [matchingResidualOf, differenceOf]
  · norm_num [matchingResidualOf, differenceOf]
  · norm_num [matchingResidualOf, differenceOf]
  · intro baseline common tolerance hgt
    by_cases hresidual : matchingResidualOf baseline common = 0
    · right
      rw [hresidual] at hgt
      simp at hgt
      exact hgt
    · exact Or.inl hresidual

#print axioms ComparativeFinancialArchitecture.unmatched_baseline_NEGATIVE

/-- **NEGATIVE: mixed weight outside the unit interval.** At weight `6 / 5`, the mix of
ownership output `1000` and debt output `950` is `1010`, above both sides. -/
theorem mixed_weight_outside_unit_NEGATIVE :
    (weightedMixOf (6 / 5) 1000 950 = 1010) ∧
    ((1000 : ℝ) < weightedMixOf (6 / 5) 1000 950) ∧
    ((950 : ℝ) < weightedMixOf (6 / 5) 1000 950) ∧ (1 < (6 / 5 : ℝ)) ∧
    (∀ (weight : ℝ), ∀ (ownershipValue : ℝ), ∀ (debtValue : ℝ),
      weightedMixOf weight ownershipValue debtValue - debtValue =
        weight * (ownershipValue - debtValue)) := by
  refine ⟨?_, ?_, ?_, by norm_num, ?_⟩
  · norm_num [weightedMixOf]
  · norm_num [weightedMixOf]
  · norm_num [weightedMixOf]
  · intro weight ownershipValue debtValue
    unfold weightedMixOf
    ring

#print axioms ComparativeFinancialArchitecture.mixed_weight_outside_unit_NEGATIVE

/-- **NEGATIVE: claims beyond cover.** Claims `950`, assets `800`, reserves `50`: cover
`850`, cover surplus `-100`, shortfall `100`. -/
theorem claims_beyond_cover_NEGATIVE :
    (coverSurplusOf 800 50 950 = -100) ∧
    (coverSurplusOf 800 50 950 < 0) ∧ ((950 : ℝ) - (800 + 50) = 100) ∧
    ((800 : ℝ) + 50 = 850) ∧ (∀ (assets : ℝ), ∀ (reserves : ℝ),
      ∀ (claims : ℝ), assets + reserves < claims →
      coverSurplusOf assets reserves claims < 0) := by
  refine ⟨?_, ?_, by norm_num, by norm_num, ?_⟩
  · norm_num [coverSurplusOf]
  · norm_num [coverSurplusOf]
  · intro assets reserves claims hshort
    unfold coverSurplusOf
    linarith

#print axioms ComparativeFinancialArchitecture.claims_beyond_cover_NEGATIVE

/-- **NEGATIVE: output gain with loss trade-off.** Ownership output `1000` exceeds debt
output `950` by `50`, while ownership downside loss `150` exceeds debt loss `120` by `30`;
neither side dominates on both criteria. -/
theorem output_gain_with_loss_tradeoff_NEGATIVE :
    ((1000 : ℝ) - 950 = 50) ∧ ((150 : ℝ) - 120 = 30) ∧
    (¬ ((950 : ℝ) ≤ 1000 ∧ (150 : ℝ) ≤ 120)) ∧
    (¬ ((1000 : ℝ) ≤ 950 ∧ (120 : ℝ) ≤ 150)) ∧
    (∀ (debtOutput : ℝ), ∀ (ownershipOutput : ℝ), ∀ (debtLoss : ℝ),
      ∀ (ownershipLoss : ℝ), debtOutput < ownershipOutput →
      debtLoss < ownershipLoss →
      ¬ (debtOutput ≤ ownershipOutput ∧ ownershipLoss ≤ debtLoss)) := by
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩
  intro debtOutput ownershipOutput debtLoss ownershipLoss houtput hloss hboth
  linarith

#print axioms ComparativeFinancialArchitecture.output_gain_with_loss_tradeoff_NEGATIVE

/-- **Cited landed legs.** Neither mixed payout rule beating the other on both floor and
reward; a mixed rule paying out exactly the total, respecting its floor, and separating
holders by the share gap; equity shares summing to one clearing with no bond outstanding;
par claims above assets leaving a holder short and net-asset-value payment paying exactly
the assets. -/
theorem cited_architecture_legs :
    (∀ {μ1 : ℝ}, ∀ {μ2 : ℝ}, ∀ {T : ℝ}, μ1 < μ2 → 0 < T →
      ∀ {N : ℝ}, 0 < N → μ1 * T / N < μ2 * T / N ∧
        (1 - μ2) * T < (1 - μ1) * T) ∧
    (∀ {ι : Type*} [Fintype ι] [Nonempty ι] {x : ι → ℝ},
      (∑ i, x i = 1) → ∀ (μ : ℝ), ∀ (T : ℝ),
      ∑ i, GovernanceComparison.mix μ T x i = T) ∧
    (∀ {ι : Type*} [Fintype ι] {μ : ℝ}, ∀ {T : ℝ}, μ ≤ 1 → 0 ≤ T →
      ∀ {x : ι → ℝ}, (∀ i, 0 ≤ x i) → ∀ (i : ι),
      μ * T / Fintype.card ι ≤ GovernanceComparison.mix μ T x i) ∧
    (∀ {ι : Type*} [Fintype ι] (μ : ℝ) (T : ℝ) (x : ι → ℝ) (i : ι) (j : ι),
      GovernanceComparison.mix μ T x i - GovernanceComparison.mix μ T x j =
        (1 - μ) * T * (x i - x j)) ∧
    (∀ {I : Type*} {S : Type*} [Fintype I] (e : I → ℝ) (Y : S → ℝ),
      (∑ i, e i = 1) → ∀ (s : S), ∑ i, (e i * Y s + 0) = Y s ∧
        ∑ _i : I, (0 : ℝ) = 0) ∧
    (∀ {ι : Type*} (s : Finset ι) (D : ι → ℝ) (pay : ι → ℝ) (A : ℝ),
      (∑ i ∈ s, pay i) ≤ A → A < (∑ i ∈ s, D i) → ∃ i ∈ s, pay i < D i) ∧
    (∀ {ι : Type*} (s : Finset ι) (D : ι → ℝ) (A : ℝ),
      0 < ∑ i ∈ s, D i → ∑ i ∈ s, A * D i / ∑ j ∈ s, D j = A) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro μ1 μ2 T hμ hT N hN
    exact ConstitutionComparison.no_dominance (μ1 := μ1) (μ2 := μ2) (T := T)
      hμ hT (N := N) hN
  · intro ι _inst _nonempty x hx μ T
    exact @GovernanceComparison.mix_total ι _inst _nonempty x hx μ T
  · intro ι _inst μ T hμ hT x hx i
    exact @GovernanceComparison.mix_floor ι _inst μ T hμ hT x hx i
  · intro ι _inst μ T x i j
    exact @GovernanceComparison.mix_gap ι _inst μ T x i j
  · intro I S _inst e Y he s
    exact @EquityDebt.equity_debt_clears I S _inst e Y he s
  · intro ι s D pay A hpay hshort
    exact FinancingClaims.par_trilemma (ι := ι) s D pay A hpay hshort
  · intro ι s D A hD
    exact FinancingClaims.nav_total (ι := ι) s D A hD

#print axioms ComparativeFinancialArchitecture.cited_architecture_legs

/-- **Concrete witness.** Baselines `2000`, population `50`; outputs `950`, `980`, `1000`,
`980`; investments `200`, `230`, `250`, `230`; losses `120`, `90`, `60`, `84`; claims
`900`, `800`, `750`, `810`; cover surpluses `0`, `100`, `150`, `90`; broad shares `1 / 5`,
`2 / 5`, `3 / 5`, `11 / 25`; mixed weight `3 / 5`; gaps output `50`, investment `50`,
loss reduction `60`, claims reduction `150`, broad share gap `2 / 5`. -/
theorem witness_concrete :
    (outputGap witnessSystem = 50) ∧ (investmentGap witnessSystem = 50) ∧
    (downsideLossReduction witnessSystem = 60) ∧
    (claimsReduction witnessSystem = 150) ∧
    (broadShareGap witnessSystem = 2 / 5) ∧
    (mixedOutputResidual witnessSystem = 0) ∧
    (weightedMixOf witnessSystem.mixedWeight witnessSystem.ownershipOutput
      witnessSystem.debtOutput = 980) ∧
    (weightedMixOf witnessSystem.mixedWeight witnessSystem.ownershipInvestment
      witnessSystem.debtInvestment = 230) ∧
    (weightedMixOf witnessSystem.mixedWeight
      witnessSystem.ownershipDownsideLoss witnessSystem.debtDownsideLoss =
      84) ∧
    (weightedMixOf witnessSystem.mixedWeight witnessSystem.ownershipClaims
      witnessSystem.debtClaims = 810) ∧
    (weightedMixOf witnessSystem.mixedWeight witnessSystem.ownershipBroadShare
      witnessSystem.debtBroadShare = 11 / 25) ∧
    (coverSurplusOf witnessSystem.assets witnessSystem.reserves
      witnessSystem.debtClaims = 0) ∧
    (coverSurplusOf witnessSystem.assets witnessSystem.reserves
      witnessSystem.equityClaims = 100) ∧
    (coverSurplusOf witnessSystem.assets witnessSystem.reserves
      witnessSystem.ownershipClaims = 150) ∧
    (coverSurplusOf witnessSystem.assets witnessSystem.reserves
      witnessSystem.mixedClaims = 90) ∧
    (perCapitaOf witnessSystem.debtOutput witnessSystem.baselinePopulation =
      19) ∧
    (perCapitaOf witnessSystem.ownershipOutput
      witnessSystem.baselinePopulation = 20) ∧
    (ratioOf witnessSystem.ownershipOutput witnessSystem.debtOutput =
      20 / 19) ∧
    (matchingResidualOf witnessSystem.debtBaselineCapital
      witnessSystem.baselineCapital = 0) ∧
    (matchingResidualOf witnessSystem.ownershipBaselineCapital
      witnessSystem.baselineCapital = 0) ∧
    (witnessSystem.mixedOutput = 980) ∧ (witnessSystem.mixedWeight = 3 / 5) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num [outputGap, investmentGap,
      downsideLossReduction, claimsReduction, broadShareGap,
      mixedOutputResidual, weightedMixOf, coverSurplusOf, perCapitaOf,
      ratioOf, matchingResidualOf, differenceOf, witnessSystem]

#print axioms ComparativeFinancialArchitecture.witness_concrete

/-- **Headline witness.** The concrete record below satisfies
every headline hypothesis. The last leg is the headline
conclusion at that record. It is obtained by applying the
headline theorem. It is not obtained by evaluating a
definition at numbers. -/
theorem headline_witness :
    (matchingResidualOf witnessSystem.debtBaselineCapital witnessSystem.baselineCapital = 0) ∧
    (matchingResidualOf witnessSystem.equityBaselineCapital witnessSystem.baselineCapital = 0) ∧
    (matchingResidualOf witnessSystem.ownershipBaselineCapital witnessSystem.baselineCapital = 0) ∧
    (matchingResidualOf witnessSystem.mixedBaselineCapital witnessSystem.baselineCapital = 0) ∧
    (mixedOutputResidual witnessSystem = 0) ∧
    (witnessSystem.mixedInvestment - weightedMixOf witnessSystem.mixedWeight witnessSystem.ownershipInvestment
          witnessSystem.debtInvestment = 0) ∧
    (witnessSystem.ownershipClaims ≤ witnessSystem.assets + witnessSystem.reserves) ∧
    (witnessSystem.debtClaims ≤ witnessSystem.assets + witnessSystem.reserves) ∧
    ((witnessSystem.debtBaselineCapital = witnessSystem.baselineCapital ∧
        witnessSystem.ownershipBaselineCapital = witnessSystem.baselineCapital) ∧
      (witnessSystem.mixedOutput = weightedMixOf witnessSystem.mixedWeight witnessSystem.ownershipOutput
        witnessSystem.debtOutput) ∧
      (0 ≤ coverSurplusOf witnessSystem.assets witnessSystem.reserves witnessSystem.ownershipClaims) ∧
      (0 ≤ coverSurplusOf witnessSystem.assets witnessSystem.reserves witnessSystem.debtClaims) ∧
      (outputGap witnessSystem = (witnessSystem.ownershipOutput - witnessSystem.equityOutput) +
        (witnessSystem.equityOutput - witnessSystem.debtOutput)) ∧
      (investmentGap witnessSystem = (witnessSystem.ownershipInvestment - witnessSystem.equityInvestment) +
        (witnessSystem.equityInvestment - witnessSystem.debtInvestment)) ∧
      (coverSurplusOf witnessSystem.assets witnessSystem.reserves witnessSystem.ownershipClaims -
          coverSurplusOf witnessSystem.assets witnessSystem.reserves witnessSystem.debtClaims =
        claimsReduction witnessSystem) ∧
      (downsideLossReduction witnessSystem =
        witnessSystem.debtDownsideLoss - witnessSystem.ownershipDownsideLoss)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · norm_num [matchingResidualOf, differenceOf, witnessSystem]
  · norm_num [matchingResidualOf, differenceOf, witnessSystem]
  · norm_num [matchingResidualOf, differenceOf, witnessSystem]
  · norm_num [matchingResidualOf, differenceOf, witnessSystem]
  · norm_num [mixedOutputResidual, weightedMixOf, witnessSystem]
  · norm_num [weightedMixOf, witnessSystem]
  · norm_num [witnessSystem]
  · norm_num [witnessSystem]
  · exact (comparative_financial_architecture witnessSystem).1 (by norm_num [matchingResidualOf, differenceOf, witnessSystem]) (by norm_num [matchingResidualOf, differenceOf, witnessSystem]) (by norm_num [matchingResidualOf, differenceOf, witnessSystem]) (by norm_num [matchingResidualOf, differenceOf, witnessSystem]) (by norm_num [mixedOutputResidual, weightedMixOf, witnessSystem]) (by norm_num [weightedMixOf, witnessSystem]) (by norm_num [witnessSystem]) (by norm_num [witnessSystem])
#print axioms ComparativeFinancialArchitecture.headline_witness

end

end ComparativeFinancialArchitecture
