/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import ConstitutionComparison
import GovernanceComparison
import CaptureConcentration
import VotingPower

/-!
# Comparative constitutional economics (Stage 1412)

Roadmap 1367--1416, Milestone 20 (1412--1416), Stage 1412, opening
the institutional implementation milestone: compare governance and
institutional designs under different ownership distributions and
incentive structures. The landed base already has the pieces
separately: between two mixed payout rules neither beats the other
on both the floor and the reward for holding more
(`ConstitutionComparison.no_dominance`, Stage 1094); a mixed payout
rule pays out exactly the stated total, gives every holder at least
the stated floor, and separates two holders by the stated share gap
(`GovernanceComparison.mix_total`, `mix_floor`, `mix_gap`, Stage
1088); a holder above one half forces the concentration index above
one quarter, and the index never exceeds one for non-negative shares
summing to one (`CaptureConcentration.majority_floor`,
`herfindahl_le_one`, Stage 1083); and at a quota of at least one
half two disjoint coalitions cannot both be decisive, a single
holder is decisive exactly when the stated quota share of total
weight is below that holder's weight, and a non-decisive coalition's
complement carries at least half the weight
(`VotingPower.quota_proper`, `single_decisive_iff`,
`complement_blocks`, Stage 1081). The neighbouring stages state the
rest of the programme in prose for this stage: the matched
comparison of financial architectures (1410) and out-of-sample
validation (1411) behind it in Milestone 19, and legal
enforceability (1413), operational integrity (1414), transition
pilots (1415) and the general release (1416) ahead of it in
Milestone 20. What no landed stage joins is the constitutional
comparison question stated before any institution is consulted:
given a common population, payout and profit, and for each of two
constitutions a floor weight, broad and top ownership shares, a
concentration index, an amendment quota, a decisive quota, a
manager share, a monitoring cost, participation, output, investment,
downside loss and claims against common assets and reserves, which
differences between the designs the stated numbers support, which
they do not, and exactly where the boundaries lie -- a single holder
above the decisive quota, an amendment quota of one, a floor weight
of one leaving no pro-rata pool, and an output gain bought with a
fall in broad income so that neither design dominates. This stage
builds that join and opens Milestone 20.

The restricted layer is two stated constitutions at one common
population, payout and profit, with no institution in hand and none
claimed. Every number is a supplied design parameter or a supplied
outcome; a comparison here is a conditional arithmetic statement of
the form: if the two designs take these parameters and outcomes,
then the stated floor, pool, gap, margin, or cover surplus must
take that value. Nothing is estimated, enacted, or attributed to a
constitution as a cause in this layer, and no outcome is asserted
to occur under any real governance design. In particular a top
share above a stated quota is an arithmetic margin, not a proof
that one holder controls a real institution, and a higher amendment
quota is a stated number, not by itself stability, legitimacy, or
protection against capture.

The comparison is deliberately two-sided. A constitution that
raises the floor weight pays every holder more before shares are
counted and leaves less to distribute in proportion to ownership;
that is the landed no-dominance trade-off restated as arithmetic on
the two stated designs, not a defect to be argued away. A
constitution that broadens ownership lowers the top share and the
concentration index at the stated numbers and can still be the
harder one to amend. A constitution that raises output and
investment and lowers downside loss at the stated numbers can
still lose on the pro-rata pool and on ease of amendment. The
headline therefore joins the differences without collapsing them
into a single ranking: dominance is stated criterion by criterion,
and the NEGATIVEs mark where a single-criterion reading breaks.

**Results.**

* `floor_and_prorata_tradeoff`: each constitution's floor per
  holder is its floor weight times payout over population, its
  pro-rata pool is one less floor weight times payout, the two
  parts sum to the payout, and the higher floor weight gives the
  higher floor and the lower pool at positive payout.
* `ownership_distribution_comparison`: the broad share gap is
  broad-constitution less concentrated-constitution broad share,
  positive exactly when the broad share is higher; the top share
  reduction is the reverse difference, and complements to one
  reverse each gap.
* `concentration_comparison`: the concentration reduction is the
  concentrated less broad constitution index, positive exactly when
  the broad index is lower; the index ratio is below one exactly
  when the broad index is below a positive concentrated index.
* `quota_and_decisiveness`: each constitution's top margin is top
  share less decisive quota, positive exactly when the top share
  exceeds the quota; a top share above one half is the stated
  majority condition, and equal quotas make the margin difference
  the top share difference.
* `amendment_and_stability`: each blocking threshold is one less
  amendment quota; the higher amendment quota gives the lower
  blocking threshold, and the quota gap is the reverse of the
  blocking threshold gap.
* `participation_and_incentives`: the participation gap and manager
  share gap are broad less concentrated values with sign forms;
  manager income is manager share times profit for each design, and
  the monitoring cost reduction is concentrated less broad cost.
* `output_investment_comparison`: output and investment gaps are
  broad less concentrated values, positive exactly when the broad
  constitution value exceeds the concentrated value, with
  per-capita output gap as output gap over population.
* `downside_and_claims_cover`: the downside loss reduction and
  claims reduction are concentrated less broad values; each cover
  surplus is assets plus reserves less claims, non-negative exactly
  when claims are within cover, and the surplus difference is the
  claims reduction.
* `broad_income_distribution`: broad income under each constitution
  is its broad share times the common profit, the broad income gap
  is the broad share gap times profit, and top income likewise
  follows the top share.
* `dominance_and_tradeoff_constitutions`: the broad constitution
  dominates on the stated outcome criteria exactly when output,
  investment, broad share and participation are at least the
  concentrated values and downside loss, claims, top share and
  concentration are at most the concentrated values; higher output
  with a lower pro-rata pool rules out dominance on those two
  criteria together.
* `joint_constitutional_comparison`: under a higher broad floor
  weight, a higher broad amendment quota, and claims within cover
  for both designs, the broad floor is higher, its pool and
  blocking threshold are lower, both cover surpluses are
  non-negative, and the broad income gap is the share gap times
  profit.
* `scale_and_units_constitutional`: scaling payout by a factor
  scales each floor and pool; scaling both outputs by a non-zero
  factor leaves their ratio unchanged; per-capita output times
  population returns output at non-zero population.
* `comparative_constitutional_economics` (headline): under the
  stated floor, quota and cover conditions, the broad constitution
  floor is higher and its pool and blocking threshold lower, both
  designs' claims are covered, the output gap and broad income gap
  take their stated forms, and the cover surplus difference is the
  claims reduction.
* `single_holder_decisive_NEGATIVE` (NEGATIVE): a top share of
  `3 / 5` against a decisive quota of `1 / 2` leaves a top margin
  of `1 / 10`. Above the quota, one holder carries the stated
  decisive weight alone, whatever the broad share elsewhere.
* `amendment_quota_one_NEGATIVE` (NEGATIVE): an amendment quota of
  `1` leaves a blocking threshold of `0`, and a quota of `3 / 4`
  leaves `1 / 4`. At quota one the stated rule needs everyone,
  which is paralysis stated as arithmetic, not protection.
* `floor_weight_one_NEGATIVE` (NEGATIVE): a floor weight of `1` at
  payout `1000` leaves a pro-rata pool of `0`, and a floor weight
  of `0` leaves a floor per holder of `0` at population `50`. Each
  extreme deletes one side of the payout rule.
* `output_gain_broad_loss_NEGATIVE` (NEGATIVE): output `1000`
  exceeds `950` by `50` while broad income at profit `300` falls
  from `180` to `60`, a gap of `-120`. Higher output with lower
  broad income is a trade-off, not dominance.
* `cited_constitutional_legs`: landed legs cited whole -- neither
  mixed payout rule beating the other on both floor and reward
  (Stage 1094); a mixed rule paying out exactly the total,
  respecting its floor, and separating holders by the share gap
  (Stage 1088); a majority holder forcing concentration above one
  quarter and the index never exceeding one (Stage 1083); disjoint
  coalitions not both decisive at quota at least one half, the
  single-holder decisive condition, and the complement weight bound
  (Stage 1081).
* `witness_concrete`: population `50`, payout `1000`, profit `300`;
  concentrated constitution floor weight `1 / 5`, broad share
  `1 / 5`, top share `3 / 5`, concentration `2 / 5`, amendment
  quota `3 / 5`, decisive quota `1 / 2`, manager share `1 / 10`,
  monitoring cost `20`, participation `2 / 5`, output `950`,
  investment `200`, downside loss `120`, claims `900`; broad
  constitution floor weight `3 / 5`, broad share `3 / 5`, top share
  `1 / 5`, concentration `1 / 5`, amendment quota `3 / 4`, decisive
  quota `1 / 2`, manager share `3 / 10`, monitoring cost `10`,
  participation `4 / 5`, output `1000`, investment `250`, downside
  loss `60`, claims `750`; assets `800`, reserves `100`, cover
  surpluses `0` and `150`; floors per holder `4` and `12`, pools
  `800` and `400`; broad incomes `60` and `180`, gap `120`; output
  gap `50`, investment gap `50`, loss reduction `60`, claims
  reduction `150`.

**Supplied:** common population, payout and profit; each
constitution's floor weight, broad and top shares, concentration
index, amendment and decisive quotas, manager share, monitoring
cost, participation, output, investment, downside loss and claims;
and common assets and reserves. No institution is supplied or
claimed in hand; these are the parameters and outcomes a
constitutional comparison would have to report, at whatever values
it reports them.
**Derived:** floors per holder and pro-rata pools; broad, top,
concentration, participation, manager share, output and investment
gaps and reductions; top margins against quota; blocking
thresholds; manager and broad and top incomes; cover surpluses and
their difference; per-capita outputs; dominance on the stated
criteria; and all four NEGATIVEs.

**Built on.** `ConstitutionComparison` (Stage 1094),
`GovernanceComparison` (Stage 1088), `CaptureConcentration`
(Stage 1083), `VotingPower` (Stage 1081), cited as proved there,
not re-derived. Neighbouring stages 1410, 1411 and 1413--1416 are
prose-cited only, not imported.

**Status: PARTIAL.** The two-constitution, one-population
comparison arithmetic is complete as stated and opens Milestone
20. Not yet joined: legal enforceability of either design (1413);
operational integrity and adversarial resilience (1414);
transition pilots (1415); the general release (1416); the matched
financial architecture comparison behind the outcomes (1410) or
out-of-sample validation of them (1411); endogenous formation of
the ownership distribution under either design; strategic voting,
coalition formation, or amendment dynamics over time; causal
attribution of any gap to a design feature; join to landed GE.

**Not claimed.** No institution is in hand and none is claimed;
supplied numbers are not parameters or outcomes of any real
constitution, firm, cooperative or state, estimates, or forecasts;
a positive gap at supplied numbers is not evidence a design
performs better anywhere; dominance on the stated criteria is not
a welfare, legitimacy, or Shariah-compliance ranking; a top margin
above quota is not proof of real control, nor a margin below it
proof of its absence; a higher amendment quota is not by itself
stability or protection; no number about any real country, sector,
firm or household. -/

namespace ComparativeConstitutionalEconomics

noncomputable section

/-- Two stated constitutions at one common population, payout and profit. Each field on
its own line with its own type. -/
structure ConstitutionSystem where
  population : ℝ
  payout : ℝ
  profit : ℝ
  concentratedFloorWeight : ℝ
  broadFloorWeight : ℝ
  concentratedBroadShare : ℝ
  broadBroadShare : ℝ
  concentratedTopShare : ℝ
  broadTopShare : ℝ
  concentratedConcentration : ℝ
  broadConcentration : ℝ
  concentratedAmendmentQuota : ℝ
  broadAmendmentQuota : ℝ
  concentratedDecisiveQuota : ℝ
  broadDecisiveQuota : ℝ
  concentratedManagerShare : ℝ
  broadManagerShare : ℝ
  concentratedMonitoringCost : ℝ
  broadMonitoringCost : ℝ
  concentratedParticipation : ℝ
  broadParticipation : ℝ
  concentratedOutput : ℝ
  broadOutput : ℝ
  concentratedInvestment : ℝ
  broadInvestment : ℝ
  concentratedDownsideLoss : ℝ
  broadDownsideLoss : ℝ
  concentratedClaims : ℝ
  broadClaims : ℝ
  assets : ℝ
  reserves : ℝ

#print axioms ComparativeConstitutionalEconomics.ConstitutionSystem

/-- Difference of a stated value against a reference value. -/
def differenceOf (stated : ℝ) (reference : ℝ) : ℝ := stated - reference

#print axioms ComparativeConstitutionalEconomics.differenceOf

/-- One stated value as a ratio of another. -/
def ratioOf (part : ℝ) (whole : ℝ) : ℝ := part / whole

#print axioms ComparativeConstitutionalEconomics.ratioOf

/-- Floor per holder at a stated floor weight, payout and population. -/
def floorPerHolderOf (weight : ℝ) (payout : ℝ) (population : ℝ) : ℝ :=
  weight * payout / population

#print axioms ComparativeConstitutionalEconomics.floorPerHolderOf

/-- Pro-rata pool at a stated floor weight and payout. -/
def prorataPoolOf (weight : ℝ) (payout : ℝ) : ℝ :=
  (1 - weight) * payout

#print axioms ComparativeConstitutionalEconomics.prorataPoolOf

/-- Cover surplus at stated assets, reserves and claims. -/
def coverSurplusOf (assets : ℝ) (reserves : ℝ) (claims : ℝ) : ℝ :=
  assets + reserves - claims

#print axioms ComparativeConstitutionalEconomics.coverSurplusOf

/-- Broad share gap: broad less concentrated constitution. -/
def broadShareGap (s : ConstitutionSystem) : ℝ :=
  differenceOf s.broadBroadShare s.concentratedBroadShare

#print axioms ComparativeConstitutionalEconomics.broadShareGap

/-- Top share reduction: concentrated less broad constitution. -/
def topShareReduction (s : ConstitutionSystem) : ℝ :=
  differenceOf s.concentratedTopShare s.broadTopShare

#print axioms ComparativeConstitutionalEconomics.topShareReduction

/-- Output gap: broad less concentrated constitution. -/
def outputGap (s : ConstitutionSystem) : ℝ :=
  differenceOf s.broadOutput s.concentratedOutput

#print axioms ComparativeConstitutionalEconomics.outputGap

/-- Downside loss reduction: concentrated less broad constitution. -/
def downsideLossReduction (s : ConstitutionSystem) : ℝ :=
  differenceOf s.concentratedDownsideLoss s.broadDownsideLoss

#print axioms ComparativeConstitutionalEconomics.downsideLossReduction

/-- Claims reduction: concentrated less broad constitution. -/
def claimsReduction (s : ConstitutionSystem) : ℝ :=
  differenceOf s.concentratedClaims s.broadClaims

#print axioms ComparativeConstitutionalEconomics.claimsReduction

/-- Blocking threshold at a stated amendment quota. -/
def blockingThresholdOf (quota : ℝ) : ℝ := 1 - quota

#print axioms ComparativeConstitutionalEconomics.blockingThresholdOf

/-- The concrete witness system. -/
def witnessSystem : ConstitutionSystem where
  population := 50
  payout := 1000
  profit := 300
  concentratedFloorWeight := 1 / 5
  broadFloorWeight := 3 / 5
  concentratedBroadShare := 1 / 5
  broadBroadShare := 3 / 5
  concentratedTopShare := 3 / 5
  broadTopShare := 1 / 5
  concentratedConcentration := 2 / 5
  broadConcentration := 1 / 5
  concentratedAmendmentQuota := 3 / 5
  broadAmendmentQuota := 3 / 4
  concentratedDecisiveQuota := 1 / 2
  broadDecisiveQuota := 1 / 2
  concentratedManagerShare := 1 / 10
  broadManagerShare := 3 / 10
  concentratedMonitoringCost := 20
  broadMonitoringCost := 10
  concentratedParticipation := 2 / 5
  broadParticipation := 4 / 5
  concentratedOutput := 950
  broadOutput := 1000
  concentratedInvestment := 200
  broadInvestment := 250
  concentratedDownsideLoss := 120
  broadDownsideLoss := 60
  concentratedClaims := 900
  broadClaims := 750
  assets := 800
  reserves := 100

#print axioms ComparativeConstitutionalEconomics.witnessSystem

/-- **Floor and pro-rata trade-off.** Each floor per holder is floor weight times
payout over population, each pro-rata pool is one less floor weight times payout, the
parts sum to the payout, and the higher floor weight gives the higher floor and the
lower pool at positive payout and population. -/
theorem floor_and_prorata_tradeoff (s : ConstitutionSystem) :
    (floorPerHolderOf s.broadFloorWeight s.payout s.population =
      s.broadFloorWeight * s.payout / s.population) ∧
    (prorataPoolOf s.broadFloorWeight s.payout =
      (1 - s.broadFloorWeight) * s.payout) ∧
    (s.broadFloorWeight * s.payout +
        prorataPoolOf s.broadFloorWeight s.payout = s.payout) ∧
    (0 < s.payout → 0 < s.population →
      s.concentratedFloorWeight < s.broadFloorWeight →
      floorPerHolderOf s.concentratedFloorWeight s.payout s.population <
        floorPerHolderOf s.broadFloorWeight s.payout s.population) ∧
    (0 < s.payout → s.concentratedFloorWeight < s.broadFloorWeight →
      prorataPoolOf s.broadFloorWeight s.payout <
        prorataPoolOf s.concentratedFloorWeight s.payout) ∧
    (prorataPoolOf s.broadFloorWeight s.payout -
        prorataPoolOf s.concentratedFloorWeight s.payout =
      -(s.broadFloorWeight - s.concentratedFloorWeight) * s.payout) := by
  refine ⟨rfl, rfl, ?_, ?_, ?_, ?_⟩
  · unfold prorataPoolOf
    ring
  · intro hpayout hpopulation hweight
    unfold floorPerHolderOf
    apply div_lt_div_of_pos_right _ hpopulation
    exact mul_lt_mul_of_pos_right hweight hpayout
  · intro hpayout hweight
    unfold prorataPoolOf
    have hpool : (1 - s.broadFloorWeight) <
        (1 - s.concentratedFloorWeight) := by linarith
    exact mul_lt_mul_of_pos_right hpool hpayout
  · unfold prorataPoolOf
    ring

#print axioms ComparativeConstitutionalEconomics.floor_and_prorata_tradeoff

/-- **Ownership distribution comparison.** The broad share gap is broad less
concentrated broad share, positive exactly when the broad share is higher; the top
share reduction is the reverse difference, and complements reverse each gap. -/
theorem ownership_distribution_comparison (s : ConstitutionSystem) :
    (broadShareGap s = s.broadBroadShare - s.concentratedBroadShare) ∧
    (0 < broadShareGap s ↔
      s.concentratedBroadShare < s.broadBroadShare) ∧
    (broadShareGap s = 0 ↔
      s.broadBroadShare = s.concentratedBroadShare) ∧
    (topShareReduction s =
      s.concentratedTopShare - s.broadTopShare) ∧
    (0 < topShareReduction s ↔ s.broadTopShare < s.concentratedTopShare) ∧
    ((1 - s.broadBroadShare) - (1 - s.concentratedBroadShare) =
      -broadShareGap s) := by
  refine ⟨rfl, ?_, ?_, rfl, ?_, ?_⟩
  · unfold broadShareGap differenceOf
    constructor <;> intro h <;> linarith
  · unfold broadShareGap differenceOf
    constructor <;> intro h <;> linarith
  · unfold topShareReduction differenceOf
    constructor <;> intro h <;> linarith
  · unfold broadShareGap differenceOf
    ring

#print axioms ComparativeConstitutionalEconomics.ownership_distribution_comparison

/-- **Concentration comparison.** The concentration reduction is concentrated less
broad index, positive exactly when the broad index is lower; the index ratio is below
one exactly when the broad index is below a positive concentrated index. -/
theorem concentration_comparison (s : ConstitutionSystem) :
    (s.concentratedConcentration - s.broadConcentration =
      differenceOf s.concentratedConcentration s.broadConcentration) ∧
    (0 < s.concentratedConcentration - s.broadConcentration ↔
      s.broadConcentration < s.concentratedConcentration) ∧
    (0 < s.concentratedConcentration →
      (ratioOf s.broadConcentration s.concentratedConcentration < 1 ↔
        s.broadConcentration < s.concentratedConcentration)) ∧
    (s.broadConcentration = s.concentratedConcentration -
      (s.concentratedConcentration - s.broadConcentration)) ∧
    (s.concentratedConcentration ≤ 1 → s.broadConcentration ≤
      s.concentratedConcentration → s.broadConcentration ≤ 1) ∧
    (∀ (extra : ℝ), (s.concentratedConcentration + extra) -
        s.broadConcentration =
        (s.concentratedConcentration - s.broadConcentration) + extra) := by
  refine ⟨rfl, ?_, ?_, by ring, ?_, ?_⟩
  · constructor <;> intro h <;> linarith
  · intro hconcentrated
    unfold ratioOf
    rw [div_lt_one hconcentrated]
  · intro hone hle
    linarith
  · intro extra
    ring

#print axioms ComparativeConstitutionalEconomics.concentration_comparison

/-- **Quota and decisiveness.** Each top margin is top share less decisive quota,
positive exactly when the top share exceeds the quota; equal quotas make the margin
difference the top share difference. -/
theorem quota_and_decisiveness (s : ConstitutionSystem) :
    (s.concentratedTopShare - s.concentratedDecisiveQuota =
      differenceOf s.concentratedTopShare s.concentratedDecisiveQuota) ∧
    (0 < s.concentratedTopShare - s.concentratedDecisiveQuota ↔
      s.concentratedDecisiveQuota < s.concentratedTopShare) ∧
    (0 < s.broadTopShare - s.broadDecisiveQuota ↔
      s.broadDecisiveQuota < s.broadTopShare) ∧
    (s.concentratedDecisiveQuota = s.broadDecisiveQuota →
      (s.concentratedTopShare - s.concentratedDecisiveQuota) -
          (s.broadTopShare - s.broadDecisiveQuota) =
        topShareReduction s) ∧
    (1 / 2 < s.concentratedTopShare →
      s.concentratedDecisiveQuota ≤ 1 / 2 →
      0 < s.concentratedTopShare - s.concentratedDecisiveQuota) ∧
    (s.broadTopShare ≤ s.broadDecisiveQuota →
      ¬ (0 < s.broadTopShare - s.broadDecisiveQuota)) := by
  refine ⟨rfl, ?_, ?_, ?_, ?_, ?_⟩
  · constructor <;> intro h <;> linarith
  · constructor <;> intro h <;> linarith
  · intro hquota
    unfold topShareReduction differenceOf
    linarith
  · intro htop hquota
    linarith
  · intro htop hmargin
    linarith

#print axioms ComparativeConstitutionalEconomics.quota_and_decisiveness

/-- **Amendment and stability.** Each blocking threshold is one less amendment quota;
the higher amendment quota gives the lower blocking threshold, and the quota gap is
the reverse of the blocking threshold gap. -/
theorem amendment_and_stability (s : ConstitutionSystem) :
    (blockingThresholdOf s.broadAmendmentQuota =
      1 - s.broadAmendmentQuota) ∧
    (s.concentratedAmendmentQuota < s.broadAmendmentQuota →
      blockingThresholdOf s.broadAmendmentQuota <
        blockingThresholdOf s.concentratedAmendmentQuota) ∧
    (blockingThresholdOf s.broadAmendmentQuota -
        blockingThresholdOf s.concentratedAmendmentQuota =
      -(s.broadAmendmentQuota - s.concentratedAmendmentQuota)) ∧
    (blockingThresholdOf s.broadAmendmentQuota = 0 ↔
      s.broadAmendmentQuota = 1) ∧
    (s.broadAmendmentQuota ≤ 1 →
      0 ≤ blockingThresholdOf s.broadAmendmentQuota) ∧
    (∀ (quota : ℝ), blockingThresholdOf quota + quota = 1) := by
  refine ⟨rfl, ?_, ?_, ?_, ?_, ?_⟩
  · intro hquota
    unfold blockingThresholdOf
    linarith
  · unfold blockingThresholdOf
    ring
  · unfold blockingThresholdOf
    constructor <;> intro h <;> linarith
  · intro hquota
    unfold blockingThresholdOf
    linarith
  · intro quota
    unfold blockingThresholdOf
    ring

#print axioms ComparativeConstitutionalEconomics.amendment_and_stability

/-- **Participation and incentives.** Participation and manager share gaps are broad
less concentrated values with sign forms; manager income is manager share times
profit, and the monitoring cost reduction is concentrated less broad cost. -/
theorem participation_and_incentives (s : ConstitutionSystem) :
    (0 < s.broadParticipation - s.concentratedParticipation ↔
      s.concentratedParticipation < s.broadParticipation) ∧
    (0 < s.broadManagerShare - s.concentratedManagerShare ↔
      s.concentratedManagerShare < s.broadManagerShare) ∧
    (s.broadManagerShare * s.profit -
        s.concentratedManagerShare * s.profit =
      (s.broadManagerShare - s.concentratedManagerShare) * s.profit) ∧
    (0 < s.concentratedMonitoringCost - s.broadMonitoringCost ↔
      s.broadMonitoringCost < s.concentratedMonitoringCost) ∧
    ((1 - s.broadParticipation) - (1 - s.concentratedParticipation) =
      -(s.broadParticipation - s.concentratedParticipation)) ∧
    (s.broadParticipation = s.concentratedParticipation +
      (s.broadParticipation - s.concentratedParticipation)) := by
  refine ⟨?_, ?_, by ring, ?_, by ring, by ring⟩
  · constructor <;> intro h <;> linarith
  · constructor <;> intro h <;> linarith
  · constructor <;> intro h <;> linarith

#print axioms ComparativeConstitutionalEconomics.participation_and_incentives

/-- **Output and investment comparison.** Output and investment gaps are broad less
concentrated values, positive exactly when the broad value exceeds the concentrated
value, with the per-capita output gap as output gap over population. -/
theorem output_investment_comparison (s : ConstitutionSystem) :
    (outputGap s = s.broadOutput - s.concentratedOutput) ∧
    (0 < outputGap s ↔ s.concentratedOutput < s.broadOutput) ∧
    (outputGap s = 0 ↔ s.broadOutput = s.concentratedOutput) ∧
    (0 < s.broadInvestment - s.concentratedInvestment ↔
      s.concentratedInvestment < s.broadInvestment) ∧
    (s.broadOutput / s.population - s.concentratedOutput / s.population =
      outputGap s / s.population) ∧
    (∀ (extra : ℝ), (s.broadOutput + extra) - s.concentratedOutput =
      outputGap s + extra) := by
  refine ⟨rfl, ?_, ?_, ?_, ?_, ?_⟩
  · unfold outputGap differenceOf
    constructor <;> intro h <;> linarith
  · unfold outputGap differenceOf
    constructor <;> intro h <;> linarith
  · constructor <;> intro h <;> linarith
  · unfold outputGap differenceOf
    rw [sub_div]
  · intro extra
    unfold outputGap differenceOf
    ring

#print axioms ComparativeConstitutionalEconomics.output_investment_comparison

/-- **Downside loss and claims cover.** Loss and claims reductions are concentrated
less broad values; each cover surplus is assets plus reserves less claims,
non-negative exactly when claims are within cover, and the surplus difference is the
claims reduction. -/
theorem downside_and_claims_cover (s : ConstitutionSystem) :
    (downsideLossReduction s =
      s.concentratedDownsideLoss - s.broadDownsideLoss) ∧
    (0 < downsideLossReduction s ↔
      s.broadDownsideLoss < s.concentratedDownsideLoss) ∧
    (0 ≤ coverSurplusOf s.assets s.reserves s.broadClaims ↔
      s.broadClaims ≤ s.assets + s.reserves) ∧
    (0 ≤ coverSurplusOf s.assets s.reserves s.concentratedClaims ↔
      s.concentratedClaims ≤ s.assets + s.reserves) ∧
    (coverSurplusOf s.assets s.reserves s.broadClaims -
        coverSurplusOf s.assets s.reserves s.concentratedClaims =
      claimsReduction s) ∧
    (claimsReduction s = s.concentratedClaims - s.broadClaims) := by
  refine ⟨rfl, ?_, ?_, ?_, ?_, rfl⟩
  · unfold downsideLossReduction differenceOf
    constructor <;> intro h <;> linarith
  · unfold coverSurplusOf
    constructor <;> intro h <;> linarith
  · unfold coverSurplusOf
    constructor <;> intro h <;> linarith
  · unfold coverSurplusOf claimsReduction differenceOf
    ring

#print axioms ComparativeConstitutionalEconomics.downside_and_claims_cover

/-- **Broad income distribution.** Broad income under each constitution is its broad
share times the common profit, the broad income gap is the broad share gap times
profit, and top income follows the top share in the same way. -/
theorem broad_income_distribution (s : ConstitutionSystem) :
    (s.broadBroadShare * s.profit -
        s.concentratedBroadShare * s.profit =
      broadShareGap s * s.profit) ∧
    (0 < s.profit → 0 < broadShareGap s →
      s.concentratedBroadShare * s.profit <
        s.broadBroadShare * s.profit) ∧
    (s.concentratedTopShare * s.profit - s.broadTopShare * s.profit =
      topShareReduction s * s.profit) ∧
    (s.broadBroadShare * s.profit + (1 - s.broadBroadShare) * s.profit =
      s.profit) ∧
    (∀ (factor : ℝ), s.broadBroadShare * (factor * s.profit) =
      factor * (s.broadBroadShare * s.profit)) ∧
    (broadShareGap s = 0 →
      s.broadBroadShare * s.profit =
        s.concentratedBroadShare * s.profit) := by
  refine ⟨?_, ?_, ?_, by ring, ?_, ?_⟩
  · unfold broadShareGap differenceOf
    ring
  · intro hprofit hgap
    unfold broadShareGap differenceOf at hgap
    have hshare : s.concentratedBroadShare < s.broadBroadShare := by
      linarith
    exact mul_lt_mul_of_pos_right hshare hprofit
  · unfold topShareReduction differenceOf
    ring
  · intro factor
    ring
  · intro hgap
    unfold broadShareGap differenceOf at hgap
    have hshare : s.broadBroadShare = s.concentratedBroadShare := by
      linarith
    rw [hshare]

#print axioms ComparativeConstitutionalEconomics.broad_income_distribution

/-- **Dominance and trade-off between constitutions.** The broad constitution
dominates on the stated outcome criteria exactly when output, investment, broad share
and participation are at least the concentrated values and downside loss, claims, top
share and concentration are at most the concentrated values; higher output with a
lower pro-rata pool rules out dominance on those two criteria together. -/
theorem dominance_and_tradeoff_constitutions (s : ConstitutionSystem) :
    ((s.concentratedOutput ≤ s.broadOutput ∧
        s.concentratedInvestment ≤ s.broadInvestment ∧
        s.concentratedBroadShare ≤ s.broadBroadShare ∧
        s.concentratedParticipation ≤ s.broadParticipation ∧
        s.broadDownsideLoss ≤ s.concentratedDownsideLoss ∧
        s.broadClaims ≤ s.concentratedClaims ∧
        s.broadTopShare ≤ s.concentratedTopShare ∧
        s.broadConcentration ≤ s.concentratedConcentration) ↔
      (0 ≤ outputGap s ∧
        0 ≤ s.broadInvestment - s.concentratedInvestment ∧
        0 ≤ broadShareGap s ∧
        0 ≤ s.broadParticipation - s.concentratedParticipation ∧
        0 ≤ downsideLossReduction s ∧ 0 ≤ claimsReduction s ∧
        0 ≤ topShareReduction s ∧
        0 ≤ s.concentratedConcentration - s.broadConcentration)) ∧
    (s.concentratedOutput < s.broadOutput →
      prorataPoolOf s.broadFloorWeight s.payout <
        prorataPoolOf s.concentratedFloorWeight s.payout →
      ¬ (s.concentratedOutput ≤ s.broadOutput ∧
        prorataPoolOf s.concentratedFloorWeight s.payout ≤
          prorataPoolOf s.broadFloorWeight s.payout) ∧
      ¬ (s.broadOutput ≤ s.concentratedOutput ∧
        prorataPoolOf s.broadFloorWeight s.payout ≤
          prorataPoolOf s.concentratedFloorWeight s.payout)) ∧
    (outputGap s < 0 → ¬ (s.concentratedOutput ≤ s.broadOutput)) ∧
    (downsideLossReduction s < 0 →
      ¬ (s.broadDownsideLoss ≤ s.concentratedDownsideLoss)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold outputGap broadShareGap downsideLossReduction claimsReduction
      topShareReduction differenceOf
    constructor
    · intro h
      refine ⟨by linarith, by linarith, by linarith, by linarith,
        by linarith, by linarith, by linarith, by linarith⟩
    · intro h
      refine ⟨by linarith, by linarith, by linarith, by linarith,
        by linarith, by linarith, by linarith, by linarith⟩
  · intro houtput hpool
    constructor
    · intro hboth
      linarith
    · intro hboth
      linarith
  · intro hgap hle
    unfold outputGap differenceOf at hgap
    linarith
  · intro hreduction hle
    unfold downsideLossReduction differenceOf at hreduction
    linarith

#print axioms ComparativeConstitutionalEconomics.dominance_and_tradeoff_constitutions

/-- **Joint constitutional comparison.** Under a higher broad floor weight, a higher
broad amendment quota, and claims within cover for both designs, the broad floor is
higher, its pool and blocking threshold are lower, both cover surpluses are
non-negative, and the broad income gap is the share gap times profit. -/
theorem joint_constitutional_comparison (s : ConstitutionSystem) :
    (0 < s.payout → 0 < s.population →
      s.concentratedFloorWeight < s.broadFloorWeight →
      s.concentratedAmendmentQuota < s.broadAmendmentQuota →
      s.broadClaims ≤ s.assets + s.reserves →
      s.concentratedClaims ≤ s.assets + s.reserves →
      (floorPerHolderOf s.concentratedFloorWeight s.payout s.population <
        floorPerHolderOf s.broadFloorWeight s.payout s.population) ∧
      (prorataPoolOf s.broadFloorWeight s.payout <
        prorataPoolOf s.concentratedFloorWeight s.payout) ∧
      (blockingThresholdOf s.broadAmendmentQuota <
        blockingThresholdOf s.concentratedAmendmentQuota) ∧
      (0 ≤ coverSurplusOf s.assets s.reserves s.broadClaims) ∧
      (0 ≤ coverSurplusOf s.assets s.reserves s.concentratedClaims) ∧
      (s.broadBroadShare * s.profit -
          s.concentratedBroadShare * s.profit =
        broadShareGap s * s.profit)) ∧
    (s.concentratedAmendmentQuota < s.broadAmendmentQuota →
      blockingThresholdOf s.broadAmendmentQuota <
        blockingThresholdOf s.concentratedAmendmentQuota) ∧
    (s.broadClaims ≤ s.assets + s.reserves →
      0 ≤ coverSurplusOf s.assets s.reserves s.broadClaims) := by
  refine ⟨?_, ?_, ?_⟩
  · intro hpayout hpopulation hweight hquota hbroadcover hconccover
    refine ⟨(floor_and_prorata_tradeoff s).2.2.2.1 hpayout hpopulation
        hweight,
      (floor_and_prorata_tradeoff s).2.2.2.2.1 hpayout hweight,
      (amendment_and_stability s).2.1 hquota,
      (downside_and_claims_cover s).2.2.1.mpr hbroadcover,
      (downside_and_claims_cover s).2.2.2.1.mpr hconccover,
      (broad_income_distribution s).1⟩
  · intro hquota
    exact (amendment_and_stability s).2.1 hquota
  · intro hbroadcover
    exact (downside_and_claims_cover s).2.2.1.mpr hbroadcover

#print axioms ComparativeConstitutionalEconomics.joint_constitutional_comparison

/-- **Scale and units for a constitutional comparison.** Scaling payout by a factor
scales each floor and pool; scaling both outputs by a non-zero factor leaves their
ratio unchanged; per-capita output times population returns output. -/
theorem scale_and_units_constitutional (s : ConstitutionSystem) :
    (∀ (factor : ℝ), prorataPoolOf s.broadFloorWeight
        (factor * s.payout) =
        factor * prorataPoolOf s.broadFloorWeight s.payout) ∧
    (∀ (factor : ℝ), floorPerHolderOf s.broadFloorWeight
        (factor * s.payout) s.population =
        factor * floorPerHolderOf s.broadFloorWeight s.payout
          s.population) ∧
    (∀ (factor : ℝ), factor ≠ 0 →
      ratioOf (factor * s.broadOutput) (factor * s.concentratedOutput) =
        ratioOf s.broadOutput s.concentratedOutput) ∧
    (s.population ≠ 0 → s.broadOutput / s.population * s.population =
      s.broadOutput) ∧
    (∀ (factor : ℝ), coverSurplusOf (factor * s.assets)
        (factor * s.reserves) (factor * s.broadClaims) =
        factor * coverSurplusOf s.assets s.reserves s.broadClaims) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro factor
    unfold prorataPoolOf
    ring
  · intro factor
    unfold floorPerHolderOf
    ring
  · intro factor hfactor
    unfold ratioOf
    exact mul_div_mul_left s.broadOutput s.concentratedOutput hfactor
  · intro hpopulation
    exact div_mul_cancel₀ s.broadOutput hpopulation
  · intro factor
    unfold coverSurplusOf
    ring

#print axioms ComparativeConstitutionalEconomics.scale_and_units_constitutional

/-- **Headline: comparative constitutional economics.** Under the stated floor, quota
and cover conditions, the broad constitution floor is higher and its pool and blocking
threshold lower, both designs' claims are covered, the output gap and broad income gap
take their stated forms, and the cover surplus difference is the claims reduction. -/
theorem comparative_constitutional_economics (s : ConstitutionSystem) :
    (0 < s.payout → 0 < s.population →
      s.concentratedFloorWeight < s.broadFloorWeight →
      s.concentratedAmendmentQuota < s.broadAmendmentQuota →
      s.broadClaims ≤ s.assets + s.reserves →
      s.concentratedClaims ≤ s.assets + s.reserves →
      (floorPerHolderOf s.concentratedFloorWeight s.payout s.population <
        floorPerHolderOf s.broadFloorWeight s.payout s.population) ∧
      (prorataPoolOf s.broadFloorWeight s.payout <
        prorataPoolOf s.concentratedFloorWeight s.payout) ∧
      (blockingThresholdOf s.broadAmendmentQuota <
        blockingThresholdOf s.concentratedAmendmentQuota) ∧
      (0 ≤ coverSurplusOf s.assets s.reserves s.broadClaims) ∧
      (0 ≤ coverSurplusOf s.assets s.reserves s.concentratedClaims) ∧
      (outputGap s = s.broadOutput - s.concentratedOutput) ∧
      (s.broadBroadShare * s.profit -
          s.concentratedBroadShare * s.profit =
        broadShareGap s * s.profit) ∧
      (coverSurplusOf s.assets s.reserves s.broadClaims -
          coverSurplusOf s.assets s.reserves s.concentratedClaims =
        claimsReduction s)) ∧
    (0 < outputGap s ↔ s.concentratedOutput < s.broadOutput) ∧
    (0 < broadShareGap s ↔
      s.concentratedBroadShare < s.broadBroadShare) := by
  refine ⟨?_, ?_, ?_⟩
  · intro hpayout hpopulation hweight hquota hbroadcover hconccover
    have hjoint := (joint_constitutional_comparison s).1 hpayout
      hpopulation hweight hquota hbroadcover hconccover
    refine ⟨hjoint.1, hjoint.2.1, hjoint.2.2.1, hjoint.2.2.2.1,
      hjoint.2.2.2.2.1, rfl, hjoint.2.2.2.2.2,
      (downside_and_claims_cover s).2.2.2.2.1⟩
  · exact (output_investment_comparison s).2.1
  · exact (ownership_distribution_comparison s).2.1

#print axioms ComparativeConstitutionalEconomics.comparative_constitutional_economics

/-- **NEGATIVE: single holder decisive.** Top share `3 / 5` against decisive quota
`1 / 2`: top margin `1 / 10`, and the top share is above one half. -/
theorem single_holder_decisive_NEGATIVE :
    ((3 / 5 : ℝ) - 1 / 2 = 1 / 10) ∧ ((1 / 2 : ℝ) < 3 / 5) ∧
    (0 < (3 / 5 : ℝ) - 1 / 2) ∧ ((1 / 5 : ℝ) - 1 / 2 = -3 / 10) ∧
    (∀ (top : ℝ), ∀ (quota : ℝ), quota < top → 0 < top - quota) := by
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩
  intro top quota hquota
  linarith

#print axioms ComparativeConstitutionalEconomics.single_holder_decisive_NEGATIVE

/-- **NEGATIVE: amendment quota one.** Quota `1` leaves blocking threshold `0`; quota
`3 / 4` leaves `1 / 4`; quota `3 / 5` leaves `2 / 5`. -/
theorem amendment_quota_one_NEGATIVE :
    (blockingThresholdOf 1 = 0) ∧ (blockingThresholdOf (3 / 4) = 1 / 4) ∧
    (blockingThresholdOf (3 / 5) = 2 / 5) ∧
    (blockingThresholdOf (3 / 4) < blockingThresholdOf (3 / 5)) ∧
    (∀ (quota : ℝ), 1 < quota → blockingThresholdOf quota < 0) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · norm_num [blockingThresholdOf]
  · norm_num [blockingThresholdOf]
  · norm_num [blockingThresholdOf]
  · norm_num [blockingThresholdOf]
  · intro quota hquota
    unfold blockingThresholdOf
    linarith

#print axioms ComparativeConstitutionalEconomics.amendment_quota_one_NEGATIVE

/-- **NEGATIVE: floor weight extremes.** Floor weight `1` at payout `1000` leaves a
pro-rata pool of `0`; floor weight `0` leaves a floor per holder of `0` at population
`50`; floor weight `6 / 5` leaves a negative pool of `-200`. -/
theorem floor_weight_one_NEGATIVE :
    (prorataPoolOf 1 1000 = 0) ∧ (floorPerHolderOf 0 1000 50 = 0) ∧
    (prorataPoolOf (6 / 5) 1000 = -200) ∧
    (floorPerHolderOf 1 1000 50 = 20) ∧
    (∀ (payout : ℝ), prorataPoolOf 1 payout = 0) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · norm_num [prorataPoolOf]
  · norm_num [floorPerHolderOf]
  · norm_num [prorataPoolOf]
  · norm_num [floorPerHolderOf]
  · intro payout
    unfold prorataPoolOf
    ring

#print axioms ComparativeConstitutionalEconomics.floor_weight_one_NEGATIVE

/-- **NEGATIVE: output gain with broad income loss.** Output `1000` exceeds `950` by
`50` while broad income at profit `300` falls from `180` to `60`, a gap of `-120`;
neither side dominates on both criteria. -/
theorem output_gain_broad_loss_NEGATIVE :
    ((1000 : ℝ) - 950 = 50) ∧ ((1 / 5 : ℝ) * 300 = 60) ∧
    ((3 / 5 : ℝ) * 300 = 180) ∧ ((60 : ℝ) - 180 = -120) ∧
    (¬ ((950 : ℝ) ≤ 1000 ∧ (180 : ℝ) ≤ 60)) := by
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

#print axioms ComparativeConstitutionalEconomics.output_gain_broad_loss_NEGATIVE

/-- **Cited landed legs.** Neither mixed payout rule beating the other on both floor
and reward; a mixed rule paying out exactly the total, respecting its floor, and
separating holders by the share gap; a majority holder forcing concentration above
one quarter and the index never exceeding one; disjoint coalitions not both decisive
at quota at least one half, the single-holder decisive condition, and the complement
weight bound. -/
theorem cited_constitutional_legs :
    (∀ {μ1 : ℝ}, ∀ {μ2 : ℝ}, ∀ {T : ℝ}, μ1 < μ2 → 0 < T →
      ∀ {N : ℝ}, 0 < N → μ1 * T / N < μ2 * T / N ∧
        (1 - μ2) * T < (1 - μ1) * T) ∧
    (∀ {ι : Type*} [Fintype ι] [Nonempty ι] {x : ι → ℝ},
      (∑ i, x i = 1) → ∀ (μ : ℝ), ∀ (T : ℝ),
      ∑ i, GovernanceComparison.mix μ T x i = T) ∧
    (∀ {ι : Type*} [Fintype ι] {μ : ℝ}, ∀ {T : ℝ}, μ ≤ 1 → 0 ≤ T →
      ∀ {x : ι → ℝ}, (∀ i, 0 ≤ x i) → ∀ (i : ι),
      μ * T / Fintype.card ι ≤ GovernanceComparison.mix μ T x i) ∧
    (∀ {ι : Type*} [Fintype ι] (μ : ℝ) (T : ℝ) (x : ι → ℝ) (i : ι)
      (j : ι), GovernanceComparison.mix μ T x i -
        GovernanceComparison.mix μ T x j = (1 - μ) * T * (x i - x j)) ∧
    (∀ {ι : Type*} [Fintype ι] {s : ι → ℝ}, ∀ {k : ι},
      1 / 2 < s k → 1 / 4 < CaptureConcentration.herf s) ∧
    (∀ {ι : Type*} [Fintype ι] {s : ι → ℝ}, (∀ i, 0 ≤ s i) →
      (∑ i, s i = 1) → CaptureConcentration.herf s ≤ 1) ∧
    (∀ {ι : Type*} [Fintype ι] [DecidableEq ι] {w : ι → ℝ},
      (∀ i, 0 ≤ w i) → ∀ {q : ℝ}, 1 / 2 ≤ q →
      ∀ {S : Finset ι}, ∀ {T : Finset ι}, Disjoint S T →
      ¬ (VotingPower.Decisive w q S ∧ VotingPower.Decisive w q T)) ∧
    (∀ {ι : Type*} [Fintype ι] (w : ι → ℝ) (q : ℝ) (i : ι),
      VotingPower.Decisive w q {i} ↔
        q * VotingPower.weight w Finset.univ < w i) ∧
    (∀ {ι : Type*} [Fintype ι] [DecidableEq ι] {w : ι → ℝ},
      ∀ {S : Finset ι}, ¬ VotingPower.Decisive w (1 / 2) S →
      1 / 2 * VotingPower.weight w Finset.univ ≤
        VotingPower.weight w Sᶜ) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro μ1 μ2 T hμ hT N hN
    exact ConstitutionComparison.no_dominance (μ1 := μ1) (μ2 := μ2)
      (T := T) hμ hT (N := N) hN
  · intro ι _inst _nonempty x hx μ T
    exact @GovernanceComparison.mix_total ι _inst _nonempty x hx μ T
  · intro ι _inst μ T hμ hT x hx i
    exact @GovernanceComparison.mix_floor ι _inst μ T hμ hT x hx i
  · intro ι _inst μ T x i j
    exact @GovernanceComparison.mix_gap ι _inst μ T x i j
  · intro ι _inst s k hk
    exact @CaptureConcentration.majority_floor ι _inst s k hk
  · intro ι _inst s hs0 hs
    exact @CaptureConcentration.herfindahl_le_one ι _inst s hs0 hs
  · intro ι _inst _dec w hw q hq S T hST
    exact @VotingPower.quota_proper ι _inst _dec w hw q hq S T hST
  · intro ι _inst w q i
    exact @VotingPower.single_decisive_iff ι _inst w q i
  · intro ι _inst _dec w S hS
    exact @VotingPower.complement_blocks ι _inst _dec w S hS

#print axioms ComparativeConstitutionalEconomics.cited_constitutional_legs

/-- **Concrete witness.** Population `50`, payout `1000`, profit `300`; floors per
holder `4` and `12`, pools `800` and `400`; broad share gap `2 / 5`, top share
reduction `2 / 5`; broad incomes `60` and `180`; output gap `50`, investment gap
`50`, loss reduction `60`, claims reduction `150`; cover surpluses `0` and `150`;
blocking thresholds `2 / 5` and `1 / 4`; top margins `1 / 10` and `-3 / 10`. -/
theorem witness_concrete :
    (floorPerHolderOf witnessSystem.concentratedFloorWeight
      witnessSystem.payout witnessSystem.population = 4) ∧
    (floorPerHolderOf witnessSystem.broadFloorWeight
      witnessSystem.payout witnessSystem.population = 12) ∧
    (prorataPoolOf witnessSystem.concentratedFloorWeight
      witnessSystem.payout = 800) ∧
    (prorataPoolOf witnessSystem.broadFloorWeight
      witnessSystem.payout = 400) ∧
    (broadShareGap witnessSystem = 2 / 5) ∧
    (topShareReduction witnessSystem = 2 / 5) ∧
    (witnessSystem.concentratedBroadShare * witnessSystem.profit =
      60) ∧
    (witnessSystem.broadBroadShare * witnessSystem.profit = 180) ∧
    (outputGap witnessSystem = 50) ∧
    (witnessSystem.broadInvestment -
      witnessSystem.concentratedInvestment = 50) ∧
    (downsideLossReduction witnessSystem = 60) ∧
    (claimsReduction witnessSystem = 150) ∧
    (coverSurplusOf witnessSystem.assets witnessSystem.reserves
      witnessSystem.concentratedClaims = 0) ∧
    (coverSurplusOf witnessSystem.assets witnessSystem.reserves
      witnessSystem.broadClaims = 150) ∧
    (blockingThresholdOf witnessSystem.concentratedAmendmentQuota =
      2 / 5) ∧
    (blockingThresholdOf witnessSystem.broadAmendmentQuota = 1 / 4) ∧
    (witnessSystem.concentratedTopShare -
      witnessSystem.concentratedDecisiveQuota = 1 / 10) ∧
    (witnessSystem.broadTopShare - witnessSystem.broadDecisiveQuota =
      -3 / 10) ∧
    (witnessSystem.concentratedConcentration -
      witnessSystem.broadConcentration = 1 / 5) ∧
    (witnessSystem.broadParticipation -
      witnessSystem.concentratedParticipation = 2 / 5) ∧
    (witnessSystem.broadManagerShare * witnessSystem.profit = 90) ∧
    (witnessSystem.concentratedMonitoringCost -
      witnessSystem.broadMonitoringCost = 10) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num [floorPerHolderOf,
      prorataPoolOf, broadShareGap, topShareReduction, outputGap,
      downsideLossReduction, claimsReduction, coverSurplusOf,
      blockingThresholdOf, differenceOf, witnessSystem]

#print axioms ComparativeConstitutionalEconomics.witness_concrete

end

end ComparativeConstitutionalEconomics
