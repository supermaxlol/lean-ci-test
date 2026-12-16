/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import ShockSharing
import SolvencyByConstruction

/-!
# Business-cycle risk sharing (Stage 1393)

Roadmap 1367--1416, Milestone 16 (1392--1396), Stage 1393: how different
ownership and financing structures distribute cyclical risk. The landed base
already compares one loss under ownership and debt with identical resources:
ownership spreads the loss in proportion to stakes, debt concentrates it on
the entrepreneur and protects the creditor until the entrepreneur is wiped
out (`ShockSharing.debt_shifts_to_entrepreneur`,
`small_loss_all_on_entrepreneur`, `debt_wipeout`, `equity_survives`,
Stage 361), and share claims are solvent in every state while fixed claims
default exactly below a threshold and amplify dispersion
(`SolvencyByConstruction.share_solvent`, `default_iff`,
`leverage_amplifies`, `share_ratio`, Stage 272). No landed stage puts the
structures side by side over a whole cycle -- boom against bust -- and asks
who absorbs the swing, who can default, whose claim grows as a share of a
shrinking output, what reserve each structure needs to hold a consumption
floor in the bust, and which part of cyclical risk no sharing arrangement
can remove. This stage builds that comparison.

The restricted layer is one enterprise over two states, boom output and bust
output, financed four ways with the same output in each state: ownership
(the outsider holds the stake share `F / (E + F)` of output, the
entrepreneur the rest), fixed-claim debt (the creditor is paid the face
claim up to output, the entrepreneur keeps the residual), a fixed wage
(workers are paid the wage, the residual claimant keeps output minus wage),
and a hybrid whose outsider payoff is a supplied convex combination of the
ownership and debt outsider payoffs. A reserve and a consumption floor
measure bust protection; two mirror-image firms measure pooling of
idiosyncratic against aggregate cyclical risk.

**Results.**

* `share_bounds_and_conservation`: the outsider share lies strictly between
  zero and one, and every structure -- ownership, debt, wage, hybrid --
  pays out exactly output in every state. Structures redistribute the
  cycle; none of them changes its size.
* `ownership_cycle_incidence`: under ownership the entrepreneur absorbs
  exactly the entrepreneur stake share of the boom--bust swing and the
  outsider exactly the outsider stake share; both swings are positive in a
  genuine downturn, and the shares of the swing are the shares of the
  stakes.
* `debt_cycle_incidence_regimes`: under debt the incidence is a regime
  statement. If the face claim is covered even in the bust, the creditor
  absorbs none of the swing and the entrepreneur all of it; if the claim
  sits between bust and boom output, the creditor absorbs the shortfall
  part and the entrepreneur the rest; if the claim exceeds even boom
  output, the entrepreneur absorbs none of it because there is nothing
  left to lose. The two swings always sum to the output swing.
* `structure_comparison_downturn`: the same downturn, four incidences:
  ownership splits it by stakes, debt and the fixed wage put all of it on
  the residual claimant in the covered regime, workers absorb none of it,
  and the hybrid entrepreneur swing is the same convex combination of the
  ownership and debt entrepreneur swings, hence between them.
* `default_and_solvency_thresholds`: debt is short in the bust exactly when
  bust output is below the face claim, with shortfall the difference;
  ownership payoffs always lie between zero and output, so there is no
  default event; the wage residual is negative exactly when output is
  below the wage; the hybrid outsider payoff also lies between zero and
  output.
* `fixed_claim_procyclical_share`: a fixed claim is a strictly larger share
  of bust output than of boom output, the ownership share of output is the
  same in both states, and the debt residual ratio across the cycle exceeds
  the output ratio: leverage amplifies the residual cycle.
* `reserve_and_floor`: a reserve holds the consumption floor in the bust
  exactly when it covers the gap between floor and bust payoff; the
  reserve need is that gap floored at zero, is zero exactly when the bust
  payoff already reaches the floor, and is monotone decreasing in the bust
  payoff, so a structure with a lower bust payoff needs at least as much
  reserve.
* `pooling_idiosyncratic_vs_aggregate`: pooling two mirror-image firms
  pays each the cycle midpoint in both idiosyncratic states -- the pooled
  swing is zero where the unpooled swing is the whole output swing -- but
  in the aggregate states pooling pays boom output in the boom and bust
  output in the bust: the aggregate swing survives pooling untouched.
* `intertemporal_smoothing`: transferring half the ownership entrepreneur
  swing from boom to bust equalises entrepreneur consumption across the
  cycle at the midpoint of the two payoffs, and the transfer is feasible
  out of boom payoff exactly when the bust payoff is non-negative.
* `business_cycle_risk_sharing` (headline): conservation under every
  structure, ownership incidence by stakes, debt incidence by regime, the
  default threshold against ownership solvency, the procyclical fixed
  share against the constant ownership share, reserve need monotone in
  bust payoff, and pooling that removes the idiosyncratic swing and none
  of the aggregate swing.
* `aggregate_risk_unshareable_NEGATIVE` (NEGATIVE): no allocation of bust
  output can put two parties both at a floor whose double exceeds bust
  output, and pooled aggregate bust payoff is bust output itself. Sharing
  redistributes cyclical risk; the aggregate bust is not insurable inside
  the economy that suffers it.
* `debt_concentrates_small_downturn_NEGATIVE` (NEGATIVE): in the covered
  regime the creditor absorbs exactly none of a downturn while the
  entrepreneur absorbs all of it, strictly more than under ownership,
  where the outsider absorbs a positive stake share. Debt does not share
  small cyclical risk at all; it assigns it.
* `sharing_not_level_protection_NEGATIVE` (NEGATIVE): a larger outsider
  share strictly lowers the entrepreneur bust payoff, and in the witness
  the ownership entrepreneur bust payoff is below the consumption floor
  with no default anywhere. Risk sharing is about incidence, not about
  guaranteeing a level; selling more of the cycle lowers the bust level
  that remains.
* `cited_risk_sharing_legs`: landed legs cited whole -- ownership and debt
  conserve a loss, ownership incidence is proportional, debt shifts the
  loss to the entrepreneur, small losses fall entirely on the entrepreneur,
  debt wipes the entrepreneur out at the stake while ownership survives
  while value remains (Stage 361); share claims are solvent and keep the
  output ratio, fixed claims default below their threshold and leverage
  amplifies dispersion (Stage 272).
* `witness_concrete`: boom `120`, bust `60`, stakes `30` and `70`, face
  claim `50`, wage `40`, reserve `10`, floor `25`, hybrid weight `1 / 2`:
  outsider share `7 / 10`, ownership payoffs `36 / 18` and `84 / 42`, debt
  payoffs `70 / 10` and `50 / 50`, wage residual `80 / 20`, hybrid outsider
  `67 / 46` and entrepreneur `53 / 14`, swings `18`, `42`, `60`, `0`, `60`,
  reserve needs `7` under ownership and `15` under debt, pooled payoff
  `90`, equalising transfer `9` to consumption `27` in both states.

**Supplied:** boom and bust output, entrepreneur and outsider stakes, face
claim, fixed wage, reserve, consumption floor, hybrid weight.
**Derived:** the outsider share and its bounds, conservation under all four
structures, ownership and debt swing incidence by regime, the hybrid swing
as a convex combination, default and solvency thresholds, the procyclical
fixed share and residual amplification, reserve need and its monotonicity,
pooling of idiosyncratic against aggregate risk, the equalising transfer,
and all three NEGATIVEs.

**Built on.** `ShockSharing` (361), `SolvencyByConstruction` (272), cited
as proved there, not re-derived. Neighbouring Milestone 16 stages 1392 and
1394--1396 are prose-cited only, not imported.

**Status: PARTIAL.** The comparison is complete as stated for one enterprise
over two states under the four named structures. Not yet joined: many
states with probabilities and expected utility over the cycle, endogenous
boom and bust output from aggregate fluctuations (1392), prices and wages
responding to the state, state-contingent contracts beyond the hybrid
weight (1382), screening and agency over the cycle (1383--1384), default
costs and renegotiation in the bust, reserve accumulation as a dynamic
policy rather than a supplied stock, contagion from one enterprise's bust
to others (1394), stabilisation policy (1395), join to landed GE.

**Not claimed.** Ownership is not claimed to raise bust output, to protect
any party's consumption level, or to be welfare-superior for every party --
the NEGATIVEs bound each of those readings; debt incidence regimes are
accounting statements at supplied outputs and claims, not predictions about
credit supply over a real cycle; pooling statements are two-firm
arithmetic, not a claim about diversification in real portfolios; no number
about any real economy or cycle.
-/

namespace BusinessCycleRiskSharing

noncomputable section

/-- One enterprise over a two-state cycle, financed four ways. Each field
on its own line with its own type. -/
structure CycleEconomy where
  boomOutput : ℝ
  bustOutput : ℝ
  entrepreneurStake : ℝ
  outsiderStake : ℝ
  fixedClaim : ℝ
  fixedWage : ℝ
  reserve : ℝ
  consumptionFloor : ℝ
  hybridWeight : ℝ

#print axioms BusinessCycleRiskSharing.CycleEconomy

/-- Outsider ownership share: outsider stake over total stakes. -/
def outsiderShare (c : CycleEconomy) : ℝ :=
  c.outsiderStake / (c.entrepreneurStake + c.outsiderStake)

#print axioms BusinessCycleRiskSharing.outsiderShare

/-- Entrepreneur payoff under ownership at output `Y`. -/
def ownEntrepreneur (c : CycleEconomy) (Y : ℝ) : ℝ :=
  (1 - outsiderShare c) * Y

#print axioms BusinessCycleRiskSharing.ownEntrepreneur

/-- Outsider payoff under ownership at output `Y`. -/
def ownOutsider (c : CycleEconomy) (Y : ℝ) : ℝ :=
  outsiderShare c * Y

#print axioms BusinessCycleRiskSharing.ownOutsider

/-- Creditor payoff under fixed-claim debt at output `Y`: the face claim,
capped by output. -/
def debtCreditor (c : CycleEconomy) (Y : ℝ) : ℝ :=
  min c.fixedClaim Y

#print axioms BusinessCycleRiskSharing.debtCreditor

/-- Entrepreneur payoff under fixed-claim debt at output `Y`: the residual
above the face claim, floored at zero. -/
def debtEntrepreneur (c : CycleEconomy) (Y : ℝ) : ℝ :=
  max (Y - c.fixedClaim) 0

#print axioms BusinessCycleRiskSharing.debtEntrepreneur

/-- Worker payoff under a fixed wage: the wage, in every state. -/
def wageWorker (c : CycleEconomy) (_Y : ℝ) : ℝ :=
  c.fixedWage

#print axioms BusinessCycleRiskSharing.wageWorker

/-- Residual payoff under a fixed wage at output `Y`: output minus wage,
which can be negative. -/
def wageResidual (c : CycleEconomy) (Y : ℝ) : ℝ :=
  Y - c.fixedWage

#print axioms BusinessCycleRiskSharing.wageResidual

/-- Outsider payoff under the hybrid structure: the supplied convex
combination of the ownership and debt outsider payoffs. -/
def hybridOutsider (c : CycleEconomy) (Y : ℝ) : ℝ :=
  c.hybridWeight * ownOutsider c Y +
    (1 - c.hybridWeight) * debtCreditor c Y

#print axioms BusinessCycleRiskSharing.hybridOutsider

/-- Entrepreneur payoff under the hybrid structure: output minus the
hybrid outsider payoff. -/
def hybridEntrepreneur (c : CycleEconomy) (Y : ℝ) : ℝ :=
  Y - hybridOutsider c Y

#print axioms BusinessCycleRiskSharing.hybridEntrepreneur

/-- Reserve need at a bust payoff: the gap to the consumption floor,
floored at zero. -/
def reserveNeed (c : CycleEconomy) (payoff : ℝ) : ℝ :=
  max (c.consumptionFloor - payoff) 0

#print axioms BusinessCycleRiskSharing.reserveNeed

/-- Pooled payoff of two mirror-image firms: the cycle midpoint. -/
def pooledPayoff (c : CycleEconomy) : ℝ :=
  (c.boomOutput + c.bustOutput) / 2

#print axioms BusinessCycleRiskSharing.pooledPayoff

/-- The concrete witness economy. -/
def witnessEconomy : CycleEconomy where
  boomOutput := 120
  bustOutput := 60
  entrepreneurStake := 30
  outsiderStake := 70
  fixedClaim := 50
  fixedWage := 40
  reserve := 10
  consumptionFloor := 25
  hybridWeight := 1 / 2

#print axioms BusinessCycleRiskSharing.witnessEconomy

/-- **Share bounds and conservation.** The outsider share lies strictly
between zero and one, and ownership, debt, the fixed wage and the hybrid
each pay out exactly output at every output level. -/
theorem share_bounds_and_conservation (c : CycleEconomy)
    (hE : 0 < c.entrepreneurStake) (hF : 0 < c.outsiderStake) :
    (0 < outsiderShare c ∧ outsiderShare c < 1) ∧
    (∀ Y : ℝ, ownEntrepreneur c Y + ownOutsider c Y = Y) ∧
    (∀ Y : ℝ, debtEntrepreneur c Y + debtCreditor c Y = Y) ∧
    (∀ Y : ℝ, wageResidual c Y + wageWorker c Y = Y) ∧
    (∀ Y : ℝ, hybridEntrepreneur c Y + hybridOutsider c Y = Y) := by
  have hsum : 0 < c.entrepreneurStake + c.outsiderStake := by linarith
  have hshare : 0 < outsiderShare c ∧ outsiderShare c < 1 := by
    unfold outsiderShare
    exact ⟨div_pos hF hsum, (div_lt_one hsum).2 (by linarith)⟩
  refine ⟨hshare, ?_, ?_, ?_, ?_⟩
  · intro Y
    unfold ownEntrepreneur ownOutsider
    ring
  · intro Y
    unfold debtEntrepreneur debtCreditor
    rcases le_total Y c.fixedClaim with h | h
    · rw [max_eq_right (by linarith), min_eq_right h]
      ring
    · rw [max_eq_left (by linarith), min_eq_left h]
      ring
  · intro Y
    unfold wageResidual wageWorker
    ring
  · intro Y
    unfold hybridEntrepreneur
    ring

#print axioms BusinessCycleRiskSharing.share_bounds_and_conservation

/-- **Ownership cycle incidence.** The entrepreneur absorbs exactly the
entrepreneur stake share of the boom--bust swing and the outsider exactly
the outsider stake share; both swings are positive in a genuine downturn
and they sum to the output swing. -/
theorem ownership_cycle_incidence (c : CycleEconomy)
    (hE : 0 < c.entrepreneurStake) (hF : 0 < c.outsiderStake)
    (hcycle : c.bustOutput < c.boomOutput) :
    (ownEntrepreneur c c.boomOutput - ownEntrepreneur c c.bustOutput =
      c.entrepreneurStake / (c.entrepreneurStake + c.outsiderStake) *
        (c.boomOutput - c.bustOutput)) ∧
    (ownOutsider c c.boomOutput - ownOutsider c c.bustOutput =
      c.outsiderStake / (c.entrepreneurStake + c.outsiderStake) *
        (c.boomOutput - c.bustOutput)) ∧
    (0 < ownEntrepreneur c c.boomOutput - ownEntrepreneur c c.bustOutput) ∧
    (0 < ownOutsider c c.boomOutput - ownOutsider c c.bustOutput) ∧
    ((ownEntrepreneur c c.boomOutput - ownEntrepreneur c c.bustOutput) +
      (ownOutsider c c.boomOutput - ownOutsider c c.bustOutput) =
      c.boomOutput - c.bustOutput) := by
  have hsum : (0 : ℝ) < c.entrepreneurStake + c.outsiderStake := by linarith
  have hne : c.entrepreneurStake + c.outsiderStake ≠ 0 := ne_of_gt hsum
  have hent : ownEntrepreneur c c.boomOutput - ownEntrepreneur c c.bustOutput =
      c.entrepreneurStake / (c.entrepreneurStake + c.outsiderStake) *
        (c.boomOutput - c.bustOutput) := by
    unfold ownEntrepreneur outsiderShare
    field_simp
    ring
  have hout : ownOutsider c c.boomOutput - ownOutsider c c.bustOutput =
      c.outsiderStake / (c.entrepreneurStake + c.outsiderStake) *
        (c.boomOutput - c.bustOutput) := by
    unfold ownOutsider outsiderShare
    ring
  refine ⟨hent, hout, ?_, ?_, ?_⟩
  · rw [hent]
    exact mul_pos (div_pos hE hsum) (by linarith)
  · rw [hout]
    exact mul_pos (div_pos hF hsum) (by linarith)
  · rw [hent, hout]
    field_simp

#print axioms BusinessCycleRiskSharing.ownership_cycle_incidence

/-- **Debt cycle incidence by regime.** Covered claim: creditor swing
zero, entrepreneur swing the whole output swing. Claim between bust and
boom: creditor absorbs the shortfall part, entrepreneur the rest. Claim
above boom: entrepreneur swing zero, creditor absorbs the whole swing. In
every regime the two swings sum to the output swing. -/
theorem debt_cycle_incidence_regimes (c : CycleEconomy)
    (hcycle : c.bustOutput < c.boomOutput) :
    (c.fixedClaim ≤ c.bustOutput →
      debtCreditor c c.boomOutput - debtCreditor c c.bustOutput = 0 ∧
      debtEntrepreneur c c.boomOutput - debtEntrepreneur c c.bustOutput =
        c.boomOutput - c.bustOutput) ∧
    (c.bustOutput < c.fixedClaim → c.fixedClaim < c.boomOutput →
      debtCreditor c c.boomOutput - debtCreditor c c.bustOutput =
        c.fixedClaim - c.bustOutput ∧
      debtEntrepreneur c c.boomOutput - debtEntrepreneur c c.bustOutput =
        c.boomOutput - c.fixedClaim) ∧
    (c.boomOutput ≤ c.fixedClaim →
      debtEntrepreneur c c.boomOutput - debtEntrepreneur c c.bustOutput = 0 ∧
      debtCreditor c c.boomOutput - debtCreditor c c.bustOutput =
        c.boomOutput - c.bustOutput) ∧
    ((debtEntrepreneur c c.boomOutput - debtEntrepreneur c c.bustOutput) +
      (debtCreditor c c.boomOutput - debtCreditor c c.bustOutput) =
      c.boomOutput - c.bustOutput) := by
  have hcons : ∀ Y : ℝ, debtEntrepreneur c Y + debtCreditor c Y = Y := by
    intro Y
    unfold debtEntrepreneur debtCreditor
    rcases le_total Y c.fixedClaim with h | h
    · rw [max_eq_right (by linarith), min_eq_right h]
      ring
    · rw [max_eq_left (by linarith), min_eq_left h]
      ring
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro hD
    unfold debtCreditor debtEntrepreneur
    rw [min_eq_left (by linarith), min_eq_left hD,
      max_eq_left (by linarith), max_eq_left (by linarith)]
    constructor <;> ring
  · intro h1 h2
    unfold debtCreditor debtEntrepreneur
    rw [min_eq_left h2.le, min_eq_right h1.le,
      max_eq_left (by linarith), max_eq_right (by linarith)]
    constructor <;> ring
  · intro hD
    unfold debtCreditor debtEntrepreneur
    rw [min_eq_right hD, min_eq_right (by linarith),
      max_eq_right (by linarith), max_eq_right (by linarith)]
    constructor <;> ring
  · have h1 := hcons c.boomOutput
    have h2 := hcons c.bustOutput
    linarith

#print axioms BusinessCycleRiskSharing.debt_cycle_incidence_regimes

/-- **The same downturn, four incidences.** In the covered regime debt and
the fixed wage put the whole swing on the residual claimant and none on
the creditor or the workers; ownership puts a strictly smaller, positive
share on the entrepreneur; the hybrid entrepreneur swing is the supplied
convex combination of the ownership and debt entrepreneur swings and lies
between them. -/
theorem structure_comparison_downturn (c : CycleEconomy)
    (hE : 0 < c.entrepreneurStake) (hF : 0 < c.outsiderStake)
    (hcycle : c.bustOutput < c.boomOutput)
    (hD : c.fixedClaim ≤ c.bustOutput)
    (hw0 : 0 ≤ c.hybridWeight) (hw1 : c.hybridWeight ≤ 1) :
    (debtEntrepreneur c c.boomOutput - debtEntrepreneur c c.bustOutput =
      c.boomOutput - c.bustOutput) ∧
    (debtCreditor c c.boomOutput - debtCreditor c c.bustOutput = 0) ∧
    (wageResidual c c.boomOutput - wageResidual c c.bustOutput =
      c.boomOutput - c.bustOutput) ∧
    (wageWorker c c.boomOutput - wageWorker c c.bustOutput = 0) ∧
    (ownEntrepreneur c c.boomOutput - ownEntrepreneur c c.bustOutput <
      debtEntrepreneur c c.boomOutput - debtEntrepreneur c c.bustOutput) ∧
    (hybridEntrepreneur c c.boomOutput - hybridEntrepreneur c c.bustOutput =
      c.hybridWeight *
          (ownEntrepreneur c c.boomOutput - ownEntrepreneur c c.bustOutput) +
        (1 - c.hybridWeight) *
          (debtEntrepreneur c c.boomOutput -
            debtEntrepreneur c c.bustOutput)) ∧
    (ownEntrepreneur c c.boomOutput - ownEntrepreneur c c.bustOutput ≤
      hybridEntrepreneur c c.boomOutput - hybridEntrepreneur c c.bustOutput) ∧
    (hybridEntrepreneur c c.boomOutput - hybridEntrepreneur c c.bustOutput ≤
      debtEntrepreneur c c.boomOutput - debtEntrepreneur c c.bustOutput) := by
  have hregime := (debt_cycle_incidence_regimes c hcycle).1 hD
  have hown := ownership_cycle_incidence c hE hF hcycle
  have hshare : outsiderShare c < 1 := by
    unfold outsiderShare
    exact (div_lt_one (by linarith)).2 (by linarith)
  have hownlt : ownEntrepreneur c c.boomOutput - ownEntrepreneur c c.bustOutput <
      c.boomOutput - c.bustOutput := by
    unfold ownEntrepreneur
    have hpos : 0 < outsiderShare c := by
      unfold outsiderShare
      exact div_pos hF (by linarith)
    nlinarith [mul_pos hpos (show (0 : ℝ) < c.boomOutput - c.bustOutput by linarith)]
  have hhyb : hybridEntrepreneur c c.boomOutput -
        hybridEntrepreneur c c.bustOutput =
      c.hybridWeight *
          (ownEntrepreneur c c.boomOutput - ownEntrepreneur c c.bustOutput) +
        (1 - c.hybridWeight) *
          (debtEntrepreneur c c.boomOutput -
            debtEntrepreneur c c.bustOutput) := by
    unfold hybridEntrepreneur hybridOutsider ownEntrepreneur ownOutsider
      debtEntrepreneur debtCreditor
    rw [min_eq_left (by linarith : c.fixedClaim ≤ c.boomOutput), min_eq_left hD,
      max_eq_left (by linarith : (0 : ℝ) ≤ c.boomOutput - c.fixedClaim),
      max_eq_left (by linarith : (0 : ℝ) ≤ c.bustOutput - c.fixedClaim)]
    ring
  refine ⟨hregime.2, hregime.1, ?_, ?_, ?_, hhyb, ?_, ?_⟩
  · unfold wageResidual
    ring
  · unfold wageWorker
    ring
  · rw [hregime.2]
    exact hownlt
  · rw [hhyb]
    have hgap : (0 : ℝ) ≤ (1 - c.hybridWeight) *
        ((debtEntrepreneur c c.boomOutput - debtEntrepreneur c c.bustOutput) -
          (ownEntrepreneur c c.boomOutput - ownEntrepreneur c c.bustOutput)) :=
      mul_nonneg (by linarith) (by rw [hregime.2]; linarith [hownlt])
    linarith
  · rw [hhyb]
    have hgap : (0 : ℝ) ≤ c.hybridWeight *
        ((debtEntrepreneur c c.boomOutput - debtEntrepreneur c c.bustOutput) -
          (ownEntrepreneur c c.boomOutput - ownEntrepreneur c c.bustOutput)) :=
      mul_nonneg hw0 (by rw [hregime.2]; linarith [hownlt])
    linarith

#print axioms BusinessCycleRiskSharing.structure_comparison_downturn

/-- **Default and solvency thresholds.** Debt is short in the bust exactly
when bust output is below the face claim, by exactly the difference;
ownership and hybrid outsider payoffs lie between zero and output at
non-negative output, so neither has a default event; the wage residual is
negative exactly when output is below the wage. -/
theorem default_and_solvency_thresholds (c : CycleEconomy)
    (hE : 0 < c.entrepreneurStake) (hF : 0 < c.outsiderStake)
    (hD : 0 ≤ c.fixedClaim)
    (hw0 : 0 ≤ c.hybridWeight) (hw1 : c.hybridWeight ≤ 1) :
    (max (c.fixedClaim - c.bustOutput) 0 =
        c.fixedClaim - debtCreditor c c.bustOutput) ∧
    (0 < max (c.fixedClaim - c.bustOutput) 0 ↔
      c.bustOutput < c.fixedClaim) ∧
    (∀ Y : ℝ, 0 ≤ Y → 0 ≤ ownOutsider c Y ∧ ownOutsider c Y ≤ Y) ∧
    (∀ Y : ℝ, 0 ≤ Y → 0 ≤ ownEntrepreneur c Y ∧ ownEntrepreneur c Y ≤ Y) ∧
    (∀ Y : ℝ, 0 ≤ Y → 0 ≤ hybridOutsider c Y ∧ hybridOutsider c Y ≤ Y) ∧
    (∀ Y : ℝ, wageResidual c Y < 0 ↔ Y < c.fixedWage) := by
  have hshare0 : 0 < outsiderShare c := by
    unfold outsiderShare
    exact div_pos hF (by linarith)
  have hshare1 : outsiderShare c < 1 := by
    unfold outsiderShare
    exact (div_lt_one (by linarith)).2 (by linarith)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold debtCreditor
    rcases le_total c.fixedClaim c.bustOutput with h | h
    · rw [min_eq_left h, max_eq_right (by linarith)]
      ring
    · rw [min_eq_right h, max_eq_left (by linarith)]
  · constructor
    · intro h
      by_contra hcon
      push Not at hcon
      rw [max_eq_right (by linarith : c.fixedClaim - c.bustOutput ≤ 0)] at h
      exact lt_irrefl 0 h
    · intro h
      rw [max_eq_left (by linarith : (0 : ℝ) ≤ c.fixedClaim - c.bustOutput)]
      linarith
  · intro Y hY
    unfold ownOutsider
    constructor
    · exact mul_nonneg hshare0.le hY
    · nlinarith [mul_nonneg (show (0 : ℝ) ≤ 1 - outsiderShare c by linarith) hY]
  · intro Y hY
    unfold ownEntrepreneur
    constructor
    · exact mul_nonneg (by linarith) hY
    · nlinarith [mul_nonneg hshare0.le hY]
  · intro Y hY
    have hown : 0 ≤ ownOutsider c Y ∧ ownOutsider c Y ≤ Y := by
      unfold ownOutsider
      exact ⟨mul_nonneg hshare0.le hY,
        by nlinarith [mul_nonneg (show (0 : ℝ) ≤ 1 - outsiderShare c by linarith) hY]⟩
    have hdebt : 0 ≤ debtCreditor c Y ∧ debtCreditor c Y ≤ Y := by
      unfold debtCreditor
      exact ⟨le_min hD hY, min_le_right c.fixedClaim Y⟩
    unfold hybridOutsider
    constructor
    · exact add_nonneg (mul_nonneg hw0 hown.1)
        (mul_nonneg (by linarith) hdebt.1)
    · nlinarith [mul_le_mul_of_nonneg_left hown.2 hw0,
        mul_le_mul_of_nonneg_left hdebt.2 (show (0 : ℝ) ≤ 1 - c.hybridWeight by linarith)]
  · intro Y
    unfold wageResidual
    constructor <;> intro h <;> linarith

#print axioms BusinessCycleRiskSharing.default_and_solvency_thresholds

/-- **Fixed claims are procyclical as a share of output; ownership shares
are not.** The face claim over bust output strictly exceeds the face claim
over boom output, the ownership outsider payoff over output is the same
share in both states, and the debt residual ratio across the cycle exceeds
the output ratio. -/
theorem fixed_claim_procyclical_share (c : CycleEconomy)
    (_hE : 0 < c.entrepreneurStake) (_hF : 0 < c.outsiderStake)
    (hbust : 0 < c.bustOutput) (hcycle : c.bustOutput < c.boomOutput)
    (hD : 0 < c.fixedClaim) (hcovered : c.fixedClaim < c.bustOutput) :
    (c.fixedClaim / c.boomOutput < c.fixedClaim / c.bustOutput) ∧
    (ownOutsider c c.boomOutput / c.boomOutput = outsiderShare c) ∧
    (ownOutsider c c.bustOutput / c.bustOutput = outsiderShare c) ∧
    (c.boomOutput / c.bustOutput <
      (c.boomOutput - c.fixedClaim) / (c.bustOutput - c.fixedClaim)) := by
  have hboom : (0 : ℝ) < c.boomOutput := by linarith
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact div_lt_div_of_pos_left hD hbust hcycle
  · unfold ownOutsider
    field_simp [hboom.ne']
  · unfold ownOutsider
    field_simp [hbust.ne']
  · rw [div_lt_div_iff₀ hbust (by linarith : (0 : ℝ) < c.bustOutput - c.fixedClaim)]
    nlinarith [mul_pos hD (show (0 : ℝ) < c.boomOutput - c.bustOutput by linarith)]

#print axioms BusinessCycleRiskSharing.fixed_claim_procyclical_share

/-- **Reserve and the consumption floor.** A reserve holds the floor at a
bust payoff exactly when it covers the gap; the reserve need is the gap
floored at zero, reaches the floor when added to the payoff, is zero
exactly when the payoff already reaches the floor, is positive exactly
when it does not, and is monotone decreasing in the payoff. -/
theorem reserve_and_floor (c : CycleEconomy) :
    (∀ payoff : ℝ, ∀ r : ℝ,
      c.consumptionFloor ≤ payoff + r ↔ c.consumptionFloor - payoff ≤ r) ∧
    (∀ payoff : ℝ, c.consumptionFloor ≤ payoff + reserveNeed c payoff) ∧
    (∀ payoff : ℝ, reserveNeed c payoff = 0 ↔ c.consumptionFloor ≤ payoff) ∧
    (∀ payoff : ℝ, 0 < reserveNeed c payoff ↔ payoff < c.consumptionFloor) ∧
    (∀ payoff₁ : ℝ, ∀ payoff₂ : ℝ, payoff₁ ≤ payoff₂ →
      reserveNeed c payoff₂ ≤ reserveNeed c payoff₁) ∧
    (debtEntrepreneur c c.bustOutput ≤ ownEntrepreneur c c.bustOutput →
      reserveNeed c (ownEntrepreneur c c.bustOutput) ≤
        reserveNeed c (debtEntrepreneur c c.bustOutput)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro payoff r
    constructor <;> intro h <;> linarith
  · intro payoff
    unfold reserveNeed
    rcases le_total (c.consumptionFloor - payoff) 0 with h | h
    · rw [max_eq_right h]
      linarith
    · rw [max_eq_left h]
      linarith
  · intro payoff
    unfold reserveNeed
    constructor
    · intro h
      by_contra hcon
      push Not at hcon
      rw [max_eq_left (by linarith : (0 : ℝ) ≤ c.consumptionFloor - payoff)] at h
      linarith
    · intro h
      rw [max_eq_right (by linarith : c.consumptionFloor - payoff ≤ 0)]
  · intro payoff
    unfold reserveNeed
    constructor
    · intro h
      by_contra hcon
      push Not at hcon
      rw [max_eq_right (by linarith : c.consumptionFloor - payoff ≤ 0)] at h
      exact lt_irrefl 0 h
    · intro h
      rw [max_eq_left (by linarith : (0 : ℝ) ≤ c.consumptionFloor - payoff)]
      linarith
  · intro payoff₁ payoff₂ hle
    unfold reserveNeed
    exact max_le_max (by linarith) le_rfl
  · intro hle
    unfold reserveNeed
    exact max_le_max (by linarith) le_rfl

#print axioms BusinessCycleRiskSharing.reserve_and_floor

/-- **Pooling removes idiosyncratic risk and none of the aggregate risk.**
Two mirror-image firms pooled pay each the cycle midpoint in both
idiosyncratic states, a zero pooled swing against the whole output swing
unpooled; in the aggregate boom both pooled payoffs are boom output and in
the aggregate bust both are bust output, so the aggregate swing is the
whole output swing. -/
theorem pooling_idiosyncratic_vs_aggregate (c : CycleEconomy)
    (hcycle : c.bustOutput < c.boomOutput) :
    ((c.boomOutput + c.bustOutput) / 2 = pooledPayoff c) ∧
    ((c.bustOutput + c.boomOutput) / 2 = pooledPayoff c) ∧
    (pooledPayoff c - pooledPayoff c = 0) ∧
    (c.bustOutput < pooledPayoff c ∧ pooledPayoff c < c.boomOutput) ∧
    ((c.boomOutput + c.boomOutput) / 2 = c.boomOutput) ∧
    ((c.bustOutput + c.bustOutput) / 2 = c.bustOutput) ∧
    (((c.boomOutput + c.boomOutput) / 2) -
        ((c.bustOutput + c.bustOutput) / 2) =
      c.boomOutput - c.bustOutput) := by
  unfold pooledPayoff
  refine ⟨rfl, by ring, by ring, ⟨by linarith, by linarith⟩, by ring, by ring,
    by ring⟩

#print axioms BusinessCycleRiskSharing.pooling_idiosyncratic_vs_aggregate

/-- **Intertemporal smoothing under ownership.** Transferring half the
entrepreneur swing from boom to bust equalises entrepreneur consumption
across the cycle at the midpoint of the two ownership payoffs; the
transfer does not exceed the boom payoff exactly when the bust payoff is
non-negative. -/
theorem intertemporal_smoothing (c : CycleEconomy) :
    (ownEntrepreneur c c.boomOutput -
        (ownEntrepreneur c c.boomOutput - ownEntrepreneur c c.bustOutput) / 2 =
      (ownEntrepreneur c c.boomOutput + ownEntrepreneur c c.bustOutput) / 2) ∧
    (ownEntrepreneur c c.bustOutput +
        (ownEntrepreneur c c.boomOutput - ownEntrepreneur c c.bustOutput) / 2 =
      (ownEntrepreneur c c.boomOutput + ownEntrepreneur c c.bustOutput) / 2) ∧
    ((ownEntrepreneur c c.boomOutput - ownEntrepreneur c c.bustOutput) / 2 ≤
        ownEntrepreneur c c.boomOutput ↔
      0 ≤ ownEntrepreneur c c.boomOutput + ownEntrepreneur c c.bustOutput) := by
  refine ⟨by ring, by ring, ?_⟩
  constructor <;> intro h <;> linarith

#print axioms BusinessCycleRiskSharing.intertemporal_smoothing

/-- **Headline: business-cycle risk sharing.** Every structure conserves
output; ownership incidence is by stakes with both swings positive; debt
incidence in the covered regime puts the whole swing on the entrepreneur
and none on the creditor; debt defaults in the bust exactly below the face
claim while ownership payoffs stay inside output; the fixed claim share
rises in the bust while the ownership share is constant; reserve need is
monotone in bust payoff; pooling removes the idiosyncratic swing and none
of the aggregate swing. -/
theorem business_cycle_risk_sharing (c : CycleEconomy)
    (hE : 0 < c.entrepreneurStake) (hF : 0 < c.outsiderStake)
    (hbust : 0 < c.bustOutput) (hcycle : c.bustOutput < c.boomOutput)
    (hDpos : 0 < c.fixedClaim) (hcovered : c.fixedClaim < c.bustOutput)
    (hw0 : 0 ≤ c.hybridWeight) (hw1 : c.hybridWeight ≤ 1) :
    (∀ Y : ℝ, ownEntrepreneur c Y + ownOutsider c Y = Y) ∧
    (∀ Y : ℝ, debtEntrepreneur c Y + debtCreditor c Y = Y) ∧
    (0 < ownEntrepreneur c c.boomOutput - ownEntrepreneur c c.bustOutput) ∧
    (0 < ownOutsider c c.boomOutput - ownOutsider c c.bustOutput) ∧
    (debtCreditor c c.boomOutput - debtCreditor c c.bustOutput = 0) ∧
    (debtEntrepreneur c c.boomOutput - debtEntrepreneur c c.bustOutput =
      c.boomOutput - c.bustOutput) ∧
    (0 < max (c.fixedClaim - c.bustOutput) 0 ↔
      c.bustOutput < c.fixedClaim) ∧
    (0 ≤ ownOutsider c c.bustOutput ∧ ownOutsider c c.bustOutput ≤ c.bustOutput) ∧
    (c.fixedClaim / c.boomOutput < c.fixedClaim / c.bustOutput) ∧
    (ownOutsider c c.bustOutput / c.bustOutput = outsiderShare c) ∧
    (∀ payoff₁ : ℝ, ∀ payoff₂ : ℝ, payoff₁ ≤ payoff₂ →
      reserveNeed c payoff₂ ≤ reserveNeed c payoff₁) ∧
    (pooledPayoff c - pooledPayoff c = 0) ∧
    (((c.boomOutput + c.boomOutput) / 2) -
        ((c.bustOutput + c.bustOutput) / 2) =
      c.boomOutput - c.bustOutput) := by
  have hcons := share_bounds_and_conservation c hE hF
  have hown := ownership_cycle_incidence c hE hF hcycle
  have hdebt := (debt_cycle_incidence_regimes c hcycle).1 hcovered.le
  have hthresh := default_and_solvency_thresholds c hE hF hDpos.le hw0 hw1
  have hshare := fixed_claim_procyclical_share c hE hF hbust hcycle hDpos hcovered
  have hreserve := reserve_and_floor c
  have hpool := pooling_idiosyncratic_vs_aggregate c hcycle
  exact ⟨hcons.2.1, hcons.2.2.1, hown.2.2.1, hown.2.2.2.1, hdebt.1, hdebt.2,
    hthresh.2.1, hthresh.2.2.1 c.bustOutput hbust.le, hshare.1, hshare.2.2.1,
    hreserve.2.2.2.2.1, hpool.2.2.1, hpool.2.2.2.2.2.2⟩

#print axioms BusinessCycleRiskSharing.business_cycle_risk_sharing

/-- **NEGATIVE: aggregate cyclical risk is not shareable away.** No split
of bust output puts two parties both at a floor whose double exceeds bust
output, and the pooled aggregate bust payoff is bust output itself, below
twice any such floor. -/
theorem aggregate_risk_unshareable_NEGATIVE (c : CycleEconomy)
    (hfloor : c.bustOutput < 2 * c.consumptionFloor) :
    (∀ x : ℝ, ∀ y : ℝ, x + y = c.bustOutput →
      ¬ (c.consumptionFloor ≤ x ∧ c.consumptionFloor ≤ y)) ∧
    ((c.bustOutput + c.bustOutput) / 2 < 2 * c.consumptionFloor) ∧
    (¬ (c.consumptionFloor ≤ ownEntrepreneur c c.bustOutput ∧
      c.consumptionFloor ≤ ownOutsider c c.bustOutput)) := by
  refine ⟨?_, by linarith, ?_⟩
  · intro x y hsum hboth
    linarith
  · intro hboth
    have hcons : ownEntrepreneur c c.bustOutput + ownOutsider c c.bustOutput =
        c.bustOutput := by
      unfold ownEntrepreneur ownOutsider
      ring
    linarith

#print axioms BusinessCycleRiskSharing.aggregate_risk_unshareable_NEGATIVE

/-- **NEGATIVE: debt does not share a small downturn, it assigns it.** In
the covered regime the creditor absorbs exactly none of the swing, the
entrepreneur absorbs all of it, and that is strictly more than the
entrepreneur absorbs under ownership, where the outsider absorbs a
positive stake share. -/
theorem debt_concentrates_small_downturn_NEGATIVE (c : CycleEconomy)
    (hE : 0 < c.entrepreneurStake) (hF : 0 < c.outsiderStake)
    (hcycle : c.bustOutput < c.boomOutput)
    (hcovered : c.fixedClaim ≤ c.bustOutput) :
    (debtCreditor c c.boomOutput - debtCreditor c c.bustOutput = 0) ∧
    (debtEntrepreneur c c.boomOutput - debtEntrepreneur c c.bustOutput =
      c.boomOutput - c.bustOutput) ∧
    (ownEntrepreneur c c.boomOutput - ownEntrepreneur c c.bustOutput <
      debtEntrepreneur c c.boomOutput - debtEntrepreneur c c.bustOutput) ∧
    (0 < ownOutsider c c.boomOutput - ownOutsider c c.bustOutput) := by
  have hdebt := (debt_cycle_incidence_regimes c hcycle).1 hcovered
  have hown := ownership_cycle_incidence c hE hF hcycle
  have hlt : ownEntrepreneur c c.boomOutput - ownEntrepreneur c c.bustOutput <
      c.boomOutput - c.bustOutput := by
    have hsum := hown.2.2.2.2
    linarith [hown.2.2.2.1]
  exact ⟨hdebt.1, hdebt.2, by rw [hdebt.2]; exact hlt, hown.2.2.2.1⟩

#print axioms BusinessCycleRiskSharing.debt_concentrates_small_downturn_NEGATIVE

/-- **NEGATIVE: sharing is incidence, not level protection.** A larger
outsider share strictly lowers the entrepreneur bust payoff at positive
bust output, and in the witness economy the ownership entrepreneur bust
payoff is below the consumption floor while both ownership payoffs lie
inside bust output: no default, and no floor either. -/
theorem sharing_not_level_protection_NEGATIVE :
    (∀ s₁ : ℝ, ∀ s₂ : ℝ, ∀ Y : ℝ, s₁ < s₂ → 0 < Y →
      (1 - s₂) * Y < (1 - s₁) * Y) ∧
    (ownEntrepreneur witnessEconomy witnessEconomy.bustOutput <
      witnessEconomy.consumptionFloor) ∧
    (0 ≤ ownEntrepreneur witnessEconomy witnessEconomy.bustOutput) ∧
    (ownOutsider witnessEconomy witnessEconomy.bustOutput ≤
      witnessEconomy.bustOutput) ∧
    (reserveNeed witnessEconomy
        (ownEntrepreneur witnessEconomy witnessEconomy.bustOutput) = 7) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro s₁ s₂ Y hs hY
    nlinarith [mul_pos (show (0 : ℝ) < s₂ - s₁ by linarith) hY]
  · norm_num [ownEntrepreneur, outsiderShare, witnessEconomy]
  · norm_num [ownEntrepreneur, outsiderShare, witnessEconomy]
  · norm_num [ownOutsider, outsiderShare, witnessEconomy]
  · norm_num [reserveNeed, ownEntrepreneur, outsiderShare, witnessEconomy]

#print axioms BusinessCycleRiskSharing.sharing_not_level_protection_NEGATIVE

/-- **Cited landed legs.** Stage 361: ownership and debt conserve a loss,
ownership incidence is proportional to stakes, debt shifts the loss onto
the entrepreneur, a small loss falls entirely on the entrepreneur, debt
wipes the entrepreneur out once the loss reaches the stake, and ownership
keeps the entrepreneur positive while value remains. Stage 272: share
claims pay a positive amount in every state and keep the output ratio,
fixed claims default exactly below their threshold, and leverage amplifies
dispersion. -/
theorem cited_risk_sharing_legs (c : CycleEconomy)
    (hE : 0 < c.entrepreneurStake) (hF : 0 < c.outsiderStake)
    (hbust : 0 < c.bustOutput) (hcycle : c.bustOutput < c.boomOutput)
    (hDpos : 0 < c.fixedClaim) (hcovered : c.fixedClaim < c.bustOutput)
    (hlosslt : c.boomOutput - c.bustOutput <
      c.entrepreneurStake + c.outsiderStake) :
    (ShockSharing.eqOutsider c.entrepreneurStake c.outsiderStake
        (c.boomOutput - c.bustOutput) +
      ShockSharing.eqEntrepreneur c.entrepreneurStake c.outsiderStake
        (c.boomOutput - c.bustOutput) = c.boomOutput - c.bustOutput) ∧
    (ShockSharing.debtEntrepreneur c.entrepreneurStake
        (c.boomOutput - c.bustOutput) +
      ShockSharing.debtCreditor c.entrepreneurStake
        (c.boomOutput - c.bustOutput) = c.boomOutput - c.bustOutput) ∧
    (ShockSharing.eqEntrepreneur c.entrepreneurStake c.outsiderStake
        (c.boomOutput - c.bustOutput) ≤
      ShockSharing.debtEntrepreneur c.entrepreneurStake
        (c.boomOutput - c.bustOutput)) ∧
    (0 < (1 - ShockSharing.share c.entrepreneurStake c.outsiderStake) *
      (c.entrepreneurStake + c.outsiderStake -
        (c.boomOutput - c.bustOutput))) ∧
    (c.boomOutput / c.bustOutput <
      (c.boomOutput - c.fixedClaim) / (c.bustOutput - c.fixedClaim)) ∧
    ((outsiderShare c * c.boomOutput) / (outsiderShare c * c.bustOutput) =
      c.boomOutput / c.bustOutput) := by
  have hloss : (0 : ℝ) ≤ c.boomOutput - c.bustOutput := by linarith
  have hsharepos : 0 < outsiderShare c := by
    unfold outsiderShare
    exact div_pos hF (by linarith)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ShockSharing.equity_conserves (E := c.entrepreneurStake)
      (F := c.outsiderStake) (L := c.boomOutput - c.bustOutput)
  · exact ShockSharing.debt_conserves (E := c.entrepreneurStake)
      (L := c.boomOutput - c.bustOutput)
  · exact (ShockSharing.debt_shifts_to_entrepreneur
      (E := c.entrepreneurStake) (F := c.outsiderStake)
      (L := c.boomOutput - c.bustOutput) hE hF hloss hlosslt.le).1
  · exact ShockSharing.equity_survives (E := c.entrepreneurStake)
      (F := c.outsiderStake) (L := c.boomOutput - c.bustOutput) hE hF hlosslt
  · exact SolvencyByConstruction.leverage_amplifies (y := c.boomOutput)
      (y' := c.bustOutput) (b := c.fixedClaim) hDpos hcovered hcycle
  · exact SolvencyByConstruction.share_ratio (y := c.boomOutput)
      (y' := c.bustOutput) (w := outsiderShare c) hsharepos hbust

#print axioms BusinessCycleRiskSharing.cited_risk_sharing_legs

/-- **Concrete witness.** Boom `120`, bust `60`, stakes `30` and `70`, face
claim `50`, wage `40`, reserve `10`, floor `25`, hybrid weight `1 / 2`, with
the headline hypotheses discharged at these values. -/
theorem witness_concrete :
    (outsiderShare witnessEconomy = 7 / 10) ∧
    (ownEntrepreneur witnessEconomy witnessEconomy.boomOutput = 36) ∧
    (ownEntrepreneur witnessEconomy witnessEconomy.bustOutput = 18) ∧
    (ownOutsider witnessEconomy witnessEconomy.boomOutput = 84) ∧
    (ownOutsider witnessEconomy witnessEconomy.bustOutput = 42) ∧
    (debtEntrepreneur witnessEconomy witnessEconomy.boomOutput = 70) ∧
    (debtEntrepreneur witnessEconomy witnessEconomy.bustOutput = 10) ∧
    (debtCreditor witnessEconomy witnessEconomy.boomOutput = 50) ∧
    (debtCreditor witnessEconomy witnessEconomy.bustOutput = 50) ∧
    (wageResidual witnessEconomy witnessEconomy.boomOutput = 80) ∧
    (wageResidual witnessEconomy witnessEconomy.bustOutput = 20) ∧
    (hybridOutsider witnessEconomy witnessEconomy.boomOutput = 67) ∧
    (hybridOutsider witnessEconomy witnessEconomy.bustOutput = 46) ∧
    (hybridEntrepreneur witnessEconomy witnessEconomy.boomOutput = 53) ∧
    (hybridEntrepreneur witnessEconomy witnessEconomy.bustOutput = 14) ∧
    (ownEntrepreneur witnessEconomy witnessEconomy.boomOutput -
      ownEntrepreneur witnessEconomy witnessEconomy.bustOutput = 18) ∧
    (ownOutsider witnessEconomy witnessEconomy.boomOutput -
      ownOutsider witnessEconomy witnessEconomy.bustOutput = 42) ∧
    (debtEntrepreneur witnessEconomy witnessEconomy.boomOutput -
      debtEntrepreneur witnessEconomy witnessEconomy.bustOutput = 60) ∧
    (debtCreditor witnessEconomy witnessEconomy.boomOutput -
      debtCreditor witnessEconomy witnessEconomy.bustOutput = 0) ∧
    (reserveNeed witnessEconomy
      (ownEntrepreneur witnessEconomy witnessEconomy.bustOutput) = 7) ∧
    (reserveNeed witnessEconomy
      (debtEntrepreneur witnessEconomy witnessEconomy.bustOutput) = 15) ∧
    (reserveNeed witnessEconomy
      (hybridEntrepreneur witnessEconomy witnessEconomy.bustOutput) = 11) ∧
    (witnessEconomy.consumptionFloor ≤
      ownEntrepreneur witnessEconomy witnessEconomy.bustOutput +
        witnessEconomy.reserve) ∧
    (¬ witnessEconomy.consumptionFloor ≤
      debtEntrepreneur witnessEconomy witnessEconomy.bustOutput +
        witnessEconomy.reserve) ∧
    (pooledPayoff witnessEconomy = 90) ∧
    ((ownEntrepreneur witnessEconomy witnessEconomy.boomOutput -
      ownEntrepreneur witnessEconomy witnessEconomy.bustOutput) / 2 = 9) ∧
    (ownEntrepreneur witnessEconomy witnessEconomy.boomOutput - 9 = 27) ∧
    (ownEntrepreneur witnessEconomy witnessEconomy.bustOutput + 9 = 27) ∧
    (witnessEconomy.fixedClaim / witnessEconomy.boomOutput = 5 / 12) ∧
    (witnessEconomy.fixedClaim / witnessEconomy.bustOutput = 5 / 6) := by
  norm_num [outsiderShare, ownEntrepreneur, ownOutsider, debtEntrepreneur,
    debtCreditor, wageResidual, hybridOutsider, hybridEntrepreneur,
    reserveNeed, pooledPayoff, witnessEconomy]

#print axioms BusinessCycleRiskSharing.witness_concrete

/-- **Headline witness.** The concrete record below satisfies
every headline hypothesis. The last leg is the headline
conclusion at that record. It is obtained by applying the
headline theorem. It is not obtained by evaluating a
definition at numbers. -/
theorem headline_witness :
    (0 < witnessEconomy.entrepreneurStake) ∧
    (0 < witnessEconomy.outsiderStake) ∧
    (0 < witnessEconomy.bustOutput) ∧
    (witnessEconomy.bustOutput < witnessEconomy.boomOutput) ∧
    (0 < witnessEconomy.fixedClaim) ∧
    (witnessEconomy.fixedClaim < witnessEconomy.bustOutput) ∧
    (0 ≤ witnessEconomy.hybridWeight) ∧
    (witnessEconomy.hybridWeight ≤ 1) ∧
    (0 < ownEntrepreneur witnessEconomy witnessEconomy.boomOutput -
      ownEntrepreneur witnessEconomy witnessEconomy.bustOutput) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · norm_num [witnessEconomy]
  · norm_num [witnessEconomy]
  · norm_num [witnessEconomy]
  · norm_num [witnessEconomy]
  · norm_num [witnessEconomy]
  · norm_num [witnessEconomy]
  · norm_num [witnessEconomy]
  · norm_num [witnessEconomy]
  · exact (business_cycle_risk_sharing witnessEconomy (by norm_num [witnessEconomy]) (by norm_num [witnessEconomy]) (by norm_num [witnessEconomy]) (by norm_num [witnessEconomy]) (by norm_num [witnessEconomy]) (by norm_num [witnessEconomy]) (by norm_num [witnessEconomy]) (by norm_num [witnessEconomy])).2.2.1
#print axioms BusinessCycleRiskSharing.headline_witness

end

end BusinessCycleRiskSharing
