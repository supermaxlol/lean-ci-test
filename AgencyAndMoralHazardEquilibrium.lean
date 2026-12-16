/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import MoralHazard
import MoralHazardLL
import EffortContract
import ArbiterIncentives

/-!
# Agency and moral hazard equilibrium (Stage 1384)

Roadmap 1367--1416, Milestone 14 (1382--1386), Stage 1384: strategic behaviour, incentive
compatibility and hidden actions and information asymmetry inside ownership-based finance. The
landed base already prices the dilution of effort incentives under profit sharing
(`MoralHazard.ps_ic_iff`, `MoralHazard.ps_gap_strict`), bounds pledgeable income under limited
liability (`MoralHazardLL.pledgeable_bound`, `MoralHazardLL.tt_min_rent`), solves the manager's
continuous effort choice under a share contract (`EffortContract.effort_optimal`,
`EffortContract.first_best_gap`), and prices audit deterrence against a posted stake
(`ArbiterIncentives.honest_iff`, `ArbiterIncentives.minAudit_deters`). No landed stage states
the principal--agent problem itself as one object: hidden effort, an incentive compatibility
constraint, a participation constraint, limited liability, a share / bonus / wage contract,
monitoring, the agency cost against first best, and equilibrium existence in the restricted
contract class, side by side. This stage builds that object on a two-output project and proves
where each constraint binds.

An `AgencyProblem` has low and high outputs, the success probabilities under high and low
(hidden) effort, the effort cost, the agent's outside option, a fixed wage, an ownership share
for the agent, a success bonus, an audit probability, an audit penalty for detected shirking,
and a unit audit cost. The principal observes output, never effort. The agent is paid wage plus
share of output plus bonus on success; shirking is detected with the audit probability and then
forfeits the penalty. Every payoff below is a function of these fields, so the information
asymmetry is in the formulas, not asserted around them.

**Results.**

* `expected_output_and_gain`: expected output under either effort, and the output gain from
  effort is exactly the probability shift times the output spread, positive when effort shifts
  probability towards the high output.
* `ic_characterisation`: incentive compatibility holds exactly when the effort cost is covered
  by three incentive terms -- share times output gain, probability shift times bonus, audit
  probability times penalty -- and exactly when the agent's share reaches the derived threshold
  share. The wage cancels: it buys participation, never effort.
* `pc_and_rent`: participation holds exactly when the information rent is non-negative, with the
  rent written out; raising the wage raises rent one for one and leaves the incentive gain
  unchanged.
* `budget_balance_and_surplus`: principal profit plus agent utility equals expected high-effort
  output minus effort cost minus monitoring cost, i.e. first-best surplus minus monitoring;
  transfers cancel, only real costs remain.
* `threshold_comparative_statics`: the threshold share rises with effort cost and falls with the
  bonus, the audit probability, the penalty and the output gain. Monitoring and bonus substitute
  for ownership share.
* `optimal_share_restricted`: in the restricted class (wage, bonus and audit fixed), every share
  at or above the threshold is incentive compatible, every share below it is not, and principal
  profit is highest at exactly the threshold share. The optimal share is the least share that
  buys effort.
* `monitoring_substitutes_share`: incentive compatibility holds exactly when the audit
  probability reaches the derived minimum, and exactly when the bonus reaches its derived
  minimum; each instrument has a least deterring level given the others.
* `ownership_share_incentive`: the share's incentive contribution rises with the share and with
  the output gain; at share one the agent internalises the whole output gain and the principal's
  output share is zero; at share zero the share contributes no incentive at all. Ownership is
  the incentive device, and it is paid for out of the principal's residual.
* `limited_liability_and_rent`: non-negative wage and share keep the agent's payoff non-negative
  in every state; in the bonus-only contract under limited liability the bonus must reach effort
  cost over the probability shift and the agent keeps a rent of at least effort cost times low
  success probability over the shift, strictly positive when both are positive.
* `equilibrium_existence_restricted`: when the threshold share is at most one, a contract in the
  restricted class exists -- share the threshold clipped at zero, wage the least non-negative
  wage meeting participation -- satisfying incentive compatibility, participation, limited
  liability, share bounds and budget balance, with principal profit equal to first best minus
  outside option minus rent minus monitoring.
* `agency_cost_gap`: the principal's agency cost against first best decomposes exactly as
  information rent plus monitoring cost, is non-negative under participation, and is strictly
  positive whenever rent or monitoring is; principal profit is then strictly below the
  first-best extraction bound.
* `agency_moral_hazard_equilibrium`: the headline package -- incentive characterisation,
  threshold, budget balance, agency-cost decomposition and restricted-class existence under the
  stated hypotheses.
* `fixed_wage_NEGATIVE` (NEGATIVE): a fixed wage alone, with no share, bonus or audit penalty,
  never induces costly hidden effort; the agent strictly prefers to shirk, by exactly the effort
  cost. Pay that does not move with output or detection cannot buy unobserved effort.
* `capped_share_NEGATIVE` (NEGATIVE): if the agent's share is capped strictly below the
  threshold share, no admissible share is incentive compatible, whatever the wage. A governance
  cap on managerial ownership below the threshold makes high effort unimplementable in this
  class.
* `budget_impossibility_NEGATIVE` (NEGATIVE): no contract in the class can simultaneously meet
  participation and deliver the principal a required profit above first-best surplus minus
  monitoring minus the outside option; incentive compatibility, if also imposed, cannot rescue
  it. First best net of monitoring is a hard budget ceiling, not a bargaining outcome.
* `cited_agency_legs`: landed legs cited whole -- `MoralHazard.ps_ic_iff` / `ps_gap_strict`,
  `MoralHazardLL.tt_ic_iff` / `tt_min_rent` / `pledgeable_bound`,
  `EffortContract.effort_optimal` / `manager_gets` / `owner_payoff_le` / `first_best_gap`,
  `ArbiterIncentives.honest_iff` / `minAudit_deters` / `stake_audit_tradeoff`.
* `witness_concrete`: outputs `20` and `120`, success probabilities `3 / 5` under effort and `1
  / 5` under shirking, effort cost `8`, outside option `4`, wage `6`, share `1 / 10`, bonus `5`,
  audit probability `1 / 10`, penalty `20`, unit audit cost `30`: expected outputs `80` and
  `40`, output gain `40`, incentive terms `4 + 2 + 2 = 8` exactly the effort cost, agent utility
  `9` under either effort, rent `5`, principal profit `60`, first best `72`, monitoring `3`,
  agency cost `8 = 5 + 3`, threshold share `1 / 10`, minimum bonus `5`, minimum audit
  probability `1 / 10` -- every constraint binds at once.

**Supplied:** the two outputs, the two success probabilities, effort cost, outside option, wage,
share, bonus, audit probability, penalty and unit audit cost; the restricted contract class
itself (linear share plus success bonus plus audit penalty); risk neutrality of both parties,
encoded in expected-payoff utilities.
**Derived:** expected outputs and the output gain, the incentive characterisation and threshold
share, the participation / rent arithmetic, budget balance, the comparative statics, optimality
of the threshold share in the restricted class, least bonus and least audit levels, the
limited-liability rent bound, restricted existence, the agency-cost decomposition, and all three
NEGATIVEs.

**Built on.** `MoralHazard` (`ps_ic_iff`, `ps_gap_strict`), `MoralHazardLL` (`tt_ic_iff`,
`tt_min_rent`, `pledgeable_bound`), `EffortContract` (`effort_optimal`, `manager_gets`,
`owner_payoff_le`, `first_best_gap`), `ArbiterIncentives` (`honest_iff`, `minAudit_deters`,
`stake_audit_tradeoff`), cited as proved there, not re-derived. Neighbouring Milestone 14 stages
are drafted in parallel, prose-cited only, not imported.

**Status: PARTIAL.** The binary-effort, two-output, risk-neutral problem is complete as stated:
one principal, one agent, one hidden action, the linear share / bonus / audit class. Not yet
joined: continuous effort inside this same object (landed separately in `EffortContract`), risk
aversion and insurance--incentive tradeoffs, many agents and team production, repeated
interaction and reputation, adverse selection before contracting, collusion between agent and
auditor, competition among principals for agents, join to landed GE.

**Not claimed.** The threshold share is optimal only inside the restricted class with wage,
bonus and audit held fixed; no contract form is claimed globally optimal, fair or preferable.
Existence is in the restricted class under the stated threshold hypothesis, not a market
equilibrium with competing principals. Audit is assumed to detect shirking at the stated
probability; nothing is claimed about audit accuracy in practice. No number about any real
economy, firm or contract.
-/

namespace AgencyAndMoralHazardEquilibrium

open scoped BigOperators

/-- A principal--agent problem with hidden effort. Each field on its own line with its own type. -/
structure AgencyProblem where
  lowOutput : ℝ
  highOutput : ℝ
  pHigh : ℝ
  pLow : ℝ
  effortCost : ℝ
  outsideOption : ℝ
  fixedWage : ℝ
  agentShare : ℝ
  successBonus : ℝ
  auditProb : ℝ
  auditPenalty : ℝ
  auditUnitCost : ℝ

#print axioms AgencyAndMoralHazardEquilibrium.AgencyProblem

/-- Output spread between success and failure. -/
def outputSpread (a : AgencyProblem) : ℝ :=
  a.highOutput - a.lowOutput

#print axioms AgencyAndMoralHazardEquilibrium.outputSpread

/-- Expected output at success probability `p`. -/
def expectedOutput (a : AgencyProblem) (p : ℝ) : ℝ :=
  a.lowOutput + p * outputSpread a

#print axioms AgencyAndMoralHazardEquilibrium.expectedOutput

/-- Expected output under high (hidden) effort. -/
def expectedHigh (a : AgencyProblem) : ℝ :=
  expectedOutput a a.pHigh

#print axioms AgencyAndMoralHazardEquilibrium.expectedHigh

/-- Expected output under low effort (shirking). -/
def expectedLow (a : AgencyProblem) : ℝ :=
  expectedOutput a a.pLow

#print axioms AgencyAndMoralHazardEquilibrium.expectedLow

/-- Output gain from effort: probability shift times spread. -/
def outputGain (a : AgencyProblem) : ℝ :=
  (a.pHigh - a.pLow) * outputSpread a

#print axioms AgencyAndMoralHazardEquilibrium.outputGain

/-- Agent's state payoff at realised output `x`, before any success bonus: wage plus ownership
share. -/
def agentPayoffAt (a : AgencyProblem) (x : ℝ) : ℝ :=
  a.fixedWage + a.agentShare * x

#print axioms AgencyAndMoralHazardEquilibrium.agentPayoffAt

/-- Monitoring cost: audit probability times unit cost. -/
def monitoringCost (a : AgencyProblem) : ℝ :=
  a.auditProb * a.auditUnitCost

#print axioms AgencyAndMoralHazardEquilibrium.monitoringCost

/-- Agent's expected utility under high effort at share `σ` and wage `w`: wage, share of expected
output, expected bonus, minus effort cost. -/
def utilityHighAt (a : AgencyProblem) (σ : ℝ) (w : ℝ) : ℝ :=
  w + σ * expectedHigh a + a.pHigh * a.successBonus
    - a.effortCost

#print axioms AgencyAndMoralHazardEquilibrium.utilityHighAt

/-- Agent's expected utility under shirking at share `σ` and wage `w`: no effort cost, but the audit
penalty is forfeited with the audit probability. -/
def utilityLowAt (a : AgencyProblem) (σ : ℝ) (w : ℝ) : ℝ :=
  w + σ * expectedLow a + a.pLow * a.successBonus
    - a.auditProb * a.auditPenalty

#print axioms AgencyAndMoralHazardEquilibrium.utilityLowAt

/-- Agent's expected utility under high effort at the contract's own share and wage. -/
def utilityHigh (a : AgencyProblem) : ℝ :=
  utilityHighAt a a.agentShare a.fixedWage

#print axioms AgencyAndMoralHazardEquilibrium.utilityHigh

/-- Agent's expected utility under shirking at the contract's own share and wage. -/
def utilityLow (a : AgencyProblem) : ℝ :=
  utilityLowAt a a.agentShare a.fixedWage

#print axioms AgencyAndMoralHazardEquilibrium.utilityLow

/-- Incentive gain from effort at share `σ`, net of effort cost: share of output gain, plus
probability shift times bonus, plus expected penalty avoided, minus effort cost. -/
def incentiveGainAt (a : AgencyProblem) (σ : ℝ) : ℝ :=
  σ * outputGain a
    + (a.pHigh - a.pLow) * a.successBonus
    + a.auditProb * a.auditPenalty
    - a.effortCost

#print axioms AgencyAndMoralHazardEquilibrium.incentiveGainAt

/-- Incentive compatibility at share `σ` and wage `w`: high effort is at least as good for the agent
as the hidden alternative. -/
def IncentiveCompatibleAt (a : AgencyProblem) (σ : ℝ)
    (w : ℝ) : Prop :=
  utilityLowAt a σ w ≤ utilityHighAt a σ w

#print axioms AgencyAndMoralHazardEquilibrium.IncentiveCompatibleAt

/-- Incentive compatibility at the contract's own share and wage. -/
def IncentiveCompatible (a : AgencyProblem) : Prop :=
  IncentiveCompatibleAt a a.agentShare a.fixedWage

#print axioms AgencyAndMoralHazardEquilibrium.IncentiveCompatible

/-- Participation at share `σ` and wage `w`: high-effort utility reaches the outside option. -/
def ParticipationAt (a : AgencyProblem) (σ : ℝ)
    (w : ℝ) : Prop :=
  a.outsideOption ≤ utilityHighAt a σ w

#print axioms AgencyAndMoralHazardEquilibrium.ParticipationAt

/-- Participation at the contract's own share and wage. -/
def Participation (a : AgencyProblem) : Prop :=
  ParticipationAt a a.agentShare a.fixedWage

#print axioms AgencyAndMoralHazardEquilibrium.Participation

/-- Principal's expected profit at share `σ` and wage `w` when effort is induced: residual share of
expected output, minus wage, expected bonus and monitoring. -/
def principalProfitAt (a : AgencyProblem) (σ : ℝ)
    (w : ℝ) : ℝ :=
  (1 - σ) * expectedHigh a - w
    - a.pHigh * a.successBonus - monitoringCost a

#print axioms AgencyAndMoralHazardEquilibrium.principalProfitAt

/-- Principal's expected profit at the contract's own share and wage. -/
def principalProfit (a : AgencyProblem) : ℝ :=
  principalProfitAt a a.agentShare a.fixedWage

#print axioms AgencyAndMoralHazardEquilibrium.principalProfit

/-- First-best surplus: expected high-effort output minus effort cost, effort observable, no
monitoring needed. -/
def firstBestSurplus (a : AgencyProblem) : ℝ :=
  expectedHigh a - a.effortCost

#print axioms AgencyAndMoralHazardEquilibrium.firstBestSurplus

/-- Information rent: agent utility above the outside option. -/
def informationRent (a : AgencyProblem) : ℝ :=
  utilityHigh a - a.outsideOption

#print axioms AgencyAndMoralHazardEquilibrium.informationRent

/-- Principal's agency cost: shortfall of principal profit below first best net of the outside
option. -/
def principalAgencyCost (a : AgencyProblem) : ℝ :=
  (firstBestSurplus a - a.outsideOption) - principalProfit a

#print axioms AgencyAndMoralHazardEquilibrium.principalAgencyCost

/-- Threshold share as a function of the incentive parameters: effort cost net of bonus and audit
incentives, over the output gain. -/
noncomputable def thresholdShareOf (κ : ℝ) (gain : ℝ) (Δp : ℝ)
    (bonus : ℝ) (q : ℝ) (penalty : ℝ) : ℝ :=
  (κ - Δp * bonus - q * penalty) / gain

#print axioms AgencyAndMoralHazardEquilibrium.thresholdShareOf

/-- Threshold share of the problem: the least ownership share that induces effort given bonus and
audit. -/
noncomputable def thresholdShare (a : AgencyProblem) : ℝ :=
  thresholdShareOf a.effortCost (outputGain a)
    (a.pHigh - a.pLow) a.successBonus a.auditProb
    a.auditPenalty

#print axioms AgencyAndMoralHazardEquilibrium.thresholdShare

/-- Pure threshold share with no bonus and no audit: effort cost over output gain. -/
noncomputable def pureThresholdShare (a : AgencyProblem) : ℝ :=
  a.effortCost / outputGain a

#print axioms AgencyAndMoralHazardEquilibrium.pureThresholdShare

/-- Least success bonus given share and audit, as a function of the incentive parameters. -/
noncomputable def minBonusOf (κ : ℝ) (gain : ℝ) (σ : ℝ) (Δp : ℝ)
    (q : ℝ) (penalty : ℝ) : ℝ :=
  (κ - σ * gain - q * penalty) / Δp

#print axioms AgencyAndMoralHazardEquilibrium.minBonusOf

/-- Least success bonus of the problem at its own share and audit. -/
noncomputable def minBonus (a : AgencyProblem) : ℝ :=
  minBonusOf a.effortCost (outputGain a) a.agentShare
    (a.pHigh - a.pLow) a.auditProb a.auditPenalty

#print axioms AgencyAndMoralHazardEquilibrium.minBonus

/-- Least audit probability given share and bonus, as a function of the incentive parameters. -/
noncomputable def minAuditOf (κ : ℝ) (gain : ℝ) (σ : ℝ) (Δp : ℝ)
    (bonus : ℝ) (penalty : ℝ) : ℝ :=
  (κ - σ * gain - Δp * bonus) / penalty

#print axioms AgencyAndMoralHazardEquilibrium.minAuditOf

/-- Least audit probability of the problem at its own share and bonus. -/
noncomputable def minAuditProb (a : AgencyProblem) : ℝ :=
  minAuditOf a.effortCost (outputGain a) a.agentShare
    (a.pHigh - a.pLow) a.successBonus a.auditPenalty

#print axioms AgencyAndMoralHazardEquilibrium.minAuditProb

/-- **Expected output and the gain from hidden effort.** Expected output under each effort, the gain
is the probability shift times the spread, and it is positive exactly in the direction effort is
meant to work. -/
theorem expected_output_and_gain {a : AgencyProblem}
    (hshift : a.pLow < a.pHigh)
    (hspread : a.lowOutput < a.highOutput) :
    expectedHigh a
      = a.lowOutput + a.pHigh * (a.highOutput - a.lowOutput) ∧
    expectedLow a
      = a.lowOutput + a.pLow * (a.highOutput - a.lowOutput) ∧
    expectedHigh a - expectedLow a = outputGain a ∧
    outputGain a
      = (a.pHigh - a.pLow) * (a.highOutput - a.lowOutput) ∧
    0 < outputGain a ∧
    expectedLow a < expectedHigh a := by
  have hgain : 0 < outputGain a := by
    unfold outputGain outputSpread
    exact mul_pos (by linarith) (by linarith)
  refine ⟨rfl, rfl, ?_, rfl, hgain, ?_⟩
  · unfold expectedHigh expectedLow expectedOutput
      outputGain outputSpread
    ring
  · have h : expectedHigh a - expectedLow a
        = outputGain a := by
      unfold expectedHigh expectedLow expectedOutput
        outputGain outputSpread
      ring
    linarith

#print axioms AgencyAndMoralHazardEquilibrium.expected_output_and_gain

/-- **Incentive compatibility, characterised.** High effort is incentive compatible exactly when
effort cost is covered by the share, bonus and audit incentive terms, exactly when the net
incentive gain is non-negative, and -- when the output gain is positive -- exactly when the
share reaches the threshold. The wage appears in none of the three forms. -/
theorem ic_characterisation {a : AgencyProblem}
    {σ : ℝ} {w : ℝ} (hgain : 0 < outputGain a) :
    (IncentiveCompatibleAt a σ w ↔
      a.effortCost ≤ σ * outputGain a
        + (a.pHigh - a.pLow) * a.successBonus
        + a.auditProb * a.auditPenalty) ∧
    (IncentiveCompatibleAt a σ w ↔
      0 ≤ incentiveGainAt a σ) ∧
    (IncentiveCompatibleAt a σ w ↔
      thresholdShare a ≤ σ) ∧
    utilityHighAt a σ w - utilityLowAt a σ w
      = incentiveGainAt a σ := by
  have hdiff : utilityHighAt a σ w - utilityLowAt a σ w
      = incentiveGainAt a σ := by
    unfold utilityHighAt utilityLowAt incentiveGainAt
      expectedHigh expectedLow expectedOutput outputGain
      outputSpread
    ring
  have h1 : (IncentiveCompatibleAt a σ w ↔
      a.effortCost ≤ σ * outputGain a
        + (a.pHigh - a.pLow) * a.successBonus
        + a.auditProb * a.auditPenalty) := by
    unfold IncentiveCompatibleAt incentiveGainAt at *
    constructor <;> intro h <;> linarith [hdiff]
  refine ⟨h1, ?_, ?_, hdiff⟩
  · unfold IncentiveCompatibleAt
    constructor <;> intro h <;> linarith [hdiff]
  · rw [h1]
    unfold thresholdShare thresholdShareOf
    rw [div_le_iff₀ hgain]
    constructor <;> intro h <;> linarith

#print axioms AgencyAndMoralHazardEquilibrium.ic_characterisation

/-- **Participation and the information rent.** Participation is non-negative rent; the rent is
written out; a higher wage raises rent one for one, raises both utilities equally, and leaves
the incentive gain untouched. -/
theorem pc_and_rent {a : AgencyProblem} {δ : ℝ} :
    (Participation a ↔ 0 ≤ informationRent a) ∧
    informationRent a
      = a.fixedWage + a.agentShare * expectedHigh a
        + a.pHigh * a.successBonus - a.effortCost
        - a.outsideOption ∧
    utilityHighAt a a.agentShare (a.fixedWage + δ)
      = utilityHigh a + δ ∧
    utilityLowAt a a.agentShare (a.fixedWage + δ)
      = utilityLow a + δ ∧
    utilityHighAt a a.agentShare (a.fixedWage + δ)
        - utilityLowAt a a.agentShare (a.fixedWage + δ)
      = utilityHigh a - utilityLow a := by
  refine ⟨?_, rfl, ?_, ?_, ?_⟩
  · unfold Participation ParticipationAt informationRent
      utilityHigh
    constructor <;> intro h <;> linarith
  · unfold utilityHigh utilityHighAt
    ring
  · unfold utilityLow utilityLowAt
    ring
  · unfold utilityHigh utilityLow utilityHighAt utilityLowAt
    ring

#print axioms AgencyAndMoralHazardEquilibrium.pc_and_rent

/-- **Budget balance.** At any share and wage, principal profit plus agent utility is first-best
surplus minus monitoring cost: wage, share and bonus are transfers and cancel; effort and
monitoring are the real costs. -/
theorem budget_balance_and_surplus {a : AgencyProblem}
    {σ : ℝ} {w : ℝ} :
    principalProfitAt a σ w + utilityHighAt a σ w
      = firstBestSurplus a - monitoringCost a ∧
    principalProfit a + utilityHigh a
      = expectedHigh a - a.effortCost - monitoringCost a ∧
    monitoringCost a = a.auditProb * a.auditUnitCost ∧
    firstBestSurplus a = expectedHigh a - a.effortCost := by
  refine ⟨?_, ?_, rfl, rfl⟩
  · unfold principalProfitAt utilityHighAt
      firstBestSurplus
    ring
  · unfold principalProfit utilityHigh principalProfitAt
      utilityHighAt
    ring

#print axioms AgencyAndMoralHazardEquilibrium.budget_balance_and_surplus

/-- **Comparative statics of the threshold share.** The least share that buys effort rises with
effort cost and falls with the bonus, the audit probability, the penalty and (when the net cost
to cover is non-negative) the output gain. Bonus and monitoring substitute for ownership. -/
theorem threshold_comparative_statics
    {κ₁ : ℝ} {κ₂ : ℝ} {gain₁ : ℝ} {gain₂ : ℝ}
    {Δp : ℝ} {bonus₁ : ℝ} {bonus₂ : ℝ}
    {q₁ : ℝ} {q₂ : ℝ} {penalty₁ : ℝ} {penalty₂ : ℝ}
    (hgain : 0 < gain₁) (hκ : κ₁ ≤ κ₂)
    (hbonus : bonus₁ ≤ bonus₂) (hΔp : 0 ≤ Δp)
    (hq : q₁ ≤ q₂) (hpenalty : 0 ≤ penalty₁)
    (hpenalty₂ : penalty₁ ≤ penalty₂) (hqnn : 0 ≤ q₁)
    (hgain₂ : gain₁ ≤ gain₂)
    (hnet : 0 ≤ κ₁ - Δp * bonus₂ - q₂ * penalty₂) :
    thresholdShareOf κ₁ gain₁ Δp bonus₂ q₂ penalty₂
      ≤ thresholdShareOf κ₂ gain₁ Δp bonus₂ q₂ penalty₂ ∧
    thresholdShareOf κ₁ gain₁ Δp bonus₂ q₂ penalty₂
      ≤ thresholdShareOf κ₁ gain₁ Δp bonus₁ q₂ penalty₂ ∧
    thresholdShareOf κ₁ gain₁ Δp bonus₂ q₂ penalty₂
      ≤ thresholdShareOf κ₁ gain₁ Δp bonus₂ q₁ penalty₂ ∧
    thresholdShareOf κ₁ gain₁ Δp bonus₂ q₂ penalty₂
      ≤ thresholdShareOf κ₁ gain₁ Δp bonus₂ q₂ penalty₁ ∧
    thresholdShareOf κ₁ gain₂ Δp bonus₂ q₂ penalty₂
      ≤ thresholdShareOf κ₁ gain₁ Δp bonus₂ q₂ penalty₂ := by
  have hdiv : ∀ x : ℝ, ∀ y : ℝ, x ≤ y →
      x / gain₁ ≤ y / gain₁ := by
    intro x y hxy
    rw [div_le_div_iff₀ hgain hgain]
    nlinarith [mul_le_mul_of_nonneg_right hxy hgain.le]
  unfold thresholdShareOf
  refine ⟨hdiv _ _ (by linarith), hdiv _ _ ?_,
    hdiv _ _ ?_, hdiv _ _ ?_, ?_⟩
  · have h : Δp * bonus₁ ≤ Δp * bonus₂ :=
      mul_le_mul_of_nonneg_left hbonus hΔp
    linarith
  · have h : q₁ * penalty₂ ≤ q₂ * penalty₂ :=
      mul_le_mul_of_nonneg_right hq (by linarith)
    linarith
  · have h : q₂ * penalty₁ ≤ q₂ * penalty₂ :=
      mul_le_mul_of_nonneg_left hpenalty₂ (by linarith)
    linarith
  · exact div_le_div_of_nonneg_left hnet hgain hgain₂

#print axioms AgencyAndMoralHazardEquilibrium.threshold_comparative_statics

/-- **The optimal share in the restricted class.** With wage, bonus and audit fixed, shares at or
above the threshold induce effort, shares below it do not, and principal profit falls as the
share rises above the threshold, so the threshold share itself is the principal's best
incentive-compatible share. -/
theorem optimal_share_restricted {a : AgencyProblem}
    {w : ℝ} (hgain : 0 < outputGain a)
    (hEH : 0 ≤ expectedHigh a) :
    (∀ σ : ℝ, thresholdShare a ≤ σ →
      IncentiveCompatibleAt a σ w) ∧
    (∀ σ : ℝ, σ < thresholdShare a →
      ¬ IncentiveCompatibleAt a σ w) ∧
    (∀ σ : ℝ, thresholdShare a ≤ σ →
      principalProfitAt a σ w
        ≤ principalProfitAt a (thresholdShare a) w) ∧
    (∀ σ₁ : ℝ, ∀ σ₂ : ℝ, σ₁ ≤ σ₂ →
      principalProfitAt a σ₂ w
        ≤ principalProfitAt a σ₁ w) := by
  refine ⟨fun σ hσ => ?_, fun σ hσ => ?_,
    fun σ hσ => ?_, fun σ₁ σ₂ h12 => ?_⟩
  · exact (ic_characterisation hgain).2.2.1.2 hσ
  · intro hIC
    have h := (ic_characterisation hgain).2.2.1.1 hIC
    linarith
  · have heq : principalProfitAt a (thresholdShare a) w
        - principalProfitAt a σ w
        = (σ - thresholdShare a) * expectedHigh a := by
      unfold principalProfitAt
      ring
    have hnn : 0 ≤ (σ - thresholdShare a)
        * expectedHigh a :=
      mul_nonneg (by linarith) hEH
    linarith
  · have heq : principalProfitAt a σ₁ w
        - principalProfitAt a σ₂ w
        = (σ₂ - σ₁) * expectedHigh a := by
      unfold principalProfitAt
      ring
    have hnn : 0 ≤ (σ₂ - σ₁) * expectedHigh a :=
      mul_nonneg (by linarith) hEH
    linarith

#print axioms AgencyAndMoralHazardEquilibrium.optimal_share_restricted

/-- **Monitoring and bonus each have a least deterring level.** Incentive compatibility holds
exactly when the audit probability reaches its derived minimum (penalty positive) and exactly
when the bonus reaches its derived minimum (probability shift positive). Raising either
instrument, the other fixed, can only help. -/
theorem monitoring_substitutes_share {a : AgencyProblem}
    (hpenalty : 0 < a.auditPenalty)
    (hshift : a.pLow < a.pHigh) :
    (IncentiveCompatible a ↔
      minAuditProb a ≤ a.auditProb) ∧
    (IncentiveCompatible a ↔
      minBonus a ≤ a.successBonus) ∧
    minAuditProb a
      = (a.effortCost - a.agentShare * outputGain a
        - (a.pHigh - a.pLow) * a.successBonus)
        / a.auditPenalty ∧
    minBonus a
      = (a.effortCost - a.agentShare * outputGain a
        - a.auditProb * a.auditPenalty)
        / (a.pHigh - a.pLow) := by
  have hIC : (IncentiveCompatible a ↔
      a.effortCost ≤ a.agentShare * outputGain a
        + (a.pHigh - a.pLow) * a.successBonus
        + a.auditProb * a.auditPenalty) := by
    unfold IncentiveCompatible IncentiveCompatibleAt
      utilityHighAt utilityLowAt expectedHigh expectedLow
      expectedOutput outputGain outputSpread
    constructor <;> intro h <;> linarith
  refine ⟨?_, ?_, rfl, rfl⟩
  · rw [hIC]
    unfold minAuditProb minAuditOf
    rw [div_le_iff₀ hpenalty]
    constructor <;> intro h <;> linarith
  · rw [hIC]
    unfold minBonus minBonusOf
    rw [div_le_iff₀ (by linarith : (0 : ℝ)
      < a.pHigh - a.pLow)]
    constructor <;> intro h <;> linarith

#print axioms AgencyAndMoralHazardEquilibrium.monitoring_substitutes_share

/-- **Ownership share as the incentive device.** The share's incentive contribution rises with share
and with output gain; share zero contributes nothing; share one makes the agent internalise the
whole output gain and leaves the principal no output share, so full incentives through ownership
alone cost the principal the residual. -/
theorem ownership_share_incentive {a : AgencyProblem}
    {σ₁ : ℝ} {σ₂ : ℝ} (hgain : 0 ≤ outputGain a)
    (h12 : σ₁ ≤ σ₂) :
    σ₁ * outputGain a ≤ σ₂ * outputGain a ∧
    incentiveGainAt a 0
      = (a.pHigh - a.pLow) * a.successBonus
        + a.auditProb * a.auditPenalty - a.effortCost ∧
    incentiveGainAt a 1
      = outputGain a
        + (a.pHigh - a.pLow) * a.successBonus
        + a.auditProb * a.auditPenalty - a.effortCost ∧
    incentiveGainAt a σ₂ - incentiveGainAt a σ₁
      = (σ₂ - σ₁) * outputGain a ∧
    principalProfitAt a 1 a.fixedWage
      = -a.fixedWage - a.pHigh * a.successBonus
        - monitoringCost a ∧
    pureThresholdShare a
      = a.effortCost / outputGain a := by
  refine ⟨mul_le_mul_of_nonneg_right h12 hgain, ?_, ?_,
    ?_, ?_, rfl⟩
  · unfold incentiveGainAt
    ring
  · unfold incentiveGainAt
    ring
  · unfold incentiveGainAt
    ring
  · unfold principalProfitAt
    ring

#print axioms AgencyAndMoralHazardEquilibrium.ownership_share_incentive

/-- **Limited liability and the rent it forces.** Non-negative wage and share keep the agent's
payoff non-negative at every non-negative output. In the bonus-only contract (no wage, no share,
no audit) the agent cannot be charged for failure, so incentive compatibility forces the bonus
up to effort cost over the probability shift and leaves the agent a rent of at least effort cost
times the low success probability over the shift -- strictly positive when effort is costly and
shirking sometimes succeeds anyway. -/
theorem limited_liability_and_rent {a : AgencyProblem}
    (hw : 0 ≤ a.fixedWage) (hσ : 0 ≤ a.agentShare)
    (hshift : a.pLow < a.pHigh) (hpLow : 0 ≤ a.pLow)
    (hbonusOnly : a.fixedWage = 0 ∧ a.agentShare = 0
      ∧ a.auditProb * a.auditPenalty = 0)
    (hIC : IncentiveCompatible a) :
    (∀ x : ℝ, 0 ≤ x → 0 ≤ agentPayoffAt a x) ∧
    a.effortCost / (a.pHigh - a.pLow) ≤ a.successBonus ∧
    a.effortCost * a.pLow / (a.pHigh - a.pLow)
      ≤ utilityHigh a ∧
    (0 < a.effortCost → 0 < a.pLow → 0 < utilityHigh a) ∧
    utilityHigh a
      = a.pHigh * a.successBonus - a.effortCost := by
  obtain ⟨hw0, hσ0, hq0⟩ := hbonusOnly
  have hΔ : (0 : ℝ) < a.pHigh - a.pLow := by linarith
  have hgainEq : expectedHigh a - expectedLow a
      = outputGain a := by
    unfold expectedHigh expectedLow expectedOutput
      outputGain outputSpread
    ring
  have hIC' : a.effortCost
      ≤ (a.pHigh - a.pLow) * a.successBonus := by
    have h := hIC
    unfold IncentiveCompatible IncentiveCompatibleAt
      utilityHighAt utilityLowAt at h
    rw [hw0, hσ0, hq0] at h
    simp only [zero_mul, zero_add, sub_zero] at h
    linarith
  have hutil : utilityHigh a
      = a.pHigh * a.successBonus - a.effortCost := by
    unfold utilityHigh utilityHighAt
    rw [hw0, hσ0]
    ring
  refine ⟨fun x hx => ?_, ?_, ?_, fun hκ hp => ?_,
    hutil⟩
  · unfold agentPayoffAt
    exact add_nonneg hw (mul_nonneg hσ hx)
  · rw [div_le_iff₀ hΔ]
    linarith [mul_comm (a.pHigh - a.pLow) a.successBonus]
  · rw [hutil, div_le_iff₀ hΔ]
    have h1 : a.effortCost * a.pLow
        ≤ ((a.pHigh - a.pLow) * a.successBonus) * a.pLow :=
      mul_le_mul_of_nonneg_right hIC' hpLow
    have h2 : a.pHigh * a.effortCost
        ≤ a.pHigh * ((a.pHigh - a.pLow) * a.successBonus) :=
      mul_le_mul_of_nonneg_left hIC' (by linarith)
    nlinarith [h1, h2]
  · have hbound : a.effortCost * a.pLow
        / (a.pHigh - a.pLow) ≤ utilityHigh a := by
      rw [hutil, div_le_iff₀ hΔ]
      have h1 : a.effortCost * a.pLow
          ≤ ((a.pHigh - a.pLow) * a.successBonus)
            * a.pLow :=
        mul_le_mul_of_nonneg_right hIC' hpLow
      have h2 : a.pHigh * a.effortCost
          ≤ a.pHigh
            * ((a.pHigh - a.pLow) * a.successBonus) :=
        mul_le_mul_of_nonneg_left hIC' (by linarith)
      nlinarith [h1, h2]
    have hpos : 0 < a.effortCost * a.pLow
        / (a.pHigh - a.pLow) :=
      div_pos (mul_pos hκ hp) hΔ
    linarith

#print axioms AgencyAndMoralHazardEquilibrium.limited_liability_and_rent

/-- **Equilibrium existence in the restricted class.** When the output gain is positive and the
threshold share is at most one, some share in `[0, 1]` and some non-negative wage satisfy
incentive compatibility, participation and budget balance together: take the threshold share
clipped at zero and the least non-negative wage meeting participation. Principal profit at that
contract is first best minus outside option minus rent minus monitoring. -/
theorem equilibrium_existence_restricted
    {a : AgencyProblem} (hgain : 0 < outputGain a)
    (hthr : thresholdShare a ≤ 1) :
    ∃ σ : ℝ, ∃ w : ℝ,
      0 ≤ σ ∧ σ ≤ 1 ∧ 0 ≤ w ∧
      IncentiveCompatibleAt a σ w ∧
      ParticipationAt a σ w ∧
      principalProfitAt a σ w + utilityHighAt a σ w
        = firstBestSurplus a - monitoringCost a ∧
      principalProfitAt a σ w
        = (firstBestSurplus a - a.outsideOption)
          - (utilityHighAt a σ w - a.outsideOption)
          - monitoringCost a := by
  refine ⟨max (thresholdShare a) 0,
    max 0 (a.outsideOption + a.effortCost
      - max (thresholdShare a) 0 * expectedHigh a
      - a.pHigh * a.successBonus), ?_, ?_, ?_, ?_, ?_,
    ?_, ?_⟩
  · exact le_max_right _ _
  · exact max_le hthr zero_le_one
  · exact le_max_left _ _
  · exact (ic_characterisation hgain).2.2.1.2
      (le_max_left _ _)
  · unfold ParticipationAt utilityHighAt
    have h := le_max_right (0 : ℝ)
      (a.outsideOption + a.effortCost
        - max (thresholdShare a) 0 * expectedHigh a
        - a.pHigh * a.successBonus)
    linarith
  · exact budget_balance_and_surplus.1
  · have h := budget_balance_and_surplus
      (a := a) (σ := max (thresholdShare a) 0)
      (w := max 0 (a.outsideOption + a.effortCost
        - max (thresholdShare a) 0 * expectedHigh a
        - a.pHigh * a.successBonus))
    linarith [h.1]

#print axioms AgencyAndMoralHazardEquilibrium.equilibrium_existence_restricted

/-- **Agency cost against first best.** The principal's agency cost decomposes exactly as
information rent plus monitoring cost. Under participation with non-negative monitoring it is
non-negative, and strictly positive whenever rent or monitoring is, in which case principal
profit is strictly below first best net of the outside option: hidden effort is never free for
the principal. -/
theorem agency_cost_gap {a : AgencyProblem}
    (hPC : Participation a)
    (hmon : 0 ≤ monitoringCost a) :
    principalAgencyCost a
      = informationRent a + monitoringCost a ∧
    0 ≤ principalAgencyCost a ∧
    principalProfit a
      ≤ firstBestSurplus a - a.outsideOption ∧
    (0 < informationRent a ∨ 0 < monitoringCost a →
      0 < principalAgencyCost a ∧
      principalProfit a
        < firstBestSurplus a - a.outsideOption) := by
  have hbudget := budget_balance_and_surplus
    (a := a) (σ := a.agentShare) (w := a.fixedWage)
  have hdecomp : principalAgencyCost a
      = informationRent a + monitoringCost a := by
    unfold principalAgencyCost informationRent
      principalProfit utilityHigh
    linarith [hbudget.1]
  have hrent : 0 ≤ informationRent a :=
    (pc_and_rent (a := a) (δ := 0)).1.1 hPC
  refine ⟨hdecomp, by linarith, ?_, fun h => ?_⟩
  · have hnn : 0 ≤ principalAgencyCost a := by
      rw [hdecomp]
      linarith
    unfold principalAgencyCost at hnn
    linarith
  · have hpos : 0 < principalAgencyCost a := by
      rw [hdecomp]
      rcases h with h | h <;> linarith
    refine ⟨hpos, ?_⟩
    unfold principalAgencyCost at hpos
    linarith

#print axioms AgencyAndMoralHazardEquilibrium.agency_cost_gap

/-- **NEGATIVE: a fixed wage alone never buys hidden effort.** With no share, no bonus and no
effective audit penalty, costly effort is strictly worse for the agent than shirking, by exactly
the effort cost, at every wage. Pay that moves with neither output nor detection cannot induce
an unobserved action. -/
theorem fixed_wage_NEGATIVE {a : AgencyProblem}
    (hκ : 0 < a.effortCost)
    (hbonus : a.successBonus = 0)
    (haudit : a.auditProb * a.auditPenalty = 0)
    (w : ℝ) :
    ¬ IncentiveCompatibleAt a 0 w ∧
    utilityHighAt a 0 w = w - a.effortCost ∧
    utilityLowAt a 0 w = w ∧
    utilityHighAt a 0 w < utilityLowAt a 0 w := by
  have hhigh : utilityHighAt a 0 w
      = w - a.effortCost := by
    unfold utilityHighAt
    rw [hbonus]
    ring
  have hlow : utilityLowAt a 0 w = w := by
    unfold utilityLowAt
    rw [hbonus, haudit]
    ring
  refine ⟨?_, hhigh, hlow, by rw [hhigh, hlow]; linarith⟩
  unfold IncentiveCompatibleAt
  rw [hhigh, hlow]
  intro h
  linarith

#print axioms AgencyAndMoralHazardEquilibrium.fixed_wage_NEGATIVE

/-- **NEGATIVE: a share cap below the threshold makes effort unimplementable.** If governance caps
the agent's ownership share strictly below the threshold share, no admissible share is incentive
compatible at any wage: the cap, not the wage bill, is the binding constraint. -/
theorem capped_share_NEGATIVE {a : AgencyProblem}
    {cap : ℝ} (hgain : 0 < outputGain a)
    (hcap : cap < thresholdShare a) :
    ∀ σ : ℝ, ∀ w : ℝ, σ ≤ cap →
      ¬ IncentiveCompatibleAt a σ w := by
  intro σ w hσ hIC
  have h := (ic_characterisation hgain).2.2.1.1 hIC
  linarith

#print axioms AgencyAndMoralHazardEquilibrium.capped_share_NEGATIVE

/-- **NEGATIVE: participation plus a required profit can exceed the budget.** No share and wage in
the class can meet participation and deliver the principal a required profit `R` when outside
option plus `R` exceeds first-best surplus minus monitoring; adding incentive compatibility to
the demands cannot help, since the obstruction is budget balance alone. -/
theorem budget_impossibility_NEGATIVE {a : AgencyProblem}
    {R : ℝ}
    (hbig : firstBestSurplus a - monitoringCost a
      < a.outsideOption + R) :
    ∀ σ : ℝ, ∀ w : ℝ,
      ¬ (IncentiveCompatibleAt a σ w ∧
        ParticipationAt a σ w ∧
        R ≤ principalProfitAt a σ w) := by
  intro σ w h
  obtain ⟨-, hPC, hR⟩ := h
  have hbudget := budget_balance_and_surplus
    (a := a) (σ := σ) (w := w)
  unfold ParticipationAt at hPC
  linarith [hbudget.1]

#print axioms AgencyAndMoralHazardEquilibrium.budget_impossibility_NEGATIVE

/-- **Headline package.** Under a positive output gain, a threshold share at most one, participation
and non-negative monitoring: incentive compatibility is the threshold condition, budget balances
at first best minus monitoring, agency cost is rent plus monitoring, and a restricted-class
equilibrium contract exists. -/
theorem agency_moral_hazard_equilibrium
    {a : AgencyProblem} (hgain : 0 < outputGain a)
    (hthr : thresholdShare a ≤ 1)
    (hPC : Participation a)
    (hmon : 0 ≤ monitoringCost a) :
    (IncentiveCompatible a ↔ thresholdShare a
      ≤ a.agentShare) ∧
    principalProfit a + utilityHigh a
      = firstBestSurplus a - monitoringCost a ∧
    principalAgencyCost a
      = informationRent a + monitoringCost a ∧
    0 ≤ principalAgencyCost a ∧
    (∃ σ : ℝ, ∃ w : ℝ,
      0 ≤ σ ∧ σ ≤ 1 ∧ 0 ≤ w ∧
      IncentiveCompatibleAt a σ w ∧
      ParticipationAt a σ w) := by
  have hIC : (IncentiveCompatible a ↔ thresholdShare a
      ≤ a.agentShare) :=
    (ic_characterisation hgain).2.2.1
  have hbudget := budget_balance_and_surplus
    (a := a) (σ := a.agentShare) (w := a.fixedWage)
  have hcost := agency_cost_gap hPC hmon
  obtain ⟨σ, w, hσ0, hσ1, hw, hIC', hPC', -, -⟩ :=
    equilibrium_existence_restricted hgain hthr
  refine ⟨hIC, ?_, hcost.1, hcost.2.1,
    ⟨σ, w, hσ0, hσ1, hw, hIC', hPC'⟩⟩
  unfold principalProfit utilityHigh
  exact hbudget.1

#print axioms AgencyAndMoralHazardEquilibrium.agency_moral_hazard_equilibrium

/-- **Landed agency legs, cited whole.** Profit-sharing dilution and its strict gap, binary-output
rent and the pledgeable bound under limited liability, continuous effort optimality and the
first-best gap under a share, and audit deterrence against a stake -- as proved in the landed
modules, not re-derived. -/
theorem cited_agency_legs
    {πH : Fin 2 → ℝ} {πL : Fin 2 → ℝ} {y : Fin 2 → ℝ}
    {R : Fin 2 → ℝ} {θ : ℝ} {κ : ℝ} {I : ℝ}
    {pH : ℝ} {pL : ℝ} {Y : ℝ} {Rt : ℝ} {κc : ℝ} {m : ℝ}
    {σ : ℝ} {e : ℝ} {r : ℝ} {f : ℝ} {b : ℝ}
    {q : ℝ} {S : ℝ} {B : ℝ} {S2 : ℝ}
    (hΔ : 0 < MoralHazard.Ex πH y - MoralHazard.Ex πL y)
    (hLpos : 0 < MoralHazard.Ex πL y) (hκ : 0 < κ)
    (hΔp : pL < pH) (hpH : 0 ≤ pH)
    (hICtt : MoralHazardLL.ttIC pH pL Y Rt κ)
    (hLnn : ∀ s : Fin 2, 0 ≤ πL s)
    (hLL : ∀ s : Fin 2, R s ≤ y s)
    (hICgen : MoralHazardLL.IC πH πL y R κ)
    (hI : I ≤ MoralHazardLL.Ex πH R)
    (hκc : 0 < κc) (hm : 0 ≤ m) (hr : 0 ≤ r)
    (hS : 0 < S) (hbB : b ≤ B) (hB : 0 ≤ B)
    (hSS2 : S ≤ S2) :
    (MoralHazard.ICe πH πL y (fun s : Fin 2 => θ * y s) κ ↔
      θ ≤ 1 - κ / (MoralHazard.Ex πH y
        - MoralHazard.Ex πL y)) ∧
    MoralHazard.Ex πH y
        * (1 - κ / (MoralHazard.Ex πH y
          - MoralHazard.Ex πL y))
      < MoralHazard.Ex πH y - κ ∧
    (MoralHazardLL.ttIC pH pL Y Rt κ ↔
      Rt ≤ Y - κ / (pH - pL)) ∧
    pH * (κ / (pH - pL)) ≤ pH * (Y - Rt) ∧
    I ≤ MoralHazardLL.Ex πH y - κ ∧
    (EffortContract.gain κc m σ e
        ≤ EffortContract.gain κc m σ
          (EffortContract.effort κc m σ) ∧
      (EffortContract.gain κc m σ e
          = EffortContract.gain κc m σ
            (EffortContract.effort κc m σ) →
        e = EffortContract.effort κc m σ)) ∧
    (EffortContract.gain κc m σ
        (EffortContract.effort κc m σ)
        = (σ * m) ^ 2 / (2 * κc) ∧
      0 ≤ EffortContract.gain κc m σ
        (EffortContract.effort κc m σ)) ∧
    EffortContract.ownerPay κc m σ r
      ≤ EffortContract.ownerPay κc m (1 / 2) r ∧
    ((∀ e' : ℝ, e' * m - κc * e' ^ 2 / 2
        ≤ (m / κc) * m - κc * (m / κc) ^ 2 / 2) ∧
      EffortContract.effort κc m (1 / 2) = (m / κc) / 2) ∧
    (ArbiterIncentives.wrong f b q S
        ≤ ArbiterIncentives.honest f ↔ b ≤ q * S) ∧
    ArbiterIncentives.wrong f b
        (ArbiterIncentives.minAudit B S) S
      ≤ ArbiterIncentives.honest f ∧
    ArbiterIncentives.minAudit B S2
      ≤ ArbiterIncentives.minAudit B S := by
  exact ⟨MoralHazard.ps_ic_iff (S := Fin 2) πH πL y θ κ hΔ,
    MoralHazard.ps_gap_strict (S := Fin 2) πH πL y κ hΔ
      hLpos hκ,
    MoralHazardLL.tt_ic_iff pH pL Y Rt κ hΔp,
    MoralHazardLL.tt_min_rent pH pL Y Rt κ hΔp hpH hICtt,
    MoralHazardLL.pledgeable_bound (S := Fin 2) πH πL y R
      κ I hLnn hLL hICgen hI,
    EffortContract.effort_optimal (κ := κc) hκc m σ e,
    EffortContract.manager_gets (κ := κc) hκc m σ,
    EffortContract.owner_payoff_le (κ := κc) (m := m)
      (r := r) hκc hm hr σ,
    EffortContract.first_best_gap (κ := κc) hκc m,
    ArbiterIncentives.honest_iff f b q S,
    ArbiterIncentives.minAudit_deters (B := B) (S := S)
      hS hbB f,
    ArbiterIncentives.stake_audit_tradeoff (B := B)
      (S₁ := S) (S₂ := S2) hB hS hSS2⟩

#print axioms AgencyAndMoralHazardEquilibrium.cited_agency_legs

/-- Concrete witness problem: every constraint binds. -/
noncomputable def witnessProblem : AgencyProblem where
  lowOutput := 20
  highOutput := 120
  pHigh := 3 / 5
  pLow := 1 / 5
  effortCost := 8
  outsideOption := 4
  fixedWage := 6
  agentShare := 1 / 10
  successBonus := 5
  auditProb := 1 / 10
  auditPenalty := 20
  auditUnitCost := 30

#print axioms AgencyAndMoralHazardEquilibrium.witnessProblem

/-- **Non-vacuity witness.** Outputs `20` / `120`, success probabilities `3 / 5` / `1 / 5`, effort
cost `8`, outside option `4`, wage `6`, share `1 / 10`, bonus `5`, audit probability `1 / 10`,
penalty `20`, unit audit cost `30`. Expected outputs `80` / `40`, gain `40`, incentive terms `4
+ 2 + 2 = 8`, utility `9` either way, rent `5`, principal profit `60`, first best `72`,
monitoring `3`, agency cost `8`, threshold share, minimum bonus and minimum audit probability
all attained exactly. -/
theorem witness_concrete :
    witnessProblem.lowOutput < witnessProblem.highOutput ∧
    witnessProblem.pLow < witnessProblem.pHigh ∧
    0 < witnessProblem.effortCost ∧
    0 ≤ witnessProblem.fixedWage ∧
    0 < witnessProblem.agentShare ∧
    witnessProblem.agentShare ≤ 1 ∧
    outputSpread witnessProblem = 100 ∧
    expectedHigh witnessProblem = 80 ∧
    expectedLow witnessProblem = 40 ∧
    outputGain witnessProblem = 40 ∧
    0 < outputGain witnessProblem ∧
    thresholdShare witnessProblem = 1 / 10 ∧
    thresholdShare witnessProblem ≤ 1 ∧
    thresholdShare witnessProblem
      = witnessProblem.agentShare ∧
    pureThresholdShare witnessProblem = 1 / 5 ∧
    minBonus witnessProblem = 5 ∧
    minBonus witnessProblem
      = witnessProblem.successBonus ∧
    minAuditProb witnessProblem = 1 / 10 ∧
    minAuditProb witnessProblem
      = witnessProblem.auditProb ∧
    incentiveGainAt witnessProblem
      witnessProblem.agentShare = 0 ∧
    utilityHigh witnessProblem = 9 ∧
    utilityLow witnessProblem = 9 ∧
    utilityLow witnessProblem
      ≤ utilityHigh witnessProblem ∧
    witnessProblem.outsideOption
      ≤ utilityHigh witnessProblem ∧
    informationRent witnessProblem = 5 ∧
    principalProfit witnessProblem = 60 ∧
    firstBestSurplus witnessProblem = 72 ∧
    monitoringCost witnessProblem = 3 ∧
    principalAgencyCost witnessProblem = 8 ∧
    principalAgencyCost witnessProblem
      = informationRent witnessProblem
        + monitoringCost witnessProblem ∧
    principalProfit witnessProblem
        + utilityHigh witnessProblem = 69 ∧
    firstBestSurplus witnessProblem
        - monitoringCost witnessProblem = 69 ∧
    agentPayoffAt witnessProblem 20 = 8 ∧
    agentPayoffAt witnessProblem 120 = 18 ∧
    (1 / 10 : ℝ) * 40 + (3 / 5 - 1 / 5) * 5
      + (1 / 10) * 20 = 8 ∧
    8 * (1 / 5 : ℝ) / (3 / 5 - 1 / 5) = 4 ∧
    (3 / 5 : ℝ) * 20 - 8 = 4 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_⟩ <;>
    norm_num [witnessProblem, outputSpread, expectedHigh,
      expectedLow, expectedOutput, outputGain,
      thresholdShare, thresholdShareOf, pureThresholdShare,
      minBonus, minBonusOf, minAuditProb, minAuditOf,
      incentiveGainAt, utilityHigh, utilityLow,
      utilityHighAt, utilityLowAt, informationRent,
      principalProfit, principalProfitAt, firstBestSurplus,
      monitoringCost, principalAgencyCost, agentPayoffAt]

#print axioms AgencyAndMoralHazardEquilibrium.witness_concrete

/-- **Headline witness.** The witness problem satisfies every
hypothesis of `agency_moral_hazard_equilibrium`.
Incentive compatibility matches the threshold. A feasible
contract exists. Agency cost is nonnegative.
PARTIAL. OPEN derivation: contract menu choice under
competing principals. -/
theorem headline_witness :
    (IncentiveCompatible witnessProblem
      ↔ thresholdShare witnessProblem
        ≤ witnessProblem.agentShare) ∧
    0 ≤ principalAgencyCost witnessProblem ∧
    (∃ σ : ℝ, ∃ w : ℝ, 0 ≤ σ ∧ σ ≤ 1 ∧ 0 ≤ w ∧
      IncentiveCompatibleAt witnessProblem σ w ∧
      ParticipationAt witnessProblem σ w) := by
  have h := agency_moral_hazard_equilibrium
    (a := witnessProblem)
    (by norm_num [outputGain, outputSpread, witnessProblem])
    (by norm_num [thresholdShare, thresholdShareOf, outputGain,
      outputSpread, witnessProblem])
    (by norm_num [Participation, ParticipationAt,
      utilityHighAt, expectedHigh, expectedOutput,
      outputSpread, witnessProblem])
    (by norm_num [monitoringCost, witnessProblem])
  exact ⟨h.1, h.2.2.2.1, h.2.2.2.2⟩

#print axioms AgencyAndMoralHazardEquilibrium.headline_witness

/-- **NEGATIVE.** Drop the threshold hypothesis. With high
effort cost incentive compatibility fails at the stated
share. -/
theorem headline_NEGATIVE :
    ¬ IncentiveCompatible
        { witnessProblem with effortCost := 100 } := by
  norm_num [IncentiveCompatible, IncentiveCompatibleAt,
    utilityLowAt, utilityHighAt, expectedLow, expectedHigh,
    expectedOutput, outputSpread, witnessProblem]

#print axioms AgencyAndMoralHazardEquilibrium.headline_NEGATIVE

end AgencyAndMoralHazardEquilibrium
