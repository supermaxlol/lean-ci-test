/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import DebtCascade
import SupplyChainRisk
import SolvencyByConstruction

/-!
# Systemic crisis and contagion (Stage 1394)

Roadmap 1367--1416, Milestone 16 (1392--1396), Stage 1394: financial
distress, supply-chain failures, liquidity crises and systemic propagation.
The landed base already has the one-link contagion condition -- a downstream
enterprise defaults exactly when the upstream shortfall exceeds its slack
(`DebtCascade.contagion_iff`, Stage 809) -- the chain results that a debt
shortfall is passed to the next creditor while ownership payments reach
every downstream enterprise and never exceed upstream revenue
(`SupplyChainRisk.debt_cut_off`, `own_reaches`, `own_total_le`, Stage 1076),
and the fixed-claim threshold that fixed claims totalling more than output
cannot all be paid (`SolvencyByConstruction.fixed_claims_exceed`,
`default_iff`, Stage 272). No landed stage joins these into a system
question: given buffers, exposures between nodes, liquid reserves against
withdrawal demand, fire-sale discounts and supply-chain input shares, when
does a local loss stay local, when does it cascade node by node, when is an
institution solvent but illiquid, what does forced selling do to solvency,
and which containment lever -- buffer, exposure cap, reserve pool -- stops
propagation at exactly which threshold? This stage builds that join.

The restricted layer is a three-node chain. An initial loss hits node one;
each node's distress is its incoming loss above its capital buffer, and the
loss transmitted to the next node is the distress capped by the exposure
claim between them. Alongside the chain sit a liquidity block (liquid
reserve, withdrawal demand, illiquid assets, liabilities, a fire-sale
discount and sale quantity, a linear price-impact coefficient), a
supply-chain block (downstream capacity and input share against upstream
output), and a propagation rate for repeated feedback rounds.

**Results.**

* `cascade_containment_threshold`: distress at node one is positive exactly
  when the initial loss exceeds the first buffer, and if the loss is within
  the first buffer every transmitted loss and every distress in the chain
  is zero: the crisis stays local exactly there.
* `cascade_propagation_thresholds`: node two is distressed exactly when the
  transmitted loss exceeds its buffer; when exposures do not bind, distress
  at node two is the initial loss above the first two buffers and distress
  at node three is the initial loss above all three buffers, so buffers in
  series add. Node three is distressed exactly when the second transmitted
  loss exceeds the third buffer.
* `exposure_cap_containment`: capping the first exposure at or below the
  second buffer stops the cascade at node two whatever the initial loss,
  and capping the second exposure at or below the third buffer stops it at
  node three whatever arrives. Exposure caps contain independently of loss
  size; buffers contain only up to their size.
* `gross_amplification_bounds`: transmitted losses never exceed the distress
  that generates them nor the exposure that caps them, gross transmitted
  loss is at most the sum of the two exposures, distress is non-negative at
  every node, and every distress and transmitted loss is monotone in the
  initial loss: a larger initial shock never produces a smaller cascade.
* `liquidity_crisis_threshold`: the liquidity gap is positive exactly when
  withdrawal demand exceeds liquid reserve plus fire-sale proceeds, and
  zero exactly when it does not; proceeds fall as the discount rises; at a
  discount below one, a sale quantity covers withdrawals exactly when it is
  at least the shortfall over one minus the discount.
* `fire_sale_feedback`: selling at a discount loses exactly the discount
  times the quantity sold, net worth after the sale is net worth before
  minus that loss, and the sale destroys solvency exactly when the loss
  exceeds prior net worth; under linear price impact the realised price
  falls in quantity sold, proceeds are quantity times realised price, and
  the impact loss is the impact coefficient times quantity squared.
* `supply_chain_propagation`: downstream output is monotone in upstream
  output; when the input share of upstream output is within capacity,
  downstream output is exactly that share and an upstream shock transmits
  in exact proportion through one link and through two links in series;
  when capacity binds, downstream output is capacity and the upstream shock
  is absorbed; zero upstream output gives zero downstream output.
* `ownership_vs_debt_links`: a debt link pays the face claim capped by
  receipts and falls short exactly when receipts are below the face; an
  ownership link pays the share of receipts, always between zero and
  receipts at a share in the unit interval, and positive whenever share and
  receipts are positive. The loss travels under both; only under debt does
  it travel as a default event.
* `containment_policy_comparison`: raising a buffer by any amount reduces
  shortfall to the old shortfall minus the increase, floored at zero, so a
  buffer increase at least the shortfall eliminates distress exactly; a
  reserve pool covers one node's loss exactly when the loss is within the
  pool and two equal losses exactly when twice the loss is within the pool.
* `feedback_rounds_bound`: repeated feedback at propagation rate below one
  gives three-round gross loss the initial loss times one plus the rate
  plus its square, strictly below the initial loss over one minus the rate,
  and gross loss grows in the propagation rate.
* `systemic_crisis_and_contagion` (headline): containment within the first
  buffer, buffer addition along an uncapped chain, exposure-cap containment
  at any loss size, monotonicity of the cascade in the initial loss, the
  liquidity gap threshold, fire-sale solvency destruction exactly past net
  worth, proportional supply-chain transmission, and the ownership link
  inside receipts against the debt link short exactly below face.
* `local_solvency_not_system_NEGATIVE` (NEGATIVE): in the witness every
  buffer exceeds a common idiosyncratic loss, yet the initial loss
  distresses all three nodes in sequence. Node-by-node solvency checks do
  not certify the system; the cascade is a property of buffers against
  transmitted losses, not against own losses.
* `solvent_but_illiquid_NEGATIVE` (NEGATIVE): the witness institution has
  strictly positive net worth and a strictly positive liquidity gap at the
  same time. Solvency does not imply liquidity, and a liquidity crisis
  needs no insolvency anywhere.
* `reserve_pool_aggregate_NEGATIVE` (NEGATIVE): a pool that covers either
  node's loss alone need not cover both together; at pool `50` and loss
  `40` each single loss is covered and the pair is short by `30`. Mutual
  insurance sized for idiosyncratic distress is not sized for systemic
  distress.
* `cited_contagion_legs`: landed legs cited whole -- the one-link contagion
  condition and ownership payments never defaulting (Stage 809), debt
  cut-off and ownership reaching downstream (Stage 1076), fixed claims
  above output not all payable (Stage 272).
* `witness_concrete`: initial loss `50`, buffers `20`, `15`, `10`,
  exposures `100` and `100`: distress `30`, `15`, `5`, transmitted `30` and
  `15`; liquid reserve `10`, withdrawals `60`, illiquid assets `100`,
  liabilities `90`, net worth `20`, discount `1 / 2`, sale `40`, proceeds
  `20`, liquid resources `30`, gap `30`, fire-sale loss `20`; upstream
  output `120` shocked to `60`, input shares `1 / 2` and `1 / 2`,
  capacities `80` and `100`: downstream output `60` to `30`, then `30` to
  `15`; propagation rate `1 / 2`: three-round gross loss `175 / 2` below
  the bound `100`.

**Supplied:** initial loss, three capital buffers, two exposures, liquid
reserve, withdrawal demand, illiquid assets, liabilities, fire-sale
discount, sale quantity, price-impact coefficient, two supply capacities,
two input shares, upstream outputs, propagation rate.
**Derived:** distress and transmitted loss at each node, containment and
propagation thresholds, buffer addition along the chain, exposure-cap
containment, amplification bounds and monotonicity, the liquidity gap and
its threshold, fire-sale and price-impact losses, supply-chain transmission
and absorption, ownership against debt link behaviour, buffer-increase and
reserve-pool arithmetic, the feedback bound, and all three NEGATIVEs.

**Built on.** `DebtCascade` (809), `SupplyChainRisk` (1076),
`SolvencyByConstruction` (272), cited as proved there, not re-derived.
Neighbouring Milestone 16 stages 1392, 1393 and 1395--1396 are prose-cited
only, not imported.

**Status: PARTIAL.** The cascade arithmetic is complete as stated for a
three-node chain with capped exposures, one liquidity block and two supply
links. Not yet joined: general networks with cycles of claims and clearing
payments, endogenous exposures and buffer choice, withdrawal demand
responding to distress (runs as equilibrium), price impact feeding back
into other nodes' buffers, supply chains with substitution and inventories,
default costs and deadweight loss in distress, public backstops and
stabilisation (1395), recovery dynamics after the cascade (1396), join to
landed GE.

**Not claimed.** Containment thresholds are accounting boundaries at
supplied buffers and exposures, not predictions that any real system is
safe; distress here is shortfall arithmetic, not a legal default or a
welfare measure; the liquidity block does not model why withdrawals arrive;
no number about any real institution, market or crisis.
-/

namespace SystemicCrisisAndContagion

noncomputable section

/-- A three-node chain with a liquidity block and a supply-chain block.
Each field on its own line with its own type. -/
structure CrisisSystem where
  initialLoss : ℝ
  buffer1 : ℝ
  buffer2 : ℝ
  buffer3 : ℝ
  exposure12 : ℝ
  exposure23 : ℝ
  liquidReserve : ℝ
  withdrawalDemand : ℝ
  illiquidAssets : ℝ
  liabilities : ℝ
  fireSaleDiscount : ℝ
  saleQuantity : ℝ
  priceImpact : ℝ
  supplyCapacity2 : ℝ
  supplyCapacity3 : ℝ
  inputShare2 : ℝ
  inputShare3 : ℝ
  upstreamOutput : ℝ
  shockedUpstreamOutput : ℝ
  propagationRate : ℝ

#print axioms SystemicCrisisAndContagion.CrisisSystem

/-- Shortfall of a loss against a buffer: the part of the loss the buffer
does not absorb. -/
def shortfall (buffer : ℝ) (loss : ℝ) : ℝ :=
  max (loss - buffer) 0

#print axioms SystemicCrisisAndContagion.shortfall

/-- Distress at node one at a given initial loss. -/
def distress1 (c : CrisisSystem) (loss : ℝ) : ℝ :=
  shortfall c.buffer1 loss

#print axioms SystemicCrisisAndContagion.distress1

/-- Loss transmitted from node one to node two: node-one distress capped
by the exposure between them. -/
def transmitted12 (c : CrisisSystem) (loss : ℝ) : ℝ :=
  min c.exposure12 (distress1 c loss)

#print axioms SystemicCrisisAndContagion.transmitted12

/-- Distress at node two at a given initial loss. -/
def distress2 (c : CrisisSystem) (loss : ℝ) : ℝ :=
  shortfall c.buffer2 (transmitted12 c loss)

#print axioms SystemicCrisisAndContagion.distress2

/-- Loss transmitted from node two to node three. -/
def transmitted23 (c : CrisisSystem) (loss : ℝ) : ℝ :=
  min c.exposure23 (distress2 c loss)

#print axioms SystemicCrisisAndContagion.transmitted23

/-- Distress at node three at a given initial loss. -/
def distress3 (c : CrisisSystem) (loss : ℝ) : ℝ :=
  shortfall c.buffer3 (transmitted23 c loss)

#print axioms SystemicCrisisAndContagion.distress3

/-- Net worth: liquid reserve plus illiquid assets minus liabilities. -/
def netWorth (c : CrisisSystem) : ℝ :=
  c.liquidReserve + c.illiquidAssets - c.liabilities

#print axioms SystemicCrisisAndContagion.netWorth

/-- Fire-sale proceeds from the sale quantity at the supplied discount. -/
def fireSaleProceeds (c : CrisisSystem) : ℝ :=
  (1 - c.fireSaleDiscount) * c.saleQuantity

#print axioms SystemicCrisisAndContagion.fireSaleProceeds

/-- Liquid resources: reserve plus fire-sale proceeds. -/
def liquidResources (c : CrisisSystem) : ℝ :=
  c.liquidReserve + fireSaleProceeds c

#print axioms SystemicCrisisAndContagion.liquidResources

/-- Liquidity gap: withdrawal demand above liquid resources, floored at
zero. -/
def liquidityGap (c : CrisisSystem) : ℝ :=
  max (c.withdrawalDemand - liquidResources c) 0

#print axioms SystemicCrisisAndContagion.liquidityGap

/-- Fire-sale loss: discount times quantity sold. -/
def fireSaleLoss (c : CrisisSystem) : ℝ :=
  c.fireSaleDiscount * c.saleQuantity

#print axioms SystemicCrisisAndContagion.fireSaleLoss

/-- Downstream output: capacity capped against the input share of upstream
output. -/
def downstreamOutput (capacity : ℝ) (share : ℝ) (upstream : ℝ) : ℝ :=
  min capacity (share * upstream)

#print axioms SystemicCrisisAndContagion.downstreamOutput

/-- Three-round gross loss under repeated feedback at the propagation
rate. -/
def feedbackGrossLoss (c : CrisisSystem) : ℝ :=
  c.initialLoss * (1 + c.propagationRate + c.propagationRate ^ 2)

#print axioms SystemicCrisisAndContagion.feedbackGrossLoss

/-- The concrete witness system. -/
def witnessSystem : CrisisSystem where
  initialLoss := 50
  buffer1 := 20
  buffer2 := 15
  buffer3 := 10
  exposure12 := 100
  exposure23 := 100
  liquidReserve := 10
  withdrawalDemand := 60
  illiquidAssets := 100
  liabilities := 90
  fireSaleDiscount := 1 / 2
  saleQuantity := 40
  priceImpact := 1 / 80
  supplyCapacity2 := 80
  supplyCapacity3 := 100
  inputShare2 := 1 / 2
  inputShare3 := 1 / 2
  upstreamOutput := 120
  shockedUpstreamOutput := 60
  propagationRate := 1 / 2

#print axioms SystemicCrisisAndContagion.witnessSystem


/-- Shortfall arithmetic: non-negative, positive exactly past the buffer,
zero exactly within it, and the loss itself at a zero buffer. -/
theorem shortfall_arithmetic (buffer : ℝ) (loss : ℝ) :
    (0 ≤ shortfall buffer loss) ∧
    (0 < shortfall buffer loss ↔ buffer < loss) ∧
    (shortfall buffer loss = 0 ↔ loss ≤ buffer) ∧
    (shortfall 0 loss = max loss 0) ∧
    (shortfall buffer loss = loss - buffer ∨ shortfall buffer loss = 0) := by
  unfold shortfall
  refine ⟨le_max_right (loss - buffer) 0, ?_, ?_, by simp, ?_⟩
  · constructor
    · intro h
      by_contra hcon
      push Not at hcon
      rw [max_eq_right (by linarith : loss - buffer ≤ 0)] at h
      exact lt_irrefl 0 h
    · intro h
      rw [max_eq_left (by linarith : (0 : ℝ) ≤ loss - buffer)]
      linarith
  · constructor
    · intro h
      by_contra hcon
      push Not at hcon
      rw [max_eq_left (by linarith : (0 : ℝ) ≤ loss - buffer)] at h
      linarith
    · intro h
      rw [max_eq_right (by linarith : loss - buffer ≤ 0)]
  · rcases le_total 0 (loss - buffer) with h | h
    · left
      rw [max_eq_left h]
    · right
      rw [max_eq_right h]

#print axioms SystemicCrisisAndContagion.shortfall_arithmetic


/-- **Cascade containment threshold.** Node-one distress is positive
exactly when the initial loss exceeds the first buffer, and a loss within
the first buffer, at non-negative buffers and exposures, produces zero
transmitted loss and zero distress at every node: the crisis stays local
exactly there. -/
theorem cascade_containment_threshold (c : CrisisSystem) (loss : ℝ)
    (hb2 : 0 ≤ c.buffer2) (hb3 : 0 ≤ c.buffer3)
    (he12 : 0 ≤ c.exposure12) (he23 : 0 ≤ c.exposure23) :
    (0 < distress1 c loss ↔ c.buffer1 < loss) ∧
    (loss ≤ c.buffer1 →
      distress1 c loss = 0 ∧ transmitted12 c loss = 0 ∧
      distress2 c loss = 0 ∧ transmitted23 c loss = 0 ∧
      distress3 c loss = 0) := by
  refine ⟨(shortfall_arithmetic c.buffer1 loss).2.1, ?_⟩
  intro hle
  have hd1 : distress1 c loss = 0 :=
    (shortfall_arithmetic c.buffer1 loss).2.2.1.2 hle
  have ht12 : transmitted12 c loss = 0 := by
    unfold transmitted12
    rw [hd1]
    exact min_eq_right he12
  have hd2 : distress2 c loss = 0 := by
    unfold distress2
    rw [ht12]
    exact (shortfall_arithmetic c.buffer2 0).2.2.1.2 hb2
  have ht23 : transmitted23 c loss = 0 := by
    unfold transmitted23
    rw [hd2]
    exact min_eq_right he23
  have hd3 : distress3 c loss = 0 := by
    unfold distress3
    rw [ht23]
    exact (shortfall_arithmetic c.buffer3 0).2.2.1.2 hb3
  exact ⟨hd1, ht12, hd2, ht23, hd3⟩

#print axioms SystemicCrisisAndContagion.cascade_containment_threshold

/-- **Cascade propagation thresholds.** Node two is distressed exactly when
the transmitted loss exceeds its buffer and node three exactly when the
second transmitted loss exceeds its buffer; when exposures do not bind,
distress at node two is the shortfall of the loss against the first two
buffers together and distress at node three is the shortfall against all
three buffers: buffers in series add. -/
theorem cascade_propagation_thresholds (c : CrisisSystem) (loss : ℝ)
    (_hb1 : 0 ≤ c.buffer1) (hb2 : 0 ≤ c.buffer2) (hb3 : 0 ≤ c.buffer3) :
    (0 < distress2 c loss ↔ c.buffer2 < transmitted12 c loss) ∧
    (0 < distress3 c loss ↔ c.buffer3 < transmitted23 c loss) ∧
    (distress1 c loss ≤ c.exposure12 →
      distress2 c loss = shortfall (c.buffer1 + c.buffer2) loss) ∧
    (distress1 c loss ≤ c.exposure12 → distress2 c loss ≤ c.exposure23 →
      distress3 c loss = shortfall (c.buffer1 + c.buffer2 + c.buffer3) loss) := by
  have hdist2 : distress1 c loss ≤ c.exposure12 →
      distress2 c loss = shortfall (c.buffer1 + c.buffer2) loss := by
    intro hcap
    have hmin : transmitted12 c loss = distress1 c loss :=
      min_eq_right hcap
    unfold distress2
    rw [hmin]
    unfold distress1 shortfall
    rcases le_total loss c.buffer1 with h | h
    · rw [max_eq_right (by linarith : loss - c.buffer1 ≤ 0),
        max_eq_right (by linarith : (0 : ℝ) - c.buffer2 ≤ 0),
        max_eq_right (by linarith : loss - (c.buffer1 + c.buffer2) ≤ 0)]
    · rw [max_eq_left (by linarith : (0 : ℝ) ≤ loss - c.buffer1)]
      rcases le_total loss (c.buffer1 + c.buffer2) with h2 | h2
      · rw [max_eq_right (by linarith : loss - c.buffer1 - c.buffer2 ≤ 0),
          max_eq_right (by linarith : loss - (c.buffer1 + c.buffer2) ≤ 0)]
      · rw [max_eq_left (by linarith : (0 : ℝ) ≤ loss - c.buffer1 - c.buffer2),
          max_eq_left (by linarith : (0 : ℝ) ≤ loss - (c.buffer1 + c.buffer2))]
        ring
  refine ⟨(shortfall_arithmetic c.buffer2 (transmitted12 c loss)).2.1,
    (shortfall_arithmetic c.buffer3 (transmitted23 c loss)).2.1, hdist2, ?_⟩
  intro hcap1 hcap2
  have hd2 : distress2 c loss = shortfall (c.buffer1 + c.buffer2) loss :=
    hdist2 hcap1
  have hmin23 : transmitted23 c loss = distress2 c loss :=
    min_eq_right hcap2
  unfold distress3
  rw [hmin23, hd2]
  unfold shortfall
  rcases le_total loss (c.buffer1 + c.buffer2) with h | h
  · rw [max_eq_right (by linarith : loss - (c.buffer1 + c.buffer2) ≤ 0),
      max_eq_right (by linarith : (0 : ℝ) - c.buffer3 ≤ 0),
      max_eq_right (by linarith :
        loss - (c.buffer1 + c.buffer2 + c.buffer3) ≤ 0)]
  · rw [max_eq_left (by linarith : (0 : ℝ) ≤ loss - (c.buffer1 + c.buffer2))]
    rcases le_total loss (c.buffer1 + c.buffer2 + c.buffer3) with h2 | h2
    · rw [max_eq_right (by linarith :
          loss - (c.buffer1 + c.buffer2) - c.buffer3 ≤ 0),
        max_eq_right (by linarith :
          loss - (c.buffer1 + c.buffer2 + c.buffer3) ≤ 0)]
    · rw [max_eq_left (by linarith :
          (0 : ℝ) ≤ loss - (c.buffer1 + c.buffer2) - c.buffer3),
        max_eq_left (by linarith :
          (0 : ℝ) ≤ loss - (c.buffer1 + c.buffer2 + c.buffer3))]
      ring

#print axioms SystemicCrisisAndContagion.cascade_propagation_thresholds

/-- **Exposure-cap containment.** Capping the first exposure at or below
the second buffer stops the cascade at node two whatever the initial loss,
and capping the second exposure at or below the third buffer stops it at
node three whatever arrives. -/
theorem exposure_cap_containment (c : CrisisSystem) (loss : ℝ)
    (hb3 : 0 ≤ c.buffer3) (he23 : 0 ≤ c.exposure23) :
    (c.exposure12 ≤ c.buffer2 →
      distress2 c loss = 0 ∧ transmitted23 c loss = 0 ∧
      distress3 c loss = 0) ∧
    (c.exposure23 ≤ c.buffer3 → distress3 c loss = 0) := by
  have hcap23 : c.exposure23 ≤ c.buffer3 → distress3 c loss = 0 := by
    intro hcap
    unfold distress3 transmitted23
    exact (shortfall_arithmetic c.buffer3
      (min c.exposure23 (distress2 c loss))).2.2.1.2
      (le_trans (min_le_left c.exposure23 (distress2 c loss)) hcap)
  refine ⟨?_, hcap23⟩
  intro hcap
  have hd2 : distress2 c loss = 0 := by
    unfold distress2 transmitted12
    exact (shortfall_arithmetic c.buffer2
      (min c.exposure12 (distress1 c loss))).2.2.1.2
      (le_trans (min_le_left c.exposure12 (distress1 c loss)) hcap)
  have ht23 : transmitted23 c loss = 0 := by
    unfold transmitted23
    rw [hd2]
    exact min_eq_right he23
  have hd3 : distress3 c loss = 0 := by
    unfold distress3
    rw [ht23]
    exact (shortfall_arithmetic c.buffer3 0).2.2.1.2 hb3
  exact ⟨hd2, ht23, hd3⟩

#print axioms SystemicCrisisAndContagion.exposure_cap_containment

/-- **Gross amplification bounds and monotonicity.** Transmitted losses
never exceed the distress generating them nor the exposure capping them,
gross transmitted loss is at most the sum of the exposures at non-negative
exposures, distress is non-negative at every node, and every distress and
transmitted loss is monotone in the initial loss. -/
theorem gross_amplification_bounds (c : CrisisSystem)
    (_he12 : 0 ≤ c.exposure12) (_he23 : 0 ≤ c.exposure23) :
    (∀ loss : ℝ, transmitted12 c loss ≤ distress1 c loss) ∧
    (∀ loss : ℝ, transmitted12 c loss ≤ c.exposure12) ∧
    (∀ loss : ℝ, transmitted23 c loss ≤ distress2 c loss) ∧
    (∀ loss : ℝ, transmitted23 c loss ≤ c.exposure23) ∧
    (∀ loss : ℝ, transmitted12 c loss + transmitted23 c loss ≤
      c.exposure12 + c.exposure23) ∧
    (∀ loss : ℝ, 0 ≤ distress1 c loss ∧ 0 ≤ distress2 c loss ∧
      0 ≤ distress3 c loss) ∧
    (∀ loss₁ : ℝ, ∀ loss₂ : ℝ, loss₁ ≤ loss₂ →
      distress1 c loss₁ ≤ distress1 c loss₂ ∧
      transmitted12 c loss₁ ≤ transmitted12 c loss₂ ∧
      distress2 c loss₁ ≤ distress2 c loss₂ ∧
      transmitted23 c loss₁ ≤ transmitted23 c loss₂ ∧
      distress3 c loss₁ ≤ distress3 c loss₂) := by
  have hshort : ∀ b : ℝ, ∀ x : ℝ, ∀ y : ℝ, x ≤ y →
      shortfall b x ≤ shortfall b y := by
    intro b x y hxy
    unfold shortfall
    exact max_le_max (by linarith) le_rfl
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro loss
    unfold transmitted12
    exact min_le_right c.exposure12 (distress1 c loss)
  · intro loss
    unfold transmitted12
    exact min_le_left c.exposure12 (distress1 c loss)
  · intro loss
    unfold transmitted23
    exact min_le_right c.exposure23 (distress2 c loss)
  · intro loss
    unfold transmitted23
    exact min_le_left c.exposure23 (distress2 c loss)
  · intro loss
    have h1 : transmitted12 c loss ≤ c.exposure12 :=
      min_le_left c.exposure12 (distress1 c loss)
    have h2 : transmitted23 c loss ≤ c.exposure23 :=
      min_le_left c.exposure23 (distress2 c loss)
    linarith
  · intro loss
    exact ⟨(shortfall_arithmetic c.buffer1 loss).1,
      (shortfall_arithmetic c.buffer2 (transmitted12 c loss)).1,
      (shortfall_arithmetic c.buffer3 (transmitted23 c loss)).1⟩
  · intro loss₁ loss₂ hle
    have hd1 : distress1 c loss₁ ≤ distress1 c loss₂ :=
      hshort c.buffer1 loss₁ loss₂ hle
    have ht12 : transmitted12 c loss₁ ≤ transmitted12 c loss₂ :=
      min_le_min le_rfl hd1
    have hd2 : distress2 c loss₁ ≤ distress2 c loss₂ :=
      hshort c.buffer2 (transmitted12 c loss₁) (transmitted12 c loss₂) ht12
    have ht23 : transmitted23 c loss₁ ≤ transmitted23 c loss₂ :=
      min_le_min le_rfl hd2
    have hd3 : distress3 c loss₁ ≤ distress3 c loss₂ :=
      hshort c.buffer3 (transmitted23 c loss₁) (transmitted23 c loss₂) ht23
    exact ⟨hd1, ht12, hd2, ht23, hd3⟩

#print axioms SystemicCrisisAndContagion.gross_amplification_bounds

/-- **Liquidity crisis threshold.** The liquidity gap is positive exactly
when withdrawal demand exceeds liquid resources and zero exactly when it
does not; a larger discount means smaller proceeds at non-negative sale
quantity; at a discount below one, a sale quantity covers withdrawals
exactly when it is at least the shortfall over one minus the discount. -/
theorem liquidity_crisis_threshold (c : CrisisSystem) :
    (0 < liquidityGap c ↔ liquidResources c < c.withdrawalDemand) ∧
    (liquidityGap c = 0 ↔ c.withdrawalDemand ≤ liquidResources c) ∧
    (∀ d₁ : ℝ, ∀ d₂ : ℝ, d₁ ≤ d₂ → 0 ≤ c.saleQuantity →
      (1 - d₂) * c.saleQuantity ≤ (1 - d₁) * c.saleQuantity) ∧
    (c.fireSaleDiscount < 1 →
      (c.withdrawalDemand ≤ c.liquidReserve +
          (1 - c.fireSaleDiscount) * c.saleQuantity ↔
        (c.withdrawalDemand - c.liquidReserve) /
            (1 - c.fireSaleDiscount) ≤ c.saleQuantity)) := by
  have hgap : liquidityGap c =
      shortfall (liquidResources c) c.withdrawalDemand := rfl
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hgap]
    exact (shortfall_arithmetic (liquidResources c) c.withdrawalDemand).2.1
  · rw [hgap]
    exact (shortfall_arithmetic (liquidResources c) c.withdrawalDemand).2.2.1
  · intro d₁ d₂ hd hq
    nlinarith [mul_nonneg (show (0 : ℝ) ≤ d₂ - d₁ by linarith) hq]
  · intro hd
    have hpos : (0 : ℝ) < 1 - c.fireSaleDiscount := by linarith
    rw [div_le_iff₀ hpos]
    constructor <;> intro h <;> linarith

#print axioms SystemicCrisisAndContagion.liquidity_crisis_threshold

/-- **Fire-sale feedback.** Proceeds plus loss recover the quantity sold;
net worth after recognising the fire-sale loss is net worth minus the loss,
negative exactly when the loss exceeds net worth; under linear price
impact the realised price falls in quantity, proceeds are quantity times
realised price, and the impact loss is impact times quantity squared. -/
theorem fire_sale_feedback (c : CrisisSystem) :
    (fireSaleProceeds c + fireSaleLoss c = c.saleQuantity) ∧
    (netWorth c - fireSaleLoss c < 0 ↔ fireSaleLoss c > netWorth c) ∧
    (∀ q₁ : ℝ, ∀ q₂ : ℝ, q₁ ≤ q₂ → 0 ≤ c.priceImpact →
      1 - c.priceImpact * q₂ ≤ 1 - c.priceImpact * q₁) ∧
    (∀ q : ℝ, q - q * (1 - c.priceImpact * q) = c.priceImpact * q ^ 2) ∧
    (∀ q : ℝ, 0 ≤ c.priceImpact → 0 ≤ c.priceImpact * q ^ 2) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · unfold fireSaleProceeds fireSaleLoss
    ring
  · constructor <;> intro h <;> linarith
  · intro q₁ q₂ hq himp
    nlinarith [mul_nonneg himp (show (0 : ℝ) ≤ q₂ - q₁ by linarith)]
  · intro q
    ring
  · intro q himp
    exact mul_nonneg himp (sq_nonneg q)

#print axioms SystemicCrisisAndContagion.fire_sale_feedback

/-- **Supply-chain propagation.** Downstream output is monotone in upstream
output at a non-negative input share; within capacity it is exactly the
input share of upstream output and an upstream shock transmits in exact
proportion through one link and two links in series; when capacity binds
it is capacity and the shock is absorbed; zero upstream output gives zero
downstream output at non-negative capacity. -/
theorem supply_chain_propagation (c : CrisisSystem) :
    (∀ cap : ℝ, ∀ share : ℝ, ∀ u₁ : ℝ, ∀ u₂ : ℝ,
      0 ≤ share → u₁ ≤ u₂ →
      downstreamOutput cap share u₁ ≤ downstreamOutput cap share u₂) ∧
    (∀ cap : ℝ, ∀ share : ℝ, ∀ u : ℝ, share * u ≤ cap →
      downstreamOutput cap share u = share * u) ∧
    (∀ cap : ℝ, ∀ share : ℝ, ∀ u : ℝ, cap ≤ share * u →
      downstreamOutput cap share u = cap) ∧
    (c.inputShare2 * c.upstreamOutput ≤ c.supplyCapacity2 →
      c.inputShare2 * c.shockedUpstreamOutput ≤ c.supplyCapacity2 →
      downstreamOutput c.supplyCapacity2 c.inputShare2 c.upstreamOutput -
          downstreamOutput c.supplyCapacity2 c.inputShare2
            c.shockedUpstreamOutput =
        c.inputShare2 * (c.upstreamOutput - c.shockedUpstreamOutput)) ∧
    (c.inputShare2 * c.upstreamOutput ≤ c.supplyCapacity2 →
      c.inputShare3 * (c.inputShare2 * c.upstreamOutput) ≤
        c.supplyCapacity3 →
      downstreamOutput c.supplyCapacity3 c.inputShare3
          (downstreamOutput c.supplyCapacity2 c.inputShare2
            c.upstreamOutput) =
        c.inputShare3 * (c.inputShare2 * c.upstreamOutput)) ∧
    (∀ cap : ℝ, ∀ share : ℝ, 0 ≤ cap →
      downstreamOutput cap share 0 = 0) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro cap share u₁ u₂ hshare hu
    unfold downstreamOutput
    exact min_le_min le_rfl (mul_le_mul_of_nonneg_left hu hshare)
  · intro cap share u hcap
    unfold downstreamOutput
    exact min_eq_right hcap
  · intro cap share u hcap
    unfold downstreamOutput
    exact min_eq_left hcap
  · intro h1 h2
    unfold downstreamOutput
    rw [min_eq_right h1, min_eq_right h2]
    ring
  · intro h1 h2
    unfold downstreamOutput
    rw [min_eq_right h1, min_eq_right h2]
  · intro cap share hcap
    unfold downstreamOutput
    rw [mul_zero]
    exact min_eq_right hcap

#print axioms SystemicCrisisAndContagion.supply_chain_propagation

/-- **Ownership against debt links.** A debt link pays the face claim
capped by receipts and falls short of face exactly when receipts are below
face; an ownership link pays the share of receipts, between zero and
receipts at a share in the unit interval and non-negative receipts, and
positive whenever share and receipts are positive. -/
theorem ownership_vs_debt_links :
    (∀ face : ℝ, ∀ receipts : ℝ,
      min face receipts < face ↔ receipts < face) ∧
    (∀ face : ℝ, ∀ receipts : ℝ, face ≤ receipts →
      min face receipts = face) ∧
    (∀ share : ℝ, ∀ receipts : ℝ,
      0 ≤ share → share ≤ 1 → 0 ≤ receipts →
      0 ≤ share * receipts ∧ share * receipts ≤ receipts) ∧
    (∀ share : ℝ, ∀ receipts : ℝ,
      0 < share → 0 < receipts → 0 < share * receipts) ∧
    (∀ share : ℝ, ∀ receipts₁ : ℝ, ∀ receipts₂ : ℝ,
      0 ≤ share → receipts₁ ≤ receipts₂ →
      share * receipts₁ ≤ share * receipts₂) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro face receipts
    constructor
    · intro h
      by_contra hcon
      push Not at hcon
      rw [min_eq_left hcon] at h
      exact lt_irrefl face h
    · intro h
      rw [min_eq_right h.le]
      exact h
  · intro face receipts h
    exact min_eq_left h
  · intro share receipts h0 h1 hrec
    exact ⟨mul_nonneg h0 hrec,
      by nlinarith [mul_nonneg (show (0 : ℝ) ≤ 1 - share by linarith) hrec]⟩
  · intro share receipts hshare hrec
    exact mul_pos hshare hrec
  · intro share receipts₁ receipts₂ hshare hle
    exact mul_le_mul_of_nonneg_left hle hshare

#print axioms SystemicCrisisAndContagion.ownership_vs_debt_links


/-- **Containment policy comparison.** Raising a buffer by a non-negative
amount leaves shortfall equal to the old shortfall minus the increase,
floored at zero, so an increase at least the shortfall eliminates distress
exactly and a smaller increase reduces it by exactly the increase; a
reserve pool leaves no shortfall on one loss exactly when the loss is
within the pool, and covers two equal losses exactly when twice the loss
is within the pool. -/
theorem containment_policy_comparison :
    (∀ buffer : ℝ, ∀ loss : ℝ, ∀ increase : ℝ, 0 ≤ increase →
      shortfall (buffer + increase) loss =
        max (shortfall buffer loss - increase) 0) ∧
    (∀ buffer : ℝ, ∀ loss : ℝ, ∀ increase : ℝ, 0 ≤ increase →
      shortfall buffer loss ≤ increase →
      shortfall (buffer + increase) loss = 0) ∧
    (∀ buffer : ℝ, ∀ loss : ℝ, ∀ increase : ℝ, 0 ≤ increase →
      increase < shortfall buffer loss →
      shortfall (buffer + increase) loss =
        shortfall buffer loss - increase) ∧
    (∀ pool : ℝ, ∀ loss : ℝ,
      shortfall pool loss = 0 ↔ loss ≤ pool) ∧
    (∀ pool : ℝ, ∀ loss : ℝ,
      loss + loss ≤ pool ↔ 2 * loss ≤ pool) ∧
    (∀ pool : ℝ, ∀ loss : ℝ,
      pool < 2 * loss → loss ≤ pool → ¬ (loss + loss ≤ pool)) := by
  have hraise : ∀ buffer : ℝ, ∀ loss : ℝ, ∀ increase : ℝ, 0 ≤ increase →
      shortfall (buffer + increase) loss =
        max (shortfall buffer loss - increase) 0 := by
    intro buffer loss increase hinc
    unfold shortfall
    rcases le_total loss buffer with h | h
    · rw [max_eq_right (by linarith : loss - buffer ≤ 0),
        max_eq_right (by linarith : loss - (buffer + increase) ≤ 0),
        max_eq_right (by linarith : (0 : ℝ) - increase ≤ 0)]
    · rw [max_eq_left (by linarith : (0 : ℝ) ≤ loss - buffer)]
      rcases le_total loss (buffer + increase) with h2 | h2
      · rw [max_eq_right (by linarith : loss - (buffer + increase) ≤ 0),
          max_eq_right (by linarith : loss - buffer - increase ≤ 0)]
      · rw [max_eq_left (by linarith : (0 : ℝ) ≤ loss - (buffer + increase)),
          max_eq_left (by linarith : (0 : ℝ) ≤ loss - buffer - increase)]
        ring
  refine ⟨hraise, ?_, ?_, ?_, ?_, ?_⟩
  · intro buffer loss increase hinc hle
    rw [hraise buffer loss increase hinc,
      max_eq_right (by linarith : shortfall buffer loss - increase ≤ 0)]
  · intro buffer loss increase hinc hlt
    rw [hraise buffer loss increase hinc,
      max_eq_left (by linarith : (0 : ℝ) ≤ shortfall buffer loss - increase)]
  · intro pool loss
    exact (shortfall_arithmetic pool loss).2.2.1
  · intro pool loss
    constructor <;> intro h <;> linarith
  · intro pool loss h1 h2 hboth
    linarith

#print axioms SystemicCrisisAndContagion.containment_policy_comparison

/-- **Feedback rounds bound.** At a propagation rate in the unit interval
and a non-negative initial loss, three-round gross loss is the initial
loss times one plus the rate plus its square, at least the initial loss,
strictly below the initial loss over one minus the rate when the rate is
below one and the loss positive, and gross loss is monotone in the rate. -/
theorem feedback_rounds_bound (c : CrisisSystem)
    (hloss : 0 ≤ c.initialLoss)
    (hrate0 : 0 ≤ c.propagationRate) (hrate1 : c.propagationRate < 1) :
    (feedbackGrossLoss c =
      c.initialLoss + c.propagationRate * c.initialLoss +
        c.propagationRate ^ 2 * c.initialLoss) ∧
    (c.initialLoss ≤ feedbackGrossLoss c) ∧
    (0 < c.initialLoss → 0 < c.propagationRate →
      feedbackGrossLoss c < c.initialLoss / (1 - c.propagationRate)) ∧
    (∀ rate₁ : ℝ, ∀ rate₂ : ℝ, 0 ≤ rate₁ → rate₁ ≤ rate₂ →
      c.initialLoss * (1 + rate₁ + rate₁ ^ 2) ≤
        c.initialLoss * (1 + rate₂ + rate₂ ^ 2)) := by
  refine ⟨by unfold feedbackGrossLoss; ring, ?_, ?_, ?_⟩
  · unfold feedbackGrossLoss
    nlinarith [mul_nonneg hloss hrate0,
      mul_nonneg hloss (sq_nonneg c.propagationRate)]
  · intro hpos hrpos
    unfold feedbackGrossLoss
    rw [lt_div_iff₀ (by linarith : (0 : ℝ) < 1 - c.propagationRate)]
    nlinarith [mul_pos hpos (pow_pos hrpos 3)]
  · intro rate₁ rate₂ hr1 hrle
    apply mul_le_mul_of_nonneg_left _ hloss
    nlinarith [mul_nonneg (show (0 : ℝ) ≤ rate₂ - rate₁ by linarith)
      (show (0 : ℝ) ≤ rate₂ + rate₁ by linarith)]

#print axioms SystemicCrisisAndContagion.feedback_rounds_bound

/-- **Headline: systemic crisis and contagion.** A loss within the first
buffer distresses no node; uncapped distress at node three is the shortfall
against all three buffers; an exposure cap at the next buffer contains at
any loss size; the cascade is monotone in the initial loss; the liquidity
gap is positive exactly past liquid resources; a fire sale destroys
solvency exactly when its loss exceeds net worth; supply shocks transmit in
exact proportion within capacity; the debt link falls short exactly below
face while the ownership link stays inside receipts. -/
theorem systemic_crisis_and_contagion (c : CrisisSystem)
    (hb1 : 0 ≤ c.buffer1) (hb2 : 0 ≤ c.buffer2) (hb3 : 0 ≤ c.buffer3)
    (he12 : 0 ≤ c.exposure12) (he23 : 0 ≤ c.exposure23) :
    (c.initialLoss ≤ c.buffer1 →
      distress1 c c.initialLoss = 0 ∧ distress2 c c.initialLoss = 0 ∧
      distress3 c c.initialLoss = 0) ∧
    (distress1 c c.initialLoss ≤ c.exposure12 →
      distress2 c c.initialLoss ≤ c.exposure23 →
      distress3 c c.initialLoss =
        shortfall (c.buffer1 + c.buffer2 + c.buffer3) c.initialLoss) ∧
    (c.exposure12 ≤ c.buffer2 → distress2 c c.initialLoss = 0) ∧
    (∀ loss₁ : ℝ, ∀ loss₂ : ℝ, loss₁ ≤ loss₂ →
      distress3 c loss₁ ≤ distress3 c loss₂) ∧
    (0 < liquidityGap c ↔ liquidResources c < c.withdrawalDemand) ∧
    (netWorth c - fireSaleLoss c < 0 ↔ fireSaleLoss c > netWorth c) ∧
    (c.inputShare2 * c.upstreamOutput ≤ c.supplyCapacity2 →
      c.inputShare2 * c.shockedUpstreamOutput ≤ c.supplyCapacity2 →
      downstreamOutput c.supplyCapacity2 c.inputShare2 c.upstreamOutput -
          downstreamOutput c.supplyCapacity2 c.inputShare2
            c.shockedUpstreamOutput =
        c.inputShare2 * (c.upstreamOutput - c.shockedUpstreamOutput)) ∧
    (∀ face : ℝ, ∀ receipts : ℝ,
      min face receipts < face ↔ receipts < face) ∧
    (∀ share : ℝ, ∀ receipts : ℝ,
      0 ≤ share → share ≤ 1 → 0 ≤ receipts →
      share * receipts ≤ receipts) := by
  have hcontain := cascade_containment_threshold c c.initialLoss hb2 hb3 he12 he23
  have hprop := cascade_propagation_thresholds c c.initialLoss hb1 hb2 hb3
  have hcap := exposure_cap_containment c c.initialLoss hb3 he23
  have hamp := gross_amplification_bounds c he12 he23
  have hliq := liquidity_crisis_threshold c
  have hfire := fire_sale_feedback c
  have hsupply := supply_chain_propagation c
  have hlinks := ownership_vs_debt_links
  refine ⟨?_, hprop.2.2.2, ?_, ?_, hliq.1, hfire.2.1, hsupply.2.2.2.1,
    hlinks.1, ?_⟩
  · intro hle
    have h := hcontain.2 hle
    exact ⟨h.1, h.2.2.1, h.2.2.2.2⟩
  · intro hcap12
    exact (hcap.1 hcap12).1
  · intro loss₁ loss₂ hle
    exact (hamp.2.2.2.2.2.2 loss₁ loss₂ hle).2.2.2.2
  · intro share receipts h0 h1 hrec
    exact (hlinks.2.2.1 share receipts h0 h1 hrec).2

#print axioms SystemicCrisisAndContagion.systemic_crisis_and_contagion

/-- **NEGATIVE: local solvency is not system solvency.** Every witness
buffer exceeds a common idiosyncratic loss of `9`, yet the initial loss
distresses all three nodes in sequence, with distress `30`, `15` and `5`. -/
theorem local_solvency_not_system_NEGATIVE :
    (9 < witnessSystem.buffer1 ∧ 9 < witnessSystem.buffer2 ∧
      9 < witnessSystem.buffer3) ∧
    (distress1 witnessSystem witnessSystem.initialLoss = 30) ∧
    (transmitted12 witnessSystem witnessSystem.initialLoss = 30) ∧
    (distress2 witnessSystem witnessSystem.initialLoss = 15) ∧
    (transmitted23 witnessSystem witnessSystem.initialLoss = 15) ∧
    (distress3 witnessSystem witnessSystem.initialLoss = 5) ∧
    (0 < distress3 witnessSystem witnessSystem.initialLoss) := by
  norm_num [distress1, transmitted12, distress2, transmitted23, distress3,
    shortfall, witnessSystem]

#print axioms SystemicCrisisAndContagion.local_solvency_not_system_NEGATIVE

/-- **NEGATIVE: solvent but illiquid.** The witness institution has net
worth `20` and liquidity gap `30` at the same time: solvency does not imply
liquidity. -/
theorem solvent_but_illiquid_NEGATIVE :
    (netWorth witnessSystem = 20) ∧
    (0 < netWorth witnessSystem) ∧
    (liquidResources witnessSystem = 30) ∧
    (liquidityGap witnessSystem = 30) ∧
    (0 < liquidityGap witnessSystem) ∧
    (fireSaleLoss witnessSystem = 20) ∧
    (netWorth witnessSystem - fireSaleLoss witnessSystem = 0) := by
  norm_num [netWorth, liquidResources, fireSaleProceeds, liquidityGap,
    fireSaleLoss, witnessSystem]

#print axioms SystemicCrisisAndContagion.solvent_but_illiquid_NEGATIVE

/-- **NEGATIVE: a pool sized for one distress is not sized for systemic
distress.** At pool `50` and loss `40` each single loss is covered with no
shortfall, the two together exceed the pool, and the uncovered part is
`30`. -/
theorem reserve_pool_aggregate_NEGATIVE :
    (shortfall 50 40 = 0) ∧
    ((40 : ℝ) ≤ 50) ∧
    (¬ ((40 : ℝ) + 40 ≤ 50)) ∧
    (shortfall 50 (40 + 40) = 30) ∧
    (∀ pool : ℝ, ∀ loss : ℝ, loss ≤ pool → pool < 2 * loss →
      shortfall pool loss = 0 ∧ 0 < shortfall pool (loss + loss)) := by
  refine ⟨by norm_num [shortfall], by norm_num, by norm_num,
    by norm_num [shortfall], ?_⟩
  intro pool loss hsingle hpair
  exact ⟨(shortfall_arithmetic pool loss).2.2.1.2 hsingle,
    (shortfall_arithmetic pool (loss + loss)).2.1.2 (by linarith)⟩

#print axioms SystemicCrisisAndContagion.reserve_pool_aggregate_NEGATIVE

/-- **Cited landed legs.** Stage 809: the one-link contagion condition --
downstream default exactly when the upstream shortfall exceeds downstream
slack -- and ownership payments never defaulting. Stage 1076: a debt
shortfall passed to the next creditor, and ownership payments reaching
every downstream enterprise. Stage 272: fixed claims totalling more than
output cannot all be paid. -/
theorem cited_contagion_legs :
    (∀ P : ℝ, ∀ R1 : ℝ, ∀ Y2 : ℝ, ∀ D2 : ℝ,
      Y2 + min P R1 < D2 ↔ Y2 + P - D2 < max (P - R1) 0) ∧
    (∀ Y : ℕ → ℝ, ∀ a : ℕ → ℝ,
      (∀ k : ℕ, 0 ≤ Y k) → (∀ k : ℕ, 0 ≤ a k) → (∀ k : ℕ, a k ≤ 1) →
      ∀ k : ℕ, DebtCascade.pO Y a (k + 1) ≤ Y k + DebtCascade.pO Y a k) ∧
    (∀ Y : ℕ → ℝ, ∀ P : ℕ → ℝ, ∀ k : ℕ,
      Y k + DebtCascade.pD Y P k < P k →
      DebtCascade.pD Y P (k + 1) < P k) ∧
    (∀ Y : ℕ → ℝ, ∀ a : ℕ → ℝ,
      (∀ k : ℕ, 0 ≤ Y k) → (∀ k : ℕ, 0 < a k) → 0 < Y 0 →
      ∀ k : ℕ, 0 < DebtCascade.pO Y a (k + 1)) ∧
    (∀ Y : Fin 3 → ℝ, ∀ b : Fin 3 → ℝ, ∀ s : Fin 3,
      Y s < ∑ i, b i → ∀ pay : Fin 3 → ℝ, ∑ i, pay i ≤ Y s →
      ∃ i, pay i < b i) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro P R1 Y2 D2
    exact DebtCascade.contagion_iff (P := P) (R1 := R1) (Y2 := Y2) (D2 := D2)
  · intro Y a hY ha ha1 k
    exact DebtCascade.own_never_defaults (Y := Y) (a := a) hY ha ha1 k
  · intro Y P k hk
    exact SupplyChainRisk.debt_cut_off (Y := Y) (P := P) (k := k) hk
  · intro Y a hY ha hY0 k
    exact SupplyChainRisk.own_reaches (Y := Y) (a := a) hY ha hY0 k
  · intro Y b s hB pay hfeas
    exact SolvencyByConstruction.fixed_claims_exceed (Y := Y) (b := b)
      (s := s) hB pay hfeas

#print axioms SystemicCrisisAndContagion.cited_contagion_legs

/-- **Concrete witness.** Initial loss `50`, buffers `20`, `15`, `10`,
exposures `100` and `100`; liquid reserve `10`, withdrawals `60`, illiquid
assets `100`, liabilities `90`, discount `1 / 2`, sale `40`, price impact
`1 / 80`; upstream output `120` shocked to `60`, input shares `1 / 2`,
capacities `80` and `100`; propagation rate `1 / 2`. -/
theorem witness_concrete :
    (distress1 witnessSystem witnessSystem.initialLoss = 30) ∧
    (transmitted12 witnessSystem witnessSystem.initialLoss = 30) ∧
    (distress2 witnessSystem witnessSystem.initialLoss = 15) ∧
    (transmitted23 witnessSystem witnessSystem.initialLoss = 15) ∧
    (distress3 witnessSystem witnessSystem.initialLoss = 5) ∧
    (shortfall (witnessSystem.buffer1 + witnessSystem.buffer2 +
        witnessSystem.buffer3) witnessSystem.initialLoss = 5) ∧
    (netWorth witnessSystem = 20) ∧
    (fireSaleProceeds witnessSystem = 20) ∧
    (liquidResources witnessSystem = 30) ∧
    (liquidityGap witnessSystem = 30) ∧
    (fireSaleLoss witnessSystem = 20) ∧
    (witnessSystem.saleQuantity *
        (1 - witnessSystem.priceImpact * witnessSystem.saleQuantity) = 20) ∧
    (witnessSystem.priceImpact * witnessSystem.saleQuantity ^ 2 = 20) ∧
    (downstreamOutput witnessSystem.supplyCapacity2
        witnessSystem.inputShare2 witnessSystem.upstreamOutput = 60) ∧
    (downstreamOutput witnessSystem.supplyCapacity2
        witnessSystem.inputShare2 witnessSystem.shockedUpstreamOutput = 30) ∧
    (downstreamOutput witnessSystem.supplyCapacity3
        witnessSystem.inputShare3 60 = 30) ∧
    (downstreamOutput witnessSystem.supplyCapacity3
        witnessSystem.inputShare3 30 = 15) ∧
    (feedbackGrossLoss witnessSystem = 175 / 2) ∧
    (witnessSystem.initialLoss / (1 - witnessSystem.propagationRate) =
      100) ∧
    (feedbackGrossLoss witnessSystem < 100) := by
  norm_num [distress1, transmitted12, distress2, transmitted23, distress3,
    shortfall, netWorth, fireSaleProceeds, liquidResources, liquidityGap,
    fireSaleLoss, downstreamOutput, feedbackGrossLoss, witnessSystem]

#print axioms SystemicCrisisAndContagion.witness_concrete

end

end SystemicCrisisAndContagion
