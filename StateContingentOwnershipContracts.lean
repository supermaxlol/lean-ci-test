/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import ContingentOwnership
import FinancingClaims
import RiskSharingContracts

/-!
# State-contingent ownership contracts (Stage 1382)

Roadmap 1367--1416, Milestone 14 (1382--1386), Stage 1382:
a general family of claims linked to productive outcomes,
revenues, assets and risks. The landed base already shares
output by fixed ownership fractions and proves those shares
exhaust output (`ContingentOwnership.shares_feasible`),
settles claims against a pool that never pays more than it
holds (`FinancingClaims.par_trilemma`,
`FinancingClaims.nav_total`), and bounds default-free
revenue contracts state by state
(`RiskSharingContracts.no_unbacked_safe_payoff_above_min`,
`RiskSharingContracts.reserve_floor_capacity_boundary`).
No landed stage states the contract family itself as one
object: ownership share, revenue share, profit share,
asset share, fixed claim, reserve-backed floor, cap and
blend, with their feasibility, expectation, break-even and
risk-split arithmetic side by side. This stage builds that
family on a two-state productive project and proves where
each member sits relative to realised revenue.

An `OwnershipContract` has low and high revenues, the low
state's probability, capital contributed, ownership /
revenue / profit shares, an operating cost, a fixed claim,
a cap, a funded reserve, a blend weight, and low / high
asset values. Every payoff is a function of the realised
state magnitude, so state contingency is in the formulas,
not asserted around them.

**Results.**

* `ownership_feasibility`: a share in `[0, 1]` of a
  non-negative revenue pays between zero and the revenue,
  the entrepreneur's residual is the complementary share,
  and the two exhaust revenue exactly. Limited liability
  and no overpayment, state by state.
* `ownership_monotonicity_and_scaling`: payoff rises with
  revenue and with share, scales homogeneously with the
  project, and syndicated shares add: two holders of `a`
  and `b` together receive `(a + b)` of revenue, feasible
  whenever `a + b ≤ 1`.
* `expected_payoff_and_break_even`: expected revenue lies
  between the state revenues; expected ownership payoff is
  the share of expected revenue, expected residual the
  complementary share, summing to expected revenue; the
  break-even share `K / E[X]` exactly returns capital in
  expectation, a larger share returns strictly more in
  expectation, a smaller share strictly less.
* `risk_split`: the investor's payoff spread across states
  is the share of the revenue spread, the entrepreneur's
  the complementary share; both are positive and each is
  strictly below the whole spread when the share is
  interior. Risk is divided in the same proportion as
  revenue, neither party insulated, neither bearing all.
* `revenue_profit_asset_family`: revenue share pays its
  fraction of revenue and coincides with ownership at
  equal shares; profit share pays nothing at or below
  operating cost, its fraction of profit above cost, never
  more than its fraction of revenue nor more than revenue
  itself; asset share pays its fraction of asset value
  and rises with it.
* `fixed_versus_ownership`: the fixed claim actually paid
  is the claim capped by revenue, never above either; it
  falls short exactly in states below the claim and is
  paid in full at or above it; ownership equals the fixed
  claim exactly at revenue `F / sigma`, exceeds it above,
  falls below it below.
* `floored_and_capped`: the reserve-backed floored payoff
  never exceeds revenue plus reserve, never falls below
  the ownership payoff, reaches the floor whenever revenue
  plus reserve covers it, and draws at most the reserve
  beyond revenue; the capped payoff never exceeds the
  ownership payoff or the cap, equals whichever binds, and
  leaves the entrepreneur at least the uncapped residual.
* `blended_contract`: a convex blend of ownership and
  fixed payoff stays between zero and revenue, is the
  stated mixture, and recovers pure ownership and pure
  fixed claim at the endpoints.
* `state_contingent_ownership_contracts`: the headline
  package -- feasibility in both states, expectation and
  break-even, the risk split, the floored bound, and the
  impossibility of guaranteeing more than low-state
  revenue from revenue alone.
* `guaranteed_return_NEGATIVE` (NEGATIVE): no contract
  paying at most realised revenue can guarantee a floor
  above low-state revenue; the low-state shortfall is
  strictly positive. A guarantee above the worst state
  needs resources outside that state's revenue.
* `fixed_claim_NEGATIVE` (NEGATIVE): below the claim the
  fixed contract pays revenue, not the claim, with
  strictly positive shortfall; above the claim it pays the
  same at every revenue, so the investor takes no upside
  and the entrepreneur bears the whole marginal revenue.
  The fixed claim is state-contingent whether or not it
  is written that way.
* `ownership_no_principal_guarantee_NEGATIVE` (NEGATIVE):
  a contract breaking even in expectation, with payoff
  genuinely higher in the high state, pays strictly below
  capital in the low state and strictly above it in the
  high state. Expected break-even is not principal
  protection.
* `overissuance_and_labels_NEGATIVE` (NEGATIVE): a share
  above one pays more than revenue and leaves a negative
  residual; syndicated shares summing above one claim
  more than revenue; and a profit share pays zero in a
  positive-revenue state at or below cost while a revenue
  share pays strictly positively -- the base a share is
  taken of, not its label, decides the payoff.
* `cited_contract_legs`: landed legs cited whole --
  `ContingentOwnership.shares_feasible`,
  `FinancingClaims.par_trilemma` / `nav_total`,
  `RiskSharingContracts.no_unbacked_safe_payoff_above_min`
  / `reserve_floor_capacity_boundary`.
* `witness_concrete`: revenues `60` and `180`, low
  probability `1 / 3`, capital `35`, ownership share
  `1 / 4`, revenue share `1 / 5`, profit share `1 / 2`,
  cost `100`, fixed claim and floor `80`, cap `40`,
  reserve `30`, blend weight `1 / 2`, asset values `80`
  and `200`: expected revenue `140`, break-even share
  `1 / 4`, ownership payoffs `15` and `45`, residuals `45`
  and `135`, expected payoff `35` exactly capital,
  spreads `30` and `90` of the `120` revenue spread,
  profit payoffs `0` and `40`, fixed payoffs `60` (short
  `20`) and `80`, floored payoffs `80` and `80`, capped
  `15` and `40`, blended `75 / 2` and `125 / 2`, asset
  payoffs `20` and `50`.

**Supplied:** state revenues and probability, capital,
the three shares, operating cost, fixed claim, cap,
reserve, blend weight, asset values.
**Derived:** feasibility and exhaustion in each state,
monotonicity, scaling and syndication, expectation and
the break-even share with its strict comparisons, the
proportional risk split, the revenue / profit / asset
members' bounds, the fixed-versus-ownership crossing,
floor and cap behaviour, blend feasibility, and all four
NEGATIVEs.

**Built on.** `ContingentOwnership` (`shares_feasible`),
`FinancingClaims` (`par_trilemma`, `nav_total`),
`RiskSharingContracts`
(`no_unbacked_safe_payoff_above_min`,
`reserve_floor_capacity_boundary`), cited as proved there,
not re-derived. Neighbouring Milestone 14 stages are
drafted in parallel, prose-cited only, not imported.

**Status: PARTIAL.** The two-state family is complete as
stated: one project, two revenue states, one contract of
each form. Not yet joined: many states and many projects
with correlated revenues, screening and monitoring of the
revenue report itself, effort and moral hazard in
producing revenue, intermediation and pooling across
contracts, pricing of the shares by competition for
savings, default and resolution beyond the capped fixed
payoff, join to landed GE.

**Not claimed.** No member of the family is claimed
optimal, fair or preferable -- that depends on preferences,
information and alternatives not modelled here; no share
is claimed to clear any market; the break-even share is an
expectation identity, not a price; the floor is only as
good as the funded reserve behind it; no number about any
real economy or contract.
-/

noncomputable section

namespace StateContingentOwnershipContracts

open scoped BigOperators

/-- A two-state productive project and the contract family
written on it. Each field on its own line with its own
type. -/
structure OwnershipContract where
  lowRevenue : ℝ
  highRevenue : ℝ
  lowProb : ℝ
  capital : ℝ
  ownershipShare : ℝ
  revenueShare : ℝ
  profitShare : ℝ
  operatingCost : ℝ
  fixedClaim : ℝ
  capClaim : ℝ
  reserve : ℝ
  blendWeight : ℝ
  lowAssetValue : ℝ
  highAssetValue : ℝ

#print axioms StateContingentOwnershipContracts.OwnershipContract

/-- Expected revenue across the two states. -/
noncomputable def expectedRevenue (c : OwnershipContract) : ℝ :=
  c.lowProb * c.lowRevenue
    + (1 - c.lowProb) * c.highRevenue

#print axioms StateContingentOwnershipContracts.expectedRevenue

/-- Ownership payoff at realised revenue `x`: the share of
revenue. -/
noncomputable def ownershipPayoff (c : OwnershipContract) (x : ℝ) : ℝ :=
  c.ownershipShare * x

#print axioms StateContingentOwnershipContracts.ownershipPayoff

/-- Entrepreneur's residual at revenue `x` under the
ownership contract. -/
noncomputable def residualPayoff (c : OwnershipContract) (x : ℝ) : ℝ :=
  x - ownershipPayoff c x

#print axioms StateContingentOwnershipContracts.residualPayoff

/-- Revenue-share payoff at revenue `x`. -/
noncomputable def revenuePayoff (c : OwnershipContract) (x : ℝ) : ℝ :=
  c.revenueShare * x

#print axioms StateContingentOwnershipContracts.revenuePayoff

/-- Profit-share payoff at revenue `x`: the share of profit
above operating cost, zero at or below cost. -/
noncomputable def profitPayoff (c : OwnershipContract) (x : ℝ) : ℝ :=
  c.profitShare * max (x - c.operatingCost) 0

#print axioms StateContingentOwnershipContracts.profitPayoff

/-- Asset-share payoff at asset value `a`. -/
noncomputable def assetPayoff (c : OwnershipContract) (a : ℝ) : ℝ :=
  c.ownershipShare * a

#print axioms StateContingentOwnershipContracts.assetPayoff

/-- Fixed claim actually paid at revenue `x`: the claim
capped by what the state produced. -/
noncomputable def fixedPayoff (c : OwnershipContract) (x : ℝ) : ℝ :=
  min c.fixedClaim x

#print axioms StateContingentOwnershipContracts.fixedPayoff

/-- Reserve-backed floored payoff at revenue `x`: the
better of ownership payoff and floor, capped by revenue
plus funded reserve. -/
noncomputable def flooredPayoff (c : OwnershipContract) (x : ℝ) : ℝ :=
  min (max (ownershipPayoff c x) c.fixedClaim)
    (x + c.reserve)

#print axioms StateContingentOwnershipContracts.flooredPayoff

/-- Capped ownership payoff at revenue `x`. -/
noncomputable def cappedPayoff (c : OwnershipContract) (x : ℝ) : ℝ :=
  min (ownershipPayoff c x) c.capClaim

#print axioms StateContingentOwnershipContracts.cappedPayoff

/-- Blended payoff at revenue `x`: the blend weight on
ownership, the rest on the fixed claim. -/
noncomputable def blendedPayoff (c : OwnershipContract) (x : ℝ) : ℝ :=
  c.blendWeight * ownershipPayoff c x
    + (1 - c.blendWeight) * fixedPayoff c x

#print axioms StateContingentOwnershipContracts.blendedPayoff

/-- Expected ownership payoff across the two states. -/
noncomputable def expectedOwnershipPayoff (c : OwnershipContract) : ℝ :=
  c.lowProb * ownershipPayoff c c.lowRevenue
    + (1 - c.lowProb) * ownershipPayoff c c.highRevenue

#print axioms StateContingentOwnershipContracts.expectedOwnershipPayoff

/-- Expected entrepreneur residual across the two states. -/
noncomputable def expectedResidualPayoff (c : OwnershipContract) : ℝ :=
  c.lowProb * residualPayoff c c.lowRevenue
    + (1 - c.lowProb) * residualPayoff c c.highRevenue

#print axioms StateContingentOwnershipContracts.expectedResidualPayoff

/-- Break-even ownership share: capital over expected
revenue. -/
noncomputable def breakEvenShare (c : OwnershipContract) : ℝ :=
  c.capital / expectedRevenue c

#print axioms StateContingentOwnershipContracts.breakEvenShare

/-- Investor's payoff spread between high and low states. -/
noncomputable def investorSpread (c : OwnershipContract) : ℝ :=
  ownershipPayoff c c.highRevenue
    - ownershipPayoff c c.lowRevenue

#print axioms StateContingentOwnershipContracts.investorSpread

/-- Entrepreneur's residual spread between high and low
states. -/
noncomputable def entrepreneurSpread (c : OwnershipContract) : ℝ :=
  residualPayoff c c.highRevenue
    - residualPayoff c c.lowRevenue

#print axioms StateContingentOwnershipContracts.entrepreneurSpread

/-- **Feasibility in every state.** A share in `[0, 1]` of
non-negative revenue pays between zero and revenue, the
residual is the complementary share, and together they
exhaust revenue exactly. -/
theorem ownership_feasibility {c : OwnershipContract}
    {x : ℝ} (hσ0 : 0 ≤ c.ownershipShare)
    (hσ1 : c.ownershipShare ≤ 1) (hx : 0 ≤ x) :
    0 ≤ ownershipPayoff c x ∧
    ownershipPayoff c x ≤ x ∧
    0 ≤ residualPayoff c x ∧
    ownershipPayoff c x + residualPayoff c x = x ∧
    residualPayoff c x = (1 - c.ownershipShare) * x := by
  have hle : c.ownershipShare * x ≤ x := by
    have h := mul_le_mul_of_nonneg_right hσ1 hx
    simpa using h
  unfold ownershipPayoff residualPayoff
  refine ⟨mul_nonneg hσ0 hx, hle, by linarith,
    by ring, by ring⟩

#print axioms StateContingentOwnershipContracts.ownership_feasibility

/-- **Monotonicity, scaling, syndication.** Payoff rises
with revenue and with share, scales with the project, and
syndicated shares add up to their sum's share of revenue,
feasible whenever the sum is at most one. -/
theorem ownership_monotonicity_and_scaling
    {c : OwnershipContract} (hσ0 : 0 ≤ c.ownershipShare) :
    (∀ x : ℝ, ∀ y : ℝ, x ≤ y →
      ownershipPayoff c x ≤ ownershipPayoff c y) ∧
    (∀ t : ℝ, ∀ x : ℝ,
      ownershipPayoff c (t * x)
        = t * ownershipPayoff c x) ∧
    (∀ s : ℝ, ∀ x : ℝ, c.ownershipShare < s → 0 < x →
      ownershipPayoff c x < s * x) ∧
    (∀ a : ℝ, ∀ b : ℝ, ∀ x : ℝ, a + b ≤ 1 → 0 ≤ x →
      a * x + b * x = (a + b) * x ∧ (a + b) * x ≤ x) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x y hxy
    unfold ownershipPayoff
    exact mul_le_mul_of_nonneg_left hxy hσ0
  · intro t x
    unfold ownershipPayoff
    ring
  · intro s x hs hx
    unfold ownershipPayoff
    exact mul_lt_mul_of_pos_right hs hx
  · intro a b x hab hx
    refine ⟨by ring, ?_⟩
    have h := mul_le_mul_of_nonneg_right hab hx
    simpa using h

#print axioms StateContingentOwnershipContracts.ownership_monotonicity_and_scaling

/-- **Expectation and the break-even share.** Expected
revenue lies between the state revenues; expected payoff
and residual are the two shares of expected revenue; the
break-even share returns capital in expectation exactly,
and shares above or below it return strictly more or less
in expectation. -/
theorem expected_payoff_and_break_even
    {c : OwnershipContract}
    (hLH : c.lowRevenue ≤ c.highRevenue)
    (hp0 : 0 ≤ c.lowProb) (hp1 : c.lowProb ≤ 1)
    (hEX : 0 < expectedRevenue c) :
    c.lowRevenue ≤ expectedRevenue c ∧
    expectedRevenue c ≤ c.highRevenue ∧
    expectedOwnershipPayoff c
      = c.ownershipShare * expectedRevenue c ∧
    expectedResidualPayoff c
      = (1 - c.ownershipShare) * expectedRevenue c ∧
    expectedOwnershipPayoff c + expectedResidualPayoff c
      = expectedRevenue c ∧
    breakEvenShare c * expectedRevenue c = c.capital ∧
    (c.ownershipShare = breakEvenShare c →
      expectedOwnershipPayoff c = c.capital) ∧
    (breakEvenShare c < c.ownershipShare →
      c.capital < expectedOwnershipPayoff c) ∧
    (c.ownershipShare < breakEvenShare c →
      expectedOwnershipPayoff c < c.capital) := by
  have hExp : expectedOwnershipPayoff c
      = c.ownershipShare * expectedRevenue c := by
    unfold expectedOwnershipPayoff expectedRevenue
      ownershipPayoff
    ring
  have hRes : expectedResidualPayoff c
      = (1 - c.ownershipShare) * expectedRevenue c := by
    unfold expectedResidualPayoff expectedRevenue
      residualPayoff ownershipPayoff
    ring
  have hBE : breakEvenShare c * expectedRevenue c
      = c.capital := by
    unfold breakEvenShare
    exact div_mul_cancel₀ _ hEX.ne'
  refine ⟨?_, ?_, hExp, hRes, by rw [hExp, hRes]; ring,
    hBE, ?_, ?_, ?_⟩
  · unfold expectedRevenue
    nlinarith [mul_nonneg (sub_nonneg.mpr hp1)
      (sub_nonneg.mpr hLH)]
  · unfold expectedRevenue
    nlinarith [mul_nonneg hp0 (sub_nonneg.mpr hLH)]
  · intro hσ
    rw [hExp, hσ]
    exact hBE
  · intro hσ
    rw [hExp]
    have h := mul_lt_mul_of_pos_right hσ hEX
    linarith
  · intro hσ
    rw [hExp]
    have h := mul_lt_mul_of_pos_right hσ hEX
    linarith

#print axioms StateContingentOwnershipContracts.expected_payoff_and_break_even

/-- **The risk split is proportional.** Investor and
entrepreneur spreads are the two shares of the revenue
spread, summing to it; at an interior share both are
positive and each is strictly below the whole spread. -/
theorem risk_split {c : OwnershipContract}
    (hLH : c.lowRevenue < c.highRevenue)
    (hσ0 : 0 < c.ownershipShare)
    (hσ1 : c.ownershipShare < 1) :
    investorSpread c
      = c.ownershipShare
        * (c.highRevenue - c.lowRevenue) ∧
    entrepreneurSpread c
      = (1 - c.ownershipShare)
        * (c.highRevenue - c.lowRevenue) ∧
    investorSpread c + entrepreneurSpread c
      = c.highRevenue - c.lowRevenue ∧
    0 < investorSpread c ∧
    0 < entrepreneurSpread c ∧
    investorSpread c < c.highRevenue - c.lowRevenue ∧
    entrepreneurSpread c
      < c.highRevenue - c.lowRevenue := by
  have hd : 0 < c.highRevenue - c.lowRevenue := by
    linarith
  have hInv : investorSpread c
      = c.ownershipShare
        * (c.highRevenue - c.lowRevenue) := by
    unfold investorSpread ownershipPayoff
    ring
  have hEnt : entrepreneurSpread c
      = (1 - c.ownershipShare)
        * (c.highRevenue - c.lowRevenue) := by
    unfold entrepreneurSpread residualPayoff ownershipPayoff
    ring
  refine ⟨hInv, hEnt, by rw [hInv, hEnt]; ring, ?_, ?_,
    ?_, ?_⟩
  · rw [hInv]
    exact mul_pos hσ0 hd
  · rw [hEnt]
    exact mul_pos (by linarith) hd
  · rw [hInv]
    have h := mul_lt_mul_of_pos_right hσ1 hd
    simpa using h
  · rw [hEnt]
    have h : (1 - c.ownershipShare)
        * (c.highRevenue - c.lowRevenue)
        < 1 * (c.highRevenue - c.lowRevenue) :=
      mul_lt_mul_of_pos_right (by linarith) hd
    simpa using h

#print axioms StateContingentOwnershipContracts.risk_split

/-- **Revenue, profit and asset members.** Revenue share
is its fraction of revenue, coinciding with ownership at
equal shares; profit share is zero at or below cost, its
fraction of profit above cost, bounded by its fraction of
revenue and by revenue; asset share is its fraction of
asset value and rises with it. -/
theorem revenue_profit_asset_family
    {c : OwnershipContract}
    (hτ0 : 0 ≤ c.profitShare) (hτ1 : c.profitShare ≤ 1)
    (hC : 0 ≤ c.operatingCost)
    (hσ0 : 0 < c.ownershipShare)
    (hA : c.lowAssetValue < c.highAssetValue) :
    (∀ x : ℝ, revenuePayoff c x = c.revenueShare * x) ∧
    (∀ x : ℝ, c.revenueShare = c.ownershipShare →
      revenuePayoff c x = ownershipPayoff c x) ∧
    (∀ x : ℝ, x ≤ c.operatingCost →
      profitPayoff c x = 0) ∧
    (∀ x : ℝ, c.operatingCost ≤ x →
      profitPayoff c x
        = c.profitShare * (x - c.operatingCost)) ∧
    (∀ x : ℝ, 0 ≤ x →
      profitPayoff c x ≤ c.profitShare * x ∧
      profitPayoff c x ≤ x) ∧
    (∀ a : ℝ, assetPayoff c a = c.ownershipShare * a) ∧
    assetPayoff c c.lowAssetValue
      < assetPayoff c c.highAssetValue := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x
    unfold revenuePayoff
  · intro x hρ
    unfold revenuePayoff ownershipPayoff
    rw [hρ]
  · intro x hx
    unfold profitPayoff
    have h : max (x - c.operatingCost) 0 = 0 :=
      max_eq_right (by linarith)
    rw [h, mul_zero]
  · intro x hx
    unfold profitPayoff
    have h : max (x - c.operatingCost) 0
        = x - c.operatingCost :=
      max_eq_left (by linarith)
    rw [h]
  · intro x hx
    unfold profitPayoff
    have hM : max (x - c.operatingCost) 0 ≤ x :=
      max_le (by linarith) hx
    refine ⟨mul_le_mul_of_nonneg_left hM hτ0, ?_⟩
    have h1 : c.profitShare * max (x - c.operatingCost) 0
        ≤ max (x - c.operatingCost) 0 := by
      have h := mul_le_mul_of_nonneg_right hτ1
        (le_max_right (x - c.operatingCost) 0)
      simpa using h
    linarith
  · intro a
    unfold assetPayoff
  · unfold assetPayoff
    exact mul_lt_mul_of_pos_left hA hσ0

#print axioms StateContingentOwnershipContracts.revenue_profit_asset_family

/-- **Fixed claim versus ownership.** The fixed payoff
never exceeds claim or revenue, falls short exactly below
the claim, is paid in full at or above it; ownership
crosses the fixed claim exactly at revenue
`fixedClaim / ownershipShare`. -/
theorem fixed_versus_ownership {c : OwnershipContract}
    (hσ0 : 0 < c.ownershipShare) :
    (∀ x : ℝ, fixedPayoff c x ≤ x ∧
      fixedPayoff c x ≤ c.fixedClaim) ∧
    (∀ x : ℝ, x < c.fixedClaim →
      fixedPayoff c x = x ∧
      fixedPayoff c x < c.fixedClaim ∧
      0 < c.fixedClaim - fixedPayoff c x) ∧
    (∀ x : ℝ, c.fixedClaim ≤ x →
      fixedPayoff c x = c.fixedClaim) ∧
    ownershipPayoff c (c.fixedClaim / c.ownershipShare)
      = c.fixedClaim ∧
    (∀ x : ℝ, c.fixedClaim / c.ownershipShare < x →
      c.fixedClaim < ownershipPayoff c x) ∧
    (∀ x : ℝ, x < c.fixedClaim / c.ownershipShare →
      ownershipPayoff c x < c.fixedClaim) := by
  have hcross : c.ownershipShare
      * (c.fixedClaim / c.ownershipShare)
      = c.fixedClaim :=
    mul_div_cancel₀ _ hσ0.ne'
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x
    unfold fixedPayoff
    exact ⟨min_le_right _ _, min_le_left _ _⟩
  · intro x hx
    unfold fixedPayoff
    have h : min c.fixedClaim x = x := min_eq_right hx.le
    rw [h]
    exact ⟨rfl, hx, by linarith⟩
  · intro x hx
    unfold fixedPayoff
    exact min_eq_left hx
  · unfold ownershipPayoff
    exact hcross
  · intro x hx
    unfold ownershipPayoff
    have h := mul_lt_mul_of_pos_left hx hσ0
    rw [hcross] at h
    exact h
  · intro x hx
    unfold ownershipPayoff
    have h := mul_lt_mul_of_pos_left hx hσ0
    rw [hcross] at h
    exact h

#print axioms StateContingentOwnershipContracts.fixed_versus_ownership

/-- **Floor and cap.** The floored payoff is bounded by
revenue plus reserve, at least the ownership payoff,
reaches the floor when revenue plus reserve covers it,
and draws at most the reserve beyond revenue; the capped
payoff is bounded by ownership payoff and cap, equals
whichever binds, and leaves at least the uncapped
residual. -/
theorem floored_and_capped {c : OwnershipContract}
    (hσ0 : 0 ≤ c.ownershipShare)
    (hσ1 : c.ownershipShare ≤ 1)
    (hR : 0 ≤ c.reserve) :
    ∀ x : ℝ, 0 ≤ x →
      flooredPayoff c x ≤ x + c.reserve ∧
      ownershipPayoff c x ≤ flooredPayoff c x ∧
      (c.fixedClaim ≤ x + c.reserve →
        c.fixedClaim ≤ flooredPayoff c x) ∧
      flooredPayoff c x - x ≤ c.reserve ∧
      cappedPayoff c x ≤ ownershipPayoff c x ∧
      cappedPayoff c x ≤ c.capClaim ∧
      (ownershipPayoff c x ≤ c.capClaim →
        cappedPayoff c x = ownershipPayoff c x) ∧
      (c.capClaim ≤ ownershipPayoff c x →
        cappedPayoff c x = c.capClaim) ∧
      x - ownershipPayoff c x ≤ x - cappedPayoff c x := by
  intro x hx
  have hσx : c.ownershipShare * x ≤ x := by
    have h := mul_le_mul_of_nonneg_right hσ1 hx
    simpa using h
  unfold flooredPayoff cappedPayoff ownershipPayoff
  refine ⟨min_le_right _ _, ?_, ?_, ?_,
    min_le_left _ _, min_le_right _ _, ?_, ?_, ?_⟩
  · exact le_min (le_max_left _ _) (by linarith)
  · intro hF
    exact le_min (le_max_right _ _) hF
  · have h := min_le_right
      (max (c.ownershipShare * x) c.fixedClaim)
      (x + c.reserve)
    linarith
  · intro h
    exact min_eq_left h
  · intro h
    exact min_eq_right h
  · have h := min_le_left (c.ownershipShare * x) c.capClaim
    linarith

#print axioms StateContingentOwnershipContracts.floored_and_capped

/-- **The blend is feasible.** A convex mixture of
ownership and fixed payoff lies between zero and revenue,
is the stated mixture, and recovers each pure contract at
its endpoint. -/
theorem blended_contract {c : OwnershipContract}
    (hσ0 : 0 ≤ c.ownershipShare)
    (hσ1 : c.ownershipShare ≤ 1)
    (hF : 0 ≤ c.fixedClaim)
    (hα0 : 0 ≤ c.blendWeight)
    (hα1 : c.blendWeight ≤ 1) :
    ∀ x : ℝ, 0 ≤ x →
      0 ≤ blendedPayoff c x ∧
      blendedPayoff c x ≤ x ∧
      blendedPayoff c x
        = c.blendWeight * ownershipPayoff c x
          + (1 - c.blendWeight) * fixedPayoff c x ∧
      (c.blendWeight = 1 →
        blendedPayoff c x = ownershipPayoff c x) ∧
      (c.blendWeight = 0 →
        blendedPayoff c x = fixedPayoff c x) := by
  intro x hx
  have hown0 : 0 ≤ ownershipPayoff c x :=
    mul_nonneg hσ0 hx
  have hownx : ownershipPayoff c x ≤ x := by
    unfold ownershipPayoff
    have h := mul_le_mul_of_nonneg_right hσ1 hx
    simpa using h
  have hfix0 : 0 ≤ fixedPayoff c x := by
    unfold fixedPayoff
    exact le_min hF hx
  have hfixx : fixedPayoff c x ≤ x := min_le_right _ _
  refine ⟨?_, ?_, rfl, ?_, ?_⟩
  · unfold blendedPayoff
    exact add_nonneg (mul_nonneg hα0 hown0)
      (mul_nonneg (by linarith) hfix0)
  · unfold blendedPayoff
    have h1 := mul_le_mul_of_nonneg_left hownx hα0
    have h2 := mul_le_mul_of_nonneg_left hfixx
      (sub_nonneg.mpr hα1)
    have h3 : c.blendWeight * x
        + (1 - c.blendWeight) * x = x := by ring
    linarith
  · intro hα
    unfold blendedPayoff
    rw [hα]
    simp
  · intro hα
    unfold blendedPayoff
    rw [hα]
    simp

#print axioms StateContingentOwnershipContracts.blended_contract

/-- **NEGATIVE: no unbacked guarantee above the low
state.** Any contract paying at most realised revenue in
the low state cannot guarantee a floor above low-state
revenue; its low-state shortfall is strictly positive. -/
theorem guaranteed_return_NEGATIVE {c : OwnershipContract}
    {F : ℝ} (hF : c.lowRevenue < F) :
    ∀ payLow : ℝ, ∀ payHigh : ℝ,
      payLow ≤ c.lowRevenue →
      ¬ (F ≤ payLow ∧ F ≤ payHigh) ∧ 0 < F - payLow := by
  intro payLow payHigh hpay
  refine ⟨?_, by linarith⟩
  intro h
  linarith [h.1]

#print axioms StateContingentOwnershipContracts.guaranteed_return_NEGATIVE

/-- **NEGATIVE: the fixed claim is state-contingent
anyway.** Below the claim it pays revenue with strictly
positive shortfall; above the claim it pays identically at
every revenue, the investor taking no upside and the
entrepreneur bearing the whole marginal revenue. -/
theorem fixed_claim_NEGATIVE {c : OwnershipContract} :
    (∀ x : ℝ, x < c.fixedClaim →
      fixedPayoff c x = x ∧
      fixedPayoff c x < c.fixedClaim ∧
      0 < c.fixedClaim - fixedPayoff c x) ∧
    (∀ x : ℝ, ∀ y : ℝ, c.fixedClaim ≤ x →
      c.fixedClaim ≤ y → x < y →
      fixedPayoff c x = fixedPayoff c y ∧
      (y - fixedPayoff c y) - (x - fixedPayoff c x)
        = y - x) := by
  refine ⟨?_, ?_⟩
  · intro x hx
    unfold fixedPayoff
    have h : min c.fixedClaim x = x := min_eq_right hx.le
    rw [h]
    exact ⟨rfl, hx, by linarith⟩
  · intro x y hx hy hxy
    unfold fixedPayoff
    rw [min_eq_left hx, min_eq_left hy]
    exact ⟨rfl, by ring⟩

#print axioms StateContingentOwnershipContracts.fixed_claim_NEGATIVE

/-- **NEGATIVE: expected break-even is not principal
protection.** With interior low probability and payoff
genuinely higher in the high state, a contract whose
expected payoff equals capital pays strictly below
capital in the low state and strictly above it in the
high state. -/
theorem ownership_no_principal_guarantee_NEGATIVE
    {c : OwnershipContract}
    (hp0 : 0 < c.lowProb) (hp1 : c.lowProb < 1)
    (hLH : ownershipPayoff c c.lowRevenue
      < ownershipPayoff c c.highRevenue)
    (hBE : expectedOwnershipPayoff c = c.capital) :
    ownershipPayoff c c.lowRevenue < c.capital ∧
    c.capital < ownershipPayoff c c.highRevenue ∧
    0 < c.capital - ownershipPayoff c c.lowRevenue ∧
    0 < ownershipPayoff c c.highRevenue - c.capital := by
  have havg : c.capital
      = c.lowProb * ownershipPayoff c c.lowRevenue
        + (1 - c.lowProb)
          * ownershipPayoff c c.highRevenue := by
    unfold expectedOwnershipPayoff at hBE
    exact hBE.symm
  have h1 : 0 < (1 - c.lowProb)
      * (ownershipPayoff c c.highRevenue
        - ownershipPayoff c c.lowRevenue) :=
    mul_pos (by linarith) (by linarith)
  have h2 : 0 < c.lowProb
      * (ownershipPayoff c c.highRevenue
        - ownershipPayoff c c.lowRevenue) :=
    mul_pos hp0 (by linarith)
  refine ⟨by nlinarith, by nlinarith, by nlinarith,
    by nlinarith⟩

#print axioms StateContingentOwnershipContracts.ownership_no_principal_guarantee_NEGATIVE

/-- **NEGATIVE: over-issuance and labels.** A share above
one pays more than revenue with negative residual;
syndicated shares above one claim more than revenue; a
profit share pays zero in a positive-revenue state at or
below cost while a revenue share pays strictly
positively. -/
theorem overissuance_and_labels_NEGATIVE
    {c : OwnershipContract} :
    (∀ x : ℝ, 1 < c.ownershipShare → 0 < x →
      x < ownershipPayoff c x ∧ residualPayoff c x < 0) ∧
    (∀ a : ℝ, ∀ b : ℝ, ∀ x : ℝ, 1 < a + b → 0 < x →
      x < (a + b) * x) ∧
    (∀ x : ℝ, 0 < x → x ≤ c.operatingCost →
      0 < c.revenueShare →
      profitPayoff c x = 0 ∧ 0 < revenuePayoff c x) := by
  refine ⟨?_, ?_, ?_⟩
  · intro x hσ hx
    have h : x < c.ownershipShare * x := by
      have h' := mul_lt_mul_of_pos_right hσ hx
      simpa using h'
    show x < c.ownershipShare * x
      ∧ x - c.ownershipShare * x < 0
    exact ⟨h, by linarith [h]⟩
  · intro a b x hab hx
    have h := mul_lt_mul_of_pos_right hab hx
    simpa using h
  · intro x hx hxC hρ
    refine ⟨?_, ?_⟩
    · unfold profitPayoff
      have h : max (x - c.operatingCost) 0 = 0 :=
        max_eq_right (by linarith)
      rw [h, mul_zero]
    · unfold revenuePayoff
      exact mul_pos hρ hx

#print axioms StateContingentOwnershipContracts.overissuance_and_labels_NEGATIVE

/-- **Headline package.** At an interior share and
probability with low revenue below high: feasibility and
exhaustion in both states, expected payoff as the share
of expected revenue with the break-even identity, both
spreads positive and below the revenue spread, the
floored payoff within revenue plus reserve and reaching
a covered floor, and no guarantee above low-state revenue
from revenue alone. -/
theorem state_contingent_ownership_contracts
    {c : OwnershipContract}
    (hXL : 0 ≤ c.lowRevenue)
    (hLH : c.lowRevenue < c.highRevenue)
    (hp0 : 0 < c.lowProb) (hp1 : c.lowProb < 1)
    (hσ0 : 0 < c.ownershipShare)
    (hσ1 : c.ownershipShare < 1)
    (hR : 0 ≤ c.reserve) :
    0 ≤ ownershipPayoff c c.lowRevenue ∧
    ownershipPayoff c c.lowRevenue ≤ c.lowRevenue ∧
    ownershipPayoff c c.lowRevenue
      + residualPayoff c c.lowRevenue = c.lowRevenue ∧
    0 ≤ ownershipPayoff c c.highRevenue ∧
    ownershipPayoff c c.highRevenue ≤ c.highRevenue ∧
    ownershipPayoff c c.highRevenue
      + residualPayoff c c.highRevenue = c.highRevenue ∧
    expectedOwnershipPayoff c
      = c.ownershipShare * expectedRevenue c ∧
    breakEvenShare c * expectedRevenue c = c.capital ∧
    0 < investorSpread c ∧
    0 < entrepreneurSpread c ∧
    investorSpread c < c.highRevenue - c.lowRevenue ∧
    flooredPayoff c c.lowRevenue
      ≤ c.lowRevenue + c.reserve ∧
    (c.fixedClaim ≤ c.lowRevenue + c.reserve →
      c.fixedClaim ≤ flooredPayoff c c.lowRevenue) ∧
    (∀ F : ℝ, c.lowRevenue < F →
      ∀ payLow : ℝ, ∀ payHigh : ℝ,
        payLow ≤ c.lowRevenue →
        ¬ (F ≤ payLow ∧ F ≤ payHigh)) := by
  have hXH : 0 ≤ c.highRevenue := by linarith
  have hEX : 0 < expectedRevenue c := by
    unfold expectedRevenue
    have h1 : 0 < (1 - c.lowProb) * c.highRevenue :=
      mul_pos (by linarith) (by linarith)
    have h2 : 0 ≤ c.lowProb * c.lowRevenue :=
      mul_nonneg hp0.le hXL
    linarith
  have hLow := ownership_feasibility (c := c)
    (x := c.lowRevenue) hσ0.le hσ1.le hXL
  have hHigh := ownership_feasibility (c := c)
    (x := c.highRevenue) hσ0.le hσ1.le hXH
  have hExp := expected_payoff_and_break_even (c := c)
    hLH.le hp0.le hp1.le hEX
  have hRisk := risk_split (c := c) hLH hσ0 hσ1
  have hFloor := floored_and_capped (c := c) hσ0.le
    hσ1.le hR c.lowRevenue hXL
  refine ⟨hLow.1, hLow.2.1, hLow.2.2.2.1, hHigh.1,
    hHigh.2.1, hHigh.2.2.2.1, hExp.2.2.1,
    hExp.2.2.2.2.2.1, hRisk.2.2.2.1, hRisk.2.2.2.2.1,
    hRisk.2.2.2.2.2.1, hFloor.1, hFloor.2.2.1, ?_⟩
  intro F hF payLow payHigh hpay
  exact (guaranteed_return_NEGATIVE (c := c) (F := F) hF
    payLow payHigh hpay).1

#print axioms StateContingentOwnershipContracts.state_contingent_ownership_contracts

/-- **Landed legs, cited whole.** Fixed ownership shares
exhaust output; a short pool leaves some holder below par
while net-asset-value payment exhausts assets; no
default-free contract guarantees above a state's revenue,
and a floor above revenue plus reserve falls strictly
short even with the reserve. -/
theorem cited_contract_legs {I ι D : Type*} [Fintype I]
    {w : I → ℝ} {Y A : ℝ}
    (hL : 0 < ∑ j, w j)
    (s : Finset ι) (Dc pay : ι → ℝ)
    (hpay : ∑ i ∈ s, pay i ≤ A)
    (hshort : A < ∑ i ∈ s, Dc i)
    (hD : 0 < ∑ i ∈ s, Dc i)
    (t : Finset D) (Xr : D → ℝ) (F : ℝ) (d₀ : D)
    (hd₀ : d₀ ∈ t) (hlt : Xr d₀ < F)
    (B : D → ℝ) (hshortR : Xr d₀ + B d₀ < F) :
    ∑ i, w i / (∑ j, w j) * Y = Y ∧
    (∃ i ∈ s, pay i < Dc i) ∧
    ∑ i ∈ s, A * Dc i / ∑ j ∈ s, Dc j = A ∧
    ((∀ φ : D → ℝ,
        RiskSharingContracts.IsDefaultFree t Xr φ →
        ¬ ∀ d ∈ t, F ≤ φ d) ∧
      min F (Xr d₀) < F) ∧
    min F (Xr d₀ + B d₀) = Xr d₀ + B d₀ ∧
    0 < F - min F (Xr d₀ + B d₀) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact ContingentOwnership.shares_feasible (w := w)
      hL Y
  · exact FinancingClaims.par_trilemma (s := s)
      (D := Dc) (pay := pay) (A := A) hpay hshort
  · exact FinancingClaims.nav_total (s := s) (D := Dc)
      (A := A) hD
  · exact RiskSharingContracts.no_unbacked_safe_payoff_above_min
      (s := t) (X := Xr) (F := F) (d₀ := d₀) hd₀ hlt
  · exact RiskSharingContracts.reserve_floor_capacity_boundary
      (s := t) (X := Xr) (B := B) (F := F) (d₀ := d₀)
      hd₀ hshortR

#print axioms StateContingentOwnershipContracts.cited_contract_legs

/-- Concrete witness contract: revenues `60` and `180`,
low probability `1 / 3`, capital `35`, ownership share
`1 / 4`, revenue share `1 / 5`, profit share `1 / 2`,
operating cost `100`, fixed claim and floor `80`, cap
`40`, reserve `30`, blend weight `1 / 2`, asset values
`80` and `200`. -/
noncomputable def witnessContract : OwnershipContract where
  lowRevenue := 60
  highRevenue := 180
  lowProb := 1 / 3
  capital := 35
  ownershipShare := 1 / 4
  revenueShare := 1 / 5
  profitShare := 1 / 2
  operatingCost := 100
  fixedClaim := 80
  capClaim := 40
  reserve := 30
  blendWeight := 1 / 2
  lowAssetValue := 80
  highAssetValue := 200

#print axioms StateContingentOwnershipContracts.witnessContract

/-- **Non-vacuity witness.** Every headline quantity at
the witness numbers, with headline hypotheses discharged
in the statement itself. -/
theorem witness_concrete :
    0 ≤ witnessContract.lowRevenue ∧
    witnessContract.lowRevenue
      < witnessContract.highRevenue ∧
    0 < witnessContract.lowProb ∧
    witnessContract.lowProb < 1 ∧
    0 < witnessContract.ownershipShare ∧
    witnessContract.ownershipShare < 1 ∧
    0 ≤ witnessContract.reserve ∧
    0 < witnessContract.capital ∧
    expectedRevenue witnessContract = 140 ∧
    breakEvenShare witnessContract = 1 / 4 ∧
    ownershipPayoff witnessContract
        witnessContract.lowRevenue = 15 ∧
    ownershipPayoff witnessContract
        witnessContract.highRevenue = 45 ∧
    residualPayoff witnessContract
        witnessContract.lowRevenue = 45 ∧
    residualPayoff witnessContract
        witnessContract.highRevenue = 135 ∧
    expectedOwnershipPayoff witnessContract = 35 ∧
    expectedOwnershipPayoff witnessContract
      = witnessContract.capital ∧
    expectedResidualPayoff witnessContract = 105 ∧
    investorSpread witnessContract = 30 ∧
    entrepreneurSpread witnessContract = 90 ∧
    witnessContract.highRevenue
      - witnessContract.lowRevenue = 120 ∧
    revenuePayoff witnessContract
        witnessContract.lowRevenue = 12 ∧
    revenuePayoff witnessContract
        witnessContract.highRevenue = 36 ∧
    profitPayoff witnessContract
        witnessContract.lowRevenue = 0 ∧
    profitPayoff witnessContract
        witnessContract.highRevenue = 40 ∧
    fixedPayoff witnessContract
        witnessContract.lowRevenue = 60 ∧
    witnessContract.fixedClaim
      - fixedPayoff witnessContract
        witnessContract.lowRevenue = 20 ∧
    fixedPayoff witnessContract
        witnessContract.highRevenue = 80 ∧
    flooredPayoff witnessContract
        witnessContract.lowRevenue = 80 ∧
    flooredPayoff witnessContract
        witnessContract.highRevenue = 80 ∧
    cappedPayoff witnessContract
        witnessContract.lowRevenue = 15 ∧
    cappedPayoff witnessContract
        witnessContract.highRevenue = 40 ∧
    blendedPayoff witnessContract
        witnessContract.lowRevenue = 75 / 2 ∧
    blendedPayoff witnessContract
        witnessContract.highRevenue = 125 / 2 ∧
    assetPayoff witnessContract
        witnessContract.lowAssetValue = 20 ∧
    assetPayoff witnessContract
        witnessContract.highAssetValue = 50 ∧
    ownershipPayoff witnessContract 320 = 80 ∧
    ownershipPayoff witnessContract 400 = 100 ∧
    (1 / 8 + 1 / 8) * witnessContract.lowRevenue = 15 ∧
    (3 / 4 + 1 / 2) * witnessContract.lowRevenue = 75 ∧
    ownershipPayoff witnessContract
        witnessContract.lowRevenue
      < witnessContract.capital ∧
    witnessContract.capital
      < ownershipPayoff witnessContract
        witnessContract.highRevenue := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_⟩ <;>
    norm_num [witnessContract, expectedRevenue,
      breakEvenShare, ownershipPayoff, residualPayoff,
      expectedOwnershipPayoff, expectedResidualPayoff,
      investorSpread, entrepreneurSpread, revenuePayoff,
      profitPayoff, fixedPayoff, flooredPayoff,
      cappedPayoff, blendedPayoff, assetPayoff]

#print axioms StateContingentOwnershipContracts.witness_concrete

end StateContingentOwnershipContracts
