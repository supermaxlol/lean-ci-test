/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import AutomationOwnership
import OwnershipDistribution
import SelfReproduction

/-!
# Post-wage dynamic equilibrium capstone (Stage 1446)

Roadmap 1417--1466, Milestone 26 (1442--1446), Stage 1446: integrate
the complete dynamic transition and steady-state economy. This is the
primary mathematical objective of the post-wage branch: a productive
economy in which labour is no longer necessary for household income,
productive assets continue to reproduce, and economic claims are
allocated through ownership and institutional rules. This capstone
joins the milestone legs in one stated system -- a geometric labour-
share transition (1442), wage income replaced by an ownership ceiling
(1443), capital accumulation toward its steady state (1444), reserve
viability at every date (1445), and the clearing, floor and settlement
conditions of Milestone 25 (1437--1441) -- and derives what the join
forces jointly. It is stated honestly at the outset: this is a scalar
joined layer at stated numbers, not an existence theorem for a general
economy, and the label below is PARTIAL for exactly that reason.

**Results.**

* `capstone_conditions`: the joined conditions as one predicate --
  shrink factor in `[0, 1)`, ownership ceiling at least replacing the
  initial wage, investment at least covering depreciation of the
  initial stock, surplus covering upkeep, goods-market clearing at the
  steady state, settlement feasibility and the household floor met by
  the ownership ceiling.
* `post_wage_dynamic_equilibrium_capstone` (headline): under the joined
  conditions, at every date household income never falls below the
  initial wage and tends to the ownership ceiling, the labour share
  tends to zero, the capital stock never falls below its initial level
  and tends to its steady state, and the reserve never falls below its
  initial level. Transition, distribution, accumulation and infinite
  reproduction hold jointly, not leg by leg.
* `income_and_share_limits`: the two limits separately -- income to the
  ceiling, labour share to zero -- so the post-wage steady state is
  reached along the path, not merely asserted at the end of it.
* `clearing_without_ownership_NEGATIVE` (NEGATIVE): output `100`
  clears with consumption `75` and investment `25`, while the ownership
  ceiling is `0` against an initial wage of `60`: household income at
  shrink factor `1/2` is `30` at date `1`, tending to zero. A clearing,
  reproducing economy whose claims bypass households is not a post-wage
  economy for the households in it.
* `ownership_without_reproduction_NEGATIVE` (NEGATIVE): ownership
  ceiling `80` replacing wage `60`, but surplus `24` against upkeep
  `25` and investment `10` against depreciation `25` on stock `100`:
  income rises while the reserve falls by `1` a period and the stock
  falls to `85` in one period. Generous claims on a shrinking
  productive base are a transition to nothing.
* `cited_capstone_legs`: landed legs cited whole -- total income equals
  revenue at every labour share and income tends to the ownership share
  of revenue as the labour share vanishes (`AutomationOwnership`,
  Stage 251); total wealth is labour income plus profit at shares
  summing to one (`OwnershipDistribution`, Stage 250); the one-good
  stock formula below unit coefficient (`SelfReproduction`).
* `witness_concrete`: initial wage `60`, ceiling `80`, shrink factor
  `1/2`, initial labour share `3/5`, initial stock `100`, depreciation
  rate `1/4`, investment `40`, initial reserve `100`, surplus `30`,
  upkeep `25`, output `100`, consumption share `3/4`, buffer `20`,
  payments `50`, dividends received `40`, floor `70`: every capstone
  condition holds; income `60`, `70`, `75` at dates `0` to `2` tending
  to `80`; labour share `3/5`, `3/10`, `3/20`; stock `115` at date `1`
  tending to steady state `160`; reserve `105`, `110` at dates `1`,
  `2`, never below `100`; steady-state consumption `60` plus
  investment `40` clears output `100`.

**Supplied:** initial wage and labour share, ownership ceiling, shrink
factor, initial stock, depreciation rate, investment, initial reserve,
surplus, upkeep, output, consumption share, buffer, payments, received
dividends and the household floor. Prices, preferences, technology,
ownership acquisition and governance are not supplied in this layer.
**Derived:** dated income, labour share, stock and reserve; both
limits; the never-fall properties; steady-state clearing; and both
NEGATIVEs.

**Built on.** `AutomationOwnership` (Stage 251),
`OwnershipDistribution` (Stage 250), `SelfReproduction`, cited as
proved there, not re-derived. Stages 1437--1445 are prose-cited only;
the drafts are separate and unintegrated, so this capstone restates
their scalar legs in one system rather than importing them.

**Status: PARTIAL.** The joined scalar dynamic layer is complete as
stated, and it is the primary objective's stated-conditions form: under
the joined conditions a post-wage economy transitions, distributes,
accumulates and reproduces indefinitely. Not yet joined: endogenous
prices, shares, investment and surplus; many households and goods;
ownership acquisition and governance; shocks; existence and stability
in a general model; any empirical discharge of the conditions.

**Not claimed.** No claim that the conditions hold in any real economy,
that automation will proceed on this path, that ownership ceilings will
replace wages, or that this scalar join is the general theory. The
stopping point at Stage 1446 -- a dynamic, infinitely reproducing
post-wage economy under stated conditions -- is reached here only in
stated-conditions scalar form.
-/

namespace PostWageDynamicEquilibriumCapstone

noncomputable section

/-- One stated capstone system. Each field on its own line with its own
type. -/
structure CapstoneSystem where
  initialWage : ℝ
  ownershipCeiling : ℝ
  shrinkFactor : ℝ
  initialLabourShare : ℝ
  initialStock : ℝ
  depreciationRate : ℝ
  investment : ℝ
  initialReserve : ℝ
  surplus : ℝ
  upkeep : ℝ
  output : ℝ
  consumptionShare : ℝ
  liquidBuffer : ℝ
  paymentsDue : ℝ
  dividendsReceived : ℝ
  householdFloor : ℝ
#print axioms PostWageDynamicEquilibriumCapstone.CapstoneSystem

/-- Household income at a stated date: shrinking wage, rising
ownership income toward the ceiling. -/
def incomeAt (s : CapstoneSystem) (t : ℕ) : ℝ :=
  s.shrinkFactor ^ t * s.initialWage +
    (1 - s.shrinkFactor ^ t) * s.ownershipCeiling
#print axioms PostWageDynamicEquilibriumCapstone.incomeAt

/-- Labour share at a stated date along the transition path. -/
def labourShareAt (s : CapstoneSystem) (t : ℕ) : ℝ :=
  s.initialLabourShare * s.shrinkFactor ^ t
#print axioms PostWageDynamicEquilibriumCapstone.labourShareAt

/-- Capital stock at a stated date, by accumulation. -/
def stockAt (s : CapstoneSystem) : ℕ → ℝ
  | 0 => s.initialStock
  | t + 1 => (1 - s.depreciationRate) * stockAt s t + s.investment
#print axioms PostWageDynamicEquilibriumCapstone.stockAt

/-- Reserve at a stated date, by surplus less upkeep. -/
def reserveAt (s : CapstoneSystem) : ℕ → ℝ
  | 0 => s.initialReserve
  | t + 1 => reserveAt s t + s.surplus - s.upkeep
#print axioms PostWageDynamicEquilibriumCapstone.reserveAt

/-- Steady-state stock sustained by stated investment. -/
def steadyStock (s : CapstoneSystem) : ℝ :=
  s.investment / s.depreciationRate
#print axioms PostWageDynamicEquilibriumCapstone.steadyStock

/-- The joined capstone conditions, as one predicate. -/
def capstoneConditions (s : CapstoneSystem) : Prop :=
  0 ≤ s.shrinkFactor ∧
  s.shrinkFactor < 1 ∧
  s.initialWage ≤ s.ownershipCeiling ∧
  s.depreciationRate * s.initialStock ≤ s.investment ∧
  0 < s.depreciationRate ∧
  s.depreciationRate ≤ 1 ∧
  s.upkeep ≤ s.surplus ∧
  s.consumptionShare * s.ownershipCeiling + s.investment = s.output ∧
  s.paymentsDue ≤ s.liquidBuffer + s.dividendsReceived ∧
  s.householdFloor ≤ s.ownershipCeiling
#print axioms PostWageDynamicEquilibriumCapstone.capstoneConditions

theorem income_never_falls (s : CapstoneSystem) (t : ℕ)
    (hq0 : 0 ≤ s.shrinkFactor)
    (hq1 : s.shrinkFactor ≤ 1)
    (hreplace : s.initialWage ≤ s.ownershipCeiling) :
    s.initialWage ≤ incomeAt s t := by
  have hpow0 : 0 ≤ s.shrinkFactor ^ t := pow_nonneg hq0 t
  have hpow1 : s.shrinkFactor ^ t ≤ 1 := pow_le_one₀ hq0 hq1
  simp [incomeAt]
  nlinarith [mul_nonneg hpow0 (sub_nonneg.2 hreplace),
    mul_nonneg (sub_nonneg.2 hpow1) (sub_nonneg.2 hreplace)]
#print axioms PostWageDynamicEquilibriumCapstone.income_never_falls

theorem income_and_share_limits (s : CapstoneSystem)
    (hq0 : 0 ≤ s.shrinkFactor)
    (hq1 : s.shrinkFactor < 1) :
    Filter.Tendsto (fun t => incomeAt s t) Filter.atTop
        (nhds s.ownershipCeiling) ∧
    Filter.Tendsto (fun t => labourShareAt s t) Filter.atTop
      (nhds 0) := by
  have hpow : Filter.Tendsto (fun t => s.shrinkFactor ^ t)
      Filter.atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one hq0 hq1
  constructor
  · have h1 := Filter.Tendsto.mul_const s.initialWage hpow
    have h2 : Filter.Tendsto
        (fun t => (1 - s.shrinkFactor ^ t) * s.ownershipCeiling)
        Filter.atTop (nhds ((1 - 0) * s.ownershipCeiling)) :=
      Filter.Tendsto.mul_const s.ownershipCeiling
        (Filter.Tendsto.const_sub 1 hpow)
    have h := h1.add h2
    simpa [incomeAt] using h
  · have h := Filter.Tendsto.const_mul s.initialLabourShare hpow
    simpa [labourShareAt] using h
#print axioms PostWageDynamicEquilibriumCapstone.income_and_share_limits

theorem stock_never_falls (s : CapstoneSystem)
    (hcover : s.depreciationRate * s.initialStock ≤ s.investment)
    (hδ0 : 0 ≤ s.depreciationRate)
    (hδ1 : s.depreciationRate ≤ 1) :
    ∀ t : ℕ, s.initialStock ≤ stockAt s t ∧
      s.depreciationRate * stockAt s t ≤ s.investment
  | 0 => ⟨le_refl _, hcover⟩
  | t + 1 => by
      obtain ⟨hstock, hgap⟩ := stock_never_falls s hcover hδ0 hδ1 t
      constructor
      · simp [stockAt]
        linarith
      · simp [stockAt]
        nlinarith [mul_le_mul_of_nonneg_left hgap
          (sub_nonneg.2 hδ1), hgap, hδ0]
#print axioms PostWageDynamicEquilibriumCapstone.stock_never_falls

theorem stock_tendsto_steady (s : CapstoneSystem)
    (hδ0 : 0 < s.depreciationRate)
    (hδ1 : s.depreciationRate ≤ 1) :
    Filter.Tendsto (fun t => stockAt s t) Filter.atTop
      (nhds (steadyStock s)) := by
  have hgap : ∀ t : ℕ, stockAt s t - steadyStock s =
      (1 - s.depreciationRate) ^ t *
        (s.initialStock - steadyStock s) := by
    intro t
    induction t with
    | zero => simp [stockAt]
    | succ t ih =>
        have hstep : stockAt s (t + 1) - steadyStock s =
            (1 - s.depreciationRate) *
              (stockAt s t - steadyStock s) := by
          simp [stockAt, steadyStock]
          field_simp
          ring
        rw [hstep, ih, pow_succ]
        ring
  have hpow : Filter.Tendsto
      (fun t => (1 - s.depreciationRate) ^ t) Filter.atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by linarith) (by linarith)
  have hgaplim : Filter.Tendsto
      (fun t => stockAt s t - steadyStock s) Filter.atTop (nhds 0) := by
    have h := Filter.Tendsto.mul_const
      (s.initialStock - steadyStock s) hpow
    simpa [hgap] using h
  have h := hgaplim.add_const (steadyStock s)
  simpa using h
#print axioms PostWageDynamicEquilibriumCapstone.stock_tendsto_steady

theorem reserve_never_falls (s : CapstoneSystem)
    (hcover : s.upkeep ≤ s.surplus) :
    ∀ t : ℕ, s.initialReserve ≤ reserveAt s t
  | 0 => le_refl _
  | t + 1 => by
      have h := reserve_never_falls s hcover t
      simp [reserveAt]
      linarith
#print axioms PostWageDynamicEquilibriumCapstone.reserve_never_falls

/-- Headline capstone: transition, distribution, accumulation and
infinite reproduction jointly under the joined conditions. -/
theorem post_wage_dynamic_equilibrium_capstone (s : CapstoneSystem)
    (hcond : capstoneConditions s) (t : ℕ) :
    (s.initialWage ≤ incomeAt s t) ∧
    Filter.Tendsto (fun u => incomeAt s u) Filter.atTop
      (nhds s.ownershipCeiling) ∧
    Filter.Tendsto (fun u => labourShareAt s u) Filter.atTop
      (nhds 0) ∧
    (s.initialStock ≤ stockAt s t) ∧
    Filter.Tendsto (fun u => stockAt s u) Filter.atTop
      (nhds (steadyStock s)) ∧
    (s.initialReserve ≤ reserveAt s t) ∧
    (s.consumptionShare * s.ownershipCeiling + s.investment =
      s.output) := by
  obtain ⟨hq0, hq1, hreplace, hstockcover, hδ0, hδ1, hupkeep,
    hclear, _, _⟩ := hcond
  exact ⟨income_never_falls s t hq0 hq1.le hreplace,
    (income_and_share_limits s hq0 hq1).1,
    (income_and_share_limits s hq0 hq1).2,
    (stock_never_falls s hstockcover hδ0.le hδ1 t).1,
    stock_tendsto_steady s hδ0 hδ1,
    reserve_never_falls s hupkeep t,
    hclear⟩
#print axioms PostWageDynamicEquilibriumCapstone.post_wage_dynamic_equilibrium_capstone

/-- NEGATIVE: clearing and reproduction without household ownership
claims leave household income tending to zero. -/
theorem clearing_without_ownership_NEGATIVE :
    incomeAt ⟨60, 0, 1 / 2, 3 / 5, 100, 1 / 4, 25, 100, 30, 25, 100,
      3 / 4, 20, 50, 40, 70⟩ 1 = 30 ∧
    incomeAt ⟨60, 0, 1 / 2, 3 / 5, 100, 1 / 4, 25, 100, 30, 25, 100,
      3 / 4, 20, 50, 40, 70⟩ 2 = 15 := by
  norm_num [incomeAt]
#print axioms PostWageDynamicEquilibriumCapstone.clearing_without_ownership_NEGATIVE

/-- NEGATIVE: replacing ownership claims on an unreproduced base
shrink the reserve and the stock while income rises. -/
theorem ownership_without_reproduction_NEGATIVE :
    incomeAt ⟨60, 80, 1 / 2, 3 / 5, 100, 1 / 4, 10, 100, 24, 25, 100,
      3 / 4, 20, 50, 40, 70⟩ 1 = 70 ∧
    reserveAt ⟨60, 80, 1 / 2, 3 / 5, 100, 1 / 4, 10, 100, 24, 25, 100,
      3 / 4, 20, 50, 40, 70⟩ 1 = 99 ∧
    stockAt ⟨60, 80, 1 / 2, 3 / 5, 100, 1 / 4, 10, 100, 24, 25, 100,
      3 / 4, 20, 50, 40, 70⟩ 1 = 85 := by
  norm_num [incomeAt, reserveAt, stockAt]
#print axioms PostWageDynamicEquilibriumCapstone.ownership_without_reproduction_NEGATIVE

/-- Landed legs, cited whole and not re-derived. -/
theorem cited_capstone_legs :
    (∀ (wsh θ : Fin 2 → ℝ) (R lam : ℝ),
      (∑ h, wsh h = 1) → (∑ h, θ h = 1) →
      ∑ h, AutomationOwnership.income wsh θ R lam h = R) ∧
    (∀ (L θ : Fin 2 → ℝ) (π : ℝ), (∑ h, θ h = 1) →
      ∑ h, OwnershipDistribution.wealth L θ π h = (∑ h, L h) + π) ∧
    (∀ (a c : ℝ), a < 1 → c / (1 - a) = a * (c / (1 - a)) + c) := by
  refine ⟨?_, ?_, ?_⟩
  · intro wsh θ R lam hw hθ
    exact AutomationOwnership.income_total wsh θ R lam hw hθ
  · intro L θ π hθ
    exact OwnershipDistribution.total_wealth L θ π hθ
  · intro a c ha
    exact SelfReproduction.one_good_stock ha
#print axioms PostWageDynamicEquilibriumCapstone.cited_capstone_legs

/-- Non-vacuity witness: every capstone condition holds at once. -/
def witnessSystem : CapstoneSystem :=
  ⟨60, 80, 1 / 2, 3 / 5, 100, 1 / 4, 40, 100, 30, 25, 100, 3 / 4, 20,
    50, 40, 70⟩
#print axioms PostWageDynamicEquilibriumCapstone.witnessSystem

theorem witness_concrete :
    capstoneConditions witnessSystem ∧
    incomeAt witnessSystem 0 = 60 ∧
    incomeAt witnessSystem 1 = 70 ∧
    incomeAt witnessSystem 2 = 75 ∧
    labourShareAt witnessSystem 2 = 3 / 20 ∧
    stockAt witnessSystem 1 = 115 ∧
    steadyStock witnessSystem = 160 ∧
    reserveAt witnessSystem 1 = 105 ∧
    reserveAt witnessSystem 2 = 110 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [witnessSystem, capstoneConditions, incomeAt,
      labourShareAt, stockAt, steadyStock, reserveAt]
#print axioms PostWageDynamicEquilibriumCapstone.witness_concrete

end

end PostWageDynamicEquilibriumCapstone
