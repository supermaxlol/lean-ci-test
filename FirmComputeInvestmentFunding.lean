/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed

**Batch F hollow audit.** PARTIAL funding identity. Allocated saving and retained reserve are supplied, and subscriptions are defined from them. Household allocation choice is OPEN.
 Subscriptions existential witness is defined sum, first conjunct rfl. Funding identity aggregation is substantive under supplied finance, cash and capex identifications.

-/
import ComputeCapitalTransition
import ComputeFirmBudgetPath
import ComputeReplacementPolicy
import ComputeProjectFinanceability
import ComputeClaims
import JointHouseholdSaving

/-!
Status: PARTIAL. Subscriptions are defined as allocated saving plus retained reserve. Allocation and reserve are supplied. Household choice is not derived.
# Firm compute investment funded (Stage 1173)

Stage 1147 derived compute investment `I_t` and Stage 1149 gave one firm a dated
budget, but neither said where the money for investment comes from in the
consolidated economy: Stage 1140's subscriptions `S` were supplied, and Stage
1130's household saving was already fully allocated to goods capital. This
stage is the funding identity that closes that gap at one date. Goods
investment plus compute investment in money terms is household saving plus
retained operator cash, each term named, and no term appears from outside the
economy:

`invGoods + q * I_t = savings + retained`.

The funds are ownership saving and retained earnings only. No debt instrument
and no interest payment appears anywhere in the identity; that is the
interest-free constraint stated as accounting, not assumed away.

**Supplied:** the allocation of saving between goods and compute capital
(portfolio choice is Stage 1182), the distribution policy, prices, and the
dated budget lines of Stage 1149. **Derived:** total fundable investment, the
subscriptions `S` of Stage 1140 as allocated saving plus retained reserve, and
the replacement fundability condition against Stage 1150's requirement.

* `funding_identity` (headline): summing Stage 1149's budget identity over
  operators, with aggregate finance-in equal to the saving allocated to
  operators and aggregate cash unchanged across the date, total investment
  (goods plus aggregate capex) equals household saving plus aggregate retained
  operating cash. Stage 1149 is one firm's budget; this consolidates firms and
  households.
* `subscriptions_defined_from_supplied_parts`: Stage 1140's `S` for a project is allocated
  household saving plus retained reserve, so `financeable_iff` (through Stage
  1149's `financeable_budget`) reads: financeable exactly when construction,
  the outside option and the buffer fit inside actual funds. `S` is derived,
  not supplied. Clearing the subscription market is Stage 1207; this is the
  identity it must respect.
* `replacement_funded_iff`: capacity-preserving investment
  (`I_t = required t`, Stage 1150) is fundable exactly when
  `q * required t ≤ savings + retained - invGoods`, and when actual investment
  is exactly funded the funds gap against replacement is `q * shortfall t`:
  a capacity shortfall and a funds shortfall are the same number in money.
* `no_external_funds`: investment is bounded by domestic saving plus retained
  cash; zero saving and zero retained cash mean zero investment of both kinds.
* `distribution_crowds_out`: raising distributions by `Δ` at fixed receipts,
  operating lines and saving lowers fundable compute investment by exactly
  `Δ`: the dated funding-margin form of Stage 1149's `payout_unfunds_path`.
* `derived_investment_terms`: the named terms at Stages 1130/1147 values —
  goods investment is next date's capital, household capital holdings sum to
  it (`capital_clears`), incomes exhaust output (`incomes_exhaust`), and
  `q * I_t` plus the resource cost is derived spending `M_t`
  (`spending_split`).
* `unfunded_investment_impossible` (NEGATIVE): an investment plan above
  saving plus retained cash satisfies no funding identity, and splitting the
  available funds by ownership shares creates nothing (Stage 1126
  `claims_conserve`): claims on funds add up to the funds.
* `unfunded_capex_insolvent` (NEGATIVE): capex above opening cash plus dated
  inflows less operating lines and distributions makes the Stage 1149 budget
  insolvent at the next date. Investment plans are not self-financing by
  declaration.
* `double_funded` (NEGATIVE): counting a reserve as funds on top of saving
  plus retained cash overstates funds by exactly the reserve: the investment
  form of Stage 1149's `reserve_double_count`. The reserve is already inside
  retained cash; it cannot also fund distributions and investment.

**Built on.** Stage 1147 (`inv`, `resourceCost`, `spending_split`), Stage 1149
(`Budget`, `budget_identity`, `financeable_budget`, `payout_unfunds_path`,
`reserve_double_count`), Stage 1150 (`required`, `shortfall`), Stage 1140
(`financeable_iff`), Stage 1126 (`claims_conserve`), Stage 1130 (`kap`,
`capital_clears`, `incomes_exhaust`). Stage 1169 supplies the investment
motive; this stage proves funding, not motive, and does not import it.

**Status: PARTIAL.** The funding identity, defined subscriptions and
replacement fundability are proved for the stated date, but the allocation of
saving between goods and compute capital and the distribution policy are
supplied, no subscription market clears (Stage 1207), and no joint
goods/labour/compute equilibrium is claimed (Stage 1174).

**Not claimed.** Any equilibrium, any number about a real economy.
-/

namespace FirmComputeInvestmentFunding

open Finset

/-- A date's investment is funded: goods investment plus compute investment
in money terms equals household saving plus retained operator cash, with both
fund sources non-negative. There is no external-funds term. -/
structure Funding (savings retained invGoods invComputeCash : ℝ) : Prop where
  identity : invGoods + invComputeCash = savings + retained
  savings_nonneg : 0 ≤ savings
  retained_nonneg : 0 ≤ retained

/-- Investment is fundable from saving plus retained cash when it fits inside
them; unspent funds remain as retained cash. -/
def Fundable (savings retained invGoods invComputeCash : ℝ) : Prop :=
  invGoods + invComputeCash ≤ savings + retained ∧
    0 ≤ savings ∧ 0 ≤ retained

/-- One operator's retained operating cash at date `t`: receipts and resale
proceeds less operating lines and distributions, before capex and finance.
This is the retained term of the funding identity, read off Stage 1149's
budget lines. -/
def retainedOf (b : ComputeFirmBudgetPath.Budget) (t : ℕ) : ℝ :=
  b.receipts t + b.resaleProceeds t - b.inputCost t - b.wages t
    - b.maintenance t - b.distributions t

/-- **The funding identity.** Summing Stage 1149's budget identity over
operators: if aggregate finance-in is the household saving allocated to
operators (the rest of saving funding goods investment), aggregate cash is
unchanged across the date, and aggregate capex is the compute investment bill,
then goods plus compute investment equals household saving plus aggregate
retained operating cash. No investment appears from outside the economy. -/
theorem funding_identity {J : Type*} [Fintype J]
    (b : J → ComputeFirmBudgetPath.Budget) (t : ℕ)
    {savings invGoods invComputeCash : ℝ}
    (hfin : (∑ j, (b j).financeIn t) = savings - invGoods)
    (hcash : (∑ j, (b j).cash (t + 1)) = ∑ j, (b j).cash t)
    (hcapex : (∑ j, (b j).capex t) = invComputeCash)
    (hsav : 0 ≤ savings)
    (hret : 0 ≤ ∑ j, retainedOf (b j) t) :
    Funding savings (∑ j, retainedOf (b j) t) invGoods invComputeCash ∧
      invGoods + invComputeCash
        = savings + ∑ j, retainedOf (b j) t := by
  have hper : ∀ j, (b j).capex t = retainedOf (b j) t + (b j).financeIn t
      + ((b j).cash t - (b j).cash (t + 1)) := by
    intro j
    have hstep := ComputeFirmBudgetPath.budget_identity (b := b j) t
    unfold retainedOf
    linarith [hstep]
  have hsum : (∑ j, (b j).capex t)
      = ∑ j, (retainedOf (b j) t + (b j).financeIn t
          + ((b j).cash t - (b j).cash (t + 1))) :=
    Finset.sum_congr rfl fun j _ => hper j
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib,
    Finset.sum_sub_distrib, hcash, sub_self, add_zero, hcapex, hfin] at hsum
  have hid : invGoods + invComputeCash
      = savings + ∑ j, retainedOf (b j) t := by linarith [hsum]
  exact ⟨⟨hid, hsav, hret⟩, hid⟩

/-- **Subscriptions are derived.** Stage 1140's `S` is allocated household
saving plus retained reserve: with opening cash what remains of those funds
after construction `K` and the outside option `R`, solvency over the horizon
is exactly construction, outside option and buffer fitting inside actual
funds (Stage 1140 `financeable_iff` through Stage 1149
`financeable_budget`). -/
theorem subscriptions_defined_from_supplied_parts (b : ComputeFirmBudgetPath.Budget)
    (alloc retainedReserve K R : ℝ) (T : ℕ)
    (hcash : b.cash0 = (alloc + retainedReserve) - (K + R)) :
    ∃ S : ℝ, S = alloc + retainedReserve ∧
      (b.Solvent T ↔ K + R
        + FormationLedgerCore.bufferNeeded ((List.range T).map b.net) ≤ S) :=
  ⟨alloc + retainedReserve, rfl,
    ComputeFirmBudgetPath.financeable_budget (b := b)
      (alloc + retainedReserve) K R T hcash⟩

/-- **Replacement is fundable exactly when its bill fits the funds left after
goods investment.** And when actual investment `I t` is exactly funded, the
funds gap against capacity-preserving replacement is `q * shortfall t`
(Stage 1150): the capacity shortfall priced at `q`. -/
theorem replacement_funded_iff {Kc I δw δr δo : ℕ → ℝ}
    {q savings retained invGoods : ℝ} (t : ℕ)
    (hsav : 0 ≤ savings) (hret : 0 ≤ retained) :
    (Fundable savings retained invGoods
        (q * ComputeReplacementPolicy.required Kc δw δr δo t) ↔
      q * ComputeReplacementPolicy.required Kc δw δr δo t
        ≤ savings + retained - invGoods) ∧
    (Funding savings retained invGoods (q * I t) →
      q * ComputeReplacementPolicy.required Kc δw δr δo t
          - (savings + retained - invGoods)
        = q * ComputeReplacementPolicy.shortfall Kc I δw δr δo t) := by
  constructor
  · unfold Fundable
    constructor
    · intro h; linarith [h.1]
    · intro h; exact ⟨by linarith [h], hsav, hret⟩
  · intro hfund
    have hgap : q * ComputeReplacementPolicy.shortfall Kc I δw δr δo t
        = q * ComputeReplacementPolicy.required Kc δw δr δo t - q * I t := by
      unfold ComputeReplacementPolicy.shortfall
      ring
    linarith [hfund.identity, hgap]

/-- **No external funds.** Funded investment is bounded by domestic saving
plus retained cash, and with neither source there is no investment of either
kind. -/
theorem no_external_funds {savings retained invGoods invComputeCash : ℝ}
    (hfund : Funding savings retained invGoods invComputeCash)
    (hgoods : 0 ≤ invGoods) (hcompute : 0 ≤ invComputeCash) :
    invGoods + invComputeCash ≤ savings + retained ∧
      (savings = 0 → retained = 0 → invGoods = 0 ∧ invComputeCash = 0) := by
  refine ⟨le_of_eq hfund.identity, fun hsav hret => ?_⟩
  rw [hsav, hret] at hfund
  constructor <;> linarith [hfund.identity, hgoods, hcompute]

/-- **Distributions crowd out investment one for one.** Raising distributions
by `Δ` at fixed receipts, resale proceeds and operating lines lowers retained
cash by `Δ`, and at fixed saving and goods investment lowers funded compute
investment by exactly `Δ`. -/
theorem distribution_crowds_out
    {b b' : ComputeFirmBudgetPath.Budget} {savings invGoods c c' Δ : ℝ}
    (t : ℕ)
    (hrec : b'.receipts t = b.receipts t)
    (hresale : b'.resaleProceeds t = b.resaleProceeds t)
    (hin : b'.inputCost t = b.inputCost t)
    (hwages : b'.wages t = b.wages t)
    (hmaint : b'.maintenance t = b.maintenance t)
    (hdist : b'.distributions t = b.distributions t + Δ)
    (hfund : Funding savings (retainedOf b t) invGoods c)
    (hfund' : Funding savings (retainedOf b' t) invGoods c') :
    retainedOf b' t = retainedOf b t - Δ ∧ c' = c - Δ := by
  have hret : retainedOf b' t = retainedOf b t - Δ := by
    unfold retainedOf
    rw [hrec, hresale, hin, hwages, hmaint, hdist]
    ring
  exact ⟨hret, by linarith [hfund.identity, hfund'.identity, hret]⟩

/-- **The named terms at Stage 1130/1147 values.** Goods investment is next
date's capital and household holdings sum to it; incomes exhaust output; the
compute bill plus the resource cost is derived spending. A funding identity
at these values is therefore an identity between named economic quantities,
not free variables. -/
theorem derived_investment_terms {ι : Type*} [Fintype ι] {A α β K0 : ℝ}
    (hA : 0 < A) (hα : 0 < α) (hβ : 0 < β) (hK0 : 0 < K0)
    (θ lam q : ℝ) (hq : q ≠ 0)
    (h : JointHouseholdSaving.Households ι K0) (t : ℕ)
    {savings retained : ℝ}
    (hfund : Funding savings retained (JointHouseholdSaving.Kp A α β K0 (t + 1))
      (q * ComputeCapitalTransition.inv A α β K0 θ lam q h t)) :
    JointHouseholdSaving.Kp A α β K0 (t + 1)
        + q * ComputeCapitalTransition.inv A α β K0 θ lam q h t
      = savings + retained ∧
    (∑ i, JointHouseholdSaving.kap A α β K0 h i (t + 1))
      = JointHouseholdSaving.Kp A α β K0 (t + 1) ∧
    (∑ i, JointHouseholdSaving.inc A α β K0 h i t)
      = JointHouseholdSaving.Yp A α β K0 t ∧
    q * ComputeCapitalTransition.inv A α β K0 θ lam q h t
        + ComputeCapitalTransition.resourceCost A α β K0 θ lam h t
      = ComputationalOwnershipEquilibrium.M A α β K0 θ h t :=
  ⟨hfund.identity,
    JointHouseholdSaving.capital_clears hA hα hβ hK0 h (t + 1),
    JointHouseholdSaving.incomes_exhaust hA hα hβ hK0 h t,
    ComputeCapitalTransition.spending_split (A := A) (α := α) (β := β)
      (K0 := K0) hq θ lam h t⟩

/-- **NEGATIVE: unfunded investment is impossible.** A plan above saving plus
retained cash satisfies no funding identity, and ownership claims on the
available funds add up to exactly those funds (Stage 1126
`claims_conserve`), still below the plan. Declaring investment does not fund
it. -/
theorem unfunded_investment_impossible {H : Type*} [Fintype H]
    (α : H → ℝ) (hsum : ∑ i, α i = 1)
    {savings retained invGoods invComputeCash : ℝ}
    (hgt : savings + retained < invGoods + invComputeCash) :
    ¬ Funding savings retained invGoods invComputeCash ∧
      (∑ i, α i * (savings + retained)) = savings + retained ∧
      (∑ i, α i * (savings + retained)) < invGoods + invComputeCash := by
  have hclaims := ComputeClaims.claims_conserve α hsum (savings + retained)
  exact ⟨fun hfund => by linarith [hfund.identity, hgt], hclaims,
    by rw [hclaims]; exact hgt⟩

/-- **NEGATIVE: unfunded capex is insolvency.** Capex that takes dated
outflows above opening cash plus inflows makes the Stage 1149 budget
insolvent at the next date; the funding gap cannot be booked away. -/
theorem unfunded_capex_insolvent (b : ComputeFirmBudgetPath.Budget) (t : ℕ)
    (hgt : b.cash t + b.receipts t + b.resaleProceeds t + b.financeIn t
      < b.inputCost t + b.wages t + b.maintenance t + b.capex t
        + b.distributions t) :
    ¬ b.Solvent (t + 1) := by
  intro hsolv
  have hclose : 0 ≤ b.cash (t + 1) := hsolv (t + 1) (le_refl _)
  have hstep := ComputeFirmBudgetPath.budget_identity (b := b) t
  linarith [hclose, hstep, hgt]

/-- **NEGATIVE: a reserve counted on top of retained cash double-funds
investment.** The reserve is already inside retained cash (Stage 1149
`reserve_double_count`); an investment plan sized against saving plus
retained plus reserve overstates funds by exactly the reserve and satisfies
no funding identity. -/
theorem double_funded {savings retained invGoods invComputeCash reserve : ℝ}
    (hres : 0 < reserve)
    (hplan : invGoods + invComputeCash = savings + retained + reserve) :
    (savings + retained + reserve) - (savings + retained) = reserve ∧
      ¬ Funding savings retained invGoods invComputeCash :=
  ⟨by ring, fun hfund => by linarith [hfund.identity, hplan, hres]⟩

end FirmComputeInvestmentFunding

#print axioms FirmComputeInvestmentFunding.funding_identity
#print axioms FirmComputeInvestmentFunding.subscriptions_defined_from_supplied_parts
#print axioms FirmComputeInvestmentFunding.replacement_funded_iff
#print axioms FirmComputeInvestmentFunding.no_external_funds
#print axioms FirmComputeInvestmentFunding.distribution_crowds_out
#print axioms FirmComputeInvestmentFunding.derived_investment_terms
#print axioms FirmComputeInvestmentFunding.unfunded_investment_impossible
#print axioms FirmComputeInvestmentFunding.unfunded_capex_insolvent
#print axioms FirmComputeInvestmentFunding.double_funded
