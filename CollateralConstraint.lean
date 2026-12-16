/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import DebtRegimeEquilibrium
import EndogenousComputeSubscriptions
import CostlyVerification
import ComputeProjectFinanceability

/-!
# Collateral constraint (Stage 1295)

Milestone 8 runs one restricted economy with interest-bearing debt
banned (R0) and allowed (R1). Stage 1292 added the regime overlay,
with the collateral share `χ` carried in `DebtTerms.collateralShare`
and rationing at the cap derived. This stage makes the collateral
bound operator-level: an operator may borrow at most
`χ * landValue i`, where `landValue i` is pledgeable land value.
The bound is per operator; the aggregate bound is the sum of the
operator bounds (`aggregate_borrowing_bound`). The aggregate debt
stock of Stage 1292 does not by itself see this distribution, and
this stage does not pretend otherwise. Receivables are not
collateral in this milestone, so the Stage 1252 recognition gap
stays unfundable in both arms.

**Results.** `zero_land_zero_borrowing`: zero pledgeable land gives
a zero borrowing bound, and any non-negative debt within the bound
is zero. Headline: `zero_land_investment_r1_zero` — a zero-land
operator with zero own funds invests zero in R1, however large the
amount sought — while `zero_land_investment_r0_positive` — the same
operator invests the full amount sought, positively, in R0 when
profit-sharing subscriptions clear in the Stage 1207 sense (sought
between retained cash and retained cash plus aggregate saving),
shares being issued against future profit with no collateral. The
gap is quantified exactly (`investment_gap_quantified`): it is the
amount sought. Investment in R1 is monotone in the pledgeability
share `χ` and in land value (`investment_r1_mono_chi`,
`investment_r1_mono_land`), the comparative statics Stage 1310
states as predictions. When the bound covers the amount sought,
R1 investment is the amount sought
(`investment_r1_eq_sought_of_bound`): collateral binds only below
that point. `pledgeable_coverage_necessary` transports Stage 301
`collateral_necessary`: break-even at face `I` with limited
liability requires receipts plus pledgeable collateral to cover
`I` in every positive-probability state. A cleared R0 subscription
also makes the project financeable in the Stage 1140 sense
whenever construction, outside option and buffer fit inside the
amount sought (`r0_financeable_of_clearing`).

**NEGATIVE.** `collateral_not_productivity`: two operators
identical in gross return, own funds and amount sought, differing
only in land, invest differently in R1 — allocation by pledgeable
wealth, not by return. `r0_access_not_free`: R0 access requires
subscribers' saving to exist; with zero aggregate saving and zero
retained cash no subscription issue clears (Stage 1207
`subscriptions_cannot_exceed_saving`), and a zero-land,
zero-own-funds operator with zero subscribed funds invests zero
in R0 as well. Ownership does not create funds from nothing; it
removes the collateral gate, not the saving bound.

**Built on.** Stage 1292 `DebtRegimeEquilibrium` (`DebtTerms`,
`DebtTermsValid`, the collateral share in the toggle), Stage 1207
`EndogenousComputeSubscriptions` (`SubscriptionMarket`,
`subscribed`, `Clears`, `subscription_clearing_exists`,
`subscriptions_cannot_exceed_saving`), Stage 301
`CostlyVerification` (`collateral_necessary`), Stage 1140
`ComputeProjectFinanceability` (`financeable_iff`).

**Status: PARTIAL.** The headline inequality is proved as stated,
at operator level, for funding access. Land values and `χ` are
supplied: no land market exists in the base, and nothing here
derives pledgeable value from prices, title quality or
enforcement. The R0 leg is one subscription market at one date
(Stage 1207's scope); repeated rounds and the audit cost of
verifying the profit being shared are Stage 1301.

**Not claimed.** That land is unproductive, that zero-land
operators have higher returns, any welfare ranking of the arms
(Stage 1299), or any number about a real economy. The theorem is
about funding access under a stated bound, not about land
productivity.
-/

namespace CollateralConstraint

open Finset

variable {ι : Type*} [Fintype ι]

/-- Operator-level funding data at one date: pledgeable land
value, own funds (saving plus retained cash available to the
operator), the investment amount sought, and gross return.
Land value is supplied; no land market is modelled. Each field
carries its own type on its own line. -/
structure OperatorFunds (ι : Type*) where
  landValue : ι → ℝ
  ownFunds : ι → ℝ
  sought : ι → ℝ
  grossReturn : ι → ℝ

/-- Borrowing bound at pledgeability share `χ` and pledgeable
land value `land`: at most the share `χ` of land value may be
borrowed against. -/
def borrowingBoundAt (χ land : ℝ) : ℝ :=
  χ * land

/-- An operator's borrowing bound under the regime toggle: the
collateral share of Stage 1292 times pledgeable land value. -/
def borrowingBound (terms : DebtRegimeEquilibrium.DebtTerms)
    (op : OperatorFunds ι) (i : ι) : ℝ :=
  borrowingBoundAt terms.collateralShare (op.landValue i)

/-- R1 investment of one operator: the amount sought, capped by
own funds plus the collateral borrowing bound, floored at zero.
Debt is the only external funding channel in this arm. -/
def investmentR1At (own χ land sought : ℝ) : ℝ :=
  max 0 (min sought (own + borrowingBoundAt χ land))

/-- R1 investment of operator `i` under the regime toggle. -/
def investmentR1 (terms : DebtRegimeEquilibrium.DebtTerms)
    (op : OperatorFunds ι) (i : ι) : ℝ :=
  investmentR1At (op.ownFunds i) terms.collateralShare
    (op.landValue i) (op.sought i)

/-- R0 investment of one operator: the amount sought, capped by
own funds plus profit-sharing subscriptions allocated to this
operator, floored at zero. No collateral enters; shares are
issued against future profit. -/
def investmentR0At (own subscribed sought : ℝ) : ℝ :=
  max 0 (min sought (own + subscribed))

/-- R0 investment of operator `i` at subscribed funds allocated
to that operator. -/
def investmentR0 (subscribed : ℝ) (op : OperatorFunds ι)
    (i : ι) : ℝ :=
  investmentR0At (op.ownFunds i) subscribed (op.sought i)

omit [Fintype ι] in
/-- The borrowing bound is non-negative at a valid toggle and
non-negative land value. -/
theorem borrowingBound_nonneg
    (terms : DebtRegimeEquilibrium.DebtTerms)
    (hvalid : DebtRegimeEquilibrium.DebtTermsValid terms)
    (op : OperatorFunds ι) (i : ι)
    (hland : 0 ≤ op.landValue i) :
    0 ≤ borrowingBound terms op i :=
  mul_nonneg hvalid.collateral_mem.1 hland

omit [Fintype ι] in
/-- **Zero land, zero borrowing bound.** An operator with no
pledgeable land may borrow nothing against collateral, at any
pledgeability share. -/
theorem zero_land_zero_borrowing
    (terms : DebtRegimeEquilibrium.DebtTerms)
    (op : OperatorFunds ι) (i : ι)
    (hland : op.landValue i = 0) :
    borrowingBound terms op i = 0 := by
  unfold borrowingBound borrowingBoundAt
  rw [hland, mul_zero]

omit [Fintype ι] in
/-- Any non-negative debt within the bound of a zero-land
operator is zero. -/
theorem zero_land_debt_zero
    (terms : DebtRegimeEquilibrium.DebtTerms)
    (op : OperatorFunds ι) (i : ι) (debt : ℝ)
    (hland : op.landValue i = 0)
    (hdebt : 0 ≤ debt)
    (hbound : debt ≤ borrowingBound terms op i) :
    debt = 0 := by
  rw [zero_land_zero_borrowing terms op i hland] at hbound
  linarith

omit [Fintype ι] in
/-- **Headline, R1 arm: a zero-land operator with zero own
funds invests zero in R1**, however large the amount sought and
whatever the pledgeability share. The hypotheses are about
funding access: no own funds, no pledgeable land, debt the only
external channel. -/
theorem zero_land_investment_r1_zero
    (terms : DebtRegimeEquilibrium.DebtTerms)
    (op : OperatorFunds ι) (i : ι)
    (hland : op.landValue i = 0)
    (hown : op.ownFunds i = 0)
    (hsought : 0 ≤ op.sought i) :
    investmentR1 terms op i = 0 := by
  unfold investmentR1 investmentR1At borrowingBoundAt
  rw [hland, hown]
  simp [min_eq_right hsought]

/-- R1 investment never exceeds own funds plus the borrowing
bound. -/
theorem investment_r1_le_funds (own χ land sought : ℝ) :
    investmentR1At own χ land sought
      ≤ max 0 (own + borrowingBoundAt χ land) :=
  max_le_max le_rfl (min_le_right _ _)

/-- R1 investment never exceeds the amount sought when the
amount sought is non-negative. -/
theorem investment_r1_le_sought (own χ land sought : ℝ)
    (hsought : 0 ≤ sought) :
    investmentR1At own χ land sought ≤ sought :=
  max_le hsought (min_le_left _ _)

/-- When own funds plus the borrowing bound cover the amount
sought, R1 investment is the amount sought: collateral binds
only below that point. -/
theorem investment_r1_eq_sought_of_bound
    (own χ land sought : ℝ)
    (hsought : 0 ≤ sought)
    (hcover : sought ≤ own + borrowingBoundAt χ land) :
    investmentR1At own χ land sought = sought := by
  unfold investmentR1At
  rw [min_eq_left hcover, max_eq_right hsought]

omit [Fintype ι] in
/-- **Headline, R0 arm: the same zero-land, zero-own-funds
operator invests the full amount sought, positively, in R0**
when profit-sharing subscriptions clear in the Stage 1207 sense:
the amount sought lies between retained cash and retained cash
plus aggregate saving. No collateral is posted; shares are
issued against future profit. -/
theorem zero_land_investment_r0_positive
    {κ : Type*} [Fintype κ]
    (m : EndogenousComputeSubscriptions.SubscriptionMarket κ)
    (op : OperatorFunds ι) (i : ι)
    (_hland : op.landValue i = 0)
    (hown : op.ownFunds i = 0)
    (hsought : op.sought i = m.sought)
    (hpos : 0 < m.sought)
    (hagg : 0 < ∑ j, m.saving j)
    (hlo : m.retained ≤ m.sought)
    (hhi : m.sought ≤ m.retained + ∑ j, m.saving j) :
    ∃ b, 0 ≤ b ∧ b ≤ 1 ∧
      EndogenousComputeSubscriptions.Clears
        ⟨m.saving, fun _ => b, m.retained, m.sought⟩ ∧
      investmentR0
          (EndogenousComputeSubscriptions.subscribed
            ⟨m.saving, fun _ => b, m.retained, m.sought⟩)
          op i
        = op.sought i ∧
      0 < investmentR0
          (EndogenousComputeSubscriptions.subscribed
            ⟨m.saving, fun _ => b, m.retained, m.sought⟩)
          op i := by
  obtain ⟨b, hb0, hb1, hclear⟩ :=
    ((EndogenousComputeSubscriptions.subscription_clearing_exists
      (ι := κ) m hagg).1).mpr ⟨hlo, hhi⟩
  have hsub : EndogenousComputeSubscriptions.subscribed
        ⟨m.saving, fun _ => b, m.retained, m.sought⟩
      = m.sought := hclear
  have hpos' : 0 < op.sought i := hsought ▸ hpos
  refine ⟨b, hb0, hb1, hclear, ?_, ?_⟩ <;>
    unfold investmentR0 investmentR0At <;>
    rw [hsub, hown, ← hsought, zero_add, min_self,
      max_eq_right hpos'.le]
  exact hpos'

/-- A cleared R0 subscription makes the project financeable in
the Stage 1140 sense whenever construction, the outside option
and the buffer fit inside the amount sought. -/
theorem r0_financeable_of_clearing
    {κ : Type*} [Fintype κ]
    (m : EndogenousComputeSubscriptions.SubscriptionMarket κ)
    (K R : ℝ) (xs : List ℝ)
    (hclear : EndogenousComputeSubscriptions.Clears m)
    (hreq : K + R + FormationLedgerCore.bufferNeeded xs
      ≤ m.sought) :
    FormationLedgerCore.CashSafe
      (EndogenousComputeSubscriptions.subscribed m - (K + R))
      xs := by
  have hsub : EndogenousComputeSubscriptions.subscribed m
      = m.sought := hclear
  exact (ComputeProjectFinanceability.financeable_iff
    (EndogenousComputeSubscriptions.subscribed m) K R xs).mpr
    (by rw [hsub]; exact hreq)

omit [Fintype ι] in
/-- **The gap quantified.** At zero land and zero own funds,
with subscribed funds at least the amount sought, R0 investment
exceeds R1 investment by exactly the amount sought. -/
theorem investment_gap_quantified
    (terms : DebtRegimeEquilibrium.DebtTerms)
    (op : OperatorFunds ι) (i : ι) (subscribed : ℝ)
    (hland : op.landValue i = 0)
    (hown : op.ownFunds i = 0)
    (hsought : 0 ≤ op.sought i)
    (hsub : op.sought i ≤ subscribed) :
    investmentR0 subscribed op i
        - investmentR1 terms op i
      = op.sought i := by
  rw [zero_land_investment_r1_zero terms op i hland hown hsought]
  unfold investmentR0 investmentR0At
  rw [hown, zero_add, min_eq_left hsub, max_eq_right hsought,
    sub_zero]

/-- R1 investment is monotone in the pledgeability share at
non-negative land value: raising `χ` weakly raises every
operator's R1 investment. This is the sign Stage 1310 states
as a prediction. -/
theorem investment_r1_mono_chi {χ₁ χ₂ : ℝ} (hχ : χ₁ ≤ χ₂)
    (own land sought : ℝ) (hland : 0 ≤ land) :
    investmentR1At own χ₁ land sought
      ≤ investmentR1At own χ₂ land sought := by
  unfold investmentR1At borrowingBoundAt
  exact max_le_max le_rfl (min_le_min le_rfl
    (add_le_add le_rfl
      (mul_le_mul_of_nonneg_right hχ hland)))

/-- R1 investment is monotone in pledgeable land value at a
non-negative pledgeability share. -/
theorem investment_r1_mono_land {land₁ land₂ : ℝ}
    (hland : land₁ ≤ land₂)
    (own χ sought : ℝ) (hχ : 0 ≤ χ) :
    investmentR1At own χ land₁ sought
      ≤ investmentR1At own χ land₂ sought := by
  unfold investmentR1At borrowingBoundAt
  exact max_le_max le_rfl (min_le_min le_rfl
    (add_le_add le_rfl
      (mul_le_mul_of_nonneg_left hland hχ)))

/-- **Aggregation, stated explicitly.** Operator debts within
their collateral bounds sum to at most the pledgeability share
times aggregate land value. The aggregate bound is the sum of
the operator bounds; it does not see the distribution. -/
theorem aggregate_borrowing_bound
    (terms : DebtRegimeEquilibrium.DebtTerms)
    (op : OperatorFunds ι) (debt : ι → ℝ)
    (hbound : ∀ i, debt i ≤ borrowingBound terms op i) :
    (∑ i, debt i)
      ≤ terms.collateralShare * ∑ i, op.landValue i := by
  calc (∑ i, debt i)
      ≤ ∑ i, borrowingBound terms op i :=
        Finset.sum_le_sum fun i _ => hbound i
    _ = terms.collateralShare * ∑ i, op.landValue i := by
        unfold borrowingBound borrowingBoundAt
        rw [Finset.mul_sum]

omit [Fintype ι] in
/-- **NEGATIVE: collateral is not productivity.** Two operators
identical in gross return, own funds and amount sought, the
first with zero land and the second with land whose bound
covers the amount sought, invest differently in R1: zero
against the full amount sought. Allocation is by pledgeable
wealth, not by return. -/
theorem collateral_not_productivity
    (terms : DebtRegimeEquilibrium.DebtTerms)
    (op : OperatorFunds ι) (i j : ι)
    (hreturn : op.grossReturn i = op.grossReturn j)
    (hown : op.ownFunds i = 0 ∧ op.ownFunds j = 0)
    (hsought : op.sought i = op.sought j)
    (hpos : 0 < op.sought i)
    (hland : op.landValue i = 0)
    (hcover : op.sought j ≤ borrowingBound terms op j) :
    investmentR1 terms op i = 0 ∧
    investmentR1 terms op j = op.sought j ∧
    investmentR1 terms op i < investmentR1 terms op j ∧
    op.grossReturn i = op.grossReturn j := by
  have hi : investmentR1 terms op i = 0 :=
    zero_land_investment_r1_zero terms op i hland hown.1 hpos.le
  have hj : investmentR1 terms op j = op.sought j := by
    unfold investmentR1
    apply investment_r1_eq_sought_of_bound
    · rw [← hsought]; exact hpos.le
    · rw [hown.2, zero_add]
      exact hcover
  exact ⟨hi, hj, by rw [hi, hj, ← hsought]; exact hpos, hreturn⟩

omit [Fintype ι] in
/-- **NEGATIVE: R0 access is not free.** With zero aggregate
saving and zero retained cash, no subscription issue of
positive size clears (Stage 1207
`subscriptions_cannot_exceed_saving`), subscribed funds are at
most zero, and a zero-land, zero-own-funds operator with zero
subscribed funds invests zero in R0 as well. Removing the
collateral gate does not remove the saving bound. -/
theorem r0_access_not_free
    {κ : Type*} [Fintype κ]
    (m : EndogenousComputeSubscriptions.SubscriptionMarket κ)
    (op : OperatorFunds ι) (i : ι)
    (hsav : ∀ j, 0 ≤ m.saving j)
    (halloc : ∀ j, m.alloc j ≤ 1)
    (α : κ → ℝ) (hα : ∑ j, α j = 1)
    (hsaving : (∑ j, m.saving j) = 0)
    (hretained : m.retained = 0)
    (hpos : 0 < m.sought)
    (hown : op.ownFunds i = 0)
    (hsought : 0 ≤ op.sought i) :
    ¬ EndogenousComputeSubscriptions.Clears m ∧
    EndogenousComputeSubscriptions.subscribed m ≤ 0 ∧
    investmentR0 0 op i = 0 := by
  obtain ⟨hbound, hnoclear, -, -⟩ :=
    EndogenousComputeSubscriptions.subscriptions_cannot_exceed_saving
      (ι := κ) m hsav halloc α hα
  rw [hsaving, hretained, add_zero] at hbound hnoclear
  refine ⟨hnoclear hpos, hbound, ?_⟩
  unfold investmentR0 investmentR0At
  rw [hown]
  simp [min_eq_right hsought]

/-- **Pledgeable coverage is necessary** (Stage 301
transported): an interest-free limited-liability contract that
breaks even at face `I`, with pledgeable collateral
`χ * land` added to receipts, requires receipts plus
collateral to cover `I` in every positive-probability state.
Collateral coverage is a derived necessity here, not a
supplied assumption. -/
theorem pledgeable_coverage_necessary
    {S : Type*} [Fintype S]
    (π : S → ℝ) (hπ : ∀ s, 0 ≤ π s) (hπ1 : ∑ s, π s = 1)
    (c : ℝ) (hc : 0 ≤ c) (y r : S → ℝ) (χ land I : ℝ)
    (V : Finset S)
    (hLL : CostlyVerification.LL (fun s => y s + χ * land) r)
    (hcap : ∀ s, r s ≤ I)
    (hge : I ≤ CostlyVerification.lnet π c r V) :
    ∀ s, 0 < π s → I ≤ y s + χ * land :=
  CostlyVerification.collateral_necessary (S := S) π hπ hπ1 c hc
    y r (χ * land) I V hLL hcap hge

/-- Witness toggle: debt allowed, quoted gross rate `3 / 2`,
cap `1`, pledgeability share `χ = 1 / 2`. -/
noncomputable def witnessTerms : DebtRegimeEquilibrium.DebtTerms where
  allowed := true
  grossRate := 3 / 2
  cap := 1
  collateralShare := 1 / 2

/-- Witness operators: land `(0, 2)`, own funds `(0, 0)`,
amount sought `(1 / 2, 1 / 2)`, gross return `(3 / 2, 3 / 2)`
— identical returns, differing only in land. -/
noncomputable def witnessOp : OperatorFunds (Fin 2) where
  landValue := ![0, 2]
  ownFunds := ![0, 0]
  sought := ![1 / 2, 1 / 2]
  grossReturn := ![3 / 2, 3 / 2]

/-- Witness subscription market: one household type with saving
`1 / 2`, retained cash `0`, amount sought `1 / 2` — aggregate
saving exactly covers the issue. -/
noncomputable def witnessMarket :
    EndogenousComputeSubscriptions.SubscriptionMarket (Fin 1)
    where
  saving := ![1 / 2]
  alloc := ![1]
  retained := 0
  sought := 1 / 2

/-- **Non-vacuity witness, all numbers computed.** At
`χ = 1 / 2`, land `(0, 2)`, own funds zero, amount sought
`1 / 2` each, identical gross returns `3 / 2`: borrowing bounds
`(0, 1)`, R1 investment `(0, 1 / 2)`. The subscription market
clears at allocation rate `1` with subscribed funds `1 / 2`,
so the zero-land operator's R0 investment is `1 / 2`, and the
R0–R1 gap for that operator is exactly `1 / 2`. Every
hypothesis of the headline theorems holds at these numbers. -/
theorem collateral_witness :
    DebtRegimeEquilibrium.DebtTermsValid witnessTerms ∧
    borrowingBound witnessTerms witnessOp 0 = 0 ∧
    borrowingBound witnessTerms witnessOp 1 = 1 ∧
    investmentR1 witnessTerms witnessOp 0 = 0 ∧
    investmentR1 witnessTerms witnessOp 1 = 1 / 2 ∧
    witnessOp.grossReturn 0 = witnessOp.grossReturn 1 ∧
    EndogenousComputeSubscriptions.subscribed witnessMarket
      = 1 / 2 ∧
    EndogenousComputeSubscriptions.Clears witnessMarket ∧
    investmentR0
        (EndogenousComputeSubscriptions.subscribed witnessMarket)
        witnessOp 0
      = 1 / 2 ∧
    investmentR0
          (EndogenousComputeSubscriptions.subscribed
            witnessMarket)
          witnessOp 0
        - investmentR1 witnessTerms witnessOp 0
      = 1 / 2 := by
  refine ⟨⟨by norm_num [witnessTerms], by norm_num [witnessTerms],
    by norm_num [witnessTerms]⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_⟩ <;>
    norm_num [borrowingBound, borrowingBoundAt, investmentR1,
      investmentR1At, investmentR0, investmentR0At, witnessTerms,
      witnessOp, witnessMarket,
      EndogenousComputeSubscriptions.subscribed,
      EndogenousComputeSubscriptions.Clears, Fin.sum_univ_one]

end CollateralConstraint

#print axioms CollateralConstraint.OperatorFunds
#print axioms CollateralConstraint.borrowingBoundAt
#print axioms CollateralConstraint.borrowingBound
#print axioms CollateralConstraint.investmentR1At
#print axioms CollateralConstraint.investmentR1
#print axioms CollateralConstraint.investmentR0At
#print axioms CollateralConstraint.investmentR0
#print axioms CollateralConstraint.borrowingBound_nonneg
#print axioms CollateralConstraint.zero_land_zero_borrowing
#print axioms CollateralConstraint.zero_land_debt_zero
#print axioms CollateralConstraint.zero_land_investment_r1_zero
#print axioms CollateralConstraint.investment_r1_le_funds
#print axioms CollateralConstraint.investment_r1_le_sought
#print axioms CollateralConstraint.investment_r1_eq_sought_of_bound
#print axioms CollateralConstraint.zero_land_investment_r0_positive
#print axioms CollateralConstraint.r0_financeable_of_clearing
#print axioms CollateralConstraint.investment_gap_quantified
#print axioms CollateralConstraint.investment_r1_mono_chi
#print axioms CollateralConstraint.investment_r1_mono_land
#print axioms CollateralConstraint.aggregate_borrowing_bound
#print axioms CollateralConstraint.collateral_not_productivity
#print axioms CollateralConstraint.r0_access_not_free
#print axioms CollateralConstraint.pledgeable_coverage_necessary
#print axioms CollateralConstraint.witnessTerms
#print axioms CollateralConstraint.witnessOp
#print axioms CollateralConstraint.witnessMarket
#print axioms CollateralConstraint.collateral_witness
