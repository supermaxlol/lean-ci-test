/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import DebtContractPrimitive
import GovernedEconomyFinite
import EndogenousFiniteHorizonExistence
import ESCBookBudgetDynamics
import InvariantDomainAndTruncation
import FirmComputeInvestmentFunding
import OwnershipShareMap

/-!
# Debt regime equilibrium (Stage 1292)

Milestone 8 compares one restricted economy with interest-bearing
debt banned (R0) and allowed (R1). Stage 1291 added the contract
type. This stage adds the regime overlay: one `DebtTerms` toggle
present in both arms — quoted gross rate `Rd`, leverage cap,
collateral share, and `allowed` — over the Stage 1256 endogenous
equilibrium and the Stage 1270 governed equilibrium, without
forking their definitions. Lenders are households inside the
economy: holdings sum to the debt stock, so interest is a transfer
inside the economy and Stage 1173 `no_external_funds` is relaxed
only by the named `netBorrowing` term, never by an outside inflow.
Receivables are not collateral in this milestone, so the Stage
1252 recognition gap stays unfundable in both arms.

**Rate formation, stated honestly.** `Rd` is quoted (supplied) in
both arms, so the banned arm's shadow price is defined. Lender
participation is derived: a type with patience `β` participates
exactly when `1 ≤ β * Rd`, which is type-dependent at the witness
patience pair `(1 / 2, 5 / 6)` and `Rd = 3 / 2` — the impatient
type refuses, the patient type lends (`participation_type_dependent`).
No cleared market rate is claimed; clearing the rate is named open.
"Market rate" here means quoted rate, derived participation, and
rationing at the cap.

**Results.** The overlay funding identity
(`funding_identity_debt`): goods plus compute investment equals
saving plus retained-after-interest plus net borrowing, extending
Stage 1173 `Funding`, with the banned arm unfolding to the landed
identity (`banned_unfolding`, the definitional form Stage 1293
turns into the restriction theorem). Strengthened solvency — cash
non-negative and debt within cap — is preserved through the Stage
1252 stock update (`solvency_with_debt_preserved`). The arbitrage
trichotomy (`arbitrage_trichotomy`) disciplines every later stage:
below the goods return borrowing gain is unbounded without a cap,
above it optimal borrowing is zero, and at equality gain is zero
at every scale, so interior borrowing needs the rate equality or a
binding cap. Overlay existence (`debt_equilibrium_exists`,
`governed_debt_equilibrium_exists`) extends any Stage 1256/1270
equilibrium by a valid debt path, with compute investment cash as
the funding residual; the good-set closure remnant is exactly
Stage 1256's, named identically. Issuance responds to debt-funded
investment through Stage 1257 `gammaIOf` at the arm's funds
(`issuance_at_debt_funds`).

**NEGATIVE.** `debt_without_cap_unbounded`: at `Rd` below the goods
return with no cap there is no finite optimal borrowing — existence
fails, not just welfare. `rate_above_return_no_debt`: an R1
equilibrium whose borrowing is gain-optimal at `Rd` above the goods
return has zero net borrowing at every date; allowing debt changes
nothing, so the toggle is not automatically active.

**Built on.** Stage 1291 `DebtContractPrimitive` (contract, face,
premium), Stage 1270 `GovernedEconomyFinite`, Stage 1256
`EndogenousFiniteHorizonExistence` (equilibrium, good set, witness),
Stage 1252 `ESCBookBudgetDynamics` (dated stocks, solvency), Stage
1254 `InvariantDomainAndTruncation` (domain bounds), Stage 1173
`FirmComputeInvestmentFunding` (`Funding`, `no_external_funds`),
Stage 1257 `OwnershipShareMap` (`gammaIOf`, two-type witness
parameters).

**Status: PARTIAL.** The overlay, identity, trichotomy and
participation results are proved as stated. Existence is overlay
existence over a Stage 1256/1270 equilibrium plus a valid debt
path; whole-domain good-set closure with debt dynamics is the same
named remnant as Stage 1256, not proved here. The witness base
economy is the Stage 1256 stationary witness (`Fin 1`); the lender
side is exhibited at two types with patience `(1 / 2, 5 / 6)`.
A two-type base path with discharged regime fields is not claimed.

**Not claimed.** That `Rd` clears, that debt is optimal or
suboptimal in welfare terms, that collateral binds (Stage 1295),
or any default cascade (Stage 1298). Household borrowing is a
separate toggle, excluded; debt is non-convertible and default
does not wipe out equity beyond the Stage 1214 waterfall.
-/

namespace DebtRegimeEquilibrium

open DynamicComputeEquilibriumState
open EndogenousDateConsistency
open EndogenousFiniteHorizonExistence
open GovernedEconomyFinite

variable {I κ J P : Type*} [Fintype I] [DecidableEq I] [Fintype κ]
  [Fintype J] [DecidableEq J] [Nonempty I] [Nonempty J]

/-- The regime toggle, present in both arms: whether
interest-bearing debt is allowed, the quoted gross rate (defined
also in the banned arm, as its shadow price), the leverage cap on
the debt stock, and the collateral share (used from Stage 1295).
Each field carries its own type on its own line. -/
structure DebtTerms where
  allowed : Bool
  grossRate : ℝ
  cap : ℝ
  collateralShare : ℝ

/-- Validity of the toggle: interest-bearing quoted rate,
non-negative cap, collateral share a share. -/
structure DebtTermsValid (terms : DebtTerms) : Prop where
  rate_gt_one : 1 < terms.grossRate
  cap_nonneg : 0 ≤ terms.cap
  collateral_mem : terms.collateralShare ∈ Set.Icc (0 : ℝ) 1

/-- Cash interest on a debt stock at the quoted rate: the Stage
1291 premium of a contract with that principal. Interest is paid
in cash, not capitalised, in both arms' accounting. -/
def interestOn (terms : DebtTerms) (debt : ℝ) : ℝ :=
  (terms.grossRate - 1) * debt

/-- Interest is exactly the Stage 1291 premium at principal equal
to the debt stock. -/
theorem interestOn_eq_premium (terms : DebtTerms) (debt : ℝ)
    (c : DebtContractPrimitive.DebtContract (Fin 2))
    (hP : c.principal = debt)
    (hRd : c.grossRate = terms.grossRate) :
    interestOn terms debt = DebtContractPrimitive.premium c := by
  unfold interestOn DebtContractPrimitive.premium
    DebtContractPrimitive.face
  rw [← hP, ← hRd]
  ring

/-- Retained cash after cash interest, before capex and principal:
the retained term of the overlay funding identity, defined once
for the milestone. -/
def retainedAfterInterest (terms : DebtTerms) (retained debt : ℝ) :
    ℝ :=
  retained - interestOn terms debt

/-- Funds at the arm's borrowing: saving plus
retained-after-interest plus net borrowing. The banned arm is the
`netBorrowing = 0`, `debt = 0` case (`banned_unfolding`). -/
def fundsWithDebt (terms : DebtTerms)
    (savings retained debt netBorrowing : ℝ) : ℝ :=
  savings + retainedAfterInterest terms retained debt + netBorrowing

/-- A valid debt path over horizon `T`: non-negative stock within
the cap, successor by net borrowing, holdings of households inside
the economy summing to the stock, the banned arm identically zero,
and the terminal no-Ponzi condition `debt T ≤ debt 0`. Each field
carries its own type on its own line. -/
structure DebtPathValid (terms : DebtTerms) (T : ℕ)
    (debt : ℕ → ℝ) (holdings : I → ℕ → ℝ)
    (netBorrowing : ℕ → ℝ) : Prop where
  debt_nonneg : ∀ t ≤ T, 0 ≤ debt t
  debt_cap : ∀ t ≤ T, debt t ≤ terms.cap
  successor : ∀ t < T, debt (t + 1) = debt t + netBorrowing t
  holdings_sum : ∀ t ≤ T, (∑ i, holdings i t) = debt t
  holdings_nonneg : ∀ i t, t ≤ T → 0 ≤ holdings i t
  banned_zero : terms.allowed = false →
    (∀ t ≤ T, debt t = 0) ∧ ∀ t < T, netBorrowing t = 0
  terminal : debt T ≤ debt 0

/-- The overlay funding identity at one date: goods plus compute
investment equals saving plus retained-after-interest plus net
borrowing. Stage 1173 `Funding` with the two named debt terms;
non-negativity of the fund sources is `debt_funding_nonneg`. -/
structure DebtFunding (terms : DebtTerms)
    (savings retained debt netBorrowing invGoods
      invComputeCash : ℝ) : Prop where
  identity : invGoods + invComputeCash
    = fundsWithDebt terms savings retained debt netBorrowing

/-- **Overlay budget identity.** From Stage 1173 `Funding` at
retained-after-interest, adding net borrowing to both sides gives
the overlay identity; investment beyond saving plus
retained-after-interest is exactly net borrowing, so no other
external funds enter. -/
theorem funding_identity_debt (terms : DebtTerms)
    {savings retained debt netBorrowing invGoods invComputeCash : ℝ}
    (hfund : FirmComputeInvestmentFunding.Funding savings
      (retainedAfterInterest terms retained debt) invGoods
      (invComputeCash - netBorrowing)) :
    DebtFunding terms savings retained debt netBorrowing invGoods
        invComputeCash ∧
      invGoods + invComputeCash
        - (savings + retainedAfterInterest terms retained debt)
        = netBorrowing := by
  constructor
  · exact ⟨by unfold fundsWithDebt; linarith [hfund.identity]⟩
  · linarith [hfund.identity]

/-- Non-negativity of the overlay fund sources from Stage 1173
`Funding` at retained-after-interest. -/
theorem debt_funding_nonneg (terms : DebtTerms)
    {savings retained debt netBorrowing invGoods invComputeCash : ℝ}
    (hfund : FirmComputeInvestmentFunding.Funding savings
      (retainedAfterInterest terms retained debt) invGoods
      (invComputeCash - netBorrowing)) :
    0 ≤ savings ∧
      0 ≤ retainedAfterInterest terms retained debt :=
  ⟨hfund.savings_nonneg, hfund.retained_nonneg⟩

omit [DecidableEq I] [Nonempty I] in
/-- **Banned-arm unfolding.** With debt banned and the path valid,
debt and net borrowing vanish, interest is zero, funds are Stage
1251 `fundsOf` saving and retained, and the overlay identity is
the landed Stage 1173 identity. Stage 1293 turns this definitional
unfolding into the restriction theorem. -/
theorem banned_unfolding (terms : DebtTerms) (T : ℕ)
    {debt : ℕ → ℝ} {holdings : I → ℕ → ℝ}
    {netBorrowing : ℕ → ℝ}
    (hpath : DebtPathValid terms T debt holdings netBorrowing)
    (hbanned : terms.allowed = false)
    (savings retained : ℝ) (t : ℕ) (ht : t < T) :
    debt t = 0 ∧ netBorrowing t = 0 ∧
      interestOn terms (debt t) = 0 ∧
      fundsWithDebt terms savings retained (debt t)
          (netBorrowing t)
        = FundingPortfolioAndGoodsClosure.fundsOf savings retained := by
  obtain ⟨hdebt, hnb⟩ := hpath.banned_zero hbanned
  refine ⟨hdebt t ht.le, hnb t ht, ?_, ?_⟩
  · unfold interestOn
    rw [hdebt t ht.le]
    ring
  · unfold fundsWithDebt retainedAfterInterest interestOn
      FundingPortfolioAndGoodsClosure.fundsOf
    rw [hdebt t ht.le, hnb t ht]
    ring

/-- Strengthened solvency with a liability: cash non-negative and
debt within the cap. Cash alone is not solvency once debt exists. -/
def SolventWithDebt (terms : DebtTerms) (cash debt : ℝ) : Prop :=
  0 ≤ cash ∧ 0 ≤ debt ∧ debt ≤ terms.cap

omit [Fintype J] [DecidableEq J] [Nonempty J] in
/-- **Strengthened solvency preserved.** Through the Stage 1252
stock update, under its solvency hypotheses, successor cash is
non-negative (`solvency_preserved`); with the successor debt stock
within the cap, strengthened solvency holds at the successor. -/
theorem solvency_with_debt_preserved (terms : DebtTerms)
    (ψ : ℝ) (q : ESCBookBudgetDynamics.ClearingQuantities J)
    (s : ESCBookBudgetDynamics.DatedStocks J) (debt' : ℝ)
    (hres0 : 0 ≤ s.reserve) (hresle : s.reserve ≤ s.cash)
    (hearmark : q.reserveIn - q.reserveDraw
      ≤ ESCBookBudgetDynamics.netOf
          (ESCBookBudgetDynamics.budgetLinesOf ψ q))
    (hdraw : q.reserveDraw ≤ s.reserve + q.reserveIn)
    (hcap : -(s.cash - s.reserve)
      ≤ ESCBookBudgetDynamics.netOf
          (ESCBookBudgetDynamics.budgetLinesOf ψ q))
    (hesc0 : 0 ≤ s.escrow)
    (hescout : q.escrowOut ≤ s.escrow + q.escrowIn)
    (hdebt' : 0 ≤ debt') (hcap' : debt' ≤ terms.cap) :
    SolventWithDebt terms
      (ESCBookBudgetDynamics.stepStocks ψ q s).cash debt' := by
  have h := ESCBookBudgetDynamics.solvency_preserved ψ q s hres0
    hresle hearmark hdraw hcap hesc0 hescout
  exact ⟨h.2.2.1, hdebt', hcap'⟩

/-- Lender participation at patience `β` and quoted gross rate
`Rd`: lending one unit and consuming the repayment next date is
weakly better than consuming now, in the log form `1 ≤ β * Rd`. -/
def Participates (β Rd : ℝ) : Prop := 1 ≤ β * Rd

/-- Participation is monotone in patience: at a quoted rate, the
types who lend are exactly the patient enough, so participation
is type-dependent whenever patience straddles `1 / Rd`. -/
theorem participation_monotone {β₁ β₂ Rd : ℝ} (hRd : 0 ≤ Rd)
    (hβ : β₁ ≤ β₂) (h : Participates β₁ Rd) :
    Participates β₂ Rd := by
  unfold Participates at *
  exact le_trans h (mul_le_mul_of_nonneg_right hβ hRd)

/-- **Participation is type-dependent at the witness numbers.**
At `Rd = 3 / 2`, patience `1 / 2` refuses (`3 / 4 < 1`) and
patience `5 / 6` lends (`5 / 4 ≥ 1`): no single quoted rate makes
every type participate, which is a result about the regime, not a
defect of it. The Stage 1257 two-type witness parameters carry
exactly this patience pair, validly. -/
theorem participation_type_dependent :
    ¬ Participates (1 / 2) (3 / 2) ∧ Participates (5 / 6) (3 / 2) ∧
      ParamsValid (OwnershipShareMap.witnessParamsOf 2) ∧
      (OwnershipShareMap.witnessParamsOf 2).βi = ![1 / 2, 5 / 6] := by
  refine ⟨by unfold Participates; norm_num,
    by unfold Participates; norm_num,
    OwnershipShareMap.witness_valid 2 (by norm_num), rfl⟩

/-- Gain from borrowing `b` at gross rate `Rd` and investing at
gross goods return `Rg`, before caps and default: the arbitrage
margin times scale. -/
def borrowGain (Rd Rg b : ℝ) : ℝ := (Rg - Rd) * b

/-- **Arbitrage trichotomy.** Below the goods return, gain is
positive at every positive scale and unbounded in scale; above
it, gain is non-positive at every non-negative scale with equality
only at zero borrowing; at equality, gain is zero at every scale,
so interior borrowing is indeterminate without a binding cap.
Every R1 witness must say which case it is in. -/
theorem arbitrage_trichotomy (Rd Rg : ℝ) :
    (Rd < Rg → (∀ b, 0 < b → 0 < borrowGain Rd Rg b) ∧
      ∀ M : ℝ, ∃ b, 0 ≤ b ∧ M < borrowGain Rd Rg b) ∧
    (Rg < Rd → ∀ b, 0 ≤ b →
      borrowGain Rd Rg b ≤ 0 ∧ (borrowGain Rd Rg b = 0 ↔ b = 0)) ∧
    (Rd = Rg → ∀ b, borrowGain Rd Rg b = 0) := by
  refine ⟨fun h => ⟨fun b hb => ?_, fun M => ?_⟩, fun h b hb => ?_,
    fun h b => ?_⟩
  · unfold borrowGain
    exact mul_pos (by linarith) hb
  · refine ⟨max 0 ((M + 1) / (Rg - Rd)), le_max_left _ _, ?_⟩
    unfold borrowGain
    have hpos : (0 : ℝ) < Rg - Rd := by linarith
    have hge : (M + 1) / (Rg - Rd)
        ≤ max 0 ((M + 1) / (Rg - Rd)) := le_max_right _ _
    have := mul_le_mul_of_nonneg_left hge hpos.le
    rw [mul_div_cancel₀ _ (ne_of_gt hpos)] at this
    linarith
  · unfold borrowGain
    constructor
    · have : (Rg - Rd) * b ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (by linarith) hb
      exact this
    · constructor
      · intro hg
        by_contra hb0
        have : (Rg - Rd) * b < 0 :=
          mul_neg_of_neg_of_pos (by linarith)
            (lt_of_le_of_ne hb (Ne.symm hb0))
        linarith
      · intro hb0
        rw [hb0]
        ring
  · unfold borrowGain
    rw [← h]
    ring

/-- **NEGATIVE: debt without a cap is unbounded.** At a quoted
rate below the goods return, for every bound there is a borrowing
scale whose gain exceeds it: no finite optimal borrowing exists,
so R1 existence itself fails without the cap or the rate equality. -/
theorem debt_without_cap_unbounded {Rd Rg : ℝ} (h : Rd < Rg) :
    ∀ M : ℝ, ∃ b, 0 ≤ b ∧ M < borrowGain Rd Rg b :=
  ((arbitrage_trichotomy Rd Rg).1 h).2

/-- Finite-horizon debt equilibrium: a Stage 1256 endogenous
equilibrium with a valid debt path over it, holdings inside the
economy, and the overlay funding identity at every date before
the horizon, compute investment cash the residual after the goods
allocation. Terminal debt is bounded by initial debt inside
`DebtPathValid`. Each field carries its own type on its own line. -/
structure DebtEquilibrium (par : ComputeEquilibriumParams I κ J)
    (menu : GovernanceFeedbackAndAmendment.GovernanceMenu I)
    (b : InvariantDomainAndTruncation.DomainBounds) (T : ℕ)
    (terms : DebtTerms) where
  base : EndogenousEquilibrium (P := P) par menu b T
  debt : ℕ → ℝ
  holdings : I → ℕ → ℝ
  netBorrowing : ℕ → ℝ
  invComputeCash : ℕ → ℝ
  path_valid : DebtPathValid terms T debt holdings netBorrowing
  funding : ∀ t < T,
    DebtFunding terms (savingsAt par (base.state t) (base.sel t))
      (base.sel t).retained (debt t) (netBorrowing t)
      (base.sel t).alloc (invComputeCash t)

/-- Governed debt equilibrium: a Stage 1270 governed equilibrium
with a valid debt path and overlay funding identity. Menu, rule,
discount, horizon and payoff channels are the game's own; debt
permission is not a constitution field the vote can flip. -/
structure GovernedDebtEquilibrium
    (par : ComputeEquilibriumParams I κ J)
    (b : InvariantDomainAndTruncation.DomainBounds)
    (game : AmendmentBackwardInduction.GovernanceGame I) (terms : DebtTerms) where
  governed : GovernedEquilibrium (P := P) par b game
  debt : ℕ → ℝ
  holdings : I → ℕ → ℝ
  netBorrowing : ℕ → ℝ
  invComputeCash : ℕ → ℝ
  path_valid : DebtPathValid terms game.horizon debt holdings
    netBorrowing
  funding : ∀ t < game.horizon,
    DebtFunding terms
      (savingsAt par (governed.eq.state t) (governed.eq.sel t))
      (governed.eq.sel t).retained (debt t) (netBorrowing t)
      (governed.eq.sel t).alloc (invComputeCash t)

omit [DecidableEq J] [Nonempty I] in
/-- **Overlay existence.** Any Stage 1256 equilibrium extends to a
debt equilibrium by any valid debt path compute investment cash
taken as the funding residual. The good-set closure remnant is
Stage 1256's, unchanged and named: this theorem does not prove
whole-domain closure with debt dynamics. -/
theorem debt_equilibrium_exists
    (par : ComputeEquilibriumParams I κ J)
    (menu : GovernanceFeedbackAndAmendment.GovernanceMenu I)
    (b : InvariantDomainAndTruncation.DomainBounds) (T : ℕ)
    (terms : DebtTerms)
    (base : EndogenousEquilibrium (P := P) par menu b T)
    {debt : ℕ → ℝ} {holdings : I → ℕ → ℝ}
    {netBorrowing : ℕ → ℝ}
    (hpath : DebtPathValid terms T debt holdings netBorrowing) :
    ∃ eq : DebtEquilibrium (P := P) par menu b T terms,
      eq.base = base ∧ eq.debt = debt ∧
        eq.netBorrowing = netBorrowing := by
  refine ⟨⟨base, debt, holdings, netBorrowing,
    fun t => fundsWithDebt terms
        (savingsAt par (base.state t) (base.sel t))
        (base.sel t).retained (debt t) (netBorrowing t)
      - (base.sel t).alloc,
    hpath, fun t _ => ⟨by ring⟩⟩,
    rfl, rfl, rfl⟩

omit [DecidableEq J] [Nonempty I] in
/-- Governed overlay existence, same construction over Stage
1270: governance succession is untouched by the debt path. -/
theorem governed_debt_equilibrium_exists
    (par : ComputeEquilibriumParams I κ J)
    (b : InvariantDomainAndTruncation.DomainBounds)
    (game : AmendmentBackwardInduction.GovernanceGame I) (terms : DebtTerms)
    (governed : GovernedEquilibrium (P := P) par b game)
    {debt : ℕ → ℝ} {holdings : I → ℕ → ℝ}
    {netBorrowing : ℕ → ℝ}
    (hpath : DebtPathValid terms game.horizon debt holdings
      netBorrowing) :
    ∃ eq : GovernedDebtEquilibrium (P := P) par b game terms,
      eq.governed = governed ∧ eq.debt = debt := by
  refine ⟨⟨governed, debt, holdings, netBorrowing,
    fun t => fundsWithDebt terms
        (savingsAt par (governed.eq.state t) (governed.eq.sel t))
        (governed.eq.sel t).retained (debt t) (netBorrowing t)
      - (governed.eq.sel t).alloc,
    hpath, fun t _ => ⟨by ring⟩⟩,
    rfl, rfl⟩

omit [DecidableEq J] [Nonempty I] in
/-- **NEGATIVE: a rate above the return means no debt.** In an R1
equilibrium whose net borrowing at each date is gain-optimal among
non-negative scales, a quoted rate above the goods return forces
zero net borrowing at every date: allowing debt changes nothing,
and the toggle is not automatically active. -/
theorem rate_above_return_no_debt
    (par : ComputeEquilibriumParams I κ J)
    (menu : GovernanceFeedbackAndAmendment.GovernanceMenu I)
    (b : InvariantDomainAndTruncation.DomainBounds) (T : ℕ)
    (terms : DebtTerms)
    (eq : DebtEquilibrium (P := P) par menu b T terms)
    (Rg : ℝ) (hRg : Rg < terms.grossRate)
    (hopt : ∀ t < T, ∀ x : ℝ, 0 ≤ x →
      borrowGain terms.grossRate Rg x
        ≤ borrowGain terms.grossRate Rg (eq.netBorrowing t))
    (hnb : ∀ t < T, 0 ≤ eq.netBorrowing t) :
    ∀ t < T, eq.netBorrowing t = 0 := by
  intro t ht
  have h0 := hopt t ht 0 le_rfl
  have hle := ((arbitrage_trichotomy terms.grossRate Rg).2.1
    hRg (eq.netBorrowing t) (hnb t ht))
  have hgain : borrowGain terms.grossRate Rg (eq.netBorrowing t)
      = 0 := by
    rw [show borrowGain terms.grossRate Rg 0 = 0 by
      unfold borrowGain; ring] at h0
    linarith [hle.1]
  exact (hle.2).1 hgain

/-- Issuance at the arm's funds: Stage 1257 `gammaIOf` evaluated
at funds with debt, so borrowing that raises compute investment
raises the issuance rate and moves the share path endogenously.
At zero debt and zero net borrowing it is the landed rate. -/
theorem issuance_at_debt_funds (terms : DebtTerms)
    (ph savings retained alloc Kc : ℝ) :
    OwnershipShareMap.gammaIOf ph
        (fundsWithDebt terms savings retained 0 0) alloc Kc
      = OwnershipShareMap.gammaIOf ph
          (FundingPortfolioAndGoodsClosure.fundsOf savings retained)
          alloc Kc := by
  have h : fundsWithDebt terms savings retained 0 0
      = FundingPortfolioAndGoodsClosure.fundsOf savings retained := by
    unfold fundsWithDebt retainedAfterInterest interestOn
      FundingPortfolioAndGoodsClosure.fundsOf
    ring
  rw [h]

/-- Witness terms: debt allowed, quoted gross rate `3 / 2` (the
interior case, equal to the Stage 1256 witness goods and compute
returns), cap `1`, collateral share `1 / 2`. -/
noncomputable def witnessTerms : DebtTerms where
  allowed := true
  grossRate := 3 / 2
  cap := 1
  collateralShare := 1 / 2

/-- Witness debt path over two dates: borrow `1 / 4` at date `0`,
repay at date `1`, terminal debt zero. -/
noncomputable def witnessDebt : ℕ → ℝ := fun t => if t = 1 then 1 / 4 else 0

/-- Witness net borrowing: `1 / 4` then `-1 / 4`. -/
noncomputable def witnessNetBorrowing : ℕ → ℝ :=
  fun t => if t = 0 then 1 / 4 else if t = 1 then -1 / 4 else 0

/-- **Non-vacuity witness.** Two dates, positive debt, two lender
types. The witness terms are valid; the debt path is valid at
horizon `2` with holdings split equally between the two types
(`1 / 8` each at date `1`, summing to the `1 / 4` stock); interest
at date `1` is `1 / 8`, paid from retained `1` leaving `7 / 8`;
funds at date `0` exceed the no-debt funds by exactly the `1 / 4`
borrowed; participation at the quoted rate is type-dependent
across patience `(1 / 2, 5 / 6)`; and the Stage 1256 stationary
witness economy carries an overlay debt equilibrium at horizon
`2` with this debt path, every overlay hypothesis discharged.
The base economy is the Stage 1256 `Fin 1` witness; a two-type
base path is the named good-set remnant, not claimed. -/
theorem debt_regime_witness :
    DebtTermsValid witnessTerms ∧
    DebtPathValid (I := Fin 2) witnessTerms 2 witnessDebt
      (fun _ t => witnessDebt t / 2) witnessNetBorrowing ∧
    witnessDebt 1 = 1 / 4 ∧ witnessDebt 2 = 0 ∧
    interestOn witnessTerms (witnessDebt 1) = 1 / 8 ∧
    retainedAfterInterest witnessTerms 1 (witnessDebt 1) = 7 / 8 ∧
    fundsWithDebt witnessTerms 0 1 (witnessDebt 0)
        (witnessNetBorrowing 0)
      = FundingPortfolioAndGoodsClosure.fundsOf 0 1 + 1 / 4 ∧
    ¬ Participates (1 / 2) witnessTerms.grossRate ∧
    Participates (5 / 6) witnessTerms.grossRate ∧
    (∃ (par : ComputeEquilibriumParams (Fin 1) (Fin 1) (Fin 1))
      (menu : GovernanceFeedbackAndAmendment.GovernanceMenu (Fin 1))
      (b : InvariantDomainAndTruncation.DomainBounds),
      ∃ eq : DebtEquilibrium (P := Unit) par menu b 2 witnessTerms,
        eq.debt = witnessDebt ∧ eq.debt 1 = 1 / 4 ∧
          eq.debt 2 ≤ eq.debt 0) := by
  have hpath : DebtPathValid (I := Fin 2) witnessTerms 2
      witnessDebt (fun _ t => witnessDebt t / 2)
      witnessNetBorrowing := by
    refine ⟨fun t ht => ?_, fun t ht => ?_, fun t ht => ?_,
      fun t ht => ?_, fun i t ht => ?_, fun h => ?_, ?_⟩
    · interval_cases t <;> norm_num [witnessDebt, witnessTerms]
    · interval_cases t <;> norm_num [witnessDebt, witnessTerms]
    · interval_cases t <;>
        norm_num [witnessDebt, witnessNetBorrowing]
    · rw [Fin.sum_univ_two]
      ring
    · interval_cases t <;> norm_num [witnessDebt]
    · simp [witnessTerms] at h
    · norm_num [witnessDebt]
  refine ⟨⟨by norm_num [witnessTerms], by norm_num [witnessTerms],
      by norm_num [witnessTerms]⟩, hpath, by norm_num [witnessDebt], by norm_num [witnessDebt],
    by norm_num [interestOn, witnessTerms, witnessDebt],
    by norm_num [retainedAfterInterest, interestOn, witnessTerms,
      witnessDebt],
    by norm_num [fundsWithDebt, retainedAfterInterest, interestOn,
      witnessTerms, witnessDebt, witnessNetBorrowing,
      FundingPortfolioAndGoodsClosure.fundsOf],
    participation_type_dependent.1,
    participation_type_dependent.2.1, ?_⟩
  obtain ⟨par, V, menu, b, Good, s0, sel, hGood, hs0, hbK, hbKc,
    hdom, hregime, hstep, heq, hL, hC, hY, hK, hKc⟩ :=
    equilibrium_witness
  have hbase : EndogenousEquilibrium (P := Unit) par menu b 2 :=
    ⟨fun _ => s0, fun _ => sel,
      fun _ => JointComputeFactorChoice.unitCost par.q par.a,
      fun _ _ => hdom, fun _ _ => hregime,
      fun _ _ => derived_clearing par V menu b s0 sel hdom hbK
        hbKc hregime,
      fun _ _ => hstep, fun _ _ => rfl, hdom⟩
  have hpath1 : DebtPathValid (I := Fin 1) witnessTerms 2
      witnessDebt (fun _ t => witnessDebt t) witnessNetBorrowing := by
    refine ⟨fun t ht => ?_, fun t ht => ?_, fun t ht => ?_,
      fun t _ => by simp, fun i t ht => ?_, fun h => ?_, ?_⟩
    · interval_cases t <;> norm_num [witnessDebt]
    · interval_cases t <;> norm_num [witnessDebt, witnessTerms]
    · interval_cases t <;>
        norm_num [witnessDebt, witnessNetBorrowing]
    · interval_cases t <;> norm_num [witnessDebt]
    · simp [witnessTerms] at h
    · norm_num [witnessDebt]
  obtain ⟨eq, -, hdebtEq, -⟩ := debt_equilibrium_exists par menu b
    2 witnessTerms hbase hpath1
  exact ⟨par, menu, b, eq, hdebtEq, by rw [hdebtEq]; norm_num [witnessDebt],
    by rw [hdebtEq]; norm_num [witnessDebt]⟩

#print axioms DebtRegimeEquilibrium.interestOn_eq_premium
#print axioms DebtRegimeEquilibrium.funding_identity_debt
#print axioms DebtRegimeEquilibrium.debt_funding_nonneg
#print axioms DebtRegimeEquilibrium.banned_unfolding
#print axioms DebtRegimeEquilibrium.solvency_with_debt_preserved
#print axioms DebtRegimeEquilibrium.participation_monotone
#print axioms DebtRegimeEquilibrium.participation_type_dependent
#print axioms DebtRegimeEquilibrium.arbitrage_trichotomy
#print axioms DebtRegimeEquilibrium.debt_without_cap_unbounded
#print axioms DebtRegimeEquilibrium.debt_equilibrium_exists
#print axioms DebtRegimeEquilibrium.governed_debt_equilibrium_exists
#print axioms DebtRegimeEquilibrium.rate_above_return_no_debt
#print axioms DebtRegimeEquilibrium.issuance_at_debt_funds
#print axioms DebtRegimeEquilibrium.debt_regime_witness
#print axioms DebtRegimeEquilibrium.DebtTerms
#print axioms DebtRegimeEquilibrium.DebtTermsValid
#print axioms DebtRegimeEquilibrium.interestOn
#print axioms DebtRegimeEquilibrium.retainedAfterInterest
#print axioms DebtRegimeEquilibrium.fundsWithDebt
#print axioms DebtRegimeEquilibrium.DebtPathValid
#print axioms DebtRegimeEquilibrium.DebtFunding
#print axioms DebtRegimeEquilibrium.SolventWithDebt
#print axioms DebtRegimeEquilibrium.Participates
#print axioms DebtRegimeEquilibrium.borrowGain
#print axioms DebtRegimeEquilibrium.DebtEquilibrium
#print axioms DebtRegimeEquilibrium.GovernedDebtEquilibrium
#print axioms DebtRegimeEquilibrium.witnessTerms
#print axioms DebtRegimeEquilibrium.witnessDebt
#print axioms DebtRegimeEquilibrium.witnessNetBorrowing

end DebtRegimeEquilibrium
