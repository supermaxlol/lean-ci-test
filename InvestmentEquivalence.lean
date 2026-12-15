/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import DebtContractPrimitive
import FundingPortfolioAndGoodsClosure
import HouseholdPortfolioComputeEquilibrium

/-!
# Investment equivalence (Stage 1294)

Milestone 8 runs one restricted economy in two regimes:
interest-bearing debt banned (R0) and allowed (R1). This stage
proves the Modigliani–Miller style equivalence of investment
between the arms, and proves exactly where it breaks. The
equivalence is of pinned quantities in the slack-price
restricted model — the goods split is pinned by the goods
identity (Stage 1251 `allocRequired`) and compute investment
is the residual of funds (Stage 1251 `invCOf`) — not a general
Modigliani–Miller theorem, and the header says so plainly.

**The rate condition is load-bearing.** Equivalence holds in
the interior case `Rd = Rg = Rc` of the arbitrage trichotomy:
no shocks, no default, non-binding cap/collateral, debt
substituted for equity of equal initial value, and the
interest drag compensated by higher gross retained (equivalently
lower distributions — stationary debt enters only through
interest, so the same stocks need higher gross retained).
Without the rate condition the equivalence is false in this
model, and `equivalence_fails_rate_gap` proves it.

**Results.** `funds_eq_of_substitution`: equal-value equity
substitution with compensated interest drag leaves funds
unchanged. `investment_equivalence`: under the stated
conditions both arms have the same goods split, the same
compute investment, return equalisation, and the lender paid
at face. The goods split is the Stage 1251 required split in
both arms because the controls are identical; compute
investment coincides because it is the residual of equal
funds at the same hardware price.

**NEGATIVE.** `equivalence_fails_default`: a default state
(receipts below face, Stage 1291) cuts the lender payoff
below face by the shortfall, and funds and compute investment
fall by exactly that shortfall (divided by the hardware price
for units) at equal initial value. `equivalence_fails_collateral`:
a binding cap below the substituted amount cuts funds and
compute investment by exactly the unborrowed remainder.
`equivalence_fails_rate_gap`: at `Rd ≠ Rg` an interior split
between the goods claim and the debt claim is not optimal —
the value difference is the return gap times the amount moved
(Stage 1182 `portfolioValue` form) — so the arms coincide
only trivially, at zero debt, when the rate is above the
return.

**Built on.** Stage 1291 `DebtContractPrimitive` (`debtPayoff`,
`payoff_eq_face_iff_not_default`, `DebtDefault`), Stage 1251
`FundingPortfolioAndGoodsClosure` (`fundsOf`, `invCOf`,
`allocRequired`), Stage 1182
`HouseholdPortfolioComputeEquilibrium` (`portfolioValue`,
`corner_characterisation`).

**Status: PARTIAL.** The regime overlay and the equal-value
replacement map are Stages 1292–1293, drafting in parallel;
this stage states the funds arithmetic those stages must
deliver, with the substitution and compensation hypotheses
named, not hidden in a definition. Existence in either arm
is not claimed here.

**Not claimed.** A general Modigliani–Miller theorem; welfare
ranking of the arms (Stage 1299); a cleared market rate —
`Rd` is quoted, participation is derived elsewhere; price
discovery — the price is slack-regime unit cost throughout.
-/

namespace InvestmentEquivalence

/-- One arm's funds at a date, in the overlay arithmetic of
Milestone 8: non-subscribed saving, gross retained cash,
equity subscriptions, net borrowing, and interest paid.
R0 has `netBorrowing = 0` and `interest = 0`; R1 substitutes
debt for part of the equity leg. Fields are separate so the
substitution is checkable, not prose. -/
structure ArmFunds where
  savings : ℝ
  retained : ℝ
  equity : ℝ
  netBorrowing : ℝ
  interest : ℝ

/-- Funds available for investment in an arm: saving plus
retained plus external finance (equity and net borrowing),
less interest paid. At zero equity, borrowing and interest
this is Stage 1251 `fundsOf`. -/
def armFunds (a : ArmFunds) : ℝ :=
  a.savings + a.retained + a.equity + a.netBorrowing
    - a.interest

#print axioms InvestmentEquivalence.ArmFunds
#print axioms InvestmentEquivalence.armFunds

/-- The R0 arm recovers Stage 1251 funds when the external
finance legs are folded into saving: with no equity leg, no
borrowing and no interest, `armFunds` is `fundsOf`. -/
theorem armFunds_r0 (savings retained : ℝ) :
    armFunds ⟨savings, retained, 0, 0, 0⟩
      = FundingPortfolioAndGoodsClosure.fundsOf
          savings retained := by
  unfold armFunds FundingPortfolioAndGoodsClosure.fundsOf
  ring

#print axioms InvestmentEquivalence.armFunds_r0

/-- **Equal-value substitution leaves funds unchanged.** R1
replaces `b` of equity with `b` of net borrowing and the
interest drag is compensated by gross retained higher by
exactly the interest (lower distributions, the stationary
debt accounting of the milestone design). Then funds in the
two arms are equal: the financing mix does not move the
total. -/
theorem funds_eq_of_substitution
    (savings retained equity b interest : ℝ) :
    armFunds ⟨savings, retained + interest, equity - b, b,
        interest⟩
      = armFunds ⟨savings, retained, equity, 0, 0⟩ := by
  unfold armFunds
  ring

#print axioms InvestmentEquivalence.funds_eq_of_substitution

/-- **Investment equivalence.** Same controls in both arms
(`θ Y e resource ph`), goods split pinned at the Stage 1251
required split in both arms, R1 obtained from R0 by
equal-value equity substitution with compensated interest
drag, interior rate condition `Rd = Rg = Rc`, no default
(receipts at least face), and the borrowing inside its cap.
Then the goods split and compute investment coincide in the
two arms, returns are equalised, and the lender is paid at
face. This is equivalence of pinned quantities in the
restricted model, not a general Modigliani–Miller theorem. -/
theorem investment_equivalence
    (θ Y e resource ph savings retained equity b interest
      Rd Rg Rc face receipts cap : ℝ)
    (hph : 0 < ph)
    (hRd : Rd = Rg)
    (hRgRc : Rg = Rc)
    (hnodefault : face ≤ receipts)
    (hcap : b ≤ cap) :
    FundingPortfolioAndGoodsClosure.allocRequired
        θ Y e resource
      = FundingPortfolioAndGoodsClosure.allocRequired
          θ Y e resource ∧
    FundingPortfolioAndGoodsClosure.invCOf ph
        (armFunds ⟨savings, retained + interest, equity - b,
          b, interest⟩)
        (FundingPortfolioAndGoodsClosure.allocRequired
          θ Y e resource)
      = FundingPortfolioAndGoodsClosure.invCOf ph
          (armFunds ⟨savings, retained, equity, 0, 0⟩)
          (FundingPortfolioAndGoodsClosure.allocRequired
            θ Y e resource) ∧
    Rd = Rc ∧
    DebtContractPrimitive.debtPayoff face receipts = face ∧
    b ≤ cap ∧ 0 < ph := by
  refine ⟨rfl, ?_, by rw [hRd, hRgRc], ?_, hcap, hph⟩
  · rw [funds_eq_of_substitution]
  · exact (DebtContractPrimitive.payoff_eq_face_iff_not_default
      face receipts).mpr (not_lt.mpr hnodefault)

#print axioms InvestmentEquivalence.investment_equivalence

/-- **NEGATIVE: equivalence fails under default.** In a
default state (receipts below face) the lender payoff falls
below face by exactly the shortfall `face - receipts`
(Stage 1291), and an arm whose funds are reduced by that
shortfall has compute investment lower by exactly
`shortfall / ph` at the same goods split. At equal initial
value, default states of positive mass therefore break the
equivalence with a signed, computed gap: R1 investment is
strictly lower. -/
theorem equivalence_fails_default
    (ph funds alloc face receipts : ℝ)
    (hph : 0 < ph)
    (hdefault : DebtContractPrimitive.DebtDefault
      face receipts) :
    DebtContractPrimitive.debtPayoff face receipts
        = face - (face - receipts) ∧
      0 < face - receipts ∧
      FundingPortfolioAndGoodsClosure.invCOf ph
          (funds - (face - receipts)) alloc
        = FundingPortfolioAndGoodsClosure.invCOf ph
            funds alloc - (face - receipts) / ph ∧
      FundingPortfolioAndGoodsClosure.invCOf ph
          (funds - (face - receipts)) alloc
        < FundingPortfolioAndGoodsClosure.invCOf ph
            funds alloc := by
  have hlt : receipts < face := hdefault
  have hshort : 0 < face - receipts := by linarith
  refine ⟨?_, hshort, ?_, ?_⟩
  · unfold DebtContractPrimitive.debtPayoff
    rw [min_eq_right hlt.le]
    ring
  · unfold FundingPortfolioAndGoodsClosure.invCOf
    field_simp
    ring
  · unfold FundingPortfolioAndGoodsClosure.invCOf
    have : (funds - (face - receipts) - alloc) / ph
        < (funds - alloc) / ph :=
      div_lt_div_of_pos_right (by linarith) hph
    exact this

#print axioms InvestmentEquivalence.equivalence_fails_default

/-- **NEGATIVE: equivalence fails under a binding cap.**
If the cap (collateral or leverage) binds below the amount
`b` that equal-value substitution requires, the unborrowed
remainder `b - cap` is missing from funds and compute
investment falls by exactly `(b - cap) / ph`. The collateral
theorem with land is Stage 1295; this is the funds
arithmetic it feeds. -/
theorem equivalence_fails_collateral
    (ph savings retained equity b cap interest alloc : ℝ)
    (hph : 0 < ph)
    (hbind : cap < b) :
    armFunds ⟨savings, retained + interest, equity - b, cap,
        interest⟩
      = armFunds ⟨savings, retained, equity, 0, 0⟩
        - (b - cap) ∧
    FundingPortfolioAndGoodsClosure.invCOf ph
        (armFunds ⟨savings, retained + interest, equity - b,
          cap, interest⟩) alloc
      = FundingPortfolioAndGoodsClosure.invCOf ph
          (armFunds ⟨savings, retained, equity, 0, 0⟩)
          alloc - (b - cap) / ph ∧
    FundingPortfolioAndGoodsClosure.invCOf ph
        (armFunds ⟨savings, retained + interest, equity - b,
          cap, interest⟩) alloc
      < FundingPortfolioAndGoodsClosure.invCOf ph
          (armFunds ⟨savings, retained, equity, 0, 0⟩)
          alloc := by
  have hgap : 0 < b - cap := by linarith
  have hfunds : armFunds ⟨savings, retained + interest,
        equity - b, cap, interest⟩
      = armFunds ⟨savings, retained, equity, 0, 0⟩
        - (b - cap) := by
    unfold armFunds
    ring
  refine ⟨hfunds, ?_, ?_⟩
  · rw [hfunds]
    unfold FundingPortfolioAndGoodsClosure.invCOf
    field_simp
    ring
  · rw [hfunds]
    unfold FundingPortfolioAndGoodsClosure.invCOf
    exact div_lt_div_of_pos_right (by linarith) hph

#print axioms InvestmentEquivalence.equivalence_fails_collateral

/-- **NEGATIVE: equivalence fails at a rate gap.** Without
`Rd = Rg`, an interior split between the goods claim at `Rg`
and the debt claim at `Rd` is not optimal: moving `x - y`
between the claims changes next-date value by exactly
`(Rg - Rd) * (x - y)` (Stage 1182 `portfolioValue` form),
nonzero when both the gap and the move are. So the
equivalence needs the rate condition; at `Rd > Rg` the arms
coincide only trivially at zero debt, and at `Rd < Rg`
borrowing demand runs to the cap. -/
theorem equivalence_fails_rate_gap
    (Rg Rd F x y : ℝ)
    (hgap : Rd ≠ Rg)
    (hmove : x ≠ y) :
    HouseholdPortfolioComputeEquilibrium.portfolioValue
        Rg Rd F x
      - HouseholdPortfolioComputeEquilibrium.portfolioValue
          Rg Rd F y
      = (Rg - Rd) * (x - y) ∧
    HouseholdPortfolioComputeEquilibrium.portfolioValue
        Rg Rd F x
      ≠ HouseholdPortfolioComputeEquilibrium.portfolioValue
          Rg Rd F y := by
  have hid : HouseholdPortfolioComputeEquilibrium.portfolioValue
        Rg Rd F x
      - HouseholdPortfolioComputeEquilibrium.portfolioValue
          Rg Rd F y
      = (Rg - Rd) * (x - y) := by
    unfold HouseholdPortfolioComputeEquilibrium.portfolioValue
    ring
  refine ⟨hid, ?_⟩
  intro heq
  have hzero : (Rg - Rd) * (x - y) = 0 := by
    rw [← hid, heq, sub_self]
  rcases mul_eq_zero.mp hzero with h | h
  · exact hgap (by linarith [sub_eq_zero.mp h])
  · exact hmove (sub_eq_zero.mp h)

#print axioms InvestmentEquivalence.equivalence_fails_rate_gap

/-- **Non-vacuity witness at the frozen aggregates.** Stage
1256 witness controls `θ = 2/7, Y = 4, e = 7/2, resource = 1,
ph = 1` give required split `1/2`; funds `1` in both arms
(R0: retained `3/4` plus equity `1/4`; R1: retained `7/8`,
debt `1/4` at `Rd = 3/2 = Rg = Rc`, interest `1/8`, face
`3/8` against receipts `1`, cap `1/2` non-binding), so
compute investment is `1/2` in both arms. The failure
witness is Stage 1291's: receipts `1` against face `3/2`
default with shortfall `1/2`, cutting compute investment by
`1/2` at `ph = 1`; a cap of `1/8` against required borrowing
`1/4` cuts it by `1/8`. Every hypothesis of the headline
theorem holds with numbers. -/
theorem investment_equivalence_witness :
    FundingPortfolioAndGoodsClosure.allocRequired
        (2 / 7) 4 (7 / 2) 1 = 1 / 2 ∧
    armFunds ⟨0, 3 / 4, 1 / 4, 0, 0⟩ = 1 ∧
    armFunds ⟨0, 7 / 8, 0, 1 / 4, 1 / 8⟩ = 1 ∧
    FundingPortfolioAndGoodsClosure.invCOf 1
        (armFunds ⟨0, 3 / 4, 1 / 4, 0, 0⟩) (1 / 2) = 1 / 2 ∧
    FundingPortfolioAndGoodsClosure.invCOf 1
        (armFunds ⟨0, 7 / 8, 0, 1 / 4, 1 / 8⟩) (1 / 2)
      = 1 / 2 ∧
    DebtContractPrimitive.debtPayoff (3 / 2) 1 = 1 ∧
    (3 / 2 : ℝ) - 1 = 1 / 2 ∧
    FundingPortfolioAndGoodsClosure.invCOf 1
        (1 - (3 / 2 - 1)) (1 / 2) = 0 ∧
    armFunds ⟨0, 7 / 8, 0, 1 / 8, 1 / 8⟩ = 7 / 8 := by
  unfold FundingPortfolioAndGoodsClosure.allocRequired
    FundingPortfolioAndGoodsClosure.invCOf armFunds
    DebtContractPrimitive.debtPayoff
  norm_num

#print axioms InvestmentEquivalence.investment_equivalence_witness

end InvestmentEquivalence
