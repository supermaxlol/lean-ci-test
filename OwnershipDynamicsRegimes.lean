/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import DebtRegimeEquilibrium
import OwnershipShareMap
import UnequalPatienceLimit
import ConcentrationBounds
import EqualPatienceFrozen

/-!
# Ownership dynamics in the two regimes (Stage 1297)

Milestone 8 compares one restricted economy with interest-bearing
debt banned (R0) and allowed (R1). Stages 1291-1292 added the
contract type and the regime overlay: lenders are households inside
the economy, holdings sum to the debt stock, and interest is a
transfer firm to lender households. This stage follows that
transfer into the ownership shares, on the single fixed share
successor of Stage 1257 (`shareSuccessor`: Stage 909 `stepK` at the
derived log weights and the Stage 1253 capped voted rule), used in
both arms.

**Where debt enters shares.** Two channels are separated. The
issuance channel: borrowing raises funds, hence the Stage 1257
issuance rate `gammaIOf` at the arm's funds (monotone in funds,
`gammaIOf_mono_funds`; funds with debt exceed the banned arm's
exactly when net borrowing exceeds cash interest,
`funds_gap_signed`). But at full pro rata the issuance channel is
inert for shares: `issue_one` makes the successor independent of
the issuance rate (`issuance_channel_inert_at_pro_rata`). The
transfer channel is the one that moves ownership: interest paid to
the lender household is income it can save, so the lender's carried
wealth in the saving step is patience times share plus patience
times interest received (`carried`, `transferStep`), then issuance
at the used rule (`regimeSuccessor`). At zero interest this is
exactly the Stage 1257 successor (`zero_interest_recovers`), so R0
is the zero-interest case of the same map, not a second dynamics.

**Results.** The lender's successor share is strictly increasing in
the interest transfer whenever other types carry positive wealth
(`lender_share_strictMono_interest`); hence with a positive debt
stock at a rate above one, R1's lender share after one step
strictly exceeds R0's at identical primitives
(`r1_lender_share_gt_r0`), the signed difference. Along the path at
full pro rata with the lender a most patient type, the lender share
is monotone (`lender_share_path_monotone`). A share floor still
bounds the index in the banned arm (`r0_floor_bounds_herf`, Stages
1257 and 1262 composed).

**NEGATIVE results.** `r0_concentration_unequal_patience`: R0 does
not prevent concentration. At zero interest and full pro rata the
regime path is the Stage 1181/1259 share path, and under unequal
patience the most patient type's share tends to one with no debt
anywhere (`debt_not_necessary_for_concentration`). The converse
guard is `debt_not_sufficient_for_concentration`: at zero interest
(zero stock, or a rate of one) the two arms' paths coincide, and
when net borrowing exactly covers cash interest the issuance rates
coincide too, so the concentration claim needs a positive interest
transfer, not merely permission to borrow. Equal patience does not
protect either once interest flows: Stage 1258 freezes the banned
arm, but a positive transfer to one type moves its share up
(`equal_patience_transfer_moves`).

**Witness.** Patience `(1/2, 5/6)`, equal initial shares, issuance
rate `1/4`, the Stage 1257 witness constitution (used rule `1`).
Quoted gross rate `Rd = 2` above the goods return `Rg = 3/2`, debt
stock `1/4` within cap `1`, lender the patient type, which
participates (`1 ≤ (5/6) * 2`). Cash interest is `1/4`. The R0
successor is `(3/8, 5/8)` (Stage 1257 witness); the R1 successor is
`(2/7, 5/7)`, strictly more concentrated, index `29/49` against
`17/32`. The debt stock is supplied, not chosen: at a rate above
the return Stage 1292 shows gain-optimal borrowing is zero, so this
witness is the concentration effect of a positive stock (legacy or
cap-bound), stated as such, not a claim that the borrower chooses
it at these prices.

**Built on.** Stage 1292 `DebtRegimeEquilibrium` (overlay terms,
validity, `interestOn`, funds with debt); Stage 1257
`OwnershipShareMap` (share successor, derived weights, issuance
rate, witness); Stage 1259 `UnequalPatienceLimit` (full-pro-rata
limit, with the Stage 1181 share path); Stage 1262
`ConcentrationBounds` (grant-floor bound on the index); Stage 1258
`EqualPatienceFrozen` (frozen equal-patience path). Through those:
Stage 882 issuance (`issue_one`), the Stage 909 saving step, and
the Stage 1253 used rule.

**Status: PARTIAL.** Finite-horizon path comparison plus limit legs
cited from Stages 1181/1259; no new convergence theory. The
interest transfer is routed to a single lender type; splitting it
across holders by `holdings` is the same formula summed, not proved
here. Date-varying issuance rates and rules along the path are
named open (constant `γi`, constitution fixed, rule read off each
date's shares).

**Not claimed.** That debt is chosen at a rate above the return;
that concentration is welfare-ranked (Stage 1299); a cleared rate;
any number about a real economy.
-/

noncomputable section

open Finset Filter Topology
open scoped Classical
open DynamicComputeEquilibriumState

namespace OwnershipDynamicsRegimes

variable {I κ J : Type*} [Fintype I] [DecidableEq I]
  [Nonempty I] [Fintype κ] [Fintype J] [DecidableEq J]

/-- Carried wealth into the saving step, per unit of firm value:
patience times current share, plus, for the lender type, patience
times the interest transfer received. At zero interest this is the
Stage 1257 saving numerator at the derived log weights. -/
def carried (par : ComputeEquilibriumParams I κ J)
    (interest : ℝ) (lender : I) (x : I → ℝ) : I → ℝ :=
  fun i => par.βi i * x i
    + (if i = lender then par.βi i * interest else 0)

#print axioms OwnershipDynamicsRegimes.carried

/-- The saving step with the interest transfer: carried wealth
renormalised. At zero interest it is Stage 909 `saveStep` at the
derived weights (`transferStep_zero_interest`). -/
def transferStep (par : ComputeEquilibriumParams I κ J)
    (interest : ℝ) (lender : I) (x : I → ℝ) : I → ℝ :=
  fun i => carried par interest lender x i
    / ∑ j, carried par interest lender x j

#print axioms OwnershipDynamicsRegimes.transferStep

/-- The regime share successor: transfer-augmented saving, then
issuance at the Stage 1253 used rule. One map for both arms; R0 is
interest zero, R1 interest positive. -/
def regimeSuccessor (par : ComputeEquilibriumParams I κ J)
    (c : ComputeConstitutionalAmendments.Constitution)
    (γi interest : ℝ) (lender : I) (x : I → ℝ) : I → ℝ :=
  VotedOwnership.issue γi
    (GovernanceFeedbackAndAmendment.lamUsed c x)
    (transferStep par interest lender x)

#print axioms OwnershipDynamicsRegimes.regimeSuccessor

/-- The regime share path at constant issuance rate and constant
interest transfer, constitution fixed. -/
def regimePath (par : ComputeEquilibriumParams I κ J)
    (c : ComputeConstitutionalAmendments.Constitution)
    (γi interest : ℝ) (lender : I) (x0 : I → ℝ) : ℕ → I → ℝ
  | 0 => x0
  | t + 1 => regimeSuccessor par c γi interest lender
      (regimePath par c γi interest lender x0 t)

#print axioms OwnershipDynamicsRegimes.regimePath

omit [Nonempty I] [Fintype κ] [Fintype J] [DecidableEq J] in
theorem regimePath_succ (par : ComputeEquilibriumParams I κ J)
    (c : ComputeConstitutionalAmendments.Constitution)
    (γi interest : ℝ) (lender : I) (x0 : I → ℝ) (t : ℕ) :
    regimePath par c γi interest lender x0 (t + 1)
      = regimeSuccessor par c γi interest lender
          (regimePath par c γi interest lender x0 t) :=
  rfl

#print axioms OwnershipDynamicsRegimes.regimePath_succ

omit [Nonempty I] [Fintype κ] [Fintype J] [DecidableEq J] in
/-- Carried wealth is non-negative at non-negative interest,
patience and shares. -/
theorem carried_nonneg (par : ComputeEquilibriumParams I κ J)
    {interest : ℝ} (hint : 0 ≤ interest) (lender : I)
    {x : I → ℝ} (hβ : ∀ i, 0 ≤ par.βi i)
    (hx : ∀ i, 0 ≤ x i) (i : I) :
    0 ≤ carried par interest lender x i := by
  unfold carried
  split_ifs
  · exact add_nonneg (mul_nonneg (hβ i) (hx i))
      (mul_nonneg (hβ i) hint)
  · simpa using mul_nonneg (hβ i) (hx i)

#print axioms OwnershipDynamicsRegimes.carried_nonneg

omit [Nonempty I] [Fintype κ] [Fintype J] [DecidableEq J] in
/-- Total carried wealth is positive when some type has positive
patience and positive share. -/
theorem carried_sum_pos (par : ComputeEquilibriumParams I κ J)
    {interest : ℝ} (hint : 0 ≤ interest) (lender : I)
    {x : I → ℝ} (hβ : ∀ i, 0 ≤ par.βi i)
    (hx : ∀ i, 0 ≤ x i) {i0 : I}
    (hi0 : 0 < par.βi i0 * x i0) :
    0 < ∑ j, carried par interest lender x j := by
  refine lt_of_lt_of_le ?_
    (Finset.single_le_sum
      (fun j _ => carried_nonneg par hint lender hβ hx j)
      (Finset.mem_univ i0))
  unfold carried
  split_ifs
  · linarith [mul_nonneg (hβ i0) hint]
  · simpa using hi0

#print axioms OwnershipDynamicsRegimes.carried_sum_pos

omit [Nonempty I] [Fintype κ] [Fintype J] [DecidableEq J] in
/-- The transfer step stays on the simplex. -/
theorem transferStep_simplex (par : ComputeEquilibriumParams I κ J)
    {interest : ℝ} (hint : 0 ≤ interest) (lender : I)
    {x : I → ℝ} (hβ : ∀ i, 0 ≤ par.βi i)
    (hx : ∀ i, 0 ≤ x i) {i0 : I}
    (hi0 : 0 < par.βi i0 * x i0) :
    VotedOwnership.Simplex (transferStep par interest lender x) := by
  have hsum := carried_sum_pos par hint lender hβ hx hi0
  refine ⟨fun i => div_nonneg
      (carried_nonneg par hint lender hβ hx i) hsum.le, ?_⟩
  unfold transferStep
  rw [← Finset.sum_div, div_self hsum.ne']

#print axioms OwnershipDynamicsRegimes.transferStep_simplex

omit [Nonempty I] [Fintype κ] [Fintype J] [DecidableEq J] in
/-- **Zero interest is the landed saving step.** The transfer step
at interest zero is Stage 909 `saveStep` at the derived log
weights. -/
theorem transferStep_zero_interest
    (par : ComputeEquilibriumParams I κ J) (lender : I)
    (x : I → ℝ) :
    transferStep par 0 lender x
      = ConstrainedShares.saveStep
          (OwnershipShareMap.weightsOf par) x := by
  funext i
  unfold transferStep carried ConstrainedShares.saveStep
    OwnershipShareMap.weightsOf
  simp

#print axioms OwnershipDynamicsRegimes.transferStep_zero_interest

omit [Nonempty I] [Fintype κ] [Fintype J] [DecidableEq J] in
/-- **R0 is the zero-interest case of the same map.** The regime
successor at interest zero is exactly the Stage 1257 successor. -/
theorem zero_interest_recovers
    (par : ComputeEquilibriumParams I κ J)
    (c : ComputeConstitutionalAmendments.Constitution)
    (γi : ℝ) (lender : I) (x : I → ℝ) :
    regimeSuccessor par c γi 0 lender x
      = OwnershipShareMap.shareSuccessor par c γi x := by
  unfold regimeSuccessor OwnershipShareMap.shareSuccessor
    ConstrainedShares.stepK
  rw [transferStep_zero_interest]

#print axioms OwnershipDynamicsRegimes.zero_interest_recovers

/-- Positive debt at a rate above one pays positive cash interest:
the R1 transfer is positive exactly in that region. -/
theorem interest_pos_of_debt_pos
    (terms : DebtRegimeEquilibrium.DebtTerms)
    (hvalid : DebtRegimeEquilibrium.DebtTermsValid terms)
    {debt : ℝ} (hdebt : 0 < debt) :
    0 < DebtRegimeEquilibrium.interestOn terms debt := by
  unfold DebtRegimeEquilibrium.interestOn
  exact mul_pos (by linarith [hvalid.rate_gt_one]) hdebt

#print axioms OwnershipDynamicsRegimes.interest_pos_of_debt_pos

omit [Nonempty I] [Fintype κ] [Fintype J] [DecidableEq J] in
/-- **The lender's carried share is strictly increasing in the
interest transfer**, provided other types carry positive wealth in
total: the transfer raises the lender's numerator proportionally
more than the total. -/
theorem lender_transferStep_strictMono
    (par : ComputeEquilibriumParams I κ J) (lender : I)
    {x : I → ℝ} {t₁ t₂ : ℝ} (ht₁ : 0 ≤ t₁) (ht : t₁ < t₂)
    (hβ : 0 < par.βi lender)
    (ha : 0 ≤ par.βi lender * x lender)
    (hothers : 0 < ∑ j ∈ Finset.univ.erase lender,
      par.βi j * x j) :
    transferStep par t₁ lender x lender
      < transferStep par t₂ lender x lender := by
  have hsum : ∀ t : ℝ, ∑ j, carried par t lender x j
      = (∑ j, par.βi j * x j) + par.βi lender * t := by
    intro t
    unfold carried
    rw [Finset.sum_add_distrib]
    congr 1
    rw [Finset.sum_ite_eq' Finset.univ lender
      (fun i => par.βi i * t)]
    simp
  have hnum : ∀ t : ℝ, carried par t lender x lender
      = par.βi lender * x lender + par.βi lender * t := by
    intro t
    unfold carried
    simp
  have hA : par.βi lender * x lender
      < ∑ j, par.βi j * x j := by
    have hsplit := Finset.add_sum_erase Finset.univ
      (fun j => par.βi j * x j) (Finset.mem_univ lender)
    linarith
  have hden : ∀ t : ℝ, t₁ ≤ t →
      0 < (∑ j, par.βi j * x j) + par.βi lender * t := by
    intro t htt
    have hbt : 0 ≤ par.βi lender * t :=
      mul_nonneg hβ.le (le_trans ht₁ htt)
    linarith
  unfold transferStep
  rw [hnum t₁, hnum t₂, hsum t₁, hsum t₂,
    div_lt_div_iff₀ (hden t₁ le_rfl) (hden t₂ ht.le)]
  have hkey : (par.βi lender * x lender + par.βi lender * t₂)
        * ((∑ j, par.βi j * x j) + par.βi lender * t₁)
      - (par.βi lender * x lender + par.βi lender * t₁)
        * ((∑ j, par.βi j * x j) + par.βi lender * t₂)
      = ((∑ j, par.βi j * x j) - par.βi lender * x lender)
        * (par.βi lender * (t₂ - t₁)) := by ring
  have hpos : 0 < ((∑ j, par.βi j * x j)
        - par.βi lender * x lender)
      * (par.βi lender * (t₂ - t₁)) :=
    mul_pos (sub_pos.2 hA) (mul_pos hβ (sub_pos.2 ht))
  linarith

#print axioms OwnershipDynamicsRegimes.lender_transferStep_strictMono

omit [Nonempty I] [Fintype κ] [Fintype J] [DecidableEq J] in
/-- **The lender's successor share is strictly increasing in the
interest transfer.** Issuance at the used rule is affine in the
carried share with positive slope, so the transfer-step comparison
passes through. -/
theorem lender_share_strictMono_interest
    (par : ComputeEquilibriumParams I κ J)
    (c : ComputeConstitutionalAmendments.Constitution)
    (hlo0 : 0 ≤ c.lo) (hlo1 : c.lo ≤ 1)
    {γi : ℝ} (hγi : 0 ≤ γi) (lender : I)
    {x : I → ℝ} {t₁ t₂ : ℝ} (ht₁ : 0 ≤ t₁) (ht : t₁ < t₂)
    (hβ : 0 < par.βi lender)
    (ha : 0 ≤ par.βi lender * x lender)
    (hothers : 0 < ∑ j ∈ Finset.univ.erase lender,
      par.βi j * x j) :
    regimeSuccessor par c γi t₁ lender x lender
      < regimeSuccessor par c γi t₂ lender x lender := by
  have hlam := OwnershipShareMap.lamUsed_mem_Icc c x hlo0 hlo1
  have hstep := lender_transferStep_strictMono par lender ht₁ ht
    hβ ha hothers
  unfold regimeSuccessor VotedOwnership.issue
  rw [div_lt_div_iff_of_pos_right (by linarith : (0:ℝ) < 1 + γi)]
  have hcoef : 0 < 1 + GovernanceFeedbackAndAmendment.lamUsed c x
      * γi := by nlinarith [mul_nonneg hlam.1 hγi]
  have hmul := mul_lt_mul_of_pos_left hstep hcoef
  linarith

#print axioms OwnershipDynamicsRegimes.lender_share_strictMono_interest

omit [Nonempty I] [Fintype κ] [Fintype J] [DecidableEq J] in
/-- **Signed regime difference, one step.** At identical
primitives, a positive interest transfer (positive debt stock at a
rate above one, Stage 1292 terms) makes the lender's successor
share in R1 strictly exceed its R0 successor share. -/
theorem r1_lender_share_gt_r0
    (par : ComputeEquilibriumParams I κ J)
    (c : ComputeConstitutionalAmendments.Constitution)
    (hlo0 : 0 ≤ c.lo) (hlo1 : c.lo ≤ 1)
    {γi : ℝ} (hγi : 0 ≤ γi) (lender : I)
    {x : I → ℝ}
    (hβ : 0 < par.βi lender)
    (ha : 0 ≤ par.βi lender * x lender)
    (hothers : 0 < ∑ j ∈ Finset.univ.erase lender,
      par.βi j * x j)
    (terms : DebtRegimeEquilibrium.DebtTerms)
    (hvalid : DebtRegimeEquilibrium.DebtTermsValid terms)
    {debt : ℝ} (hdebt : 0 < debt) :
    OwnershipShareMap.shareSuccessor par c γi x lender
      < regimeSuccessor par c γi
          (DebtRegimeEquilibrium.interestOn terms debt)
          lender x lender := by
  rw [← zero_interest_recovers par c γi lender x]
  exact lender_share_strictMono_interest par c hlo0 hlo1 hγi
    lender le_rfl (interest_pos_of_debt_pos terms hvalid hdebt)
    hβ ha hothers

#print axioms OwnershipDynamicsRegimes.r1_lender_share_gt_r0

omit [Nonempty I] [Fintype κ] [Fintype J] [DecidableEq J] in
/-- **Issuance channel inert at full pro rata.** When the used rule
is `1`, the successor does not depend on the issuance rate at all
(Stage 882 `issue_one`): borrowing that only raises issuance
cannot move shares in that regime; concentration must come
through the transfer. -/
theorem issuance_channel_inert_at_pro_rata
    (par : ComputeEquilibriumParams I κ J)
    (c : ComputeConstitutionalAmendments.Constitution)
    (γ₁ γ₂ interest : ℝ) (hγ₁ : 0 ≤ γ₁) (hγ₂ : 0 ≤ γ₂)
    (lender : I) {x : I → ℝ}
    (hlam : GovernanceFeedbackAndAmendment.lamUsed c x = 1) :
    regimeSuccessor par c γ₁ interest lender x
      = regimeSuccessor par c γ₂ interest lender x := by
  unfold regimeSuccessor
  rw [hlam, VotedOwnership.issue_one γ₁ _ hγ₁,
    VotedOwnership.issue_one γ₂ _ hγ₂]

#print axioms OwnershipDynamicsRegimes.issuance_channel_inert_at_pro_rata

/-- The issuance rate is monotone in funds: more funds, weakly
more compute issuance per unit stock. -/
theorem gammaIOf_mono_funds {ph alloc Kc f₁ f₂ : ℝ}
    (hph : 0 < ph) (hKc : 0 < Kc) (hf : f₁ ≤ f₂) :
    OwnershipShareMap.gammaIOf ph f₁ alloc Kc
      ≤ OwnershipShareMap.gammaIOf ph f₂ alloc Kc := by
  unfold OwnershipShareMap.gammaIOf
    FundingPortfolioAndGoodsClosure.invCOf
  apply div_le_div_of_nonneg_right _ hKc.le
  exact div_le_div_of_nonneg_right (by linarith : f₁ - alloc ≤ f₂ - alloc) hph.le

#print axioms OwnershipDynamicsRegimes.gammaIOf_mono_funds

/-- **Funds gap signed.** Funds with debt exceed the banned arm's
funds exactly when net borrowing exceeds cash interest; at
equality the issuance rates of the two arms coincide. -/
theorem funds_gap_signed
    (terms : DebtRegimeEquilibrium.DebtTerms)
    (savings retained debt netBorrowing : ℝ) :
    DebtRegimeEquilibrium.fundsWithDebt terms savings retained
        debt netBorrowing
      - FundingPortfolioAndGoodsClosure.fundsOf savings retained
      = netBorrowing
        - DebtRegimeEquilibrium.interestOn terms debt := by
  unfold DebtRegimeEquilibrium.fundsWithDebt
    DebtRegimeEquilibrium.retainedAfterInterest
    FundingPortfolioAndGoodsClosure.fundsOf
  ring

#print axioms OwnershipDynamicsRegimes.funds_gap_signed

omit [Nonempty I] [Fintype κ] [Fintype J] [DecidableEq J] in
/-- One step at full pro rata does not decrease a most patient
lender's share when the interest transfer is non-negative: the
transfer step already weakly raises it, and issuance at rule `1`
is the identity. -/
theorem lender_share_step_mono
    (par : ComputeEquilibriumParams I κ J)
    (c : ComputeConstitutionalAmendments.Constitution)
    {γi interest : ℝ} (hγi : 0 ≤ γi) (hint : 0 ≤ interest)
    (lender : I) {x : I → ℝ}
    (hx : VotedOwnership.Simplex x)
    (hβ : ∀ i, 0 < par.βi i)
    (hmax : ∀ i, par.βi i ≤ par.βi lender)
    (hlam : GovernanceFeedbackAndAmendment.lamUsed c x = 1) :
    x lender ≤ regimeSuccessor par c γi interest lender x lender := by
  have hsum_pos : 0 < ∑ j, carried par interest lender x j := by
    obtain ⟨i0, hi0⟩ : ∃ i, 0 < x i := by
      by_contra h
      push Not at h
      have hsum : ∑ i, x i = 0 :=
        Finset.sum_eq_zero fun i _ =>
          le_antisymm (h i) (hx.1 i)
      rw [hx.2] at hsum
      exact one_ne_zero hsum
    exact carried_sum_pos par hint lender
      (fun i => (hβ i).le) hx.1
      (mul_pos (hβ i0) hi0)
  have havg : ∑ j, par.βi j * x j ≤ par.βi lender := by
    calc ∑ j, par.βi j * x j
        ≤ ∑ j, par.βi lender * x j :=
          Finset.sum_le_sum fun j _ =>
            mul_le_mul_of_nonneg_right (hmax j) (hx.1 j)
      _ = par.βi lender := by
          rw [← Finset.mul_sum, hx.2, mul_one]
  have hnum : carried par interest lender x lender
      = par.βi lender * x lender
        + par.βi lender * interest := by
    unfold carried
    simp
  have hden : ∑ j, carried par interest lender x j
      = (∑ j, par.βi j * x j) + par.βi lender * interest := by
    unfold carried
    rw [Finset.sum_add_distrib]
    congr 1
    rw [Finset.sum_ite_eq' Finset.univ lender
      (fun i => par.βi i * interest)]
    simp
  have hden_pos : 0 < (∑ j, par.βi j * x j)
      + par.βi lender * interest := by
    rw [← hden]
    exact hsum_pos
  unfold regimeSuccessor
  rw [hlam, VotedOwnership.issue_one γi _ hγi]
  unfold transferStep
  rw [hnum, hden, le_div_iff₀ hden_pos]
  have hxl : x lender ≤ 1 := by
    have h := Finset.single_le_sum
      (fun j _ => hx.1 j) (Finset.mem_univ lender)
    rw [hx.2] at h
    exact h
  nlinarith [mul_nonneg (hβ lender).le hint,
    mul_le_mul_of_nonneg_left havg (hx.1 lender),
    mul_nonneg (mul_nonneg (hβ lender).le hint)
      (sub_nonneg.2 hxl)]

#print axioms OwnershipDynamicsRegimes.lender_share_step_mono

omit [Fintype κ] [Fintype J] [DecidableEq J] in
/-- The regime path stays on the simplex at non-negative interest
and issuance rate with the used rule in range at every date. -/
theorem regimePath_simplex
    (par : ComputeEquilibriumParams I κ J)
    (c : ComputeConstitutionalAmendments.Constitution)
    (hlo0 : 0 ≤ c.lo) (hlo1 : c.lo ≤ 1)
    {γi interest : ℝ} (hγi : 0 ≤ γi) (hint : 0 ≤ interest)
    (lender : I) {x0 : I → ℝ}
    (hx0 : VotedOwnership.Simplex x0)
    (hβ : ∀ i, 0 < par.βi i) :
    ∀ t, VotedOwnership.Simplex
      (regimePath par c γi interest lender x0 t) := by
  intro t
  induction t with
  | zero => exact hx0
  | succ t ih =>
    rw [regimePath_succ]
    obtain ⟨i0, hi0⟩ : ∃ i, 0 < regimePath par c γi interest
        lender x0 t i := by
      by_contra h
      push Not at h
      have hsum : ∑ i, regimePath par c γi interest lender
          x0 t i = 0 :=
        Finset.sum_eq_zero fun i _ =>
          le_antisymm (h i) (ih.1 i)
      rw [ih.2] at hsum
      exact one_ne_zero hsum
    have hlam := OwnershipShareMap.lamUsed_mem_Icc c
      (regimePath par c γi interest lender x0 t) hlo0 hlo1
    unfold regimeSuccessor
    exact VotedOwnership.issue_simplex γi _ _ hγi hlam.1 hlam.2
      (transferStep_simplex par hint lender
        (fun i => (hβ i).le) ih.1 (mul_pos (hβ i0) hi0))

#print axioms OwnershipDynamicsRegimes.regimePath_simplex

omit [Fintype κ] [Fintype J] [DecidableEq J] in
/-- **Lender share monotone along the R1 path** at full pro rata
every date, lender a most patient type, constant non-negative
interest transfer. Finite-horizon statement; the limit theory is
Stages 1181/1259, cited not rebuilt. -/
theorem lender_share_path_monotone
    (par : ComputeEquilibriumParams I κ J)
    (c : ComputeConstitutionalAmendments.Constitution)
    (hlo0 : 0 ≤ c.lo) (hlo1 : c.lo ≤ 1)
    {γi interest : ℝ} (hγi : 0 ≤ γi) (hint : 0 ≤ interest)
    (lender : I) {x0 : I → ℝ}
    (hx0 : VotedOwnership.Simplex x0)
    (hβ : ∀ i, 0 < par.βi i)
    (hmax : ∀ i, par.βi i ≤ par.βi lender)
    (hlam : ∀ t, GovernanceFeedbackAndAmendment.lamUsed c
      (regimePath par c γi interest lender x0 t) = 1) :
    Monotone (fun t =>
      regimePath par c γi interest lender x0 t lender) := by
  apply monotone_nat_of_le_succ
  intro t
  show regimePath par c γi interest lender x0 t lender
    ≤ regimePath par c γi interest lender x0 (t + 1) lender
  rw [regimePath_succ]
  exact lender_share_step_mono par c hγi hint lender
    (regimePath_simplex par c hlo0 hlo1 hγi hint lender hx0 hβ t)
    hβ hmax (hlam t)

#print axioms OwnershipDynamicsRegimes.lender_share_path_monotone

omit [Nonempty I] [Fintype κ] [Fintype J] [DecidableEq J] in
/-- At zero interest and used rule `1` every date, the regime path
is the Stage 1181 share path at the derived weights: the banned
arm's path, identified, not merely analogous. -/
theorem regimePath_zero_interest_eq_sharePath
    (par : ComputeEquilibriumParams I κ J)
    (c : ComputeConstitutionalAmendments.Constitution)
    (γi : ℝ) (lender : I) (x0 : I → ℝ)
    (hlam : ∀ t, GovernanceFeedbackAndAmendment.lamUsed c
      (regimePath par c γi 0 lender x0 t) = 1) :
    ∀ t, regimePath par c γi 0 lender x0 t
      = UnequalPatienceComputeGE.sharePath γi 1
          (OwnershipShareMap.weightsOf par) x0 t := by
  intro t
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [regimePath_succ, zero_interest_recovers, ih]
    have hlam' : GovernanceFeedbackAndAmendment.lamUsed c
        (UnequalPatienceComputeGE.sharePath γi 1
          (OwnershipShareMap.weightsOf par) x0 t) = 1 := by
      rw [← ih]
      exact hlam t
    have hsucc : UnequalPatienceComputeGE.sharePath γi 1
          (OwnershipShareMap.weightsOf par) x0 (t + 1)
        = VotedOwnership.issue γi 1
            (ConstrainedShares.saveStep
              (OwnershipShareMap.weightsOf par)
              (UnequalPatienceComputeGE.sharePath γi 1
                (OwnershipShareMap.weightsOf par) x0 t)) :=
      ConstrainedShares.pathK_succ γi 1
        (fun _ => OwnershipShareMap.weightsOf par) x0 t
    unfold OwnershipShareMap.shareSuccessor
      ConstrainedShares.stepK
    rw [hsucc, hlam']

#print axioms OwnershipDynamicsRegimes.regimePath_zero_interest_eq_sharePath

omit [Fintype κ] [Fintype J] [DecidableEq J] in
/-- **NEGATIVE: R0 does not prevent concentration.** With debt
banned (zero interest) and full pro rata, unequal patience still
hands ownership to the most patient type: its share is monotone
and tends to one, every other type's share tends to zero. Stage
1259 `limit_no_grant_unique_max` transported along the path
identification. Banning interest-bearing debt is not a
deconcentration policy under unequal patience. -/
theorem r0_concentration_unequal_patience
    (par : ComputeEquilibriumParams I κ J)
    (c : ComputeConstitutionalAmendments.Constitution)
    {γi : ℝ} (hγi : 0 ≤ γi) (lender : I) {x0 : I → ℝ}
    (hx0 : VotedOwnership.Simplex x0)
    (hβ : ∀ j, 0 < par.βi j) (hi0 : 0 < x0 lender)
    (hmax : ∀ j, j ≠ lender → par.βi j < par.βi lender)
    (hlam : ∀ t, GovernanceFeedbackAndAmendment.lamUsed c
      (regimePath par c γi 0 lender x0 t) = 1) :
    Monotone (fun t =>
      regimePath par c γi 0 lender x0 t lender) ∧
    (∀ j, j ≠ lender → Tendsto (fun t =>
      regimePath par c γi 0 lender x0 t j) atTop (𝓝 0)) ∧
    Tendsto (fun t =>
      regimePath par c γi 0 lender x0 t lender)
      atTop (𝓝 1) := by
  have hlim := UnequalPatienceLimit.limit_no_grant_unique_max
    par γi hγi hβ x0 hx0 lender hi0 hmax
  have heq : ∀ t, regimePath par c γi 0 lender x0 t
      = UnequalPatienceComputeGE.sharePath γi 1
          (OwnershipShareMap.weightsOf par) x0 t :=
    regimePath_zero_interest_eq_sharePath par c γi lender x0 hlam
  refine ⟨?_, fun j hj => ?_, ?_⟩
  · intro a b hab
    show regimePath par c γi 0 lender x0 a lender
      ≤ regimePath par c γi 0 lender x0 b lender
    rw [heq a, heq b]
    exact hlim.1 hab
  · have h := hlim.2.1 j hj
    simp only [heq]
    exact h
  · have h := hlim.2.2.1
    simp only [heq]
    exact h

#print axioms OwnershipDynamicsRegimes.r0_concentration_unequal_patience

omit [Fintype κ] [Fintype J] [DecidableEq J] in
/-- **NEGATIVE companion: debt is not necessary for
concentration.** The R0 concentration above occurs at identically
zero debt and zero interest; no interest-bearing contract is
present in the economy that concentrates. -/
theorem debt_not_necessary_for_concentration
    (par : ComputeEquilibriumParams I κ J)
    (c : ComputeConstitutionalAmendments.Constitution)
    {γi : ℝ} (hγi : 0 ≤ γi) (lender : I) {x0 : I → ℝ}
    (hx0 : VotedOwnership.Simplex x0)
    (hβ : ∀ j, 0 < par.βi j) (hi0 : 0 < x0 lender)
    (hmax : ∀ j, j ≠ lender → par.βi j < par.βi lender)
    (hlam : ∀ t, GovernanceFeedbackAndAmendment.lamUsed c
      (regimePath par c γi 0 lender x0 t) = 1) :
    Tendsto (fun t =>
      regimePath par c γi 0 lender x0 t lender)
      atTop (𝓝 1) :=
  (r0_concentration_unequal_patience par c hγi lender hx0 hβ
    hi0 hmax hlam).2.2

#print axioms OwnershipDynamicsRegimes.debt_not_necessary_for_concentration

omit [Nonempty I] [Fintype κ] [Fintype J] [DecidableEq J] in
/-- **NEGATIVE guard: debt is not sufficient for
concentration.** Permission to borrow with zero interest transfer
(zero stock, or a quoted rate of one) leaves the share path
identical to the banned arm's, and net borrowing that exactly
covers cash interest leaves funds and the issuance rate identical
too. The concentration claim needs a positive transfer, stated. -/
theorem debt_not_sufficient_for_concentration
    (par : ComputeEquilibriumParams I κ J)
    (c : ComputeConstitutionalAmendments.Constitution)
    (γi : ℝ) (lender : I) (x0 : I → ℝ)
    (terms : DebtRegimeEquilibrium.DebtTerms)
    (savings retained debt ph alloc Kc : ℝ) :
    (∀ t, regimePath par c γi 0 lender x0 t
      = EqualPatienceFrozen.sharePathOf par c γi x0 t) ∧
    DebtRegimeEquilibrium.fundsWithDebt terms savings retained
        debt (DebtRegimeEquilibrium.interestOn terms debt)
      = FundingPortfolioAndGoodsClosure.fundsOf savings
          retained ∧
    OwnershipShareMap.gammaIOf ph
        (DebtRegimeEquilibrium.fundsWithDebt terms savings
          retained debt
          (DebtRegimeEquilibrium.interestOn terms debt))
        alloc Kc
      = OwnershipShareMap.gammaIOf ph
          (FundingPortfolioAndGoodsClosure.fundsOf savings
            retained) alloc Kc := by
  have hpath : ∀ t, regimePath par c γi 0 lender x0 t
      = EqualPatienceFrozen.sharePathOf par c γi x0 t := by
    intro t
    induction t with
    | zero => rfl
    | succ t ih =>
      rw [regimePath_succ, zero_interest_recovers, ih]
      rfl
  have hfunds : DebtRegimeEquilibrium.fundsWithDebt terms
        savings retained debt
        (DebtRegimeEquilibrium.interestOn terms debt)
      = FundingPortfolioAndGoodsClosure.fundsOf savings
          retained := by
    have h := funds_gap_signed terms savings retained debt
      (DebtRegimeEquilibrium.interestOn terms debt)
    rw [sub_self] at h
    linarith
  exact ⟨hpath, hfunds, by rw [hfunds]⟩

#print axioms OwnershipDynamicsRegimes.debt_not_sufficient_for_concentration

omit [Nonempty I] [Fintype κ] [Fintype J] [DecidableEq J] in
/-- **Equal patience does not protect once interest flows.**
Stage 1258 freezes the banned arm at equal patience; a positive
transfer to one type strictly raises that type's successor share
above its current share at full pro rata. -/
theorem equal_patience_transfer_moves
    (par : ComputeEquilibriumParams I κ J)
    (c : ComputeConstitutionalAmendments.Constitution)
    (hlo0 : 0 ≤ c.lo) (hlo1 : c.lo ≤ 1)
    {γi interest : ℝ} (hγi : 0 ≤ γi) (hint : 0 < interest)
    (lender : I) {x : I → ℝ}
    (hx : VotedOwnership.Simplex x) {p : ℝ} (hp : 0 < p)
    (hβeq : ∀ i, par.βi i = p)
    (hothers : 0 < ∑ j ∈ Finset.univ.erase lender,
      par.βi j * x j)
    (hlam : GovernanceFeedbackAndAmendment.lamUsed c x = 1) :
    x lender
      < regimeSuccessor par c γi interest lender x lender := by
  have hzero : regimeSuccessor par c γi 0 lender x = x := by
    rw [zero_interest_recovers]
    unfold OwnershipShareMap.shareSuccessor
      ConstrainedShares.stepK
    rw [hlam, VotedOwnership.issue_one γi _ hγi]
    funext i
    unfold ConstrainedShares.saveStep
      OwnershipShareMap.weightsOf
    have hsum : ∑ j, par.βi j * x j = p := by
      have hcong : (∑ j, par.βi j * x j) = ∑ j, p * x j :=
        Finset.sum_congr rfl fun j _ => by rw [hβeq j]
      rw [hcong, ← Finset.mul_sum, hx.2, mul_one]
    rw [hsum, hβeq i]
    exact mul_div_cancel_left₀ (x i) hp.ne'
  have hlt := lender_share_strictMono_interest par c hlo0 hlo1
    hγi lender le_rfl hint (by rw [hβeq lender]; exact hp)
    (by rw [hβeq lender]
        exact mul_nonneg hp.le (hx.1 lender)) hothers
  rw [hzero] at hlt
  exact hlt

#print axioms OwnershipDynamicsRegimes.equal_patience_transfer_moves

omit [Fintype κ] [Fintype J] [DecidableEq J] in
/-- **Floor bounds the index in the banned arm.** Composing the
Stage 1257 successor floor with Stage 1262 `floor_bounds_top`:
when the used rule is below full pro rata and issuance positive,
the R0 successor's concentration index is at most
`1 - (card I - 1) * floor`. The grant leg, not the debt ban, is
what bounds concentration here. -/
theorem r0_floor_bounds_herf
    (par : ComputeEquilibriumParams I κ J)
    (V : ParamsValid par)
    (c : ComputeConstitutionalAmendments.Constitution)
    (hlo0 : 0 ≤ c.lo) (hlo1 : c.lo ≤ 1)
    {γi : ℝ} (hγi : 0 ≤ γi) {x : I → ℝ}
    (hx : VotedOwnership.Simplex x) :
    CaptureConcentration.herf
        (OwnershipShareMap.shareSuccessor par c γi x)
      ≤ 1 - ((Fintype.card I : ℝ) - 1)
          * ((1 - GovernanceFeedbackAndAmendment.lamUsed c x)
            * γi / (Fintype.card I : ℝ) / (1 + γi)) := by
  obtain ⟨hsimplex, hfloor, -, -⟩ :=
    OwnershipShareMap.successor_simplex_floor par V c hlo0 hlo1
      γi hγi x hx
  exact (ConcentrationBounds.floor_bounds_top hsimplex.1
    hsimplex.2 hfloor).2.1

#print axioms OwnershipDynamicsRegimes.r0_floor_bounds_herf

/-- Witness debt terms: allowed, quoted gross rate `2`, cap `1`,
collateral share `1 / 2`. -/
def witnessTerms : DebtRegimeEquilibrium.DebtTerms where
  allowed := true
  grossRate := 2
  cap := 1
  collateralShare := 1 / 2

#print axioms OwnershipDynamicsRegimes.witnessTerms

/-- **Non-vacuity witness.** Patience `(1/2, 5/6)`, equal shares,
issuance rate `1/4`, Stage 1257 witness constitution with used
rule `1`. Quoted rate `Rd = 2` above goods return `Rg = 3/2`, debt
stock `1/4` within cap, lender the patient type participating at
the quoted rate, cash interest `1/4`. R0 successor `(3/8, 5/8)`;
R1 successor `(2/7, 5/7)`; lender share strictly higher in R1 and
the concentration index strictly higher, `29/49` against `17/32`.
The stock is supplied: at this rate Stage 1292's gain-optimal
borrowing is zero, so the exhibit is the transfer effect of a
positive stock, not a chosen borrowing. -/
theorem ownership_dynamics_witness :
    DebtRegimeEquilibrium.DebtTermsValid witnessTerms ∧
    (1 / 4 : ℝ) ≤ witnessTerms.cap ∧
    (3 / 2 : ℝ) < witnessTerms.grossRate ∧
    DebtRegimeEquilibrium.Participates (5 / 6)
      witnessTerms.grossRate ∧
    DebtRegimeEquilibrium.interestOn witnessTerms (1 / 4)
      = 1 / 4 ∧
    OwnershipShareMap.shareSuccessor
        (OwnershipShareMap.witnessParamsOf 1)
        OwnershipShareMap.witnessConstitution (1 / 4)
        ![1 / 2, 1 / 2] = ![3 / 8, 5 / 8] ∧
    regimeSuccessor (OwnershipShareMap.witnessParamsOf 1)
        OwnershipShareMap.witnessConstitution (1 / 4) (1 / 4) 1
        ![1 / 2, 1 / 2] = ![2 / 7, 5 / 7] ∧
    (5 / 8 : ℝ) < 5 / 7 ∧
    CaptureConcentration.herf (![3 / 8, 5 / 8] : Fin 2 → ℝ)
      = 17 / 32 ∧
    CaptureConcentration.herf (![2 / 7, 5 / 7] : Fin 2 → ℝ)
      = 29 / 49 ∧
    CaptureConcentration.herf (![3 / 8, 5 / 8] : Fin 2 → ℝ)
      < CaptureConcentration.herf (![2 / 7, 5 / 7] : Fin 2 → ℝ) := by
  have hw := OwnershipShareMap.share_map_witness
  have hlam : GovernanceFeedbackAndAmendment.lamUsed
      OwnershipShareMap.witnessConstitution ![1 / 2, 1 / 2]
      = 1 := hw.2.2.2.1
  have hr1 : regimeSuccessor
        (OwnershipShareMap.witnessParamsOf 1)
        OwnershipShareMap.witnessConstitution (1 / 4) (1 / 4) 1
        ![1 / 2, 1 / 2] = ![2 / 7, 5 / 7] := by
    funext i
    unfold regimeSuccessor
    rw [hlam, VotedOwnership.issue_one (1 / 4) _ (by norm_num)]
    fin_cases i <;>
      norm_num [transferStep, carried,
        OwnershipShareMap.witnessParamsOf, Fin.sum_univ_two]
  refine ⟨⟨by norm_num [witnessTerms], by norm_num [witnessTerms],
      by norm_num [witnessTerms]⟩,
    by norm_num [witnessTerms], by norm_num [witnessTerms],
    by unfold DebtRegimeEquilibrium.Participates witnessTerms
       norm_num,
    by unfold DebtRegimeEquilibrium.interestOn witnessTerms
       norm_num,
    hw.2.2.2.2.2.2.2.1, hr1, by norm_num,
    by norm_num [CaptureConcentration.herf, Fin.sum_univ_two],
    by norm_num [CaptureConcentration.herf, Fin.sum_univ_two],
    by norm_num [CaptureConcentration.herf, Fin.sum_univ_two]⟩

#print axioms OwnershipDynamicsRegimes.ownership_dynamics_witness

end OwnershipDynamicsRegimes

end
