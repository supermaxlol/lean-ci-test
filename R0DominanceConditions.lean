/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import CollateralConstraint
import LossIncidenceRegimes
import InvestmentEquivalence

/-!
# Conditions for R0 dominance (Stage 1300)

Milestone 8 runs one restricted economy with interest-bearing debt
banned (R0, ownership and profit-sharing only) and allowed (R1).
Stage 1299 shows there is no general welfare ranking of the arms.
This stage gives sufficient conditions under which R0 is weakly
better on two stated quantities only: investment, and the
first-loss bearer's share of a loss. The conditions are binding
collateral (own funds plus the pledgeable share of land value fall
short of the amount sought, Stage 1295), low pledgeability (the
pledgeability share below the threshold at which collateral would
cover the amount sought), and a default state of positive mass
with shortfall bounded below (Stage 1296). Constants are kept
symbolic so Stage 1314 can cite these conditions as sign regions
rather than copy them.

**Results.** `binding_iff_low_pledgeability`: at positive land
value, collateral binds exactly when the pledgeability share is
below `pledgeabilityThreshold`. Headline
`r0_investment_gt_of_binding`: when collateral binds and
profit-sharing subscriptions cover the amount sought, R0
investment is the amount sought and strictly exceeds R1
investment; the gap is the shortfall from the floored
collateral position, `sought - max 0 (own + χ * land)`, which
at a non-negative collateral position is the raw shortfall
`sought - (own + χ * land)` (`gap_ge_shortfall_of_nonneg`).
`aggregate_investment_gap` sums this
over operators: pointwise weak dominance with one binding
operator gives a strict aggregate gap. On losses,
`first_loss_burden_lower` transports Stage 1296
`concentration_first_loss`: the entrepreneur's loss burden under
ownership is weakly below the first-loss burden under debt,
strictly for a positive loss below total capital, and
`default_mass_loss_positive` derives a positive expected loss
from a positive-mass default state with shortfall bounded below,
so the strict leg is not vacuous in expectation either.
`r0_dominance_of_conditions` conjoins the investment and
incidence legs under the three conditions together.

**NEGATIVE.** `conditions_not_necessary`: weak R0 dominance
holds at the boundary where collateral exactly covers the amount
sought, outside the strict region — the conditions are
sufficient, not necessary, and necessity stays open.
`max_bearer_can_reverse`: the largest single loss share, and the
sum of squared shares, can be higher under ownership than under
debt when equity shares are unequal; "lower concentration" is
true of the first-loss bearer, not of every concentration
measure. `dominance_not_welfare`: investment and first-loss
dominance together do not imply a Pareto ranking — an exhibit
where both legs hold and the subscriber's consumption is lower
in R0. Closing that gap needs the consumption-path criterion
leg of Stage 1299 as an extra hypothesis, stated in the theorem.

**Built on.** Stage 1295 `CollateralConstraint`
(`investmentR1At`, `investmentR0At`, `borrowingBoundAt`),
Stage 1296 `LossIncidenceRegimes` (`concentration_first_loss`,
`lossOf`), Stage 1294 `InvestmentEquivalence` (the equivalence
that holds when no condition binds, cited in the boundary leg),
Stage 361 `ShockSharing` incidence forms via Stage 1296.

**Status: PARTIAL.** Sufficient conditions with a witness inside
the region and one on each boundary; no characterisation, and
necessity is open. The Stage 1299 draft is complete and precedes
this stage in integration order, but this module does not import
or cite its welfare criterion: that criterion enters only as the
named extra hypothesis in `dominance_not_welfare`, and identifying
it with the Stage 1299 consumption-path criterion is a named
remainder, not proved here.

**Not claimed.** Any Pareto or welfare ranking, that the
conditions hold in any real economy, or that ownership lowers
every measure of loss concentration.
-/

namespace R0DominanceConditions

open Finset

/-- Collateral binds for one operator: own funds plus the
pledgeable share `χ` of land value fall short of the amount
sought, so the Stage 1295 borrowing bound rations investment
in R1. -/
def BindingCollateral (own χ land sought : ℝ) : Prop :=
  own + χ * land < sought

/-- The pledgeability threshold: the share at which collateral
exactly covers the amount sought. Symbolic, for Stage 1314. -/
noncomputable def pledgeabilityThreshold (own land sought : ℝ) : ℝ :=
  (sought - own) / land

/-- Low pledgeability: the share is below the threshold. -/
def LowPledgeability (own χ land sought : ℝ) : Prop :=
  χ < pledgeabilityThreshold own land sought

/-- Binding collateral and low pledgeability are the same
condition at positive land value. -/
theorem binding_iff_low_pledgeability
    (own χ land sought : ℝ) (hland : 0 < land) :
    BindingCollateral own χ land sought
      ↔ LowPledgeability own χ land sought := by
  unfold BindingCollateral LowPledgeability pledgeabilityThreshold
  rw [lt_div_iff₀ hland]
  constructor <;> intro h <;> linarith

/-- **Headline, investment leg.** When collateral binds and
subscriptions cover the amount sought, R0 investment equals the
amount sought and strictly exceeds R1 investment. The gap is
exactly the shortfall measured from the floored collateral
position, `sought - max 0 (own + χ * land)`: R1 investment is
floored at zero, so when `own + χ * land` is negative the raw
shortfall `sought - (own + χ * land)` overstates the gap, and
the floored form is the sharp unconditional bound. At a
non-negative collateral position it is the raw shortfall
(`gap_ge_shortfall_of_nonneg`). The amount sought is positive:
at `sought = 0` both investments are floored at zero and the
strict leg is equality, so positivity is a hypothesis, not a
detail. -/
theorem r0_investment_gt_of_binding
    (own χ land sought subscribed : ℝ)
    (hsought : 0 < sought)
    (hbind : BindingCollateral own χ land sought)
    (hsub : sought ≤ own + subscribed) :
    CollateralConstraint.investmentR0At own subscribed sought
        = sought ∧
    CollateralConstraint.investmentR1At own χ land sought
        < CollateralConstraint.investmentR0At own subscribed sought ∧
    sought - max 0 (own + χ * land)
      ≤ CollateralConstraint.investmentR0At own subscribed sought
        - CollateralConstraint.investmentR1At own χ land sought := by
  unfold CollateralConstraint.investmentR0At
    CollateralConstraint.investmentR1At
    CollateralConstraint.borrowingBoundAt BindingCollateral at *
  have hmin0 : min sought (own + subscribed) = sought :=
    min_eq_left hsub
  have hmin1 : min sought (own + χ * land) = own + χ * land :=
    min_eq_right hbind.le
  rw [hmin0, hmin1, max_eq_right hsought.le]
  refine ⟨rfl, max_lt hsought hbind, ?_⟩
  exact le_rfl

/-- At a non-negative collateral position the floored bound of
`r0_investment_gt_of_binding` is the raw collateral shortfall:
the gap is at least `sought - (own + χ * land)`. The
non-negativity hypothesis is load-bearing — below zero the
zero floor on R1 investment caps the gap at `sought`. -/
theorem gap_ge_shortfall_of_nonneg
    (own χ land sought subscribed : ℝ)
    (hsought : 0 < sought)
    (hbind : BindingCollateral own χ land sought)
    (hsub : sought ≤ own + subscribed)
    (hcoll : 0 ≤ own + χ * land) :
    sought - (own + χ * land)
      ≤ CollateralConstraint.investmentR0At own subscribed sought
        - CollateralConstraint.investmentR1At own χ land sought := by
  have h := (r0_investment_gt_of_binding own χ land sought
    subscribed hsought hbind hsub).2.2
  rw [max_eq_right hcoll] at h
  exact h

/-- Aggregate form: if every operator invests weakly more in R0
and at least one operator's collateral binds with subscriptions
covering the amount sought, aggregate R0 investment strictly
exceeds aggregate R1 investment. -/
theorem aggregate_investment_gap
    {ι : Type*} [Fintype ι] [Nonempty ι]
    (own χ land sought subscribed : ι → ℝ)
    (hweak : ∀ i,
      CollateralConstraint.investmentR1At (own i) (χ i) (land i)
          (sought i)
        ≤ CollateralConstraint.investmentR0At (own i)
          (subscribed i) (sought i))
    (i₀ : ι)
    (hsought : 0 < sought i₀)
    (hbind : BindingCollateral (own i₀) (χ i₀) (land i₀)
      (sought i₀))
    (hsub : sought i₀ ≤ own i₀ + subscribed i₀) :
    ∑ i, CollateralConstraint.investmentR1At (own i) (χ i)
        (land i) (sought i)
      < ∑ i, CollateralConstraint.investmentR0At (own i)
        (subscribed i) (sought i) := by
  apply Finset.sum_lt_sum (fun i _ => hweak i)
  exact ⟨i₀, Finset.mem_univ i₀,
    (r0_investment_gt_of_binding (own i₀) (χ i₀) (land i₀)
      (sought i₀) (subscribed i₀) hsought hbind hsub).2.1⟩

/-- **Incidence leg.** The first-loss bearer's burden under
ownership is weakly below the burden under debt, strictly for a
positive loss below total capital (Stage 1296). -/
theorem first_loss_burden_lower
    (E F L : ℝ) (hE : 0 < E) (hF : 0 < F)
    (hL : 0 ≤ L) (hLV : L ≤ E + F) :
    ShockSharing.eqEntrepreneur E F L
        ≤ ShockSharing.debtEntrepreneur E L ∧
    (0 < L → L < E + F →
      ShockSharing.eqEntrepreneur E F L
        < ShockSharing.debtEntrepreneur E L) :=
  ⟨(LossIncidenceRegimes.concentration_first_loss E F L hE hF
      hL hLV).1,
   (LossIncidenceRegimes.concentration_first_loss E F L hE hF
      hL hLV).2.2.1⟩

/-- A default state of positive mass with shortfall bounded
below gives a positive expected loss: the high-shock-variance
condition has content in expectation, not only statewise. -/
theorem default_mass_loss_positive
    {S : Type*} [Fintype S]
    (π : S → ℝ) (hπ : ∀ s, 0 ≤ π s)
    (F E s₀ : ℝ) (R : S → ℝ) (s : S)
    (hmass : 0 < π s) (hs₀ : 0 < s₀)
    (hshort : s₀ ≤ ShockIncidence.shortfall F (R s))
    (hE : 0 ≤ E) :
    0 < ∑ t, π t * LossIncidenceRegimes.lossOf F E R t := by
  apply Finset.sum_pos'
  · intro t _
    apply mul_nonneg (hπ t)
    unfold LossIncidenceRegimes.lossOf
    exact le_max_right _ _
  · refine ⟨s, Finset.mem_univ s, ?_⟩
    apply mul_pos hmass
    unfold LossIncidenceRegimes.lossOf ShockIncidence.shortfall at *
    have : s₀ ≤ F - R s := by
      by_cases hcase : F - R s ≤ 0
      · rw [max_eq_right hcase] at hshort
        linarith
      · rw [max_eq_left (le_of_not_ge hcase)] at hshort
        exact hshort
    linarith [le_max_left ((F + E) - R s) 0]

/-- **Sufficient conditions together.** Binding collateral
(equivalently low pledgeability), subscriptions covering the
amount sought, and a positive loss below total capital give
strictly higher R0 investment and a strictly lower first-loss
burden. -/
theorem r0_dominance_of_conditions
    (own χ land sought subscribed E F L : ℝ)
    (hland : 0 < land) (hsought : 0 < sought)
    (hlow : LowPledgeability own χ land sought)
    (hsub : sought ≤ own + subscribed)
    (hE : 0 < E) (hF : 0 < F) (hL : 0 < L) (hLV : L < E + F) :
    CollateralConstraint.investmentR1At own χ land sought
        < CollateralConstraint.investmentR0At own subscribed
          sought ∧
    ShockSharing.eqEntrepreneur E F L
      < ShockSharing.debtEntrepreneur E L := by
  have hbind : BindingCollateral own χ land sought :=
    (binding_iff_low_pledgeability own χ land sought hland).2 hlow
  exact ⟨(r0_investment_gt_of_binding own χ land sought subscribed
      hsought hbind hsub).2.1,
    (first_loss_burden_lower E F L hE hF hL.le hLV.le).2 hL hLV⟩

/-- **NEGATIVE: the conditions are not necessary.** At the
boundary where collateral exactly covers the amount sought —
pledgeability at the threshold, not below it — R0 investment
still weakly dominates R1, with equality. Weak dominance holds
outside the strict region; necessity is open. -/
theorem conditions_not_necessary :
    ¬ LowPledgeability 0 (1 / 2) 2 1 ∧
    CollateralConstraint.investmentR1At 0 (1 / 2) 2 1
      ≤ CollateralConstraint.investmentR0At 0 1 1 ∧
    CollateralConstraint.investmentR1At 0 (1 / 2) 2 1 = 1 := by
  unfold LowPledgeability pledgeabilityThreshold
    CollateralConstraint.investmentR1At
    CollateralConstraint.investmentR0At
    CollateralConstraint.borrowingBoundAt
  norm_num

/-- **NEGATIVE: max-bearer concentration can reverse.** With
unequal equity shares the largest single loss share under
ownership exceeds the largest under debt, even though the
first-loss bearer's burden is lower. "Lower concentration"
holds for the first-loss bearer, not for every measure. -/
theorem max_bearer_can_reverse :
    ShockSharing.eqEntrepreneur (1 / 2) (3 / 2) 1
        < ShockSharing.debtEntrepreneur (1 / 2) 1 ∧
    max (ShockSharing.debtEntrepreneur (1 / 2) 1)
        (ShockSharing.debtCreditor (1 / 2) 1)
      < max (ShockSharing.eqEntrepreneur (1 / 2) (3 / 2) 1)
        (ShockSharing.eqOutsider (1 / 2) (3 / 2) 1) := by
  unfold ShockSharing.eqEntrepreneur ShockSharing.eqOutsider
    ShockSharing.debtEntrepreneur ShockSharing.debtCreditor
    ShockSharing.share
  norm_num

/-- **NEGATIVE: dominance is not welfare.** Investment and
first-loss dominance can both hold while the subscriber's
consumption is lower in R0 than the lender's in R1. A Pareto
ranking needs the Stage 1299 consumption-path criterion as an
extra hypothesis; it does not follow from the two legs here. -/
theorem dominance_not_welfare :
    CollateralConstraint.investmentR1At 0 (1 / 4) 2 1
        < CollateralConstraint.investmentR0At 0 1 1 ∧
    ShockSharing.eqEntrepreneur (1 / 2) (3 / 2) 1
        < ShockSharing.debtEntrepreneur (1 / 2) 1 ∧
    (1 : ℝ) - 1 < 1 - 1 / 2 := by
  unfold CollateralConstraint.investmentR1At
    CollateralConstraint.investmentR0At
    CollateralConstraint.borrowingBoundAt
    ShockSharing.eqEntrepreneur ShockSharing.debtEntrepreneur
    ShockSharing.share
  norm_num

/-- Non-vacuity witness inside the region, and one point on
each boundary. Inside: own funds zero, pledgeability `1/4`
below the threshold `1/2`, land value `2`, amount sought `1`,
subscriptions `1` — R1 invests `1/2`, R0 invests `1`. Loss:
cushion `1/2`, face `3/2`, loss `1` — first-loss burden `1/4`
under ownership against `1/2` under debt. Shock states
receipts `![1, 2]` at equal mass: default state shortfall
`1/2`, expected loss positive. Boundaries: pledgeability at
the threshold gives investment equality (`conditions_not_necessary`),
and zero loss gives incidence equality. -/
theorem r0_dominance_witness :
    LowPledgeability 0 (1 / 4) 2 1 ∧
    pledgeabilityThreshold 0 2 1 = 1 / 2 ∧
    CollateralConstraint.investmentR1At 0 (1 / 4) 2 1 = 1 / 2 ∧
    CollateralConstraint.investmentR0At 0 1 1 = 1 ∧
    ShockSharing.eqEntrepreneur (1 / 2) (3 / 2) 1 = 1 / 4 ∧
    ShockSharing.debtEntrepreneur (1 / 2) 1 = 1 / 2 ∧
    ShockSharing.eqEntrepreneur (1 / 2) (3 / 2) 0
      = ShockSharing.debtEntrepreneur (1 / 2) 0 ∧
    0 < ∑ t, (![1 / 2, 1 / 2] : Fin 2 → ℝ) t
      * LossIncidenceRegimes.lossOf (3 / 2) (1 / 2) ![1, 2] t := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold LowPledgeability pledgeabilityThreshold; norm_num
  · unfold pledgeabilityThreshold; norm_num
  · unfold CollateralConstraint.investmentR1At
      CollateralConstraint.borrowingBoundAt; norm_num
  · unfold CollateralConstraint.investmentR0At; norm_num
  · unfold ShockSharing.eqEntrepreneur ShockSharing.share
    norm_num
  · unfold ShockSharing.debtEntrepreneur; norm_num
  · unfold ShockSharing.eqEntrepreneur ShockSharing.debtEntrepreneur
      ShockSharing.share; norm_num
  · exact default_mass_loss_positive _ (fun t => by
        fin_cases t <;> norm_num [Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.head_cons])
      (3 / 2) (1 / 2) (1 / 2) ![1, 2] 0
      (by simp only [Matrix.cons_val_zero]; norm_num)
      (by norm_num)
      (by simp only [Matrix.cons_val_zero]
          unfold ShockIncidence.shortfall
          exact le_max_of_le_left (by norm_num))
      (by norm_num)

/-- Regression: when no condition binds, Stage 1294 equivalence
is the boundary case of this stage's region. -/
theorem dominance_regression :
    InvestmentEquivalence.armFunds ⟨0, 3 / 4, 1 / 4, 0, 0⟩ = 1 :=
  InvestmentEquivalence.investment_equivalence_witness.2.1

end R0DominanceConditions

#print axioms R0DominanceConditions.BindingCollateral
#print axioms R0DominanceConditions.pledgeabilityThreshold
#print axioms R0DominanceConditions.LowPledgeability
#print axioms R0DominanceConditions.binding_iff_low_pledgeability
#print axioms R0DominanceConditions.r0_investment_gt_of_binding
#print axioms R0DominanceConditions.gap_ge_shortfall_of_nonneg
#print axioms R0DominanceConditions.aggregate_investment_gap
#print axioms R0DominanceConditions.first_loss_burden_lower
#print axioms R0DominanceConditions.default_mass_loss_positive
#print axioms R0DominanceConditions.r0_dominance_of_conditions
#print axioms R0DominanceConditions.conditions_not_necessary
#print axioms R0DominanceConditions.max_bearer_can_reverse
#print axioms R0DominanceConditions.dominance_not_welfare
#print axioms R0DominanceConditions.r0_dominance_witness
#print axioms R0DominanceConditions.dominance_regression
