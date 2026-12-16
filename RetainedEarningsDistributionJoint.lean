/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Shehzad Ahmed
-/
import OptimalComputeRetentionPayout
import FundingPortfolioAndGoodsClosure

/-!
# Retained earnings and distribution, jointly (Stage 1645)

Roadmap Joint Endogenous Equilibrium 1617--1666, Stage 1645:
`RetainedEarningsDistributionJoint`. Separate draft; not integrated
into the formal library and not published. Classified BRIDGE by the
overlap audit: the retention/distribution choice already exists
(Stage 1212), and the exact surplus split already exists
(Stage 1251). This file redefines no retention policy, payout rule,
budget or funding predicate. It identifies, in one headline, the
optimal retention policy, the distribution it pays, the retained
cash left after reserve top-up, the one-for-one crowding of funded
investment by extra distribution, and the ownership incidence of
replacing retention by subscription. Draft 1573 is a name only in
the audit and is not cited as a proved leg.

**Headline.** `retained_distribution_joint` composes, inside its
proof, `OptimalComputeRetentionPayout.optimal_retention_exists` and
`OptimalComputeRetentionPayout.payout_crowds_investment`
(Stage 1212) with
`FundingPortfolioAndGoodsClosure.retained_distribution_split`
(Stage 1251), instantiated at the required distribution
`Dreq = SustainablePayout.pay κ I (best κ I T)`. That instantiation
is the bridge: the distribution in the surplus split is not a
second, supplied number, it is the steady payout of the optimal
retention policy, because `payoutShare pol = best κ I T`. The
portfolio leg carried from Stage 1212 is the ownership-value
consistency condition: an interior portfolio split exists exactly
at return equalisation between the goods return and the compute
return. The budget pair `(b, b')` in the crowding leg is not
identified with the fund `(κ, I, T)` or with the surplus split;
the base contains no common state joining them, and none is
supplied or claimed here. Joining them at one tuple is Stage 1646.

**Supplied vs derived.**

| Object | Status in this stage |
| --- | --- |
| Claims share `κ`, inflow `I`, reserve target `T`, with `T * κ ≤ I` | Supplied; `T` is the members' required coverage, not derived here |
| Operating surplus, reserve top-up, minimum retained cash `retMin`, and the bounds placing the optimal payout inside the surplus | Supplied hypotheses; surplus generation from dated budget lines is Stage 1252, not reproved |
| Budgets `b`, `b'`, date `t`, saving, goods investment, funded compute cash `c`, `c'`, extra distribution `Δ`, and the line-by-line budget equalities | Supplied (Stage 1212 hypotheses) |
| Optimal retention policy `pol`, `payoutShare pol = best κ I T`, target met, least retention and largest payout among target-meeting policies, uniqueness, and target missed below `pol.r` | Derived (Stage 1212 `optimal_retention_exists`) |
| Distribution `D = pay κ I (payoutShare pol)`, retained cash with `retMin ≤ retained`, `0 ≤ retained`, and `D + retained + topUp = surplus` | Derived (Stage 1251 `retained_distribution_split` at the optimal payout) |
| Extra distribution `Δ` lowers retained cash and funded compute investment by exactly `Δ` | Derived (Stage 1212 `payout_crowds_investment`) |
| Subscription replacing retention raises subscribed funds one-for-one; post shares sum to one; a non-subscribing owner ends with post share zero | Derived (Stage 1212 `payout_crowds_investment`) |
| Interior portfolio split exists iff goods and compute returns are equal | Derived (portfolio leg of Stage 1212 `optimal_retention_exists`) |
| Identification of `(κ, I, T)`, the surplus split and `(b, b')` at one equilibrium tuple; derivation of `T`, `I` or the surplus; common fixed point | Not claimed; Stage 1646 and Gate C |

**NEGATIVE.** `distribution_above_surplus_no_split_NEGATIVE`: if
the required distribution plus reserve top-up plus minimum retained
cash exceeds the surplus, no distribution/retained pair splits the
surplus at all, by the necessity direction of Stage 1251. Retention
choice cannot manufacture the missing cash.

**Non-vacuity.** `witness_concrete` inhabits the retention and
split legs at stated numbers: claims share `1 / 2`, inflow `3 / 2`,
target `2`, optimal payout share and retention rate both `1 / 2`,
distribution `1`, retained `3 / 2`, top-up `1 / 2`, surplus `3`.
The budget-pair crowding hypotheses remain supplied data and are
not witnessed here.

**Status: PARTIAL (BRIDGE).** The joint reading is proved as
stated from the three named base theorems. This is not a new
retention optimum, not a derivation of the target, inflow or
surplus, and not the firm/issuance/ownership fixed point.
-/

namespace RetainedEarningsDistributionJoint

/-- **Headline (BRIDGE).** The optimal retention policy pays the
distribution in the surplus split: `pol` is the least-retention,
largest-payout target-meeting policy, its steady payout is the
distribution `D` of an exact split of the surplus into distribution,
retained cash at or above its minimum, and reserve top-up; raising
distributions by `Δ` in the budget pair crowds funded compute
investment out one-for-one, while subscription in place of retention
leaves non-subscribers with zero post share; and an interior
portfolio split exists exactly at return equalisation. -/
theorem retained_distribution_joint
    (κ I T surplus topUp retMin : ℝ)
    (hκ0 : 0 < κ) (hκ1 : κ < 1) (hI : 0 < I) (hT : 0 < T)
    (hTI : T * κ ≤ I)
    (hpay0 : 0 ≤ SustainablePayout.pay κ I
      (SustainablePayout.best κ I T))
    (hbound : SustainablePayout.pay κ I (SustainablePayout.best κ I T)
        + topUp + retMin ≤ surplus)
    (hbound2 : SustainablePayout.pay κ I (SustainablePayout.best κ I T)
        + topUp ≤ surplus)
    (b b' : ComputeFirmBudgetPath.Budget)
    (savings invGoods c c' Δ : ℝ) (t : ℕ)
    (hrec : b'.receipts t = b.receipts t)
    (hresale : b'.resaleProceeds t = b.resaleProceeds t)
    (hin : b'.inputCost t = b.inputCost t)
    (hwages : b'.wages t = b.wages t)
    (hmaint : b'.maintenance t = b.maintenance t)
    (hdist : b'.distributions t = b.distributions t + Δ)
    (hfund : FirmComputeInvestmentFunding.Funding savings
      (FirmComputeInvestmentFunding.retainedOf b t) invGoods c)
    (hfund' : FirmComputeInvestmentFunding.Funding savings
      (FirmComputeInvestmentFunding.retainedOf b' t) invGoods c') :
    ∃ (pol : OptimalComputeRetentionPayout.RetentionPolicy)
        (D retained : ℝ),
      OptimalComputeRetentionPayout.payoutShare pol
          = SustainablePayout.best κ I T ∧
        T ≤ SustainablePayout.fund κ I
          (OptimalComputeRetentionPayout.payoutShare pol) ∧
        (∀ pol' : OptimalComputeRetentionPayout.RetentionPolicy,
          T ≤ SustainablePayout.fund κ I
              (OptimalComputeRetentionPayout.payoutShare pol') →
            pol.r ≤ pol'.r ∧
            SustainablePayout.pay κ I
                (OptimalComputeRetentionPayout.payoutShare pol')
              ≤ SustainablePayout.pay κ I
                (OptimalComputeRetentionPayout.payoutShare pol)) ∧
        (∀ pol' : OptimalComputeRetentionPayout.RetentionPolicy,
          T ≤ SustainablePayout.fund κ I
              (OptimalComputeRetentionPayout.payoutShare pol') →
            SustainablePayout.pay κ I
                (OptimalComputeRetentionPayout.payoutShare pol')
              = SustainablePayout.pay κ I
                (OptimalComputeRetentionPayout.payoutShare pol) →
            pol'.r = pol.r) ∧
        (∀ r : ℝ, 0 ≤ r → r < pol.r → r ≤ 1 →
          SustainablePayout.fund κ I (1 - r) < T) ∧
        D = SustainablePayout.pay κ I
          (OptimalComputeRetentionPayout.payoutShare pol) ∧
        0 ≤ D ∧ retMin ≤ retained ∧ 0 ≤ retained ∧
        D + retained + topUp = surplus ∧
        FirmComputeInvestmentFunding.retainedOf b' t
          = FirmComputeInvestmentFunding.retainedOf b t - Δ ∧
        c' = c - Δ ∧
        (∀ {ι : Type*} [Fintype ι]
          (m : EndogenousComputeSubscriptions.SubscriptionMarket ι)
            (Δr : ℝ),
          (∑ i, m.alloc i * m.saving i) + (m.retained + Δr)
            = EndogenousComputeSubscriptions.subscribed m + Δr ∧
          (0 < ∑ i, m.alloc i * m.saving i →
            (∑ i, HeterogeneousIssuance.post m.alloc m.saving i) = 1 ∧
            ∀ i, m.alloc i * m.saving i = 0 →
              HeterogeneousIssuance.post m.alloc m.saving i = 0)) ∧
        (∀ (A α γ δ K L C δc p q F : ℝ), 0 < F →
          ((∃ x, 0 < x ∧ x < F ∧ ∀ y, 0 ≤ y → y ≤ F →
              HouseholdPortfolioComputeEquilibrium.portfolioValue
                  (PartialDepreciationHouseholdSaving.grossReturn
                    A α γ δ K L C)
                  (HouseholdPortfolioComputeEquilibrium.computeReturn
                    δc p q)
                  F y
                ≤ HouseholdPortfolioComputeEquilibrium.portfolioValue
                    (PartialDepreciationHouseholdSaving.grossReturn
                      A α γ δ K L C)
                    (HouseholdPortfolioComputeEquilibrium.computeReturn
                      δc p q)
                    F x)
            ↔ PartialDepreciationHouseholdSaving.grossReturn
                  A α γ δ K L C
                = HouseholdPortfolioComputeEquilibrium.computeReturn
                    δc p q)) := by
  obtain ⟨pol, hshare, htarget, hopt, huniq, hmiss, hport⟩ :=
    OptimalComputeRetentionPayout.optimal_retention_exists
      hκ0 hκ1 hI hT hTI
  obtain ⟨D, retained, hD, hD0, hretmin, hret0, hsplit⟩ :=
    (FundingPortfolioAndGoodsClosure.retained_distribution_split
      surplus topUp
      (SustainablePayout.pay κ I (SustainablePayout.best κ I T))
      retMin).mpr ⟨hpay0, hbound, hbound2⟩
  obtain ⟨hcrowdret, hcrowdc, hsub⟩ :=
    OptimalComputeRetentionPayout.payout_crowds_investment t hrec
      hresale hin hwages hmaint hdist hfund hfund'
  have hDpol : D = SustainablePayout.pay κ I
      (OptimalComputeRetentionPayout.payoutShare pol) := by
    rw [hshare]
    exact hD
  exact ⟨pol, D, retained, hshare, htarget, hopt, huniq, hmiss,
    hDpol, hD0, hretmin, hret0, hsplit, hcrowdret, hcrowdc, hsub,
    hport⟩

/-- **NEGATIVE.** A required distribution, reserve top-up and
minimum retained cash that together exceed the surplus allow no
split of the surplus: the necessity direction of Stage 1251
`retained_distribution_split`. -/
theorem distribution_above_surplus_no_split_NEGATIVE
    (surplus topUp Dreq retMin : ℝ)
    (hover : surplus < Dreq + topUp + retMin) :
    ¬ ∃ D retained : ℝ, D = Dreq ∧ 0 ≤ D ∧ retMin ≤ retained ∧
        0 ≤ retained ∧ D + retained + topUp = surplus := by
  intro hsplit
  have hbound :=
    ((FundingPortfolioAndGoodsClosure.retained_distribution_split
      surplus topUp Dreq retMin).mp hsplit).2.1
  linarith

/-- **Non-vacuity witness.** At claims share `1 / 2`, inflow
`3 / 2` and target `2` the optimal policy retains and pays one
half, the target is met, and distribution `1` with retained
`3 / 2` and top-up `1 / 2` splits surplus `3`. -/
theorem witness_concrete :
    ∃ (pol : OptimalComputeRetentionPayout.RetentionPolicy)
        (D retained : ℝ),
      OptimalComputeRetentionPayout.payoutShare pol = 1 / 2 ∧
        pol.r = 1 / 2 ∧
        2 ≤ SustainablePayout.fund (1 / 2) (3 / 2)
          (OptimalComputeRetentionPayout.payoutShare pol) ∧
        D = 1 ∧ retained = 3 / 2 ∧ D + retained + 1 / 2 = 3 := by
  obtain ⟨pol, hshare, htarget, -, -, -, -⟩ :=
    OptimalComputeRetentionPayout.optimal_retention_exists
      (κ := 1 / 2) (I := 3 / 2) (T := 2)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num)
  have hbest : SustainablePayout.best (1 / 2) (3 / 2) 2 = 1 / 2 := by
    unfold SustainablePayout.best
    norm_num
  have hshare2 : OptimalComputeRetentionPayout.payoutShare pol
      = 1 / 2 :=
    hshare.trans hbest
  have hr : pol.r = 1 / 2 := by
    unfold OptimalComputeRetentionPayout.payoutShare at hshare2
    linarith
  obtain ⟨D, retained, hD, -, -, -, hsplit⟩ :=
    (FundingPortfolioAndGoodsClosure.retained_distribution_split
      3 (1 / 2) 1 1).mpr
      ⟨by norm_num, by norm_num, by norm_num⟩
  exact ⟨pol, D, retained, hshare.trans hbest, hr, htarget, hD,
    by linarith, hsplit⟩

end RetainedEarningsDistributionJoint

#print axioms RetainedEarningsDistributionJoint.retained_distribution_joint
#print axioms RetainedEarningsDistributionJoint.distribution_above_surplus_no_split_NEGATIVE
#print axioms RetainedEarningsDistributionJoint.witness_concrete
