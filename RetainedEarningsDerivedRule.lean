/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Shehzad Ahmed
-/
import OptimalComputeRetentionPayout
import FundingPortfolioAndGoodsClosure

/-!
# Retained-earnings derived rule (Stage 1701)

Separate draft in `drafts-1667-closure/` (M49 stochastic+institutions /
M50 capstone, Stages 1697--1716); not integrated into the formal
library and not published. Base is v2.33 through Stage 1666: Stage
1656 is PARTIAL, the Stage 1650 paths (1038/1117/1179) are not
identified, Stage 1118 is Markov/full-depreciation, Stage 1193 is
stochastic partial depreciation, retained/institutional coordinates
were supplied in the 1656 tuple, and governance/P9/contestability
Stages 1657--1659 are integrated. This file composes named published
base theorems in-proof; it redefines no equilibrium predicate and
imports no separate draft. Exact base module/theorem per stage is in
`OVERLAP_AUDIT_1697_1716.md`.

**Headline.** `retained_earnings_derived_rule_PARTIAL` composes Stage 1645 base `OptimalComputeRetentionPayout.optimal_retention_exists` with `FundingPortfolioAndGoodsClosure.retained_distribution_split`: the least-retention target-meeting policy pays the distribution in an exact surplus split. Target, inflow and surplus remain supplied; the retained coordinate is derived only as this split, not yet inside the 1656 tuple.

**Supplied vs derived.**

| Object | Status in this stage |
| --- | --- |
| Parameters, validity, menus, bounds, initial/kernel or admissibility hypotheses named in the headline | Supplied |
| Headline legs | Derived in-proof from the named base theorems in the overlap audit |
| Identification of this tuple with the Stage 1656 compute tuple / Stage 1024 economy, derivation of supplied `s`, `κ_i`, `m_i`, retained and institutional coordinates beyond the legs stated | Not claimed; PARTIAL residual |

**NEGATIVE.** No split above surplus, as stated.

**Non-vacuity.** Concrete retention optimum at stated numbers.

**Status: PARTIAL (COMPOSE). Retained rule derived as split; insertion into the common 1656 tuple not proved.**
-/

namespace RetainedEarningsDerivedRule

/-- **Headline (COMPOSE, PARTIAL).** Optimal retention policy and
exact distribution/retained/top-up split of the surplus. -/
theorem retained_earnings_derived_rule_PARTIAL
    (κ I T surplus topUp retMin : ℝ)
    (hκ0 : 0 < κ) (hκ1 : κ < 1) (hI : 0 < I) (hT : 0 < T)
    (hTI : T * κ ≤ I)
    (hpay0 : 0 ≤ SustainablePayout.pay κ I
      (SustainablePayout.best κ I T))
    (hbound : SustainablePayout.pay κ I (SustainablePayout.best κ I T)
        + topUp + retMin ≤ surplus)
    (hbound2 : SustainablePayout.pay κ I (SustainablePayout.best κ I T)
        + topUp ≤ surplus) :
    ∃ (pol : OptimalComputeRetentionPayout.RetentionPolicy)
        (D retained : ℝ),
      OptimalComputeRetentionPayout.payoutShare pol
          = SustainablePayout.best κ I T ∧
        T ≤ SustainablePayout.fund κ I
          (OptimalComputeRetentionPayout.payoutShare pol) ∧
        D = SustainablePayout.pay κ I
          (OptimalComputeRetentionPayout.payoutShare pol) ∧
        0 ≤ D ∧ retMin ≤ retained ∧ 0 ≤ retained ∧
        D + retained + topUp = surplus := by
  obtain ⟨pol, hshare, htarget, -, -, -, -⟩ :=
    OptimalComputeRetentionPayout.optimal_retention_exists
      hκ0 hκ1 hI hT hTI
  obtain ⟨D, retained, hD, hD0, hretmin, hret0, hsplit⟩ :=
    (FundingPortfolioAndGoodsClosure.retained_distribution_split
      surplus topUp
      (SustainablePayout.pay κ I (SustainablePayout.best κ I T))
      retMin).mpr ⟨hpay0, hbound, hbound2⟩
  exact ⟨pol, D, retained, hshare, htarget,
    by rw [hshare]; exact hD, hD0, hretmin, hret0, hsplit⟩

/-- **NEGATIVE.** Distribution plus top-up plus minimum retained
above surplus admits no split (Stage 1645 necessity direction). -/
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

/-- **Non-vacuity witness.** Optimal retention at `κ = 1/2`,
inflow `3/2`, target `2`. -/
theorem witness_concrete :
    ∃ pol : OptimalComputeRetentionPayout.RetentionPolicy,
      OptimalComputeRetentionPayout.payoutShare pol
          = SustainablePayout.best (1 / 2) (3 / 2) 2 ∧
        2 ≤ SustainablePayout.fund (1 / 2) (3 / 2)
          (OptimalComputeRetentionPayout.payoutShare pol) := by
  obtain ⟨pol, hshare, htarget, -, -, -, -⟩ :=
    OptimalComputeRetentionPayout.optimal_retention_exists
      (κ := 1 / 2) (I := 3 / 2) (T := 2)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num)
  exact ⟨pol, hshare, htarget⟩

end RetainedEarningsDerivedRule

#print axioms RetainedEarningsDerivedRule.retained_earnings_derived_rule_PARTIAL
#print axioms RetainedEarningsDerivedRule.distribution_above_surplus_no_split_NEGATIVE
#print axioms RetainedEarningsDerivedRule.witness_concrete
