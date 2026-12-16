/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import RegimeComparisonFrame

/-!
# Regime comparison kernel (Stage 1472)

Full Formula roadmap 1467--1516, Stage 1472: `RegimeComparisonKernel`. Separate
draft, not integrated into the formal library. It composes the
existing base named under Built on; it does not redefine the state,
the viability kernel, ESC settlement, or any organ. Where this layer
overlaps a landed result, that result is bridge_headline as a bridge leg
(`bridge_headline`), not re-derived. The formula reading is
S_{t+1} = T(S_t, Gamma(S_t)) with S_0 in the viability kernel;
this file is a bridge/interface file only: duplicate scalar content is removed, and only the bridge corollary, NEGATIVE and witness remain.

**Results.**

* `RegimeMargins`
* `weakestRegimeMargin`
* `ownershipAdvantage`
* `ownership_positive_weakest_negative_NEGATIVE`
* `witness_concrete`
* `bridge_headline`

The NEGATIVE and the concrete witness are among the results above;
`headline` joins the principal bound or criterion with its companion.

**Supplied:** the interest, debt, ownership and post-wage margins at matched primitives.
**Derived:** the weakest margin, the ownership-over-debt advantage, and the NEGATIVE.

**Built on.** `RegimeComparisonFrame`: `SameEconomy`, `restriction_recovers_r0`, `r0_lifts_to_banned`, `regime_comparison_witness`. This stage compares separately stated regime margins; no regime is redefined.

**Status: PARTIAL.** The stated-numbers layer above is complete as
stated. Not yet joined: the full kernel dynamics over the imported
state, the empirical measurement of the supplied quantities, and the
neighbouring Full Formula stages, which are prose-mentioned only and not
imported here.

**Not claimed.** No claim a welfare ranking of regimes, or that the margins are measured. Witness numbers are stated
numbers, not measurements.
-/


namespace RegimeComparisonKernel

noncomputable section

structure RegimeMargins where
  interestMargin : ℝ
  debtMargin : ℝ
  ownershipMargin : ℝ
  postWageMargin : ℝ

def weakestRegimeMargin (r : RegimeMargins) : ℝ :=
  min (min r.interestMargin r.debtMargin)
    (min r.ownershipMargin r.postWageMargin)

def ownershipAdvantage (r : RegimeMargins) : ℝ :=
  r.ownershipMargin - r.debtMargin

/-- NEGATIVE: positive ownership margin does not make every regime
margin positive. -/
theorem ownership_positive_weakest_negative_NEGATIVE :
    weakestRegimeMargin ⟨-1, 1, 2, 1⟩ = -1 ∧
    ownershipAdvantage ⟨-1, 1, 2, 1⟩ = 1 := by
  unfold weakestRegimeMargin ownershipAdvantage; norm_num

theorem witness_concrete :
    weakestRegimeMargin ⟨1, 2, 3, 4⟩ = 1 ∧
    ownershipAdvantage ⟨1, 2, 3, 4⟩ = 1 := by
  unfold weakestRegimeMargin ownershipAdvantage; norm_num

/-- Bridge headline: corollary/instantiation of the existing theorem named in the audit; duplicate scalar content removed. PARTIAL interface only. -/
theorem bridge_headline  :
    RegimeComparisonFrame.replacementShare ![1 / 2, 1 / 2] ![1, 2]
        (3 / 2) = 5 / 6 ∧
      (5 / 6 : ℝ) * 1 ≠ min (3 / 2) 1 :=
  ⟨RegimeComparisonFrame.regime_comparison_witness.2.1,
   RegimeComparisonFrame.regime_comparison_witness.2.2.1⟩

#print axioms RegimeComparisonKernel.RegimeMargins
#print axioms RegimeComparisonKernel.weakestRegimeMargin
#print axioms RegimeComparisonKernel.ownershipAdvantage
#print axioms RegimeComparisonKernel.ownership_positive_weakest_negative_NEGATIVE
#print axioms RegimeComparisonKernel.witness_concrete
#print axioms RegimeComparisonKernel.bridge_headline

end

end RegimeComparisonKernel
