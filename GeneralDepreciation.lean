/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Shehzad Ahmed
-/
import DepreciationGolden
import PartialDepreciationHouseholdSaving

/-!
# General depreciation (Stage 1741)

Separate draft in `drafts-1667-closure/`; not integrated into the
formal library and not published. Base is v2.33 through Stage 1666
plus the 1667--1738 closure/scope drafts (not imported). This file
composes named published base theorems in-proof; it redefines no
base object and imports no separate draft.

**Headline.** Depreciation is general in the base at every
`δ ∈ [0, 1)` and both endpoints are regressions, not assumptions:
`general_depreciation_PARTIAL` composes (i) Stage
`DepreciationGolden.golden_rule_d` — the Euler/golden condition
`β * rgross α A δ (kstar_d α A β δ) = 1` for every `δ ≥ 0`, with
steady capital strictly decreasing in `δ` (`kstar_d_anti`) and the
`δ = 0` regression `kstar_d_zero`; and (ii)
`PartialDepreciationHouseholdSaving.stationary_share` — at partial
depreciation the dated saving share equals `s*` iff the
capital-output ratio is `s* / δ` iff `β * grossReturn = 1`. Full
depreciation recovers the Stage 1130 policy
(`full_depreciation_recovers_1130`, separate leg).

**Kill criterion applied.** `δ` is a supplied parameter throughout:
deriving depreciation from maintenance/usage choice, or a
state-contingent `δ` process inside the joint tuple, would need new
supplied fields. Per the kill criterion this stage stops at
PARTIAL; no endogenous-depreciation claim is made.

**Supplied vs derived.**

| Object | Status in this stage |
| --- | --- |
| `α A β`, depreciation `δ` (any value in range), bundles `K L C` | Supplied |
| Golden Euler condition at every `δ ≥ 0`; `kstar_d` antitone in `δ`; `δ = 0` regression | Derived (`DepreciationGolden`) |
| Saving-share / ratio / Euler three-way equivalence at partial `δ` | Derived (`stationary_share`) |
| `δ` derived from choice or state; depreciation in joint tuple | Not claimed; PARTIAL residual |

**NEGATIVE.** `fixed_share_suboptimal_NEGATIVE` (base
`fixed_share_suboptimal`): at partial depreciation any constant
saving share `s ≠ saveShare` breaks the Euler equation — the
full-depreciation constant-share rule does not generalise.

**Non-vacuity.** `witness_concrete`: `saveShare` at
`α = β = δ = 1 / 2`, `K / Y = 1 / 3` equals `1 / 6 = s*` by direct
computation, and `kstar_d` at `δ = 0` is the no-depreciation stock.

**Status: PARTIAL (BRIDGE). All-`δ` golden/share theory at supplied
`δ`; endogenous depreciation remains open.**
-/

namespace GeneralDepreciation

/-- **Headline leg 1 (BRIDGE, PARTIAL).** Golden Euler condition for
every `δ ≥ 0`, steady capital antitone in `δ`, `δ = 0` regression. -/
theorem general_depreciation_golden_PARTIAL
    (α A β δ δ₂ : ℝ) (hα : 0 < α) (hα1 : α < 1) (hA : 0 < A)
    (hβ : 0 < β) (hβ1 : β < 1) (hδ0 : 0 ≤ δ) (hδ₂ : δ < δ₂) :
    β * DepreciationGolden.rgross α A δ
        (DepreciationGolden.kstar_d α A β δ) = 1 ∧
      DepreciationGolden.kstar_d α A β δ₂
        < DepreciationGolden.kstar_d α A β δ ∧
      DepreciationGolden.kstar_d α A β 0
        = ModifiedGoldenRule.kstar α A β :=
  ⟨DepreciationGolden.golden_rule_d α A β δ hα hα1 hA hβ hβ1 hδ0,
    DepreciationGolden.kstar_d_anti α A β δ δ₂ hα hα1 hA hβ hβ1 hδ0 hδ₂,
    DepreciationGolden.kstar_d_zero α A β⟩

/-- **Headline leg 2.** Partial-depreciation saving share equals
`s*` iff capital-output ratio is `s* / δ` iff Euler holds
(base `stationary_share`, transported at general `δ ∈ (0,1)`). -/
theorem general_depreciation_share_PARTIAL
    {A α γ β δ K L C : ℝ}
    (hβ : 0 < β) (hβ1 : β < 1) (hδ : 0 < δ) (hδ1 : δ < 1)
    (hA : 0 < A) (hα : 0 < α) (hK : 0 < K) (hL : 0 < L) (hC : 0 < C) :
    (PartialDepreciationHouseholdSaving.saveShare α β δ K
          (ComputeAugmentedProduction.Y A α γ K L C)
        = LabourConverge.sstar α β δ
      ↔ K / ComputeAugmentedProduction.Y A α γ K L C
        = LabourConverge.sstar α β δ / δ) ∧
    (β * PartialDepreciationHouseholdSaving.grossReturn A α γ δ K L C
        = 1
      ↔ K / ComputeAugmentedProduction.Y A α γ K L C
        = LabourConverge.sstar α β δ / δ) :=
  PartialDepreciationHouseholdSaving.stationary_share hβ hβ1 hδ hδ1
    hA hα hK hL hC

/-- **NEGATIVE.** At partial depreciation a constant saving share
different from the dated `saveShare` breaks Euler (base
`fixed_share_suboptimal`, transported). -/
theorem fixed_share_suboptimal_NEGATIVE
    {A α γ s β δ K L C : ℝ}
    (hβ : 0 < β) (hβ1 : β < 1) (hδ1 : δ < 1) (hA : 0 < A)
    (hK : 0 < K) (hL : 0 < L) (hC : 0 < C)
    (hs : s ≠ PartialDepreciationHouseholdSaving.saveShare α β δ K
      (ComputeAugmentedProduction.Y A α γ K L C)) :
    s * ComputeAugmentedProduction.Y A α γ K L C + (1 - δ) * K
      ≠ β * PartialDepreciationHouseholdSaving.grossReturn
          A α γ δ K L C * K :=
  (PartialDepreciationHouseholdSaving.fixed_share_suboptimal hβ hβ1
    hδ1 hA hK hL hC).2.1 hs

/-- **Non-vacuity witness.** `saveShare (1/2) (1/2) (1/2) 1 3 = 1/6`
by computation; `δ = 0` regression at concrete parameters. -/
theorem witness_concrete :
    PartialDepreciationHouseholdSaving.saveShare
        (1 / 2) (1 / 2) (1 / 2) 1 3 = 1 / 6 ∧
      DepreciationGolden.kstar_d (1 / 2) 2 (1 / 2) 0
        = ModifiedGoldenRule.kstar (1 / 2) 2 (1 / 2) := by
  constructor
  · norm_num [PartialDepreciationHouseholdSaving.saveShare]
  · exact DepreciationGolden.kstar_d_zero _ _ _

end GeneralDepreciation

#print axioms GeneralDepreciation.general_depreciation_golden_PARTIAL
#print axioms GeneralDepreciation.general_depreciation_share_PARTIAL
#print axioms GeneralDepreciation.fixed_share_suboptimal_NEGATIVE
#print axioms GeneralDepreciation.witness_concrete
