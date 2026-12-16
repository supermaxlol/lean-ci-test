/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Shehzad Ahmed
-/
import FactorPrices
import EndogenousFactorPriceClearing

/-!
# Factor prices derived (Stage 1689)

Roadmap closure 1667--1696, Milestone 48, Stage 1689:
`FactorPricesDerived`. Separate draft; not integrated and not
published. Classified COMPOSE/BRIDGE by the overlap audit. Stage
1005 `FactorPrices` derives wage/rent as marginal products with
Euler exhaustion in the two-factor economy; Stage 1320
`clearing_identities` derives positive wage/rent and exhaustion in
the compute-augmented economy. This stage joins them as a bridge:
factor prices are derived objects in both, and the two economies
are not identified with each other.

**Results.** `factor_prices_derived`: two-factor wage/rent are
derivatives of output, positive, and exhaust output; at a
compute-augmented clearing tuple wage/rent are positive, factor
incomes plus compute payments exhaust gross output, and the
marginal product of compute equals its price.

**Built on.** Stage 1005 `FactorPrices.hasDerivAt_L`,
`hasDerivAt_K`, `euler`, `prices_pos`, `wage_strictAntiOn_L`;
Stage 1320 `clearing_identities`, composed in proof.

**Supplied vs derived.**

| Object | Status in this stage |
| --- | --- |
| Primitives `A α K L`; compute primitives and clearing tuple | Supplied |
| Wage/rent as marginal products, positivity, exhaustion | Derived in each economy |
| Identification of two-factor wage with compute-augmented wage | Not claimed; different production functions |
| Factor prices constant across quantities | False; NEGATIVE |

**NEGATIVE.** `wage_not_constant_NEGATIVE`: wage strictly falls in
labour (Stage 1005), so at `A = 1`, `α = 1/2`, `K = 1` the wage at
`L = 2` is below the wage at `L = 1`. Factor prices are functions
of the allocation, not parameters.

**Non-vacuity.** `witness_concrete`: positive wage/rent and
exhaustion at `A = 1`, `α = 1/2`, `K = L = 1`.

**Status: PROVED (COMPOSE/BRIDGE).** Factor prices are derived,
positive and exhausting in both economies on record. The bridge
does not identify the economies; a joint-tuple factor price is
the compute-augmented one.

**Not claimed.** Equality of the two wage concepts, or factor
prices in the Stage 1024 economy beyond the clearing tuple.
-/

namespace FactorPricesDerived

open EndogenousFactorPriceClearing

variable {κ J : Type*} [Fintype κ] [Fintype J] [DecidableEq J]

omit [DecidableEq J] in
/-- **Headline (COMPOSE/BRIDGE).** Derived factor prices in the
two-factor economy and at compute-augmented clearing. -/
theorem factor_prices_derived {A α K L : ℝ}
    (hα : 0 < α) (hα1 : α < 1) (hA : 0 < A) (hK : 0 < K)
    (hL : 0 < L)
    {γ : ℝ} (hαγ : α + γ < 1) (hγ : 0 < γ) (hγ1 : γ < 1)
    (q a : κ → ℝ) (cap : J → ℝ)
    (w r p C cons invG Mh : ℝ) (x : J → ℝ)
    (h : FactorPriceClearing A α γ K L q a cap w r p C cons invG
      Mh x) :
    HasDerivAt (fun y => FactorPrices.output A α K y)
        (FactorPrices.wage A α K L) L ∧
      HasDerivAt (fun y => FactorPrices.output A α y L)
        (FactorPrices.rent A α K L) K ∧
      0 < FactorPrices.wage A α K L ∧
      0 < FactorPrices.rent A α K L ∧
      FactorPrices.wage A α K L * L + FactorPrices.rent A α K L * K
        = FactorPrices.output A α K L ∧
      w * L + r * K + p * C
        = ComputeAugmentedProduction.Y A α γ K L C ∧
      ComputeAugmentedProduction.rC A α γ K L C = p ∧
      0 < w ∧ 0 < r := by
  obtain ⟨hex, -, -, hmarg, hw, hr⟩ :=
    clearing_identities A α γ K L q a cap w r p C cons invG Mh x
      hα hαγ hA hK hL hγ hγ1 h
  obtain ⟨hwage, hrent⟩ := FactorPrices.prices_pos A α K L hα hα1 hA
    hK hL
  exact ⟨FactorPrices.hasDerivAt_L A α K L hL,
    FactorPrices.hasDerivAt_K A α K L hK, hwage, hrent,
    FactorPrices.euler A α K L hK hL, hex, hmarg, hw, hr⟩

/-- **NEGATIVE.** Wage is not a parameter: it strictly falls in
labour. -/
theorem wage_not_constant_NEGATIVE :
    FactorPrices.wage 1 (1 / 2) 1 2
      < FactorPrices.wage 1 (1 / 2) 1 1 :=
  FactorPrices.wage_strictAntiOn_L 1 (1 / 2) 1 (by norm_num)
    (by norm_num) one_pos one_pos (a := (1 : ℝ)) (b := (2 : ℝ))
    (by norm_num) (by norm_num) (by norm_num)

/-- **Non-vacuity witness.** Positive prices and exhaustion at
unit primitives. -/
theorem witness_concrete :
    0 < FactorPrices.wage 1 (1 / 2) 1 1 ∧
      0 < FactorPrices.rent 1 (1 / 2) 1 1 ∧
      FactorPrices.wage 1 (1 / 2) 1 1 * 1
        + FactorPrices.rent 1 (1 / 2) 1 1 * 1
        = FactorPrices.output 1 (1 / 2) 1 1 := by
  obtain ⟨hw, hr⟩ := FactorPrices.prices_pos 1 (1 / 2) 1 1
    (by norm_num) (by norm_num) one_pos one_pos one_pos
  exact ⟨hw, hr, FactorPrices.euler 1 (1 / 2) 1 1 one_pos one_pos⟩

end FactorPricesDerived

#print axioms FactorPricesDerived.factor_prices_derived
#print axioms FactorPricesDerived.wage_not_constant_NEGATIVE
#print axioms FactorPricesDerived.witness_concrete
