/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Shehzad Ahmed
-/
import GeneralProductionTechnology

/-!
# General production (Stage 1740)

Separate draft in `drafts-1667-closure/`; not integrated into the
formal library and not published. Base is v2.33 through Stage 1666
plus the 1667--1738 closure/scope drafts (not imported). This file
composes named published base theorems in-proof; it redefines no
base object and imports no separate draft.

**Headline.** For an arbitrary base `Technology` (concave,
homogeneous of degree `T.degree`, monotone, nonnegative), factor
payments at marginal products `m` exhaust output up to exactly the
degree residual: `general_production_exhaustion_PARTIAL` composes
`GeneralProductionTechnology.euler_residual_and_exhaustion` with
`degree_le_one_of_pos_output` to derive that the residual
`(1 - degree) * output` is nonnegative whenever some bundle produces
positive output, payments equal output iff degree is `1` at positive
output (the iff is derived here from the residual identity), and
payments fall short under decreasing returns. Cobb-Douglas and
compute-augmented CRS are the degree-`1` special case, not the
general claim.

**Kill criterion applied.** The marginal-product vector `m` and the
ray-derivative identity `hray` are supplied: deriving `m` as
supergradients of an arbitrary concave technology at an arbitrary
bundle (and identifying them with equilibrium factor prices in the
joint tuple) would need a new supplied selection/identification.
Per the kill criterion this stage stops at PARTIAL.

**Supplied vs derived.**

| Object | Status in this stage |
| --- | --- |
| Technology `T`, marginal products `m`, bundle `x ≥ 0`, ray-derivative identity | Supplied |
| Residual identity, exhaustion at degree `1`, shortfall under DRS | Derived (`euler_residual_and_exhaustion`) |
| `degree ≤ 1` from positive output; residual `≥ 0`; exhaustion iff degree `1` | Derived here (`degree_le_one_of_pos_output` + residual) |
| `m` derived from `T`; `m` = tuple factor prices; essentiality | Not claimed; PARTIAL residual |

**NEGATIVE.** `factor_shares_not_pinned_NEGATIVE` (base): two CRS
technologies with the same output `3` at `(1,1)` carry different
marginal shares `(2,1)` vs `(1,2)` — generality of production does
not pin factor shares. Increasing returns are also excluded by the
axioms (`increasing_returns_NEGATIVE`, base).

**Non-vacuity.** `witness_concrete`: base sqrt technology, output
`5` at `(4,9)`, degree `1 / 2`, payments `5 / 2`, residual `5 / 2`.

**Status: PARTIAL (BRIDGE). Exhaustion/residual for general
technology at supplied marginal products; deriving `m` and its
identification with tuple prices remains open.**
-/

namespace GeneralProduction

open GeneralProductionTechnology

/-- **Headline (BRIDGE, PARTIAL).** General-technology Euler
residual, nonnegative under the axioms, with exhaustion iff
constant returns at positive output. -/
theorem general_production_exhaustion_PARTIAL {I : Type*} [Fintype I]
    (T : Technology I) (m : I → ℝ) (x : I → ℝ)
    (hx : ∀ i : I, 0 ≤ x i)
    (hray : HasDerivAt (fun c : ℝ => T.output (fun i : I => c * x i))
      (∑ i : I, m i * x i) 1)
    (hpos : ∃ y : I → ℝ, (∀ i : I, 0 ≤ y i) ∧ 0 < T.output y)
    (hxpos : 0 < T.output x) :
    (T.output x - (∑ i : I, m i * x i)
        = (1 - T.degree) * T.output x) ∧
      0 ≤ (1 - T.degree) * T.output x ∧
      ((∑ i : I, m i * x i) = T.output x ↔ T.degree = 1) ∧
      (T.degree < 1 → (∑ i : I, m i * x i) < T.output x) := by
  obtain ⟨hres, -, hshort⟩ :=
    euler_residual_and_exhaustion T m x hx hray
  have hdeg : T.degree ≤ 1 := degree_le_one_of_pos_output T hpos
  refine ⟨hres, mul_nonneg (by linarith) hxpos.le, ⟨fun h => ?_,
    fun h => ?_⟩, fun h => hshort h hxpos⟩
  · have : (1 - T.degree) * T.output x = 0 := by linarith [hres]
    rcases mul_eq_zero.mp this with h1 | h1
    · linarith
    · exact absurd h1 hxpos.ne'
  · have : (1 - T.degree) * T.output x = 0 := by rw [h]; ring
    linarith [hres]

/-- **NEGATIVE.** Factor shares are not pinned by general production
axioms (base exhibit, transported): same CRS output, different
marginal shares. -/
theorem factor_shares_not_pinned_NEGATIVE :
    (weightedLinear 2 1 (by norm_num) (by norm_num)).output
        (fun _ : Fin 2 => (1 : ℝ)) = 3 ∧
      (weightedLinear 1 2 (by norm_num) (by norm_num)).output
        (fun _ : Fin 2 => (1 : ℝ)) = 3 ∧
      (weightedLinear 2 1 (by norm_num) (by norm_num)).degree = 1 ∧
      (weightedLinear 1 2 (by norm_num) (by norm_num)).degree = 1 :=
  ⟨GeneralProductionTechnology.factor_shares_not_pinned_NEGATIVE.2.2.1,
    GeneralProductionTechnology.factor_shares_not_pinned_NEGATIVE.2.2.2.1,
    GeneralProductionTechnology.factor_shares_not_pinned_NEGATIVE.1,
    GeneralProductionTechnology.factor_shares_not_pinned_NEGATIVE.2.1⟩

/-- **Non-vacuity witness.** Sqrt technology: output `5`, degree
`1 / 2`, payments and residual both `5 / 2` (base `witness_sqrt`). -/
theorem witness_concrete :
    sqrtTechnology.output witnessInput = 5 ∧
      sqrtTechnology.degree = 1 / 2 ∧
      (∑ i : Fin 2, witnessMarginal i * witnessInput i) = 5 / 2 ∧
      sqrtTechnology.output witnessInput
        - (∑ i : Fin 2, witnessMarginal i * witnessInput i) = 5 / 2 :=
  ⟨witness_sqrt.2.2.1, witness_sqrt.2.2.2.1, witness_sqrt.2.2.2.2.2.1,
    witness_sqrt.2.2.2.2.2.2.1⟩

end GeneralProduction

#print axioms GeneralProduction.general_production_exhaustion_PARTIAL
#print axioms GeneralProduction.factor_shares_not_pinned_NEGATIVE
#print axioms GeneralProduction.witness_concrete
