/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Shehzad Ahmed
-/
import CaptureConcentration

/-!
# Claim conversion and power at joint equilibrium (Stage 1658)

Roadmap Joint Endogenous Equilibrium 1617--1666, Milestone 45,
Stage 1658: `ClaimConversionPowerJoint`. Separate draft; not
integrated into the formal library and not published. Classified
BRIDGE by the overlap audit: the P9 reading -- productive,
institutional and constitutional power are separate levels, and
control over assets is not control over the system -- is transported
to the joint equilibrium tuple as a reading over concentration
measures. Draft 1486 `ClaimConversionPower.headline` is a scalar
interface over three supplied power levels (name and question only,
not a proved leg, and not imported here); draft 1582 is likewise a
name only. The proved base composed here is Stage 1083
`CaptureConcentration`: the Herfindahl index
`CaptureConcentration.herf` and its bounds. No power level, state or
equilibrium type is redefined, and no conversion mechanism is
invented: the three levels are read off three supplied distributions
at the tuple -- productive ownership shares, institutional decision
weights, constitutional amendment weights -- and the conversion gaps
are their Herfindahl differences, stated as arithmetic, not as a
proved conversion law.

**Headline.** `claim_conversion_power_at_equilibrium` composes,
inside its proof, `CaptureConcentration.herfindahl_ge`,
`CaptureConcentration.herfindahl_le_one` and
`CaptureConcentration.majority_floor` (Stage 1083) at each of the
three supplied simplex distributions: every level's concentration
lies between the equal-shares floor `1 / card` and one, a majority
holder at any level forces that level's index above `1 / 4`, and the
two conversion gaps sum to the total productive-to-constitutional
gap. The levels are bounded by the same concentration arithmetic;
nothing in the statement identifies one level with another.

**Supplied vs derived.**

| Object | Status in this stage |
| --- | --- |
| Productive ownership shares `x`, institutional weights `w`, constitutional weights `v` at the equilibrium tuple | Supplied distributions; deriving them from the Stage 1656 tuple is not proved here |
| Nonnegativity and unit sum of each of `x`, `w`, `v` | Supplied hypotheses |
| Herfindahl index of each level, `herf x`, `herf w`, `herf v` | Derived reading (Stage 1083 `CaptureConcentration.herf`) |
| Equal-shares floor and unit cap at each level | Derived (Stage 1083 `herfindahl_ge`, `herfindahl_le_one` in the headline proof) |
| Majority floor `1 / 4 < herf` at any level with a majority holder | Derived (Stage 1083 `majority_floor` in the headline proof) |
| Conversion gaps `herf w - herf x`, `herf v - herf w` and their sum | Derived arithmetic; no conversion law, rate or mechanism is claimed |
| Derivation of `x`, `w`, `v` from equilibrium shares, voting rule and amendment quota; claim conversion as a dynamic process; capture from a high index (Stage 1083 itself does not claim this); P9 levels measured in a real economy | Not claimed; Stages 1656, 1659 |

**NEGATIVE.** `productive_majority_not_institutional_NEGATIVE`: a
productive majority holder (`3 / 4` of shares, index `5 / 8`) coexists
with equal institutional weights (index `1 / 2`, no majority holder)
and a negative productive-to-institutional conversion gap `-1 / 8`.
Concentration of productive claims does not convert, by itself, into
institutional control; the levels must be read separately, which is
the P9 boundary at the equilibrium tuple.

**Non-vacuity.** `witness_concrete` evaluates the three levels at
explicit distributions: productive `![3 / 4, 1 / 4]` (index `5 / 8`),
institutional `![1 / 2, 1 / 2]` (index `1 / 2`), constitutional
`![1, 0]` (index `1`), with conversion gaps `-1 / 8` and `1 / 2`
summing to `3 / 8`. The headline hypotheses are inhabited and the
gaps take both signs on concrete numbers.

**Status: PARTIAL (BRIDGE).** The concentration reading of the three
P9 levels and the gap arithmetic are proved as stated from the named
Stage 1083 theorems. This is not a derivation of the three
distributions from the joint equilibrium, not a conversion dynamics,
and not a capture theorem: the supplied distributions and the
arithmetic status of the gaps are exactly as tabled above.
-/

namespace ClaimConversionPowerJoint

/-- **Headline (BRIDGE).** At supplied productive, institutional and
constitutional distributions on the simplex, each P9 level's
Herfindahl concentration lies between the equal-shares floor and
one, a majority holder at a level forces its index above `1 / 4`,
and the two conversion gaps sum to the total gap. -/
theorem claim_conversion_power_at_equilibrium {ι : Type*}
    [Fintype ι] [Nonempty ι] (x w v : ι → ℝ)
    (hx0 : ∀ i, 0 ≤ x i) (hx1 : ∑ i, x i = 1)
    (hw0 : ∀ i, 0 ≤ w i) (hw1 : ∑ i, w i = 1)
    (hv0 : ∀ i, 0 ≤ v i) (hv1 : ∑ i, v i = 1) :
    (1 / (Fintype.card ι : ℝ) ≤ CaptureConcentration.herf x ∧
      CaptureConcentration.herf x ≤ 1) ∧
    (1 / (Fintype.card ι : ℝ) ≤ CaptureConcentration.herf w ∧
      CaptureConcentration.herf w ≤ 1) ∧
    (1 / (Fintype.card ι : ℝ) ≤ CaptureConcentration.herf v ∧
      CaptureConcentration.herf v ≤ 1) ∧
    (∀ k, 1 / 2 < x k → 1 / 4 < CaptureConcentration.herf x) ∧
    (∀ k, 1 / 2 < w k → 1 / 4 < CaptureConcentration.herf w) ∧
    (∀ k, 1 / 2 < v k → 1 / 4 < CaptureConcentration.herf v) ∧
    (CaptureConcentration.herf w - CaptureConcentration.herf x)
      + (CaptureConcentration.herf v - CaptureConcentration.herf w)
      = CaptureConcentration.herf v - CaptureConcentration.herf x := by
  refine ⟨⟨CaptureConcentration.herfindahl_ge hx1,
      CaptureConcentration.herfindahl_le_one hx0 hx1⟩,
    ⟨CaptureConcentration.herfindahl_ge hw1,
      CaptureConcentration.herfindahl_le_one hw0 hw1⟩,
    ⟨CaptureConcentration.herfindahl_ge hv1,
      CaptureConcentration.herfindahl_le_one hv0 hv1⟩,
    fun k hk => CaptureConcentration.majority_floor hk,
    fun k hk => CaptureConcentration.majority_floor hk,
    fun k hk => CaptureConcentration.majority_floor hk, ?_⟩
  ring

/-- **NEGATIVE.** A productive majority does not convert into
institutional majority: shares `![3 / 4, 1 / 4]` against equal
institutional weights `![1 / 2, 1 / 2]` give a negative conversion
gap and no institutional majority holder. -/
theorem productive_majority_not_institutional_NEGATIVE :
    CaptureConcentration.herf ![3 / 4, 1 / 4] = 5 / 8 ∧
    CaptureConcentration.herf ![1 / 2, 1 / 2] = 1 / 2 ∧
    CaptureConcentration.herf ![1 / 2, 1 / 2]
      - CaptureConcentration.herf ![3 / 4, 1 / 4] = -1 / 8 ∧
    CaptureConcentration.herf ![1 / 2, 1 / 2]
      - CaptureConcentration.herf ![3 / 4, 1 / 4] < 0 ∧
    ¬ (1 / 2 : ℝ) < ![1 / 2, 1 / 2] 0 := by
  norm_num [CaptureConcentration.herf, Fin.sum_univ_two,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]

/-- **Non-vacuity witness.** The three P9 levels at explicit
distributions, with conversion gaps of both signs summing to the
total gap. -/
theorem witness_concrete :
    CaptureConcentration.herf ![3 / 4, 1 / 4] = 5 / 8 ∧
    CaptureConcentration.herf ![1 / 2, 1 / 2] = 1 / 2 ∧
    CaptureConcentration.herf ![1, 0] = 1 ∧
    (CaptureConcentration.herf ![1 / 2, 1 / 2]
        - CaptureConcentration.herf ![3 / 4, 1 / 4])
      + (CaptureConcentration.herf ![1, 0]
        - CaptureConcentration.herf ![1 / 2, 1 / 2]) = 3 / 8 := by
  norm_num [CaptureConcentration.herf, Fin.sum_univ_two,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]

end ClaimConversionPowerJoint

#print axioms ClaimConversionPowerJoint.claim_conversion_power_at_equilibrium
#print axioms ClaimConversionPowerJoint.productive_majority_not_institutional_NEGATIVE
#print axioms ClaimConversionPowerJoint.witness_concrete
