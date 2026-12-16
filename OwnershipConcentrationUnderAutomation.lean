/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import AutomationOwnership
import CaptureConcentration

/-!
# Ownership concentration under automation (Stage 1433)

Roadmap 1417--1466, Milestone 24 (1432--1436), Stage 1433:
characterise concentration under unequal initial ownership and
returns. Two households hold shares `x` and `1 - x`; concentration is
the Herfindahl index `x^2 + (1 - x)^2`.

**Results.**

* `herfindahl_eq`: the index equals `1 - 2 * x * (1 - x)`.
* `herfindahl_bounds`: on `[0, 1]` the index lies in `[1/2, 1]`,
  minimised at equality and maximised at monopoly ownership.
* `dividend_gap`: the dividend gap between the households is
  `(2 * x - 1) * profit`.
* `monopoly_persists_NEGATIVE` (NEGATIVE): starting from share `1`
  with pro-rata issuance, the owner keeps share `1` and the other
  household keeps `0` at every date, however fast autonomous capital
  grows; automation alone does not deconcentrate.
* `witness_concrete`: share `3/4` gives index `5/8` and, at profit
  `80`, dividends `60` against `20`.

**Supplied:** initial share, profit, growth rate.
**Derived:** index formula and bounds, dividend gap, the NEGATIVE and
the witness arithmetic.

**Built on.** `AutomationOwnership.pro_rata_preserves` (Stage 251),
cited as proved there. Stage 1432 is the prose predecessor.

**Status: PARTIAL.** Two-household concentration arithmetic is proved
as stated. Not yet joined: many households, unequal returns compounding
shares, market power from concentration, political feedback.

**Not claimed.** No claim about concentration in any real economy or
that returns are equal across holders.
**Reuse wiring (overlap audit).** Token cited-leg conjunctions are
removed. `headline_bridge` below wires this stage to the existing
`CaptureConcentration.herfindahl_ge`, used as its proof; that theorem's
hypotheses are supplied, not re-derived here. Local content above
is kept as the stage's own layer; status remains as stated above.
-/

namespace OwnershipConcentrationUnderAutomation

noncomputable section

/-- Herfindahl concentration of a two-household distribution. -/
def herfindahl (x : ℝ) : ℝ := x ^ 2 + (1 - x) ^ 2

theorem herfindahl_eq (x : ℝ) :
    herfindahl x = 1 - 2 * x * (1 - x) := by
  unfold herfindahl
  ring

theorem herfindahl_bounds (x : ℝ) (h0 : 0 ≤ x) (h1 : x ≤ 1) :
    1 / 2 ≤ herfindahl x ∧ herfindahl x ≤ 1 := by
  constructor
  · unfold herfindahl
    nlinarith [sq_nonneg (x - 1 / 2)]
  · rw [herfindahl_eq]
    nlinarith [mul_nonneg h0 (sub_nonneg.mpr h1)]

theorem dividend_gap (x profit : ℝ) :
    x * profit - (1 - x) * profit = (2 * x - 1) * profit := by
  ring

/-- NEGATIVE: monopoly ownership under pro-rata issuance is permanent. -/
theorem monopoly_persists_NEGATIVE (growth target : ℝ)
    (hg : 1 + growth ≠ 0) (t : ℕ) :
    AutomationOwnership.shareAt growth 0 target 1 t = 1 ∧
    AutomationOwnership.shareAt growth 0 target 0 t = 0 :=
  ⟨AutomationOwnership.pro_rata_preserves growth target 1 hg t,
   AutomationOwnership.pro_rata_preserves growth target 0 hg t⟩

theorem witness_concrete :
    herfindahl (3 / 4) = 5 / 8 ∧ (3 / 4 : ℝ) * 80 = 60 ∧
    (1 - 3 / 4 : ℝ) * 80 = 20 := by
  refine ⟨by norm_num [herfindahl], by norm_num, by norm_num⟩

end


/-- Headline bridge (overlap audit reuse wiring): this stage's headline
is wired to the existing `CaptureConcentration.herfindahl_ge`, used here as the proof;
its hypotheses are supplied, not re-derived in this draft. -/
theorem headline_bridge :
    ∀ {ι : Type*} [inst : Fintype ι] [Nonempty ι] {s : ι → ℝ},
  ∑ i, s i = 1 → 1 / ↑(Fintype.card ι) ≤ CaptureConcentration.herf s :=
  @CaptureConcentration.herfindahl_ge
#print axioms OwnershipConcentrationUnderAutomation.headline_bridge

/-- The local two-household index is the existing concentration index
`CaptureConcentration.herf` at the two-household share vector. -/
theorem herfindahl_eq_herf (x : ℝ) :
    herfindahl x = CaptureConcentration.herf ![x, 1 - x] := by
  simp [herfindahl, CaptureConcentration.herf, Fin.sum_univ_two]
  ring
#print axioms OwnershipConcentrationUnderAutomation.herfindahl_eq_herf

end OwnershipConcentrationUnderAutomation

#print axioms OwnershipConcentrationUnderAutomation.herfindahl_eq
#print axioms OwnershipConcentrationUnderAutomation.herfindahl_bounds
#print axioms OwnershipConcentrationUnderAutomation.dividend_gap
#print axioms OwnershipConcentrationUnderAutomation.monopoly_persists_NEGATIVE
#print axioms OwnershipConcentrationUnderAutomation.witness_concrete
