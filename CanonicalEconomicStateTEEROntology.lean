/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import CanonicalEconomicState

/-!
# Canonical economic state, TEER reading (bridge) (Stage 1519)

TEER roadmap 1517--1616, Stage 1519: `CanonicalEconomicStateTEEROntology`. Separate draft, not
integrated into the formal library. Overlap class and exact reuse are in
`OVERLAP_AUDIT_1517_1616.md`. This file proves only the stated scalar
layer; it does not redefine the canonical state, the viability kernel,
ESC settlement, organs, or Gamma.

**Results.**

* `StateReadOff` and `readOffTotal` / `readOffSlack`
* `total_eq`, `slack_pos_iff`, `slack_nonneg_of_due_le_total`
* `positive_total_negative_slack_NEGATIVE` (NEGATIVE)
* `cited_leg`, `headline` (headline proof uses `cited_leg`), `witness_concrete`

**Supplied:** read-off values from the imported canonical state.
**Derived:** read-off total and slack only; the state itself is imported.

**Built on.** `CanonicalEconomicState.witness_coherent_and_values` (Stage 1317); bridge only, state not redefined, instantiated as `cited_leg` and used in `headline`.

**Status: PARTIAL.** Scalar layer complete as stated; joining to the full
TEER state dynamics, measured quantities, and neighbouring stages
(prose-cited only, not imported) is not done.

**Not claimed.** no claim the read-off determines the state; projections are not injective in the base. Witness numbers are stated numbers, not measurements.
-/

namespace CanonicalEconomicStateTEEROntology

noncomputable section

structure StateReadOff where
  /-- capital read off the imported state. -/
  capitalRead : ℝ
  /-- technology index read off. -/
  technologyRead : ℝ
  /-- ownership share read off. -/
  ownershipRead : ℝ
  /-- claims read off. -/
  claimsRead : ℝ
  /-- rule index read off. -/
  rulesRead : ℝ
  /-- reserve read off. -/
  reserveRead : ℝ

/-- Aggregate of the first five supplied quantities. -/
def readOffTotal (a : StateReadOff) : ℝ :=
  a.capitalRead + a.technologyRead + a.ownershipRead + a.claimsRead + a.rulesRead

/-- Aggregate minus the final due quantity. -/
def readOffSlack (a : StateReadOff) : ℝ :=
  readOffTotal a - a.reserveRead

theorem total_eq (a : StateReadOff) :
    readOffTotal a = a.capitalRead + a.technologyRead + a.ownershipRead + a.claimsRead + a.rulesRead := rfl

theorem slack_pos_iff (a : StateReadOff) :
    0 < readOffSlack a ↔ a.reserveRead < readOffTotal a := by
  unfold readOffSlack
  constructor <;> intro h <;> linarith

theorem slack_nonneg_of_due_le_total (a : StateReadOff)
    (h : a.reserveRead ≤ readOffTotal a) : 0 ≤ readOffSlack a := by
  unfold readOffSlack; linarith

/-- NEGATIVE: positive aggregate does not give positive slack. -/
theorem positive_total_negative_slack_NEGATIVE :
    0 < readOffTotal ⟨10, 10, 10, 10, 10, 60⟩ ∧ readOffSlack ⟨10, 10, 10, 10, 10, 60⟩ < 0 := by
  simp only [readOffTotal, readOffSlack]; norm_num

/-- Cited existing leg, instantiated; used in `headline`. -/
theorem cited_leg :
    CanonicalEconomicState.Coherent CanonicalEconomicState.witnessState ∧
      CanonicalEconomicState.capital CanonicalEconomicState.witnessState = 2 :=
  ⟨CanonicalEconomicState.witness_coherent_and_values.1, CanonicalEconomicState.witness_coherent_and_values.2.1⟩

theorem headline (a : StateReadOff) (h : a.reserveRead < readOffTotal a) :
    0 < readOffSlack a ∧ CanonicalEconomicState.Coherent CanonicalEconomicState.witnessState ∧
      CanonicalEconomicState.capital CanonicalEconomicState.witnessState = 2 :=
  ⟨(slack_pos_iff a).2 h, cited_leg⟩

theorem witness_concrete :
    0 < readOffSlack ⟨2, 3, 1 / 2, 4, 1, 2⟩ ∧ 0 ≤ readOffSlack ⟨2, 3, 1 / 2, 4, 1, 2⟩ := by
  simp only [readOffTotal, readOffSlack]; norm_num

end

end CanonicalEconomicStateTEEROntology

#print axioms CanonicalEconomicStateTEEROntology.StateReadOff
#print axioms CanonicalEconomicStateTEEROntology.readOffTotal
#print axioms CanonicalEconomicStateTEEROntology.readOffSlack
#print axioms CanonicalEconomicStateTEEROntology.total_eq
#print axioms CanonicalEconomicStateTEEROntology.slack_pos_iff
#print axioms CanonicalEconomicStateTEEROntology.slack_nonneg_of_due_le_total
#print axioms CanonicalEconomicStateTEEROntology.positive_total_negative_slack_NEGATIVE
#print axioms CanonicalEconomicStateTEEROntology.cited_leg
#print axioms CanonicalEconomicStateTEEROntology.headline
#print axioms CanonicalEconomicStateTEEROntology.witness_concrete
