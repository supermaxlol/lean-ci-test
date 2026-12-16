/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import ControlRights

/-!
# Ownership rights bundle (Stage 1538)

TEER roadmap 1517--1616, Stage 1538: `OwnershipRightsBundle`. Separate draft, not
integrated into the formal library. Overlap class and exact reuse are in
`OVERLAP_AUDIT_1517_1616.md`. This file proves only the stated scalar
layer; it does not redefine the canonical state, the viability kernel,
ESC settlement, organs, or Gamma.

**Results.**

* `BundleLedger` and `bundleTotal` / `bundleSlack`
* `total_eq`, `slack_pos_iff`, `slack_nonneg_of_due_le_total`
* `positive_total_negative_slack_NEGATIVE` (NEGATIVE)
* `cited_leg`, `headline` (headline proof uses `cited_leg`), `witness_concrete`

**Supplied:** rights shares in the bundle.
**Derived:** bundle total, slack over liability share, NEGATIVE.

**Built on.** `ControlRights.outside_loss`, instantiated as `cited_leg` and used in `headline`.

**Status: PARTIAL.** Scalar layer complete as stated; joining to the full
TEER state dynamics, measured quantities, and neighbouring stages
(prose-cited only, not imported) is not done.

**Not claimed.** no claim bundle shares must sum to one legally. Witness numbers are stated numbers, not measurements.
-/

namespace OwnershipRightsBundle

noncomputable section

structure BundleLedger where
  /-- use share. -/
  useShare : ℝ
  /-- control share. -/
  controlShare : ℝ
  /-- income share. -/
  incomeShare : ℝ
  /-- transfer share. -/
  transferShare : ℝ
  /-- residual share. -/
  residualShare : ℝ
  /-- liability share. -/
  liabilityShare : ℝ

/-- Aggregate of the first five supplied quantities. -/
def bundleTotal (a : BundleLedger) : ℝ :=
  a.useShare + a.controlShare + a.incomeShare + a.transferShare + a.residualShare

/-- Aggregate minus the final due quantity. -/
def bundleSlack (a : BundleLedger) : ℝ :=
  bundleTotal a - a.liabilityShare

theorem total_eq (a : BundleLedger) :
    bundleTotal a = a.useShare + a.controlShare + a.incomeShare + a.transferShare + a.residualShare := rfl

theorem slack_pos_iff (a : BundleLedger) :
    0 < bundleSlack a ↔ a.liabilityShare < bundleTotal a := by
  unfold bundleSlack
  constructor <;> intro h <;> linarith

theorem slack_nonneg_of_due_le_total (a : BundleLedger)
    (h : a.liabilityShare ≤ bundleTotal a) : 0 ≤ bundleSlack a := by
  unfold bundleSlack; linarith

/-- NEGATIVE: positive aggregate does not give positive slack. -/
theorem positive_total_negative_slack_NEGATIVE :
    0 < bundleTotal ⟨10, 10, 10, 10, 10, 60⟩ ∧ bundleSlack ⟨10, 10, 10, 10, 10, 60⟩ < 0 := by
  simp only [bundleTotal, bundleSlack]; norm_num

/-- Cited existing leg, instantiated; used in `headline`. -/
theorem cited_leg :
    (1 - 1 / 2 : ℝ) * (10 + -2) - (1 - 1 / 2) * 10 = -((1 - 1 / 2) * (- -2)) :=
  ControlRights.outside_loss

theorem headline (a : BundleLedger) (h : a.liabilityShare < bundleTotal a) :
    0 < bundleSlack a ∧ (1 - 1 / 2 : ℝ) * (10 + -2) - (1 - 1 / 2) * 10 = -((1 - 1 / 2) * (- -2)) :=
  ⟨(slack_pos_iff a).2 h, cited_leg⟩

theorem witness_concrete :
    0 < bundleSlack ⟨10, 10, 10, 10, 10, 40⟩ ∧ 0 ≤ bundleSlack ⟨10, 10, 10, 10, 10, 40⟩ := by
  simp only [bundleTotal, bundleSlack]; norm_num

end

end OwnershipRightsBundle

#print axioms OwnershipRightsBundle.BundleLedger
#print axioms OwnershipRightsBundle.bundleTotal
#print axioms OwnershipRightsBundle.bundleSlack
#print axioms OwnershipRightsBundle.total_eq
#print axioms OwnershipRightsBundle.slack_pos_iff
#print axioms OwnershipRightsBundle.slack_nonneg_of_due_le_total
#print axioms OwnershipRightsBundle.positive_total_negative_slack_NEGATIVE
#print axioms OwnershipRightsBundle.cited_leg
#print axioms OwnershipRightsBundle.headline
#print axioms OwnershipRightsBundle.witness_concrete
