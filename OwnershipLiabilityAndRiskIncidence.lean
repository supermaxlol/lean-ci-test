/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import LimitedLiability

/-!
# Ownership liability and risk incidence (Stage 1541)

TEER roadmap 1517--1616, Stage 1541: `OwnershipLiabilityAndRiskIncidence`. Separate draft, not
integrated into the formal library. Overlap class and exact reuse are in
`OVERLAP_AUDIT_1517_1616.md`. This file proves only the stated scalar
layer; it does not redefine the canonical state, the viability kernel,
ESC settlement, organs, or Gamma.

**Results.**

* `LiabilityLedger` and `liabilityTotal` / `liabilitySlack`
* `total_eq`, `slack_pos_iff`, `slack_nonneg_of_due_le_total`
* `positive_total_negative_slack_NEGATIVE` (NEGATIVE)
* `cited_leg`, `headline` (headline proof uses `cited_leg`), `witness_concrete`

**Supplied:** loss shares and covers.
**Derived:** liability total, slack over loss due, NEGATIVE.

**Built on.** `LimitedLiability.split`, instantiated as `cited_leg` and used in `headline`.

**Status: PARTIAL.** Scalar layer complete as stated; joining to the full
TEER state dynamics, measured quantities, and neighbouring stages
(prose-cited only, not imported) is not done.

**Not claimed.** no claim liability caps are enforceable as stated. Witness numbers are stated numbers, not measurements.
-/

namespace OwnershipLiabilityAndRiskIncidence

noncomputable section

structure LiabilityLedger where
  /-- owner loss share. -/
  ownerLossShare : ℝ
  /-- creditor loss share. -/
  creditorLossShare : ℝ
  /-- guarantee cover. -/
  guaranteeCover : ℝ
  /-- insurance cover. -/
  insuranceCover : ℝ
  /-- reserve cover. -/
  reserveCover : ℝ
  /-- loss due. -/
  lossDue : ℝ

/-- Aggregate of the first five supplied quantities. -/
def liabilityTotal (a : LiabilityLedger) : ℝ :=
  a.ownerLossShare + a.creditorLossShare + a.guaranteeCover + a.insuranceCover + a.reserveCover

/-- Aggregate minus the final due quantity. -/
def liabilitySlack (a : LiabilityLedger) : ℝ :=
  liabilityTotal a - a.lossDue

theorem total_eq (a : LiabilityLedger) :
    liabilityTotal a = a.ownerLossShare + a.creditorLossShare + a.guaranteeCover + a.insuranceCover + a.reserveCover := rfl

theorem slack_pos_iff (a : LiabilityLedger) :
    0 < liabilitySlack a ↔ a.lossDue < liabilityTotal a := by
  unfold liabilitySlack
  constructor <;> intro h <;> linarith

theorem slack_nonneg_of_due_le_total (a : LiabilityLedger)
    (h : a.lossDue ≤ liabilityTotal a) : 0 ≤ liabilitySlack a := by
  unfold liabilitySlack; linarith

/-- NEGATIVE: positive aggregate does not give positive slack. -/
theorem positive_total_negative_slack_NEGATIVE :
    0 < liabilityTotal ⟨10, 10, 10, 10, 10, 60⟩ ∧ liabilitySlack ⟨10, 10, 10, 10, 10, 60⟩ < 0 := by
  simp only [liabilityTotal, liabilitySlack]; norm_num

/-- Cited existing leg, instantiated; used in `headline`. -/
theorem cited_leg :
    max (3 - 5 : ℝ) 0 + min 3 5 = 3 :=
  LimitedLiability.split (by norm_num)

theorem headline (a : LiabilityLedger) (h : a.lossDue < liabilityTotal a) :
    0 < liabilitySlack a ∧ max (3 - 5 : ℝ) 0 + min 3 5 = 3 :=
  ⟨(slack_pos_iff a).2 h, cited_leg⟩

theorem witness_concrete :
    0 < liabilitySlack ⟨10, 10, 10, 10, 10, 40⟩ ∧ 0 ≤ liabilitySlack ⟨10, 10, 10, 10, 10, 40⟩ := by
  simp only [liabilityTotal, liabilitySlack]; norm_num

end

end OwnershipLiabilityAndRiskIncidence

#print axioms OwnershipLiabilityAndRiskIncidence.LiabilityLedger
#print axioms OwnershipLiabilityAndRiskIncidence.liabilityTotal
#print axioms OwnershipLiabilityAndRiskIncidence.liabilitySlack
#print axioms OwnershipLiabilityAndRiskIncidence.total_eq
#print axioms OwnershipLiabilityAndRiskIncidence.slack_pos_iff
#print axioms OwnershipLiabilityAndRiskIncidence.slack_nonneg_of_due_le_total
#print axioms OwnershipLiabilityAndRiskIncidence.positive_total_negative_slack_NEGATIVE
#print axioms OwnershipLiabilityAndRiskIncidence.cited_leg
#print axioms OwnershipLiabilityAndRiskIncidence.headline
#print axioms OwnershipLiabilityAndRiskIncidence.witness_concrete
