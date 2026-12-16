/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import GovernanceFeedbackAndAmendment

/-!
# CollectiveDecisionAndAmendment (Stage 1580)

TEER roadmap 1517--1616, Stage 1580: `CollectiveDecisionAndAmendment`. Separate draft, not
integrated into the formal library. It composes the existing base
named under Built on; it does not redefine the state, the viability
kernel, ESC settlement, ownership rights, organs, or Gamma. Where
this layer overlaps a landed result, that result is cited as a bridge
leg (`cited_leg`), not re-derived. Landed capped decisive amendment is the bridge leg; voting rules are not redefined.

**Results.**

* `AmendmentVote`
* `amendmentMargin`
* `amendmentMargin_nonneg`
* `quota_le_of_margin_nonneg`
* `amendmentMargin_le_total_gap`
* `support_below_quota_NEGATIVE`
* `cited_leg`
* `headline`
* `witness_concrete`

The NEGATIVE and the concrete witness are among the results above;
`headline` joins the principal criterion with its companion and uses
`cited_leg`.

**Supplied:** support share, amendment quota and total share.
**Derived:** the margin by which support clears the quota, the NEGATIVE, and the witness arithmetic.

**Built on.** `GovernanceFeedbackAndAmendment`: `capped_decisive_amendment` (grep-verified in the formal base),
cited whole as `cited_leg`. Neighbouring TEER stages 1567--1591 and
drafts 1417--1516 are prose-cited only where named above and are not
imported here.

**Status: PARTIAL.** The stated-numbers scalar layer above is
complete as stated. Not yet joined: the full dynamics over the
imported state, derivation of the supplied quantities from the
canonical economy, and empirical measurement.

**Not claimed.** No claim about agenda control, cycling or preference formation. Witness numbers are stated numbers,
not measurements.
-/

namespace CollectiveDecisionAndAmendment

noncomputable section

structure AmendmentVote where
  supportShare : ℝ
  quota : ℝ
  totalShare : ℝ

def amendmentMargin (s : AmendmentVote) : ℝ :=
  s.supportShare - s.quota

theorem amendmentMargin_nonneg (s : AmendmentVote) :
    s.quota ≤ s.supportShare → 0 ≤ amendmentMargin s :=
  by intro h; unfold amendmentMargin; linarith

theorem quota_le_of_margin_nonneg (s : AmendmentVote) :
    0 ≤ amendmentMargin s → s.quota ≤ s.supportShare :=
  by intro h; unfold amendmentMargin at h; linarith

theorem amendmentMargin_le_total_gap (s : AmendmentVote) :
    s.supportShare ≤ s.totalShare → amendmentMargin s ≤ s.totalShare - s.quota :=
  by intro h; unfold amendmentMargin; linarith

/-- NEGATIVE: the boundary/failure case stated in the header, at
explicit numbers. -/
theorem support_below_quota_NEGATIVE :
    amendmentMargin ⟨4, 6, 10⟩ = -2 ∧ ¬ 0 ≤ amendmentMargin ⟨4, 6, 10⟩ :=
  by unfold amendmentMargin; norm_num

/-- Cited landed leg, whole: `GovernanceFeedbackAndAmendment.capped_decisive_amendment`, imported not
re-derived. -/
abbrev cited_leg := @GovernanceFeedbackAndAmendment.capped_decisive_amendment

theorem headline (s : AmendmentVote) :
    s.quota ≤ s.supportShare → s.supportShare ≤ s.totalShare → 0 ≤ amendmentMargin s ∧ amendmentMargin s ≤ s.totalShare - s.quota := by
  intro h1 h2; exact ⟨amendmentMargin_nonneg s h1, amendmentMargin_le_total_gap s h2⟩

theorem witness_concrete : amendmentMargin ⟨7, 6, 10⟩ = 1 ∧ 0 ≤ amendmentMargin ⟨7, 6, 10⟩ :=
  by unfold amendmentMargin; norm_num

#print axioms CollectiveDecisionAndAmendment.AmendmentVote
#print axioms CollectiveDecisionAndAmendment.amendmentMargin
#print axioms CollectiveDecisionAndAmendment.amendmentMargin_nonneg
#print axioms CollectiveDecisionAndAmendment.quota_le_of_margin_nonneg
#print axioms CollectiveDecisionAndAmendment.amendmentMargin_le_total_gap
#print axioms CollectiveDecisionAndAmendment.support_below_quota_NEGATIVE
#print axioms CollectiveDecisionAndAmendment.cited_leg
#print axioms CollectiveDecisionAndAmendment.headline
#print axioms CollectiveDecisionAndAmendment.witness_concrete

end

end CollectiveDecisionAndAmendment
