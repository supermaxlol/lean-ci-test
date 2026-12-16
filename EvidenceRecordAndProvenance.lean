/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import EventHistory

/-!
# Evidence record and provenance (Stage 1548)

TEER roadmap 1517--1616, Milestone 34 (1547--1556), events, recognition and contractual claims, Stage 1548: `EvidenceRecordAndProvenance`.
Separate draft in `workspace/drafts-1517-1616/`; not integrated into the
formal library, and neighbouring draft stages are prose-cited only, not
imported. Roadmap requirement: Represent evidence, provenance, timestamps, measurements and attestations.

Overlap: landed `EventHistory`, `EvidenceAdmission` and `EvidenceInterface` already represent provenance and admission; this file is a bridge/interface layer joining an evidence-margin threshold to the landed provenance result.

**Results.**

* `evidenceMargin`
* `accepted_iff`
* `margin_mono`
* `below_threshold_NEGATIVE`
* `cited_leg`
* `headline`
* `witness_concrete`

The NEGATIVE and the concrete witness are among the results above;
`headline` joins the principal result of this layer with `cited_leg`,
the landed result cited whole and not re-derived.

**Supplied:** the count of supporting records, the acceptance threshold, and the provenance assignment in the cited leg.
**Derived:** the evidence margin, the acceptance threshold form, and the NEGATIVE.

**Built on.** `EventHistory`: `EventHistory.provenance_nonempty`, cited whole through
`cited_leg` and composed in `headline`.

**Status: PARTIAL.** The stated layer above is complete as stated. Not
yet joined: the full canonical TEER state and transition, derivation of
the supplied quantities from earlier TEER stages, empirical measurement,
and integration with neighbouring stages.

**Not claimed.** No claim that records are truthful, timestamps are trustworthy, or provenance implies correctness. Witness numbers are stated numbers, not measurements.
-/

namespace EvidenceRecordAndProvenance

noncomputable section

def evidenceMargin (support threshold : ℝ) : ℝ := support - threshold

theorem accepted_iff (support threshold : ℝ) :
    0 ≤ evidenceMargin support threshold ↔ threshold ≤ support := by
  unfold evidenceMargin
  constructor <;> intro h <;> linarith

theorem margin_mono (s₁ s₂ threshold : ℝ) (h : s₁ ≤ s₂) :
    evidenceMargin s₁ threshold ≤ evidenceMargin s₂ threshold := by
  unfold evidenceMargin; linarith

/-- NEGATIVE: positive supporting evidence below threshold still leaves
a negative margin; some evidence is not enough evidence. -/
theorem below_threshold_NEGATIVE :
    evidenceMargin 2 3 = -1 ∧ evidenceMargin 2 3 < 0 ∧ (0 : ℝ) < 2 := by
  unfold evidenceMargin; norm_num

/-- Cited landed leg: a recorded event with required provenance has at
least one provenance witness (`EventHistory.provenance_nonempty`). -/
theorem cited_leg {K A : Type*} (prov : EscPrimitives.Event K → Finset A)
    {h : List (EscPrimitives.Event K)}
    (hreq : ∀ e ∈ h, (prov e).Nonempty) {e : EscPrimitives.Event K}
    (he : e ∈ h) : ∃ a, a ∈ prov e :=
  EventHistory.provenance_nonempty prov hreq he

theorem headline {K A : Type*} (prov : EscPrimitives.Event K → Finset A)
    {h : List (EscPrimitives.Event K)}
    (hreq : ∀ e ∈ h, (prov e).Nonempty) {e : EscPrimitives.Event K}
    (he : e ∈ h) (support threshold : ℝ) :
    (0 ≤ evidenceMargin support threshold ↔ threshold ≤ support) ∧
    ∃ a, a ∈ prov e :=
  ⟨accepted_iff support threshold, cited_leg prov hreq he⟩

theorem witness_concrete :
    evidenceMargin 5 3 = 2 ∧ 0 ≤ evidenceMargin 5 3 := by
  unfold evidenceMargin; norm_num

#print axioms EvidenceRecordAndProvenance.evidenceMargin
#print axioms EvidenceRecordAndProvenance.accepted_iff
#print axioms EvidenceRecordAndProvenance.margin_mono
#print axioms EvidenceRecordAndProvenance.below_threshold_NEGATIVE
#print axioms EvidenceRecordAndProvenance.cited_leg
#print axioms EvidenceRecordAndProvenance.headline
#print axioms EvidenceRecordAndProvenance.witness_concrete

end

end EvidenceRecordAndProvenance
