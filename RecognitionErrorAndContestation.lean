/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import AppealsCorrection

/-!
# Recognition error and contestation (Stage 1550)

TEER roadmap 1517--1616, Milestone 34 (1547--1556), events, recognition and contractual claims, Stage 1550: `RecognitionErrorAndContestation`.
Separate draft in `workspace/drafts-1517-1616/`; not integrated into the
formal library, and neighbouring draft stages are prose-cited only, not
imported. Roadmap requirement: Model false records, uncertain recognition, conflicting evidence and contested states.

Overlap: landed `AppealsCorrection` and `DisputeAppealAndResolution`, and the separate Full Formula draft stage 1477 on contestability, already treat error shrinkage under appeal; this file is a bridge/interface layer joining contested-error accounting to the landed appeal bound.

**Results.**

* `contestedError`
* `contestGain`
* `contested_le_error`
* `contest_gain_nonneg`
* `ineffective_contestation_NEGATIVE`
* `cited_leg`
* `headline`
* `witness_concrete`

The NEGATIVE and the concrete witness are among the results above;
`headline` joins the principal result of this layer with `cited_leg`,
the landed result cited whole and not re-derived.

**Supplied:** the initial recognition error, the contestation factor, and the appeal quantities in the cited leg.
**Derived:** contested error, contest gain, the shrinkage bound, and the NEGATIVE.

**Built on.** `AppealsCorrection`: `AppealsCorrection.appeal_helps`, cited whole through
`cited_leg` and composed in `headline`.

**Status: PARTIAL.** The stated layer above is complete as stated. Not
yet joined: the full canonical TEER state and transition, derivation of
the supplied quantities from earlier TEER stages, empirical measurement,
and integration with neighbouring stages.

**Not claimed.** No claim that contestation is costless, available to all parties, or always reduces error. Witness numbers are stated numbers, not measurements.
-/

namespace RecognitionErrorAndContestation

noncomputable section

def contestedError (errorValue factor : ℝ) : ℝ := errorValue * factor

def contestGain (errorValue factor : ℝ) : ℝ :=
  errorValue - contestedError errorValue factor

theorem contested_le_error (errorValue factor : ℝ)
    (h1 : 0 ≤ errorValue) (h2 : factor ≤ 1) :
    contestedError errorValue factor ≤ errorValue := by
  unfold contestedError
  exact mul_le_of_le_one_right h1 h2

theorem contest_gain_nonneg (errorValue factor : ℝ)
    (h1 : 0 ≤ errorValue) (h2 : factor ≤ 1) :
    0 ≤ contestGain errorValue factor := by
  unfold contestGain
  have h := contested_le_error errorValue factor h1 h2
  linarith

/-- NEGATIVE: a contestation factor of one repairs nothing, and a factor
above one makes the recorded error worse. -/
theorem ineffective_contestation_NEGATIVE :
    contestedError 5 1 = 5 ∧ contestGain 5 1 = 0 ∧
    contestedError 5 2 = 10 ∧ 5 < contestedError 5 2 := by
  unfold contestGain contestedError; norm_num

/-- Cited landed leg: an appeal factor at most one does not increase
error (`AppealsCorrection.appeal_helps`), cited whole. -/
theorem cited_leg {e₁ e₂ : ℝ} (h1 : 0 ≤ e₁) (h2 : e₂ ≤ 1) :
    e₁ * e₂ ≤ e₁ :=
  AppealsCorrection.appeal_helps h1 h2

theorem headline (errorValue factor : ℝ)
    (h1 : 0 ≤ errorValue) (h2 : factor ≤ 1) :
    contestedError errorValue factor ≤ errorValue ∧
    0 ≤ contestGain errorValue factor ∧
    errorValue * factor ≤ errorValue :=
  ⟨contested_le_error errorValue factor h1 h2,
   contest_gain_nonneg errorValue factor h1 h2,
   cited_leg h1 h2⟩

theorem witness_concrete :
    contestedError 8 (1 / 2) = 4 ∧ contestGain 8 (1 / 2) = 4 := by
  unfold contestGain contestedError; norm_num

#print axioms RecognitionErrorAndContestation.contestedError
#print axioms RecognitionErrorAndContestation.contestGain
#print axioms RecognitionErrorAndContestation.contested_le_error
#print axioms RecognitionErrorAndContestation.contest_gain_nonneg
#print axioms RecognitionErrorAndContestation.ineffective_contestation_NEGATIVE
#print axioms RecognitionErrorAndContestation.cited_leg
#print axioms RecognitionErrorAndContestation.headline
#print axioms RecognitionErrorAndContestation.witness_concrete

end

end RecognitionErrorAndContestation
