/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import AppealsCorrection

/-!
# Recognition error and contestation (Stage 1550)

TEER roadmap 1517--1616, Milestone 34 (1547--1556), events, recognition and contractual claims, Stage 1550: `RecognitionErrorAndContestation`.
Integrated stage in `workspace/drafts-1517-1616/`; integrated into the
formal library, and neighbouring stages are prose-cited only, not
imported. Roadmap requirement: Model false records, uncertain recognition, conflicting evidence and contested states.

Overlap: landed `AppealsCorrection` and `DisputeAppealAndResolution`, and the separate Full Formula Stage 1477 on contestability, already treat error shrinkage under appeal; this file is a bridge/interface layer joining contested-error accounting to the landed appeal bound.

**Results.**

* `contestedError`
* `contestGain`
* `contested_le_error`
* `contest_gain_nonneg`
* `ineffective_contestation_NEGATIVE`
* `headline` (proof uses `AppealsCorrection.appeal_helps`)
* `witness_concrete`

The NEGATIVE and the concrete witness are among the results above.

**Supplied:** the initial recognition error, the contestation factor, and the appeal quantities in the headline.
**Derived:** contested error, contest gain, the shrinkage bound, and the NEGATIVE.

**Built on.** `AppealsCorrection.appeal_helps`, used directly in the `headline` proof; the scalar quantity is linked to the existing quantity by hypothesis, not conjoined as a separate leg.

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

theorem headline (errorValue factor : ℝ)
    (h1 : 0 ≤ errorValue) (h2 : factor ≤ 1) :
    0 ≤ contestGain errorValue factor := by
  have h := AppealsCorrection.appeal_helps h1 h2
  unfold contestGain contestedError
  linarith


theorem witness_concrete :
    0 ≤ contestGain 8 (1 / 2) ∧
    contestedError 8 (1 / 2) = 4 ∧ contestGain 8 (1 / 2) = 4 := by
  refine ⟨headline 8 (1 / 2) (by norm_num) (by norm_num), ?_, ?_⟩
  · unfold contestedError; norm_num
  · unfold contestGain contestedError; norm_num

#print axioms RecognitionErrorAndContestation.contestedError
#print axioms RecognitionErrorAndContestation.contestGain
#print axioms RecognitionErrorAndContestation.contested_le_error
#print axioms RecognitionErrorAndContestation.contest_gain_nonneg
#print axioms RecognitionErrorAndContestation.ineffective_contestation_NEGATIVE
#print axioms RecognitionErrorAndContestation.headline
#print axioms RecognitionErrorAndContestation.witness_concrete

end

end RecognitionErrorAndContestation
