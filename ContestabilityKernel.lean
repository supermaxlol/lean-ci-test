/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import AppealsCorrection

/-!
# Contestability kernel (Stage 1477)

Full Formula roadmap 1467--1516, Stage 1477: `ContestabilityKernel`. Separate
draft, not integrated into the formal library. It composes the
existing base named under Built on; it does not redefine the state,
the viability kernel, ESC settlement, or any organ. Where this layer
overlaps a landed result, that result is cited as a bridge leg
(`cited_leg`), not re-derived. The formula reading is
S_{t+1} = T(S_t, Gamma(S_t)) with S_0 in the viability kernel;
this stage proves only the stated scalar layer of that reading.

**Results.**

* `contestedError`
* `contestGain`
* `contested_le_error`
* `contest_gain_nonneg`
* `ineffective_appeal_NEGATIVE`
* `headline`
* `witness_concrete`
* `cited_leg`

The NEGATIVE and the concrete witness are among the results above;
`headline` joins the principal bound or criterion with its companion.

**Supplied:** the pre-contest error and the appeal effect factor.
**Derived:** contested error, contest gain, and the NEGATIVE.

**Built on.** `AppealsCorrection`: `appeal_helps`, `rounds_error`, `rounds_vanish`. The contestability shrinkage below is proved by composing `appeal_helps`, not by restating its proof.

**Status: PARTIAL.** The stated-numbers layer above is complete as
stated. Not yet joined: the full kernel dynamics over the imported
state, the empirical measurement of the supplied quantities, and the
neighbouring Full Formula stages, which are prose-cited only and not
imported here.

**Not claimed.** No claim that contestability always succeeds, or that appeals are costless. Witness numbers are stated
numbers, not measurements.
-/

namespace ContestabilityKernel

noncomputable section

def contestedError (errorValue : ℝ) (appealEffect : ℝ) : ℝ :=
  errorValue * appealEffect

def contestGain (errorValue : ℝ) (appealEffect : ℝ) : ℝ :=
  errorValue - contestedError errorValue appealEffect

theorem contested_le_error (errorValue : ℝ) (appealEffect : ℝ)
    (h1 : 0 ≤ errorValue) (h2 : appealEffect ≤ 1) :
    contestedError errorValue appealEffect ≤ errorValue :=
  AppealsCorrection.appeal_helps h1 h2

theorem contest_gain_nonneg (errorValue : ℝ) (appealEffect : ℝ)
    (h1 : 0 ≤ errorValue) (h2 : appealEffect ≤ 1) :
    0 ≤ contestGain errorValue appealEffect := by
  unfold contestGain
  have h := contested_le_error errorValue appealEffect h1 h2
  linarith

/-- NEGATIVE: an appeal effect of one repairs nothing. -/
theorem ineffective_appeal_NEGATIVE :
    contestedError 5 1 = 5 ∧ contestGain 5 1 = 0 := by
  unfold contestGain contestedError; norm_num

theorem headline (errorValue : ℝ) (appealEffect : ℝ)
    (h1 : 0 ≤ errorValue) (h2 : appealEffect ≤ 1) :
    contestedError errorValue appealEffect ≤ errorValue ∧
    0 ≤ contestGain errorValue appealEffect :=
  ⟨contested_le_error errorValue appealEffect h1 h2,
   contest_gain_nonneg errorValue appealEffect h1 h2⟩

theorem witness_concrete :
    contestedError 8 (1 / 2) = 4 ∧ contestGain 8 (1 / 2) = 4 := by
  unfold contestGain contestedError; norm_num

/-- Cited landed leg: `AppealsCorrection.appeal_helps`. -/
theorem cited_leg {e₁ : ℝ} {e₂ : ℝ} (h1 : 0 ≤ e₁) (h2 : e₂ ≤ 1) :
    e₁ * e₂ ≤ e₁ :=
  AppealsCorrection.appeal_helps h1 h2

#print axioms ContestabilityKernel.contestedError
#print axioms ContestabilityKernel.contestGain
#print axioms ContestabilityKernel.contested_le_error
#print axioms ContestabilityKernel.contest_gain_nonneg
#print axioms ContestabilityKernel.ineffective_appeal_NEGATIVE
#print axioms ContestabilityKernel.headline
#print axioms ContestabilityKernel.witness_concrete
#print axioms ContestabilityKernel.cited_leg

end

end ContestabilityKernel
