/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import EndogenousDateConsistency

/-!
# Derived decision architecture (Stage 1468)

Full Formula roadmap 1467--1516, Stage 1468: `DerivedDecisionArchitecture`. Separate
draft, not integrated into the formal library. It composes the
existing base named under Built on; it does not redefine the state,
the viability kernel, ESC settlement, or any organ. Where this layer
overlaps a landed result, that result is cited as a bridge leg
(`cited_leg`), not re-derived. The formula reading is
S_{t+1} = T(S_t, Gamma(S_t)) with S_0 in the viability kernel;
this stage proves only the stated scalar layer of that reading.

**Results.**

* `JointComponents`
* `jointScore`
* `nonRetainedPart`
* `score_eq_parts`
* `score_mono_retained`
* `retained_not_determine_NEGATIVE`
* `headline`
* `witness_concrete`
* `cited_leg`

The NEGATIVE and the concrete witness are among the results above;
`headline` joins the principal bound or criterion with its companion.

**Supplied:** the component values of a derived selection.
**Derived:** the joint score, the non-retained part, monotonicity in retained cash, and the NEGATIVE.

**Built on.** `EndogenousDateConsistency`: `DerivedSelection`, `DerivedRegime`, `ctxOf`, `ctxOf_consistency`, `derived_selection_exists`. The selection type and its derivation are imported, not redefined; this stage records the joint score of its separately stated components.

**Status: PARTIAL.** The stated-numbers layer above is complete as
stated. Not yet joined: the full kernel dynamics over the imported
state, the empirical measurement of the supplied quantities, and the
neighbouring Full Formula stages, which are prose-cited only and not
imported here.

**Not claimed.** No claim that the score is a welfare function, or that one component determines the architecture. Witness numbers are stated
numbers, not measurements.
-/

namespace DerivedDecisionArchitecture

noncomputable section

structure JointComponents where
  labour : ℝ
  distribution : ℝ
  allocation : ℝ
  issuance : ℝ
  retained : ℝ

def jointScore (j : JointComponents) : ℝ :=
  j.labour + j.distribution + j.allocation + j.issuance + j.retained

def nonRetainedPart (j : JointComponents) : ℝ :=
  j.labour + j.distribution + j.allocation + j.issuance

theorem score_eq_parts (j : JointComponents) :
    jointScore j = nonRetainedPart j + j.retained := by
  unfold jointScore nonRetainedPart; ring

theorem score_mono_retained (j : JointComponents) (r : ℝ)
    (h : j.retained ≤ r) :
    jointScore j ≤ jointScore ⟨j.labour, j.distribution, j.allocation,
      j.issuance, r⟩ := by
  unfold jointScore; simp only []; linarith

/-- NEGATIVE: equal retained cash does not give equal joint architecture. -/
theorem retained_not_determine_NEGATIVE :
    jointScore ⟨1, 1, 1, 1, 2⟩ = 6 ∧
    jointScore ⟨3, 1, 1, 1, 2⟩ = 8 ∧
    jointScore ⟨1, 1, 1, 1, 2⟩ ≠ jointScore ⟨3, 1, 1, 1, 2⟩ := by
  unfold jointScore; norm_num

theorem headline (j : JointComponents) :
    jointScore j = nonRetainedPart j + j.retained ∧
    jointScore j ≤ jointScore ⟨j.labour, j.distribution, j.allocation,
      j.issuance, j.retained + 1⟩ :=
  ⟨score_eq_parts j, score_mono_retained j (j.retained + 1) (by linarith)⟩

theorem witness_concrete :
    jointScore ⟨1 / 4, 1, 1, 1, 1 / 2⟩ = 15 / 4 ∧
    nonRetainedPart ⟨1 / 4, 1, 1, 1, 1 / 2⟩ = 13 / 4 := by
  unfold jointScore nonRetainedPart; norm_num

/-- Cited landed leg, whole: the derived selection exists at named
conditions (`derived_selection_exists`), it is not supplied. -/
abbrev cited_leg := @EndogenousDateConsistency.derived_selection_exists

#print axioms DerivedDecisionArchitecture.JointComponents
#print axioms DerivedDecisionArchitecture.jointScore
#print axioms DerivedDecisionArchitecture.nonRetainedPart
#print axioms DerivedDecisionArchitecture.score_eq_parts
#print axioms DerivedDecisionArchitecture.score_mono_retained
#print axioms DerivedDecisionArchitecture.retained_not_determine_NEGATIVE
#print axioms DerivedDecisionArchitecture.headline
#print axioms DerivedDecisionArchitecture.witness_concrete
#print axioms DerivedDecisionArchitecture.cited_leg

end

end DerivedDecisionArchitecture
