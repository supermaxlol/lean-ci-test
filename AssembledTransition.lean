/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import CanonicalEconomicState

/-!
# Assembled transition (Stage 1469)

Full Formula roadmap 1467--1516, Stage 1469: `AssembledTransition`. Separate
draft, not integrated into the formal library. It composes the
existing base named under Built on; it does not redefine the state,
the viability kernel, ESC settlement, or any organ. Where this layer
overlaps a landed result, that result is cited as a bridge leg
(`cited_leg`), not re-derived. The formula reading is
S_{t+1} = T(S_t, Gamma(S_t)) with S_0 in the viability kernel;
this stage proves only the stated scalar layer of that reading.

**Results.**

* `LayerErrors`
* `totalError`
* `total_error_eq`
* `state_error_le_total`
* `total_error_nonneg`
* `one_exact_layer_not_exact_NEGATIVE`
* `headline`
* `witness_concrete`
* `cited_leg`

The NEGATIVE and the concrete witness are among the results above;
`headline` joins the principal bound or criterion with its companion.

**Supplied:** the three layer error magnitudes.
**Derived:** the total one-step error bound, layerwise domination, and the NEGATIVE.

**Built on.** `CanonicalEconomicState` (Stage 1317): `CanonicalStep`, `canonicalStep_projects`, `projectDynamic`. The transition itself is imported, not redefined; this stage bounds the one-step error of its separately stated layers.

**Status: PARTIAL.** The stated-numbers layer above is complete as
stated. Not yet joined: the full kernel dynamics over the imported
state, the empirical measurement of the supplied quantities, and the
neighbouring Full Formula stages, which are prose-cited only and not
imported here.

**Not claimed.** No claim that any layer error is small in practice, or a multi-step error bound. Witness numbers are stated
numbers, not measurements.
-/

namespace AssembledTransition

noncomputable section

structure LayerErrors where
  stateError : ℝ
  regimeError : ℝ
  settlementError : ℝ

def totalError (e : LayerErrors) : ℝ :=
  e.stateError + e.regimeError + e.settlementError

theorem total_error_eq (e : LayerErrors) :
    totalError e = e.stateError + e.regimeError + e.settlementError := rfl

theorem state_error_le_total (e : LayerErrors)
    (h1 : 0 ≤ e.regimeError) (h2 : 0 ≤ e.settlementError) :
    e.stateError ≤ totalError e := by
  unfold totalError; linarith

theorem total_error_nonneg (e : LayerErrors)
    (h1 : 0 ≤ e.stateError) (h2 : 0 ≤ e.regimeError)
    (h3 : 0 ≤ e.settlementError) : 0 ≤ totalError e := by
  unfold totalError; linarith

/-- NEGATIVE: one exact layer does not make the assembled step exact. -/
theorem one_exact_layer_not_exact_NEGATIVE :
    totalError ⟨0, 1 / 10, 1 / 5⟩ = 3 / 10 ∧
    0 < totalError ⟨0, 1 / 10, 1 / 5⟩ := by
  unfold totalError; norm_num

theorem headline (e : LayerErrors)
    (h1 : 0 ≤ e.stateError) (h2 : 0 ≤ e.regimeError)
    (h3 : 0 ≤ e.settlementError) :
    0 ≤ totalError e ∧ e.stateError ≤ totalError e :=
  ⟨total_error_nonneg e h1 h2 h3, state_error_le_total e h2 h3⟩

theorem witness_concrete :
    totalError ⟨1 / 10, 1 / 10, 1 / 10⟩ = 3 / 10 := by
  unfold totalError; norm_num

/-- Cited landed leg, whole: a canonical step projects to the Stage 1237
step with dated stocks advancing (`canonicalStep_projects`). -/
theorem cited_leg {I : Type*} {κ : Type*} {J : Type*} {P : Type*}
    [Fintype I]
    (par : DynamicComputeEquilibriumState.ComputeEquilibriumParams I κ J)
    (s : CanonicalEconomicState.State I P J)
    (s' : CanonicalEconomicState.State I P J)
    (h : CanonicalEconomicState.CanonicalStep par s s') :
    DynamicComputeEquilibriumState.Step par
        (CanonicalEconomicState.projectDynamic s)
        (CanonicalEconomicState.projectDynamic s') ∧
      ∃ ψ : ℝ, ∃ q : ESCBookBudgetDynamics.ClearingQuantities J,
        s'.stocks = ESCBookBudgetDynamics.stepStocks ψ q s.stocks ∧
        s'.date = s.date + 1 :=
  CanonicalEconomicState.canonicalStep_projects par s s' h

#print axioms AssembledTransition.LayerErrors
#print axioms AssembledTransition.totalError
#print axioms AssembledTransition.total_error_eq
#print axioms AssembledTransition.state_error_le_total
#print axioms AssembledTransition.total_error_nonneg
#print axioms AssembledTransition.one_exact_layer_not_exact_NEGATIVE
#print axioms AssembledTransition.headline
#print axioms AssembledTransition.witness_concrete
#print axioms AssembledTransition.cited_leg

end

end AssembledTransition
