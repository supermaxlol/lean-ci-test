/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import BenchmarkEconomicModels

/-!
# Simpler baseline comparison (Stage 1490)

Full Formula roadmap 1467--1516, Stage 1490: `SimplerBaselineComparison`. Separate
draft, not integrated into the formal library. It composes the
existing base named under Built on; it does not redefine the state,
the viability kernel, ESC settlement, or any organ. Where this layer
overlaps a landed result, that result is headline as a bridge leg
(`headline`), not re-derived. The formula reading is
S_{t+1} = T(S_t, Gamma(S_t)) with S_0 in the viability kernel;
this stage proves only the stated scalar layer of that reading.

**Results.**

* `baselineAdvantage`
* `advantage_pos_iff`
* `advantage_mono_baseline`
* `formula_loses_to_baseline_NEGATIVE`
* `headline`
* `witness_concrete`

The NEGATIVE and the concrete witness are among the results above;
`headline` joins the principal bound or criterion with its companion.

**Supplied:** the formula error and the simpler baseline error.
**Derived:** the baseline advantage, its sign criterion, and the NEGATIVE.

**Built on.** `BenchmarkEconomicModels`: `matched_primitives`, `ramsey_net_rate_eq`, `ramsey_net_rate_pos`, `less_patient_strict`. This stage states when the formula error beats a simpler baseline error at matched primitives.

**Status: PARTIAL.** The stated-numbers layer above is complete as
stated. Not yet joined: the full kernel dynamics over the imported
state, the empirical measurement of the supplied quantities, and the
neighbouring Full Formula stages, which are prose-headline only and not
imported here.

**Not claimed.** No claim that the formula beats any baseline on real data, or a measured error. Witness numbers are stated
numbers, not measurements.
-/


namespace SimplerBaselineComparison

noncomputable section

def baselineAdvantage (formulaError : ℝ) (baselineError : ℝ) : ℝ :=
  baselineError - formulaError

theorem advantage_pos_iff (formulaError : ℝ) (baselineError : ℝ) :
    0 < baselineAdvantage formulaError baselineError ↔
      formulaError < baselineError := by
  unfold baselineAdvantage; constructor <;> intro h <;> linarith

theorem advantage_mono_baseline (formulaError : ℝ)
    (baselineError : ℝ) (baselineError' : ℝ)
    (h : baselineError ≤ baselineError') :
    baselineAdvantage formulaError baselineError ≤
      baselineAdvantage formulaError baselineError' := by
  unfold baselineAdvantage; linarith

/-- NEGATIVE: a small positive formula error still loses to a smaller
baseline error. -/
theorem formula_loses_to_baseline_NEGATIVE :
    baselineAdvantage 3 2 = -1 ∧ baselineAdvantage 3 2 < 0 ∧
    (0 : ℝ) < 3 := by
  unfold baselineAdvantage; norm_num

theorem headline (formulaError : ℝ) (baselineError : ℝ)
    (h : formulaError < baselineError) (parB parB' : BenchmarkEconomicModels.Params) (hmatch : BenchmarkEconomicModels.MatchedPrimitives parB parB') :
    (0 < baselineAdvantage formulaError baselineError ∧
    baselineAdvantage formulaError baselineError ≤
      baselineAdvantage formulaError (baselineError + 1)) ∧
    (BenchmarkEconomicModels.ramseyStock parB.alpha parB.prodA parB.beta parB.delta = BenchmarkEconomicModels.ramseyStock parB'.alpha parB'.prodA parB'.beta parB'.delta ∧ BenchmarkEconomicModels.olgNetRate parB.growth = BenchmarkEconomicModels.olgNetRate parB'.growth) := by
  refine ⟨?_, ?_⟩
  ·
    exact ⟨(advantage_pos_iff formulaError baselineError).2 h,
      advantage_mono_baseline formulaError baselineError
      (baselineError + 1) (by linarith)⟩
  ·
    exact ⟨(BenchmarkEconomicModels.matched_primitives parB parB' hmatch).1, (BenchmarkEconomicModels.matched_primitives parB parB' hmatch).2.2⟩

theorem witness_concrete : baselineAdvantage 2 5 = 3 := by
  unfold baselineAdvantage; norm_num

#print axioms SimplerBaselineComparison.baselineAdvantage
#print axioms SimplerBaselineComparison.advantage_pos_iff
#print axioms SimplerBaselineComparison.advantage_mono_baseline
#print axioms SimplerBaselineComparison.formula_loses_to_baseline_NEGATIVE
#print axioms SimplerBaselineComparison.headline
#print axioms SimplerBaselineComparison.witness_concrete

end

end SimplerBaselineComparison
