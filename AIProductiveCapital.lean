/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import ComputeAugmentedProduction
import GeneralProductionTechnology

/-!
# Autonomous productive capital (Stage 1417)

Roadmap 1417--1466, Milestone 21 (1417--1421), Stage 1417: formalise
robots, compute and autonomous production systems as productive capital.
This stage opens the post-wage branch. Its question is narrow: what is
the stock, how do its components aggregate, and when is the aggregate
productive? Distribution of the resulting output is not this stage's
question and is not answered here.

The restricted layer is a three-component stock -- robots, dispatched
compute and trained models -- aggregated linearly at supplied service
weights into effective autonomous capital, with output proportional to
that aggregate at supplied productivity. Linear aggregation is a
modelling choice with a stated consequence: no single component is
essential, in contrast to the Cobb--Douglas essentiality of compute in
Stage 1167 (`ComputeAugmentedProduction.no_compute_no_output`). Whether
real robot, compute and model services substitute linearly is an
empirical question this layer does not settle; what it fixes is the
accounting that any later substitution technology must respect --
non-negativity, monotonicity, homogeneity and the zero-stock boundary.

**Results.**

* `effective_nonneg`, `output_nonneg`: non-negative stocks at
  non-negative weights give non-negative effective capital and output.
* `effective_pos_of_compute`: one positive component at a positive
  weight already makes effective capital positive; no component needs
  the others to be present.
* `output_pos`: positive productivity and positive effective capital
  give positive output.
* `output_mono_robots`: output is monotone in the robot stock, other
  components fixed; likewise for compute (`output_mono_compute`).
* `effective_smul`, `output_smul`: scaling every component by `c`
  scales effective capital and output by `c` (constant returns in the
  autonomous stock at fixed productivity).
* `value_split`: the service value of the stock splits exactly into
  robot, compute and model parts; nothing is double counted.
* `zero_stock_no_output` (NEGATIVE): with every component at zero,
  output is zero at any productivity. Autonomous capital is not a
  free input that produces from nothing.
* `one_component_zero_still_positive` (NEGATIVE, against essentiality):
  robots at zero with compute positive still gives positive output, so
  a claim that each component is individually indispensable is false
  in this aggregation.
* `bridge_compute_augmented`: positive effective capital, labour and
  compute give positive Stage 1167 output with the autonomous stock in
  the goods-capital role.
* `witness_nonvacuous`: stated numbers at which output is `18`, so the
  hypotheses are jointly satisfiable with positive output.

**Built on.** Stage 1167 (`ComputeAugmentedProduction.Y`,
`output_pos`, `no_compute_no_output` -- compute as a productive input,
and the essentiality boundary this aggregation deliberately relaxes).

**Supplied vs derived.**

| Supplied | Derived |
| --- | --- |
| robot, compute and model stocks | effective autonomous capital |
| service weights for the three components | output and its sign |
| productivity | monotonicity, homogeneity, value split |
| the linear aggregation form | zero-stock and non-essentiality boundaries |

**Status: PARTIAL.** The stock, its aggregation and the sign,
monotonicity and scaling properties are proved as stated. How the
stock is accumulated, maintained, financed and owned, and whether
linear aggregation fits any real technology, are later stages
(1422--1426) and empirical work, not claimed here.

**Not claimed.** Any equilibrium, any ownership or income claim, any
number about a real economy.
**Reuse wiring (overlap audit).** Token cited-leg conjunctions are
removed. `headline_bridge` below wires this stage to the existing
`GeneralProductionTechnology.essentiality_not_decided_by_axioms`, used as its proof; that theorem's
hypotheses are supplied, not re-derived here. Local content above
is kept as the stage's own layer; status remains as stated above.
-/

namespace AIProductiveCapital

/-- The autonomous productive stock: robots, dispatched compute and
trained models, each on its own line. -/
structure Stock where
  robots : ℝ
  compute : ℝ
  models : ℝ

/-- Effective autonomous capital: the service-weighted sum of the three
components. -/
def effective (wR wC wM : ℝ) (s : Stock) : ℝ :=
  wR * s.robots + wC * s.compute + wM * s.models

/-- Output from autonomous capital at productivity `A`. -/
def output (A wR wC wM : ℝ) (s : Stock) : ℝ :=
  A * effective wR wC wM s

theorem effective_nonneg {wR wC wM : ℝ} {s : Stock}
    (hwR : 0 ≤ wR) (hwC : 0 ≤ wC) (hwM : 0 ≤ wM)
    (hR : 0 ≤ s.robots) (hC : 0 ≤ s.compute) (hM : 0 ≤ s.models) :
    0 ≤ effective wR wC wM s := by
  unfold effective
  positivity

theorem output_nonneg {A wR wC wM : ℝ} {s : Stock}
    (hA : 0 ≤ A) (hwR : 0 ≤ wR) (hwC : 0 ≤ wC) (hwM : 0 ≤ wM)
    (hR : 0 ≤ s.robots) (hC : 0 ≤ s.compute) (hM : 0 ≤ s.models) :
    0 ≤ output A wR wC wM s :=
  mul_nonneg hA (effective_nonneg hwR hwC hwM hR hC hM)

/-- One positive component at a positive weight suffices for positive
effective capital. -/
theorem effective_pos_of_compute {wR wC wM : ℝ} {s : Stock}
    (hwR : 0 ≤ wR) (hwC : 0 < wC) (hwM : 0 ≤ wM)
    (hR : 0 ≤ s.robots) (hC : 0 < s.compute) (hM : 0 ≤ s.models) :
    0 < effective wR wC wM s := by
  unfold effective
  have h1 : 0 ≤ wR * s.robots := mul_nonneg hwR hR
  have h2 : 0 < wC * s.compute := mul_pos hwC hC
  have h3 : 0 ≤ wM * s.models := mul_nonneg hwM hM
  linarith

theorem output_pos {A wR wC wM : ℝ} {s : Stock}
    (hA : 0 < A) (he : 0 < effective wR wC wM s) :
    0 < output A wR wC wM s :=
  mul_pos hA he

/-- Output is monotone in the robot stock. -/
theorem output_mono_robots {A wR wC wM : ℝ} {s t : Stock}
    (hA : 0 ≤ A) (hwR : 0 ≤ wR)
    (hR : s.robots ≤ t.robots) (hC : s.compute = t.compute)
    (hM : s.models = t.models) :
    output A wR wC wM s ≤ output A wR wC wM t := by
  unfold output effective
  rw [← hC, ← hM]
  have h : wR * s.robots ≤ wR * t.robots :=
    mul_le_mul_of_nonneg_left hR hwR
  have := mul_le_mul_of_nonneg_left
    (show wR * s.robots + wC * s.compute + wM * s.models
        ≤ wR * t.robots + wC * s.compute + wM * s.models by linarith) hA
  exact this

/-- Output is monotone in the compute stock. -/
theorem output_mono_compute {A wR wC wM : ℝ} {s t : Stock}
    (hA : 0 ≤ A) (hwC : 0 ≤ wC)
    (hR : s.robots = t.robots) (hC : s.compute ≤ t.compute)
    (hM : s.models = t.models) :
    output A wR wC wM s ≤ output A wR wC wM t := by
  unfold output effective
  rw [← hR, ← hM]
  have h : wC * s.compute ≤ wC * t.compute :=
    mul_le_mul_of_nonneg_left hC hwC
  exact mul_le_mul_of_nonneg_left (by linarith) hA

/-- Scaling every component scales effective capital by the same
factor. -/
theorem effective_smul (wR wC wM c : ℝ) (s : Stock) :
    effective wR wC wM ⟨c * s.robots, c * s.compute, c * s.models⟩
      = c * effective wR wC wM s := by
  unfold effective
  ring

theorem output_smul (A wR wC wM c : ℝ) (s : Stock) :
    output A wR wC wM ⟨c * s.robots, c * s.compute, c * s.models⟩
      = c * output A wR wC wM s := by
  unfold output
  rw [effective_smul]
  ring

/-- The service value of the stock is exactly the sum of its three
component values. -/
theorem value_split (wR wC wM : ℝ) (s : Stock) :
    effective wR wC wM s
      = wR * s.robots + wC * s.compute + wM * s.models := rfl

/-- NEGATIVE: no autonomous stock, no output, at any productivity. -/
theorem zero_stock_no_output (A wR wC wM : ℝ) :
    output A wR wC wM ⟨0, 0, 0⟩ = 0 := by
  unfold output effective
  simp

/-- NEGATIVE, against component essentiality: robots at zero do not
kill output when compute is positive. -/
theorem one_component_zero_still_positive {A wC : ℝ} {c m : ℝ}
    (hA : 0 < A) (hwC : 0 < wC) (hc : 0 < c) (hm : 0 ≤ m)
    (wR wM : ℝ) (hwR : 0 ≤ wR) (hwM : 0 ≤ wM) :
    0 < output A wR wC wM ⟨0, c, m⟩ := by
  apply output_pos hA
  apply effective_pos_of_compute hwR hwC hwM _ hc hm
  simp

/-- Bridge to Stage 1167: the autonomous stock in the goods-capital
role gives positive compute-augmented output at positive labour and
compute. -/
theorem bridge_compute_augmented {A α γ wR wC wM L C : ℝ} {s : Stock}
    (hA : 0 < A) (he : 0 < effective wR wC wM s)
    (hL : 0 < L) (hC : 0 < C) :
    0 < ComputeAugmentedProduction.Y A α γ (effective wR wC wM s) L C :=
  ComputeAugmentedProduction.output_pos A α γ _ L C hA he hL hC

/-- Non-vacuity: stated stocks, weights and productivity with output
exactly `18`. -/
theorem witness_nonvacuous :
    output 2 1 2 1 ⟨2, 3, 1⟩ = 18 ∧ 0 < output 2 1 2 1 ⟨2, 3, 1⟩ := by
  constructor
  · unfold output effective
    norm_num
  · unfold output effective
    norm_num


/-- Headline bridge (overlap audit reuse wiring): this stage's headline
is wired to the existing `GeneralProductionTechnology.essentiality_not_decided_by_axioms`, used here as the proof;
its hypotheses are supplied, not re-derived in this draft. -/
theorem headline_bridge :
    ¬GeneralProductionTechnology.Essential
      (GeneralProductionTechnology.weightedLinear 1 1 (by norm_num) (by norm_num)) 0 ∧
  GeneralProductionTechnology.Essential GeneralProductionTechnology.leontiefTechnology 0 ∧
    GeneralProductionTechnology.Essential GeneralProductionTechnology.leontiefTechnology 1 :=
  @GeneralProductionTechnology.essentiality_not_decided_by_axioms
#print axioms AIProductiveCapital.headline_bridge

end AIProductiveCapital

#print axioms AIProductiveCapital.output_pos
#print axioms AIProductiveCapital.zero_stock_no_output
#print axioms AIProductiveCapital.one_component_zero_still_positive
#print axioms AIProductiveCapital.witness_nonvacuous
