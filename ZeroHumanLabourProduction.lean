/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import ComputeAugmentedProduction
import GeneralProductionTechnology

/-!
# Zero human labour production (Stage 1421)

Roadmap 1417--1466, Milestone 21 (1417--1421), Stage 1421, the
milestone capstone: establish conditions under which positive
production is possible with zero human labour. This is the first of
the branch's three questions -- production -- and it is answered
separately from distribution and coordination, exactly as the
roadmap requires. Positive output at zero labour gives nobody a
claim on that output by itself.

The restricted layer is a bottleneck technology. Autonomous and
conventional capital together, resources and energy each cap output,
and human labour adds output at a supplied marginal rate without
being essential:
`Y = A * min (Kai + Kh) (min (R / r) (E / e)) + b * L`.
The exact positivity condition at `L = 0`, monotonicity in every
input, and the boundaries are derived. The contrast technology is
Stage 1167's Cobb--Douglas form, in which labour carries a positive
exponent and is therefore essential: there, zero labour is zero
output. Zero-labour production is thus a property of a technology,
not a consequence of automation in the abstract, and both directions
are proved.

**Results.**

* `output_zero_labour_pos_iff`: at `L = 0`, with positive
  productivity and positive input coefficients, output is positive
  exactly when total capital, resources and energy are all positive.
  Human labour appears nowhere in the condition.
* `output_mono_labour`, `output_mono_energy`: output is monotone in
  labour and in energy; labour helps without being essential.
* `labour_not_essential`: at stated positive capital, resources and
  energy, output at `L = 0` is strictly positive.
* `zero_energy_zero_labour_no_output` (NEGATIVE): with no energy and
  no labour, output is zero however much capital is installed.
  Capital does not substitute for the energy it runs on in this
  technology.
* `zero_capital_zero_labour_no_output` (NEGATIVE): with no capital
  of either kind and no labour, output is zero however much energy
  and resources are available.
* `cobbDouglas_zero_labour_no_output` (NEGATIVE, technology
  dependence): in the Stage 1167 technology with a positive labour
  exponent, zero labour gives zero output at any capital and
  compute. The capstone conclusion is conditional on the technology
  having a non-essential-labour form.
* `witness_nonvacuous`: stated numbers at which zero-labour output
  is `6`, and adding labour raises it.

**Built on.** Stage 1167 (`ComputeAugmentedProduction.Y`,
`output_pos`, `no_compute_no_output` -- the essential-input
Cobb--Douglas technology used as the contrast). Stage 1417 in prose:
`Kai` is the effective autonomous stock aggregated there. Stage 1418
in prose: residual oversight is the reason `L = 0` is a limiting
regime to characterise, not a forecast.

**Supplied vs derived.**

| Supplied | Derived |
| --- | --- |
| autonomous and conventional capital | output at every input vector |
| resources, energy, human labour | exact positivity condition at `L = 0` |
| input coefficients `r`, `e`, productivity `A` | monotonicity in labour and energy |
| marginal labour rate `b`, bottleneck form | essentiality boundaries for energy and capital |

**Status: PROVED for the production question, PARTIAL for the
branch.** Positive production at zero human labour is established
under the stated technology and input conditions, with the
technology-dependence boundary proved alongside. Who receives the
output, whether claims on it sustain household income, and whether
the capital stock reproduces itself are Milestones 22--25, not this
stage.

**Not claimed.** That any real technology has this form, that
labour will reach zero, or that positive zero-labour output implies
any household can buy anything.
-/

noncomputable section

namespace ZeroHumanLabourProduction

/-- Output of the bottleneck technology: capital, resources and
energy cap the autonomous part; human labour adds at rate `b`
without being essential. -/
def output (A r e b Kai Kh R E L : ℝ) : ℝ :=
  A * min (Kai + Kh) (min (R / r) (E / e)) + b * L

theorem output_zero_labour (A r e b Kai Kh R E : ℝ) :
    output A r e b Kai Kh R E 0
      = A * min (Kai + Kh) (min (R / r) (E / e)) := by
  unfold output
  ring

/-- The exact condition for positive production with zero human
labour: capital, resources and energy positive; labour absent from
the condition. -/
theorem output_zero_labour_pos_iff {A r e b Kai Kh R E : ℝ}
    (hA : 0 < A) (hr : 0 < r) (he : 0 < e) :
    0 < output A r e b Kai Kh R E 0
      ↔ 0 < Kai + Kh ∧ 0 < R ∧ 0 < E := by
  rw [output_zero_labour]
  constructor
  · intro h
    have hmin : 0 < min (Kai + Kh) (min (R / r) (E / e)) := by
      rcases mul_pos_iff.1 h with ⟨-, h2⟩ | ⟨h1, -⟩
      · exact h2
      · linarith
    refine ⟨lt_of_lt_of_le hmin (min_le_left _ _), ?_, ?_⟩
    · have h2 : 0 < R / r :=
        lt_of_lt_of_le hmin (le_trans (min_le_right _ _) (min_le_left _ _))
      exact (div_pos_iff_of_pos_right hr).1 h2
    · have h2 : 0 < E / e :=
        lt_of_lt_of_le hmin (le_trans (min_le_right _ _) (min_le_right _ _))
      exact (div_pos_iff_of_pos_right he).1 h2
  · rintro ⟨hK, hR, hE⟩
    apply mul_pos hA
    exact lt_min hK (lt_min (div_pos hR hr) (div_pos hE he))

theorem output_mono_labour {A r e b Kai Kh R E L L' : ℝ}
    (hb : 0 ≤ b) (hL : L ≤ L') :
    output A r e b Kai Kh R E L ≤ output A r e b Kai Kh R E L' := by
  unfold output
  have h : b * L ≤ b * L' := mul_le_mul_of_nonneg_left hL hb
  linarith

theorem output_mono_energy {A r e b Kai Kh R E E' L : ℝ}
    (hA : 0 ≤ A) (he : 0 < e) (hE : E ≤ E') :
    output A r e b Kai Kh R E L ≤ output A r e b Kai Kh R E' L := by
  unfold output
  have h1 : E / e ≤ E' / e := div_le_div_of_nonneg_right hE he.le
  have h2 : min (Kai + Kh) (min (R / r) (E / e))
      ≤ min (Kai + Kh) (min (R / r) (E' / e)) :=
    min_le_min le_rfl (min_le_min le_rfl h1)
  have h3 := mul_le_mul_of_nonneg_left h2 hA
  linarith

/-- Labour is not essential in this technology: positive capital,
resources and energy give positive output at zero labour. -/
theorem labour_not_essential {A r e b Kai Kh R E : ℝ}
    (hA : 0 < A) (hr : 0 < r) (he : 0 < e)
    (hK : 0 < Kai + Kh) (hR : 0 < R) (hE : 0 < E) :
    0 < output A r e b Kai Kh R E 0 :=
  (output_zero_labour_pos_iff hA hr he).2 ⟨hK, hR, hE⟩

/-- NEGATIVE: no energy and no labour, no output, at any capital
stock. -/
theorem zero_energy_zero_labour_no_output
    {A r e b Kai Kh R : ℝ}
    (hK : 0 ≤ Kai + Kh) (hR : 0 ≤ R) (hr : 0 < r) :
    output A r e b Kai Kh R 0 0 = 0 := by
  rw [output_zero_labour]
  have h1 : min (R / r) ((0 : ℝ) / e) = 0 := by
    simp [min_eq_right (div_nonneg hR hr.le)]
  rw [h1, min_eq_right hK, mul_zero]

/-- NEGATIVE: no capital of either kind and no labour, no output,
at any energy and resources. -/
theorem zero_capital_zero_labour_no_output
    {A r e b R E : ℝ} (hr : 0 < r) (he : 0 < e)
    (hR : 0 ≤ R) (hE : 0 ≤ E) :
    output A r e b 0 0 R E 0 = 0 := by
  rw [output_zero_labour]
  have h : min (0 : ℝ) (min (R / r) (E / e)) = 0 :=
    min_eq_left (le_min (div_nonneg hR hr.le) (div_nonneg hE he.le))
  rw [add_zero, h, mul_zero]

/-- NEGATIVE, technology dependence: in the Stage 1167 Cobb--Douglas
technology with a positive labour exponent, zero labour is zero
output. -/
theorem cobbDouglas_zero_labour_no_output
    {A α γ K C : ℝ} (hγ : 0 < 1 - α - γ) :
    ComputeAugmentedProduction.Y A α γ K 0 C = 0 := by
  unfold ComputeAugmentedProduction.Y
  simp [Real.zero_rpow hγ.ne']

/-- Non-vacuity: zero-labour output is `6` at stated numbers, and
labour raises it. -/
theorem witness_nonvacuous :
    output 2 1 1 3 4 0 5 3 0 = 6 ∧
      output 2 1 1 3 4 0 5 3 0 < output 2 1 1 3 4 0 5 3 1 := by
  constructor <;> unfold output <;> norm_num


/-- Headline bridge (overlap audit reuse wiring): this stage's headline
is wired to the existing `GeneralProductionTechnology.essentiality_not_decided_by_axioms`, used here as the proof;
its hypotheses are supplied, not re-derived in this draft. -/
theorem headline_bridge :
    ¬GeneralProductionTechnology.Essential
      (GeneralProductionTechnology.weightedLinear 1 1 (by norm_num) (by norm_num)) 0 ∧
  GeneralProductionTechnology.Essential GeneralProductionTechnology.leontiefTechnology 0 ∧
    GeneralProductionTechnology.Essential GeneralProductionTechnology.leontiefTechnology 1 :=
  @GeneralProductionTechnology.essentiality_not_decided_by_axioms
#print axioms ZeroHumanLabourProduction.headline_bridge

end ZeroHumanLabourProduction

#print axioms ZeroHumanLabourProduction.output_zero_labour_pos_iff
#print axioms ZeroHumanLabourProduction.zero_energy_zero_labour_no_output
#print axioms ZeroHumanLabourProduction.cobbDouglas_zero_labour_no_output
#print axioms ZeroHumanLabourProduction.witness_nonvacuous
