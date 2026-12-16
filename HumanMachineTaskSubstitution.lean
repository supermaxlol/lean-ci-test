/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import InputSubstitutionAndComplementarity

/-!
# Human--machine task substitution (Stage 1418)

Roadmap 1417--1466, Milestone 21 (1417--1421), Stage 1418: model which
tasks are automated, complemented or retained by humans. Automation
acts on tasks, not on "labour" as a single block, so this stage works
at task level first and aggregates second.

The restricted layer has two parts. At task level, each task has a
supplied human cost and a supplied machine cost; a task is automated
exactly when the machine is no more expensive, and the total saving
from automating exactly those tasks is derived, task by task, never
negative. At aggregate level, a supplied automated fraction `a` of
tasks leaves human labour per unit output `(1 - a) * lH + a * r`,
where `lH` is human labour per unit when nothing is automated and `r`
is residual human oversight per automated unit. The endpoints, the
monotonicity and the exact condition for zero human labour are
derived. Which tasks machines can in fact perform, and at what cost,
is supplied here and is an empirical and engineering question, not
settled by this layer.

**Results.**

* `saving_nonneg`: automating exactly the tasks where the machine is
  no more expensive never raises total task cost.
* `saving_pos_of_strict`: one task where the machine is strictly
  cheaper already makes the total saving strictly positive.
* `labour_at_zero`, `labour_at_one`: the aggregate endpoints --
  nothing automated leaves `lH`; everything automated leaves exactly
  the residual oversight `r`.
* `labour_antitone`: human labour per unit output falls as the
  automated fraction rises, whenever residual oversight is below the
  unautomated labour requirement.
* `labour_strictAnti`: the fall is strict between distinct fractions
  under the same condition.
* `labour_zero_iff`: human labour per unit is zero exactly when every
  task is automated and residual oversight is zero (given positive
  `lH` and non-negative `r`, fraction in `[0, 1]`).
* `full_automation_residual_labour` (NEGATIVE): if residual oversight
  is positive, automating every task still leaves positive human
  labour. "All tasks automated" does not by itself imply "no human
  labour"; oversight, exception handling and accountability are
  labour the task count hides.
* `machine_services_mono`: machine services per unit rise with the
  automated fraction.
* `witness_nonvacuous`: stated numbers at which labour per unit falls
  from `10` to `1` at full automation with residual oversight, and to
  `0` only when the residual is also zero.

**Built on.** Stage 251 (`AutomationOwnership.income`,
`income_total`, `assetless_tendsto_zero` -- as the labour share
vanishes, income tends to the ownership share; this stage supplies
the task-level reason a labour share can fall, without re-deriving
the income split).

**Supplied vs derived.**

| Supplied | Derived |
| --- | --- |
| human and machine cost of each task | which tasks are automated |
| automated fraction of tasks | total cost saving and its sign |
| unautomated labour per unit `lH` | human labour per unit at each fraction |
| residual oversight per automated unit `r` | exact zero-labour condition |
| machine services per automated unit | monotonicity in the automated fraction |

**Status: PARTIAL.** Task classification by supplied costs, the
saving sign, and the aggregate labour path with its zero condition
are proved as stated. Task creation, reinstatement of new human
tasks, complementarity raising the value of retained tasks, and any
wage response are not in this layer; they belong to Stages
1419--1420 and to empirical work.

**Not claimed.** That any real task set has these costs, that
displacement dominates reinstatement in any real economy, or any
employment number.
-/

noncomputable section

namespace HumanMachineTaskSubstitution

open Finset

/-- A task is automated exactly when the machine performs it at no
greater cost than a human. -/
def automated (humanCost machineCost : ℝ) : Prop :=
  machineCost ≤ humanCost

/-- Saving on one task from automating it when that is cheaper, and
retaining it otherwise. -/
def taskSaving (humanCost machineCost : ℝ) : ℝ :=
  max (humanCost - machineCost) 0

/-- Total saving over a finite task set. -/
def totalSaving {ι : Type*} (s : Finset ι)
    (humanCost machineCost : ι → ℝ) : ℝ :=
  ∑ i ∈ s, taskSaving (humanCost i) (machineCost i)

theorem taskSaving_nonneg (h m : ℝ) : 0 ≤ taskSaving h m :=
  le_max_right _ _

theorem taskSaving_pos {h m : ℝ} (hm : m < h) : 0 < taskSaving h m := by
  unfold taskSaving
  exact lt_of_lt_of_le (by linarith : (0 : ℝ) < h - m) (le_max_left _ _)

theorem taskSaving_eq_zero {h m : ℝ} (hm : h ≤ m) :
    taskSaving h m = 0 := by
  unfold taskSaving
  exact max_eq_right (by linarith)

/-- Automating exactly the cheaper-on-machine tasks never raises
total task cost. -/
theorem saving_nonneg {ι : Type*} (s : Finset ι)
    (humanCost machineCost : ι → ℝ) :
    0 ≤ totalSaving s humanCost machineCost :=
  Finset.sum_nonneg fun _ _ => taskSaving_nonneg _ _

/-- One strictly cheaper machine task makes the total saving strictly
positive. -/
theorem saving_pos_of_strict {ι : Type*} {s : Finset ι} {i : ι}
    (hi : i ∈ s) {humanCost machineCost : ι → ℝ}
    (hm : machineCost i < humanCost i) :
    0 < totalSaving s humanCost machineCost := by
  unfold totalSaving
  exact Finset.sum_pos' (fun j _ => taskSaving_nonneg _ _)
    ⟨i, hi, taskSaving_pos hm⟩

/-- Human labour per unit output at automated fraction `a`, with
unautomated requirement `lH` and residual oversight `r` per automated
unit. -/
def labourPerUnit (lH r a : ℝ) : ℝ :=
  (1 - a) * lH + a * r

/-- Machine services per unit output at automated fraction `a`. -/
def machinePerUnit (mM a : ℝ) : ℝ :=
  a * mM

theorem labour_at_zero (lH r : ℝ) : labourPerUnit lH r 0 = lH := by
  unfold labourPerUnit
  ring

theorem labour_at_one (lH r : ℝ) : labourPerUnit lH r 1 = r := by
  unfold labourPerUnit
  ring

/-- Human labour per unit falls as automation spreads, when residual
oversight is below the unautomated requirement. -/
theorem labour_antitone {lH r a b : ℝ} (hr : r ≤ lH) (hab : a ≤ b) :
    labourPerUnit lH r b ≤ labourPerUnit lH r a := by
  unfold labourPerUnit
  nlinarith [mul_nonneg (sub_nonneg.2 hab) (sub_nonneg.2 hr)]

theorem labour_strictAnti {lH r a b : ℝ} (hr : r < lH) (hab : a < b) :
    labourPerUnit lH r b < labourPerUnit lH r a := by
  unfold labourPerUnit
  nlinarith [mul_pos (sub_pos.2 hab) (sub_pos.2 hr)]

/-- Human labour per unit is zero exactly at full automation with
zero residual oversight. -/
theorem labour_zero_iff {lH r a : ℝ}
    (hlH : 0 < lH) (hr : 0 ≤ r) (ha0 : 0 ≤ a) (ha1 : a ≤ 1) :
    labourPerUnit lH r a = 0 ↔ a = 1 ∧ r = 0 := by
  unfold labourPerUnit
  constructor
  · intro h
    have h1 : 0 ≤ (1 - a) * lH := mul_nonneg (by linarith) hlH.le
    have h2 : 0 ≤ a * r := mul_nonneg ha0 hr
    have h3 : (1 - a) * lH = 0 := by linarith
    have ha : a = 1 := by
      rcases mul_eq_zero.1 h3 with h4 | h4
      · linarith
      · exact absurd h4 hlH.ne'
    refine ⟨ha, ?_⟩
    rw [ha] at h
    simp at h
    exact h
  · rintro ⟨rfl, rfl⟩
    ring

/-- NEGATIVE: full task automation with positive residual oversight
still uses positive human labour. -/
theorem full_automation_residual_labour {lH r : ℝ} (hr : 0 < r) :
    0 < labourPerUnit lH r 1 := by
  rw [labour_at_one]
  exact hr

theorem machine_services_mono {mM a b : ℝ} (hm : 0 ≤ mM) (hab : a ≤ b) :
    machinePerUnit mM a ≤ machinePerUnit mM b := by
  unfold machinePerUnit
  exact mul_le_mul_of_nonneg_right hab hm

/-- Non-vacuity: labour per unit falls from `10` to the residual `1`
at full automation, and reaches `0` only with zero residual. -/
theorem witness_nonvacuous :
    labourPerUnit 10 1 0 = 10 ∧ labourPerUnit 10 1 1 = 1 ∧
      labourPerUnit 10 0 1 = 0 ∧
      0 < totalSaving ({0} : Finset ℕ) (fun _ => 10) (fun _ => 4) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold labourPerUnit; norm_num
  · unfold labourPerUnit; norm_num
  · unfold labourPerUnit; norm_num
  · exact saving_pos_of_strict (s := ({0} : Finset ℕ)) (i := 0)
      (by simp) (by norm_num)


/-- Headline bridge (overlap audit reuse wiring): this stage's headline
is wired to the existing `InputSubstitutionAndComplementarity.compute_labour_threshold`, used here as the proof;
its hypotheses are supplied, not re-derived in this draft. -/
theorem headline_bridge :
    ∀ {ι : Type*} [inst : Fintype ι] [Nonempty ι]
  {sys : InputSubstitutionAndComplementarity.FactorSystem ι} {pLow pHigh : ι → ℝ} {l c : ι},
  (∀ (s : ι), 0 < sys.weight s) →
    0 < sys.budget →
      (∀ (s : ι), 0 < pLow s) →
        (∀ (s : ι), 0 < pHigh s) →
          l ≠ c →
            (∀ (s : ι), s ≠ c → pLow s = pHigh s) →
              pLow c < pHigh c →
                (sys.sigmaSub < 1 →
                    InputSubstitutionAndComplementarity.factorDemand sys pHigh l <
                      InputSubstitutionAndComplementarity.factorDemand sys pLow l) ∧
                  (sys.sigmaSub = 1 →
                      InputSubstitutionAndComplementarity.factorDemand sys pLow l =
                        InputSubstitutionAndComplementarity.factorDemand sys pHigh l) ∧
                    (1 < sys.sigmaSub →
                      InputSubstitutionAndComplementarity.factorDemand sys pLow l <
                        InputSubstitutionAndComplementarity.factorDemand sys pHigh l) :=
  @InputSubstitutionAndComplementarity.compute_labour_threshold
#print axioms HumanMachineTaskSubstitution.headline_bridge

end HumanMachineTaskSubstitution

#print axioms HumanMachineTaskSubstitution.saving_nonneg
#print axioms HumanMachineTaskSubstitution.labour_zero_iff
#print axioms HumanMachineTaskSubstitution.full_automation_residual_labour
#print axioms HumanMachineTaskSubstitution.witness_nonvacuous
