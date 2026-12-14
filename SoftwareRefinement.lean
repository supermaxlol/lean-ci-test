/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import Mathlib
import FinancingClaims
import GovernanceComparison

/-!
# A refinement proof for a software implementation (Stage 1097)

The priority waterfall of Stage 1067 is a specification. Here a tail-recursive implementation,
the kind a program would run, is proved to compute exactly the same payments. A rational-number
implementation of the mixed payout rule of Stage 1088 is proved to agree with the real-number
specification.

* `wfImpl_eq`: the accumulator implementation equals the specification on every input.
* `wfImpl_sum`, `wfImpl_senior`: the implementation inherits the specification's guarantees:
  it pays `min P (∑ claims)` and pays a senior claim in full before anything junior.
* `wf_example`: a run on concrete numbers, checked by the kernel.
* `mixQ_refines`: the rational payout rule, cast to the reals, is the real rule.

**Built on earlier stages.** Stage 1067 (`waterfall`, `waterfall_sum`, `senior_first`) and
Stage 1088 (`mix`). The runtime worker in `runtime/` is tested against retained controls, not
proved; this stage proves refinement for the two functions named here only.

**Not claimed here.** Correctness of a compiler, of the Python adapter, or of any code not stated.
-/

open scoped BigOperators

namespace SoftwareRefinement

open FinancingClaims

/-- Tail-recursive waterfall with an accumulator. -/
def wfAcc : ℕ → List ℕ → List ℕ → List ℕ
  | _, [], acc => acc.reverse
  | P, c :: cs, acc => wfAcc (P - min P c) cs (min P c :: acc)

def wfImpl (P : ℕ) (cs : List ℕ) : List ℕ := wfAcc P cs []

theorem wfAcc_eq (P : ℕ) (cs acc : List ℕ) : wfAcc P cs acc = acc.reverse ++ waterfall P cs := by
  induction cs generalizing P acc with
  | nil => simp [wfAcc, waterfall]
  | cons c cs ih => simp [wfAcc, waterfall, ih]

theorem wfImpl_eq (P : ℕ) (cs : List ℕ) : wfImpl P cs = waterfall P cs := by
  simp [wfImpl, wfAcc_eq]

theorem wfImpl_sum (P : ℕ) (cs : List ℕ) : (wfImpl P cs).sum = min P cs.sum := by
  rw [wfImpl_eq, waterfall_sum]

theorem wfImpl_senior (P c : ℕ) (cs : List ℕ) (h : min P c < c) :
    wfImpl (P - min P c) cs = List.replicate cs.length 0 := by
  rw [wfImpl_eq, senior_first P c cs h]

theorem wf_example : wfImpl 10 [4, 5, 3] = [4, 5, 1] := by decide

variable {ι : Type*} [Fintype ι]

/-- The mixed payout rule over the rationals. -/
def mixQ (μ T : ℚ) (x : ι → ℚ) (i : ι) : ℚ := (1 - μ) * T * x i + μ * T / Fintype.card ι

theorem mixQ_refines (μ T : ℚ) (x : ι → ℚ) (i : ι) :
    ((mixQ μ T x i : ℚ) : ℝ) = GovernanceComparison.mix (μ : ℝ) (T : ℝ) (fun j => (x j : ℝ)) i := by
  unfold mixQ GovernanceComparison.mix; push_cast; ring

end SoftwareRefinement

#print axioms SoftwareRefinement.wfAcc_eq
#print axioms SoftwareRefinement.wfImpl_eq
#print axioms SoftwareRefinement.wfImpl_sum
#print axioms SoftwareRefinement.wfImpl_senior
#print axioms SoftwareRefinement.wf_example
#print axioms SoftwareRefinement.mixQ_refines
