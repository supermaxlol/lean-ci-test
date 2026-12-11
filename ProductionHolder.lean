/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import Mathlib
import StationaryHolder
import ModifiedGoldenRule

/-!
# The no-borrowing stationary state with the return from production (Stage 917)

Stage 908 built the stationary state for a given return `R`. Stage 916 derived `R` from
production. This stage joins them.

Let household `i0` be the most patient, with `β_{i0} < 1`. Set capital to
`K* = kstar α A β_{i0}` and the return to `R* = 1 + α A K*^(α - 1)`.

* `rstar_patient`: `β_{i0} R* = 1`.
* `rstar_others`: every other household has `β_i R* ≤ 1`.
* `production_stationary`: all of Stage 908 holds at `(R*, K*)`. Capital clears, the most
  patient household's stationary plan is optimal, and every other household's best plan is to
  consume its grant.

So the stationary ownership pattern under no borrowing is derived with the return set by
the technology, not assumed.

**Not claimed here.** That grants equal any wage from production; ties in top patience;
convergence from other starting wealth.
-/

noncomputable section
open scoped BigOperators
open Finset Filter Topology

namespace ProductionHolder
open ConstrainedEuler StationaryHolder ModifiedGoldenRule

def rstar (α A b : ℝ) : ℝ := 1 + mpk α A (kstar α A b)

theorem rstar_patient (α A b : ℝ) (hα : 0 < α) (hα1 : α < 1) (hA : 0 < A) (hb : 0 < b)
    (hb1 : b < 1) : b * rstar α A b = 1 :=
  golden_rule α A b hα hα1 hA hb hb1

theorem rstar_pos (α A b : ℝ) (hα : 0 < α) (hA : 0 < A) (hb : 0 < b) (hb1 : b < 1) :
    0 < rstar α A b := by
  have := mpk_pos α A (kstar α A b) hα hA (kstar_pos α A b hα hA hb hb1)
  unfold rstar; linarith

theorem rstar_others (α A b β : ℝ) (hα : 0 < α) (hα1 : α < 1) (hA : 0 < A) (hb : 0 < b)
    (hb1 : b < 1) (hle : β ≤ b) : β * rstar α A b ≤ 1 := by
  have hR := rstar_pos α A b hα hA hb hb1
  have := rstar_patient α A b hα hα1 hA hb hb1
  nlinarith

/-- **Stage 908's stationary state, with the return set by production.** -/
theorem production_stationary {I : Type*} [Fintype I] [DecidableEq I] (α A : ℝ) (β : I → ℝ)
    (y : I → ℝ) (i0 : I) (hα : 0 < α) (hα1 : α < 1) (hA : 0 < A) (hβ : ∀ i, 0 < β i)
    (hβ1 : β i0 < 1) (htop : ∀ i, β i ≤ β i0) (hy : ∀ i, 0 < y i) :
    (∑ i, (if i = i0 then kstar α A (β i0) else 0) = kstar α A (β i0)) ∧
    (∀ i, i ≠ i0 → ∀ a : ℕ → ℝ, (∀ t, 0 ≤ a t) →
      (∀ t, 0 < cons (rstar α A (β i0)) (y i) (fun _ => y i) a t) → ∀ T,
      ∑ t ∈ range (T + 1), β i ^ t *
          Real.log (cons (rstar α A (β i0)) (y i) (fun _ => y i) a t) ≤
        ∑ t ∈ range (T + 1), β i ^ t * Real.log (y i)) ∧
    (∀ a : ℕ → ℝ, (∀ t, 0 ≤ a t) →
      (∀ t, 0 < cons (rstar α A (β i0))
        (rstar α A (β i0) * kstar α A (β i0) + y i0) (fun _ => y i0) a t) → ∀ U,
      Tendsto (fun T : ℕ => ∑ t ∈ range T, β i0 ^ t * Real.log (cons (rstar α A (β i0))
        (rstar α A (β i0) * kstar α A (β i0) + y i0) (fun _ => y i0) a t)) atTop (𝓝 U) →
      U ≤ (1 - β i0)⁻¹ *
        Real.log ((rstar α A (β i0) - 1) * kstar α A (β i0) + y i0)) := by
  have hK := kstar_pos α A (β i0) hα hA (hβ i0) hβ1
  have hm := mpk_pos α A (kstar α A (β i0)) hα hA hK
  have hc : 0 < (rstar α A (β i0) - 1) * kstar α A (β i0) + y i0 := by
    unfold rstar
    have := mul_pos hm hK
    have := hy i0
    nlinarith
  exact stationary_ownership β (rstar α A (β i0)) y i0 (kstar α A (β i0)) hβ hβ1
    (rstar_patient α A (β i0) hα hα1 hA (hβ i0) hβ1)
    (fun i => rstar_others α A (β i0) (β i) hα hα1 hA (hβ i0) hβ1 (htop i)) hy hK.le hc

end ProductionHolder

#print axioms ProductionHolder.rstar_patient
#print axioms ProductionHolder.rstar_pos
#print axioms ProductionHolder.rstar_others
#print axioms ProductionHolder.production_stationary
