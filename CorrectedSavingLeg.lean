/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Shehzad Ahmed
-/
import StrongSavingImpossibility

/-!
# Corrected saving leg and required normalisation (Stage 1783)

Status: PARTIAL. Stage 1782 proved the Stage 1771 leg
`sOf = ∑ kappa * x` with `kappa = beta` is impossible in the
interior. The dimensional error is visible: `sOf` is a share
of output invested, `kappa i` a fraction of income saved, and
`x i` an ownership share, not an income share. The owner rule
behind Stage 1117 is a capital successor equation, and that
equation does hold on the dated path at every date.

**Corrected leg.** `CorrectedLeg`:
`(1 - delta) * K + s * (A * K)
  = aggPatience * (1 - delta + alpha * A) * K`,
i.e. next capital equals aggregate patience times gross
return `1 - delta + alpha * A` (rent `alpha * A` at
`Y = A * K`) times capital: the Stage 1117 owner successor
at aggregate patience. It holds for every state satisfying
the Stage 1771 legs, hence on the constructed dated path at
every date, with no new supplied field.

**Required normalisation.** If instead `kappa = c * beta`
(the Stage 1770 proportionality), the original leg
`sOf = ∑ kappa * x` holds iff `c * aggPatience = sOf`. The
level is therefore pinned by the leg itself when
`aggPatience ≠ 0`, and a positive level exists iff
`sOf / aggPatience > 0`. The beta choice `c = 1` is the
interior-impossible special case of Stage 1782. Stage 1786 adopted FOC kappa `beta/(1+beta)`, agent-specific level `1/(1+beta)`, not a common proportional level in general. Adopting the
pinned level is a statement change to 1770/1771 (the
`kappaNorm` primitive must then equal the pinned level times
`∑ beta`), recorded here, not silently made.

**Built on.** Stage 1782 closed form and impossibility;
Stage 1771 dated existence; Stage 1117 owner successor form
through `sOf`.

**NEGATIVE.** A constant supplied share `s` in place of
`sOf` breaks the corrected leg when aggregate patience moves:
at `alpha = 1 / 2`, `A = 2`, `delta = 1 / 2`, `K = 1`, the
leg forces `s = 1 / 8` at `b = 1 / 2` and `s = 3 / 8` at
`b = 3 / 4`, so no one constant satisfies both.

**Witness.** The dated path at witness primitives satisfies
the corrected leg at every date, headline applied.

**Adopted.** The corrected leg is now the canonical 1770
`s_eq` leg and the Stage 1771 dated-path leg, as a listed
statement change. **Not claimed.** Household optimality for
heterogeneous patience beyond aggregate form; binding price
or ballot legs.
-/

namespace CorrectedSavingLeg

open DatedJointExistence

variable {I κ J : Type*} [Fintype I] [Fintype κ] [Fintype J]
  [Nonempty I]

/-- The owner-rule successor leg at aggregate patience. -/
def CorrectedLeg (par : Primitives I κ J)
    (z : JointState I κ J) : Prop :=
  (1 - par.δ) * z.K + z.s * (par.A * z.K)
    = aggPatience par z.x * (1 - par.δ + par.α * par.A) * z.K

omit [Nonempty I] in
/-- The corrected leg holds at every leg-satisfying state. -/
theorem corrected_of_state_legs (par : Primitives I κ J)
    (hA : par.A ≠ 0) {z : JointState I κ J}
    (hz : StateLegs par z) :
    CorrectedLeg par z := by
  unfold CorrectedLeg
  rw [hz.2.2.2.2.2.1,
    StrongSavingImpossibility.sOf_closed_form par hA hz.1.ne']
  field_simp
  ring

/-- **Headline (PARTIAL).** A dated equilibrium path exists
from primitives only and satisfies the corrected leg at
every date. -/
theorem dated_path_corrected_PARTIAL (par : Primitives I κ J)
    (hβ : ∀ i, 0 < par.β i) (hA : 0 < par.A) (hα : 0 < par.α)
    (hδ : par.δ ≤ 1) (hK0 : 0 < par.K0)
    (hx0 : ∀ i, 0 < par.x0 i) (hx0sum : (∑ i, par.x0 i) = 1) :
    ∃ z : ℕ → JointState I κ J, JointEquilibrium par z ∧
      ∀ t, CorrectedLeg par (z t) := by
  obtain ⟨z, hz, -, -, -, -, -⟩ :=
    dated_joint_existence_PARTIAL par hβ hA hα hδ hK0 hx0 hx0sum
  exact ⟨z, hz, fun t =>
    corrected_of_state_legs par hA.ne' (hz.1 t)⟩

/-- **Witness.** Headline applied at concrete primitives. -/
theorem witness_concrete :
    ∃ z : ℕ → JointState (Fin 1) (Fin 1) (Fin 1),
      JointEquilibrium witnessPar z ∧
      ∀ t, CorrectedLeg witnessPar (z t) :=
  dated_path_corrected_PARTIAL witnessPar
    (fun _ => by norm_num [witnessPar])
    (by norm_num [witnessPar]) (by norm_num [witnessPar])
    (by norm_num [witnessPar]) (by norm_num [witnessPar])
    (fun _ => by norm_num [witnessPar]) (by simp [witnessPar])

/-- **NEGATIVE.** No constant supplied share satisfies the
corrected leg at two aggregate-patience values, same model
parameters, dropping the dated-share hypothesis. -/
theorem constant_share_corrected_NEGATIVE :
    ¬ ∃ s : ℝ,
      (1 - 1 / 2 : ℝ) * 1 + s * (2 * 1)
          = (1 / 2) * (1 - 1 / 2 + (1 / 2) * 2) * 1 ∧
      (1 - 1 / 2 : ℝ) * 1 + s * (2 * 1)
          = (3 / 4) * (1 - 1 / 2 + (1 / 2) * 2) * 1 := by
  rintro ⟨s, h1, h2⟩
  norm_num at h1 h2
  linarith

omit [Fintype κ] [Fintype J] [Nonempty I] in
/-- Required normalisation: with `kappa = c * beta`, the
original leg holds iff `c * aggPatience = sOf`. -/
theorem required_normalisation_iff (par : Primitives I κ J)
    (c : ℝ) {z : JointState I κ J} :
    (sOf par z.K z.x = ∑ i, (c * par.β i) * z.x i)
      ↔ sOf par z.K z.x = c * aggPatience par z.x := by
  unfold aggPatience
  rw [Finset.mul_sum]
  constructor <;> intro h
  · rw [h]
    exact Finset.sum_congr rfl fun i _ => by ring
  · rw [h]
    exact Finset.sum_congr rfl fun i _ => by ring

omit [Fintype κ] [Fintype J] [Nonempty I] in
/-- The pinned level is unique when aggregate patience is
non-zero, and positive exactly when `sOf` and aggregate
patience have the same sign. No new supplied field: the
level is read off primitives and state. -/
theorem pinned_level_unique (par : Primitives I κ J)
    {z : JointState I κ J}
    (hb : aggPatience par z.x ≠ 0) {c c' : ℝ}
    (h : sOf par z.K z.x = c * aggPatience par z.x)
    (h' : sOf par z.K z.x = c' * aggPatience par z.x) :
    c = c' := by
  have : c * aggPatience par z.x
      = c' * aggPatience par z.x := by rw [← h, ← h']
  exact mul_right_cancel₀ hb this

omit [Nonempty I] in
/-- Beta level `c = 1` is interior-impossible:
composition with Stage 1782. -/
theorem level_one_impossible_NEGATIVE
    (par : Primitives I κ J) (hA : 0 < par.A)
    (hα : par.α < 1) (hδ : par.δ ≤ 1)
    {z : JointState I κ J} (hz : StateLegs par z)
    (hb : aggPatience par z.x ≤ 1)
    (hb0 : 0 < aggPatience par z.x) :
    ¬ (sOf par z.K z.x
      = ∑ i, ((1 : ℝ) * par.β i) * z.x i) := by
  rw [required_normalisation_iff]
  intro h
  exact StrongSavingImpossibility.interior_no_strong_saving_NEGATIVE par hA hα hδ hz hb hb0
    (by
      unfold StrongSavingLeg
      rw [h, StrongSavingImpossibility.sum_kappa_x par hz]
      ring)

end CorrectedSavingLeg

#print axioms CorrectedSavingLeg.corrected_of_state_legs
#print axioms CorrectedSavingLeg.dated_path_corrected_PARTIAL
#print axioms CorrectedSavingLeg.witness_concrete
#print axioms
  CorrectedSavingLeg.constant_share_corrected_NEGATIVE
#print axioms CorrectedSavingLeg.required_normalisation_iff
#print axioms CorrectedSavingLeg.pinned_level_unique
#print axioms CorrectedSavingLeg.level_one_impossible_NEGATIVE
