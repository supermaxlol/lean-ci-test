/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Shehzad Ahmed
-/
import DatedJointExistence

/-!
# Strong saving leg impossibility and boundary (Stage 1782)

Status: NEGATIVE-bounded. The Stage 1771 `StrongSavingLeg`,
`sOf = ∑ i, beta i * x i` (beta leg; state kappa is FOC since Stage 1786), cannot hold at any date of any dated joint equilibrium
under interior primitives. This is an impossibility theorem,
not a missing construction.

**Why.** With `Y = A * K`, the Stage 1117 share form
`sOf = alpha * b - (1 - b) * (1 - delta) * K / (A * K)`,
`b = aggPatience`, loses its capital dependence:
`sOf = alpha * b - (1 - b) * (1 - delta) / A`. The leg
`sOf = b` is then exactly
`(1 - alpha) * b + (1 - b) * (1 - delta) / A = 0`.
For `alpha < 1` and `b > 0` the first term is positive and,
for `b <= 1`, `delta <= 1`, `A > 0`, the second is
non-negative. No dated path, however constructed, satisfies
the leg in the interior. Existence of a path satisfying
`StrongSavingLeg` at every date under interior primitives is
therefore false as stated, and no supplied field can repair
it without changing the leg or the primitives.

**Boundary, exact.** Under `0 <= alpha <= 1`, `0 <= b <= 1`,
`delta <= 1`, `A > 0`, the leg holds iff
`(alpha = 1 or b = 0) and (b = 1 or delta = 1)`. The witness
path at `alpha = delta = 1`, `beta = 1 / 2` satisfies the leg
at every date, so the boundary is inhabited, not vacuous.

**Built on.** Stage 1771 `dated_joint_existence_PARTIAL`,
`StrongSavingLeg`, `aggPatience_pos`, `constant_share_NEGATIVE`
(Stage 1117 composed there).

**Supplied vs derived.** Primitives as in Stage 1771, no new
field. The impossibility, boundary characterisation and
boundary path are derived. Changing the leg itself is
Stage 1783; this stage does not change any statement.

**NEGATIVE.** `interior_no_strong_saving_NEGATIVE` is the
headline: dropping the named hypothesis `alpha < 1` (with
`delta = 1`) makes the leg hold, by the boundary witness, so
the hypothesis is load-bearing in the same model.

**Not claimed.** Canonical 1770 equilibrium existence; the
corrected owner-rule leg (1783); any interior path satisfying
the leg as stated, which is disproved here.
-/

namespace StrongSavingImpossibility

open DatedJointExistence

variable {I κ J : Type*} [Fintype I] [Fintype κ] [Fintype J]
  [Nonempty I]

omit [Fintype κ] [Fintype J] [Nonempty I] in
/-- Closed form: at `Y = A * K` the dated share is independent
of capital. -/
theorem sOf_closed_form (par : Primitives I κ J)
    (hA : par.A ≠ 0) {K : ℝ} (hK : K ≠ 0) (x : I → ℝ) :
    sOf par K x = par.α * aggPatience par x
      - (1 - aggPatience par x) * (1 - par.δ) / par.A := by
  unfold sOf
  field_simp

omit [Nonempty I] in
/-- Beta-leg sum equals aggregate patience. State kappa is
now FOC (Stage 1786); StrongSavingLeg is the beta leg. -/
theorem sum_kappa_x (par : Primitives I κ J)
    {z : JointState I κ J} (_hz : StateLegs par z) :
    (∑ i, par.β i * z.x i) = aggPatience par z.x := by
  unfold aggPatience
  exact Finset.sum_congr rfl fun i _ => mul_comm _ _

omit [Nonempty I] in
/-- The leg, exactly: two non-negative interior terms sum to
zero. -/
theorem strong_iff (par : Primitives I κ J)
    (hA : par.A ≠ 0) {z : JointState I κ J}
    (hz : StateLegs par z) :
    StrongSavingLeg par z ↔
      (1 - par.α) * aggPatience par z.x
        + (1 - aggPatience par z.x) * (1 - par.δ) / par.A
        = 0 := by
  unfold StrongSavingLeg
  rw [sOf_closed_form par hA hz.1.ne', sum_kappa_x par hz]
  constructor <;> intro h <;> linarith

omit [Nonempty I] in
/-- **Headline NEGATIVE.** Interior primitives: no state
satisfying the legs satisfies `StrongSavingLeg`. -/
theorem interior_no_strong_saving_NEGATIVE
    (par : Primitives I κ J) (hA : 0 < par.A)
    (hα : par.α < 1) (hδ : par.δ ≤ 1)
    {z : JointState I κ J} (hz : StateLegs par z)
    (hb : aggPatience par z.x ≤ 1)
    (hb0 : 0 < aggPatience par z.x) :
    ¬ StrongSavingLeg par z := by
  rw [strong_iff par hA.ne' hz]
  have h1 : 0 < (1 - par.α) * aggPatience par z.x :=
    mul_pos (by linarith) hb0
  have h2 : 0 ≤ (1 - aggPatience par z.x) * (1 - par.δ)
      / par.A :=
    div_nonneg (mul_nonneg (by linarith) (by linarith)) hA.le
  intro h
  linarith

/-- No dated equilibrium path satisfies the leg at any date,
under interior primitives with patience in `(0, 1)`. -/
theorem dated_path_no_strong_saving_NEGATIVE
    (par : Primitives I κ J) (hA : 0 < par.A)
    (hα : par.α < 1) (hδ : par.δ ≤ 1)
    (hβ : ∀ i, 0 < par.β i) (hβ1 : ∀ i, par.β i < 1)
    {z : ℕ → JointState I κ J} (hz : JointEquilibrium par z) :
    ∀ t, ¬ StrongSavingLeg par (z t) := by
  intro t
  have hlegs := hz.1 t
  have hb0 : 0 < aggPatience par (z t).x :=
    aggPatience_pos par hβ hlegs.2.1
  have hb : aggPatience par (z t).x ≤ 1 := by
    unfold aggPatience
    calc (∑ i, (z t).x i * par.β i)
        ≤ ∑ i, (z t).x i * 1 :=
          Finset.sum_le_sum fun i _ =>
            mul_le_mul_of_nonneg_left (hβ1 i).le
              (hlegs.2.1 i).le
      _ = 1 := by simpa using hlegs.2.2.1
  exact interior_no_strong_saving_NEGATIVE par hA hα hδ
    hlegs hb hb0

omit [Nonempty I] in
/-- Exact boundary characterisation under sign ranges. -/
theorem strong_boundary_iff (par : Primitives I κ J)
    (hA : 0 < par.A) (_hα0 : 0 ≤ par.α) (hα1 : par.α ≤ 1)
    (hδ : par.δ ≤ 1) {z : JointState I κ J}
    (hz : StateLegs par z)
    (hb0 : 0 ≤ aggPatience par z.x)
    (hb : aggPatience par z.x ≤ 1) :
    StrongSavingLeg par z ↔
      (par.α = 1 ∨ aggPatience par z.x = 0)
        ∧ (aggPatience par z.x = 1 ∨ par.δ = 1) := by
  rw [strong_iff par hA.ne' hz]
  have h1 : 0 ≤ (1 - par.α) * aggPatience par z.x :=
    mul_nonneg (by linarith) hb0
  have h2 : 0 ≤ (1 - aggPatience par z.x) * (1 - par.δ)
      / par.A :=
    div_nonneg (mul_nonneg (by linarith) (by linarith)) hA.le
  constructor
  · intro h
    have e1 : (1 - par.α) * aggPatience par z.x = 0 := by
      linarith
    have e2 : (1 - aggPatience par z.x) * (1 - par.δ)
        / par.A = 0 := by linarith
    constructor
    · rcases mul_eq_zero.mp e1 with h' | h'
      · left; linarith
      · right; exact h'
    · have e2' : (1 - aggPatience par z.x) * (1 - par.δ)
          = 0 := by
        exact (div_eq_zero_iff.mp e2).resolve_right hA.ne'
      rcases mul_eq_zero.mp e2' with h' | h'
      · left; linarith
      · right; linarith
  · rintro ⟨hα' | hb', hb'' | hδ'⟩
    · simp [hα', hb'']
    · simp [hα', hδ']
    · rw [hb'] at hb''
      norm_num at hb''
    · simp [hb', hδ']

/-- Boundary witness primitives: `alpha = delta = 1`. -/
noncomputable def boundaryPar :
    Primitives (Fin 1) (Fin 1) (Fin 1) where
  β := fun _ => 1 / 2
  A := 2
  α := 1
  γ := 1 / 2
  δ := 1
  lam := 1
  Lbar := 1
  K0 := 1
  x0 := fun _ => 1
  q := fun _ => 1
  a := fun _ => 1
  cap := fun _ => 1 / 4
  retainedRate := 1 / 4
  floorRate := 1 / 8

/-- **Witness.** At boundary primitives a dated equilibrium
path exists and satisfies `StrongSavingLeg` at every date.
Dropping `alpha < 1` therefore breaks the headline NEGATIVE
in the same model. -/
theorem boundary_path_strong_witness :
    ∃ z : ℕ → JointState (Fin 1) (Fin 1) (Fin 1),
      JointEquilibrium boundaryPar z ∧
      ∀ t, StrongSavingLeg boundaryPar (z t) := by
  obtain ⟨z, hz, -, -, -, -, -⟩ := dated_joint_existence_PARTIAL
    boundaryPar (fun _ => by norm_num [boundaryPar])
    (by norm_num [boundaryPar]) (by norm_num [boundaryPar])
    (by norm_num [boundaryPar]) (by norm_num [boundaryPar])
    (fun _ => by norm_num [boundaryPar]) (by simp [boundaryPar])
  refine ⟨z, hz, fun t => ?_⟩
  rw [strong_boundary_iff boundaryPar (by norm_num [boundaryPar])
    (by norm_num [boundaryPar]) (by norm_num [boundaryPar])
    (by norm_num [boundaryPar]) (hz.1 t)
    (aggPatience_pos boundaryPar
      (fun _ => by norm_num [boundaryPar]) (hz.1 t).2.1).le ?_]
  · exact ⟨Or.inl rfl, Or.inr rfl⟩
  · unfold aggPatience
    have hsum := (hz.1 t).2.2.1
    simp only [Finset.univ_unique, Fin.default_eq_zero,
      Finset.sum_singleton] at hsum ⊢
    simp only [boundaryPar]
    linarith [(hz.1 t).2.1 0]

/-- Composition: the Stage 1117 constant-share NEGATIVE,
through Stage 1771, beside the impossibility above. A
constant share and the strong leg are distinct obstructions;
neither repairs the other. -/
theorem constant_share_beside_impossibility
    {α s β δ K1 Y1 r1 K2 Y2 r2 : ℝ} (hβ1 : β < 1)
    (hδ1 : δ < 1) (hY1 : 0 < Y1) (hY2 : 0 < Y2)
    (h1 : r1 * K1 = α * Y1) (h2 : r2 * K2 = α * Y2)
    (hne : K1 / Y1 ≠ K2 / Y2) :
    ¬ (s * Y1 + (1 - δ) * K1 = β * (1 - δ + r1) * K1 ∧
      s * Y2 + (1 - δ) * K2 = β * (1 - δ + r2) * K2) :=
  constant_share_NEGATIVE hβ1 hδ1 hY1 hY2 h1 h2 hne

end StrongSavingImpossibility

#print axioms StrongSavingImpossibility.sOf_closed_form
#print axioms StrongSavingImpossibility.strong_iff
#print axioms
  StrongSavingImpossibility.interior_no_strong_saving_NEGATIVE
#print axioms
  StrongSavingImpossibility.dated_path_no_strong_saving_NEGATIVE
#print axioms StrongSavingImpossibility.strong_boundary_iff
#print axioms
  StrongSavingImpossibility.boundary_path_strong_witness
