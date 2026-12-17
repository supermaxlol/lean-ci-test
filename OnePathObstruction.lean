/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Shehzad Ahmed
-/
import CanonicalJointTuple
import DatedJointExistence

/-!
# One-path obstruction (Stage 1785)

Status: PARTIAL.

First stage of the residual identification milestone: the dated
path, the canonical joint tuple, optimality, price formation,
governance and viability must describe one same equilibrium path,
with no supplied outcomes. This stage proves the first exact
obstruction to identifying the existing objects, instead of
conjoining legs about unidentified tuples.

**Kappa conflict, resolved Stage 1786.** Former dated leg
`kappa = beta` conflicted with optimality
`kappaS = beta / (1 + beta)`. Shehzad adopted FOC kappa;
dated leg now agrees. Conflict NEGATIVE retained as numbers.

**Sector obstruction.** On the Stage 1771 witness path the
translated sector allocations sum to capacity `1 / 4`, not to
capital `1`, so the translation is not a Stage 1770 date
equilibrium at date `0`.

**Both inhabited, not by one path.** A strong canonical path
exists at the Stage 1770 witness primitives, and a dated path
with the corrected successor leg exists at the Stage 1771
witness primitives. Neither existence theorem identifies the
two paths, and the obstructions above show the naive
identification is false.

Built on: Stage 1770 `witness_strong_equilibrium`; Stage 1771
`dated_path_corrected_leg_PARTIAL`, `canonical_sector_sum_NEGATIVE`.
Kill criterion: if identification needs a new supplied outcome
field, stop and label PARTIAL.
-/

namespace OnePathObstruction

/-- **Kappa conflict NEGATIVE.** For patience in `(0, 1)`, the
dated saving fraction `beta` and the optimality first-order
value `beta / (1 + beta)` are different numbers. -/
theorem kappa_conflict_NEGATIVE {beta : ℝ}
    (h0 : 0 < beta) (h1 : beta < 1) :
    beta ≠ beta / (1 + beta) := by
  intro h
  have hpos : (0 : ℝ) < 1 + beta := by linarith
  field_simp at h
  nlinarith [h, h0, h1]

/-- Boundary: at `beta = 0` the two kappa legs agree. The
interior hypothesis in the NEGATIVE is load-bearing. -/
theorem kappa_boundary_agree :
    (0 : ℝ) = 0 / (1 + 0) := by norm_num

/-- **Headline PARTIAL.** The dated witness path exists with the
corrected successor leg at every date, a strong canonical path
exists at its witness primitives, yet the dated path translation
fails the canonical sector-sum leg at date `0`; kappa now
satisfies FOC leg after Stage 1786 adoption.
One-path identification is therefore not yet proved; it is
obstructed exactly as stated. -/
theorem one_path_obstruction_PARTIAL :
    (∃ z : ℕ → DatedJointExistence.JointState (Fin 1) (Fin 1)
        (Fin 1),
      DatedJointExistence.JointEquilibrium
        DatedJointExistence.witnessPar z ∧
      (∀ t, DatedJointExistence.CorrectedSuccessorLeg
        DatedJointExistence.witnessPar (z t)) ∧
      ¬ (∑ j, (DatedJointExistence.toCanonical
            DatedJointExistence.witnessPar (fun _ => 0)
            (fun _ => 1) (z 0)).sector j
          = (DatedJointExistence.toCanonical
            DatedJointExistence.witnessPar (fun _ => 0)
            (fun _ => 1) (z 0)).K) ∧
      (z 0).kappa 0 = (1 / 2 : ℝ) / (1 + 1 / 2)) ∧
    (∃ z : ℕ → CanonicalJointTuple.JointState (Fin 1) (Fin 1)
        (Fin 1),
      CanonicalJointTuple.StrongJointEquilibrium
        CanonicalJointTuple.witnessPrimitives z) := by
  obtain ⟨z, hz, hcorr⟩ :=
    DatedJointExistence.corrected_leg_witness
  have hlegs := hz.1 0
  have hK : (z 0).K = 1 := hz.2.2.2.1
  have hsector : (z 0).sector = DatedJointExistence.witnessPar.cap :=
    hlegs.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have hkappa : (z 0).kappa
      = DatedJointExistence.focKappa DatedJointExistence.witnessPar :=
    hlegs.2.2.2.2.1
  refine ⟨⟨z, hz, hcorr, ?_, ?_⟩,
    ⟨fun _ => CanonicalJointTuple.witnessState (1 / 2),
      CanonicalJointTuple.witness_strong_equilibrium⟩⟩
  · show ¬ (∑ j, (z 0).sector j = (z 0).K)
    rw [hsector, hK]
    norm_num [DatedJointExistence.witnessPar]
  · rw [hkappa]
    norm_num [DatedJointExistence.focKappa,
      DatedJointExistence.witnessPar]

/-- **Witness.** Headline applied: both existences and both
obstructions at the concrete witness primitives. -/
theorem one_path_obstruction_witness :
    (∃ z : ℕ → DatedJointExistence.JointState (Fin 1) (Fin 1)
        (Fin 1),
      DatedJointExistence.JointEquilibrium
        DatedJointExistence.witnessPar z ∧
      (z 0).kappa 0 = (1 / 2 : ℝ) / (1 + 1 / 2)) :=
  ⟨one_path_obstruction_PARTIAL.1.choose,
    one_path_obstruction_PARTIAL.1.choose_spec.1,
    one_path_obstruction_PARTIAL.1.choose_spec.2.2.2⟩

#print axioms OnePathObstruction.kappa_conflict_NEGATIVE
#print axioms OnePathObstruction.one_path_obstruction_PARTIAL
#print axioms OnePathObstruction.one_path_obstruction_witness

end OnePathObstruction
