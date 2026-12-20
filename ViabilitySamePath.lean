/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Shehzad Ahmed
-/
import GovernanceSamePath

/-!
# Viability on same path (Stage 1789)

Status: PARTIAL. Positive capital and shares simplex read off
the dated path fields, corrected successor every date on same
path. No viability-kernel invariance is derived. Not claimed: full viability kernel
V-infinity for institutional coordinates, boundedness/TVC
when growth factor exceeds one.
-/

namespace ViabilitySamePath

open DatedJointExistence

variable {I κ J : Type*} [Fintype I] [Fintype κ] [Fintype J]
  [Nonempty I]

omit [Nonempty I] in
/-- Viability legs for any dated equilibrium path. -/
theorem viability_legs (par : Primitives I κ J)
    {z : ℕ → JointState I κ J} (hz : JointEquilibrium par z) :
    ∀ t, 0 < (z t).K ∧ (∀ i, 0 < (z t).x i) ∧
      (∑ i, (z t).x i) = 1 ∧
      (z (t + 1)).K = (1 - par.δ) * (z t).K
        + (z t).s * (par.A * (z t).K) := by
  intro t
  have h := hz.1 t
  exact ⟨h.1, h.2.1, h.2.2.1, hz.2.1 t⟩

omit [Nonempty I] in
/-- Successor capital positive from primitives: viability
invariance, no kernel-selected start. -/
theorem successor_positive (par : Primitives I κ J)
    (_hbeta : ∀ i, 0 < par.β i) (_hA : 0 < par.A)
    (_hα : 0 < par.α) (_hδ : par.δ ≤ 1)
    {z : ℕ → JointState I κ J} (hz : JointEquilibrium par z)
    (t : ℕ) : 0 < (z (t + 1)).K := by
  have h := hz.1 (t + 1)
  exact h.1

/-- **Headline PARTIAL.** Same path viable every date. -/
theorem viability_same_path_PARTIAL (par : Primitives I κ J)
    (hbeta : ∀ i, 0 < par.β i) (hA : 0 < par.A)
    (hα : 0 < par.α) (_hα1 : par.α < 1) (hδ : par.δ ≤ 1)
    (hK0 : 0 < par.K0) (hx0 : ∀ i, 0 < par.x0 i)
    (hx0sum : (∑ i, par.x0 i) = 1) (_hLbar : 0 < par.Lbar) :
    ∃ z : ℕ → JointState I κ J, JointEquilibrium par z ∧
      (∀ t, CorrectedSuccessorLeg par (z t)) ∧
      ∀ t, 0 < (z t).K ∧ (∑ i, (z t).x i) = 1 := by
  obtain ⟨z, hz, hcorr⟩ := dated_path_corrected_leg_PARTIAL par
    hbeta hA hα hδ hK0 hx0 hx0sum
  exact ⟨z, hz, hcorr, fun t =>
    ⟨(viability_legs par hz t).1,
      (viability_legs par hz t).2.2.1⟩⟩

/-- **Witness.** Headline applied at witness primitives. -/
theorem witness_concrete :
    ∃ z : ℕ → JointState (Fin 1) (Fin 1) (Fin 1),
      JointEquilibrium witnessPar z ∧ ∀ t, 0 < (z t).K := by
  obtain ⟨z, hz, -, h⟩ := viability_same_path_PARTIAL witnessPar
    (fun _ => by norm_num [witnessPar])
    (by norm_num [witnessPar]) (by norm_num [witnessPar])
    (by norm_num [witnessPar]) (by norm_num [witnessPar])
    (by norm_num [witnessPar])
    (fun _ => by norm_num [witnessPar])
    (by simp [witnessPar]) (by norm_num [witnessPar])
  exact ⟨z, hz, fun t => (h t).1⟩

/-- **NEGATIVE (numeric boundary).** The stated successor factor
is not positive at depreciation three. This does not negate the
headline; a same-model dropped-hypothesis NEGATIVE is OPEN. -/
theorem depreciation_NEGATIVE :
    ¬ (0:ℝ) < (1/2) * (1 - 3 + (1/2) * 2) * 1 := by
  norm_num

end ViabilitySamePath

#print axioms ViabilitySamePath.viability_legs
#print axioms ViabilitySamePath.successor_positive
#print axioms ViabilitySamePath.viability_same_path_PARTIAL
#print axioms ViabilitySamePath.witness_concrete
#print axioms ViabilitySamePath.depreciation_NEGATIVE
