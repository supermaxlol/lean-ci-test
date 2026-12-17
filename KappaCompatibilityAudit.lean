/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Shehzad Ahmed
-/
import OnePathCapstone

/-!
# Kappa compatibility audit (Stage 1791)

Status: PARTIAL. Priority audit before sector etc.
Old base leg: `kappaS i = c * beta i` with one common `c`,
plus supplied normalisation `sum kappaS = kappaNorm`.
Strong/household leg: `kappaS i = beta i / (1 + beta i)`.
For positive beta, both force `c = 1 / (1 + beta i)` for
every i, hence homogeneous patience. Homogeneous boundary:
`beta i = b`, `c = 1 / (1 + b)`,
`kappaNorm = card I * b / (1 + b)`, derived not supplied.
Decision adopted 2026-12-17: corrected heterogeneous kappa.
Drop common-c proportionality and supplied normalisation;
`kappa_i = beta_i / (1 + beta_i)`. Old obstruction retained
as NEGATIVE. Canonical predicate restated accordingly,
listed change; downstream re-audited.

Same-economy rule audit. Exact primitives/populations/state/
successor/income/price/initial must match before identification:
canonical primitives differ from dated primitives (endowment,
techA/techAc, deltaC, shock, entryCost, sectorTech, floorRule
vs A, alpha, gamma, Lbar, K0, x0, q, a, cap, retainedRate,
floorRate); populations I/G/J vs I/kappa/J only identified by
named translation; canonical state 22 fields vs dated 14;
successor lam-mixing vs pure saveStep; income div*x+endowment
vs x*dividendPool; price normalised/binding vs unit-cost slack
and ph dividend pool; initial canonical path unspecified vs
dated primitive endowment. Kappa correction removes one exact
incompatibility; it does not by itself identify economies.
-/

namespace KappaCompatibilityAudit

open DatedJointExistence

variable {I κ J : Type*} [Fintype I] [Fintype κ] [Fintype J]
  [Nonempty I]

/-- Old common-c proportionality leg, retained for NEGATIVE. -/
def OldKappaLegs {I : Type*} (beta kappaS : I → ℝ) : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ i, kappaS i = c * beta i

omit [Fintype I] [Nonempty I] in
/-- Common c is forced to `1/(1+beta i)` at every agent. -/
theorem common_c_forced {beta : I → ℝ} {c : ℝ}
    (hbeta : ∀ i, 0 < beta i)
    (h : ∀ i, beta i / (1 + beta i) = c * beta i) (i : I) :
    c = 1 / (1 + beta i) := by
  have hi := h i
  have h1 : (1 : ℝ) + beta i ≠ 0 := by
    have := hbeta i; positivity
  field_simp at hi ⊢
  nlinarith [hi, hbeta i]

omit [Fintype I] [Nonempty I] in
/-- FOC plus old proportionality forces homogeneous patience. -/
theorem foc_old_forces_homogeneous {beta : I → ℝ} {c : ℝ}
    (hbeta : ∀ i, 0 < beta i)
    (h : ∀ i, beta i / (1 + beta i) = c * beta i)
    (i j : I) : beta i = beta j := by
  have hi := common_c_forced hbeta h i
  have hj := common_c_forced hbeta h j
  rw [hi] at hj
  have h1 : (1 : ℝ) + beta i ≠ 0 := by
    have := hbeta i; positivity
  have h2 : (1 : ℝ) + beta j ≠ 0 := by
    have := hbeta j; positivity
  field_simp at hj
  linarith

omit [Nonempty I] in
/-- Homogeneous boundary: derived common c and normalisation. -/
theorem homogeneous_boundary {beta : I → ℝ} {b : ℝ}
    (hb : 0 < b) (hbeta : ∀ i, beta i = b) :
    OldKappaLegs beta (fun i => beta i / (1 + beta i)) ∧
    (∑ i, beta i / (1 + beta i))
      = (Fintype.card I : ℝ) * (b / (1 + b)) := by
  constructor
  · refine ⟨1 / (1 + b), by positivity, fun i => ?_⟩
    show beta i / (1 + beta i) = 1 / (1 + b) * beta i
    rw [hbeta i]
    field_simp
  · rw [Finset.sum_congr rfl (g := fun _ => b / (1 + b))
      (fun i _ => by rw [hbeta i])]
    simp [Finset.sum_const, nsmul_eq_mul]

/-- **NEGATIVE old formulation.** Heterogeneous beta `1/2, 1`
admits no kappa satisfying both old proportionality and FOC. -/
theorem heterogeneous_old_kappa_NEGATIVE
    {kappaS : Fin 2 → ℝ}
    (hold : OldKappaLegs ![1 / 2, 1] kappaS)
    (hfoc : ∀ i, kappaS i
      = ![1 / 2, 1] i / (1 + ![1 / 2, 1] i)) : False := by
  obtain ⟨c, -, hprop⟩ := hold
  have heq := foc_old_forces_homogeneous
    (beta := ![1 / 2, 1]) (c := c)
    (fun i => by fin_cases i <;> norm_num)
    (fun i => by rw [← hfoc i, hprop i]) 0 1
  norm_num at heq

/-- **Headline PARTIAL.** Same dated path carries corrected
heterogeneous FOC kappa every date/agent; old leg obstructed. -/
theorem kappa_compatibility_PARTIAL (par : Primitives I κ J)
    (hbeta : ∀ i, 0 < par.β i) (hA : 0 < par.A)
    (hα : 0 < par.α) (hα1 : par.α < 1) (hδ : par.δ ≤ 1)
    (hK0 : 0 < par.K0) (hx0 : ∀ i, 0 < par.x0 i)
    (hx0sum : (∑ i, par.x0 i) = 1) (hLbar : 0 < par.Lbar) :
    ∃ z : ℕ → JointState I κ J, JointEquilibrium par z ∧
      (∀ t i, (z t).kappa i = par.β i / (1 + par.β i)) ∧
      (∀ t, (∑ i, (z t).kappa i)
        = ∑ i, par.β i / (1 + par.β i)) := by
  obtain ⟨z, hz, -, hkap, -, -⟩ :=
    OnePathCapstone.one_path_capstone_PARTIAL par hbeta hA hα hα1
      hδ hK0 hx0 hx0sum hLbar
  exact ⟨z, hz, hkap, fun t =>
    Finset.sum_congr rfl fun i _ => hkap t i⟩

/-- **Witness.** Headline applied; kappa `1/3`. -/
theorem witness_concrete :
    ∃ z : ℕ → JointState (Fin 1) (Fin 1) (Fin 1),
      JointEquilibrium witnessPar z ∧ (z 0).kappa 0 = 1 / 3 := by
  obtain ⟨z, hz, hkap, -⟩ := kappa_compatibility_PARTIAL witnessPar
    (fun _ => by norm_num [witnessPar])
    (by norm_num [witnessPar]) (by norm_num [witnessPar])
    (by norm_num [witnessPar]) (by norm_num [witnessPar])
    (by norm_num [witnessPar])
    (fun _ => by norm_num [witnessPar])
    (by simp [witnessPar]) (by norm_num [witnessPar])
  refine ⟨z, hz, ?_⟩
  rw [hkap 0 0]; norm_num [witnessPar]

end KappaCompatibilityAudit

#print axioms KappaCompatibilityAudit.common_c_forced
#print axioms KappaCompatibilityAudit.foc_old_forces_homogeneous
#print axioms KappaCompatibilityAudit.homogeneous_boundary
#print axioms KappaCompatibilityAudit.heterogeneous_old_kappa_NEGATIVE
#print axioms KappaCompatibilityAudit.kappa_compatibility_PARTIAL
#print axioms KappaCompatibilityAudit.witness_concrete
