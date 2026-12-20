/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Shehzad Ahmed
-/
import CorrectedSavingLeg

/-!
# Household optimality derived on dated path (Stage 1786)

Status: PARTIAL. Shehzad adopted FOC kappa `beta/(1+beta)`
(2026-12-17), listed statement change in Stage 1771/1772:
formerly `kappa = beta`. This stage derives that fraction
from log-utility choice, on the same dated path: income
`m i + w` (hours normalised one in translation), consumption
`(1-kappa) income`, saving `kappa income` globally maximises
`log c + beta log (R a)` over `c+a=income`, any gross return
`R>0`. No supplied outcome: kappa, income, path derived.
Not claimed: infinite-horizon Euler/TVC identification,
heterogeneous returns, labour choice.
-/

namespace HouseholdOptimalityDerived

open DatedJointExistence

variable {I κ J : Type*} [Fintype I] [Fintype κ] [Fintype J]
  [Nonempty I]

/-- Log-choice optimum: saving fraction is FOC value. -/
theorem log_optimum {beta Y R c a : ℝ}
    (hbeta : 0 < beta) (hY : 0 < Y) (hR : 0 < R)
    (hc : 0 < c) (ha : 0 < a) (hbud : c + a = Y) :
    Real.log c + beta * Real.log (R * a)
      ≤ Real.log (Y / (1 + beta))
        + beta * Real.log (R * (beta * Y / (1 + beta))) := by
  have h1b : (0:ℝ) < 1 + beta := by linarith
  have hcstar : 0 < Y / (1 + beta) := div_pos hY h1b
  have hastar : 0 < beta * Y / (1 + beta) :=
    div_pos (mul_pos hbeta hY) h1b
  have h1 := Real.log_le_sub_one_of_pos (div_pos hc hcstar)
  have h2 := Real.log_le_sub_one_of_pos (div_pos ha hastar)
  rw [Real.log_div hc.ne' hcstar.ne'] at h1
  rw [Real.log_div ha.ne' hastar.ne'] at h2
  have e1 : c / (Y / (1 + beta)) = (1 + beta) * c / Y := by
    field_simp
  have e2 : a / (beta * Y / (1 + beta))
      = (1 + beta) * a / (beta * Y) := by
    field_simp
  rw [e1] at h1
  rw [e2] at h2
  have hRlog : Real.log (R * a)
      = Real.log R + Real.log a :=
    Real.log_mul hR.ne' ha.ne'
  have hRlog' : Real.log (R * (beta * Y / (1 + beta)))
      = Real.log R + Real.log (beta * Y / (1 + beta)) :=
    Real.log_mul hR.ne' hastar.ne'
  rw [hRlog, hRlog']
  have hsum : (1 + beta) * c / Y
      + beta * ((1 + beta) * a / (beta * Y)) = 1 + beta := by
    field_simp
    linarith [hbud]
  linarith [h1, mul_le_mul_of_nonneg_left h2 hbeta.le, hsum]

/-- **Headline PARTIAL.** Same dated path: corrected leg and
household log optimum at FOC kappa every date/agent. -/
theorem household_optimality_same_path_PARTIAL
    (par : Primitives I κ J)
    (hbeta : ∀ i, 0 < par.β i) (hA : 0 < par.A)
    (hα : 0 < par.α) (hα1 : par.α < 1) (hδ : par.δ ≤ 1)
    (hK0 : 0 < par.K0) (hx0 : ∀ i, 0 < par.x0 i)
    (hx0sum : (∑ i, par.x0 i) = 1) (hLbar : 0 < par.Lbar) :
    ∃ z : ℕ → JointState I κ J, JointEquilibrium par z ∧
      (∀ t, CorrectedSuccessorLeg par (z t)) ∧
      ∀ t i R, 0 < R → ∀ c a, 0 < c → 0 < a →
        c + a = (z t).m i + (z t).w →
        Real.log c + par.β i * Real.log (R * a)
          ≤ Real.log ((1 - (z t).kappa i)
              * ((z t).m i + (z t).w))
            + par.β i * Real.log
              (R * ((z t).kappa i * ((z t).m i + (z t).w))) := by
  obtain ⟨z, hz, hcorr⟩ := dated_path_corrected_leg_PARTIAL par
    hbeta hA hα hδ hK0 hx0 hx0sum
  refine ⟨z, hz, hcorr, fun t i R hR c a hc ha hbud => ?_⟩
  have hlegs := hz.1 t
  have hY : 0 < (z t).m i + (z t).w := by
    have hm : 0 ≤ (z t).m i := by
      rw [hlegs.2.2.2.2.2.2.1 i]
      unfold dividendPool
      exact mul_nonneg (hlegs.2.1 i).le
        (mul_nonneg hα.le (mul_pos hA hlegs.1).le)
    have hw : 0 < (z t).w := by
      rw [hlegs.2.2.2.2.2.2.2.1]
      exact div_pos (mul_pos (by linarith)
        (mul_pos hA hlegs.1)) hLbar
    linarith
  have hkap : (z t).kappa i = par.β i / (1 + par.β i) := by
    rw [hlegs.2.2.2.2.1]; rfl
  have hopt := log_optimum (hbeta i) hY hR hc ha hbud
  rw [hkap]
  have e1 : (1 - par.β i / (1 + par.β i))
        * ((z t).m i + (z t).w)
      = ((z t).m i + (z t).w) / (1 + par.β i) := by
    have hb : (1:ℝ) + par.β i ≠ 0 := by
      have hbi := hbeta i; positivity
    rw [eq_div_iff hb]
    field_simp
    ring
  have e2 : par.β i / (1 + par.β i)
        * ((z t).m i + (z t).w)
      = par.β i * ((z t).m i + (z t).w) / (1 + par.β i) := by
    ring
  rw [e1, e2]
  exact hopt

/-- **Witness.** Headline applied at witness primitives. -/
theorem witness_concrete :
    ∃ z : ℕ → JointState (Fin 1) (Fin 1) (Fin 1),
      JointEquilibrium witnessPar z ∧
      ∀ t, (z t).kappa 0 = 1 / 3 := by
  obtain ⟨z, hz, -, -⟩ :=
    household_optimality_same_path_PARTIAL witnessPar
      (fun _ => by norm_num [witnessPar])
      (by norm_num [witnessPar]) (by norm_num [witnessPar])
      (by norm_num [witnessPar]) (by norm_num [witnessPar])
      (by norm_num [witnessPar])
      (fun _ => by norm_num [witnessPar])
      (by simp [witnessPar]) (by norm_num [witnessPar])
  refine ⟨z, hz, fun t => ?_⟩
  rw [(hz.1 t).2.2.2.2.1]
  norm_num [focKappa, witnessPar]

/-- **NEGATIVE (numeric boundary).** At beta=0 the stated interior
saving point is not optimal in the log formula. This does not negate
the headline; a same-model dropped-hypothesis NEGATIVE is OPEN. -/
theorem zero_beta_interior_NEGATIVE :
    ¬ (Real.log (1/2 : ℝ) + 0 * Real.log (1 * (1/2 : ℝ))
      ≥ Real.log (1 : ℝ) + 0 * Real.log (1 * (0 : ℝ))) := by
  have hlog : Real.log (1/2 : ℝ) < 0 :=
    Real.log_neg (by norm_num) (by norm_num)
  simpa using not_le.mpr hlog

end HouseholdOptimalityDerived

#print axioms HouseholdOptimalityDerived.log_optimum
#print axioms HouseholdOptimalityDerived.household_optimality_same_path_PARTIAL
#print axioms HouseholdOptimalityDerived.witness_concrete
#print axioms HouseholdOptimalityDerived.zero_beta_interior_NEGATIVE
