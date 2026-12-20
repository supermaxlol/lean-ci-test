/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Shehzad Ahmed
-/
import FirmPriceSamePath

/-!
# Governance on same path (Stage 1788)

Status: PARTIAL. Ballot equals derived ownership shares,
retained/floor/ESC coordinates at rule rates, ballot-weighted
income payoff, all on same dated path. Not claimed: voting
equilibrium menu selection, contestability cap on shares,
grant financing.
-/

namespace GovernanceSamePath

open DatedJointExistence

variable {I κ J : Type*} [Fintype I] [Fintype κ] [Fintype J]
  [Nonempty I]

omit [Nonempty I] in
/-- Governance legs for any dated equilibrium path. -/
theorem governance_legs (par : Primitives I κ J)
    {z : ℕ → JointState I κ J} (hz : JointEquilibrium par z) :
    ∀ t, (z t).ballot = (z t).x ∧
      (∑ i, (z t).ballot i) = 1 ∧
      (z t).retained
        = par.retainedRate * dividendPool par (z t).K ∧
      (z t).floor = par.floorRate ∧
      (∑ i, (z t).esc i) = (z t).retained ∧
      (∑ i, (z t).ballot i * ((z t).m i + (z t).w))
        = (∑ i, (z t).x i * (z t).m i) + (z t).w := by
  intro t
  have h := hz.1 t
  refine ⟨h.2.2.2.1, by rw [h.2.2.2.1]; exact h.2.2.1,
    h.2.2.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.2.2.1, ?_, ?_⟩
  · calc (∑ i, (z t).esc i)
        = ∑ i, (z t).x i * (z t).retained :=
          Finset.sum_congr rfl fun i _ =>
            h.2.2.2.2.2.2.2.2.2.2.2.2.1 i
      _ = (∑ i, (z t).x i) * (z t).retained := by
          rw [Finset.sum_mul]
      _ = (z t).retained := by rw [h.2.2.1, one_mul]
  · rw [h.2.2.2.1]
    calc (∑ i, (z t).x i * ((z t).m i + (z t).w))
        = ∑ i, ((z t).x i * (z t).m i + (z t).x i * (z t).w) :=
          Finset.sum_congr rfl fun i _ => by ring
      _ = (∑ i, (z t).x i * (z t).m i)
            + ∑ i, (z t).x i * (z t).w :=
          Finset.sum_add_distrib
      _ = (∑ i, (z t).x i * (z t).m i) + (z t).w := by
          rw [← Finset.sum_mul, h.2.2.1, one_mul]

/-- **Headline PARTIAL.** Existence path with governance legs. -/
theorem governance_same_path_PARTIAL (par : Primitives I κ J)
    (hbeta : ∀ i, 0 < par.β i) (hA : 0 < par.A)
    (hα : 0 < par.α) (hα1 : par.α < 1) (hδ : par.δ ≤ 1)
    (hK0 : 0 < par.K0) (hx0 : ∀ i, 0 < par.x0 i)
    (hx0sum : (∑ i, par.x0 i) = 1) (hLbar : 0 < par.Lbar) :
    ∃ z : ℕ → JointState I κ J, JointEquilibrium par z ∧
      ∀ t, (z t).ballot = (z t).x ∧
        (∑ i, (z t).esc i) = (z t).retained := by
  obtain ⟨z, hz, -⟩ := FirmPriceSamePath.firm_price_same_path_PARTIAL
    par hbeta hA hα hα1 hδ hK0 hx0 hx0sum hLbar
  exact ⟨z, hz, fun t =>
    ⟨(governance_legs par hz t).1,
      (governance_legs par hz t).2.2.2.2.1⟩⟩

/-- **Witness.** Headline applied; ballot date 0 is one. -/
theorem witness_concrete :
    ∃ z : ℕ → JointState (Fin 1) (Fin 1) (Fin 1),
      JointEquilibrium witnessPar z ∧ (z 0).ballot 0 = 1 := by
  obtain ⟨z, hz, h⟩ := governance_same_path_PARTIAL witnessPar
    (fun _ => by norm_num [witnessPar])
    (by norm_num [witnessPar]) (by norm_num [witnessPar])
    (by norm_num [witnessPar]) (by norm_num [witnessPar])
    (by norm_num [witnessPar])
    (fun _ => by norm_num [witnessPar])
    (by simp [witnessPar]) (by norm_num [witnessPar])
  exact ⟨z, hz, by rw [(h 0).1, hz.2.2.2.2]; rfl⟩

/-- **NEGATIVE (numeric boundary).** The stated floor arithmetic
exceeds output at floor rate two. This does not negate the headline;
a same-model dropped-hypothesis NEGATIVE is OPEN. -/
theorem floor_rate_NEGATIVE :
    ¬ (2:ℝ) * (2 * 1) ≤ 2 * 1 := by norm_num

end GovernanceSamePath

#print axioms GovernanceSamePath.governance_legs
#print axioms GovernanceSamePath.governance_same_path_PARTIAL
#print axioms GovernanceSamePath.witness_concrete
#print axioms GovernanceSamePath.floor_rate_NEGATIVE
