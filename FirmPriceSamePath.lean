/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Shehzad Ahmed
-/
import HouseholdOptimalityDerived

/-!
# Firm optimality and price legs same path (Stage 1787)

Status: PARTIAL. On same dated path as Stage 1786, firm labour
choice `L` maximising `Y*(L/Lbar)^(1-alpha)-w*L` is `Lbar` at
derived wage, profit dividend pool `alpha*Y`, ownership price
`ph=dividendPool`, yield one, compute price unit-cost slack leg.
Not claimed: binding compute price on this path (Stage 1773
tuple not identified), sector sum (obstructed Stage 1785).
-/

namespace FirmPriceSamePath

open DatedJointExistence

variable {I κ J : Type*} [Fintype I] [Fintype κ] [Fintype J]
  [Nonempty I]

/-- Firm labour optimum at derived wage, global. -/
theorem firm_labour_optimum {Y alpha Lbar L : ℝ}
    (hY : 0 < Y) (halpha : 0 < alpha) (halpha1 : alpha < 1)
    (hLbar : 0 < Lbar) (hL : 0 ≤ L) :
    Y * (L / Lbar) ^ (1 - alpha)
        - ((1 - alpha) * Y / Lbar) * L
      ≤ alpha * Y := by
  have hx : 0 ≤ L / Lbar := div_nonneg hL hLbar.le
  have h := Real.geom_mean_le_arith_mean2_weighted
    (show (0:ℝ) ≤ 1 - alpha by linarith) halpha.le hx
    zero_le_one (by ring : (1 - alpha) + alpha = 1)
  rw [Real.one_rpow, mul_one] at h
  have hYh := mul_le_mul_of_nonneg_left h hY.le
  have e : Y * ((1 - alpha) * (L / Lbar) + alpha * 1)
      - ((1 - alpha) * Y / Lbar) * L = alpha * Y := by
    field_simp; ring
  linarith

/-- **Headline PARTIAL.** Same path: household stage path,
firm optimum, wage/dividend/ph/yield legs every date. -/
theorem firm_price_same_path_PARTIAL (par : Primitives I κ J)
    (hbeta : ∀ i, 0 < par.β i) (hA : 0 < par.A)
    (hα : 0 < par.α) (hα1 : par.α < 1) (hδ : par.δ ≤ 1)
    (hK0 : 0 < par.K0) (hx0 : ∀ i, 0 < par.x0 i)
    (hx0sum : (∑ i, par.x0 i) = 1) (hLbar : 0 < par.Lbar) :
    ∃ z : ℕ → JointState I κ J, JointEquilibrium par z ∧
      ∀ t, (∀ L, 0 ≤ L →
        (par.A * (z t).K) * (L / par.Lbar) ^ (1 - par.α)
            - (z t).w * L ≤ par.α * (par.A * (z t).K)) ∧
        (z t).w * par.Lbar = (1 - par.α) * (par.A * (z t).K) ∧
        (z t).ph = dividendPool par (z t).K ∧
        0 < (z t).ph ∧
        dividendPool par (z t).K / (z t).ph = 1 ∧
        ∀ k, (z t).p k
          = JointComputeFactorChoice.unitCost par.q par.a := by
  obtain ⟨z, hz, -, -⟩ :=
    HouseholdOptimalityDerived.household_optimality_same_path_PARTIAL
      par hbeta hA hα hα1 hδ hK0 hx0 hx0sum hLbar
  refine ⟨z, hz, fun t => ?_⟩
  have hlegs := hz.1 t
  have hY : 0 < par.A * (z t).K := mul_pos hA hlegs.1
  have hw : (z t).w = (1 - par.α) * (par.A * (z t).K)
      / par.Lbar := hlegs.2.2.2.2.2.2.2.1
  have hph : (z t).ph = dividendPool par (z t).K :=
    hlegs.2.2.2.2.2.2.2.2.2.1
  have hphpos : 0 < (z t).ph := by
    rw [hph]; unfold dividendPool; positivity
  have hfirm : ∀ L, 0 ≤ L →
      (par.A * (z t).K) * (L / par.Lbar) ^ (1 - par.α)
          - (z t).w * L ≤ par.α * (par.A * (z t).K) := by
    intro L hL
    rw [hw]
    exact firm_labour_optimum hY hα hα1 hLbar hL
  refine ⟨hfirm, by rw [hw]; field_simp, hph, hphpos,
    by rw [← hph]; exact div_self hphpos.ne',
    fun k => hlegs.2.2.2.2.2.2.2.2.1 k⟩

/-- **Witness.** Headline applied, ph at date 0 is 1. -/
theorem witness_concrete :
    ∃ z : ℕ → JointState (Fin 1) (Fin 1) (Fin 1),
      JointEquilibrium witnessPar z ∧ (z 0).ph = 1 := by
  obtain ⟨z, hz, h⟩ := firm_price_same_path_PARTIAL witnessPar
    (fun _ => by norm_num [witnessPar])
    (by norm_num [witnessPar]) (by norm_num [witnessPar])
    (by norm_num [witnessPar]) (by norm_num [witnessPar])
    (by norm_num [witnessPar])
    (fun _ => by norm_num [witnessPar])
    (by simp [witnessPar]) (by norm_num [witnessPar])
  refine ⟨z, hz, ?_⟩
  rw [(h 0).2.2.1, hz.2.2.2.1]
  norm_num [dividendPool, witnessPar]

/-- **NEGATIVE (numeric boundary).** At alpha=1 the stated labour
optimum is not unique in the profit formula. This does not negate
the headline; a same-model dropped-hypothesis NEGATIVE is OPEN. -/
theorem alpha_one_not_unique_NEGATIVE :
    ¬ ∀ L : ℝ, 0 ≤ L →
      (2:ℝ) * (L / 1) ^ (1 - (1:ℝ)) - 0 * L ≤ 1 * 2
        → L = 1 := by
  intro h
  have := h 2 (by norm_num) (by norm_num)
  norm_num at this

end FirmPriceSamePath

#print axioms FirmPriceSamePath.firm_labour_optimum
#print axioms FirmPriceSamePath.firm_price_same_path_PARTIAL
#print axioms FirmPriceSamePath.witness_concrete
#print axioms FirmPriceSamePath.alpha_one_not_unique_NEGATIVE
