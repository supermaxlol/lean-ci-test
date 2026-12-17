/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Shehzad Ahmed
-/
import CanonicalIdentification1793

/-!
# Binding price on same path (Stage 1794)

Status: PARTIAL. At every date of the same dated path, factor
price clearing at that date capital `K_t` exists from
primitives (Stage 1247 clearing composed), with exact regime:
slack price equals unit cost and quantity fits capacity, or
binding price exceeds unit cost, quantity equals total
capacity, every operator at capacity and rent positive.
Complementary slackness is therefore on the same capital path.
Exact obstruction: dated price coordinate is always unit cost,
so in binding regime clearing price is not the dated `p`
coordinate; also clearing wage/`Kc`/sector allocation are
compute-clearing coordinates, not yet identified with dated
wage, `Kc = ∑ cap`, sectorAlloc. Correction required: restate
dated price/wage/compute legs to clearing tuple. No price is
supplied. NEGATIVE: under scarcity demand above capacity, no
clearing exists at unit-cost dated price.
-/

namespace BindingPriceSamePath1794

open DatedJointExistence

variable {I κ J : Type*} [Fintype I] [Fintype κ] [Fintype J]
  [DecidableEq J] [Nonempty I] [Nonempty κ]

omit [Nonempty κ] in
/-- **Headline PARTIAL.** Same dated path; clearing price and
regime at each date capital. -/
theorem binding_price_same_path_PARTIAL
    (par : Primitives I κ J)
    (hbeta : ∀ i, 0 < par.β i) (hA : 0 < par.A)
    (hα : 0 < par.α) (_hα1 : par.α < 1) (hδ : par.δ ≤ 1)
    (hK0 : 0 < par.K0) (hx0 : ∀ i, 0 < par.x0 i)
    (hx0sum : (∑ i, par.x0 i) = 1) (hLbar : 0 < par.Lbar)
    (hγ : 0 < par.γ) (hγ1 : par.γ < 1)
    (huc : 0 < JointComputeFactorChoice.unitCost par.q par.a)
    (hcap : ∀ j, 0 ≤ par.cap j)
    (hcapsum : 0 < ∑ j, par.cap j) :
    ∃ z : ℕ → JointState I κ J, JointEquilibrium par z ∧
      ∀ t, ∃ w r p C cons invG Mh : ℝ, ∃ alloc : J → ℝ,
        EndogenousFactorPriceClearing.FactorPriceClearing
          par.A par.α par.γ (z t).K par.Lbar par.q par.a par.cap
          w r p C cons invG Mh alloc ∧
        0 < C ∧
        ((p = JointComputeFactorChoice.unitCost par.q par.a ∧
            C ≤ ∑ j, par.cap j) ∨
          (JointComputeFactorChoice.unitCost par.q par.a < p ∧
            C = ∑ j, par.cap j ∧ (∀ j, alloc j = par.cap j) ∧
            0 < (p - JointComputeFactorChoice.unitCost par.q par.a)
              * C ∧
            ∀ k, p ≠ (z t).p k)) := by
  obtain ⟨z, hz, -⟩ := dated_path_corrected_leg_PARTIAL par hbeta
    hA hα hδ hK0 hx0 hx0sum
  refine ⟨z, hz, fun t => ?_⟩
  obtain ⟨w, r, p, C, cons, invG, Mh, alloc, hclear, hCpos, hreg⟩ :=
    EndogenousFactorPriceClearing.endogenous_clearing_exists
      par.A par.α par.γ (z t).K par.Lbar par.q par.a par.cap
      hA (hz.1 t).1 hLbar hγ hγ1 huc hcap hcapsum
  refine ⟨w, r, p, C, cons, invG, Mh, alloc, hclear, hCpos, ?_⟩
  rcases hreg with ⟨hp, hCle, -⟩ | ⟨hp, hCeq, halloc, hrent⟩
  · exact Or.inl ⟨hp, hCle⟩
  · refine Or.inr ⟨hp, hCeq, halloc, hrent, fun k hpk => ?_⟩
    have hdated : (z t).p k
        = JointComputeFactorChoice.unitCost par.q par.a :=
      (hz.1 t).2.2.2.2.2.2.2.2.1 k
    rw [hdated] at hpk
    linarith

omit [Fintype I] [Nonempty I] [Nonempty κ] in
/-- **NEGATIVE.** Scarcity: demand at unit cost above capacity
admits no clearing at the dated unit-cost price, same clearing
model. Binding price must move. -/
theorem scarcity_unit_cost_NEGATIVE
    (par : Primitives I κ J)
    (hA : 0 < par.A) {K : ℝ} (hK : 0 < K) (hLbar : 0 < par.Lbar)
    (hγ : 0 < par.γ)
    (hscarcity : (∑ j, par.cap j)
      < FirmOptimalComputeDemand.Cstar par.A par.α par.γ K
          par.Lbar (JointComputeFactorChoice.unitCost par.q par.a))
    (w r C cons invG Mh : ℝ) (alloc : J → ℝ) :
    ¬ EndogenousFactorPriceClearing.FactorPriceClearing
      par.A par.α par.γ K par.Lbar par.q par.a par.cap w r
      (JointComputeFactorChoice.unitCost par.q par.a) C cons invG
      Mh alloc := by
  intro hclear
  have hreg := EndogenousFactorPriceClearing.clearing_regimes
    par.A par.α par.γ K par.Lbar par.q par.a par.cap w r
    (JointComputeFactorChoice.unitCost par.q par.a) C cons invG Mh
    alloc hA hK hLbar hγ hclear
  rcases hreg with ⟨-, -, hCle⟩ | ⟨hlt, -, -, -⟩
  · rw [hclear.firm_optimal] at hCle
    linarith
  · exact lt_irrefl _ hlt

/-- **Witness.** Headline applied at witness primitives. -/
theorem witness_concrete :
    ∃ z : ℕ → JointState (Fin 1) (Fin 1) (Fin 1),
      JointEquilibrium witnessPar z ∧
      ∃ w r p C cons invG Mh : ℝ, ∃ alloc : Fin 1 → ℝ,
        EndogenousFactorPriceClearing.FactorPriceClearing
          witnessPar.A witnessPar.α witnessPar.γ (z 0).K
          witnessPar.Lbar witnessPar.q witnessPar.a witnessPar.cap
          w r p C cons invG Mh alloc ∧ 0 < C := by
  obtain ⟨z, hz, h⟩ := binding_price_same_path_PARTIAL witnessPar
    (fun _ => by norm_num [witnessPar])
    (by norm_num [witnessPar]) (by norm_num [witnessPar])
    (by norm_num [witnessPar]) (by norm_num [witnessPar])
    (by norm_num [witnessPar])
    (fun _ => by norm_num [witnessPar])
    (by simp [witnessPar]) (by norm_num [witnessPar])
    (by norm_num [witnessPar]) (by norm_num [witnessPar])
    (by norm_num [JointComputeFactorChoice.unitCost, witnessPar])
    (fun _ => by norm_num [witnessPar])
    (by norm_num [witnessPar])
  obtain ⟨w, r, p, C, cons, invG, Mh, alloc, hclear, hCpos, -⟩ := h 0
  exact ⟨z, hz, w, r, p, C, cons, invG, Mh, alloc, hclear, hCpos⟩

end BindingPriceSamePath1794

#print axioms BindingPriceSamePath1794.binding_price_same_path_PARTIAL
#print axioms BindingPriceSamePath1794.scarcity_unit_cost_NEGATIVE
#print axioms BindingPriceSamePath1794.witness_concrete
