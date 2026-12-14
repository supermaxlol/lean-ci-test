/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import ComputationalOwnershipEquilibrium
import ComputeDemandClearing
import CobbDouglasDemand

/-!
# Household compute demand endogenous (Stage 1172)

Stage 1146 supplied the taste share `θ`: each household spent the share `θ` of its
consumption on compute, with `θ ∈ [0, 1]` stated in the header and used nowhere.
This stage derives that share from optimisation. A household with expenditure `e`
chooses goods `g` (price one) and compute `c` (price `p`) to maximise
`(1 - θ) * log g + θ * log c` subject to `g + p * c = e`, where `θ` is now only a
preference weight. The constant spending share of Stage 1146 is recovered as a
theorem at every price, and the quantity demanded, `c = θ * e / p`, is
price-elastic — the content Stage 1146 did not have.

**Supplied:** the preference weight `θ`, the compute price `p`, and the expenditure
path of Stage 1130 (household consumption `con`). **Derived:** goods and compute
demand, the expenditure share, aggregate spending `M t` and aggregate quantity
`M t / p`. Saving and labour remain Stage 1130's (log utility, full depreciation,
fixed labour); household dynamics proper are Wave 4.

* `demand_derived` (headline): for `0 < θ < 1`, `p > 0`, `e > 0` the unique
  optimum is `g = (1 - θ) * e`, `c = θ * e / p`, so spending `p * c = θ * e`.
  Proved from Stage 252's per-good comparison (`CobbDouglasDemand.term_le`,
  `term_lt`), not re-derived.
* `aggregate_spending`: summed over the Stage 1130 households at expenditure
  `con i`, household compute spending is exactly Stage 1146's
  `M t = θ * (1 - α * β) * Yp t` (cited, `spending_derived`), and aggregate
  quantity demanded is `M t / p`. Each household's bundle is optimal when its
  consumption is positive.
* `demand_elasticity`: quantity demand falls strictly in the price while
  spending is invariant — the log case.
* `theta_endogenous_share`: the expenditure share `p * c / e = θ` is derived,
  and any observed share `s ∈ (0, 1)` is rationalised by the preference weight
  `θ = s`. The identification boundary is stated, not hidden: a constant share
  alone cannot distinguish taste from the share it produces.
* `corner_zero_taste`: at `θ = 0` the optimum is `g = e`, `c = 0`, recovering
  Stage 1146's `no_compute_demand` from optimisation rather than arithmetic.
* `corner_full_taste` (NEGATIVE boundary): at `θ = 1` no interior bundle is
  optimal — halving goods consumption always buys more compute and raises
  utility. Interior theory needs `θ < 1`; `θ ∈ [0, 1]` stops being header-only.
* `spending_not_quantity` (NEGATIVE): constant spending does not pin quantity.
  The same spending `θ * e` buys quantities in the inverse price ratio, so any
  stage treating `M` as physical compute misstates it by that ratio.
* `clearing_quantity`: Stage 1133's long-run clearing quantity at unit cost `c`
  is exactly the aggregate household quantity demanded at price `c`
  (`long_run_iff` cited). Stage 1133 took `M` as given; here both `M` and the
  demand curve it clears against are derived. Firm demand for compute as an
  input is Stage 1169, a different buyer; Stage 1174 adds the two.

**Built on.** Stage 252 (`CobbDouglasDemand.term_le`, `term_lt`), Stage 1130
(`Households`, `con`), Stage 1146 (`M`, `spending_derived`, `spending_pos`,
`no_compute_demand`), Stage 1133 (`LongRunEq`, `long_run_iff`).

**Status: PARTIAL.** Intratemporal demand is derived and aggregated, but the
expenditure path, saving and labour are Stage 1130's, the price `p` is supplied
(clearing is Stage 1174), and utility is log with a common `θ`.

**Not claimed.** Any equilibrium, any number about a real economy.
-/

noncomputable section

namespace HouseholdComputeDemand

open scoped BigOperators
open Finset JointHouseholdSaving ComputationalOwnershipEquilibrium

variable {ι : Type*} [Fintype ι] {A α β K0 : ℝ}

/-- Intratemporal utility over goods `g` and compute `c` at preference weight `θ`. -/
def utility (θ g c : ℝ) : ℝ := (1 - θ) * Real.log g + θ * Real.log c

/-- Derived goods demand at expenditure `e`. -/
def goodsDemand (θ e : ℝ) : ℝ := (1 - θ) * e

/-- Derived compute demand at price `p` and expenditure `e`. -/
def computeDemand (θ p e : ℝ) : ℝ := θ * e / p

/-- A household bundle that exhausts expenditure `e` at compute price `p` and is
optimal among strictly positive bundles on the same budget. Corners are stated
separately (`corner_zero_taste`, `corner_full_taste`), since log utility is not
defined by its interior first-order conditions there. -/
structure HouseholdDemand (θ p e g c : ℝ) : Prop where
  budget : g + p * c = e
  g_pos : 0 < g
  c_nonneg : 0 ≤ c
  optimal : ∀ g' c', 0 < g' → 0 < c' → g' + p * c' = e →
    utility θ g' c' ≤ utility θ g c

/-- **Household compute demand is derived.** For an interior preference weight the
unique optimum spends the share `θ` of expenditure on compute at any price, and
the quantity demanded is `θ * e / p`. -/
theorem demand_derived {θ p e : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) (hp : 0 < p)
    (he : 0 < e) :
    HouseholdDemand θ p e (goodsDemand θ e) (computeDemand θ p e) ∧
      0 < computeDemand θ p e ∧ p * computeDemand θ p e = θ * e ∧
      ∀ g' c', 0 < g' → 0 < c' → g' + p * c' = e →
        utility θ (goodsDemand θ e) (computeDemand θ p e) ≤ utility θ g' c' →
        g' = goodsDemand θ e ∧ c' = computeDemand θ p e := by
  have h1θ : 0 < 1 - θ := by linarith
  have hspend : p * computeDemand θ p e = θ * e := by
    have hp' := hp.ne'
    unfold computeDemand
    field_simp
  have hbudget : goodsDemand θ e + p * computeDemand θ p e = e := by
    rw [hspend]; unfold goodsDemand; ring
  have key : ∀ g' c', 0 < g' → 0 < c' → g' + p * c' = e →
      utility θ g' c' ≤ utility θ (goodsDemand θ e) (computeDemand θ p e) ∧
        (g' ≠ goodsDemand θ e ∨ c' ≠ computeDemand θ p e →
          utility θ g' c' < utility θ (goodsDemand θ e) (computeDemand θ p e)) := by
    intro g' c' hg' hc' hbud'
    have hle_g := CobbDouglasDemand.term_le (1 - θ) 1 g' e h1θ one_pos he hg'
    have hle_c := CobbDouglasDemand.term_le θ p c' e hθ0 hp he hc'
    simp only [div_one] at hle_g
    have hsum : g' / e + p * c' / e = 1 := by
      rw [← add_div, hbud']; exact div_self he.ne'
    have heq : utility θ g' c' -
          utility θ (goodsDemand θ e) (computeDemand θ p e) =
        ((1 - θ) * Real.log g' - (1 - θ) * Real.log ((1 - θ) * e)) +
          (θ * Real.log c' - θ * Real.log (θ * e / p)) := by
      unfold utility goodsDemand computeDemand
      ring
    have hrhs : (1 * g' / e - (1 - θ)) + (p * c' / e - θ) = 0 := by
      rw [one_mul]
      linarith [hsum]
    have hutil : utility θ g' c' -
        utility θ (goodsDemand θ e) (computeDemand θ p e) ≤ 0 := by
      rw [heq]
      exact le_trans (add_le_add hle_g hle_c) (le_of_eq hrhs)
    refine ⟨by linarith, fun hne => ?_⟩
    rcases hne with hg | hc
    · have hlt_g := CobbDouglasDemand.term_lt (1 - θ) 1 g' e h1θ one_pos he hg'
        (by simpa [goodsDemand] using hg)
      simp only [div_one] at hlt_g
      have hdiff : utility θ g' c' -
          utility θ (goodsDemand θ e) (computeDemand θ p e) < 0 := by
        rw [heq]
        exact lt_of_lt_of_le (add_lt_add_of_lt_of_le hlt_g hle_c) (le_of_eq hrhs)
      linarith
    · have hlt_c := CobbDouglasDemand.term_lt θ p c' e hθ0 hp he hc'
        (by simpa [computeDemand] using hc)
      have hdiff : utility θ g' c' -
          utility θ (goodsDemand θ e) (computeDemand θ p e) < 0 := by
        rw [heq]
        exact lt_of_lt_of_le (add_lt_add_of_le_of_lt hle_g hlt_c) (le_of_eq hrhs)
      linarith
  refine ⟨⟨hbudget, mul_pos h1θ he, le_of_lt (div_pos (mul_pos hθ0 he) hp),
    fun g' c' hg' hc' hbud' => (key g' c' hg' hc' hbud').1⟩,
    div_pos (mul_pos hθ0 he) hp, hspend, fun g' c' hg' hc' hbud' hge => ?_⟩
  by_cases hg : g' = goodsDemand θ e
  · by_cases hc : c' = computeDemand θ p e
    · exact ⟨hg, hc⟩
    · exact absurd ((key g' c' hg' hc' hbud').2 (Or.inr hc)) (by linarith)
  · exact absurd ((key g' c' hg' hc' hbud').2 (Or.inl hg)) (by linarith)

/-- **Aggregate household demand is Stage 1146's spending, now derived.** At
expenditure `con i` each household optimally spends `θ * con i` on compute;
aggregate spending is `M t = θ * (1 - α * β) * Yp t` and aggregate quantity
demanded at price `p` is `M t / p`. -/
theorem aggregate_spending (hA : 0 < A) (hα : 0 < α) (hβ : 0 < β) (hK0 : 0 < K0)
    {θ p : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) (hp : 0 < p)
    (h : Households ι K0) (t : ℕ) (hcon : ∀ i, 0 < con A α β K0 h i t) :
    (∀ i, HouseholdDemand θ p (con A α β K0 h i t)
        (goodsDemand θ (con A α β K0 h i t))
        (computeDemand θ p (con A α β K0 h i t))) ∧
      ∑ i, p * computeDemand θ p (con A α β K0 h i t) = M A α β K0 θ h t ∧
      ∑ i, computeDemand θ p (con A α β K0 h i t) = M A α β K0 θ h t / p ∧
      M A α β K0 θ h t = θ * (1 - α * β) * Yp A α β K0 t := by
  have hspend : ∀ i, p * computeDemand θ p (con A α β K0 h i t)
      = θ * con A α β K0 h i t :=
    fun i => (demand_derived hθ0 hθ1 hp (hcon i)).2.2.1
  refine ⟨fun i => (demand_derived hθ0 hθ1 hp (hcon i)).1, ?_, ?_,
    spending_derived hA hα hβ hK0 θ h t⟩
  · rw [Finset.sum_congr rfl (fun i _ => hspend i)]
    unfold M
    rw [Finset.mul_sum]
  · have : ∀ i, computeDemand θ p (con A α β K0 h i t)
        = (θ * con A α β K0 h i t) / p := fun i => rfl
    rw [Finset.sum_congr rfl (fun i _ => this i), ← Finset.sum_div, ← Finset.mul_sum]
    rfl

/-- Quantity demand falls strictly in the price; spending does not move. -/
theorem demand_elasticity {θ e p₁ p₂ : ℝ} (hθ : 0 < θ) (he : 0 < e)
    (hp₁ : 0 < p₁) (hp₂ : 0 < p₂) (hlt : p₁ < p₂) :
    computeDemand θ p₂ e < computeDemand θ p₁ e ∧
      p₁ * computeDemand θ p₁ e = p₂ * computeDemand θ p₂ e := by
  have hpos : 0 < θ * e := mul_pos hθ he
  refine ⟨?_, ?_⟩
  · unfold computeDemand
    rw [div_lt_div_iff₀ hp₂ hp₁]
    nlinarith [mul_pos hpos (sub_pos.mpr hlt)]
  · have hp₁' := hp₁.ne'
    have hp₂' := hp₂.ne'
    unfold computeDemand
    field_simp

/-- The expenditure share is derived, and any interior observed share is
rationalised by setting the preference weight equal to it. -/
theorem theta_endogenous_share {θ p e : ℝ} (hp : 0 < p) (he : 0 < e) :
    p * computeDemand θ p e / e = θ ∧
      ∀ s : ℝ, 0 < s → s < 1 → p * computeDemand s p e / e = s := by
  have hp' := hp.ne'
  have he' := he.ne'
  constructor
  · unfold computeDemand
    field_simp
  · intro s _ _
    unfold computeDemand
    field_simp

/-- **Zero taste corner.** At `θ = 0` the optimum spends everything on goods,
and aggregate compute demand and spending are zero — Stage 1146's
`no_compute_demand`, recovered from optimisation. -/
theorem corner_zero_taste (hA : 0 < A) (hα : 0 < α) (hβ : 0 < β) (hK0 : 0 < K0)
    {p e : ℝ} (hp : 0 < p) (he : 0 < e) (h : Households ι K0) (t : ℕ) :
    HouseholdDemand 0 p e e 0 ∧ M A α β K0 0 h t = 0 ∧
      ∑ i, computeDemand 0 p (con A α β K0 h i t) = 0 := by
  refine ⟨⟨by ring, he, le_rfl, fun g' c' hg' hc' hbud' => ?_⟩,
    no_compute_demand hA hα hβ hK0 h t, by simp [computeDemand]⟩
  have hg'le : g' ≤ e := by nlinarith [mul_pos hp hc']
  unfold utility
  simp only [sub_zero, one_mul, zero_mul, add_zero]
  exact Real.log_le_log hg' hg'le

/-- **NEGATIVE boundary: full taste has no interior optimum.** At `θ = 1` every
interior feasible bundle is beaten by halving goods consumption and spending the
proceeds on compute. The supremum is approached as `g → 0`, never attained, so
interior demand theory requires `θ < 1`. -/
theorem corner_full_taste {p e g c : ℝ} (hp : 0 < p) (hg : 0 < g) (hc : 0 < c)
    (hbud : g + p * c = e) : ¬ HouseholdDemand 1 p e g c := by
  intro hdem
  have hbeat := hdem.optimal (g / 2) (c + g / (2 * p)) (by linarith)
    (by positivity) (by have hp' := hp.ne'; field_simp; linarith)
  have hgt : c < c + g / (2 * p) := by
    have : 0 < g / (2 * p) := by positivity
    linarith
  unfold utility at hbeat
  simp only [sub_self, zero_mul, one_mul, zero_add] at hbeat
  exact absurd hbeat (not_le_of_gt (Real.log_lt_log hc hgt))

/-- **NEGATIVE: spending is not quantity.** The same spending buys quantities in
the inverse price ratio; treating `M` as physical compute misstates the quantity
by exactly that ratio. -/
theorem spending_not_quantity {θ e p₁ p₂ : ℝ} (hθ : 0 < θ) (he : 0 < e)
    (hp₁ : 0 < p₁) (hp₂ : 0 < p₂) (hne : p₁ ≠ p₂) :
    p₁ * computeDemand θ p₁ e = p₂ * computeDemand θ p₂ e ∧
      computeDemand θ p₁ e ≠ computeDemand θ p₂ e ∧
      computeDemand θ p₁ e / computeDemand θ p₂ e = p₂ / p₁ := by
  have hpos : 0 < θ * e := mul_pos hθ he
  have hp₁' := hp₁.ne'
  have hp₂' := hp₂.ne'
  have hpos' := hpos.ne'
  refine ⟨by unfold computeDemand; field_simp, ?_, by unfold computeDemand; field_simp⟩
  intro heq
  unfold computeDemand at heq
  rw [div_eq_div_iff hp₁.ne' hp₂.ne'] at heq
  apply hne
  have : θ * e * p₂ = θ * e * p₁ := by linarith [heq]
  exact (mul_left_cancel₀ hpos.ne' this).symm

/-- **Clearing quantity is aggregate household demand.** Stage 1133's long-run
equilibrium quantity at unit cost `c` equals the quantity households demand at
price `c`, with spending derived rather than given. -/
theorem clearing_quantity (hA : 0 < A) (hα : 0 < α) (hβ : 0 < β) (hK0 : 0 < K0)
    (hαβ : α * β < 1) {θ c p Q : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) (hc : 0 < c)
    (h : Households ι K0) (t : ℕ) (hcon : ∀ i, 0 < con A α β K0 h i t) :
    ComputeDemandClearing.LongRunEq c (M A α β K0 θ h t) p Q ↔
      p = c ∧ Q = ∑ i, computeDemand θ c (con A α β K0 h i t) := by
  have hM : 0 < M A α β K0 θ h t := spending_pos hA hα hβ hαβ hK0 hθ0 h t
  rw [ComputeDemandClearing.long_run_iff hc hM]
  constructor
  · rintro ⟨hp, hQ⟩
    exact ⟨hp, by rw [hQ, (aggregate_spending hA hα hβ hK0 hθ0 hθ1 hc h t hcon).2.2.1]⟩
  · rintro ⟨hp, hQ⟩
    exact ⟨hp, by rw [hQ, (aggregate_spending hA hα hβ hK0 hθ0 hθ1 hc h t hcon).2.2.1]⟩

end HouseholdComputeDemand

end

#print axioms HouseholdComputeDemand.demand_derived
#print axioms HouseholdComputeDemand.aggregate_spending
#print axioms HouseholdComputeDemand.demand_elasticity
#print axioms HouseholdComputeDemand.theta_endogenous_share
#print axioms HouseholdComputeDemand.corner_zero_taste
#print axioms HouseholdComputeDemand.corner_full_taste
#print axioms HouseholdComputeDemand.spending_not_quantity
#print axioms HouseholdComputeDemand.clearing_quantity
