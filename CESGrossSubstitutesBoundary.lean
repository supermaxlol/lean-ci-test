import IntegratedMonetaryFX

/-!
# Stage 870: Endogenous Gross Substitutes from CES Preferences and the Sharp `σ = 1` Uniqueness Boundary

Closes the preference-foundation open item left by Stage 842 (`GrossSubstitutes`) and Stage 848
(`IntegratedMonetaryFX`) in `docs/ROADMAP.md`: Stages 842 and 848 assumed `GrossSubstitutes.GrossSub`
and `GrossSubstitutes.Homog` directly on an abstract aggregate excess-demand map `z` without deriving
them from explicit household utility maximisation.

Here we derive the entire chain endogenously from explicit heterogeneous CES utility primitives over
arbitrary finite commodity/asset spaces `S` and arbitrary finite household sets `I`, and establish
the exact `σ = 1` threshold:

1. **Primitive CES preference optimality (`cesDemand_optimal`):** for every `σ > 0`, `α > 0`, `p > 0`,
   and positive income `m > 0`, the unified closed-form demand
   `cesDemand α σ p m k = m * (α k ^ σ * p k ^ (-σ)) / ∑ s, α s ^ σ * p s ^ (1 - σ)`
   strictly clears the budget (`∑ k, p k * x k = m`), stays strictly positive, and **globally maximises**
   the primitive CES utility (`∑ s, α s * log (x s)` at `σ = 1`, `(σ / (σ - 1)) * ∑ s, α s * (x s)^((σ-1)/σ)`
   for `σ ≠ 1`) over every strictly positive affordable bundle.
2. **Endogenous homogeneity and Walras' law (`cesExcess_homog`, `cesExcess_walras`):** aggregate
   excess demand `cesExcess ω α σ` satisfies `GrossSubstitutes.Homog` and Walras' law for all `σ_i > 0`.
3. **Endogenous strict gross substitutes for `σ_i ≥ 1` (`cesExcess_grossSub_of_ge_one`):** whenever
   every household has elasticity `1 ≤ σ i` (Cobb–Douglas `σ = 1` and all elastic CES `σ > 1`, even
   heterogeneous across households), `GrossSubstitutes.GrossSub (cesExcess ω α σ)` is derived directly
   from household preferences.
4. **Global uniqueness on `PFin` from preferences (`ces_unique_equilibrium_on_PFin`):** composing
   with Stage 848 (`IntegratedMonetaryFX.integrated_gross_substitutes`), any two strictly positive
   equilibria on `PFin D G J d₀` of a heterogeneous `σ_i ≥ 1` CES economy are identically equal.
5. **Exact sharp `σ < 1` boundary (failure of gross substitutes + 3-equilibrium multiplicity):**
   - `ces_below_one_fails_grossSub`: for **every** `σ ∈ (0, 1)`, there is an explicit strictly positive
     2-good CES household whose excess demand violates `GrossSubstitutes.GrossSub`.
   - `ces_below_one_three_equilibria`: at `σ = 1 / 3` (`α = (64, 1)` vs `(1, 64)`, `ω = (1, 1/104)`
     vs `(1/104, 1)`), the 2-household 2-good CES exchange economy has **three distinct strictly
     positive normalised equilibria** `(1/2, 1/2)`, `(1/9, 8/9)`, and `(8/9, 1/9)` on the unit simplex.

Not claimed: deriving gross substitutes outside the `σ ≥ 1` CES / Cobb–Douglas class (as proved here,
gross substitutes fails for every `σ < 1` and uniqueness itself fails by `σ = 1/3`).
-/

noncomputable section
open scoped BigOperators
open Set Filter Topology
open GrossSubstitutes IntegratedOwnershipEconomy IntegratedMonetaryFX

namespace CESGrossSubstitutesBoundary

section CESPrimitives

variable {S : Type*} [Fintype S]

/-- Primitive CES utility function with weights `α > 0` and elasticity of substitution `σ > 0`
(Cobb–Douglas log utility at `σ = 1`, power CES utility for `σ ≠ 1`). -/
def cesUtil (α : S → ℝ) (σ : ℝ) (x : S → ℝ) : ℝ :=
  if σ = 1 then ∑ s, α s * Real.log (x s)
  else (σ / (σ - 1)) * ∑ s, α s * (x s) ^ ((σ - 1) / σ)

/-- Unified closed-form CES Marshallian demand for all `σ > 0` (including `σ = 1`). -/
def cesDemand (α : S → ℝ) (σ : ℝ) (p : S → ℝ) (m : ℝ) (k : S) : ℝ :=
  m * (α k ^ σ * p k ^ (-σ)) / ∑ s, α s ^ σ * p s ^ (1 - σ)

/-- Concavity tangent inequality for `(σ / (σ - 1)) * x ^ ((σ - 1) / σ)` valid for EVERY
`σ > 0, σ ≠ 1` and ALL `x, y > 0`. -/
theorem rpow_tangent_le {σ : ℝ} (hσ : 0 < σ) (hσ1 : σ ≠ 1) {x y : ℝ}
    (hx : 0 < x) (hy : 0 < y) :
    (σ / (σ - 1)) * (y ^ ((σ - 1) / σ) - x ^ ((σ - 1) / σ)) ≤ x ^ (-1 / σ) * (y - x) := by
  have hσsub : σ - 1 ≠ 0 := sub_ne_zero.mpr hσ1
  set ρ : ℝ := (σ - 1) / σ
  have hρ_mul : (σ / (σ - 1)) * ρ = 1 := by simp only [ρ]; field_simp [hσ.ne', hσsub]
  have hρ_sub : ρ - 1 = -1 / σ := by simp only [ρ]; field_simp [hσ.ne']; ring
  set t : ℝ := y / x
  have ht : 0 < t := div_pos hy hx
  let f : ℝ → ℝ := fun z => (σ / (σ - 1)) * (z ^ ρ - 1) - (z - 1)
  have hf_deriv : ∀ z : ℝ, 0 < z → HasDerivAt f (z ^ (-1 / σ) - 1) z := fun z hz => by
    have hpow : HasDerivAt (fun u : ℝ => u ^ ρ) (ρ * z ^ (ρ - 1)) z :=
      Real.hasDerivAt_rpow_const (Or.inl hz.ne')
    have h1 : HasDerivAt (fun u : ℝ => (σ / (σ - 1)) * (u ^ ρ - 1))
        ((σ / (σ - 1)) * (ρ * z ^ (ρ - 1))) z :=
      (hpow.sub_const 1).const_mul (σ / (σ - 1))
    have h2 : HasDerivAt (fun u : ℝ => u - 1) 1 z := (hasDerivAt_id z).sub_const 1
    have h3 := h1.sub h2
    have hcoeff : (σ / (σ - 1)) * (ρ * z ^ (ρ - 1)) - 1 = z ^ (-1 / σ) - 1 := by
      rw [← mul_assoc, hρ_mul, one_mul, hρ_sub]
    rwa [hcoeff] at h3
  have hf_le_zero : f t ≤ 0 := by
    have hf1 : f 1 = 0 := by simp [f]
    rcases le_total t 1 with ht1 | ht1
    · have hmono : MonotoneOn f (Icc t 1) := by
        refine monotoneOn_of_hasDerivWithinAt_nonneg (f' := fun z => z ^ (-1 / σ) - 1)
          (convex_Icc t 1) ?_ ?_ ?_
        · intro z hz
          exact (hf_deriv z (lt_of_lt_of_le ht hz.1)).continuousAt.continuousWithinAt
        · intro z hz
          exact (hf_deriv z (lt_of_lt_of_le ht (interior_subset hz).1)).hasDerivWithinAt
        · intro z hz
          have hz0 : 0 < z := lt_of_lt_of_le ht (interior_subset hz).1
          have hz1 : z ≤ 1 := (interior_subset hz).2
          have hge1 : (1 : ℝ) ≤ z ^ (-1 / σ) := by
            have hinv : z ^ (-1 / σ) = (z ^ (1 / σ))⁻¹ := by
              rw [show (-1 / σ : ℝ) = -(1 / σ) by ring, Real.rpow_neg hz0.le]
            rw [hinv, one_le_inv₀ (Real.rpow_pos_of_pos hz0 _)]
            exact Real.rpow_le_one hz0.le hz1 (div_nonneg zero_le_one hσ.le)
          linarith
      rw [← hf1]
      exact hmono ⟨le_rfl, ht1⟩ ⟨ht1, le_rfl⟩ ht1
    · have hanti : AntitoneOn f (Icc 1 t) := by
        refine antitoneOn_of_hasDerivWithinAt_nonpos (f' := fun z => z ^ (-1 / σ) - 1)
          (convex_Icc 1 t) ?_ ?_ ?_
        · intro z hz
          exact (hf_deriv z (lt_of_lt_of_le one_pos hz.1)).continuousAt.continuousWithinAt
        · intro z hz
          exact (hf_deriv z (lt_of_lt_of_le one_pos (interior_subset hz).1)).hasDerivWithinAt
        · intro z hz
          have hz1 : 1 ≤ z := (interior_subset hz).1
          have hz0 : 0 < z := lt_of_lt_of_le one_pos hz1
          have hle1 : z ^ (-1 / σ) ≤ 1 := by
            have hinv : z ^ (-1 / σ) = (z ^ (1 / σ))⁻¹ := by
              rw [show (-1 / σ : ℝ) = -(1 / σ) by ring, Real.rpow_neg hz0.le]
            rw [hinv, inv_le_one₀ (Real.rpow_pos_of_pos hz0 _)]
            exact Real.one_le_rpow hz1 (div_nonneg zero_le_one hσ.le)
          linarith
      rw [← hf1]
      exact hanti ⟨le_rfl, ht1⟩ ⟨ht1, le_rfl⟩ ht1
  have hxρ_pos : 0 < x ^ ρ := Real.rpow_pos_of_pos hx ρ
  have hmul : x ^ ρ * f t ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hxρ_pos.le hf_le_zero
  have hy_eq : y ^ ρ = x ^ ρ * t ^ ρ := by
    rw [← Real.mul_rpow hx.le ht.le]
    congr 1
    simp only [t]
    field_simp [hx.ne']
  have hxr_eq : x ^ (-1 / σ) * (y - x) = x ^ ρ * (t - 1) := by
    have hx_add : x ^ (-1 / σ) * x = x ^ ρ := by
      calc x ^ (-1 / σ) * x = x ^ (-1 / σ) * x ^ (1 : ℝ) := by rw [Real.rpow_one]
        _ = x ^ (-1 / σ + 1) := (Real.rpow_add hx _ _).symm
        _ = x ^ ρ := by congr 1; simp only [ρ]; field_simp [hσ.ne']; ring
    have hyt : y - x = x * (t - 1) := by simp only [t]; field_simp [hx.ne']
    rw [hyt, ← mul_assoc, hx_add]
  have hdiff : (σ / (σ - 1)) * (y ^ ρ - x ^ ρ) - x ^ (-1 / σ) * (y - x) = x ^ ρ * f t := by
    rw [hy_eq, hxr_eq]
    simp only [f]
    ring
  linarith

theorem cesDemand_denom_pos [Nonempty S] {α p : S → ℝ} (hα : ∀ s, 0 < α s)
    (hp : ∀ s, 0 < p s) (σ : ℝ) :
    0 < ∑ s, α s ^ σ * p s ^ (1 - σ) :=
  Finset.sum_pos (fun s _ => mul_pos (Real.rpow_pos_of_pos (hα s) σ)
    (Real.rpow_pos_of_pos (hp s) (1 - σ))) Finset.univ_nonempty

theorem cesDemand_pos [Nonempty S] {α p : S → ℝ} (hα : ∀ s, 0 < α s) (hp : ∀ s, 0 < p s)
    {m : ℝ} (hm : 0 < m) (σ : ℝ) (k : S) :
    0 < cesDemand α σ p m k :=
  div_pos (mul_pos hm (mul_pos (Real.rpow_pos_of_pos (hα k) σ)
    (Real.rpow_pos_of_pos (hp k) (-σ)))) (cesDemand_denom_pos hα hp σ)

theorem cesDemand_budget [Nonempty S] {α p : S → ℝ} (hα : ∀ s, 0 < α s) (hp : ∀ s, 0 < p s)
    (σ m : ℝ) :
    ∑ k, p k * cesDemand α σ p m k = m := by
  set D : ℝ := ∑ s, α s ^ σ * p s ^ (1 - σ)
  have hD : 0 < D := cesDemand_denom_pos hα hp σ
  have hterm : ∀ k : S, p k * cesDemand α σ p m k =
      (m / D) * (α k ^ σ * p k ^ (1 - σ)) := fun k => by
    unfold cesDemand
    have hpow : p k * p k ^ (-σ) = p k ^ (1 - σ) := by
      calc p k * p k ^ (-σ) = p k ^ (1 : ℝ) * p k ^ (-σ) := by rw [Real.rpow_one]
        _ = p k ^ (1 + -σ) := (Real.rpow_add (hp k) _ _).symm
        _ = p k ^ (1 - σ) := by rw [sub_eq_add_neg]
    calc p k * (m * (α k ^ σ * p k ^ (-σ)) / D)
        = (m / D) * (α k ^ σ * (p k * p k ^ (-σ))) := by ring
      _ = (m / D) * (α k ^ σ * p k ^ (1 - σ)) := by rw [hpow]
  rw [Finset.sum_congr rfl (fun k _ => hterm k), ← Finset.mul_sum]
  change (m / D) * D = m
  exact div_mul_cancel₀ m hD.ne'

/-- **Primitive CES global optimality:** for every `σ > 0`, `α > 0`, `p > 0`, and `m > 0`,
`cesDemand α σ p m` globally maximises `cesUtil α σ` over all strictly positive affordable bundles. -/
theorem cesDemand_optimal [Nonempty S] {α p : S → ℝ} (hα : ∀ s, 0 < α s) (hp : ∀ s, 0 < p s)
    {σ m : ℝ} (hσ : 0 < σ) (hm : 0 < m)
    {x' : S → ℝ} (hx' : ∀ s, 0 < x' s) (hbud' : ∑ s, p s * x' s ≤ m) :
    cesUtil α σ x' ≤ cesUtil α σ (cesDemand α σ p m) := by
  set x := cesDemand α σ p m
  have hx : ∀ s, 0 < x s := cesDemand_pos hα hp hm σ
  have hbud : ∑ s, p s * x s = m := cesDemand_budget hα hp σ m
  set D : ℝ := ∑ s, α s ^ σ * p s ^ (1 - σ)
  have hD : 0 < D := cesDemand_denom_pos hα hp σ
  set C : ℝ := m / D
  have hC : 0 < C := div_pos hm hD
  by_cases hσ1 : σ = 1
  · subst hσ1
    simp only [cesUtil, ite_true]
    have hx_eq : ∀ k, x k = C * (α k / p k) := fun k => by
      simp only [x, cesDemand, C, D, Real.rpow_one, Real.rpow_neg_one]
      ring
    have hstep : ∀ k, α k * Real.log (x' k) - α k * Real.log (x k) ≤
        (1 / C) * (p k * x' k - p k * x k) := fun k => by
      have hlog : Real.log (x' k) - Real.log (x k) ≤ (x' k - x k) / x k := by
        rw [← Real.log_div (hx' k).ne' (hx k).ne']
        have h1 := Real.log_le_sub_one_of_pos (div_pos (hx' k) (hx k))
        have h2 : x' k / x k - 1 = (x' k - x k) / x k := by rw [sub_div, div_self (hx k).ne']
        linarith
      have hmul := mul_le_mul_of_nonneg_left hlog (hα k).le
      have hEq : α k * ((x' k - x k) / x k) = (1 / C) * (p k * x' k - p k * x k) := by
        rw [hx_eq k]
        field_simp [hC.ne', (hα k).ne', (hp k).ne']
      linarith
    have hsum := Finset.sum_le_sum (fun k (_ : k ∈ Finset.univ) => hstep k)
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib, hbud] at hsum
    have hneg : (1 / C) * (∑ k, p k * x' k - m) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (div_nonneg zero_le_one hC.le) (by linarith)
    linarith
  · simp only [cesUtil, hσ1, ite_false]
    have hlam_pos : 0 < C ^ (-1 / σ) := Real.rpow_pos_of_pos hC (-1 / σ)
    have hfoc : ∀ k, α k * (x k) ^ (-1 / σ) = C ^ (-1 / σ) * p k := fun k => by
      have hx_eq : x k = C * (α k ^ σ * p k ^ (-σ)) := by
        simp only [x, cesDemand, C, D]; ring
      rw [hx_eq, Real.mul_rpow hC.le (mul_pos (Real.rpow_pos_of_pos (hα k) σ)
        (Real.rpow_pos_of_pos (hp k) (-σ))).le,
        Real.mul_rpow (Real.rpow_pos_of_pos (hα k) σ).le (Real.rpow_pos_of_pos (hp k) (-σ)).le,
        ← Real.rpow_mul (hα k).le, ← Real.rpow_mul (hp k).le]
      have h1 : σ * (-1 / σ) = -1 := by field_simp [hσ.ne']
      have h2 : -σ * (-1 / σ) = 1 := by field_simp [hσ.ne']
      rw [h1, h2, Real.rpow_neg_one, Real.rpow_one]
      field_simp [(hα k).ne']
    have hstep : ∀ k, (σ / (σ - 1)) * (α k * (x' k) ^ ((σ - 1) / σ) - α k * (x k) ^ ((σ - 1) / σ))
        ≤ C ^ (-1 / σ) * (p k * x' k - p k * x k) := fun k => by
      have ht := rpow_tangent_le hσ hσ1 (hx k) (hx' k)
      have hmul := mul_le_mul_of_nonneg_left ht (hα k).le
      have hL : α k * ((σ / (σ - 1)) * (x' k ^ ((σ - 1) / σ) - x k ^ ((σ - 1) / σ))) =
          (σ / (σ - 1)) * (α k * x' k ^ ((σ - 1) / σ) - α k * x k ^ ((σ - 1) / σ)) := by ring
      have hR : α k * (x k ^ (-1 / σ) * (x' k - x k)) =
          C ^ (-1 / σ) * (p k * x' k - p k * x k) := by
        rw [← mul_assoc, hfoc k]; ring
      linarith
    have hsum := Finset.sum_le_sum (fun k (_ : k ∈ Finset.univ) => hstep k)
    rw [← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib,
      hbud] at hsum
    have hneg : C ^ (-1 / σ) * (∑ k, p k * x' k - m) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hlam_pos.le (by linarith)
    linarith

end CESPrimitives

section AggregateExcessDemand

variable {I S : Type*} [Fintype I] [Fintype S]

/-- Aggregate CES exchange excess demand for households `I` with endowments `ω`, preference
weights `α`, and heterogeneous elasticities `σ`. -/
def cesExcess (ω α : I → S → ℝ) (σ : I → ℝ) (p : S → ℝ) (k : S) : ℝ :=
  ∑ i, (cesDemand (α i) (σ i) p (∑ s, p s * ω i s) k - ω i k)

/-- **Endogenous degree-0 homogeneity:** `cesExcess ω α σ` satisfies `GrossSubstitutes.Homog`
for all positive weights and arbitrary elasticities `σ`. -/
theorem cesExcess_homog [Nonempty S] (ω α : I → S → ℝ) (σ : I → ℝ) :
    GrossSubstitutes.Homog (cesExcess ω α σ) := by
  intro p hp t ht
  funext k
  unfold cesExcess cesDemand
  refine Finset.sum_congr rfl fun i _ => ?_
  congr 1
  have hm : ∑ s, (t • p) s * ω i s = t * ∑ s, p s * ω i s := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ => by simp only [Pi.smul_apply, smul_eq_mul]; ring
  have hpk : ((t • p) k) ^ (-σ i) = t ^ (-σ i) * p k ^ (-σ i) := by
    simp only [Pi.smul_apply, smul_eq_mul]
    exact Real.mul_rpow ht.le (hp k).le
  have hden : ∑ s, α i s ^ σ i * ((t • p) s) ^ (1 - σ i) =
      t ^ (1 - σ i) * ∑ s, α i s ^ σ i * p s ^ (1 - σ i) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ => by
      simp only [Pi.smul_apply, smul_eq_mul]
      rw [Real.mul_rpow ht.le (hp s).le]
      ring
  have htpow : t * t ^ (-σ i) = t ^ (1 - σ i) := by
    calc t * t ^ (-σ i) = t ^ (1 : ℝ) * t ^ (-σ i) := by rw [Real.rpow_one]
      _ = t ^ (1 + -σ i) := (Real.rpow_add ht _ _).symm
      _ = t ^ (1 - σ i) := by rw [sub_eq_add_neg]
  have htne : t ^ (1 - σ i) ≠ 0 := (Real.rpow_pos_of_pos ht (1 - σ i)).ne'
  rw [hm, hpk, hden]
  calc (t * ∑ s, p s * ω i s) * (α i k ^ σ i * (t ^ (-σ i) * p k ^ (-σ i))) /
        (t ^ (1 - σ i) * ∑ s, α i s ^ σ i * p s ^ (1 - σ i))
      = (t ^ (1 - σ i) * ((∑ s, p s * ω i s) * (α i k ^ σ i * p k ^ (-σ i)))) /
        (t ^ (1 - σ i) * ∑ s, α i s ^ σ i * p s ^ (1 - σ i)) := by rw [← htpow]; ring
    _ = (∑ s, p s * ω i s) * (α i k ^ σ i * p k ^ (-σ i)) /
        ∑ s, α i s ^ σ i * p s ^ (1 - σ i) := mul_div_mul_left _ _ htne

/-- **Endogenous Walras' law:** `∑ k, p k * cesExcess ω α σ p k = 0` for every strictly positive
price vector `p > 0`. -/
theorem cesExcess_walras [Nonempty S] {ω α : I → S → ℝ} (hα : ∀ i s, 0 < α i s)
    (σ : I → ℝ) {p : S → ℝ} (hp : ∀ s, 0 < p s) :
    ∑ k, p k * cesExcess ω α σ p k = 0 := by
  unfold cesExcess
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun i _ => ?_
  have h1 : ∀ k, p k * (cesDemand (α i) (σ i) p (∑ s, p s * ω i s) k - ω i k) =
      p k * cesDemand (α i) (σ i) p (∑ s, p s * ω i s) k - p k * ω i k := fun k => by ring
  rw [Finset.sum_congr rfl (fun k _ => h1 k), Finset.sum_sub_distrib,
    cesDemand_budget (hα i) hp (σ i) (∑ s, p s * ω i s), sub_self]

/-- **Endogenous strict gross substitutes from heterogeneous CES preferences (`σ_i ≥ 1`):**
whenever every household has strictly positive endowments, positive preference weights, and
elasticity of substitution `1 ≤ σ i` (covering Cobb–Douglas `σ = 1` and all elastic CES `σ > 1`),
aggregate excess demand `cesExcess ω α σ` satisfies `GrossSubstitutes.GrossSub`. -/
theorem cesExcess_grossSub_of_ge_one [Nonempty I] [Nonempty S]
    {ω α : I → S → ℝ} {σ : I → ℝ}
    (hω : ∀ i s, 0 < ω i s) (hα : ∀ i s, 0 < α i s) (hσ : ∀ i, 1 ≤ σ i) :
    GrossSubstitutes.GrossSub (cesExcess ω α σ) := by
  intro p q hp hpq hne k hk
  have hq : ∀ s, 0 < q s := fun s => lt_of_lt_of_le (hp s) (hpq s)
  have hex : ∃ s₀ : S, p s₀ < q s₀ := by
    by_contra h
    push Not at h
    exact hne (funext fun s => le_antisymm (hpq s) (h s))
  obtain ⟨s₀, hs₀⟩ := hex
  unfold cesExcess
  refine Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun i _ => ?_
  refine sub_lt_sub_right ?_ (ω i k)
  unfold cesDemand
  have hm_lt : ∑ s, p s * ω i s < ∑ s, q s * ω i s :=
    Finset.sum_lt_sum (fun s _ => mul_le_mul_of_nonneg_right (hpq s) (hω i s).le)
      ⟨s₀, Finset.mem_univ s₀, mul_lt_mul_of_pos_right hs₀ (hω i s₀)⟩
  have hm_pos : 0 < ∑ s, p s * ω i s :=
    Finset.sum_pos (fun s _ => mul_pos (hp s) (hω i s)) Finset.univ_nonempty
  have hD_q_pos : 0 < ∑ s, α i s ^ σ i * q s ^ (1 - σ i) := cesDemand_denom_pos (hα i) hq (σ i)
  have hD_p_pos : 0 < ∑ s, α i s ^ σ i * p s ^ (1 - σ i) := cesDemand_denom_pos (hα i) hp (σ i)
  have hD_le : ∑ s, α i s ^ σ i * q s ^ (1 - σ i) ≤ ∑ s, α i s ^ σ i * p s ^ (1 - σ i) := by
    refine Finset.sum_le_sum fun s _ => mul_le_mul_of_nonneg_left ?_
      (Real.rpow_pos_of_pos (hα i s) (σ i)).le
    have hexp : 0 ≤ σ i - 1 := sub_nonneg.mpr (hσ i)
    have hrew : ∀ x : ℝ, 0 < x → x ^ (1 - σ i) = (x ^ (σ i - 1))⁻¹ := fun x hx => by
      rw [show (1 - σ i : ℝ) = -(σ i - 1) by ring, Real.rpow_neg hx.le]
    rw [hrew (q s) (hq s), hrew (p s) (hp s)]
    exact inv_anti₀ (Real.rpow_pos_of_pos (hp s) (σ i - 1))
      (Real.rpow_le_rpow (hp s).le (hpq s) hexp)
  have hfk_pos : 0 < α i k ^ σ i * p k ^ (-σ i) :=
    mul_pos (Real.rpow_pos_of_pos (hα i k) (σ i)) (Real.rpow_pos_of_pos (hp k) (-σ i))
  rw [← hk]
  have hnum_lt : (∑ s, p s * ω i s) * (α i k ^ σ i * p k ^ (-σ i)) <
      (∑ s, q s * ω i s) * (α i k ^ σ i * p k ^ (-σ i)) :=
    mul_lt_mul_of_pos_right hm_lt hfk_pos
  have hnum_pos : 0 < (∑ s, q s * ω i s) * (α i k ^ σ i * p k ^ (-σ i)) :=
    mul_pos (hm_pos.trans hm_lt) hfk_pos
  exact lt_of_lt_of_le (div_lt_div_of_pos_right hnum_lt hD_p_pos)
    (div_le_div_of_nonneg_left hnum_pos.le hD_q_pos hD_le)

/-- **Preference-derived global uniqueness on the integrated joint price space `PFin D G J d₀`:**
plugging `cesExcess_grossSub_of_ge_one` and `cesExcess_homog` directly into Stage 848
(`IntegratedMonetaryFX.integrated_gross_substitutes`), any two strictly positive market-clearing
price vectors in `PFin D G J d₀` of a heterogeneous `σ_i ≥ 1` CES economy are identically equal. -/
theorem ces_unique_equilibrium_on_PFin {D G J : Type*} [Fintype D] [Fintype G] [Fintype J]
    [Nonempty I] [Nonempty J] [DecidableEq D] (d₀ : D)
    {ω α : I → ((D × G) ⊕ J) → ℝ} {σ : I → ℝ}
    (hω : ∀ i s, 0 < ω i s) (hα : ∀ i s, 0 < α i s) (hσ : ∀ i, 1 ≤ σ i)
    {pv₁ pv₂ : ((D × G) ⊕ J) → ℝ}
    (h1 : pv₁ ∈ PFin D G J d₀) (h2 : pv₂ ∈ PFin D G J d₀)
    (hp1 : ∀ s, 0 < pv₁ s) (hp2 : ∀ s, 0 < pv₂ s)
    (hz1 : cesExcess ω α σ pv₁ = 0) (hz2 : cesExcess ω α σ pv₂ = 0) :
    pv₁ = pv₂ := by
  have : Nonempty ((D × G) ⊕ J) := ⟨Sum.inr (Classical.arbitrary J)⟩
  exact (integrated_gross_substitutes d₀ (cesExcess ω α σ)).1
    (cesExcess_grossSub_of_ge_one hω hα hσ)
    (cesExcess_homog ω α σ) pv₁ pv₂ h1 h2 hp1 hp2 hz1 hz2

end AggregateExcessDemand

section SharpThresholdBelowOne

/-- **Sharp `σ = 1` threshold for gross substitutes:** for EVERY `σ ∈ (0, 1)`, there exists a
strictly positive 2-good (`Bool`) CES household whose excess demand strictly violates
`GrossSubstitutes.GrossSub`. -/
theorem ces_below_one_fails_grossSub {σ : ℝ} (hσ0 : 0 < σ) (hσ1 : σ < 1) :
    ∃ (ω α : Unit → Bool → ℝ),
      (∀ i s, 0 < ω i s) ∧ (∀ i s, 0 < α i s) ∧
      ¬ GrossSubstitutes.GrossSub (cesExcess ω α (fun _ => σ)) := by
  have h1s_pos : 0 < 1 - σ := sub_pos.mpr hσ1
  have h2_gt1 : (1 : ℝ) < (2 : ℝ) ^ (1 - σ) := Real.one_lt_rpow one_lt_two h1s_pos
  have h2_lt2 : (2 : ℝ) ^ (1 - σ) < 2 := by
    calc (2 : ℝ) ^ (1 - σ) < (2 : ℝ) ^ (1 : ℝ) :=
          Real.rpow_lt_rpow_of_exponent_lt one_lt_two (by linarith)
      _ = 2 := Real.rpow_one 2
  set ε : ℝ := ((2 : ℝ) ^ (1 - σ) - 1) / 4
  have hε : 0 < ε := by positivity
  let ω : Unit → Bool → ℝ := fun _ b => if b then ε else 1
  let α : Unit → Bool → ℝ := fun _ _ => 1
  refine ⟨ω, α, fun _ b => by cases b <;> simp [ω, hε], fun _ _ => one_pos, fun hgs => ?_⟩
  let p : Bool → ℝ := fun _ => 1
  let q : Bool → ℝ := fun b => if b then 2 else 1
  have hp : ∀ b, 0 < p b := fun _ => one_pos
  have hpq : ∀ b, p b ≤ q b := fun b => by cases b <;> norm_num [p, q]
  have hne : p ≠ q := fun h => by have := congrFun h true; norm_num [p, q] at this
  have hlt := hgs p q hp hpq hne false rfl
  simp only [cesExcess, cesDemand, Finset.univ_unique, PUnit.default_eq_unit, Finset.sum_singleton,
    Fintype.sum_bool, ω, α, p, q, Real.one_rpow, one_mul, mul_one, ite_true, ite_false,
    Bool.false_eq_true] at hlt
  have hden_pos : 0 < (2 : ℝ) ^ (1 - σ) + 1 := by linarith
  have hsub : (1 + ε) / (1 + 1) < (2 * ε + 1) / ((2 : ℝ) ^ (1 - σ) + 1) := by linarith
  rw [div_lt_div_iff₀ (by norm_num : (0 : ℝ) < 1 + 1) hden_pos] at hsub
  have hineq : ε * (3 - (2 : ℝ) ^ (1 - σ)) < (2 : ℝ) ^ (1 - σ) - 1 := by
    have h3 : 3 - (2 : ℝ) ^ (1 - σ) < 4 := by linarith
    have h4 : ε * (3 - (2 : ℝ) ^ (1 - σ)) < ε * 4 := mul_lt_mul_of_pos_left h3 hε
    simp only [ε] at h4 ⊢
    linarith
  linarith

private lemma rpow_64_third : (64 : ℝ) ^ ((1 : ℝ) / 3) = 4 := by
  have h64 : (64 : ℝ) = (4 : ℝ) ^ (3 : ℝ) := by norm_num
  rw [h64, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 4)]
  norm_num

private lemma rpow_8_two_thirds : (8 : ℝ) ^ (1 - (1 : ℝ) / 3) = 4 := by
  have h8 : (8 : ℝ) = (2 : ℝ) ^ (3 : ℝ) := by norm_num
  rw [h8, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
  norm_num

private lemma rpow_8_neg_third : (8 : ℝ) ^ (-((1 : ℝ) / 3)) = 1 / 2 := by
  have h8 : (8 : ℝ) = (2 : ℝ) ^ (3 : ℝ) := by norm_num
  rw [h8, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
  norm_num

/-- **Concrete `σ = 1 / 3` CES multiplicity witness (three distinct strictly positive normalised
equilibria):** with two households (`Bool`), two goods (`Bool`), strictly positive endowments
`ω false = (1, 1 / 104)`, `ω true = (1 / 104, 1)`, and symmetric weights `α false = (64, 1)`,
`α true = (1, 64)`, the aggregate CES excess demand vanishes at THREE distinct strictly positive
price vectors on the unit simplex: `(1/2, 1/2)`, `(1/9, 8/9)`, and `(8/9, 1/9)`. -/
theorem ces_below_one_three_equilibria :
    let ω : Bool → Bool → ℝ := fun i b => if i = b then 1 else 1 / 104
    let α : Bool → Bool → ℝ := fun i b => if i = b then 64 else 1
    let σ : Bool → ℝ := fun _ => 1 / 3
    let p₁ : Bool → ℝ := fun _ => 1 / 2
    let p₂ : Bool → ℝ := fun b => if b then 8 / 9 else 1 / 9
    let p₃ : Bool → ℝ := fun b => if b then 1 / 9 else 8 / 9
    (∀ i b, 0 < ω i b) ∧ (∀ i b, 0 < α i b) ∧
    (∀ b, 0 < p₁ b) ∧ (∑ b, p₁ b = 1) ∧ cesExcess ω α σ p₁ = 0 ∧
    (∀ b, 0 < p₂ b) ∧ (∑ b, p₂ b = 1) ∧ cesExcess ω α σ p₂ = 0 ∧
    (∀ b, 0 < p₃ b) ∧ (∑ b, p₃ b = 1) ∧ cesExcess ω α σ p₃ = 0 ∧
    p₁ ≠ p₂ ∧ p₁ ≠ p₃ ∧ p₂ ≠ p₃ := by
  intro ω α σ p₁ p₂ p₃
  have hω : ∀ i b, 0 < ω i b := fun i b => by cases i <;> cases b <;> norm_num [ω]
  have hα : ∀ i b, 0 < α i b := fun i b => by cases i <;> cases b <;> norm_num [α]
  have hhom := cesExcess_homog ω α σ
  have hq1 : cesExcess ω α σ (fun _ => 1) = 0 := by
    funext k
    cases k <;>
    · simp only [cesExcess, cesDemand, Fintype.sum_bool, Pi.zero_apply, ω, α, σ,
        Real.one_rpow, ite_true, ite_false, Bool.false_eq_true, Bool.true_eq_false,
        rpow_64_third]
      norm_num
  have hq2 : cesExcess ω α σ (fun b => if b then 8 else 1) = 0 := by
    funext k
    cases k <;>
    · simp only [cesExcess, cesDemand, Fintype.sum_bool, Pi.zero_apply, ω, α, σ,
        Real.one_rpow, ite_true, ite_false, Bool.false_eq_true, Bool.true_eq_false,
        rpow_64_third, rpow_8_two_thirds, rpow_8_neg_third]
      norm_num
  have hq3 : cesExcess ω α σ (fun b => if b then 1 else 8) = 0 := by
    funext k
    cases k <;>
    · simp only [cesExcess, cesDemand, Fintype.sum_bool, Pi.zero_apply, ω, α, σ,
        Real.one_rpow, ite_true, ite_false, Bool.false_eq_true, Bool.true_eq_false,
        rpow_64_third, rpow_8_two_thirds, rpow_8_neg_third]
      norm_num
  have hp1_eq : p₁ = (1 / 2 : ℝ) • (fun _ : Bool => (1 : ℝ)) := by
    funext b; simp [p₁]
  have hp2_eq : p₂ = (1 / 9 : ℝ) • (fun b : Bool => if b then (8 : ℝ) else 1) := by
    funext b; cases b <;> norm_num [p₂]
  have hp3_eq : p₃ = (1 / 9 : ℝ) • (fun b : Bool => if b then (1 : ℝ) else 8) := by
    funext b; cases b <;> norm_num [p₃]
  refine ⟨hω, hα,
    fun _ => by norm_num [p₁], by simp [p₁],
    by rw [hp1_eq, hhom _ (fun _ => one_pos) _ (by norm_num), hq1],
    fun b => by cases b <;> norm_num [p₂], by simp [p₂]; norm_num,
    by rw [hp2_eq, hhom _ (fun b => by cases b <;> norm_num) _ (by norm_num), hq2],
    fun b => by cases b <;> norm_num [p₃], by simp [p₃]; norm_num,
    by rw [hp3_eq, hhom _ (fun b => by cases b <;> norm_num) _ (by norm_num), hq3],
    fun h => by have := congrFun h true; norm_num [p₁, p₂] at this,
    fun h => by have := congrFun h true; norm_num [p₁, p₃] at this,
    fun h => by have := congrFun h true; norm_num [p₂, p₃] at this⟩

end SharpThresholdBelowOne

end CESGrossSubstitutesBoundary

#print axioms CESGrossSubstitutesBoundary.cesDemand_optimal
#print axioms CESGrossSubstitutesBoundary.cesExcess_homog
#print axioms CESGrossSubstitutesBoundary.cesExcess_walras
#print axioms CESGrossSubstitutesBoundary.cesExcess_grossSub_of_ge_one
#print axioms CESGrossSubstitutesBoundary.ces_unique_equilibrium_on_PFin
#print axioms CESGrossSubstitutesBoundary.ces_below_one_fails_grossSub
#print axioms CESGrossSubstitutesBoundary.ces_below_one_three_equilibria
