import CohortBox
import PathUniquenessGeneral

/-! Stage 581: Gap B for every issuance level when all households share one patience.

Stage 565's household system with `b h = β` for every `h`, any weights `π ≥ 0`, any `p > 1`,
any issuance `e ≥ 0`:

  `ρ_t^p = ∑_h π_h T(t)/T(0) + e ∑_{1≤j<t} ρ_j^p ∑_h T(t)/T(j)`,  `T(t) = ∑_{t≤k≤N} β^k ρ_k`.

(1) `rhs_eq`, `closed`: with one patience the tails do not depend on `h`, so the transfer
    recursion is a pure growth factor. With `S = ∑ π / T(0)` and `α = 1 + e·|H|`,
    `S + e|H| ∑_{1≤j<t} ρ_j^p/T(j) = S·α^(t−1)`, hence `ρ_t^p = (∑ π) α^(t−1) T(t)/T(0)`.
(2) `unique_uniform`: rescale `ρ̃_k = ρ_k α^(−k/p)`, `b̃ = β α^(1/p)`, `π̃ = π/α`. Tails are
    unchanged (`b̃^k ρ̃_k = β^k ρ_k`) and `ρ̃` solves the no-issuance system of stage 364 with
    `κ = 1/p`. Stage 397 (`unique_fix_general`) makes it unique, so `ρ` is unique, for every
    `e ≥ 0` (no smallness, no nondegeneracy hypothesis).

Heterogeneous patience with `e > 0` stays OPEN: there the transfer `e·Y_t` is the same for
every household while tails differ, so the coefficients of the forcing sum vary with `t`
(finding 49) and no rescaling removes them.

Status: PROVED (Lean-clean 2026-11-29, axioms propext/Classical.choice/Quot.sound). -/

noncomputable section

open Finset

namespace UniformPatience

variable {H : Type*} [Fintype H] {N : ℕ}

/-- With one patience value the right-hand side factors through `T(t)`. -/
theorem rhs_eq (π : H → ℝ) (β p e : ℝ) (ρ : ℕ → ℝ) (t : ℕ) :
    CohortBox.RHS N π (fun _ => β) p e ρ t = CohortBox.T N β ρ t *
      ((∑ h, π h) / CohortBox.T N β ρ 0 +
        e * Fintype.card H * ∑ j ∈ Ico 1 t, ρ j ^ p / CohortBox.T N β ρ j) := by
  simp only [CohortBox.RHS, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [← Finset.sum_mul, mul_add]
  congr 1
  · ring
  · simp only [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => by ring

/-- (1) The transfer recursion is a pure growth factor. -/
theorem closed {π : H → ℝ} {β p e : ℝ} (hβ : 0 < β) {ρ : ℕ → ℝ}
    (hf : CohortBox.IsFix N π (fun _ => β) p e ρ) :
    ∀ t, 1 ≤ t → t ≤ N + 1 →
      (∑ h, π h) / CohortBox.T N β ρ 0 +
        e * Fintype.card H * ∑ j ∈ Ico 1 t, ρ j ^ p / CohortBox.T N β ρ j
        = (∑ h, π h) / CohortBox.T N β ρ 0 * (1 + e * Fintype.card H) ^ (t - 1) := by
  obtain ⟨_, hρ, hfix⟩ := hf
  intro t ht1
  induction t, ht1 using Nat.le_induction with
  | base => intro _; simp
  | succ t ht1 ih =>
    intro htN
    have htN' : t ≤ N := by omega
    have ih := ih (by omega)
    have hT : 0 < CohortBox.T N β ρ t := CohortBox.T_pos hβ hρ htN'
    have hR := hfix t ht1 htN'
    rw [rhs_eq, ih] at hR
    have hq : ρ t ^ p / CohortBox.T N β ρ t =
        (∑ h, π h) / CohortBox.T N β ρ 0 * (1 + e * Fintype.card H) ^ (t - 1) := by
      rw [hR]; field_simp
    rw [Finset.sum_Ico_succ_top ht1, mul_add, ← add_assoc, ih, hq]
    obtain ⟨s, rfl⟩ : ∃ s, t = s + 1 := ⟨t - 1, by omega⟩
    simp only [Nat.add_sub_cancel, pow_succ]
    ring

theorem fix_closed {π : H → ℝ} {β p e : ℝ} (hβ : 0 < β) {ρ : ℕ → ℝ}
    (hf : CohortBox.IsFix N π (fun _ => β) p e ρ) {t : ℕ} (ht1 : 1 ≤ t) (htN : t ≤ N) :
    ρ t ^ p = (∑ h, π h) * (1 + e * Fintype.card H) ^ (t - 1) *
      (CohortBox.T N β ρ t / CohortBox.T N β ρ 0) := by
  have hR := hf.2.2 t ht1 htN
  rw [rhs_eq, closed hβ hf t ht1 (by omega)] at hR
  rw [hR]; ring

/-- (2) **Uniform patience: uniqueness for every issuance level.** -/
theorem unique_uniform (π : H → ℝ) (hπ : ∀ h, 0 ≤ π h) {β p e : ℝ} (hβ : 0 < β) (hp : 1 < p)
    (he : 0 ≤ e) (ρ ρ' : ℕ → ℝ) (hf : CohortBox.IsFix N π (fun _ => β) p e ρ)
    (hf' : CohortBox.IsFix N π (fun _ => β) p e ρ') : ∀ k ≤ N, ρ k = ρ' k := by
  classical
  set α := 1 + e * (Fintype.card H : ℝ) with hαdef
  have hα : 0 < α := add_pos_of_pos_of_nonneg one_pos (mul_nonneg he (Nat.cast_nonneg _))
  have hp0 : 0 < p := by linarith
  set bt := β * α ^ (1 / p) with hbtdef
  have hbt : 0 < bt := mul_pos hβ (Real.rpow_pos_of_pos hα _)
  -- the rescaled path
  let sc : ℕ → ℝ := fun k => α ^ (-(k : ℝ) / p)
  have hsc : ∀ k, 0 < sc k := fun k => Real.rpow_pos_of_pos hα _
  have htail : ∀ k, bt ^ k * sc k = β ^ k := fun k => by
    simp only [hbtdef, sc, mul_pow]
    rw [← Real.rpow_natCast (α ^ (1 / p)), ← Real.rpow_mul hα.le, mul_assoc,
      ← Real.rpow_add hα]
    have : 1 / p * (k : ℝ) + -(k : ℝ) / p = 0 := by field_simp; ring
    rw [this, Real.rpow_zero, mul_one]
  have hscp : ∀ k : ℕ, sc k ^ p = (α ^ k)⁻¹ := fun k => by
    simp only [sc]
    rw [← Real.rpow_mul hα.le]
    have : -(k : ℝ) / p * p = -(k : ℝ) := by field_simp
    rw [this, Real.rpow_neg hα.le, Real.rpow_natCast]
  have hπt : ∀ h, 0 ≤ π h / α := fun h => div_nonneg (hπ h) hα.le
  -- every solution rescales to a no-issuance fixed point
  have resc : ∀ r : ℕ → ℝ, CohortBox.IsFix N π (fun _ => β) p e r →
      PathUniquenessNoIssuance.IsFix N (fun h => π h / α) (fun _ k => bt ^ k) p⁻¹
        (fun k => r k * sc k) := by
    intro r hr
    have hr0 := hr.1
    have hrp := hr.2.1
    have hTc : ∀ t, PathUniquenessNoIssuance.Tc N (fun k => bt ^ k) (fun k => r k * sc k) t =
        CohortBox.T N β r t := fun t => by
      unfold PathUniquenessNoIssuance.Tc CohortBox.T
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [← htail k]; ring
    refine ⟨by simp [sc, hr0], fun k hk => mul_pos (hrp k hk) (hsc k), fun t ht1 htN => ?_⟩
    have hG : PathUniquenessNoIssuance.G N (fun h => π h / α) (fun _ k => bt ^ k)
        (fun k => r k * sc k) t = (∑ h, π h) / α * (CohortBox.T N β r t / CohortBox.T N β r 0) := by
      unfold PathUniquenessNoIssuance.G
      simp only [hTc]
      rw [Finset.sum_div, Finset.sum_mul]
    have hpow : (r t * sc t) ^ p = (∑ h, π h) / α *
        (CohortBox.T N β r t / CohortBox.T N β r 0) := by
      rw [Real.mul_rpow (hrp t htN).le (hsc t).le, hscp, fix_closed hβ hr ht1 htN]
      obtain ⟨s, rfl⟩ : ∃ s, t = s + 1 := ⟨t - 1, by omega⟩
      simp only [Nat.add_sub_cancel, pow_succ]
      field_simp
      rw [hαdef]; ring
    rw [hG, ← hpow, Real.rpow_rpow_inv (mul_pos (hrp t htN) (hsc t)).le hp0.ne']
  have hκ1 : p⁻¹ < 1 := by rw [inv_eq_one_div, div_lt_one hp0]; exact hp
  have hu := PathUniquenessGeneral.unique_fix_general N (fun h => π h / α) (fun _ => bt)
    (fun _ => hbt) hπt p⁻¹ (inv_pos.2 hp0) hκ1 _ _ (resc ρ hf) (resc ρ' hf')
  intro k hk
  exact (mul_right_cancel₀ (hsc k).ne' (hu k hk)).symm

end UniformPatience

end

#print axioms UniformPatience.unique_uniform
