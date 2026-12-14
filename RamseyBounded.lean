/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import Mathlib
import RamseyFinite

/-!
# Capital stays bounded, and an optimal infinite-horizon path exists for bounded utility (Stage 996)

Resources `f(K) = A K^α + (1-δ)K` (Stage 979) with `0 ≤ α < 1`, `A > 0` and `0 < δ ≤ 1`. Let
`Kbar = (A/δ)^(1/(1-α))`. This is the stock at which gross output just replaces depreciation:
`A Kbar^α = δ Kbar`. Write `M = max(K_0, Kbar)`.

* `kbar_fixed`: `A Kbar^α = δ Kbar`, so `f(Kbar) = Kbar`.
* `fK_le_max`: for `0 ≤ K ≤ M`, `f(K) ≤ M`.
* `capital_bounded`: every feasible plan of Stage 995 from `K_0 ≥ 0` has `0 ≤ k_t ≤ M` at
  every date, whatever the horizon.
* `inf_bounded`: the same holds for infinite plans `k_0 = K_0`, `0 ≤ k_{t+1} ≤ f(k_t)` for
  all `t`: `0 ≤ k_t ≤ M`.
* `cons_bounded`: on such a plan consumption `c_t = f(k_t) - k_{t+1}` satisfies
  `0 ≤ c_t ≤ M`.
* `inf_compact`: the set of infinite plans is compact in the product topology on `ℕ → ℝ`.
* `exists_optimal_inf`: let `u` be continuous and bounded, `|u| ≤ B`, and `0 ≤ β < 1`. Then
  some infinite plan maximizes `Σ_t β^t u(c_t)` among all infinite plans.

The value is continuous on plans because each term is continuous and the terms are bounded by
the summable sequence `β^t B`.

**Not claimed here.** Existence for unbounded utility, such as log or CRRA utility; the bound
`B` on `u` is used in the continuity step. Uniqueness of the infinite-horizon optimum. Any
Euler equation or transversality condition for it. Any link to the finite-horizon optimum of
Stage 995 as the horizon grows.
-/

noncomputable section
open scoped BigOperators
open Finset

namespace RamseyBounded
open RamseyConcave RamseyFinite

/-- The stock at which output just replaces depreciation. -/
def kbar (α A δ : ℝ) : ℝ := (A / δ) ^ (1 / (1 - α))

/-- Infinite plans from `K0`. -/
def feasibleInf (α A δ K0 : ℝ) : Set (ℕ → ℝ) :=
  {k | k 0 = K0 ∧ ∀ t : ℕ, 0 ≤ k (t + 1) ∧ k (t + 1) ≤ fK α A δ (k t)}

/-- The discounted value of an infinite plan. -/
def valueInf (α A δ β : ℝ) (u : ℝ → ℝ) (k : ℕ → ℝ) : ℝ :=
  ∑' t : ℕ, β ^ t * u (fK α A δ (k t) - k (t + 1))

theorem kbar_fixed (α A δ : ℝ) (hα1 : α < 1) (hA : 0 < A) (hδ : 0 < δ) :
    A * kbar α A δ ^ α = δ * kbar α A δ := by
  have hAd : 0 < A / δ := div_pos hA hδ
  have hpos : 0 < kbar α A δ := Real.rpow_pos_of_pos hAd _
  have hne : 1 - α ≠ 0 := by linarith
  have h1 : kbar α A δ ^ (1 - α) = A / δ := by
    unfold kbar
    rw [← Real.rpow_mul hAd.le, one_div_mul_cancel hne, Real.rpow_one]
  have e : α + (1 - α) = 1 := by ring
  have h2 : kbar α A δ = kbar α A δ ^ α * kbar α A δ ^ (1 - α) := by
    rw [← Real.rpow_add hpos, e, Real.rpow_one]
  rw [h1] at h2
  have hδne : δ ≠ 0 := hδ.ne'
  have h3 : δ * (kbar α A δ ^ α * (A / δ)) = A * kbar α A δ ^ α := by
    calc δ * (kbar α A δ ^ α * (A / δ)) = kbar α A δ ^ α * A * (δ * δ⁻¹) := by ring
      _ = A * kbar α A δ ^ α := by rw [mul_inv_cancel₀ hδne]; ring
  rw [← h2] at h3
  linarith

theorem fK_le_max (α A δ K0 K : ℝ) (hα0 : 0 ≤ α) (hα1 : α < 1) (hA : 0 < A) (hδ : 0 < δ)
    (hδ1 : δ ≤ 1) (hK : 0 ≤ K) (hKM : K ≤ max K0 (kbar α A δ)) :
    fK α A δ K ≤ max K0 (kbar α A δ) := by
  set M := max K0 (kbar α A δ)
  have hAd : 0 < A / δ := div_pos hA hδ
  have hkpos : 0 < kbar α A δ := Real.rpow_pos_of_pos hAd _
  have hkM : kbar α A δ ≤ M := le_max_right _ _
  have hMpos : 0 < M := hkpos.trans_le hkM
  -- `A M^α ≤ δ M`, because `M^(1-α) ≥ Kbar^(1-α) = A/δ`.
  have h1 : kbar α A δ ^ (1 - α) = A / δ := by
    unfold kbar
    rw [← Real.rpow_mul hAd.le, one_div_mul_cancel (by linarith : (1 : ℝ) - α ≠ 0),
      Real.rpow_one]
  have h2 : A / δ ≤ M ^ (1 - α) := by
    rw [← h1]
    exact Real.rpow_le_rpow hkpos.le hkM (by linarith)
  have e : α + (1 - α) = 1 := by ring
  have hsplit : M = M ^ α * M ^ (1 - α) := by
    rw [← Real.rpow_add hMpos, e, Real.rpow_one]
  have hMa : 0 ≤ M ^ α := Real.rpow_nonneg hMpos.le α
  have h3 : δ * M ^ α * (A / δ) ≤ δ * M ^ α * M ^ (1 - α) :=
    mul_le_mul_of_nonneg_left h2 (mul_nonneg hδ.le hMa)
  have hδne : δ ≠ 0 := hδ.ne'
  have h4 : δ * M ^ α * (A / δ) = A * M ^ α := by
    calc δ * M ^ α * (A / δ) = M ^ α * A * (δ * δ⁻¹) := by ring
      _ = A * M ^ α := by rw [mul_inv_cancel₀ hδne]; ring
  have h5 : δ * M = δ * M ^ α * M ^ (1 - α) := by
    rw [mul_assoc, ← hsplit]
  -- `f` is nondecreasing on `[0, ∞)`.
  have hmono : A * K ^ α ≤ A * M ^ α :=
    mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hK hKM hα0) hA.le
  have hlin : (1 - δ) * K ≤ (1 - δ) * M := mul_le_mul_of_nonneg_left hKM (by linarith)
  unfold fK
  linarith

theorem capital_bounded (α A δ K0 : ℝ) (T : ℕ) (hα0 : 0 ≤ α) (hα1 : α < 1) (hA : 0 < A)
    (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hK0 : 0 ≤ K0) (k : Fin (T + 1) → ℝ)
    (hk : k ∈ feasible α A δ K0 T) (i : Fin (T + 1)) :
    0 ≤ k i ∧ k i ≤ max K0 (kbar α A δ) := by
  obtain ⟨hk0, hkt⟩ := (mem_feasible α A δ K0 T k).1 hk
  induction i using Fin.induction with
  | zero =>
    rw [hk0]
    exact ⟨hK0, le_max_left _ _⟩
  | succ t ih =>
    exact ⟨(hkt t).1,
      (hkt t).2.trans (fK_le_max α A δ K0 _ hα0 hα1 hA hδ hδ1 ih.1 ih.2)⟩

theorem inf_bounded (α A δ K0 : ℝ) (hα0 : 0 ≤ α) (hα1 : α < 1) (hA : 0 < A) (hδ : 0 < δ)
    (hδ1 : δ ≤ 1) (hK0 : 0 ≤ K0) (k : ℕ → ℝ) (hk : k ∈ feasibleInf α A δ K0) (t : ℕ) :
    0 ≤ k t ∧ k t ≤ max K0 (kbar α A δ) := by
  obtain ⟨hk0, hkt⟩ := hk
  induction t with
  | zero =>
    rw [hk0]
    exact ⟨hK0, le_max_left _ _⟩
  | succ t ih =>
    exact ⟨(hkt t).1,
      (hkt t).2.trans (fK_le_max α A δ K0 _ hα0 hα1 hA hδ hδ1 ih.1 ih.2)⟩

theorem cons_bounded (α A δ K0 : ℝ) (hα0 : 0 ≤ α) (hα1 : α < 1) (hA : 0 < A) (hδ : 0 < δ)
    (hδ1 : δ ≤ 1) (hK0 : 0 ≤ K0) (k : ℕ → ℝ) (hk : k ∈ feasibleInf α A δ K0) (t : ℕ) :
    0 ≤ fK α A δ (k t) - k (t + 1) ∧ fK α A δ (k t) - k (t + 1) ≤ max K0 (kbar α A δ) := by
  have hb := inf_bounded α A δ K0 hα0 hα1 hA hδ hδ1 hK0 k hk t
  have hb1 := inf_bounded α A δ K0 hα0 hα1 hA hδ hδ1 hK0 k hk (t + 1)
  have hf := fK_le_max α A δ K0 (k t) hα0 hα1 hA hδ hδ1 hb.1 hb.2
  have hc := hk.2 t
  constructor
  · linarith [hc.2]
  · linarith [hb1.1]

theorem inf_compact (α A δ K0 : ℝ) (hα0 : 0 ≤ α) (hα1 : α < 1) (hA : 0 < A) (hδ : 0 < δ)
    (hδ1 : δ ≤ 1) (hK0 : 0 ≤ K0) : IsCompact (feasibleInf α A δ K0) := by
  have hf := fK_continuous α A δ hα0
  have e : feasibleInf α A δ K0 = {k : ℕ → ℝ | k 0 = K0} ∩
      ⋂ t : ℕ, ({k : ℕ → ℝ | 0 ≤ k (t + 1)} ∩ {k : ℕ → ℝ | k (t + 1) ≤ fK α A δ (k t)}) := by
    ext k
    simp only [feasibleInf, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_iInter]
  have hclosed : IsClosed (feasibleInf α A δ K0) := by
    rw [e]
    exact (isClosed_eq (continuous_apply (0 : ℕ)) continuous_const).inter
      (isClosed_iInter fun t => (isClosed_le continuous_const (continuous_apply (t + 1))).inter
        (isClosed_le (continuous_apply (t + 1)) (hf.comp (continuous_apply t))))
  have hsub : feasibleInf α A δ K0 ⊆
      Set.pi Set.univ (fun _ : ℕ => Set.Icc (0 : ℝ) (max K0 (kbar α A δ))) :=
    fun k hk => Set.mem_univ_pi.2 fun t =>
      Set.mem_Icc.2 (inf_bounded α A δ K0 hα0 hα1 hA hδ hδ1 hK0 k hk t)
  exact (isCompact_univ_pi fun _ : ℕ =>
    isCompact_Icc (a := (0 : ℝ)) (b := max K0 (kbar α A δ))).of_isClosed_subset hclosed hsub

theorem exists_optimal_inf (α A δ β K0 B : ℝ) (u : ℝ → ℝ) (hu : Continuous u)
    (hB : ∀ c, |u c| ≤ B) (hβ0 : 0 ≤ β) (hβ1 : β < 1) (hα0 : 0 ≤ α) (hα1 : α < 1)
    (hA : 0 < A) (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hK0 : 0 ≤ K0) :
    ∃ k ∈ feasibleInf α A δ K0, ∀ k' ∈ feasibleInf α A δ K0,
      valueInf α A δ β u k' ≤ valueInf α A δ β u k := by
  have hf := fK_continuous α A δ hα0
  have hfnn : ∀ K : ℝ, 0 ≤ K → 0 ≤ fK α A δ K := by
    intro K hK
    have h1 : 0 ≤ A * K ^ α := mul_nonneg hA.le (Real.rpow_nonneg hK α)
    have h2 : 0 ≤ (1 - δ) * K := mul_nonneg (by linarith) hK
    unfold fK
    linarith
  have hne : (feasibleInf α A δ K0).Nonempty := by
    refine ⟨fun t => if t = 0 then K0 else 0, ?_, fun t => ?_⟩
    · simp
    · have h1 : (if t + 1 = 0 then K0 else 0) = 0 := by simp
      have h2 : 0 ≤ (if t = 0 then K0 else 0) := by
        split_ifs
        · exact hK0
        · exact le_refl 0
      have h3 := hfnn _ h2
      show 0 ≤ (if t + 1 = 0 then K0 else 0) ∧
        (if t + 1 = 0 then K0 else 0) ≤ fK α A δ (if t = 0 then K0 else 0)
      constructor
      · linarith
      · linarith
  have hsum : Summable fun n : ℕ => β ^ n * B :=
    (summable_geometric_of_lt_one hβ0 hβ1).mul_right B
  have hcont : Continuous (valueInf α A δ β u) := by
    show Continuous fun k : ℕ → ℝ => ∑' t : ℕ, β ^ t * u (fK α A δ (k t) - k (t + 1))
    refine continuous_tsum (f := fun (t : ℕ) (k : ℕ → ℝ) =>
      β ^ t * u (fK α A δ (k t) - k (t + 1))) (fun t => ?_) hsum (fun t k => ?_)
    · exact continuous_const.mul
        (hu.comp ((hf.comp (continuous_apply t)).sub (continuous_apply (t + 1))))
    · show ‖β ^ t * u (fK α A δ (k t) - k (t + 1))‖ ≤ β ^ t * B
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg hβ0 t)]
      exact mul_le_mul_of_nonneg_left (hB _) (pow_nonneg hβ0 t)
  obtain ⟨k, hk, hmax⟩ :=
    (inf_compact α A δ K0 hα0 hα1 hA hδ hδ1 hK0).exists_isMaxOn hne hcont.continuousOn
  exact ⟨k, hk, fun k' hk' => isMaxOn_iff.1 hmax k' hk'⟩

end RamseyBounded

#print axioms RamseyBounded.kbar_fixed
#print axioms RamseyBounded.fK_le_max
#print axioms RamseyBounded.capital_bounded
#print axioms RamseyBounded.inf_bounded
#print axioms RamseyBounded.cons_bounded
#print axioms RamseyBounded.inf_compact
#print axioms RamseyBounded.exists_optimal_inf
