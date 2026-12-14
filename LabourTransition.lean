/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import Mathlib
import LabourCorners
import LabourCapitalCRS

/-!
# The transition with labour chosen in every period (Stage 1008)

Setting of Stages 1006-1007, with incomes `m i` held fixed over time. Each period, capital
`K_t > 0` is given, labour is the within-period equilibrium `L_t = Leq K_t` of Stage 1007, and
a constant share `s` of output is saved:

  `K_{t+1} = s · A K_t^α L_t^(1-α) + (1 - δ) K_t`,  `L_{t+1} = Leq K_{t+1}`.

The stationary states of Stages 974-978 come from a patient holder's Euler condition
`β R(k) = 1`. Those stages give no rule for saving away from the stationary state, so there is
no saving rule there to copy. The constant-share rule is used here; Stage 1009 shows which share
reproduces the stationary state of Stages 974-978.

Write `Λ = Σ μ_i` (all hours there are), `ℓ₀ = μ_{i0} / (1 + φ_{i0})` (the hours of the wage-only
type, a lower bound for `L_t`), `k_s = (s A / δ)^(1/(1-α))`, `K_lo = k_s ℓ₀` and `K_hi = k_s Λ`.

* `step`: the joint map `(K_t, L_t) ↦ (K_{t+1}, L_{t+1})`. It depends on `L_t` only through
  `K_t`, because `L_t = Leq K_t`. `step_path` checks that the path follows it.
* `next_pos`: `K_{t+1} > 0` whenever `K_t > 0` (for `s > 0`, `δ ≤ 1`).
* `next_mono`: `K_{t+1}` never falls when `K_t` rises.
* `next_continuousOn`: `K_{t+1}` is continuous in `K_t` on `(0, ∞)`.
* `ks_identity`: `s A k_s^α = δ k_s`, so `k_s` is the capital intensity at which saving just
  replaces wear.
* `gap`: with `k = K / L`, `K_{t+1} - K_t = L k (s A k^(α-1) - δ)`.
* `up_below`, `down_above`: `K_{t+1} ≥ K_t` when `K_t ≤ K_lo`, and `K_{t+1} ≤ K_t` when
  `K_t ≥ K_hi`.
* `invariant`: `[K_lo, K_hi]` maps into itself.
* `path_bounds`: from any `K_0 > 0`, every `K_t` lies in `[min K_0 K_lo, max K_0 K_hi]`, and
  every `L_t` in `[ℓ₀, Λ]`. So the path is well defined, positive and bounded, with labour
  bounded away from zero.

Status: **PROVED** for the constant-share saving rule with fixed incomes.

**Not claimed here.** A saving rule derived from optimisation (the Ramsey problem with chosen
labour), and incomes that move with `K_t` or `L_t` along the path (for example the capital
holder's income `(rent - δ) K_t` of Stage 975).
-/

noncomputable section
open scoped BigOperators
open Set Filter Topology

namespace LabourTransition
open LabourChoice LabourAllTypes LabourAggregate FactorPrices LabourEquilibrium LabourCorners

variable {I : Type*} [Fintype I]

/-- Capital next period. -/
def next (μ m φ : I → ℝ) (A α s δ K : ℝ) : ℝ :=
  s * output A α K (Leq μ m φ A α K) + (1 - δ) * K

/-- The joint map `(K_t, L_t) ↦ (K_{t+1}, L_{t+1})`. -/
def step (μ m φ : I → ℝ) (A α s δ : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  (next μ m φ A α s δ p.1, Leq μ m φ A α (next μ m φ A α s δ p.1))

/-- The capital path from `K₀`. -/
def capPath (μ m φ : I → ℝ) (A α s δ K₀ : ℝ) : ℕ → ℝ
  | 0 => K₀
  | t + 1 => next μ m φ A α s δ (capPath μ m φ A α s δ K₀ t)

/-- The labour path: the within-period equilibrium at each date. -/
def labPath (μ m φ : I → ℝ) (A α s δ K₀ : ℝ) (t : ℕ) : ℝ :=
  Leq μ m φ A α (capPath μ m φ A α s δ K₀ t)

/-- The intensity at which saving replaces wear. -/
def ks (A α s δ : ℝ) : ℝ := (s * A / δ) ^ (1 / (1 - α))

/-- Total mass of households. -/
def Lam (μ : I → ℝ) : ℝ := ∑ i, μ i

def Klo (μ φ : I → ℝ) (i0 : I) (A α s δ : ℝ) : ℝ := ks A α s δ * lo μ φ i0

def Khi (μ : I → ℝ) (A α s δ : ℝ) : ℝ := ks A α s δ * Lam μ

variable {μ m φ : I → ℝ} {A α s δ : ℝ} {i0 : I}

theorem step_path (K₀ : ℝ) (t : ℕ) :
    step μ m φ A α s δ (capPath μ m φ A α s δ K₀ t, labPath μ m φ A α s δ K₀ t) =
      (capPath μ m φ A α s δ K₀ (t + 1), labPath μ m φ A α s δ K₀ (t + 1)) := rfl

theorem output_pos (hA : 0 < A) {K L : ℝ} (hK : 0 < K) (hL : 0 < L) : 0 < output A α K L := by
  unfold output
  exact mul_pos (mul_pos hA (Real.rpow_pos_of_pos hK α)) (Real.rpow_pos_of_pos hL (1 - α))

theorem next_pos (H : Hyp μ m φ A α i0) (hs : 0 < s) (hδ1 : δ ≤ 1) {K : ℝ} (hK : 0 < K) :
    0 < next μ m φ A α s δ K := by
  have hY := output_pos (α := α) H.hA hK (Leq_spec H hK).1
  unfold next
  have : 0 ≤ (1 - δ) * K := mul_nonneg (by linarith) hK.le
  have := mul_pos hs hY
  linarith

omit [Fintype I] in
theorem output_mono (H : Hyp μ m φ A α i0) {K₁ K₂ L₁ L₂ : ℝ} (hK : 0 < K₁) (hK12 : K₁ ≤ K₂)
    (hL : 0 < L₁) (hL12 : L₁ ≤ L₂) : output A α K₁ L₁ ≤ output A α K₂ L₂ := by
  unfold output
  have h1 : K₁ ^ α ≤ K₂ ^ α := Real.rpow_le_rpow hK.le hK12 H.hα.le
  have h2 : L₁ ^ (1 - α) ≤ L₂ ^ (1 - α) := Real.rpow_le_rpow hL.le hL12 (by linarith [H.hα1])
  have h3 : 0 ≤ L₁ ^ (1 - α) := (Real.rpow_pos_of_pos hL _).le
  have h4 : 0 ≤ A * K₂ ^ α := mul_nonneg H.hA.le (Real.rpow_pos_of_pos (by linarith) _).le
  exact mul_le_mul (mul_le_mul_of_nonneg_left h1 H.hA.le) h2 h3 h4

theorem next_mono (H : Hyp μ m φ A α i0) (hs : 0 ≤ s) (hδ1 : δ ≤ 1) {K₁ K₂ : ℝ} (h₁ : 0 < K₁)
    (h12 : K₁ ≤ K₂) : next μ m φ A α s δ K₁ ≤ next μ m φ A α s δ K₂ := by
  have hY := output_mono H h₁ h12 (Leq_spec H h₁).1 (Leq_mono H h₁ h12)
  unfold next
  have := mul_le_mul_of_nonneg_left hY hs
  have := mul_le_mul_of_nonneg_left h12 (by linarith : (0 : ℝ) ≤ 1 - δ)
  linarith

theorem next_continuousAt (H : Hyp μ m φ A α i0) {K : ℝ} (hK : 0 < K) :
    ContinuousAt (next μ m φ A α s δ) K := by
  have hL := Leq_continuousAt H hK
  show ContinuousAt (fun x => s * (A * x ^ α * Leq μ m φ A α x ^ (1 - α)) + (1 - δ) * x) K
  exact (continuousAt_const.mul ((continuousAt_const.mul
    (Real.continuousAt_rpow_const K α (Or.inl hK.ne'))).mul
    (hL.rpow_const (Or.inr (by linarith [H.hα1]))))).add (continuousAt_const.mul continuousAt_id)

theorem next_continuousOn (H : Hyp μ m φ A α i0) :
    ContinuousOn (next μ m φ A α s δ) (Ioi 0) :=
  fun _ hK => (next_continuousAt H (Set.mem_Ioi.mp hK)).continuousWithinAt

/-! ## The replacement intensity `k_s` -/

theorem ks_pos (hA : 0 < A) (hs : 0 < s) (hδ : 0 < δ) : 0 < ks A α s δ := by
  unfold ks
  exact Real.rpow_pos_of_pos (by positivity) _

theorem ks_rpow (hα1 : α < 1) (hA : 0 < A) (hs : 0 < s) (hδ : 0 < δ) :
    ks A α s δ ^ (α - 1) = δ / (s * A) := by
  have h0 : 0 ≤ s * A / δ := by positivity
  have hne : (1 : ℝ) - α ≠ 0 := by linarith
  unfold ks
  have e : 1 / (1 - α) * (α - 1) = (-1 : ℝ) := by
    rw [div_mul_eq_mul_div, one_mul, div_eq_iff hne]
    ring
  rw [← Real.rpow_mul h0, e, Real.rpow_neg_one, inv_div]

theorem ks_pow_one_sub (hα1 : α < 1) (hA : 0 < A) (hs : 0 < s) (hδ : 0 < δ) :
    ks A α s δ ^ (1 - α) = s * A / δ := by
  have h0 : 0 ≤ s * A / δ := by positivity
  have hne : (1 : ℝ) - α ≠ 0 := by linarith
  unfold ks
  rw [← Real.rpow_mul h0, one_div_mul_cancel hne, Real.rpow_one]

theorem rpow_eq_mul (α k : ℝ) (hk : 0 < k) : k ^ α = k ^ (α - 1) * k := by
  rw [Real.rpow_sub_one hk.ne', div_mul_cancel₀ _ hk.ne']

theorem sA_div (hA : 0 < A) (hs : 0 < s) : s * A * (δ / (s * A)) = δ := by
  have h1 : s * A ≠ 0 := (mul_pos hs hA).ne'
  rw [mul_div_assoc', mul_div_right_comm, div_self h1, one_mul]

theorem ks_identity (hα1 : α < 1) (hA : 0 < A) (hs : 0 < s) (hδ : 0 < δ) :
    s * A * ks A α s δ ^ α = δ * ks A α s δ := by
  rw [rpow_eq_mul α _ (ks_pos hA hs hδ), ks_rpow hα1 hA hs hδ]
  have := sA_div (δ := δ) hA hs
  linear_combination ks A α s δ * this

/-- `ψ k = s A k^(α-1) - δ`: positive below `k_s`, zero at `k_s`, negative above. -/
def psi (A α s δ k : ℝ) : ℝ := s * A * k ^ (α - 1) - δ

theorem psi_ks (hα1 : α < 1) (hA : 0 < A) (hs : 0 < s) (hδ : 0 < δ) :
    psi A α s δ (ks A α s δ) = 0 := by
  unfold psi
  rw [ks_rpow hα1 hA hs hδ, sA_div hA hs, sub_self]

theorem psi_strictAnti (hα1 : α < 1) (hA : 0 < A) (hs : 0 < s) {k₁ k₂ : ℝ} (h₁ : 0 < k₁)
    (h12 : k₁ < k₂) : psi A α s δ k₂ < psi A α s δ k₁ := by
  unfold psi
  have := Real.rpow_lt_rpow_of_neg h₁ h12 (by linarith : α - 1 < 0)
  have hsA : 0 < s * A := mul_pos hs hA
  have := mul_lt_mul_of_pos_left this hsA
  linarith

theorem psi_pos_of_lt (hα1 : α < 1) (hA : 0 < A) (hs : 0 < s) (hδ : 0 < δ) {k : ℝ}
    (hk : 0 < k) (h : k < ks A α s δ) : 0 < psi A α s δ k := by
  have := psi_strictAnti (δ := δ) hα1 hA hs hk h
  rw [psi_ks hα1 hA hs hδ] at this
  exact this

theorem psi_neg_of_gt (hα1 : α < 1) (hA : 0 < A) (hs : 0 < s) (hδ : 0 < δ) {k : ℝ}
    (h : ks A α s δ < k) : psi A α s δ k < 0 := by
  have := psi_strictAnti (δ := δ) hα1 hA hs (ks_pos hA hs hδ) h
  rw [psi_ks hα1 hA hs hδ] at this
  exact this

theorem psi_nonneg_of_le (hα1 : α < 1) (hA : 0 < A) (hs : 0 < s) (hδ : 0 < δ) {k : ℝ}
    (hk : 0 < k) (h : k ≤ ks A α s δ) : 0 ≤ psi A α s δ k := by
  rcases h.lt_or_eq with h | h
  · exact (psi_pos_of_lt hα1 hA hs hδ hk h).le
  · rw [h, psi_ks hα1 hA hs hδ]

theorem psi_nonpos_of_ge (hα1 : α < 1) (hA : 0 < A) (hs : 0 < s) (hδ : 0 < δ) {k : ℝ}
    (h : ks A α s δ ≤ k) : psi A α s δ k ≤ 0 := by
  rcases h.lt_or_eq with h | h
  · exact (psi_neg_of_gt hα1 hA hs hδ h).le
  · rw [← h, psi_ks hα1 hA hs hδ]

/-- **The one-step gap.** With `k = K / L`, `next K - K = L k ψ(k)`. -/
theorem gap (H : Hyp μ m φ A α i0) {K : ℝ} (hK : 0 < K) :
    next μ m φ A α s δ K - K =
      Leq μ m φ A α K * (K / Leq μ m φ A α K) * psi A α s δ (K / Leq μ m φ A α K) := by
  have hL := (Leq_spec H hK).1
  set L := Leq μ m φ A α K with hLdef
  set k := K / L with hk
  have hk0 : 0 < k := div_pos hK hL
  have hKk : K = k * L := by rw [hk, div_mul_cancel₀ _ hL.ne']
  have hsc : output A α K L = L * (A * k ^ α) := by
    rw [output_eq, hKk]
    exact LabourCapitalCRS.scale α A k L hk0 hL
  unfold next psi
  rw [← hLdef, hsc, rpow_eq_mul α k hk0]
  rw [hKk]
  ring

theorem up_below (H : Hyp μ m φ A α i0) (hs : 0 < s) (hδ : 0 < δ) {K : ℝ} (hK : 0 < K)
    (h : K ≤ Klo μ φ i0 A α s δ) : K ≤ next μ m φ A α s δ K := by
  have hL := (Leq_spec H hK).1
  have hlo := (Leq_bounds H hK).1
  have hk0 : 0 < K / Leq μ m φ A α K := div_pos hK hL
  have hkle : K / Leq μ m φ A α K ≤ ks A α s δ := by
    rw [div_le_iff₀ hL]
    calc K ≤ ks A α s δ * lo μ φ i0 := h
      _ ≤ ks A α s δ * Leq μ m φ A α K :=
          mul_le_mul_of_nonneg_left hlo (ks_pos H.hA hs hδ).le
  have hψ := psi_nonneg_of_le H.hα1 H.hA hs hδ hk0 hkle
  have := gap (s := s) (δ := δ) H hK
  have hprod : 0 ≤ Leq μ m φ A α K * (K / Leq μ m φ A α K) * psi A α s δ (K / Leq μ m φ A α K) :=
    mul_nonneg (mul_pos hL hk0).le hψ
  linarith

theorem down_above (H : Hyp μ m φ A α i0) (hs : 0 < s) (hδ : 0 < δ) {K : ℝ} (hK : 0 < K)
    (h : Khi μ A α s δ ≤ K) : next μ m φ A α s δ K ≤ K := by
  have hL := (Leq_spec H hK).1
  have hhi := (Leq_bounds H hK).2
  have hk0 : 0 < K / Leq μ m φ A α K := div_pos hK hL
  have hkge : ks A α s δ ≤ K / Leq μ m φ A α K := by
    rw [le_div_iff₀ hL]
    calc ks A α s δ * Leq μ m φ A α K ≤ ks A α s δ * Lam μ :=
          mul_le_mul_of_nonneg_left hhi (ks_pos H.hA hs hδ).le
      _ ≤ K := h
  have hψ := psi_nonpos_of_ge H.hα1 H.hA hs hδ hkge
  have := gap (s := s) (δ := δ) H hK
  have hprod : Leq μ m φ A α K * (K / Leq μ m φ A α K) * psi A α s δ (K / Leq μ m φ A α K) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (mul_pos hL hk0).le hψ
  linarith

omit [Fintype I] in
theorem Klo_pos (H : Hyp μ m φ A α i0) (hs : 0 < s) (hδ : 0 < δ) : 0 < Klo μ φ i0 A α s δ :=
  mul_pos (ks_pos H.hA hs hδ) (lo_pos H)

theorem Klo_le_Khi (H : Hyp μ m φ A α i0) (hs : 0 < s) (hδ : 0 < δ) :
    Klo μ φ i0 A α s δ ≤ Khi μ A α s δ := by
  have h1 := Leq_bounds H (K := 1) one_pos
  exact mul_le_mul_of_nonneg_left (h1.1.trans h1.2) (ks_pos H.hA hs hδ).le

theorem Khi_pos (H : Hyp μ m φ A α i0) (hs : 0 < s) (hδ : 0 < δ) : 0 < Khi μ A α s δ :=
  lt_of_lt_of_le (Klo_pos H hs hδ) (Klo_le_Khi H hs hδ)

/-- `[K_lo, K_hi]` maps into itself. -/
theorem invariant (H : Hyp μ m φ A α i0) (hs : 0 < s) (hδ : 0 < δ) (hδ1 : δ ≤ 1) {K : ℝ}
    (h1 : Klo μ φ i0 A α s δ ≤ K) (h2 : K ≤ Khi μ A α s δ) :
    Klo μ φ i0 A α s δ ≤ next μ m φ A α s δ K ∧ next μ m φ A α s δ K ≤ Khi μ A α s δ := by
  have hlo := Klo_pos H hs hδ
  have hhi := Khi_pos H hs hδ
  constructor
  · exact (up_below H hs hδ hlo le_rfl).trans (next_mono H hs.le hδ1 hlo h1)
  · exact (next_mono H hs.le hδ1 (lt_of_lt_of_le hlo h1) h2).trans
      (down_above H hs hδ hhi le_rfl)

/-- **The path is well defined, positive and bounded.** -/
theorem path_bounds (H : Hyp μ m φ A α i0) (hs : 0 < s) (hδ : 0 < δ) (hδ1 : δ ≤ 1) {K₀ : ℝ}
    (h₀ : 0 < K₀) (t : ℕ) :
    0 < capPath μ m φ A α s δ K₀ t ∧
      min K₀ (Klo μ φ i0 A α s δ) ≤ capPath μ m φ A α s δ K₀ t ∧
      capPath μ m φ A α s δ K₀ t ≤ max K₀ (Khi μ A α s δ) ∧
      lo μ φ i0 ≤ labPath μ m φ A α s δ K₀ t ∧ labPath μ m φ A α s δ K₀ t ≤ Lam μ := by
  have hlo := Klo_pos H hs hδ
  have hhi := Khi_pos H hs hδ
  have hK : ∀ t, min K₀ (Klo μ φ i0 A α s δ) ≤ capPath μ m φ A α s δ K₀ t ∧
      capPath μ m φ A α s δ K₀ t ≤ max K₀ (Khi μ A α s δ) := by
    intro t
    induction t with
    | zero => exact ⟨min_le_left _ _, le_max_left _ _⟩
    | succ t ih =>
      set K := capPath μ m φ A α s δ K₀ t with hKdef
      have hKpos : 0 < K := lt_of_lt_of_le (lt_min h₀ hlo) ih.1
      show min K₀ (Klo μ φ i0 A α s δ) ≤ next μ m φ A α s δ K ∧
        next μ m φ A α s δ K ≤ max K₀ (Khi μ A α s δ)
      constructor
      · rcases le_or_gt K (Klo μ φ i0 A α s δ) with h | h
        · exact ih.1.trans (up_below H hs hδ hKpos h)
        · exact (min_le_right _ _).trans
            ((up_below H hs hδ hlo le_rfl).trans (next_mono H hs.le hδ1 hlo h.le))
      · rcases le_or_gt K (Khi μ A α s δ) with h | h
        · exact ((next_mono H hs.le hδ1 hKpos h).trans (down_above H hs hδ hhi le_rfl)).trans
            (le_max_right _ _)
        · exact (down_above H hs hδ hKpos h.le).trans ih.2
  have hpos : 0 < capPath μ m φ A α s δ K₀ t := lt_of_lt_of_le (lt_min h₀ hlo) (hK t).1
  have hb := Leq_bounds H hpos
  exact ⟨hpos, (hK t).1, (hK t).2, hb.1, hb.2⟩

end LabourTransition

#print axioms LabourTransition.step_path
#print axioms LabourTransition.output_pos
#print axioms LabourTransition.next_pos
#print axioms LabourTransition.output_mono
#print axioms LabourTransition.next_mono
#print axioms LabourTransition.next_continuousAt
#print axioms LabourTransition.next_continuousOn
#print axioms LabourTransition.ks_pos
#print axioms LabourTransition.ks_rpow
#print axioms LabourTransition.ks_pow_one_sub
#print axioms LabourTransition.rpow_eq_mul
#print axioms LabourTransition.sA_div
#print axioms LabourTransition.ks_identity
#print axioms LabourTransition.psi_ks
#print axioms LabourTransition.psi_strictAnti
#print axioms LabourTransition.psi_pos_of_lt
#print axioms LabourTransition.psi_neg_of_gt
#print axioms LabourTransition.psi_nonneg_of_le
#print axioms LabourTransition.psi_nonpos_of_ge
#print axioms LabourTransition.gap
#print axioms LabourTransition.up_below
#print axioms LabourTransition.down_above
#print axioms LabourTransition.Klo_pos
#print axioms LabourTransition.Klo_le_Khi
#print axioms LabourTransition.Khi_pos
#print axioms LabourTransition.invariant
#print axioms LabourTransition.path_bounds
