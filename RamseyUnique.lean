/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import Mathlib
import RamseyFinite
import RamseyConcave

/-!
# The finite-horizon optimum is unique under strictly concave utility (Stage 998)

Setting of Stage 995: resources `f(K) = A K^α + (1-δ)K`, plans `k_0, ..., k_T` from `K_0`
with `0 ≤ k_{t+1} ≤ f(k_t)`, consumption `c_t = f(k_t) - k_{t+1}`, and value
`Σ_{t<T} β^t u(c_t)`. Here `0 ≤ α ≤ 1`, `0 ≤ A`, `K_0 ≥ 0` and `β > 0`. Utility `u` is
strictly concave and nondecreasing on `[0, ∞)`. No condition on `δ` is needed.

* `fK_mid`: `f` is midpoint concave on `[0, ∞)`: `(f(a) + f(b))/2 ≤ f((a+b)/2)`.
* `feasible_nonneg`: every capital stock of a feasible plan is nonnegative.
* `midpoint_feasible`: the average of two feasible plans is feasible.
* `mid_cons_ge`: at every date the average plan consumes at least the average of the two
  consumptions.
* `cons_unique`: two optimal plans have the same consumption at every date.
* `plan_unique`: two optimal plans are equal.

The argument: if two optimal plans consumed differently at some date, their average would be
feasible and, by strict concavity of `u`, would have a value above the common optimal value.

**Not claimed here.** Uniqueness when `u` is only concave, or when `β = 0`. Uniqueness for log
utility, which Stage 995 does not cover. Any uniqueness result for the infinite-horizon
problem.
-/

noncomputable section
open scoped BigOperators
open Finset

namespace RamseyUnique
open RamseyConcave RamseyFinite

/-- The average of two plans. -/
def mid {T : ℕ} (k k' : Fin (T + 1) → ℝ) : Fin (T + 1) → ℝ := fun i => (k i + k' i) / 2

/-- Consumption of a plan at date `t`. -/
def fcons (α A δ : ℝ) {T : ℕ} (k : Fin (T + 1) → ℝ) (t : Fin T) : ℝ :=
  fK α A δ (k t.castSucc) - k t.succ

theorem fK_mid (α A δ a b : ℝ) (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hA : 0 ≤ A) (ha : 0 ≤ a)
    (hb : 0 ≤ b) : (fK α A δ a + fK α A δ b) / 2 ≤ fK α A δ ((a + b) / 2) := by
  have hc : (1 / 2 : ℝ) * a ^ α + (1 / 2 : ℝ) * b ^ α ≤
      ((1 / 2 : ℝ) * a + (1 / 2 : ℝ) * b) ^ α :=
    (Real.concaveOn_rpow hα0 hα1).2 (Set.mem_Ici.2 ha) (Set.mem_Ici.2 hb) (by norm_num)
      (by norm_num) (by norm_num)
  have e : (1 / 2 : ℝ) * a + (1 / 2 : ℝ) * b = (a + b) / 2 := by ring
  rw [e] at hc
  have h := mul_le_mul_of_nonneg_left hc hA
  have e1 : A * ((1 / 2 : ℝ) * a ^ α + (1 / 2 : ℝ) * b ^ α) =
      (A * a ^ α + A * b ^ α) / 2 := by ring
  rw [e1] at h
  unfold fK
  linarith

theorem feasible_nonneg (α A δ K0 : ℝ) (T : ℕ) (hK0 : 0 ≤ K0) (k : Fin (T + 1) → ℝ)
    (hk : k ∈ feasible α A δ K0 T) (i : Fin (T + 1)) : 0 ≤ k i := by
  obtain ⟨hk0, hkt⟩ := (mem_feasible α A δ K0 T k).1 hk
  induction i using Fin.induction with
  | zero =>
    rw [hk0]
    exact hK0
  | succ t _ => exact (hkt t).1

theorem midpoint_feasible (α A δ K0 : ℝ) (T : ℕ) (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hA : 0 ≤ A)
    (hK0 : 0 ≤ K0) (k k' : Fin (T + 1) → ℝ) (hk : k ∈ feasible α A δ K0 T)
    (hk' : k' ∈ feasible α A δ K0 T) : mid k k' ∈ feasible α A δ K0 T := by
  obtain ⟨hk0, hkt⟩ := (mem_feasible α A δ K0 T k).1 hk
  obtain ⟨hk0', hkt'⟩ := (mem_feasible α A δ K0 T k').1 hk'
  refine (mem_feasible α A δ K0 T _).2 ⟨?_, fun t => ?_⟩
  · show (k 0 + k' 0) / 2 = K0
    rw [hk0, hk0']
    ring
  · have ha := feasible_nonneg α A δ K0 T hK0 k hk t.castSucc
    have hb := feasible_nonneg α A δ K0 T hK0 k' hk' t.castSucc
    have hf := fK_mid α A δ (k t.castSucc) (k' t.castSucc) hα0 hα1 hA ha hb
    have h1 := hkt t
    have h2 := hkt' t
    show 0 ≤ (k t.succ + k' t.succ) / 2 ∧
      (k t.succ + k' t.succ) / 2 ≤ fK α A δ ((k t.castSucc + k' t.castSucc) / 2)
    constructor
    · linarith
    · linarith

theorem mid_cons_ge (α A δ K0 : ℝ) (T : ℕ) (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hA : 0 ≤ A)
    (hK0 : 0 ≤ K0) (k k' : Fin (T + 1) → ℝ) (hk : k ∈ feasible α A δ K0 T)
    (hk' : k' ∈ feasible α A δ K0 T) (t : Fin T) :
    (fcons α A δ k t + fcons α A δ k' t) / 2 ≤ fcons α A δ (mid k k') t := by
  have ha := feasible_nonneg α A δ K0 T hK0 k hk t.castSucc
  have hb := feasible_nonneg α A δ K0 T hK0 k' hk' t.castSucc
  have hf := fK_mid α A δ (k t.castSucc) (k' t.castSucc) hα0 hα1 hA ha hb
  show (fK α A δ (k t.castSucc) - k t.succ + (fK α A δ (k' t.castSucc) - k' t.succ)) / 2 ≤
    fK α A δ ((k t.castSucc + k' t.castSucc) / 2) - (k t.succ + k' t.succ) / 2
  linarith

theorem cons_unique (α A δ β K0 : ℝ) (T : ℕ) (u : ℝ → ℝ) (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (hA : 0 ≤ A) (hK0 : 0 ≤ K0) (hβ : 0 < β) (hu : StrictConcaveOn ℝ (Set.Ici 0) u)
    (hmono : MonotoneOn u (Set.Ici 0)) (k k' : Fin (T + 1) → ℝ)
    (hk : k ∈ feasible α A δ K0 T) (hk' : k' ∈ feasible α A δ K0 T)
    (hopt : ∀ m ∈ feasible α A δ K0 T, value α A δ β u T m ≤ value α A δ β u T k)
    (hopt' : ∀ m ∈ feasible α A δ K0 T, value α A δ β u T m ≤ value α A δ β u T k')
    (t : Fin T) : fcons α A δ k t = fcons α A δ k' t := by
  obtain ⟨_, hkt⟩ := (mem_feasible α A δ K0 T k).1 hk
  obtain ⟨_, hkt'⟩ := (mem_feasible α A δ K0 T k').1 hk'
  have hc0 : ∀ i : Fin T, 0 ≤ fcons α A δ k i := fun i => by
    unfold fcons
    linarith [(hkt i).2]
  have hc0' : ∀ i : Fin T, 0 ≤ fcons α A δ k' i := fun i => by
    unfold fcons
    linarith [(hkt' i).2]
  have hcm : ∀ i : Fin T, (1 / 2 : ℝ) * fcons α A δ k i + (1 / 2 : ℝ) * fcons α A δ k' i ≤
      fcons α A δ (mid k k') i := fun i => by
    have := mid_cons_ge α A δ K0 T hα0 hα1 hA hK0 k k' hk hk' i
    linarith
  have hmid0 : ∀ i : Fin T,
      0 ≤ (1 / 2 : ℝ) * fcons α A δ k i + (1 / 2 : ℝ) * fcons α A δ k' i := fun i => by
    have h1 := hc0 i
    have h2 := hc0' i
    linarith
  have hmono' : ∀ i : Fin T,
      u ((1 / 2 : ℝ) * fcons α A δ k i + (1 / 2 : ℝ) * fcons α A δ k' i) ≤
        u (fcons α A δ (mid k k') i) := fun i =>
    hmono (Set.mem_Ici.2 (hmid0 i)) (Set.mem_Ici.2 ((hmid0 i).trans (hcm i))) (hcm i)
  have key : ∀ i : Fin T,
      u (fcons α A δ k i) + u (fcons α A δ k' i) ≤ 2 * u (fcons α A δ (mid k k') i) :=
    fun i => by
    have h1 : (1 / 2 : ℝ) * u (fcons α A δ k i) + (1 / 2 : ℝ) * u (fcons α A δ k' i) ≤
        u ((1 / 2 : ℝ) * fcons α A δ k i + (1 / 2 : ℝ) * fcons α A δ k' i) :=
      hu.concaveOn.2 (Set.mem_Ici.2 (hc0 i)) (Set.mem_Ici.2 (hc0' i)) (by norm_num)
        (by norm_num) (by norm_num)
    have h2 := hmono' i
    linarith
  by_contra hne
  have hstrict : u (fcons α A δ k t) + u (fcons α A δ k' t) <
      2 * u (fcons α A δ (mid k k') t) := by
    have h1 : (1 / 2 : ℝ) * u (fcons α A δ k t) + (1 / 2 : ℝ) * u (fcons α A δ k' t) <
        u ((1 / 2 : ℝ) * fcons α A δ k t + (1 / 2 : ℝ) * fcons α A δ k' t) :=
      hu.2 (Set.mem_Ici.2 (hc0 t)) (Set.mem_Ici.2 (hc0' t)) hne (by norm_num)
        (by norm_num) (by norm_num)
    have h2 := hmono' t
    linarith
  have hle : ∀ i ∈ (Finset.univ : Finset (Fin T)),
      β ^ (i : ℕ) * u (fcons α A δ k i) + β ^ (i : ℕ) * u (fcons α A δ k' i) ≤
        2 * (β ^ (i : ℕ) * u (fcons α A δ (mid k k') i)) := fun i _ => by
    have h := mul_le_mul_of_nonneg_left (key i) (pow_nonneg hβ.le (i : ℕ))
    have e1 : β ^ (i : ℕ) * (u (fcons α A δ k i) + u (fcons α A δ k' i)) =
        β ^ (i : ℕ) * u (fcons α A δ k i) + β ^ (i : ℕ) * u (fcons α A δ k' i) := by ring
    have e2 : β ^ (i : ℕ) * (2 * u (fcons α A δ (mid k k') i)) =
        2 * (β ^ (i : ℕ) * u (fcons α A δ (mid k k') i)) := by ring
    rw [e1, e2] at h
    exact h
  have hex : ∃ i ∈ (Finset.univ : Finset (Fin T)),
      β ^ (i : ℕ) * u (fcons α A δ k i) + β ^ (i : ℕ) * u (fcons α A δ k' i) <
        2 * (β ^ (i : ℕ) * u (fcons α A δ (mid k k') i)) := by
    refine ⟨t, Finset.mem_univ t, ?_⟩
    have h := mul_lt_mul_of_pos_left hstrict (pow_pos hβ (t : ℕ))
    have e1 : β ^ (t : ℕ) * (u (fcons α A δ k t) + u (fcons α A δ k' t)) =
        β ^ (t : ℕ) * u (fcons α A δ k t) + β ^ (t : ℕ) * u (fcons α A δ k' t) := by ring
    have e2 : β ^ (t : ℕ) * (2 * u (fcons α A δ (mid k k') t)) =
        2 * (β ^ (t : ℕ) * u (fcons α A δ (mid k k') t)) := by ring
    rw [e1, e2] at h
    exact h
  have hsum := Finset.sum_lt_sum hle hex
  rw [Finset.sum_add_distrib, ← Finset.mul_sum] at hsum
  have hv : value α A δ β u T k + value α A δ β u T k' <
      2 * value α A δ β u T (mid k k') := hsum
  have hm := hopt (mid k k') (midpoint_feasible α A δ K0 T hα0 hα1 hA hK0 k k' hk hk')
  have h1 := hopt' k hk
  linarith

theorem plan_unique (α A δ β K0 : ℝ) (T : ℕ) (u : ℝ → ℝ) (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (hA : 0 ≤ A) (hK0 : 0 ≤ K0) (hβ : 0 < β) (hu : StrictConcaveOn ℝ (Set.Ici 0) u)
    (hmono : MonotoneOn u (Set.Ici 0)) (k k' : Fin (T + 1) → ℝ)
    (hk : k ∈ feasible α A δ K0 T) (hk' : k' ∈ feasible α A δ K0 T)
    (hopt : ∀ m ∈ feasible α A δ K0 T, value α A δ β u T m ≤ value α A δ β u T k)
    (hopt' : ∀ m ∈ feasible α A δ K0 T, value α A δ β u T m ≤ value α A δ β u T k') :
    k = k' := by
  have hc := cons_unique α A δ β K0 T u hα0 hα1 hA hK0 hβ hu hmono k k' hk hk' hopt hopt'
  obtain ⟨hk0, _⟩ := (mem_feasible α A δ K0 T k).1 hk
  obtain ⟨hk0', _⟩ := (mem_feasible α A δ K0 T k').1 hk'
  funext i
  induction i using Fin.induction with
  | zero => rw [hk0, hk0']
  | succ t ih =>
    have h := hc t
    unfold fcons at h
    rw [ih] at h
    linarith

end RamseyUnique

#print axioms RamseyUnique.fK_mid
#print axioms RamseyUnique.feasible_nonneg
#print axioms RamseyUnique.midpoint_feasible
#print axioms RamseyUnique.mid_cons_ge
#print axioms RamseyUnique.cons_unique
#print axioms RamseyUnique.plan_unique
