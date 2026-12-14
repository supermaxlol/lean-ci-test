/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import Mathlib
import RamseyConcave

/-!
# An optimal finite-horizon capital path exists, with partial depreciation (Stage 995)

Resources `f(K) = A K^α + (1-δ)K` (Stage 979) with `0 ≤ α`, `0 ≤ A` and `δ ≤ 1`. Fix a horizon
`T` and a start `K_0 ≥ 0`. A plan is a vector of capital stocks `k_0, ..., k_T` with
`k_0 = K_0` and `0 ≤ k_{t+1} ≤ f(k_t)` for `t < T`. Consumption is `c_t = f(k_t) - k_{t+1}`,
so the plan never consumes a negative amount. The value of a plan is `Σ_{t<T} β^t u(c_t)`
for a utility function `u`. Terminal capital `k_T` is free and earns nothing.

* `mem_feasible`: membership in the feasible set unfolds to the constraints above.
* `fK_continuous`: `f` is continuous for `0 ≤ α`.
* `feasible_bounded`: on a feasible plan, `0 ≤ k_t ≤ B_t`, where `B_0 = K_0` and
  `B_{t+1} = f(B_t)`.
* `feasible_compact`: the feasible set is compact.
* `exists_optimal`: for every continuous utility `u` and every `β`, some feasible plan has the
  largest value among all feasible plans.
* `terminal_zero`: with horizon at least one, `β > 0` and strictly increasing `u`, every optimal
  plan leaves zero terminal capital.

The existence result is for continuous utility on the real line. Mathlib sets `log 0 = 0`, so
log utility is not covered: the feasible set contains plans with zero consumption, and there
the formula `Σ β^t log c_t` does not mean log utility.

**Not claimed here.** Existence for log utility, which needs a separate argument that optimal
consumption stays positive. Any Euler equation for the finite-horizon optimum. Any link between
the finite-horizon optimum and the infinite-horizon optimum of Stage 980.
-/

noncomputable section
open scoped BigOperators
open Finset

namespace RamseyFinite
open RamseyConcave

/-- The feasible plans of horizon `T` from `K0`. -/
def feasible (α A δ K0 : ℝ) (T : ℕ) : Set (Fin (T + 1) → ℝ) :=
  {k | k 0 = K0 ∧ ∀ t : Fin T, 0 ≤ k t.succ ∧ k t.succ ≤ fK α A δ (k t.castSucc)}

/-- The discounted value of a plan. -/
def value (α A δ β : ℝ) (u : ℝ → ℝ) (T : ℕ) (k : Fin (T + 1) → ℝ) : ℝ :=
  ∑ t : Fin T, β ^ (t : ℕ) * u (fK α A δ (k t.castSucc) - k t.succ)

/-- The largest capital reachable in `t` periods from `K0`. -/
def cap (α A δ K0 : ℝ) : ℕ → ℝ
  | 0 => K0
  | t + 1 => fK α A δ (cap α A δ K0 t)

theorem mem_feasible (α A δ K0 : ℝ) (T : ℕ) (k : Fin (T + 1) → ℝ) :
    k ∈ feasible α A δ K0 T ↔
      k 0 = K0 ∧ ∀ t : Fin T, 0 ≤ k t.succ ∧ k t.succ ≤ fK α A δ (k t.castSucc) :=
  Iff.rfl

theorem fK_continuous (α A δ : ℝ) (hα : 0 ≤ α) : Continuous (fK α A δ) := by
  show Continuous fun K : ℝ => A * K ^ α + (1 - δ) * K
  exact (continuous_const.mul (Real.continuous_rpow_const hα)).add
    (continuous_const.mul continuous_id)

theorem feasible_bounded (α A δ K0 : ℝ) (T : ℕ) (hα : 0 ≤ α) (hA : 0 ≤ A) (hδ1 : δ ≤ 1)
    (hK0 : 0 ≤ K0) (k : Fin (T + 1) → ℝ) (hk : k ∈ feasible α A δ K0 T) (i : Fin (T + 1)) :
    0 ≤ k i ∧ k i ≤ cap α A δ K0 (i : ℕ) := by
  obtain ⟨hk0, hkt⟩ := (mem_feasible α A δ K0 T k).1 hk
  have hmono : ∀ a b : ℝ, 0 ≤ a → a ≤ b → fK α A δ a ≤ fK α A δ b := by
    intro a b ha hab
    have h1 : A * a ^ α ≤ A * b ^ α :=
      mul_le_mul_of_nonneg_left (Real.rpow_le_rpow ha hab hα) hA
    have h2 : (1 - δ) * a ≤ (1 - δ) * b := mul_le_mul_of_nonneg_left hab (by linarith)
    unfold fK
    linarith
  induction i using Fin.induction with
  | zero =>
    refine ⟨by rw [hk0]; exact hK0, ?_⟩
    rw [hk0]
    simp [cap]
  | succ t ih =>
    refine ⟨(hkt t).1, ?_⟩
    have hc : cap α A δ K0 ((t.succ : Fin (T + 1)) : ℕ) =
        fK α A δ (cap α A δ K0 ((t.castSucc : Fin (T + 1)) : ℕ)) := by
      simp [cap]
    rw [hc]
    exact (hkt t).2.trans (hmono _ _ ih.1 ih.2)

theorem feasible_compact (α A δ K0 : ℝ) (T : ℕ) (hα : 0 ≤ α) (hA : 0 ≤ A) (hδ1 : δ ≤ 1)
    (hK0 : 0 ≤ K0) : IsCompact (feasible α A δ K0 T) := by
  have hf := fK_continuous α A δ hα
  have e : feasible α A δ K0 T = {k : Fin (T + 1) → ℝ | k 0 = K0} ∩
      ⋂ t : Fin T, ({k : Fin (T + 1) → ℝ | 0 ≤ k t.succ} ∩
        {k : Fin (T + 1) → ℝ | k t.succ ≤ fK α A δ (k t.castSucc)}) := by
    ext k
    simp only [mem_feasible, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_iInter]
  have hclosed : IsClosed (feasible α A δ K0 T) := by
    rw [e]
    exact (isClosed_eq (continuous_apply (0 : Fin (T + 1))) continuous_const).inter
      (isClosed_iInter fun t => (isClosed_le continuous_const (continuous_apply t.succ)).inter
        (isClosed_le (continuous_apply t.succ) (hf.comp (continuous_apply t.castSucc))))
  have hsub : feasible α A δ K0 T ⊆
      Set.pi Set.univ (fun i : Fin (T + 1) => Set.Icc (0 : ℝ) (cap α A δ K0 (i : ℕ))) :=
    fun k hk => Set.mem_univ_pi.2 fun i =>
      Set.mem_Icc.2 (feasible_bounded α A δ K0 T hα hA hδ1 hK0 k hk i)
  exact (isCompact_univ_pi fun i : Fin (T + 1) =>
    isCompact_Icc (a := (0 : ℝ)) (b := cap α A δ K0 (i : ℕ))).of_isClosed_subset hclosed hsub

theorem exists_optimal (α A δ β K0 : ℝ) (T : ℕ) (u : ℝ → ℝ) (hu : Continuous u)
    (hα : 0 ≤ α) (hA : 0 ≤ A) (hδ1 : δ ≤ 1) (hK0 : 0 ≤ K0) :
    ∃ k ∈ feasible α A δ K0 T, ∀ k' ∈ feasible α A δ K0 T,
      value α A δ β u T k' ≤ value α A δ β u T k := by
  have hf := fK_continuous α A δ hα
  have hfnn : ∀ K : ℝ, 0 ≤ K → 0 ≤ fK α A δ K := by
    intro K hK
    have h1 : 0 ≤ A * K ^ α := mul_nonneg hA (Real.rpow_nonneg hK α)
    have h2 : 0 ≤ (1 - δ) * K := mul_nonneg (by linarith) hK
    unfold fK
    linarith
  have hne : (feasible α A δ K0 T).Nonempty := by
    refine ⟨fun i => if i = 0 then K0 else 0,
      (mem_feasible α A δ K0 T _).2 ⟨by simp, fun t => ?_⟩⟩
    have h1 : (if t.succ = (0 : Fin (T + 1)) then K0 else 0) = 0 :=
      by simp
    have h2 : 0 ≤ (if t.castSucc = (0 : Fin (T + 1)) then K0 else 0) := by
      split_ifs
      · exact hK0
      · exact le_refl 0
    have h3 := hfnn _ h2
    show 0 ≤ (if t.succ = (0 : Fin (T + 1)) then K0 else 0) ∧
      (if t.succ = (0 : Fin (T + 1)) then K0 else 0) ≤
        fK α A δ (if t.castSucc = (0 : Fin (T + 1)) then K0 else 0)
    constructor
    · linarith
    · linarith
  have hcont : Continuous (value α A δ β u T) := by
    show Continuous fun k : Fin (T + 1) → ℝ =>
      ∑ t : Fin T, β ^ (t : ℕ) * u (fK α A δ (k t.castSucc) - k t.succ)
    exact continuous_finsetSum _ fun t _ => continuous_const.mul
      (hu.comp ((hf.comp (continuous_apply t.castSucc)).sub (continuous_apply t.succ)))
  obtain ⟨k, hk, hmax⟩ :=
    (feasible_compact α A δ K0 T hα hA hδ1 hK0).exists_isMaxOn hne hcont.continuousOn
  exact ⟨k, hk, fun k' hk' => isMaxOn_iff.1 hmax k' hk'⟩

theorem terminal_zero (α A δ β K0 : ℝ) (T : ℕ) (u : ℝ → ℝ) (hu : StrictMono u) (hβ : 0 < β)
    (k : Fin (T + 1 + 1) → ℝ) (hk : k ∈ feasible α A δ K0 (T + 1))
    (hopt : ∀ k' ∈ feasible α A δ K0 (T + 1),
      value α A δ β u (T + 1) k' ≤ value α A δ β u (T + 1) k) :
    k (Fin.last (T + 1)) = 0 := by
  obtain ⟨hk0, hkt⟩ := (mem_feasible α A δ K0 (T + 1) k).1 hk
  have hlast : (Fin.last T).succ = Fin.last (T + 1) := Fin.succ_last T
  have hnn : 0 ≤ k (Fin.last (T + 1)) := by
    rw [← hlast]
    exact (hkt (Fin.last T)).1
  by_contra hne
  have hpos : 0 < k (Fin.last (T + 1)) := lt_of_le_of_ne hnn (Ne.symm hne)
  have h0ne : (0 : Fin (T + 1 + 1)) ≠ Fin.last (T + 1) := fun h =>
    Fin.succ_ne_zero (Fin.last T) (hlast.trans h.symm)
  have hsucc_ne : ∀ i : Fin T,
      ((i.castSucc : Fin (T + 1)).succ : Fin (T + 1 + 1)) ≠ Fin.last (T + 1) := by
    intro i h
    exact (Fin.castSucc_lt_last i).ne (Fin.succ_inj.1 (h.trans hlast.symm))
  let k' : Fin (T + 1 + 1) → ℝ := fun i => if i = Fin.last (T + 1) then 0 else k i
  have hk'L : k' (Fin.last (T + 1)) = 0 := by simp [k']
  have hk'ne : ∀ i : Fin (T + 1 + 1), i ≠ Fin.last (T + 1) → k' i = k i :=
    fun i hi => by simp [k', hi]
  have hfeas : k' ∈ feasible α A δ K0 (T + 1) := by
    refine (mem_feasible α A δ K0 (T + 1) k').2 ⟨?_, fun t => ?_⟩
    · rw [hk'ne 0 h0ne]
      exact hk0
    · rw [hk'ne t.castSucc (Fin.castSucc_lt_last t).ne]
      by_cases ht : t.succ = Fin.last (T + 1)
      · rw [ht, hk'L]
        exact ⟨le_refl 0, (hkt t).1.trans (hkt t).2⟩
      · rw [hk'ne t.succ ht]
        exact hkt t
  have hdec : ∀ m : Fin (T + 1 + 1) → ℝ, value α A δ β u (T + 1) m =
      ∑ i : Fin T, β ^ (i : ℕ) * u (fK α A δ (m i.castSucc.castSucc) - m i.castSucc.succ) +
        β ^ T * u (fK α A δ (m (Fin.last T).castSucc) - m (Fin.last T).succ) := by
    intro m
    simp only [value, Fin.sum_univ_castSucc, Fin.val_castSucc, Fin.val_last]
  have hs : (∑ i : Fin T, β ^ (i : ℕ) *
        u (fK α A δ (k' i.castSucc.castSucc) - k' i.castSucc.succ)) =
      ∑ i : Fin T, β ^ (i : ℕ) * u (fK α A δ (k i.castSucc.castSucc) - k i.castSucc.succ) :=
    Finset.sum_congr rfl fun i _ => by
      rw [hk'ne i.castSucc.castSucc (Fin.castSucc_lt_last _).ne,
        hk'ne i.castSucc.succ (hsucc_ne i)]
  have hc : k' (Fin.last T).succ = 0 := (congrArg k' hlast).trans hk'L
  have hcs : k' (Fin.last T).castSucc = k (Fin.last T).castSucc :=
    hk'ne _ (Fin.castSucc_lt_last _).ne
  have hkl : 0 < k (Fin.last T).succ := by
    rw [hlast]
    exact hpos
  have hu' : u (fK α A δ (k (Fin.last T).castSucc) - k (Fin.last T).succ) <
      u (fK α A δ (k' (Fin.last T).castSucc) - k' (Fin.last T).succ) := by
    rw [hc, hcs]
    exact hu (by linarith)
  have hlt := mul_lt_mul_of_pos_left hu' (pow_pos hβ T)
  have hvk := hdec k
  have hvk' := hdec k'
  have hle := hopt k' hfeas
  linarith

end RamseyFinite

#print axioms RamseyFinite.mem_feasible
#print axioms RamseyFinite.fK_continuous
#print axioms RamseyFinite.feasible_bounded
#print axioms RamseyFinite.feasible_compact
#print axioms RamseyFinite.exists_optimal
#print axioms RamseyFinite.terminal_zero
