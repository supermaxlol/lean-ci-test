import Mathlib

/-! Stage 815 (draft): allocating scarce energy between competing uses; the bottleneck and the shadow price.

(a) Bottleneck. Useful computation is `Q = min H (min (Eg / e) (min C (min N Dm)))` (paper §3.2): hardware, energy
per unit `e > 0`, cooling, network, demand. `q_le`: `Q` is at most each input; `more_H_useless`,
`more_energy_useless`: when hardware (or energy) is not the binding input, adding more of it leaves `Q` unchanged.

(b) Allocation. Energy `E ≥ 0` is split among finitely many uses `i` (AI compute, mining, export, domestic supply).
Use `i` returns `v i` per unit of energy (net of its other costs; for export, the export price) and can absorb at
most `cap i ≥ 0` (its bottleneck from (a)). An allocation `x` is feasible when `0 ≤ x i ≤ cap i` and `∑ x ≤ E`.

(i)   `opt_exists`: an optimal allocation exists.
(ii)  `shadow_optimal`: if `x` is feasible and there is a price `λ ≥ 0` with: `x i > 0 → v i ≥ λ`,
      `x i < cap i → v i ≤ λ`, and `λ > 0 → ∑ x = E`, then `x` is optimal. `λ` is the opportunity cost of energy:
      a use receives energy only if it returns at least `λ`, and every use returning more than `λ` is filled.
(iii) `exchange`: at an optimum, if use `i` gets energy while a use `j` with spare capacity returns more, `v j > v i`,
      moving energy from `i` to `j` raises the value: so at an optimum every use with energy returns at least as
      much as every use left with spare capacity.

Sharp: returns are linear in energy within each use (constant price per unit); time, storage and the grid's
reliability needs are outside the model. -/
noncomputable section

namespace EnergyAllocation

def Q (H Eg e C N Dm : ℝ) : ℝ := min H (min (Eg / e) (min C (min N Dm)))

theorem q_le (H Eg e C N Dm : ℝ) :
    Q H Eg e C N Dm ≤ H ∧ Q H Eg e C N Dm ≤ Eg / e ∧ Q H Eg e C N Dm ≤ C ∧
      Q H Eg e C N Dm ≤ N ∧ Q H Eg e C N Dm ≤ Dm := by
  unfold Q
  refine ⟨min_le_left _ _, ?_, ?_, ?_, ?_⟩
  · exact le_trans (min_le_right _ _) (min_le_left _ _)
  · exact le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _))
  · exact le_trans (min_le_right _ _) (le_trans (min_le_right _ _)
      (le_trans (min_le_right _ _) (min_le_left _ _)))
  · exact le_trans (min_le_right _ _) (le_trans (min_le_right _ _)
      (le_trans (min_le_right _ _) (min_le_right _ _)))

theorem more_H_useless {H H' Eg e C N Dm : ℝ} (hb : Q H Eg e C N Dm < H) (h : H ≤ H') :
    Q H' Eg e C N Dm = Q H Eg e C N Dm := by
  unfold Q at *
  have hr : min (Eg / e) (min C (min N Dm)) < H := by
    by_contra hc; rw [not_lt] at hc; rw [min_eq_left hc] at hb; exact lt_irrefl _ hb
  rw [min_eq_right (le_of_lt (lt_of_lt_of_le hr h)), min_eq_right hr.le]

theorem more_energy_useless {H Eg Eg' e C N Dm : ℝ} (he : 0 < e) (hb : Q H Eg e C N Dm < Eg / e)
    (h : Eg ≤ Eg') : Q H Eg' e C N Dm = Q H Eg e C N Dm := by
  unfold Q at *
  have hle : Eg / e ≤ Eg' / e := div_le_div_of_nonneg_right h he.le
  rcases le_total H (min (Eg / e) (min C (min N Dm))) with h1 | h1
  · rw [min_eq_left h1, min_eq_left (le_trans h1 (min_le_min hle le_rfl))]
  · rw [min_eq_right h1] at hb ⊢
    have hr : min C (min N Dm) < Eg / e := by
      by_contra hc; rw [not_lt] at hc; rw [min_eq_left hc] at hb; exact lt_irrefl _ hb
    rw [min_eq_right hr.le] at hb ⊢
    rw [min_eq_right (le_of_lt (lt_of_lt_of_le hr hle)), min_eq_right hr.le]
    rw [min_eq_right hr.le] at h1
    exact (min_eq_right h1).symm ▸ rfl

variable {ι : Type*} [Fintype ι]

def feasible (cap : ι → ℝ) (E : ℝ) (x : ι → ℝ) : Prop :=
  (∀ i, 0 ≤ x i ∧ x i ≤ cap i) ∧ ∑ i, x i ≤ E

def value (v x : ι → ℝ) : ℝ := ∑ i, v i * x i

theorem opt_exists {cap v : ι → ℝ} {E : ℝ} (hcap : ∀ i, 0 ≤ cap i) (hE : 0 ≤ E) :
    ∃ x, feasible cap E x ∧ ∀ y, feasible cap E y → value v y ≤ value v x := by
  let F : Set (ι → ℝ) := Set.pi Set.univ (fun i => Set.Icc 0 (cap i)) ∩ {x | ∑ i, x i ≤ E}
  have hc : IsCompact F := (isCompact_univ_pi (fun i => isCompact_Icc)).inter_right
    (isClosed_le (continuous_finset_sum _ (fun i _ => continuous_apply i)) continuous_const)
  have hne : F.Nonempty := ⟨0, fun i _ => ⟨le_rfl, hcap i⟩, by simp [hE]⟩
  have hcont : Continuous (fun x : ι → ℝ => value v x) :=
    continuous_finset_sum _ (fun i _ => continuous_const.mul (continuous_apply i))
  obtain ⟨x, hx, hmax⟩ := hc.exists_isMaxOn hne hcont.continuousOn
  have hfe : ∀ y, feasible cap E y ↔ y ∈ F := by
    intro y
    simp only [feasible, F, Set.mem_inter_iff, Set.mem_pi, Set.mem_univ, true_implies, Set.mem_Icc,
      Set.mem_setOf_eq]
  exact ⟨x, (hfe x).2 hx, fun y hy => hmax ((hfe y).1 hy)⟩

theorem shadow_optimal {cap v x : ι → ℝ} {E l : ℝ} (hx : feasible cap E x) (hl : 0 ≤ l)
    (h1 : ∀ i, 0 < x i → l ≤ v i) (h2 : ∀ i, x i < cap i → v i ≤ l) (h3 : 0 < l → ∑ i, x i = E) :
    ∀ y, feasible cap E y → value v y ≤ value v x := by
  intro y hy
  have key : ∀ i, (v i - l) * (y i - x i) ≤ 0 := by
    intro i
    rcases lt_trichotomy (v i) l with h | h | h
    · have hx0 : x i = 0 := by
        by_contra hne
        exact absurd (h1 i (lt_of_le_of_ne (hx.1 i).1 (Ne.symm hne))) (not_le.2 h)
      rw [hx0]; nlinarith [(hy.1 i).1]
    · rw [h]; simp
    · have hxc : x i = cap i := by
        by_contra hne
        exact absurd (h2 i (lt_of_le_of_ne (hx.1 i).2 hne)) (not_le.2 h)
      rw [hxc]; nlinarith [(hy.1 i).2]
  have hsum : ∑ i, (v i - l) * (y i - x i) ≤ 0 := Finset.sum_nonpos (fun i _ => key i)
  have hlam : l * (∑ i, y i - ∑ i, x i) ≤ 0 := by
    rcases eq_or_lt_of_le hl with h | h
    · rw [← h]; simp
    · rw [h3 h]; exact mul_nonpos_of_nonneg_of_nonpos hl (by linarith [hy.2])
  have expand : value v y - value v x = ∑ i, (v i - l) * (y i - x i) + l * (∑ i, y i - ∑ i, x i) := by
    unfold value
    rw [mul_sub, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib,
      ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl (fun i _ => by ring)
  linarith

theorem exchange [DecidableEq ι] {cap v x : ι → ℝ} {E : ℝ} (hx : feasible cap E x)
    (hopt : ∀ y, feasible cap E y → value v y ≤ value v x) {i j : ι} (hij : i ≠ j)
    (hi : 0 < x i) (hj : x j < cap j) : v j ≤ v i := by
  by_contra hlt
  rw [not_le] at hlt
  set ε := min (x i) (cap j - x j) with hε
  have hεpos : 0 < ε := lt_min hi (by linarith)
  let y : ι → ℝ := fun k => x k + (if k = j then ε else 0) - (if k = i then ε else 0)
  have hy : feasible cap E y := by
    refine ⟨fun k => ?_, ?_⟩
    · by_cases hkj : k = j
      · subst hkj
        have : ε ≤ cap k - x k := min_le_right _ _
        simp only [y, if_pos rfl, if_neg (Ne.symm hij)]
        exact ⟨by linarith [(hx.1 k).1], by linarith⟩
      · by_cases hki : k = i
        · subst hki
          have : ε ≤ x k := min_le_left _ _
          simp only [y, if_neg hkj, if_pos rfl]
          exact ⟨by linarith, by linarith [(hx.1 k).2]⟩
        · simp only [y, if_neg hkj, if_neg hki]
          exact ⟨by linarith [(hx.1 k).1], by linarith [(hx.1 k).2]⟩
    · have : ∑ k, y k = ∑ k, x k := by
        simp only [y, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_ite_eq',
          Finset.mem_univ, if_true]
        ring
      rw [this]; exact hx.2
  have hval : value v y = value v x + ε * (v j - v i) := by
    unfold value
    simp only [y, mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib, mul_ite, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, if_true]
    ring
  have := hopt y hy
  rw [hval] at this
  nlinarith

end EnergyAllocation
