import ArrowDebreuGeneral

set_option linter.unusedSectionVars false

/-!
Stage 278: exact market clearing in the general Arrow–Debreu economy.

With strictly monotone utilities every price is strictly positive and supply equals
demand in every market. Builds on the stage-261 economy (`ArrowDebreuGeneral`).
-/

noncomputable section

open BigOperators Filter Topology MaximumTheorem GEOverlap

namespace ArrowDebreu

variable {I S : Type*} [Fintype I] [Fintype S] [Nonempty S]

namespace Economy

variable {J : Type*} [Fintype J] (E : Economy I J S)

/-- **Exact market clearing.** With strictly monotone utilities every price is strictly
positive and supply equals demand in every market. -/
theorem exact_equilibrium [Nonempty I]
    (hss : ∀ (i : I) (x x' : S → ℝ), E.U i x < E.U i x' → ∀ t : ℝ, 0 < t → t < 1 →
      E.U i x < E.U i ((1 - t) • x + t • x'))
    (hmono : ∀ (i : I) (x x' : S → ℝ), (∀ s, x s ≤ x' s) → x ≠ x' → E.U i x < E.U i x') :
    ∃ p ∈ priceSimplex S, (∀ s, 0 < p s) ∧ ∃ x : I → S → ℝ, ∃ y : J → S → ℝ,
      (∀ j, y j ∈ E.Y j ∧ ∀ y' ∈ E.Y j, val p y' ≤ val p (y j)) ∧
      (∀ i, x i ∈ budgetU p (val p (E.ω i) + ∑ j, E.θ i j * val p (y j)) ∧
        ∀ x' ∈ budgetU p (val p (E.ω i) + ∑ j, E.θ i j * val p (y j)),
          E.U i x' ≤ E.U i (x i)) ∧
      ∀ s, ∑ i, x i s = ∑ i, E.ω i s + ∑ j, y j s := by
  classical
  have hns : ∀ (i : I) (x : S → ℝ), (∀ s, 0 ≤ x s) →
      ∃ x' : S → ℝ, (∀ s, 0 ≤ x' s) ∧ E.U i x < E.U i x' := by
    intro i x hx0
    refine ⟨fun s => x s + 1, fun s => by linarith [hx0 s], ?_⟩
    apply hmono i x _ (fun s => by linarith)
    intro hEq
    have := congrFun hEq (Classical.arbitrary S)
    simp at this
  obtain ⟨p, hp, x, y, hy, hx, hf, hz⟩ := E.competitive_equilibrium hss hns
  have hpos : ∀ s, 0 < p s := by
    intro s
    by_contra hc
    have hps : p s = 0 := le_antisymm (not_lt.1 hc) (hp.1 s)
    let i : I := Classical.arbitrary I
    have hv : val p (fun r => x i r + (if r = s then (1 : ℝ) else 0)) = val p (x i) := by
      simp only [val, mul_add, Finset.sum_add_distrib, mul_ite, mul_one, mul_zero,
        Finset.sum_ite_eq', Finset.mem_univ, ite_true, hps, add_zero]
    have hmem : (fun r => x i r + (if r = s then (1 : ℝ) else 0))
        ∈ budgetU p (val p (E.ω i) + ∑ j, E.θ i j * val p (y j)) := by
      refine ⟨fun r => ?_, ?_⟩
      · have := (hx i).1.1 r
        beta_reduce
        split_ifs <;> linarith
      · rw [hv]; exact (hx i).1.2
    have hle := (hx i).2 _ hmem
    have hlt : E.U i (x i) < E.U i (fun r => x i r + (if r = s then (1 : ℝ) else 0)) := by
      apply hmono i (x i) _ (fun r => by split_ifs <;> linarith)
      intro hEq
      have := congrFun hEq s
      simp at this
    linarith
  refine ⟨p, hp, hpos, x, y, hy, hx, fun s => ?_⟩
  have h := hz s
  rcases mul_eq_zero.1 h with h0 | h0
  · exact absurd h0 (hpos s).ne'
  · linarith


end Economy

end ArrowDebreu

end

#print axioms ArrowDebreu.Economy.exact_equilibrium
