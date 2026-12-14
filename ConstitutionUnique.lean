import UnifiedConstitution

/-! Stage 833: the numbers of the unified constitution are unique.

832 proves that a unified constitution exists but not that it is unique. Here:

(i)   `return_unique`: the self-fulfilling return of 827 is unique. If `R, R' ≥ 1` both solve `(R − 1) S(R) = n`
      and `S(1) > 0`, then `R = R'`. The left side is strictly increasing on `[1, ∞)`: `R − 1` rises and `S` does
      not fall (827 `S_mono`).
(ii)  `numbers_unique`: take two unified constitutions in the sense of 832, with allocations `x, x'`, tests
      `σ, σ'` and returns `R, R'`. Then the cash yield, the foreign share, the guaranteed payout, the home dividend,
      the evidence inflow, the return, the contributions of every household and the fund's inflow are the same in
      both. Two optimal allocations have the same value, two best tests the same inflow, and then (i) applies.
(iii) `alloc_not_unique`, `test_not_unique`: the allocation and the test themselves need not be unique. With two
      energy uses of equal value and one unit of budget, putting the unit in either use is optimal. With
      `α ≡ 0` and `β ≡ 0` every feasible test gives the same inflow.

So everything the members, the investor and the claimants receive is pinned down by the primitives; only the
physical split between equally valued energy uses and the choice between equally good tests are free. -/
noncomputable section
open scoped BigOperators
open Finset Set

namespace ConstitutionUnique

variable {H : Type*} [Fintype H]

/-- (i) The self-fulfilling return is unique. -/
theorem return_unique {δ w y : H → ℝ} (hδ : ∀ h, 0 < δ h) (hy : ∀ h, 0 < y h)
    (hS1 : 0 < IncomeFixedPoint.S δ w y 1) {n R R' : ℝ} (hR : 1 ≤ R) (hR' : 1 ≤ R')
    (e : (R - 1) * IncomeFixedPoint.S δ w y R = n) (e' : (R' - 1) * IncomeFixedPoint.S δ w y R' = n) :
    R = R' := by
  have key : ∀ a b : ℝ, 1 ≤ a → a < b →
      (a - 1) * IncomeFixedPoint.S δ w y a < (b - 1) * IncomeFixedPoint.S δ w y b := by
    intro a b ha hab
    have hmon := IncomeFixedPoint.S_mono (w := w) hδ hy (lt_of_lt_of_le one_pos ha) hab.le
    have hb1 := IncomeFixedPoint.S_mono (w := w) hδ hy one_pos (ha.trans hab.le)
    have hSb : 0 < IncomeFixedPoint.S δ w y b := hS1.trans_le hb1
    calc (a - 1) * IncomeFixedPoint.S δ w y a ≤ (a - 1) * IncomeFixedPoint.S δ w y b :=
          mul_le_mul_of_nonneg_left hmon (by linarith)
      _ < (b - 1) * IncomeFixedPoint.S δ w y b := mul_lt_mul_of_pos_right (by linarith) hSb
  rcases lt_trichotomy R R' with h | h | h
  · have := key R R' hR h; linarith
  · exact h
  · have := key R' R hR' h; linarith

/-- (ii) The numbers of two unified constitutions agree. -/
theorem numbers_unique {δ w yo : H → ℝ} (hδ : ∀ h, 0 < δ h) (hy : ∀ h, 0 < yo h)
    (hS1 : 0 < IncomeFixedPoint.S δ w yo 1)
    {ι : Type*} [Fintype ι] {cp v : ι → ℝ} {Eg : ℝ} {x x' : ι → ℝ}
    (hx : EnergyAllocation.feasible cp Eg x)
    (hxo : ∀ z, EnergyAllocation.feasible cp Eg z → EnergyAllocation.value v z ≤ EnergyAllocation.value v x)
    (hx' : EnergyAllocation.feasible cp Eg x')
    (hxo' : ∀ z, EnergyAllocation.feasible cp Eg z → EnergyAllocation.value v z ≤ EnergyAllocation.value v x')
    {al be : ℝ → ℝ} {πp D wf B k : ℝ} {σ σ' : ℝ}
    (hσ : σ ∈ GeneralEvidence.feas al B k)
    (hσo : ∀ s ∈ GeneralEvidence.feas al B k, GeneralEvidence.flg πp D wf al be s ≤ GeneralEvidence.flg πp D wf al be σ)
    (hσ' : σ' ∈ GeneralEvidence.feas al B k)
    (hσo' : ∀ s ∈ GeneralEvidence.feas al B k,
      GeneralEvidence.flg πp D wf al be s ≤ GeneralEvidence.flg πp D wf al be σ')
    {δb K0 Q R R' : ℝ} (hR : 1 ≤ R) (hR' : 1 ≤ R')
    (e : (R - 1) * IncomeFixedPoint.S δ w yo R = GeneralEvidence.flg πp D wf al be σ +
      (1 - Q / ((EnergyAllocation.value v x - δb) * K0)) * ((EnergyAllocation.value v x - δb) * K0))
    (e' : (R' - 1) * IncomeFixedPoint.S δ w yo R' = GeneralEvidence.flg πp D wf al be σ' +
      (1 - Q / ((EnergyAllocation.value v x' - δb) * K0)) * ((EnergyAllocation.value v x' - δb) * K0)) :
    EnergyAllocation.value v x = EnergyAllocation.value v x' ∧
    GeneralEvidence.flg πp D wf al be σ = GeneralEvidence.flg πp D wf al be σ' ∧
    R = R' ∧
    (∀ h, IncomeFixedPoint.ts (δ h) (w h) (yo h) R = IncomeFixedPoint.ts (δ h) (w h) (yo h) R') ∧
    IncomeFixedPoint.S δ w yo R = IncomeFixedPoint.S δ w yo R' := by
  have hv : EnergyAllocation.value v x = EnergyAllocation.value v x' := le_antisymm (hxo' x hx) (hxo x' hx')
  have hf : GeneralEvidence.flg πp D wf al be σ = GeneralEvidence.flg πp D wf al be σ' :=
    le_antisymm (hσo' σ hσ) (hσo σ' hσ')
  rw [← hv, ← hf] at e'
  have hRR := return_unique hδ hy hS1 hR hR' e e'
  subst hRR
  exact ⟨hv, hf, rfl, fun _ => rfl, rfl⟩

/-- (iii) The allocation need not be unique: two uses of equal value, one unit of budget; both corners are optimal. -/
theorem alloc_not_unique :
    let cp : Fin 2 → ℝ := fun _ => 1
    let v : Fin 2 → ℝ := fun _ => 1
    let x : Fin 2 → ℝ := fun i => if i = 0 then 1 else 0
    let x' : Fin 2 → ℝ := fun i => if i = 0 then 0 else 1
    x ≠ x' ∧ EnergyAllocation.feasible cp 1 x ∧ EnergyAllocation.feasible cp 1 x' ∧
      (∀ z, EnergyAllocation.feasible cp 1 z → EnergyAllocation.value v z ≤ EnergyAllocation.value v x) ∧
      (∀ z, EnergyAllocation.feasible cp 1 z → EnergyAllocation.value v z ≤ EnergyAllocation.value v x') := by
  intro cp v x x'
  have hvx : EnergyAllocation.value v x = 1 := by simp [EnergyAllocation.value, x, v]
  have hvx' : EnergyAllocation.value v x' = 1 := by simp [EnergyAllocation.value, x', v, Fin.sum_univ_two]
  have hz : ∀ z, EnergyAllocation.feasible cp 1 z → EnergyAllocation.value v z ≤ 1 := fun z hz => by
    have := hz.2
    simpa [EnergyAllocation.value, v] using this
  refine ⟨fun h => by simpa [x, x'] using congrFun h 0, ⟨fun i => ?_, ?_⟩, ⟨fun i => ?_, ?_⟩,
    fun z h => (hz z h).trans hvx.ge, fun z h => (hz z h).trans hvx'.ge⟩
  · fin_cases i <;> simp [x, cp]
  · simp [x]
  · fin_cases i <;> simp [x', cp]
  · simp [x', Fin.sum_univ_two]

/-- (iii) The test need not be unique: with no errors every test gives the same inflow. -/
theorem test_not_unique (πp D wf : ℝ) (σ σ' : ℝ) :
    GeneralEvidence.flg πp D wf (fun _ => 0) (fun _ => 0) σ =
      GeneralEvidence.flg πp D wf (fun _ => 0) (fun _ => 0) σ' := by
  simp [GeneralEvidence.flg]

#print axioms ConstitutionUnique.return_unique
#print axioms ConstitutionUnique.numbers_unique
#print axioms ConstitutionUnique.alloc_not_unique
#print axioms ConstitutionUnique.test_not_unique

end ConstitutionUnique
