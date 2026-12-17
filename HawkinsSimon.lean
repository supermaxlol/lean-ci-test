import Mathlib

/-!
# Hawkins–Simon for input-output economies

A nonnegative input matrix `A` is *productive* when some strictly positive activity
vector `r` produces strictly more of every good than it uses: `A r < r`.

Main results, proved here directly on Mathlib with a min-ratio argument
(no Perron–Frobenius theory is needed):

* `nonneg_of_net_nonneg`: if `A` is productive and `A x ≤ x`, then `x ≥ 0`.
* `hawkins_simon`: `A` is productive iff `1 - A` is invertible with an entrywise
  nonnegative inverse.
* `leontief_unique`: for a productive `A`, every nonnegative final demand `c` has
  exactly one nonnegative gross output `x = A x + c`.
* `productive_transpose` and `price_unique`: productivity passes to the transpose, so
  every nonnegative value-added vector `v` has exactly one nonnegative price vector
  `p = p A + v`.
* `productive_iff_solution`: `A` is productive iff some strictly positive demand can be
  met by a nonnegative output.

Reference: the Hawkins–Simon equivalence as stated in M. H. Trinh, N.-M. Le-Phan and
H.-S. Ahn, *The networked input-output economic problem* (arXiv:2412.13564), and its
Lean formalization in `google-deepmind/formal-papers-2024` (`hawkinsSimon_tfae`,
items 1 and 2). The proofs below are independent and use only Mathlib.
-/

open Matrix

namespace HawkinsSimon

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- `A` is nonnegative and some strictly positive activity vector has strictly
positive net output. -/
def Productive (A : Matrix n n ℝ) : Prop :=
  (∀ i j, 0 ≤ A i j) ∧ ∃ r : n → ℝ, (∀ i, 0 < r i) ∧ ∀ i, (A *ᵥ r) i < r i

omit [DecidableEq n] in
/-- Min-ratio lemma: under a productive `A`, a vector whose net output `x - A x` is
nonnegative is itself nonnegative. -/
theorem nonneg_of_net_nonneg {A : Matrix n n ℝ} (hA : Productive A) {x : n → ℝ}
    (hx : ∀ i, (A *ᵥ x) i ≤ x i) : ∀ i, 0 ≤ x i := by
  obtain ⟨hA0, r, hr, hAr⟩ := hA
  by_contra hneg
  push Not at hneg
  obtain ⟨i1, hi1⟩ := hneg
  obtain ⟨i0, -, hmin⟩ :=
    Finset.exists_min_image Finset.univ (fun i => x i / r i) ⟨i1, Finset.mem_univ _⟩
  have hs_neg : x i0 / r i0 < 0 :=
    lt_of_le_of_lt (hmin i1 (Finset.mem_univ _)) (div_neg_of_neg_of_pos hi1 (hr i1))
  have hlow : ∀ j, x i0 / r i0 * r j ≤ x j := fun j => by
    have := hmin j (Finset.mem_univ _)
    rwa [le_div_iff₀ (hr j)] at this
  have hx0 : x i0 = x i0 / r i0 * r i0 := by rw [div_mul_cancel₀ _ (hr i0).ne']
  have h1 : x i0 / r i0 * (A *ᵥ r) i0 ≤ (A *ᵥ x) i0 := by
    simp only [mulVec, dotProduct, Finset.mul_sum]
    exact Finset.sum_le_sum fun j _ => by
      rw [mul_left_comm]; exact mul_le_mul_of_nonneg_left (hlow j) (hA0 i0 j)
  have h2 : x i0 / r i0 * r i0 < x i0 / r i0 * (A *ᵥ r) i0 :=
    mul_lt_mul_of_neg_left (hAr i0) hs_neg
  have h3 := hx i0
  linarith

omit [DecidableEq n] in
/-- Under a productive `A`, the only fixed point of `A` is zero. -/
theorem eq_zero_of_fixed {A : Matrix n n ℝ} (hA : Productive A) {x : n → ℝ}
    (hx : A *ᵥ x = x) : x = 0 := by
  funext i
  have h1 := nonneg_of_net_nonneg hA (x := x) (fun j => le_of_eq (congrFun hx j))
  have h2 := nonneg_of_net_nonneg hA (x := -x)
    (fun j => le_of_eq (by rw [mulVec_neg, hx]))
  have h3 := h2 i
  simp only [Pi.neg_apply] at h3
  show x i = 0
  linarith [h1 i]

theorem isUnit_one_sub {A : Matrix n n ℝ} (hA : Productive A) : IsUnit (1 - A) := by
  rw [← mulVec_injective_iff_isUnit]
  intro x y hxy
  have hz : (1 - A) *ᵥ (x - y) = 0 := by rw [mulVec_sub, hxy, sub_self]
  rw [sub_mulVec, one_mulVec] at hz
  exact sub_eq_zero.mp (eq_zero_of_fixed hA (sub_eq_zero.mp hz).symm)

theorem one_sub_mulVec_inv {A : Matrix n n ℝ} (hA : Productive A) (c : n → ℝ) :
    (1 - A) *ᵥ ((1 - A)⁻¹ *ᵥ c) = c := by
  rw [mulVec_mulVec, mul_nonsing_inv _ ((1 - A).isUnit_iff_isUnit_det.mp (isUnit_one_sub hA)),
    one_mulVec]

theorem inv_mulVec_nonneg {A : Matrix n n ℝ} (hA : Productive A) {c : n → ℝ}
    (hc : ∀ i, 0 ≤ c i) : ∀ i, 0 ≤ ((1 - A)⁻¹ *ᵥ c) i := by
  have hx := one_sub_mulVec_inv hA c
  rw [sub_mulVec, one_mulVec] at hx
  apply nonneg_of_net_nonneg hA
  intro i
  have h := congrFun hx i
  simp only [Pi.sub_apply] at h
  linarith [hc i]

/-- The Leontief inverse of a productive matrix is entrywise nonnegative. -/
theorem inv_entries_nonneg {A : Matrix n n ℝ} (hA : Productive A) :
    ∀ i j, 0 ≤ (1 - A)⁻¹ i j := by
  intro i j
  have h := inv_mulVec_nonneg hA (c := Pi.single j 1)
    (fun k => by by_cases hk : k = j <;> simp [hk]) i
  simpa [mulVec, dotProduct, Pi.single_apply] using h

theorem productive_of_inv_nonneg {A : Matrix n n ℝ} (hA0 : ∀ i j, 0 ≤ A i j)
    (hu : IsUnit (1 - A)) (hinv : ∀ i j, 0 ≤ (1 - A)⁻¹ i j) : Productive A := by
  obtain ⟨r, hrdef⟩ : ∃ r, r = (1 - A)⁻¹ *ᵥ (fun _ => (1 : ℝ)) := ⟨_, rfl⟩
  have hr : (1 - A) *ᵥ r = fun _ => 1 := by
    rw [hrdef, mulVec_mulVec, mul_nonsing_inv _ ((1 - A).isUnit_iff_isUnit_det.mp hu),
      one_mulVec]
  rw [sub_mulVec, one_mulVec] at hr
  have hr' : ∀ i, r i - (A *ᵥ r) i = 1 := fun i => congrFun hr i
  have hrnn : ∀ i, 0 ≤ r i := fun i => by
    rw [hrdef]; simp only [mulVec, dotProduct, mul_one]
    exact Finset.sum_nonneg fun j _ => hinv i j
  have hAr : ∀ i, 0 ≤ (A *ᵥ r) i := fun i => by
    simp only [mulVec, dotProduct]
    exact Finset.sum_nonneg fun j _ => mul_nonneg (hA0 i j) (hrnn j)
  exact ⟨hA0, r, fun i => by linarith [hr' i, hAr i], fun i => by linarith [hr' i]⟩

/-- **Hawkins–Simon.** A nonnegative matrix is productive iff `1 - A` is invertible
with an entrywise nonnegative inverse. -/
theorem hawkins_simon {A : Matrix n n ℝ} (hA0 : ∀ i j, 0 ≤ A i j) :
    Productive A ↔ IsUnit (1 - A) ∧ ∀ i j, 0 ≤ (1 - A)⁻¹ i j :=
  ⟨fun h => ⟨isUnit_one_sub h, inv_entries_nonneg h⟩,
    fun h => productive_of_inv_nonneg hA0 h.1 h.2⟩

/-- Every nonnegative final demand has exactly one nonnegative gross output. -/
theorem leontief_unique {A : Matrix n n ℝ} (hA : Productive A) {c : n → ℝ}
    (hc : ∀ i, 0 ≤ c i) : ∃! x : n → ℝ, (∀ i, 0 ≤ x i) ∧ x = A *ᵥ x + c := by
  have h := one_sub_mulVec_inv hA c
  rw [sub_mulVec, one_mulVec] at h
  refine ⟨(1 - A)⁻¹ *ᵥ c, ⟨inv_mulVec_nonneg hA hc, sub_eq_iff_eq_add'.mp h⟩, ?_⟩
  rintro y ⟨-, hy⟩
  apply mulVec_injective_iff_isUnit.mpr (isUnit_one_sub hA)
  rw [one_sub_mulVec_inv hA, sub_mulVec, one_mulVec]
  exact sub_eq_iff_eq_add'.mpr hy

/-- Productivity passes to the transpose (quantity side ⇒ price side). -/
theorem productive_transpose {A : Matrix n n ℝ} (hA : Productive A) : Productive Aᵀ := by
  have e : (1 - Aᵀ) = (1 - A)ᵀ := by rw [transpose_sub, transpose_one]
  refine productive_of_inv_nonneg (fun i j => hA.1 j i) ?_ ?_
  · rw [e]; exact (Matrix.isUnit_transpose _).mpr (isUnit_one_sub hA)
  · intro i j; rw [e, ← transpose_nonsing_inv]; exact inv_entries_nonneg hA j i

/-- Every nonnegative value-added vector has exactly one nonnegative price vector
`p = p A + v`. -/
theorem price_unique {A : Matrix n n ℝ} (hA : Productive A) {v : n → ℝ}
    (hv : ∀ j, 0 ≤ v j) : ∃! p : n → ℝ, (∀ j, 0 ≤ p j) ∧ p = p ᵥ* A + v := by
  simpa only [mulVec_transpose] using leontief_unique (productive_transpose hA) hv

/-- A nonnegative input matrix is productive iff some strictly positive final demand
can be met by a nonnegative gross output. -/
theorem productive_iff_solution {A : Matrix n n ℝ} (hA0 : ∀ i j, 0 ≤ A i j) :
    Productive A ↔ ∃ c x : n → ℝ, (∀ i, 0 < c i) ∧ (∀ i, 0 ≤ x i) ∧ x = A *ᵥ x + c := by
  constructor
  · intro hA
    obtain ⟨x, ⟨hx0, hx⟩, -⟩ := leontief_unique hA (c := fun _ => 1) (fun _ => zero_le_one)
    exact ⟨fun _ => 1, x, fun _ => one_pos, hx0, hx⟩
  · rintro ⟨c, x, hc, hx0, hx⟩
    have hAx : ∀ i, 0 ≤ (A *ᵥ x) i := fun i => by
      simp only [mulVec, dotProduct]
      exact Finset.sum_nonneg fun j _ => mul_nonneg (hA0 i j) (hx0 j)
    have hxi : ∀ i, x i = (A *ᵥ x) i + c i := fun i => congrFun hx i
    exact ⟨hA0, x, fun i => by linarith [hxi i, hAx i, hc i],
      fun i => by linarith [hxi i, hc i]⟩


/-- Batch H witness and composition: the one-good input matrix with
coefficient `1 / 2` is productive. `leontief_unique` gives the unique
nonnegative gross output for unit demand, and `price_unique`, through
`productive_transpose`, gives the unique nonnegative price for unit
value added. -/
theorem productive_witness_composition :
    Productive (fun _ _ : Unit => (1 / 2 : ℝ)) ∧
    (∃! x : Unit → ℝ, (∀ i, 0 ≤ x i) ∧
      x = (fun _ _ : Unit => (1 / 2 : ℝ)) *ᵥ x + (fun _ => 1)) ∧
    (∃! p : Unit → ℝ, (∀ j, 0 ≤ p j) ∧
      p = p ᵥ* (fun _ _ : Unit => (1 / 2 : ℝ)) + (fun _ => 1)) := by
  have hprod : Productive (fun _ _ : Unit => (1 / 2 : ℝ)) := by
    refine ⟨fun _ _ => by norm_num, fun _ => 1, fun _ => one_pos, fun i => ?_⟩
    simp only [Matrix.mulVec, Matrix.dotProduct, Finset.sum_const,
      Finset.card_univ, Fintype.card_unit, nsmul_eq_mul, Nat.cast_one, one_mul]
    norm_num
  exact ⟨hprod, leontief_unique hprod (fun _ => zero_le_one),
    price_unique hprod (fun _ => zero_le_one)⟩

/-- Batch H NEGATIVE: dropping productivity in the same one-good
input-output model, coefficient `1` is not productive. Every positive
activity vector uses exactly itself as input. -/
theorem unit_coefficient_not_productive_NEGATIVE :
    ¬ Productive (fun _ _ : Unit => (1 : ℝ)) := by
  rintro ⟨-, r, hr, hlt⟩
  have h := hlt ()
  simp [Matrix.mulVec, Matrix.dotProduct] at h

#print axioms HawkinsSimon.productive_witness_composition
#print axioms HawkinsSimon.unit_coefficient_not_productive_NEGATIVE

end HawkinsSimon

#print axioms HawkinsSimon.nonneg_of_net_nonneg
#print axioms HawkinsSimon.hawkins_simon
#print axioms HawkinsSimon.leontief_unique
#print axioms HawkinsSimon.productive_transpose
#print axioms HawkinsSimon.price_unique
#print axioms HawkinsSimon.productive_iff_solution
