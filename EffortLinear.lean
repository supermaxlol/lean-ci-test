import EffortContract

/-! Stage 750 (draft): 714's open item (monotonicity of the 507 valuation in contract values) checked for the
fixed-control case, with a degeneracy finding.

In 507 managers choose effort `e_j = σ m_j / κ_j` (`EffortContract.effort`) and owners, at the share `σ = 1/2`, get
`(1 − σ)·e_j·r_{sj}` per unit (`ownerPay`). With the control tilt held fixed (no alternative design adopted, or
the adopted design taken as given), the expected unit value to owners under beliefs `p ≥ 0` is
`val m j = Σ_s p_s · ownerPay κ_j m_j (1/2) r_{sj} = m_j · E_p[r_j] / (4 κ_j)`.
(i)   `val_eq`: this closed form.
(ii)  `val_mono`: `val` is monotone in `m` (for `r ≥ 0`), so 714's least/greatest consistent values apply.
(iii) `val_fixed_iff`: `val m = m` iff for every project `m_j = 0` or `E_p[r_j] = 4 κ_j`.
So within-period consistency is DEGENERATE in the quadratic-cost technology with fixed control: away from the
knife edge `E_p[r_j] = 4 κ_j` the only consistent value is `m_j = 0` (no effort); on the knife edge every value is
consistent. A box `[lo, hi]` with `lo > 0` is mapped into itself only on the knife edge.
Not claimed: the case where the control vote reacts to `m` through the equilibrium (monotonicity there is OPEN);
other effort technologies.
Status: PROVED (REPL-clean 2026-12-02); vote-reactive case OPEN. -/
noncomputable section
open scoped BigOperators

namespace EffortLinear
open EffortContract

variable {Sx J : Type*} [Fintype Sx]

/-- Expected unit value to owners at contract values `m`, control held fixed. -/
def val (κ : J → ℝ) (p : Sx → ℝ) (r : Sx → J → ℝ) (m : J → ℝ) (j : J) : ℝ :=
  ∑ s, p s * ownerPay (κ j) (m j) (1 / 2) (r s j)

/-- (i) Closed form. -/
theorem val_eq (κ : J → ℝ) (p : Sx → ℝ) (r : Sx → J → ℝ) (m : J → ℝ) (j : J) :
    val κ p r m j = m j * (∑ s, p s * r s j) / (4 * κ j) := by
  unfold val ownerPay effort
  rw [Finset.mul_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun s _ => ?_
  ring

/-- (ii) Monotone in contract values. -/
theorem val_mono {κ : J → ℝ} (hκ : ∀ j, 0 < κ j) {p : Sx → ℝ} (hp : ∀ s, 0 ≤ p s) {r : Sx → J → ℝ}
    (hr : ∀ s j, 0 ≤ r s j) {m m' : J → ℝ} (hmm : m ≤ m') : val κ p r m ≤ val κ p r m' := fun j => by
  rw [val_eq, val_eq]
  have hE : 0 ≤ ∑ s, p s * r s j := Finset.sum_nonneg fun s _ => mul_nonneg (hp s) (hr s j)
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (hmm j) hE) (by linarith [hκ j])

/-- (iii) Consistent values: zero, or the knife edge `E_p[r_j] = 4 κ_j`. -/
theorem val_fixed_iff {κ : J → ℝ} (hκ : ∀ j, 0 < κ j) (p : Sx → ℝ) (r : Sx → J → ℝ) (m : J → ℝ) :
    val κ p r m = m ↔ ∀ j, m j = 0 ∨ ∑ s, p s * r s j = 4 * κ j := by
  constructor
  · intro h j
    have hj := congrFun h j
    rw [val_eq, div_eq_iff (by linarith [hκ j])] at hj
    by_cases hm : m j = 0
    · exact Or.inl hm
    · right
      have : m j * (∑ s, p s * r s j - 4 * κ j) = 0 := by linarith
      rcases mul_eq_zero.1 this with h0 | h0
      · exact absurd h0 hm
      · linarith
  · intro h
    funext j
    rw [val_eq]
    have hk : (4 * κ j) ≠ 0 := by linarith [hκ j]
    rcases h j with h0 | h0
    · rw [h0]; simp
    · rw [h0, mul_div_assoc, div_self hk, mul_one]


/-- Batch H witness and composition: one state and one project on the
knife edge `E r = 4` with `κ = 1`. The value `m = 2` is consistent by
`val_fixed_iff`, its closed form is given by `val_eq`, and monotonicity
`val_mono` compares it with `m = 3`. -/
theorem knife_edge_witness_composition :
    val (fun _ : Unit => 1) (fun _ : Unit => 1) (fun _ _ => 4)
        (fun _ : Unit => 2) = (fun _ : Unit => 2) ∧
      val (fun _ : Unit => 1) (fun _ : Unit => 1) (fun _ _ => 4)
          (fun _ : Unit => 2) () = 2 ∧
      val (fun _ : Unit => 1) (fun _ : Unit => 1) (fun _ _ => 4)
          (fun _ : Unit => 2) ≤
        val (fun _ : Unit => 1) (fun _ : Unit => 1) (fun _ _ => 4)
          (fun _ : Unit => 3) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [val_fixed_iff (fun _ => one_pos)]
    intro j
    right
    simp
  · rw [val_eq]
    simp
    norm_num
  · exact val_mono (fun _ => one_pos) (fun _ => zero_le_one)
      (fun _ _ => by norm_num) (fun _ => by norm_num)

/-- Batch H NEGATIVE: dropping the knife-edge equality in the same
model, with expected payoff `2` instead of `4`, the nonzero value
`m = 2` is not consistent. This is the degeneracy boundary. -/
theorem nonzero_value_not_fixed_off_knife_edge_NEGATIVE :
    val (fun _ : Unit => 1) (fun _ : Unit => 1) (fun _ _ => 2)
        (fun _ : Unit => 2) ≠ (fun _ : Unit => 2) := by
  intro hfixed
  rw [val_fixed_iff (fun _ => one_pos)] at hfixed
  rcases hfixed () with h0 | h0
  · norm_num at h0
  · simp only [Finset.sum_const, Finset.card_univ, Fintype.card_unit,
      nsmul_eq_mul, Nat.cast_one, one_mul] at h0
    norm_num at h0

#print axioms EffortLinear.knife_edge_witness_composition
#print axioms EffortLinear.nonzero_value_not_fixed_off_knife_edge_NEGATIVE

end EffortLinear

end

#print axioms EffortLinear.val_fixed_iff
