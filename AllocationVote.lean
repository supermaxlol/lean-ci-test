import EnergyAllocation

/-! Stage 816 : fund members agree on the energy allocation; a levered owner may not.

In the 801 fund, member `h` holds a share `w h > 0` of the payout, and the payout is a share `ρ > 0` of the fund's
value, so member `h` receives `w h ρ V` when the allocation is worth `V`.

(i)   `same_ranking`: every member ranks any two allocations exactly as the fund's value does.
(ii)  `unanimous_opt`: an allocation that maximises the value (815) is weakly preferred by every member to every
      feasible allocation, so a vote among members selects it without dissent.
(iii) `risk_shift_example`: under debt the owner's stake `max (V − D) 0` is convex, and the owner can prefer the
      allocation with the lower expected value. Debt face 10: a safe use worth 10 in both of two equally likely states
      leaves the owner 0; a risky use worth 0 or 18 has expected value 9 < 10 yet leaves the owner 4 in expectation.
      Members of the ownership fund, paid in proportion to value, all prefer the safe use (10 > 9).

Sharp: members are risk-neutral in (i)–(ii) over the value of the fund (state-by-state ranking with risk-averse
members holds when one allocation is better in every state: `state_dominance`). -/
noncomputable section

namespace AllocationVote
open EnergyAllocation

theorem same_ranking {w ρ V V' : ℝ} (hw : 0 < w) (hρ : 0 < ρ) : w * ρ * V ≤ w * ρ * V' ↔ V ≤ V' :=
  mul_le_mul_iff_of_pos_left (mul_pos hw hρ)

theorem unanimous_opt {ι H : Type*} [Fintype ι] {cap v x : ι → ℝ} {E ρ : ℝ} {w : H → ℝ}
    (hw : ∀ h, 0 < w h) (hρ : 0 < ρ) (hopt : ∀ y, feasible cap E y → value v y ≤ value v x) :
    ∀ h y, feasible cap E y → w h * ρ * value v y ≤ w h * ρ * value v x :=
  fun h y hy => (same_ranking (hw h) hρ).2 (hopt y hy)

theorem state_dominance {S H : Type*} {V V' : S → ℝ} {w : H → ℝ} {ρ : ℝ} (hw : ∀ h, 0 ≤ w h) (hρ : 0 ≤ ρ)
    (hd : ∀ s, V s ≤ V' s) : ∀ h s, w h * ρ * V s ≤ w h * ρ * V' s :=
  fun h s => mul_le_mul_of_nonneg_left (hd s) (mul_nonneg (hw h) hρ)

theorem risk_shift_example :
    (1 / 2 : ℝ) * max (10 - 10) 0 + 1 / 2 * max (10 - 10) 0 = 0 ∧
    (1 / 2 : ℝ) * max (0 - 10) 0 + 1 / 2 * max (18 - 10) 0 = 4 ∧
    (1 / 2 : ℝ) * 0 + 1 / 2 * 18 < 1 / 2 * 10 + 1 / 2 * 10 := by
  norm_num

#print axioms AllocationVote.same_ranking
#print axioms AllocationVote.unanimous_opt
#print axioms AllocationVote.state_dominance
#print axioms AllocationVote.risk_shift_example


/-- Batch H witness and composition: one use with capacity `1`, energy
`1`, return `2` and allocation `1` is optimal in the Stage 815 model,
so `unanimous_opt` applies to a unit-weight member. `same_ranking` and
`state_dominance` are applied at the same positive share. -/
theorem unanimous_witness_composition :
    (∀ y : Unit → ℝ, feasible (fun _ => 1) 1 y →
      (1 : ℝ) * (1 / 2) * value (fun _ => 2) y ≤
        1 * (1 / 2) * value (fun _ => 2) (fun _ => 1)) ∧
    ((1 : ℝ) * (1 / 2) * 3 ≤ 1 * (1 / 2) * 4 ↔ (3 : ℝ) ≤ 4) := by
  constructor
  · intro y hy
    have hopt : ∀ z : Unit → ℝ, feasible (fun _ => 1) 1 z →
        value (fun _ => 2) z ≤ value (fun _ => 2) (fun _ => 1) := by
      intro z hz
      unfold value
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_unit,
        nsmul_eq_mul, Nat.cast_one, one_mul]
      have hz1 : z () ≤ 1 := (hz.1 ()).2
      linarith
    exact unanimous_opt (w := fun _ : Unit => 1) (ρ := 1 / 2)
      (fun _ => one_pos) (by norm_num) hopt () y hy
  · exact same_ranking one_pos (by norm_num)

/-- Batch H NEGATIVE: dropping positive member weight in the same
ranking model, a zero-weight member does not rank values strictly:
the ranking equivalence in `same_ranking` fails at `w = 0`. -/
theorem zero_weight_ranking_NEGATIVE :
    ¬ ((0 : ℝ) * 1 * 1 ≤ 0 * 1 * 0 ↔ (1 : ℝ) ≤ 0) := by
  norm_num

#print axioms AllocationVote.unanimous_witness_composition
#print axioms AllocationVote.zero_weight_ranking_NEGATIVE

end AllocationVote
