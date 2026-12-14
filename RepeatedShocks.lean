import LossReserve

/-! Stage 826 : the reserve under repeated shocks, path by path.

818 covers one date's shock to a full buffer. Here claims arrive every date. At date `t` accepted claims are `L t`,
the regular capacity is `C`, and `x t = L t − C`. Unused capacity refills the buffer up to the target `T`; claims above
capacity are paid from the buffer. The shortfall of the buffer below `T` is `d t` (`d 0 = 0`):
`d (t + 1) = max 0 (d t + x t)` (a Lindley recursion; the buffer is `T − d t`).

(i)   `window_le`, `d_form`: `d t` is the largest total excess over a run of consecutive dates ending just before `t`
      (or `0`).
(ii)  `all_paid_iff`: with `T ≥ 0`, every date `t < N` is paid in full (`max (x t) 0 ≤ T − d t`) exactly when every run
      of consecutive dates within the first `N` has total excess `Σ x ≤ T`.
(iii) `one_date_needed`: in particular each single date needs `x t ≤ T`, the 818 condition; the dynamic requirement is
      never weaker.
(iv)  `least_dynamic_reserve`: every date before `N` is paid exactly when `T ≥ d t` for all `t ≤ N`; so the least
      reserve for a given claims path is `max_{t ≤ N} d t`, the largest run total: derived from the path.

Not claimed: a probability for an infinite horizon (for a random walk with negative drift the largest run total is
finite almost surely, but that is not proved here). -/
noncomputable section
open scoped BigOperators
open Finset

namespace RepeatedShocks

/-- The buffer shortfall. -/
def d (x : ℕ → ℝ) : ℕ → ℝ
  | 0 => 0
  | t + 1 => max 0 (d x t + x t)

theorem d_nonneg (x : ℕ → ℝ) (t : ℕ) : 0 ≤ d x t := by
  cases t with
  | zero => simp [d]
  | succ t => exact le_max_left _ _

/-- (i) Every run total ending before `t` is at most `d t`. -/
theorem window_le (x : ℕ → ℝ) : ∀ t i, i ≤ t → ∑ s ∈ Ico i t, x s ≤ d x t := by
  intro t
  induction t with
  | zero => intro i hi; simp [d]
  | succ t ih =>
    intro i hi
    rcases Nat.eq_or_lt_of_le hi with rfl | hlt
    · simpa using d_nonneg x (t + 1)
    · rw [sum_Ico_succ_top (by omega)]
      have := ih i (by omega)
      show _ ≤ max 0 (d x t + x t)
      exact le_max_of_le_right (by linarith)

/-- (i) `d t` is itself a run total. -/
theorem d_form (x : ℕ → ℝ) : ∀ t, ∃ i, i ≤ t ∧ d x t = ∑ s ∈ Ico i t, x s := by
  intro t
  induction t with
  | zero => exact ⟨0, le_rfl, by simp [d]⟩
  | succ t ih =>
    obtain ⟨i, hi, hd⟩ := ih
    show ∃ j, j ≤ t + 1 ∧ max 0 (d x t + x t) = ∑ s ∈ Ico j (t + 1), x s
    rcases le_total (d x t + x t) 0 with h | h
    · exact ⟨t + 1, le_rfl, by rw [max_eq_left h]; simp⟩
    · exact ⟨i, by omega, by rw [max_eq_right h, sum_Ico_succ_top hi, hd]⟩

/-- (ii) Every date is paid exactly when every run total is within the reserve. -/
theorem all_paid_iff (x : ℕ → ℝ) {T : ℝ} (hT : 0 ≤ T) (N : ℕ) :
    (∀ t, t < N → max (x t) 0 ≤ T - d x t) ↔
      (∀ i t, i ≤ t → t < N → ∑ s ∈ Ico i (t + 1), x s ≤ T) := by
  constructor
  · intro h i t hit htN
    rw [sum_Ico_succ_top hit]
    have h1 := window_le x t i hit
    have h2 := h t htN
    have : x t ≤ max (x t) 0 := le_max_left _ _
    linarith
  · intro h t htN
    obtain ⟨i, hi, hd⟩ := d_form x t
    have hdT : d x t ≤ T := by
      rcases Nat.eq_or_lt_of_le hi with rfl | hlt
      · rw [hd]; simpa using hT
      · obtain ⟨j, rfl⟩ : ∃ j, t = j + 1 := ⟨t - 1, by omega⟩
        rw [hd]; exact h i j (by omega) (by omega)
    have hx : d x t + x t ≤ T := by
      have := h i t hi htN
      rw [sum_Ico_succ_top hi, ← hd] at this
      exact this
    exact max_le (by linarith) (by linarith)

/-- (iii) Each date alone needs `x t ≤ T`. -/
theorem one_date_needed (x : ℕ → ℝ) {T : ℝ} (hT : 0 ≤ T) {N t : ℕ} (htN : t < N)
    (h : ∀ s, s < N → max (x s) 0 ≤ T - d x s) : x t ≤ T := by
  have := (all_paid_iff x hT N).1 h t t le_rfl htN
  simpa using this

/-- (iv) The least reserve that pays every date before `N` is the largest shortfall `max_{t ≤ N} d t`. -/
theorem least_dynamic_reserve (x : ℕ → ℝ) (N : ℕ) {T : ℝ} (hT : 0 ≤ T) :
    (∀ t, t < N → max (x t) 0 ≤ T - d x t) ↔ (∀ t, t ≤ N → d x t ≤ T) := by
  constructor
  · intro h t htN
    rcases Nat.eq_zero_or_pos t with rfl | ht
    · simpa [d] using hT
    · obtain ⟨j, rfl⟩ : ∃ j, t = j + 1 := ⟨t - 1, by omega⟩
      have := h j (by omega)
      have h0 := d_nonneg x j
      show max 0 (d x j + x j) ≤ T
      exact max_le hT (by have : x j ≤ max (x j) 0 := le_max_left _ _; linarith)
  · intro h t htN
    have h1 := h (t + 1) (by omega)
    have h2 := h t (by omega)
    change max 0 (d x t + x t) ≤ T at h1
    exact max_le (by linarith [le_max_right 0 (d x t + x t)]) (by linarith [d_nonneg x t])

#print axioms RepeatedShocks.d_nonneg
#print axioms RepeatedShocks.window_le
#print axioms RepeatedShocks.d_form
#print axioms RepeatedShocks.all_paid_iff
#print axioms RepeatedShocks.one_date_needed
#print axioms RepeatedShocks.least_dynamic_reserve

end RepeatedShocks
