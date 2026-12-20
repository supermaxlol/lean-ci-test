import Mathlib

/-! Stage 811 : hardware obsolescence against a debt schedule.

Hardware worth `V0 > 0` loses value at rate `δ ∈ [0, 1)` per period (obsolescence plus wear): `V t = V0 (1 − δ)^t`.
It is financed with debt `D0 ∈ [0, V0]` repaid on a fixed schedule that removes a share `m ∈ [0, 1)` of the
balance per period: `D t = D0 (1 − m)^t`. A collateral gap is a date with `V t < D t`.

(i)   `gap_never`: if amortisation keeps pace with obsolescence, `δ ≤ m`, there is never a gap.
(ii)  `gap_opens`: if obsolescence outpaces amortisation, `m < δ`, a gap opens at some date, however small `D0 > 0`.
(iii) `gap_persists`: once open, the gap stays open at every later date.
(iv)  `own_no_gap`: an ownership claim on a share `β ∈ [0, 1]` of the hardware is worth `β V t ≤ V t`: no gap ever,
      for every obsolescence rate.
(v)   `example_gap`: hardware worth 10 financed with 8 (80 % of cost), obsolescence 30 % a period, amortisation 20 %:
      covered at date 1 (7 against 6.4) and short at date 2 (4.9 against 5.12).

Sharp: a gap is not yet a realised loss (the creditor may hold other collateral, guarantees or revenue: 807 deals
with realised shortfall); obsolescence is deterministic here (812 adds a sudden jump). -/
noncomputable section

namespace ObsolescenceGap

def V (V0 δ : ℝ) (t : ℕ) : ℝ := V0 * (1 - δ) ^ t
def D (D0 m : ℝ) (t : ℕ) : ℝ := D0 * (1 - m) ^ t

theorem gap_never {V0 D0 δ m : ℝ} (hD0 : 0 ≤ D0) (hDV : D0 ≤ V0) (hm : m < 1) (hδm : δ ≤ m) (t : ℕ) :
    D D0 m t ≤ V V0 δ t := by
  unfold D V
  have h1 : (1 - m) ^ t ≤ (1 - δ) ^ t := pow_le_pow_left₀ (by linarith) (by linarith) t
  have h2 : 0 ≤ (1 - m) ^ t := pow_nonneg (by linarith) t
  calc D0 * (1 - m) ^ t ≤ V0 * (1 - m) ^ t := mul_le_mul_of_nonneg_right hDV h2
    _ ≤ V0 * (1 - δ) ^ t := mul_le_mul_of_nonneg_left h1 (le_trans hD0 hDV)

theorem gap_opens {V0 D0 δ m : ℝ} (hD0 : 0 < D0) (hmδ : m < δ) (hδ : δ < 1) :
    ∃ t, V V0 δ t < D D0 m t := by
  have hd : 0 < 1 - δ := by linarith
  have hq : 1 < (1 - m) / (1 - δ) := by rw [one_lt_div hd]; linarith
  obtain ⟨t, ht⟩ := (tendsto_pow_atTop_atTop_of_one_lt hq).eventually_gt_atTop (V0 / D0) |>.exists
  refine ⟨t, ?_⟩
  have ht' : V0 / D0 * (1 - δ) ^ t < (1 - m) ^ t := by
    rwa [div_pow, lt_div_iff₀ (pow_pos hd t)] at ht
  have e : D0 * (V0 / D0) = V0 := by field_simp
  have h2 := mul_lt_mul_of_pos_left ht' hD0
  rw [← mul_assoc, e] at h2
  unfold V D
  exact h2

theorem gap_persists {V0 D0 δ m : ℝ} (hD0 : 0 ≤ D0) (hm : m < 1) (hmδ : m ≤ δ) (hδ : δ < 1) {t : ℕ}
    (h : V V0 δ t < D D0 m t) : V V0 δ (t + 1) < D D0 m (t + 1) := by
  unfold V D at *
  rw [pow_succ, pow_succ, ← mul_assoc, ← mul_assoc]
  have hDt : 0 ≤ D0 * (1 - m) ^ t := mul_nonneg hD0 (pow_nonneg (by linarith) t)
  calc V0 * (1 - δ) ^ t * (1 - δ) < D0 * (1 - m) ^ t * (1 - δ) :=
        mul_lt_mul_of_pos_right h (by linarith)
    _ ≤ D0 * (1 - m) ^ t * (1 - m) := mul_le_mul_of_nonneg_left (by linarith) hDt

theorem own_no_gap {V0 δ β : ℝ} (hV0 : 0 ≤ V0) (hδ : δ ≤ 1) (hβ1 : β ≤ 1) (t : ℕ) :
    β * V V0 δ t ≤ V V0 δ t := by
  have : 0 ≤ V V0 δ t := mul_nonneg hV0 (pow_nonneg (by linarith) t)
  nlinarith

theorem example_gap :
    D 8 0.2 1 ≤ V 10 0.3 1 ∧ V 10 0.3 2 < D 8 0.2 2 := by
  unfold V D; norm_num

#print axioms ObsolescenceGap.gap_never
#print axioms ObsolescenceGap.gap_opens
#print axioms ObsolescenceGap.gap_persists
#print axioms ObsolescenceGap.own_no_gap
#print axioms ObsolescenceGap.example_gap


/-- Batch H witness and composition: the numerical example is now tied
to the headlines. `gap_opens` gives a gap date for debt `8`, value
`10`, amortisation `1 / 5` and obsolescence `3 / 10`; `gap_persists`
moves it one date later; `gap_never` gives the covered case when the
rates are swapped. -/
theorem gap_witness_composition :
    (∃ t, V 10 (3 / 10) t < D 8 (1 / 5) t ∧
      V 10 (3 / 10) (t + 1) < D 8 (1 / 5) (t + 1)) ∧
    (∀ t, D 8 (3 / 10) t ≤ V 10 (1 / 5) t) := by
  obtain ⟨t, ht⟩ := gap_opens (V0 := 10) (D0 := 8) (δ := 3 / 10)
    (m := 1 / 5) (by norm_num) (by norm_num) (by norm_num)
  refine ⟨⟨t, ht, gap_persists (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ht⟩, fun t => ?_⟩
  exact gap_never (by norm_num) (by norm_num) (by norm_num) (by norm_num) t

/-- Batch H NEGATIVE: dropping `δ <= m` in the same debt model, it is
false that debt stays below value at every date. -/
theorem gap_without_rate_order_NEGATIVE :
    ¬ ∀ t, D 8 (1 / 5) t ≤ V 10 (3 / 10) t := by
  intro hall
  obtain ⟨t, ht⟩ := gap_opens (V0 := 10) (D0 := 8) (δ := 3 / 10)
    (m := 1 / 5) (by norm_num) (by norm_num) (by norm_num)
  exact not_lt.2 (hall t) ht

#print axioms ObsolescenceGap.gap_witness_composition
#print axioms ObsolescenceGap.gap_without_rate_order_NEGATIVE

end ObsolescenceGap
