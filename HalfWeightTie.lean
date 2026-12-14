import UndefeatedUnique

/-! Stage 773 (draft): the half-weight knife edge of 658 is a genuine non-uniqueness (NEGATIVE; closes 658's
open item).

658 proved the undefeated pooling rate is unique when no coalition holds exactly half the weight. Here the
excluded case is shown to fail: two households of equal weight with strictly concave values
`V k x = −(x − t k)²` peaking at `t = (1/4, 3/4)` (so each one-household coalition holds exactly half).
(i)   `V_strict`, `V_peak`: the values satisfy 658's hypotheses (strictly concave on `[0, 1]`, peak at `t k`).
(ii)  `interval_undefeated`: every rate `m ∈ [1/4, 3/4]` is undefeated in 658's sense
      (`Σ w ≤ 2 · Σ_{k : V k x ≤ V k m} w` for every rival `x ∈ [0, 1]`).
(iii) `tie_needed`: hence two different rates are undefeated, and some tie rule (653's) is needed in this case.
Status: draft. -/
noncomputable section
open Set Finset

namespace HalfWeightTie

/-- Favourite rates. -/
def t : Fin 2 → ℝ := ![1 / 4, 3 / 4]

/-- Strictly concave values peaking at `t k`. -/
def V (k : Fin 2) (x : ℝ) : ℝ := -(x - t k) ^ 2

/-- (i) Strict concavity. -/
theorem V_strict (k : Fin 2) : StrictConcaveOn ℝ (Icc (0 : ℝ) 1) (V k) := by
  refine ⟨convex_Icc 0 1, fun a _ b _ hab p q hp hq hpq => ?_⟩
  simp only [V, smul_eq_mul]
  have hq' : q = 1 - p := by linarith
  subst hq'
  have hab' : 0 < (a - b) ^ 2 := by
    have : a - b ≠ 0 := sub_ne_zero.2 hab
    positivity
  have key : -(p * a + (1 - p) * b - t k) ^ 2 - (p * -(a - t k) ^ 2 + (1 - p) * -(b - t k) ^ 2) =
      p * (1 - p) * (a - b) ^ 2 := by ring
  have := mul_pos (mul_pos hp hq) hab'
  linarith

/-- (i) The peak. -/
theorem V_peak (k : Fin 2) (x : ℝ) : V k x ≤ V k (t k) := by
  simp only [V, sub_self]
  nlinarith [sq_nonneg (x - t k)]

lemma t0 : t 0 = 1 / 4 := by simp [t]
lemma t1 : t 1 = 3 / 4 := by simp [t]

lemma t_mem (k : Fin 2) : t k ∈ Icc (0 : ℝ) 1 := by
  fin_cases k
  · simp only [Fin.zero_eta, t0]; constructor <;> norm_num
  · simp only [Fin.mk_one, t1]; constructor <;> norm_num

/-- (ii) Every rate between the two favourites is undefeated. -/
theorem interval_undefeated {m : ℝ} (hm1 : 1 / 4 ≤ m) (hm2 : m ≤ 3 / 4) :
    ∀ x ∈ Icc (0 : ℝ) 1,
      ∑ _k : Fin 2, (1 : ℝ) ≤ 2 * ∑ _k ∈ univ.filter (fun k => V k x ≤ V k m), (1 : ℝ) := by
  intro x _
  have hcard : ∀ s : Finset (Fin 2), ∑ _k ∈ s, (1 : ℝ) = s.card := fun s => by simp
  rw [hcard, hcard, card_univ, Fintype.card_fin]
  have hne : (univ.filter (fun k => V k x ≤ V k m)).Nonempty := by
    rcases le_total m x with h | h
    · refine ⟨0, mem_filter.2 ⟨mem_univ _, ?_⟩⟩
      simp only [V, t0]
      nlinarith [mul_nonneg (sub_nonneg.2 h) (by linarith : (0 : ℝ) ≤ x + m - 1 / 2)]
    · refine ⟨1, mem_filter.2 ⟨mem_univ _, ?_⟩⟩
      simp only [V, t1]
      nlinarith [mul_nonneg (sub_nonneg.2 h) (by linarith : (0 : ℝ) ≤ 3 / 2 - x - m)]
  have := card_pos.2 hne
  have h1 : (1 : ℝ) ≤ ((univ.filter (fun k => V k x ≤ V k m)).card : ℝ) := by exact_mod_cast this
  push_cast
  linarith

/-- (iii) Two distinct undefeated rates: uniqueness fails at the half-weight knife edge. -/
theorem tie_needed :
    ∃ m m' : ℝ, m ≠ m' ∧ m ∈ Icc (0 : ℝ) 1 ∧ m' ∈ Icc (0 : ℝ) 1 ∧
      (∀ x ∈ Icc (0 : ℝ) 1,
        ∑ _k : Fin 2, (1 : ℝ) ≤ 2 * ∑ _k ∈ univ.filter (fun k => V k x ≤ V k m), (1 : ℝ)) ∧
      (∀ x ∈ Icc (0 : ℝ) 1,
        ∑ _k : Fin 2, (1 : ℝ) ≤ 2 * ∑ _k ∈ univ.filter (fun k => V k x ≤ V k m'), (1 : ℝ)) :=
  ⟨1 / 4, 3 / 4, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩,
    interval_undefeated (by norm_num) (by norm_num), interval_undefeated (by norm_num) (by norm_num)⟩

end HalfWeightTie

end

#print axioms HalfWeightTie.V_strict
#print axioms HalfWeightTie.V_peak
#print axioms HalfWeightTie.interval_undefeated
#print axioms HalfWeightTie.tie_needed
