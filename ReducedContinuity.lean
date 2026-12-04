import MultiIssueUnique
import EquilibriumContinuity

/-! Stage 800 (draft, part 1): every date equilibrium with reserve income lies in an explicit box.

Towards G1 of 799 (continuity of the reduced date equilibrium in reserve income `y` and savings `S`). For any
`IsEq` equilibrium `x = (w, q, u)` of 749/753:

(i)   `slack_iff`: given `resv ≤ q` and `u ≥ 0`, complementary slackness `u > 0 → resv = q` is the closed
      condition `u (q − resv) = 0`.
(ii)  `spend_total`: total spending on issues equals total savings.
(iii) `price_upper`: every price is at most `max(c_j + K_j/θ_j, Σ_h S_h / K_j)`.
(iv)  `weight_ge`: `S_h = w_h φ_h` and `w_h ≥ S_h` (spending share `φ_h < 1`).
(vi)  `weight_upper`: `w_h ≤ Q̄ (Σ_s W̄_s + y_h) / r_min` for any price bound `Q̄` and any
      `r_min ≤ Σ_s π_hs R_sj` (so on compact parameter sets the weights stay bounded).
(v)   `price_lower`: every price, held or not, is at least `S_h Σ_s π_hs R_sj / (W̄_s + y_h)`, where
      `W̄_s = Σ_j R_sj K_j` is state wealth at full capacity.

Not yet: closedness of the graph, and the continuity theorem itself. -/
noncomputable section
open scoped BigOperators
open Set Finset
open scoped Classical

namespace ReducedContinuity
open OverlapUniqueness OverlapHeteroExistence IncomeMultiplier ReserveLoop MultiIssueUnique

variable {Sx J Hh : Type*} [Fintype Sx] [Fintype J] [Fintype Hh]

/-- (i) Complementary slackness as a closed condition. -/
theorem slack_iff {u r q : ℝ} (hu : 0 ≤ u) (hr : r ≤ q) : (0 < u → r = q) ↔ u * (q - r) = 0 := by
  constructor
  · intro h
    rcases hu.lt_or_eq with h' | h'
    · rw [h h', sub_self, mul_zero]
    · rw [← h', zero_mul]
  · intro h hu'
    rcases mul_eq_zero.1 h with h1 | h1
    · linarith
    · linarith

/-- (ii) Total spending equals total savings. -/
theorem spend_total {q : J → ℝ} {u : Hh → J → ℝ} {S : Hh → ℝ} (hb : ∀ h, ∑ j, q j * u h j = S h) :
    ∑ j, q j * ∑ h, u h j = ∑ h, S h := by
  simp_rw [mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun h _ => hb h

/-- (iii) Prices are bounded above. -/
theorem price_upper {θ K c : J → ℝ} (hθ : ∀ j, 0 < θ j) (hK : ∀ j, 0 < K j) {π : Hh → Sx → ℝ}
    {R : Sx → J → ℝ} {y S : Hh → ℝ} {x : (Hh → ℝ) × (J → ℝ) × (Hh → J → ℝ)}
    (hx : IsEq θ K c π R y S x) (j : J) :
    x.2.1 j ≤ max (c j + K j / θ j) ((∑ h, S h) / K j) := by
  obtain ⟨-, ⟨hu, -⟩, hq, -, -, hcl, hbud⟩ := hx
  by_cases hlo : x.2.1 j ≤ c j + K j / θ j
  · exact le_max_of_le_left hlo
  · replace hlo := not_le.1 hlo
    have hV : ∑ h, x.2.2 h j = K j := by
      rw [hcl j]
      unfold supplyC
      apply min_eq_right
      have h1 : K j < (x.2.1 j - c j) * θ j := (div_lt_iff₀ (hθ j)).1 (by linarith)
      have h2 : 0 ≤ x.2.1 j - c j := by have := div_pos (hK j) (hθ j); linarith
      rw [max_eq_left h2]
      nlinarith
    have hle : x.2.1 j * ∑ h, x.2.2 h j ≤ ∑ j, x.2.1 j * ∑ h, x.2.2 h j :=
      single_le_sum (f := fun j => x.2.1 j * ∑ h, x.2.2 h j)
        (fun j _ => mul_nonneg (hq j).le (sum_nonneg fun h _ => hu h j)) (mem_univ j)
    rw [hV, spend_total hbud] at hle
    exact le_max_of_le_right ((le_div_iff₀ (hK j)).2 hle)

/-- (iv) Weights: `S_h = w_h φ_h`, hence `w_h ≥ S_h`. -/
theorem weight_ge [Nonempty Sx] {θ K c : J → ℝ} {π : Hh → Sx → ℝ} (hπ : ∀ h s, 0 < π h s)
    (hπ1 : ∀ h, ∑ s, π h s = 1) {R : Sx → J → ℝ} (hR : ∀ s j, 0 ≤ R s j) {y S : Hh → ℝ}
    (hy : ∀ h, 0 < y h) {x : (Hh → ℝ) × (J → ℝ) × (Hh → J → ℝ)} (hx : IsEq θ K c π R y S x) (h : Hh) :
    S h ≤ x.1 h ∧ S h = x.1 h * phi (π h) R (y h) (x.2.2 h) := by
  obtain ⟨hw, ⟨hu, -⟩, -, -, heq, -, hbud⟩ := hx
  have hsp : ∑ j, x.2.2 h j * resvY (π h) R (x.1 h) (y h) (x.2.2 h) j = S h := by
    rw [← hbud h]
    refine sum_congr rfl fun j _ => ?_
    rcases (hu h j).lt_or_eq with hp | hz
    · rw [heq h j hp, mul_comm]
    · rw [← hz, zero_mul, mul_zero]
  rw [spend_resvY] at hsp
  have hφ := phi_lt_one (hπ h) (hπ1 h) (hy h) (W_nonneg hR (hu h))
  refine ⟨?_, hsp.symm⟩
  rw [← hsp]
  nlinarith [hw h]

/-- State wealth at full capacity. -/
def Wb (R : Sx → J → ℝ) (K : J → ℝ) (s : Sx) : ℝ := ∑ j, R s j * K j

omit [Fintype Sx] in
theorem W_le_Wb {R : Sx → J → ℝ} (hR : ∀ s j, 0 ≤ R s j) {K : J → ℝ} {u : Hh → J → ℝ} (hF : Feas K u)
    (h : Hh) (s : Sx) : W R (u h) s ≤ Wb R K s := by
  unfold W Wb
  refine sum_le_sum fun j _ => mul_le_mul_of_nonneg_left ?_ (hR s j)
  exact (single_le_sum (fun h' _ => hF.1 h' j) (mem_univ h)).trans (hF.2 j)

/-- (v) Every price is bounded below. -/
theorem price_lower [Nonempty Sx] {θ K c : J → ℝ} {π : Hh → Sx → ℝ} (hπ : ∀ h s, 0 < π h s)
    (hπ1 : ∀ h, ∑ s, π h s = 1) {R : Sx → J → ℝ} (hR : ∀ s j, 0 ≤ R s j) {y S : Hh → ℝ}
    (hy : ∀ h, 0 < y h) {x : (Hh → ℝ) × (J → ℝ) × (Hh → J → ℝ)} (hx : IsEq θ K c π R y S x)
    (h : Hh) (j : J) :
    S h * ∑ s, π h s * R s j / (Wb R K s + y h) ≤ x.2.1 j := by
  have hS := (weight_ge hπ hπ1 hR hy hx h).1
  obtain ⟨hw, hF, -, hle, -⟩ := hx
  refine le_trans ?_ (hle h j)
  unfold resvY
  have hsum : ∑ s, π h s * R s j / (Wb R K s + y h)
      ≤ ∑ s, π h s * R s j / (W R (x.2.2 h) s + y h) :=
    sum_le_sum fun s _ => div_le_div_of_nonneg_left (mul_nonneg (hπ h s).le (hR s j))
      (by linarith [W_nonneg hR (hF.1 h) s, hy h]) (by linarith [W_le_Wb hR hF h s])
  have h0 : 0 ≤ ∑ s, π h s * R s j / (Wb R K s + y h) :=
    sum_nonneg fun s _ => div_nonneg (mul_nonneg (hπ h s).le (hR s j))
      (by linarith [W_le_Wb hR hF h s, W_nonneg hR (hF.1 h) s, hy h])
  calc S h * ∑ s, π h s * R s j / (Wb R K s + y h)
      ≤ x.1 h * ∑ s, π h s * R s j / (Wb R K s + y h) := mul_le_mul_of_nonneg_right hS h0
    _ ≤ x.1 h * ∑ s, π h s * R s j / (W R (x.2.2 h) s + y h) :=
      mul_le_mul_of_nonneg_left hsum (hw h).le

/-- (vi) Weights are bounded above. -/
theorem weight_upper [Nonempty Sx] {θ K c : J → ℝ} {π : Hh → Sx → ℝ} (hπ : ∀ h s, 0 < π h s)
    (hπ1 : ∀ h, ∑ s, π h s = 1) {R : Sx → J → ℝ} (hR : ∀ s j, 0 ≤ R s j) {y S : Hh → ℝ}
    (hy : ∀ h, 0 < y h) {x : (Hh → ℝ) × (J → ℝ) × (Hh → J → ℝ)} (hx : IsEq θ K c π R y S x)
    (h : Hh) {Qb rm : ℝ} (hQb : ∀ j, x.2.1 j ≤ Qb) (hrm : 0 < rm) (hrj : ∀ j, rm ≤ ∑ s, π h s * R s j)
    (hS : 0 < S h) :
    x.1 h ≤ Qb * (∑ s, Wb R K s + y h) / rm := by
  have hSw := (weight_ge hπ hπ1 hR hy hx h).2
  obtain ⟨hw, hF, -, -, -, -, hbud⟩ := hx
  set u := x.2.2 h with hu_def
  set T := ∑ s, Wb R K s with hT_def
  have hu : ∀ j, 0 ≤ u j := hF.1 h
  have hWb0 : ∀ s, 0 ≤ Wb R K s := fun s => (W_nonneg hR hu s).trans (W_le_Wb hR hF h s)
  have hWT : ∀ s, Wb R K s ≤ T := fun s => single_le_sum (fun s _ => hWb0 s) (mem_univ s)
  have h1 : S h ≤ Qb * ∑ j, u j := by
    rw [← hbud h, mul_sum]
    exact sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (hQb j) (hu j)
  have hU0 : 0 ≤ ∑ j, u j := sum_nonneg fun j _ => hu j
  have hU : 0 < ∑ j, u j := by
    rcases hU0.lt_or_eq with h' | h'
    · exact h'
    · rw [← h', mul_zero] at h1; linarith
  have h2 : rm * ∑ j, u j ≤ ∑ s, π h s * W R u s := by
    unfold W
    simp_rw [mul_sum]
    rw [sum_comm]
    refine sum_le_sum fun j _ => ?_
    have e : ∑ s, π h s * (R s j * u j) = (∑ s, π h s * R s j) * u j := by
      rw [sum_mul]; exact sum_congr rfl fun s _ => by ring
    rw [e]
    exact mul_le_mul_of_nonneg_right (hrj j) (hu j)
  have hTy : 0 < T + y h := by linarith [hy h, hWT (Classical.arbitrary Sx), hWb0 (Classical.arbitrary Sx)]
  have h3 : (∑ s, π h s * W R u s) / (T + y h) ≤ phi (π h) R (y h) u := by
    unfold phi
    rw [sum_div]
    refine sum_le_sum fun s _ => ?_
    have hW0 := W_nonneg hR hu s
    rw [mul_div_assoc]
    exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left hW0 (by linarith [hy h])
      (by linarith [W_le_Wb hR hF h s, hWT s])) (hπ h s).le
  have h4 : (rm * ∑ j, u j) / (T + y h) ≤ phi (π h) R (y h) u :=
    le_trans (div_le_div_of_nonneg_right h2 hTy.le) h3
  have h5 : x.1 h * ((rm * ∑ j, u j) / (T + y h)) ≤ Qb * ∑ j, u j :=
    calc x.1 h * ((rm * ∑ j, u j) / (T + y h)) ≤ x.1 h * phi (π h) R (y h) u :=
          mul_le_mul_of_nonneg_left h4 (hw h).le
      _ = S h := hSw.symm
      _ ≤ Qb * ∑ j, u j := h1
  rw [mul_div_assoc', div_le_iff₀ hTy] at h5
  rw [le_div_iff₀ hrm]
  refine le_of_mul_le_mul_right ?_ hU
  calc x.1 h * rm * ∑ j, u j = x.1 h * (rm * ∑ j, u j) := by ring
    _ ≤ (Qb * ∑ j, u j) * (T + y h) := h5
    _ = Qb * (T + y h) * ∑ j, u j := by ring

#print axioms ReducedContinuity.slack_iff
#print axioms ReducedContinuity.spend_total
#print axioms ReducedContinuity.price_upper
#print axioms ReducedContinuity.weight_ge
#print axioms ReducedContinuity.price_lower
#print axioms ReducedContinuity.weight_upper

end ReducedContinuity

end
