import SustainablePayout

/-! Stage 805 (draft): an incentive-compatible claims rule, and the claims cap that pays it in full.

787–799 take the claims rule and the cap `κ` as given (513 makes honest filing a best reply in the earlier claims
cycle; here the rule is tied to the funded cycle's cap). A member who has suffered no loss may still file a claim
for the benefit `b ≥ 0`. The fund verifies each claim with probability `v ∈ (0, 1]`; a false claim found out
forfeits the penalty `k ≥ 0` (for example a deposit or part of the fund share); a false claim not found out is paid.

(i)   `ic_iff`, `least_penalty`: filing a false claim does not pay, `(1 − v) b ≤ v k`, exactly when
      `v ≥ b / (b + k)`, and exactly when `k ≥ (1 − v) b / v`. Both thresholds are explicit.
(ii)  `dishonest_excess`: when the rule fails strictly, every member without a loss files, and the expected claims
      rise by `(1 − l) N (1 − v) b` over the honest level `l N b` (`l` the loss probability, `N` members).
(iii) `cap_mono`, `cap_lt`: at the steady fund of 801 the claims paid at cap, `(1 − ρ) κ B*(κ)`, rise strictly
      with `κ` and stay below `(1 − ρ) I`.
(iv)  `cover_iff`, `kstar_lt_one`: the cap covers the expected honest claims `E` exactly when
      `κ ≥ κ* = E ρ / ((1 − ρ)(I − E))`, and `κ* < 1` exactly when `E < (1 − ρ) I`. So honest claims can be paid
      in full at the steady state exactly when they are below `(1 − ρ) I`, and `κ*` is the least cap that does it.

Sharp: verification and the penalty are primitives, not a model of the court (790, 793 handle disputes); members
are risk-neutral in (i); claims are covered in expectation, not path by path (a bad date can exceed the cap: 787
then pays pro rata). -/
noncomputable section

namespace ClaimsIncentive
open SustainablePayout

/-- Expected gain from a false claim. -/
def gain (v b k : ℝ) : ℝ := (1 - v) * b - v * k

/-- (i) The rule is incentive-compatible exactly when verification is frequent enough. -/
theorem ic_iff {v b k : ℝ} (hbk : 0 < b + k) : gain v b k ≤ 0 ↔ b / (b + k) ≤ v := by
  unfold gain
  rw [div_le_iff₀ hbk]
  constructor <;> intro h <;> nlinarith [h]

/-- (i) or the penalty is large enough. -/
theorem least_penalty {v b k : ℝ} (hv : 0 < v) : gain v b k ≤ 0 ↔ (1 - v) * b / v ≤ k := by
  unfold gain
  rw [div_le_iff₀ hv]
  constructor <;> intro h <;> nlinarith [h]

/-- (ii) The excess expected claims when the rule fails. -/
theorem dishonest_excess {l N v b : ℝ} (hl : l < 1) (hN : 0 < N) (hv : v < 1) (hb : 0 < b) :
    l * N * b < l * N * b + (1 - l) * N * (1 - v) * b := by
  have := mul_pos (mul_pos (mul_pos (sub_pos.2 hl) hN) (sub_pos.2 hv)) hb
  linarith

/-- Claims paid at cap in the steady state. -/
def capc (I ρ κ : ℝ) : ℝ := (1 - ρ) * κ * fund κ I ρ

theorem capc_eq {I ρ κ : ℝ} : capc I ρ κ = (1 - ρ) * κ * I / (κ + ρ * (1 - κ)) := by
  unfold capc fund; ring

/-- (iii) The claims capacity rises with the cap. -/
theorem cap_mono {I ρ κ₁ κ₂ : ℝ} (hI : 0 < I) (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (h1 : 0 < κ₁) (h12 : κ₁ < κ₂)
    (h2 : κ₂ < 1) : capc I ρ κ₁ < capc I ρ κ₂ := by
  have hq1 := den_pos h1 (h12.trans h2) hρ0.le
  have hq2 := den_pos (h1.trans h12) h2 hρ0.le
  rw [capc_eq, capc_eq, div_lt_div_iff₀ hq1 hq2]
  have := mul_pos (mul_pos (mul_pos (sub_pos.2 hρ1) hI) hρ0) (sub_pos.2 h12)
  nlinarith [this]

/-- (iii) and stays below `(1 − ρ) I`. -/
theorem cap_lt {I ρ κ : ℝ} (hI : 0 < I) (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hκ0 : 0 < κ) (hκ1 : κ < 1) :
    capc I ρ κ < (1 - ρ) * I := by
  have hq := den_pos hκ0 hκ1 hρ0.le
  rw [capc_eq, div_lt_iff₀ hq]
  have := mul_pos (mul_pos (mul_pos (sub_pos.2 hρ1) hI) hρ0) (sub_pos.2 hκ1)
  nlinarith [this]

/-- (iv) The cap covers expected claims `E` exactly from `κ*` on. -/
theorem cover_iff {I ρ κ E : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (hκ0 : 0 < κ) (hκ1 : κ < 1) (hEI : E < I) :
    E ≤ capc I ρ κ ↔ E * ρ / ((1 - ρ) * (I - E)) ≤ κ := by
  have hq := den_pos hκ0 hκ1 hρ0
  have hd : 0 < (1 - ρ) * (I - E) := mul_pos (sub_pos.2 hρ1) (sub_pos.2 hEI)
  rw [capc_eq, le_div_iff₀ hq, div_le_iff₀ hd]
  constructor <;> intro h <;> nlinarith [h]

/-- (iv) `κ* < 1` exactly when `E < (1 − ρ) I`. -/
theorem kstar_lt_one {I ρ E : ℝ} (hρ1 : ρ < 1) (hEI : E < I) :
    E * ρ / ((1 - ρ) * (I - E)) < 1 ↔ E < (1 - ρ) * I := by
  have hd : 0 < (1 - ρ) * (I - E) := mul_pos (sub_pos.2 hρ1) (sub_pos.2 hEI)
  rw [div_lt_one hd]
  constructor <;> intro h <;> nlinarith [h]

#print axioms ClaimsIncentive.ic_iff
#print axioms ClaimsIncentive.least_penalty
#print axioms ClaimsIncentive.dishonest_excess
#print axioms ClaimsIncentive.cap_mono
#print axioms ClaimsIncentive.cap_lt
#print axioms ClaimsIncentive.cover_iff
#print axioms ClaimsIncentive.kstar_lt_one

end ClaimsIncentive
