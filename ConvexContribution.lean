import Mathlib

/-! Stage 452 (draft): contribution responses with a convex (quadratic) cost.

Stage 442 used a linear contribution cost, which gives all-or-nothing responses. Here a
household contributing `c ≥ 0` pays a convex cost `κ c² / 2` (`κ > 0`). Under the mixed payout
rule with pro-rata weight `lam` among `n ≥ 2` households, each unit contributed returns `θ`
(`θ > 0`) to the enterprise, of which the contributor receives the fraction
`α = lam + (1 − lam)/n`. Its own payoff from contributing `c` is `θ α c − κ c² / 2`
(others' contributions add a term independent of `c`).

(i) `best_response`: the unique best contribution is `c* = θ α / κ`; any other `c` is
    strictly worse, by exactly `κ (c − c*)² / 2`.
(ii) `efficient`: the contribution maximising total surplus (everyone gets the full return
     `θ`) is `cᵉ = θ / κ`.
(iii) `underprovision`: `c* = α cᵉ ≤ cᵉ`, strictly below whenever `lam < 1`: any rule that is
      not fully pro rata under-provides contributions, in proportion `α`.
(iv) `response_strictMono`: `c*` strictly increases in `lam`. With convex cost the response
     is continuous (no free-riding cliff as in 442), and equal split (`lam = 0`) still gives a
     positive contribution `θ / (n κ)`, falling like `1/n`.

Not proved: risk aversion of contributors, or contributions that pay off only at later
dates. -/
noncomputable section

namespace ConvexContribution

def alpha (lam : ℝ) (n : ℝ) : ℝ := lam + (1 - lam) / n

def pay (θ κ lam n c : ℝ) : ℝ := θ * alpha lam n * c - κ * c ^ 2 / 2

theorem best_response {θ κ : ℝ} (hκ : 0 < κ) (lam n c : ℝ) :
    pay θ κ lam n (θ * alpha lam n / κ) - pay θ κ lam n c
      = κ * (c - θ * alpha lam n / κ) ^ 2 / 2 := by
  unfold pay; field_simp; ring

theorem best_unique {θ κ : ℝ} (hκ : 0 < κ) (lam n c : ℝ) (hc : c ≠ θ * alpha lam n / κ) :
    pay θ κ lam n c < pay θ κ lam n (θ * alpha lam n / κ) := by
  have h := best_response (θ := θ) hκ lam n c
  have : 0 < κ * (c - θ * alpha lam n / κ) ^ 2 / 2 := by
    have := pow_pos_of_ne_zero (sub_ne_zero.2 hc) (n := 2)
    positivity
  linarith
where pow_pos_of_ne_zero {x : ℝ} (hx : x ≠ 0) {n : ℕ} : 0 < x ^ 2 := by positivity

/-- (ii) Total surplus per household `θ c − κ c²/2` is maximised at `θ/κ`. -/
theorem efficient {θ κ : ℝ} (hκ : 0 < κ) (c : ℝ) :
    θ * c - κ * c ^ 2 / 2 ≤ θ * (θ / κ) - κ * (θ / κ) ^ 2 / 2 := by
  have : θ * (θ / κ) - κ * (θ / κ) ^ 2 / 2 - (θ * c - κ * c ^ 2 / 2)
      = κ * (c - θ / κ) ^ 2 / 2 := by field_simp; ring
  have : 0 ≤ κ * (c - θ / κ) ^ 2 / 2 := by positivity
  linarith

theorem alpha_le_one {lam n : ℝ} (hl1 : lam ≤ 1) (hn : 1 ≤ n) : alpha lam n ≤ 1 := by
  unfold alpha
  have hn0 : 0 < n := by linarith
  have : (1 - lam) / n ≤ 1 - lam := div_le_self (by linarith) hn
  linarith

theorem alpha_lt_one {lam n : ℝ} (hl1 : lam < 1) (hn : 1 < n) : alpha lam n < 1 := by
  unfold alpha
  have : (1 - lam) / n < 1 - lam := div_lt_self (by linarith) hn
  linarith

/-- (iii) Under-provision in proportion `α`. -/
theorem underprovision {θ κ lam n : ℝ} (hθ : 0 < θ) (hκ : 0 < κ) (hl1 : lam < 1) (hn : 1 < n) :
    θ * alpha lam n / κ = alpha lam n * (θ / κ) ∧ θ * alpha lam n / κ < θ / κ := by
  refine ⟨by ring, ?_⟩
  rw [div_lt_div_iff_of_pos_right hκ]
  nlinarith [alpha_lt_one hl1 hn]

/-- (iv) The response increases strictly with the pro-rata weight. -/
theorem response_strictMono {θ κ n : ℝ} (hθ : 0 < θ) (hκ : 0 < κ) (hn : 1 < n) :
    StrictMono fun lam => θ * alpha lam n / κ := by
  intro l1 l2 h
  simp only
  rw [div_lt_div_iff_of_pos_right hκ]
  apply mul_lt_mul_of_pos_left _ hθ
  unfold alpha
  have hn0 : 0 < n := by linarith
  rw [← sub_pos]
  have : l2 + (1 - l2) / n - (l1 + (1 - l1) / n) = (l2 - l1) * (1 - 1 / n) := by
    field_simp; ring
  rw [this]
  apply mul_pos (by linarith)
  rw [sub_pos, div_lt_one hn0]; exact hn

theorem equal_split_positive {θ κ n : ℝ} (hθ : 0 < θ) (hκ : 0 < κ) (hn : 0 < n) :
    θ * alpha 0 n / κ = θ / (n * κ) ∧ 0 < θ * alpha 0 n / κ := by
  refine ⟨by unfold alpha; field_simp; ring, ?_⟩
  unfold alpha; positivity

end ConvexContribution

#print axioms ConvexContribution.best_response
#print axioms ConvexContribution.best_unique
#print axioms ConvexContribution.efficient
#print axioms ConvexContribution.underprovision
#print axioms ConvexContribution.response_strictMono
#print axioms ConvexContribution.equal_split_positive
