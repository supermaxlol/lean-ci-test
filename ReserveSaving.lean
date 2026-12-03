import BellmanContraction

/-! Stage 759 (draft): 751's savings rule `S_{t+1} = β·(resources)` derived from an intertemporal log problem
(CLOSE_PLAN_2 T8a), with its exact scope.

A log household with discount factor `β ∈ (0,1)` holds resources `X > 0`, consumes `c ∈ (0, X)`, and saves
`X − c`. Next period's resources are `R_s·(X − c)` in state `s` (probability `p_s`, any gross returns `R_s > 0`).
(i)   `expected_value`: the expected 258 log-saver value at random returns equals its value at the certainty
      equivalent return `exp(E_p log R)`.
(ii)  `random_bellman_le`, `random_bellman_eq`: `V(X) = A + log X/(1 − β)` (with `A` at the certainty equivalent)
      satisfies the Bellman equation `V(X) = max_c log c + β E_p V(R_s (X − c))`. The maximum is at `c = (1 − β) X`,
      so the household saves exactly `β X` whatever the return distribution (258 `saver_bellman_le/eq`).
(iii) So 751's rule `S_{t+1,h} = β·(Σ_j R_{σ_t j} u_hj + y_h)` is the optimal log rule when the reserve income is
      a return on savings (next resources proportional to savings: `y_h` paid in proportion to the household's
      saving, e.g. as a reserve dividend). It stays positive even when every project pays zero, which is what 751 uses.
(iv)  `lumpsum_euler_gap` (NEGATIVE for lump-sum income): if instead `y > 0` arrives each period whatever was saved,
      the `β`-rule breaks the log Euler equation `c_{t+1}/c_t = β R`. Under the rule, consumption growth is
      `β R + y/X_t > β R`, so with lump-sum reserve income 751's rule is a behavioural rule, not the optimum.
Not claimed: the optimal rule with lump-sum income (it consumes out of the present value of future income; no
closed form with risky returns); verification beyond the Bellman equation (no transversality argument here; 258
verifies the same candidate in the deterministic case).
Status: PROVED (REPL-clean 2026-12-02). -/
noncomputable section
open scoped BigOperators
open Finset

namespace ReserveSaving
open BellmanContraction

variable {Sx : Type*} [Fintype Sx]

/-- Expected log return. -/
def EL (p R : Sx → ℝ) : ℝ := ∑ s, p s * Real.log (R s)

/-- (i) The expected value at random returns equals the value at the certainty-equivalent return. -/
theorem expected_value {p R : Sx → ℝ} (hp1 : ∑ s, p s = 1) (hR : ∀ s, 0 < R s) {β Z : ℝ} (hZ : 0 < Z) :
    ∑ s, p s * saverValue β (R s) (R s * Z) =
      saverValue β (Real.exp (EL p R)) (Real.exp (EL p R) * Z) := by
  have e : ∀ s, saverValue β (R s) (R s * Z) =
      (Real.log (1 - β) + β / (1 - β) * Real.log β) / (1 - β) + Real.log Z / (1 - β) +
        (β / (1 - β) / (1 - β) + 1 / (1 - β)) * Real.log (R s) := fun s => by
    unfold saverValue valueConst
    rw [Real.log_mul (hR s).ne' hZ.ne']
    ring
  have e2 : saverValue β (Real.exp (EL p R)) (Real.exp (EL p R) * Z) =
      (Real.log (1 - β) + β / (1 - β) * Real.log β) / (1 - β) + Real.log Z / (1 - β) +
        (β / (1 - β) / (1 - β) + 1 / (1 - β)) * EL p R := by
    unfold saverValue valueConst
    rw [Real.log_mul (Real.exp_pos _).ne' hZ.ne', Real.log_exp]
    ring
  rw [e2]
  simp only [e, mul_add, sum_add_distrib, ← sum_mul, hp1, one_mul, EL]
  congr 1
  rw [mul_sum]
  exact sum_congr rfl fun s _ => by ring

/-- (ii) Bellman inequality with random returns: no consumption beats `V`. -/
theorem random_bellman_le {p R : Sx → ℝ} (hp1 : ∑ s, p s = 1) (hR : ∀ s, 0 < R s) {β c X : ℝ}
    (hβ : 0 < β) (hβ1 : β < 1) (hc : 0 < c) (hcX : c < X) :
    Real.log c + β * ∑ s, p s * saverValue β (R s) (R s * (X - c)) ≤
      saverValue β (Real.exp (EL p R)) X := by
  rw [expected_value hp1 hR (by linarith)]
  exact saver_bellman_le β _ c X hβ hβ1 (Real.exp_pos _) hc hcX

/-- (ii) Saving the fraction `β` attains `V`. -/
theorem random_bellman_eq {p R : Sx → ℝ} (hp1 : ∑ s, p s = 1) (hR : ∀ s, 0 < R s) {β X : ℝ}
    (hβ : 0 < β) (hβ1 : β < 1) (hX : 0 < X) :
    Real.log ((1 - β) * X) + β * ∑ s, p s * saverValue β (R s) (R s * (X - (1 - β) * X)) =
      saverValue β (Real.exp (EL p R)) X := by
  have e : X - (1 - β) * X = β * X := by ring
  rw [e, expected_value hp1 hR (mul_pos hβ hX)]
  exact saver_bellman_eq β _ X hβ hβ1 (Real.exp_pos _) hX

/-- (iv) NEGATIVE for lump-sum income: under the `β`-rule consumption grows faster than the Euler equation allows. -/
theorem lumpsum_euler_gap {β R X y : ℝ} (hβ1 : β < 1) (hX : 0 < X) :
    (1 - β) * (R * (β * X) + y) / ((1 - β) * X) = β * R + y / X := by
  have : (1 - β) ≠ 0 := by linarith
  field_simp

theorem lumpsum_not_euler {β R X y : ℝ} (hβ1 : β < 1) (hX : 0 < X) (hy : 0 < y) :
    β * R < (1 - β) * (R * (β * X) + y) / ((1 - β) * X) := by
  rw [lumpsum_euler_gap hβ1 hX]; linarith [div_pos hy hX]

end ReserveSaving

end

#print axioms ReserveSaving.expected_value
#print axioms ReserveSaving.random_bellman_le
#print axioms ReserveSaving.random_bellman_eq
#print axioms ReserveSaving.lumpsum_not_euler
