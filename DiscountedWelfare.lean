import ExpectedWelfare

/-! Stage 451 (draft): discounted expected household welfare over many dates.

A law on outcome paths over `T` dates: paths `p : P` (finite) with weights `w p ≥ 0`. On path `p`
at date `t < T`, households have prior resources `b p t` and a distribution rule pays `d p t`
with `Σ_i d p t i = Tot p t`. Discounted welfare is `Σ_t β^t Σ_i u(b p t i + d p t i)`,
`0 ≤ β`, `u` concave. Any path law works: i.i.d. (445), Markov (449), or any other.

(i) `discounted_bound`: expected discounted welfare under ANY full-payout rule (any rule per
    path and date) is at most the expected discounted equal-split bound.
(ii) `discounted_attains`: a rule that equalizes final resources at every date on every path
     attains it.
(iii) `discounted_bounded`: if utility values are at most `M ≥ 0` and `β < 1`, with path
      weights summing to 1, expected discounted welfare is at most `n M / (1 − β)` for every
      horizon `T`, so the infinite-horizon value is bounded.

Not proved: which rule a society should choose (normative), or welfare effects of rules that
change future resources through reinvestment (here resources `b` are given per path and date). -/
noncomputable section
open scoped BigOperators

namespace DiscountedWelfare
open GovernanceWelfare

variable {H P : Type*} [Fintype H] [Nonempty H] [Fintype P]

def dw (u : ℝ → ℝ) (β : ℝ) (T : ℕ) (b d : P → ℕ → H → ℝ) (p : P) : ℝ :=
  ∑ t ∈ Finset.range T, β ^ t * ∑ i, u (b p t i + d p t i)

def bound (u : ℝ → ℝ) (β : ℝ) (T : ℕ) (b : P → ℕ → H → ℝ) (Tot : P → ℕ → ℝ) (p : P) : ℝ :=
  ∑ t ∈ Finset.range T, β ^ t *
    (Fintype.card H * u ((∑ i, b p t i + Tot p t) / Fintype.card H))

theorem discounted_bound (u : ℝ → ℝ) (hu : ConcaveOn ℝ Set.univ u) {β : ℝ} (hβ : 0 ≤ β)
    (T : ℕ) (w : P → ℝ) (hw : ∀ p, 0 ≤ w p) (b d : P → ℕ → H → ℝ) (Tot : P → ℕ → ℝ)
    (hd : ∀ p t, ∑ i, d p t i = Tot p t) :
    ∑ p, w p * dw u β T b d p ≤ ∑ p, w p * bound u β T b Tot p :=
  Finset.sum_le_sum fun p _ => mul_le_mul_of_nonneg_left
    (Finset.sum_le_sum fun t _ => mul_le_mul_of_nonneg_left
      (rule_bound u hu (b p t) (d p t) (hd p t)) (pow_nonneg hβ t)) (hw p)

theorem discounted_attains (u : ℝ → ℝ) (β : ℝ) (T : ℕ) (w : P → ℝ) (b d : P → ℕ → H → ℝ)
    (Tot : P → ℕ → ℝ) (hd : ∀ p t, ∑ i, d p t i = Tot p t) (m : P → ℕ → ℝ)
    (heq : ∀ p t i, b p t i + d p t i = m p t) :
    ∑ p, w p * dw u β T b d p = ∑ p, w p * bound u β T b Tot p :=
  Finset.sum_congr rfl fun p _ => by
    unfold dw bound
    congr 1
    exact Finset.sum_congr rfl fun t _ => by
      rw [equalizing_attains u (b p t) (d p t) (hd p t) (m p t) (heq p t)]

omit [Nonempty H] in
theorem discounted_bounded (u : ℝ → ℝ) {β M : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) (hM : 0 ≤ M)
    (T : ℕ) (w : P → ℝ) (hw : ∀ p, 0 ≤ w p) (hw1 : ∑ p, w p = 1) (b d : P → ℕ → H → ℝ)
    (hu : ∀ p t i, u (b p t i + d p t i) ≤ M) :
    ∑ p, w p * dw u β T b d p ≤ Fintype.card H * M / (1 - β) := by
  have hgeo : ∑ t ∈ Finset.range T, β ^ t ≤ 1 / (1 - β) := by
    have := geom_sum_Ico_le_of_lt_one (m := 0) (n := T) hβ0 hβ1
    rwa [← Finset.range_eq_Ico, pow_zero] at this
  set C := (Fintype.card H : ℝ) * M with hC
  have hC0 : 0 ≤ C := mul_nonneg (Nat.cast_nonneg _) hM
  have hpath : ∀ p, dw u β T b d p ≤ C / (1 - β) := fun p => by
    unfold dw
    calc ∑ t ∈ Finset.range T, β ^ t * ∑ i, u (b p t i + d p t i)
        ≤ ∑ t ∈ Finset.range T, β ^ t * C := Finset.sum_le_sum fun t _ =>
          mul_le_mul_of_nonneg_left (by
            calc ∑ i, u (b p t i + d p t i) ≤ ∑ _i : H, M := Finset.sum_le_sum fun i _ => hu p t i
              _ = C := by simp [hC, Finset.card_univ]) (pow_nonneg hβ0 t)
      _ = C * ∑ t ∈ Finset.range T, β ^ t := by rw [Finset.mul_sum]; ring_nf
      _ ≤ C * (1 / (1 - β)) := mul_le_mul_of_nonneg_left hgeo hC0
      _ = C / (1 - β) := by ring
  calc ∑ p, w p * dw u β T b d p ≤ ∑ p, w p * (C / (1 - β)) :=
        Finset.sum_le_sum fun p _ => mul_le_mul_of_nonneg_left (hpath p) (hw p)
    _ = C / (1 - β) := by rw [← Finset.sum_mul, hw1, one_mul]

end DiscountedWelfare

#print axioms DiscountedWelfare.discounted_bound
#print axioms DiscountedWelfare.discounted_attains
#print axioms DiscountedWelfare.discounted_bounded
