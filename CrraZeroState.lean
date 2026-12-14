import CrraStrictQC

/-! Stage 775 (draft): 675 with zero-payoff states when relative risk aversion is below one (closes 675's
first open item).

675 needed strictly positive payoffs in every state, because its utility `ut δ x = −(1/δ)·exp(−δ log x)`
takes the value `−1/δ` at `x = 0` (Lean's `log 0 = 0`), not the CRRA value `0`. For `−1 < δ < 0`
(relative risk aversion `1 + δ ∈ (0, 1)`) CRRA utility is finite and strictly concave on `[0, ∞)`, so a
zero-payoff state is harmless once the utility is written with `rpow`.

(i)   `u0_eq_ut`: `u0 δ x = −(1/δ)·x^(−δ)` agrees with 675's `ut δ` for `x > 0`.
(ii)  `u0_strict`, `u0_mono`: for `−1 < δ < 0`, `u0 δ` is strictly concave and monotone on `[0, ∞)`.
(iii) `EU0_mid`: expected utility `Σ π_s u0 δ (a_s)` with all `π_s > 0` is strictly midpoint-concave on
      nonnegative payoff vectors (zeros allowed).
(iv)  `crra_strictQC0`: CRRA certainty equivalents with relative risk aversion in `(0, 1)` satisfy 674's
      `StrictQC` when payoffs are only nonnegative and not identically zero wherever the value is positive.
(v)   `crra_prices_unique0`: with 674, unique holdings and prices in this case.
Status: draft. -/
noncomputable section
open Set Finset

namespace CrraZeroState
open MixedFisher FisherUnique PriceUnique CombinedCycle StrictPoolCRRA CrraStrictQC

variable {ι J Sx : Type*} [Fintype ι] [Fintype J] [DecidableEq J] [Fintype Sx] [Nonempty ι]
variable {M : ι → (J → ℝ) → ℝ}

/-- CRRA utility with exponent `−δ`, continued to `0` by `0 ^ (−δ) = 0`. -/
def u0 (δ x : ℝ) : ℝ := -(1 / δ) * x ^ (-δ)

/-- (i) Agrees with 675's utility on positive wealth. -/
theorem u0_eq_ut {δ : ℝ} (hδ : δ ≠ 0) {x : ℝ} (hx : 0 < x) : u0 δ x = ut δ x := by
  rw [ut_ne hδ, CrraOverlap.pw_rpow δ hx]
  rfl

lemma coef_pos {δ : ℝ} (hδ0 : δ < 0) : 0 < -(1 / δ) := by
  have : 1 / δ < 0 := one_div_neg.2 hδ0
  linarith

/-- (ii) Strict concavity on `[0, ∞)`. -/
theorem u0_strict {δ : ℝ} (hδ1 : -1 < δ) (hδ0 : δ < 0) : StrictConcaveOn ℝ (Ici 0) (u0 δ) := by
  have hc := coef_pos hδ0
  have hrp := Real.strictConcaveOn_rpow (p := -δ) (by linarith) (by linarith)
  refine ⟨convex_Ici 0, fun x hx y hy hxy a b ha hb hab => ?_⟩
  have h := hrp.2 hx hy hxy ha hb hab
  simp only [smul_eq_mul] at h ⊢
  simp only [u0]
  have := mul_lt_mul_of_pos_left h hc
  linarith

/-- (ii) Monotone on `[0, ∞)`. -/
theorem u0_mono {δ : ℝ} (hδ0 : δ < 0) {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) : u0 δ x ≤ u0 δ y := by
  unfold u0
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hx hxy (by linarith)) (coef_pos hδ0).le

/-- Expected utility of a payoff vector. -/
def EU0 (δ : ℝ) (π a : Sx → ℝ) : ℝ := ∑ s, π s * u0 δ (a s)

/-- (iii) Strict midpoint concavity on nonnegative payoffs. -/
theorem EU0_mid {δ : ℝ} (hδ1 : -1 < δ) (hδ0 : δ < 0) {π : Sx → ℝ} (hπ : ∀ s, 0 < π s) {a b : Sx → ℝ}
    (ha : ∀ s, 0 ≤ a s) (hb : ∀ s, 0 ≤ b s) (hab : a ≠ b) :
    (EU0 δ π a + EU0 δ π b) / 2 < EU0 δ π ((1 / 2 : ℝ) • a + (1 / 2 : ℝ) • b) := by
  obtain ⟨s, hs⟩ : ∃ s, a s ≠ b s := by
    by_contra h
    push Not at h
    exact hab (funext h)
  have hk : ∀ t, a t ≠ b t →
      (u0 δ (a t) + u0 δ (b t)) / 2 < u0 δ ((1 / 2 : ℝ) * a t + (1 / 2 : ℝ) * b t) := fun t h => by
    have := (u0_strict hδ1 hδ0).2 (mem_Ici.2 (ha t)) (mem_Ici.2 (hb t)) h
      (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
    simp only [smul_eq_mul] at this
    linarith
  have hpt : ∀ t, π t * ((u0 δ (a t) + u0 δ (b t)) / 2) ≤
      π t * u0 δ ((1 / 2 : ℝ) * a t + (1 / 2 : ℝ) * b t) := fun t => by
    by_cases h : a t = b t
    · rw [h, show (1 / 2 : ℝ) * b t + 1 / 2 * b t = b t by ring]
      apply le_of_eq
      ring
    · exact mul_le_mul_of_nonneg_left (hk t h).le (hπ t).le
  calc (EU0 δ π a + EU0 δ π b) / 2 = ∑ t, π t * ((u0 δ (a t) + u0 δ (b t)) / 2) := by
        unfold EU0
        rw [← sum_add_distrib, sum_div]
        exact sum_congr rfl fun t _ => by ring
    _ < ∑ t, π t * u0 δ ((1 / 2 : ℝ) * a t + (1 / 2 : ℝ) * b t) :=
        sum_lt_sum (fun t _ => hpt t) ⟨s, mem_univ s, mul_lt_mul_of_pos_left (hk s hs) (hπ s)⟩
    _ = EU0 δ π ((1 / 2 : ℝ) • a + (1 / 2 : ℝ) • b) := by
        unfold EU0
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]

/-- Nonnegative payoff vectors that are not identically zero. -/
def D0 : Set (Sx → ℝ) := {a | (∀ s, 0 ≤ a s) ∧ ∃ s, 0 < a s}

omit [Fintype Sx] in
lemma D0_mid : ∀ a ∈ (D0 : Set (Sx → ℝ)), ∀ b ∈ (D0 : Set (Sx → ℝ)),
    (1 / 2 : ℝ) • a + (1 / 2 : ℝ) • b ∈ (D0 : Set (Sx → ℝ)) := by
  rintro a ⟨ha, s, hs⟩ b ⟨hb, -⟩
  refine ⟨fun t => ?_, s, ?_⟩
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    linarith [ha t, hb t]
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    linarith [hb s]

omit [Fintype ι] [Nonempty ι] [DecidableEq J] in
/-- (iv) CRRA certainty equivalents with relative risk aversion in `(0, 1)` satisfy `StrictQC`,
zero-payoff states allowed. -/
theorem crra_strictQC0 {R : Sx → J → ℝ} (hinj : ∀ z w : J → ℝ, pay R z = pay R w → z = w)
    {δ : ι → ℝ} (hδ1 : ∀ k, -1 < δ k) (hδ0 : ∀ k, δ k < 0) {π : ι → Sx → ℝ} (hπ : ∀ k s, 0 < π k s)
    (hRD : ∀ k, ∀ z ∈ (C : Set (J → ℝ)), 0 < M k z → pay R z ∈ (D0 : Set (Sx → ℝ)))
    (hce : ∀ k, ∀ z ∈ (C : Set (J → ℝ)), pay R z ∈ (D0 : Set (Sx → ℝ)) →
      0 < M k z ∧ u0 (δ k) (M k z) = EU0 (δ k) (π k) (pay R z)) :
    StrictQC M :=
  strictQC_of_ce (D := D0) (φ := fun k => u0 (δ k)) (U := fun k => EU0 (δ k) (π k)) hinj D0_mid
    (fun k _ _ hx hxy => u0_mono (hδ0 k) hx.le hxy)
    (fun k _a ha _b hb hab => EU0_mid (hδ1 k) (hδ0 k) (hπ k) ha.1 hb.1 hab)
    hRD hce

omit [Nonempty ι] in
/-- (v) Unique holdings and prices for CRRA Fisher markets with relative risk aversion in `(0, 1)` and
zero-payoff states allowed. -/
theorem crra_prices_unique0 {B : ι → ℝ} {R : Sx → J → ℝ}
    (hinj : ∀ z w : J → ℝ, pay R z = pay R w → z = w)
    {δ : ι → ℝ} (hδ1 : ∀ k, -1 < δ k) (hδ0 : ∀ k, δ k < 0) {π : ι → Sx → ℝ} (hπ : ∀ k s, 0 < π k s)
    (hRD : ∀ k, ∀ z ∈ (C : Set (J → ℝ)), 0 < M k z → pay R z ∈ (D0 : Set (Sx → ℝ)))
    (hce : ∀ k, ∀ z ∈ (C : Set (J → ℝ)), pay R z ∈ (D0 : Set (Sx → ℝ)) →
      0 < M k z ∧ u0 (δ k) (M k z) = EU0 (δ k) (π k) (pay R z))
    (hhom : ∀ k z (t : ℝ), z ∈ C → 0 < t → M k (t • z) = t * M k z)
    (hconc : ∀ k, ConcaveOn ℝ C (M k)) (hB : ∀ k, 0 < B k)
    {Dv : ι → (J → ℝ) → J → ℝ}
    (hD : ∀ k z j, z ∈ C → 0 < z j →
      HasDerivAt (fun t : ℝ => M k (z + t • Pi.single j (1 : ℝ))) (Dv k z j) 0)
    {x x' : ι → J → ℝ} {q q' : J → ℝ} (he : Eqm B M x q) (he' : Eqm B M x' q') :
    x = x' ∧ q = q' := by
  have hsq := crra_strictQC0 hinj hδ1 hδ0 hπ hRD hce
  exact ⟨holdings_unique hhom hconc hsq hB he he', prices_unique hhom hconc hsq hB hD he he'⟩

end CrraZeroState

end

#print axioms CrraZeroState.u0_eq_ut
#print axioms CrraZeroState.u0_strict
#print axioms CrraZeroState.EU0_mid
#print axioms CrraZeroState.crra_strictQC0
#print axioms CrraZeroState.crra_prices_unique0
