import FisherUnique

/-! Stage 663 (draft): unique equilibrium prices in the mixed market of stage 661 (662's open item).

662 proved that values are unique in every equilibrium and that prices are unique in the linear (risk-neutral) case.
Here prices are unique for ANY certainty equivalents satisfying 661's `CE` (continuous, homogeneous, supergradients,
directional derivatives at positive value) and concave: risk-neutral and CRRA households with different beliefs.

(i)   `swap`: if `(x, q)` and `(x', q')` are equilibria, then `(x', q)` is an equilibrium too (values agree by 662;
      `ratio_le` then forces `q·x'_k ≥ B k`, and summing with clearing forces equality and full clearing).
(ii)  `price_pin`: at an equilibrium `(x, q)`, if `x k j > 0` then `q j = B k g k (x k) j / M k (x k)`. Moving spending
      between `j` and the rest of the portfolio along `d = e_j − (q j / B k) x_k` keeps the budget and, for small
      steps of either sign, nonnegativity; so `0` is a local maximum, the derivative vanishes, and Euler finishes.
(iii) `prices_unique`: hence `q j` is fixed by the allocation; by (i) `q` and `q'` both support `x'`, so `q = q'`.

Not claimed: uniqueness of allocations (fails with identical households). Status: PROVED ON PAPER,
Lean draft not yet compiled. -/
noncomputable section
open Set Finset Filter Topology

namespace FisherPrices
open MixedFisher FisherUnique

variable {ι J : Type*} [Fintype ι] [Fintype J] [DecidableEq J] [Nonempty ι]
variable {B : ι → ℝ} {M : ι → (J → ℝ) → ℝ} {g : ι → (J → ℝ) → J → ℝ}

omit [DecidableEq J] [Nonempty ι] in
/-- (i) Equilibrium prices support every equilibrium allocation. -/
theorem swap (hM : CE M g) (hconc : ∀ k, ConcaveOn ℝ C (M k)) (hB : ∀ k, 0 < B k)
    {x x' : ι → J → ℝ} {q q' : J → ℝ} (he : Eqm B M x q) (he' : Eqm B M x' q') : Eqm B M x' q := by
  have hu : ∀ k, M k (x k) = M k (x' k) := values_unique hM.hom hconc hB he he'
  have hq := he.2.1
  have hge : ∀ k, B k ≤ ∑ j, q j * x' k j := fun k => by
    have h := ratio_le hM.hom hB he k (he'.1.1 k)
    rw [← hu k, div_self (he.2.2.2.2.1 k).ne', le_div_iff₀ (hB k), one_mul] at h
    exact h
  have htot : ∑ k, ∑ j, q j * x' k j = ∑ j, q j * ∑ k, x' k j := by
    rw [sum_comm]; exact sum_congr rfl fun j _ => by rw [mul_sum]
  have hBq : ∑ k, B k = ∑ j, q j := by
    rw [← sum_congr rfl fun k _ => he.2.2.2.1 k, sum_comm]
    exact sum_congr rfl fun j _ => by rw [← mul_sum, he.2.2.1 j, mul_one]
  have hle : ∑ j, q j * ∑ k, x' k j ≤ ∑ j, q j := sum_le_sum fun j _ => by
    have := mul_le_mul_of_nonneg_left (he'.1.2 j) (hq j).le; linarith
  have hsumge : ∑ k, B k ≤ ∑ k, ∑ j, q j * x' k j := sum_le_sum fun k _ => hge k
  -- all inequalities are equalities
  have hspend : ∀ k, ∑ j, q j * x' k j = B k := by
    have hsum_eq : ∑ k, (∑ j, q j * x' k j - B k) = 0 := by
      rw [sum_sub_distrib]; linarith
    intro k
    have := (sum_eq_zero_iff_of_nonneg fun k _ => sub_nonneg.2 (hge k)).1 hsum_eq k (Finset.mem_univ k)
    linarith
  have hclear : ∀ j, ∑ k, x' k j = 1 := by
    have hz : ∑ j, q j * (1 - ∑ k, x' k j) = 0 := by
      simp only [mul_sub, mul_one, sum_sub_distrib]
      have : ∑ k, ∑ j, q j * x' k j = ∑ k, B k := sum_congr rfl fun k _ => hspend k
      linarith
    intro j
    have := (sum_eq_zero_iff_of_nonneg fun j _ => mul_nonneg (hq j).le (sub_nonneg.2 (he'.1.2 j))).1 hz j
      (Finset.mem_univ j)
    rcases mul_eq_zero.1 this with h | h
    · exact absurd h (hq j).ne'
    · linarith
  refine ⟨he'.1, hq, hclear, hspend, he'.2.2.2.2.1, fun k z hz hbud => ?_⟩
  rw [← hu k]; exact he.2.2.2.2.2 k z hz hbud

omit [Nonempty ι] in
/-- (ii) A holder of `j` pins its price. -/
theorem price_pin (hM : CE M g) (hB : ∀ k, 0 < B k) {x : ι → J → ℝ} {q : J → ℝ} (he : Eqm B M x q)
    {k : ι} {j : J} (hkj : 0 < x k j) : q j = B k * g k (x k) j / M k (x k) := by
  obtain ⟨hx, hq, -, hsp, hu, hopt⟩ := he
  set d : J → ℝ := fun l => (if l = j then 1 else 0) - q j / B k * x k l
  have hd : ∑ l, q l * d l = 0 := by
    simp only [d, mul_sub, sum_sub_distrib, mul_ite, mul_one, mul_zero, sum_ite_eq', Finset.mem_univ, ite_true]
    have : ∑ l, q l * (q j / B k * x k l) = q j / B k * B k := by
      rw [← hsp k, mul_sum]; exact sum_congr rfl fun l _ => by ring
    rw [this, div_mul_cancel₀ _ (hB k).ne', sub_self]
  have hcost : ∀ ε : ℝ, ∑ l, q l * (x k + ε • d) l = B k := fun ε => by
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_add, sum_add_distrib, hsp k]
    rw [show ∑ l, q l * (ε * d l) = ε * ∑ l, q l * d l by
      rw [mul_sum]; exact sum_congr rfl fun l _ => by ring, hd, mul_zero, add_zero]
  -- nonnegativity for small steps of either sign
  have hnear : ∀ᶠ ε in 𝓝 (0 : ℝ), x k + ε • d ∈ (C : Set (J → ℝ)) := by
    have hcoef : ∀ᶠ ε in 𝓝 (0 : ℝ), 0 < 1 - ε * (q j / B k) :=
      (continuous_const.sub (continuous_id.mul continuous_const)).continuousAt.eventually
        (lt_mem_nhds (by simp))
    have hj : ∀ᶠ ε in 𝓝 (0 : ℝ), 0 < x k j * (1 - ε * (q j / B k)) + ε :=
      ((continuous_const.mul (continuous_const.sub (continuous_id.mul continuous_const))).add
        continuous_id).continuousAt.eventually (lt_mem_nhds (by simpa using hkj))
    filter_upwards [hcoef, hj] with ε h1 h2
    intro l
    simp only [d, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    by_cases hl : l = j
    · subst hl; simp only [ite_true]; nlinarith
    · simp only [hl, ite_false, zero_sub]; nlinarith [hx.1 k l, mul_nonneg (hx.1 k l) h1.le]
  have hmax : IsLocalMax (fun ε : ℝ => M k (x k + ε • d)) 0 := by
    filter_upwards [hnear] with ε hε
    simpa using hopt k _ hε (hcost ε).le
  have hzero := hmax.hasDerivAt_eq_zero (hM.deriv k (x k) (hx.1 k) (hu k) d)
  classical
  have heul := euler hM (hx.1 k) (hu k)
  have : ∑ l, g k (x k) l * d l = g k (x k) j - q j / B k * M k (x k) := by
    simp only [d, mul_sub, sum_sub_distrib, mul_ite, mul_one, mul_zero, sum_ite_eq', Finset.mem_univ, ite_true]
    rw [← heul, mul_sum]; congr 1; exact sum_congr rfl fun l _ => by ring
  rw [this] at hzero
  have hBk := hB k
  rw [eq_div_iff (hu k).ne']
  field_simp at hzero
  linarith

omit [Nonempty ι] in
/-- (iii) Equilibrium prices are unique. -/
theorem prices_unique (hM : CE M g) (hconc : ∀ k, ConcaveOn ℝ C (M k)) (hB : ∀ k, 0 < B k)
    {x x' : ι → J → ℝ} {q q' : J → ℝ} (he : Eqm B M x q) (he' : Eqm B M x' q') : q = q' := by
  have hs := swap hM hconc hB he he'
  funext j
  obtain ⟨k, hk⟩ : ∃ k, 0 < x' k j := by
    by_contra h
    push Not at h
    linarith [he'.2.2.1 j, sum_nonpos fun k (_ : k ∈ Finset.univ) => h k]
  rw [price_pin hM hB hs hk, price_pin hM hB he' hk]

end FisherPrices

end

#print axioms FisherPrices.swap
#print axioms FisherPrices.prices_unique
