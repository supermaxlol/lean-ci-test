import FisherUnique

/-! Stage 674 (draft): unique holdings and unique prices in the Fisher markets of stages 661/662 for
strictly quasi-concave certainty equivalents (662's open item: price uniqueness beyond the linear case).

Setting as in 662: `Eqm B M x q` is any competitive equilibrium, each `M k` is concave and homogeneous of
degree one on the nonnegative orthant `C`, and budgets `B k > 0`. Stage 662 proved that all equilibria give
every household the same value `M k (x k)`; it left holdings and (outside the linear case) prices open.

(i)   `holdings_unique`: if `M k` is STRICTLY quasi-concave between distinct holdings of equal positive value
      (`StrictQC`), all equilibria have the same holdings. Proof: values agree (662), so a different holding
      for one household makes the midpoint allocation strictly better for it and weakly better for all, and
      the midpoint is feasible; that beats the Eisenberg–Gale maximum every equilibrium attains (662).
(ii)  `deriv_eq_of_le`: if `φ` has derivative `D` at `0` and `φ t − φ 0 ≤ t c` near `0`, then `D = c`.
(iii) `price_formula`: if `M k` has partial derivative `D k z j` at holdings with `z j > 0`, then at every
      equilibrium, for any household holding issue `j`, `q j = B k · D k (x k) j / M k (x k)`. Proof: 662's
      `ratio_le` along `x k ± t eⱼ` (budgets bind) and (ii).
(iv)  `prices_unique`: every issue is held by someone (supplies clear), so with (i) and (iii) all equilibria
      have the same prices.

For CRRA certainty equivalents `M(z) = (Σ π_s (R z)_s^(1−δ))^(1/(1−δ))` with `δ > 0`, all `π_s > 0` and payoff
matrix `R` with independent columns (516's `hinj`), `M` is concave, homogeneous, differentiable where `R z > 0`,
and strictly quasi-concave: equal values at distinct `z ≠ w` force `R z, R w` non-proportional (homogeneity),
and the CES aggregator is strictly concave off rays (on paper, not formalised here). So CRRA Fisher markets
with independent payoffs have unique holdings and unique prices. Linear `M` (risk neutral) is excluded:
holdings need not be unique there (662), though prices are (662 `prices_unique`).
Status: PROVED ON PAPER, Lean draft not yet compiled. -/
noncomputable section
open Set Finset Filter Topology

namespace PriceUnique
open MixedFisher FisherUnique

variable {ι J : Type*} [Fintype ι] [Fintype J] [DecidableEq J] [Nonempty ι]
variable {B : ι → ℝ} {M : ι → (J → ℝ) → ℝ}

/-- Strict quasi-concavity between distinct holdings of equal positive value. -/
def StrictQC (M : ι → (J → ℝ) → ℝ) : Prop :=
  ∀ k (z w : J → ℝ), z ∈ C → w ∈ C → 0 < M k z → M k z = M k w → z ≠ w →
    M k z < M k ((1 / 2 : ℝ) • z + (1 / 2 : ℝ) • w)

omit [DecidableEq J] [Nonempty ι] in
/-- (i) Holdings are unique. -/
theorem holdings_unique (hhom : ∀ k z (t : ℝ), z ∈ C → 0 < t → M k (t • z) = t * M k z)
    (hconc : ∀ k, ConcaveOn ℝ C (M k)) (hsq : StrictQC M) (hB : ∀ k, 0 < B k)
    {x x' : ι → J → ℝ} {q q' : J → ℝ} (he : Eqm B M x q) (he' : Eqm B M x' q') : x = x' := by
  by_contra hne
  obtain ⟨k, hk⟩ : ∃ k, x k ≠ x' k := by
    by_contra h
    exact hne (funext fun i => not_not.1 fun hi => h ⟨i, hi⟩)
  have hu := he.2.2.2.2.1
  have hv : ∀ i, M i (x i) = M i (x' i) := values_unique hhom hconc hB he he'
  set m : ι → J → ℝ := fun i => (1 / 2 : ℝ) • x i + (1 / 2 : ℝ) • x' i
  have hmC : ∀ i, m i ∈ (C : Set (J → ℝ)) := fun i j => by
    simp only [m, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    nlinarith [he.1.1 i j, he'.1.1 i j]
  have hm : Feas m := ⟨hmC, fun j => by
    simp only [m, Pi.add_apply, Pi.smul_apply, smul_eq_mul, sum_add_distrib, ← mul_sum]
    linarith [he.1.2 j, he'.1.2 j]⟩
  have hMm : ∀ i, M i (x i) ≤ M i (m i) := fun i => by
    have h := (hconc i).2 (he.1.1 i) (he'.1.1 i) (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    calc M i (x i) = (1 / 2 : ℝ) • M i (x i) + (1 / 2 : ℝ) • M i (x' i) := by
          rw [← hv i, smul_eq_mul]; ring
      _ ≤ M i (m i) := h
  have hMk : M k (x k) < M k (m k) := hsq k _ _ (he.1.1 k) (he'.1.1 k) (hu k) (hv k) hk
  have hmpos : ∀ i, 0 < M i (m i) := fun i => (hu i).trans_le (hMm i)
  have hlt : F B M x < F B M m := by
    unfold F
    exact sum_lt_sum (fun i _ => mul_le_mul_of_nonneg_left (Real.log_le_log (hu i) (hMm i)) (hB i).le)
      ⟨k, Finset.mem_univ k, mul_lt_mul_of_pos_left (Real.log_lt_log (hu k) hMk) (hB k)⟩
  have := eqm_maximises hhom hB he hm hmpos
  linarith

/-- (ii) A one-sided linear bound near `0` pins the derivative. -/
lemma deriv_eq_of_le {φ : ℝ → ℝ} {D c : ℝ} (hd : HasDerivAt φ D 0)
    (hle : ∀ᶠ t in 𝓝 (0 : ℝ), φ t - φ 0 ≤ t * c) : D = c := by
  have hmin : IsLocalMin (fun t => φ 0 + t * c - φ t) 0 := by
    filter_upwards [hle] with t ht
    show φ 0 + 0 * c - φ 0 ≤ φ 0 + t * c - φ t
    linarith
  have hd2 : HasDerivAt (fun t => φ 0 + t * c - φ t) (1 * c - D) 0 :=
    (((hasDerivAt_id' (0 : ℝ)).mul_const c).const_add (φ 0)).sub hd
  have := hmin.hasDerivAt_eq_zero hd2
  linarith

omit [Nonempty ι] in
/-- (iii) The price of an issue is any holder's weighted marginal value. -/
theorem price_formula (hhom : ∀ k z (t : ℝ), z ∈ C → 0 < t → M k (t • z) = t * M k z)
    (hB : ∀ k, 0 < B k) {D : ι → (J → ℝ) → J → ℝ}
    (hD : ∀ k z j, z ∈ C → 0 < z j →
      HasDerivAt (fun t : ℝ => M k (z + t • Pi.single j (1 : ℝ))) (D k z j) 0)
    {x : ι → J → ℝ} {q : J → ℝ} (he : Eqm B M x q) {k : ι} {j : J} (hkj : 0 < x k j) :
    q j = B k * D k (x k) j / M k (x k) := by
  have hu := he.2.2.2.2.1 k
  have hbud := he.2.2.2.1 k
  have hBk := hB k
  have hle : ∀ᶠ t in 𝓝 (0 : ℝ), M k (x k + t • Pi.single j (1 : ℝ)) -
      M k (x k + (0 : ℝ) • Pi.single j (1 : ℝ)) ≤ t * (M k (x k) * q j / B k) := by
    have hnb : Ioo (-(x k j)) (x k j) ∈ 𝓝 (0 : ℝ) := Ioo_mem_nhds (by linarith) hkj
    filter_upwards [hnb] with t ht
    have hzC : x k + t • Pi.single j (1 : ℝ) ∈ (C : Set (J → ℝ)) := fun i => by
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      by_cases hi : i = j
      · subst hi
        rw [Pi.single_eq_same, mul_one]
        linarith [ht.1]
      · rw [Pi.single_eq_of_ne hi, mul_zero, add_zero]
        exact he.1.1 k i
    have hr := ratio_le hhom hB he k hzC
    have hcost : ∑ i, q i * (x k + t • (Pi.single j (1 : ℝ) : J → ℝ)) i = B k + t * q j := by
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_add, sum_add_distrib, hbud]
      congr 1
      rw [Finset.sum_eq_single j (fun i _ hi => by rw [Pi.single_eq_of_ne hi]; ring)
        (fun h => absurd (Finset.mem_univ j) h), Pi.single_eq_same]
      ring
    rw [hcost, div_le_iff₀ hu] at hr
    have hid : (B k + t * q j) / B k * M k (x k) = M k (x k) + t * (M k (x k) * q j / B k) := by
      rw [add_div, div_self hBk.ne']
      ring
    rw [zero_smul, add_zero]
    linarith
  have hDe := deriv_eq_of_le (hD k (x k) j (he.1.1 k) hkj) hle
  rw [hDe]
  field_simp

omit [Nonempty ι] in
/-- (iv) Equilibrium prices are unique. -/
theorem prices_unique (hhom : ∀ k z (t : ℝ), z ∈ C → 0 < t → M k (t • z) = t * M k z)
    (hconc : ∀ k, ConcaveOn ℝ C (M k)) (hsq : StrictQC M) (hB : ∀ k, 0 < B k)
    {D : ι → (J → ℝ) → J → ℝ}
    (hD : ∀ k z j, z ∈ C → 0 < z j →
      HasDerivAt (fun t : ℝ => M k (z + t • Pi.single j (1 : ℝ))) (D k z j) 0)
    {x x' : ι → J → ℝ} {q q' : J → ℝ} (he : Eqm B M x q) (he' : Eqm B M x' q') : q = q' := by
  have hx := holdings_unique hhom hconc hsq hB he he'
  funext j
  obtain ⟨k, hk⟩ : ∃ k, 0 < x k j := by
    by_contra h
    have hle : ∑ k, x k j ≤ 0 := sum_nonpos fun k _ => not_lt.1 fun hk => h ⟨k, hk⟩
    linarith [he.2.2.1 j]
  have hk' : 0 < x' k j := by rw [← hx]; exact hk
  rw [price_formula hhom hB hD he hk, price_formula hhom hB hD he' hk', hx]

end PriceUnique

end

#print axioms PriceUnique.holdings_unique
#print axioms PriceUnique.price_formula
#print axioms PriceUnique.prices_unique
