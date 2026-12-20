import Mathlib

/-!
Stage 290: Wilson's converse — linear sharing forces common cautiousness.

Two households with marginal utilities `gi`, `gj` (derivatives `hi`, `hj`) share output `Y`
by affine rules `ci Y = bi * Y + ki`, `cj Y = bj * Y + kj` that satisfy the first-order
conditions of an efficient allocation, `λi * gi (ci Y) = μ Y = λj * gj (cj Y)`, for all `Y`
in an open set `U`.  Risk tolerance `T` is defined by `T x * g' x = - g x`.

* `foc_deriv` — differentiating the first-order condition;
* `tolerance_share` — `Ti (ci Y) * μ' Y = - bi * μ Y`: each household's risk tolerance at its
  consumption is its slope times the aggregate tolerance (Wilson's identity, affine case);
* `wilson_converse` — the derivatives of risk tolerance (cautiousness) agree along the rule:
  `Ti' (ci Y) = Tj' (cj Y)` for all `Y ∈ U`;
* `wilson_hara` — in particular, for HARA households (`T x = α + ρ x`) linear sharing is
  efficient only if `ρi = ρj`: a common slope.
-/

noncomputable section

open Filter Topology

namespace WilsonConverse

/-- Differentiating the first-order condition along an affine rule. -/
theorem foc_deriv (g h μ μd : ℝ → ℝ) (lam b k : ℝ) (U : Set ℝ) (hU : IsOpen U)
    (hg : ∀ Y ∈ U, HasDerivAt g (h (b * Y + k)) (b * Y + k))
    (hμ : ∀ Y ∈ U, HasDerivAt μ (μd Y) Y)
    (hfoc : ∀ Y ∈ U, lam * g (b * Y + k) = μ Y) :
    ∀ Y ∈ U, lam * (h (b * Y + k) * (b * 1)) = μd Y := by
  intro Y hY
  have h1 := ((hg Y hY).comp Y (((hasDerivAt_id' Y).const_mul b).add_const k)).const_mul lam
  have h2 : HasDerivAt μ (lam * (h (b * Y + k) * (b * 1))) Y :=
    h1.congr_of_eventuallyEq (Filter.eventually_of_mem (hU.mem_nhds hY)
      (fun y hy => (hfoc y hy).symm))
  exact ((hμ Y hY).unique h2).symm

/-- **Wilson's identity along an affine rule.** -/
theorem tolerance_share (g h T μ μd : ℝ → ℝ) (lam b k : ℝ) (U : Set ℝ) (hU : IsOpen U)
    (hg : ∀ Y ∈ U, HasDerivAt g (h (b * Y + k)) (b * Y + k))
    (hμ : ∀ Y ∈ U, HasDerivAt μ (μd Y) Y)
    (hfoc : ∀ Y ∈ U, lam * g (b * Y + k) = μ Y)
    (hT : ∀ x, T x * h x = - g x) :
    ∀ Y ∈ U, T (b * Y + k) * μd Y = - b * μ Y := by
  intro Y hY
  rw [← foc_deriv g h μ μd lam b k U hU hg hμ hfoc Y hY, ← hfoc Y hY]
  have := hT (b * Y + k)
  linear_combination lam * b * this

/-- **Wilson's converse.**  If two households share by affine rules satisfying the
efficiency conditions, their cautiousness (derivative of risk tolerance) agrees along the
rules. -/
theorem wilson_converse (gi hi Ti Ti' gj hj Tj Tj' μ μd : ℝ → ℝ)
    (lami lamj bi ki bj kj : ℝ) (U : Set ℝ) (hU : IsOpen U)
    (hlami : lami ≠ 0) (hbi : bi ≠ 0) (hbj : bj ≠ 0) (hhi : ∀ x, hi x ≠ 0)
    (hgi : ∀ Y ∈ U, HasDerivAt gi (hi (bi * Y + ki)) (bi * Y + ki))
    (hgj : ∀ Y ∈ U, HasDerivAt gj (hj (bj * Y + kj)) (bj * Y + kj))
    (hμ : ∀ Y ∈ U, HasDerivAt μ (μd Y) Y)
    (hfi : ∀ Y ∈ U, lami * gi (bi * Y + ki) = μ Y)
    (hfj : ∀ Y ∈ U, lamj * gj (bj * Y + kj) = μ Y)
    (hTi : ∀ x, Ti x * hi x = - gi x) (hTj : ∀ x, Tj x * hj x = - gj x)
    (hTi' : ∀ x, HasDerivAt Ti (Ti' x) x) (hTj' : ∀ x, HasDerivAt Tj (Tj' x) x) :
    ∀ Y ∈ U, Ti' (bi * Y + ki) = Tj' (bj * Y + kj) := by
  have hd := foc_deriv gi hi μ μd lami bi ki U hU hgi hμ hfi
  have hne : ∀ Y ∈ U, μd Y ≠ 0 := by
    intro Y hY
    rw [← hd Y hY, mul_one]
    exact mul_ne_zero hlami (mul_ne_zero (hhi _) hbi)
  have si := tolerance_share gi hi Ti μ μd lami bi ki U hU hgi hμ hfi hTi
  have sj := tolerance_share gj hj Tj μ μd lamj bj kj U hU hgj hμ hfj hTj
  have heq : ∀ y ∈ U, bj * Ti (bi * y + ki) = bi * Tj (bj * y + kj) := by
    intro y hy
    have h1 := si y hy
    have h2 := sj y hy
    have h3 : (bj * Ti (bi * y + ki) - bi * Tj (bj * y + kj)) * μd y = 0 := by
      linear_combination bj * h1 - bi * h2
    rcases mul_eq_zero.1 h3 with h | h
    · linarith
    · exact absurd h (hne y hy)
  intro Y hY
  have d1 := ((hTi' (bi * Y + ki)).comp Y
    (((hasDerivAt_id' Y).const_mul bi).add_const ki)).const_mul bj
  have d2 := ((hTj' (bj * Y + kj)).comp Y
    (((hasDerivAt_id' Y).const_mul bj).add_const kj)).const_mul bi
  have d1' : HasDerivAt (fun y => bi * Tj (bj * y + kj))
      (bj * (Ti' (bi * Y + ki) * (bi * 1))) Y :=
    d1.congr_of_eventuallyEq (Filter.eventually_of_mem (hU.mem_nhds hY)
      (fun y hy => (heq y hy).symm))
  have h4 := d1'.unique d2
  have h5 : (bi * bj) * (Ti' (bi * Y + ki) - Tj' (bj * Y + kj)) = 0 := by
    linear_combination h4
  rcases mul_eq_zero.1 h5 with h | h
  · exact absurd h (mul_ne_zero hbi hbj)
  · linarith

/-- **HARA case: linear sharing needs a common slope.** -/
theorem wilson_hara (gi hi Ti gj hj Tj μ μd : ℝ → ℝ)
    (lami lamj bi ki bj kj ρi ρj : ℝ) (U : Set ℝ) (hU : IsOpen U) (hUne : U.Nonempty)
    (hlami : lami ≠ 0) (hbi : bi ≠ 0) (hbj : bj ≠ 0) (hhi : ∀ x, hi x ≠ 0)
    (hgi : ∀ Y ∈ U, HasDerivAt gi (hi (bi * Y + ki)) (bi * Y + ki))
    (hgj : ∀ Y ∈ U, HasDerivAt gj (hj (bj * Y + kj)) (bj * Y + kj))
    (hμ : ∀ Y ∈ U, HasDerivAt μ (μd Y) Y)
    (hfi : ∀ Y ∈ U, lami * gi (bi * Y + ki) = μ Y)
    (hfj : ∀ Y ∈ U, lamj * gj (bj * Y + kj) = μ Y)
    (hTi : ∀ x, Ti x * hi x = - gi x) (hTj : ∀ x, Tj x * hj x = - gj x)
    (hTi' : ∀ x, HasDerivAt Ti ρi x) (hTj' : ∀ x, HasDerivAt Tj ρj x) :
    ρi = ρj := by
  obtain ⟨Y, hY⟩ := hUne
  exact wilson_converse gi hi Ti (fun _ => ρi) gj hj Tj (fun _ => ρj) μ μd lami lamj bi ki bj kj
    U hU hlami hbi hbj hhi hgi hgj hμ hfi hfj hTi hTj hTi' hTj' Y hY


/-- Non-vacuity witness for `wilson_converse`. Household `i` has marginal
utility `-2x`, derivative `-2`, risk tolerance `-x`; household `j` has
marginal utility `-x`, derivative `-1`, risk tolerance `-x`. Sharing slopes
`1/4` and `1/2`, intercepts `0`, weights `1`, common value `-Y / 2` on the
whole line. Every hypothesis holds and the headline is applied. -/
theorem wilson_converse_witness :
    IsOpen (Set.univ : Set ℝ) ∧ (1 : ℝ) ≠ 0 ∧ (1 / 4 : ℝ) ≠ 0 ∧
    (1 / 2 : ℝ) ≠ 0 ∧ (∀ (x : ℝ), (fun _ => (-2 : ℝ)) x ≠ 0) ∧
    (∀ (Y : ℝ) ∈ (Set.univ : Set ℝ),
      HasDerivAt (fun (x : ℝ) => -2 * x) ((fun _ => (-2 : ℝ)) (1 / 4 * Y + 0))
        (1 / 4 * Y + 0)) ∧
    (∀ (Y : ℝ) ∈ (Set.univ : Set ℝ),
      HasDerivAt (fun (x : ℝ) => -x) ((fun _ => (-1 : ℝ)) (1 / 2 * Y + 0))
        (1 / 2 * Y + 0)) ∧
    (∀ (Y : ℝ) ∈ (Set.univ : Set ℝ),
      HasDerivAt (fun (Y : ℝ) => -(Y / 2)) ((fun _ => (-1 / 2 : ℝ)) Y) Y) ∧
    (∀ (Y : ℝ) ∈ (Set.univ : Set ℝ), (1 : ℝ) * (fun (x : ℝ) => -2 * x) (1 / 4 * Y + 0)
      = (fun (Y : ℝ) => -(Y / 2)) Y) ∧
    (∀ (Y : ℝ) ∈ (Set.univ : Set ℝ), (1 : ℝ) * (fun (x : ℝ) => -x) (1 / 2 * Y + 0)
      = (fun (Y : ℝ) => -(Y / 2)) Y) ∧
    (∀ (x : ℝ), (fun (x : ℝ) => -x) x * (fun _ => (-2 : ℝ)) x = -(fun (x : ℝ) => -2 * x) x) ∧
    (∀ (x : ℝ), (fun (x : ℝ) => -x) x * (fun _ => (-1 : ℝ)) x = -(fun (x : ℝ) => -x) x) ∧
    (∀ (x : ℝ), HasDerivAt (fun (x : ℝ) => -x) ((fun _ => (-1 : ℝ)) x) x) ∧
    (∀ (x : ℝ), HasDerivAt (fun (x : ℝ) => -x) ((fun _ => (-1 : ℝ)) x) x) ∧
    ∀ (Y : ℝ) ∈ (Set.univ : Set ℝ),
      (fun _ => (-1 : ℝ)) (1 / 4 * Y + 0)
        = (fun _ => (-1 : ℝ)) (1 / 2 * Y + 0) := by
  have hgi : ∀ (Y : ℝ) ∈ (Set.univ : Set ℝ),
      HasDerivAt (fun (x : ℝ) => -2 * x) ((fun _ => (-2 : ℝ)) (1 / 4 * Y + 0))
        (1 / 4 * Y + 0) := by
    intro Y _
    simpa using (hasDerivAt_id' (1 / 4 * Y + 0)).const_mul (-2 : ℝ)
  have hgj : ∀ (Y : ℝ) ∈ (Set.univ : Set ℝ),
      HasDerivAt (fun (x : ℝ) => -x) ((fun _ => (-1 : ℝ)) (1 / 2 * Y + 0))
        (1 / 2 * Y + 0) := by
    intro Y _
    exact hasDerivAt_neg' _
  have hμ : ∀ (Y : ℝ) ∈ (Set.univ : Set ℝ),
      HasDerivAt (fun (Y : ℝ) => -(Y / 2)) ((fun _ => (-1 / 2 : ℝ)) Y) Y := by
    intro Y _
    simpa using (hasDerivAt_neg' Y).div_const (2 : ℝ)
  have hfi : ∀ (Y : ℝ) ∈ (Set.univ : Set ℝ),
      (1 : ℝ) * (fun (x : ℝ) => -2 * x) (1 / 4 * Y + 0) = (fun (Y : ℝ) => -(Y / 2)) Y := by
    intro Y _
    ring
  have hfj : ∀ (Y : ℝ) ∈ (Set.univ : Set ℝ),
      (1 : ℝ) * (fun (x : ℝ) => -x) (1 / 2 * Y + 0) = (fun (Y : ℝ) => -(Y / 2)) Y := by
    intro Y _
    ring
  have hTi : ∀ (x : ℝ), (fun (x : ℝ) => -x) x * (fun _ => (-2 : ℝ)) x
      = -(fun (x : ℝ) => -2 * x) x := fun (x : ℝ) => by ring
  have hTj : ∀ (x : ℝ), (fun (x : ℝ) => -x) x * (fun _ => (-1 : ℝ)) x
      = -(fun (x : ℝ) => -x) x := fun (x : ℝ) => by ring
  have hT' : ∀ (x : ℝ), HasDerivAt (fun (x : ℝ) => -x) ((fun _ => (-1 : ℝ)) x) x := by
    intro x
    exact hasDerivAt_neg' x
  exact ⟨isOpen_univ, by norm_num, by norm_num, by norm_num,
    fun (x : ℝ) => by norm_num, hgi, hgj, hμ, hfi, hfj, hTi, hTj, hT', hT',
    wilson_converse (fun (x : ℝ) => -2 * x) (fun _ => -2) (fun (x : ℝ) => -x)
      (fun _ => -1) (fun (x : ℝ) => -x) (fun _ => -1) (fun (x : ℝ) => -x) (fun _ => -1)
      (fun (Y : ℝ) => -(Y / 2)) (fun _ => -1 / 2) 1 1 (1 / 4) 0 (1 / 2) 0 Set.univ
      isOpen_univ (by norm_num) (by norm_num) (by norm_num)
      (fun (x : ℝ) => by norm_num) hgi hgj hμ hfi hfj hTi hTj hT' hT'⟩

/-- NEGATIVE for `wilson_converse`, dropping the named efficiency
hypothesis `hfj` for household `j`. Household `i` is as in the witness.
Household `j` instead has marginal utility `-exp x`, derivative `-exp x`,
constant risk tolerance `1`, so cautiousness `0` against household `i`'s
`-1`. Every other hypothesis holds, `hfj` fails at `Y = 0`, and the
common-cautiousness conclusion fails. -/
theorem wilson_converse_NEGATIVE :
    IsOpen (Set.univ : Set ℝ) ∧ (1 : ℝ) ≠ 0 ∧ (1 / 4 : ℝ) ≠ 0 ∧
    (1 / 2 : ℝ) ≠ 0 ∧ (∀ (x : ℝ), (fun _ => (-2 : ℝ)) x ≠ 0) ∧
    (∀ (Y : ℝ) ∈ (Set.univ : Set ℝ),
      HasDerivAt (fun (x : ℝ) => -2 * x) ((fun _ => (-2 : ℝ)) (1 / 4 * Y + 0))
        (1 / 4 * Y + 0)) ∧
    (∀ (Y : ℝ) ∈ (Set.univ : Set ℝ),
      HasDerivAt (fun (x : ℝ) => -Real.exp x)
        ((fun (x : ℝ) => -Real.exp x) (1 / 2 * Y + 0)) (1 / 2 * Y + 0)) ∧
    (∀ (Y : ℝ) ∈ (Set.univ : Set ℝ),
      HasDerivAt (fun (Y : ℝ) => -(Y / 2)) ((fun _ => (-1 / 2 : ℝ)) Y) Y) ∧
    (∀ (Y : ℝ) ∈ (Set.univ : Set ℝ), (1 : ℝ) * (fun (x : ℝ) => -2 * x) (1 / 4 * Y + 0)
      = (fun (Y : ℝ) => -(Y / 2)) Y) ∧
    ¬ (∀ (Y : ℝ) ∈ (Set.univ : Set ℝ),
      (1 : ℝ) * (fun (x : ℝ) => -Real.exp x) (1 / 2 * Y + 0)
        = (fun (Y : ℝ) => -(Y / 2)) Y) ∧
    (∀ (x : ℝ), (fun (x : ℝ) => -x) x * (fun _ => (-2 : ℝ)) x = -(fun (x : ℝ) => -2 * x) x) ∧
    (∀ (x : ℝ), (fun _ => (1 : ℝ)) x * (fun (x : ℝ) => -Real.exp x) x
      = -(fun (x : ℝ) => -Real.exp x) x) ∧
    (∀ (x : ℝ), HasDerivAt (fun (x : ℝ) => -x) ((fun _ => (-1 : ℝ)) x) x) ∧
    (∀ (x : ℝ), HasDerivAt (fun _ => (1 : ℝ)) ((fun _ => (0 : ℝ)) x) x) ∧
    ¬ ∀ (Y : ℝ) ∈ (Set.univ : Set ℝ),
      (fun _ => (-1 : ℝ)) (1 / 4 * Y + 0)
        = (fun _ => (0 : ℝ)) (1 / 2 * Y + 0) := by
  have hgi : ∀ (Y : ℝ) ∈ (Set.univ : Set ℝ),
      HasDerivAt (fun (x : ℝ) => -2 * x) ((fun _ => (-2 : ℝ)) (1 / 4 * Y + 0))
        (1 / 4 * Y + 0) := by
    intro Y _
    simpa using (hasDerivAt_id' (1 / 4 * Y + 0)).const_mul (-2 : ℝ)
  have hgj : ∀ (Y : ℝ) ∈ (Set.univ : Set ℝ),
      HasDerivAt (fun (x : ℝ) => -Real.exp x)
        ((fun (x : ℝ) => -Real.exp x) (1 / 2 * Y + 0)) (1 / 2 * Y + 0) := by
    intro Y _
    simpa using (Real.hasDerivAt_exp (1 / 2 * Y + 0)).neg
  have hμ : ∀ (Y : ℝ) ∈ (Set.univ : Set ℝ),
      HasDerivAt (fun (Y : ℝ) => -(Y / 2)) ((fun _ => (-1 / 2 : ℝ)) Y) Y := by
    intro Y _
    simpa using (hasDerivAt_neg' Y).div_const (2 : ℝ)
  have hfi : ∀ (Y : ℝ) ∈ (Set.univ : Set ℝ),
      (1 : ℝ) * (fun (x : ℝ) => -2 * x) (1 / 4 * Y + 0) = (fun (Y : ℝ) => -(Y / 2)) Y := by
    intro Y _
    ring
  have hTi : ∀ (x : ℝ), (fun (x : ℝ) => -x) x * (fun _ => (-2 : ℝ)) x
      = -(fun (x : ℝ) => -2 * x) x := fun (x : ℝ) => by ring
  have hTj : ∀ (x : ℝ), (fun _ => (1 : ℝ)) x * (fun (x : ℝ) => -Real.exp x) x
      = -(fun (x : ℝ) => -Real.exp x) x := fun (x : ℝ) => by ring
  have hTi' : ∀ (x : ℝ), HasDerivAt (fun (x : ℝ) => -x) ((fun _ => (-1 : ℝ)) x) x := by
    intro x
    exact hasDerivAt_neg' x
  have hTj' : ∀ (x : ℝ), HasDerivAt (fun _ => (1 : ℝ)) ((fun _ => (0 : ℝ)) x) x :=
    fun (x : ℝ) => hasDerivAt_const x 1
  refine ⟨isOpen_univ, by norm_num, by norm_num, by norm_num,
    fun (x : ℝ) => by norm_num, hgi, hgj, hμ, hfi, ?_, hTi, hTj, hTi', hTj', ?_⟩
  · intro h
    have := h 0 (Set.mem_univ 0)
    simp at this
  · intro h
    have := h 0 (Set.mem_univ 0)
    norm_num at this

end WilsonConverse

end

#print axioms WilsonConverse.foc_deriv
#print axioms WilsonConverse.tolerance_share
#print axioms WilsonConverse.wilson_converse
#print axioms WilsonConverse.wilson_hara
#print axioms WilsonConverse.wilson_converse_witness
#print axioms WilsonConverse.wilson_converse_NEGATIVE
