import PrimaryCRRAFormation

/-! Stage 420: correlated losses and the limits of pooling.

A protection pool has `n ≥ 1` members. Each member's loss has variance `σ² ≥ 0`, and any two
members' losses have correlation `ρ ∈ [0, 1]` (equicorrelation). The variance of the pool's
total claims is the sum of all entries of the covariance matrix. Each member's share of the
pool's risk is that variance divided by `n²`.

Proved:

(i) `cov_diag`, `cov_off`: the covariance matrix used has `σ²` on the diagonal and `ρ σ²` off it;
(ii) `var_total`: the variance of total claims is `n σ² (1 + (n − 1) ρ)`;
(iii) `share_eq`: each member's share of variance is `σ² (1 + (n − 1) ρ) / n`;
(iv) `independent`: with `ρ = 0` the share is `σ² / n` and vanishes as the pool grows;
(v) `floor`: with correlation `ρ`, the share is at least `ρ σ²` for **every** pool size.
     Correlated losses cannot be diversified away by adding members;
(vi) `perfect`: with `ρ = 1` the share is `σ²` for every pool size, so pooling removes nothing;
(vii) `share_antitone`: for `ρ ≤ 1` the share does not rise as the pool grows.

This concerns variance only; it does not compute ruin probabilities. Correlated losses need
reserves, reinsurance or capital beyond pooling; nothing here says such risk can be eliminated.
Not proved: other correlation structures, tail dependence, the pool's actual loss data. -/
noncomputable section
open scoped BigOperators

namespace CorrelatedPool

/-- Equicorrelated covariance: `ρσ²` everywhere plus `(1 − ρ)σ²` on the diagonal. -/
def cov {n : ℕ} (σ2 ρ : ℝ) (i j : Fin n) : ℝ := ρ * σ2 + if i = j then (1 - ρ) * σ2 else 0

theorem cov_diag {n : ℕ} (σ2 ρ : ℝ) (i : Fin n) : cov σ2 ρ i i = σ2 := by
  simp [cov]; ring

theorem cov_off {n : ℕ} (σ2 ρ : ℝ) {i j : Fin n} (h : i ≠ j) : cov σ2 ρ i j = ρ * σ2 := by
  simp [cov, h]

/-- Variance of total claims. -/
def varTotal (n : ℕ) (σ2 ρ : ℝ) : ℝ := ∑ i : Fin n, ∑ j : Fin n, cov σ2 ρ i j

theorem var_total (n : ℕ) (σ2 ρ : ℝ) :
    varTotal n σ2 ρ = n * σ2 * (1 + (n - 1) * ρ) := by
  unfold varTotal cov
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  ring

/-- Each member's share of the pool's variance. -/
def share (n : ℕ) (σ2 ρ : ℝ) : ℝ := varTotal n σ2 ρ / (n : ℝ) ^ 2

theorem share_eq {n : ℕ} (hn : 0 < n) (σ2 ρ : ℝ) :
    share n σ2 ρ = σ2 * (1 + (n - 1) * ρ) / n := by
  have : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  unfold share; rw [var_total]; field_simp

theorem independent {n : ℕ} (hn : 0 < n) (σ2 : ℝ) : share n σ2 0 = σ2 / n := by
  rw [share_eq hn]; ring

theorem floor {n : ℕ} (hn : 0 < n) {σ2 ρ : ℝ} (hσ : 0 ≤ σ2) (hρ1 : ρ ≤ 1) :
    ρ * σ2 ≤ share n σ2 ρ := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  rw [share_eq hn, le_div_iff₀ hn']
  nlinarith [mul_nonneg hσ (sub_nonneg.2 hρ1)]

theorem perfect {n : ℕ} (hn : 0 < n) (σ2 : ℝ) : share n σ2 1 = σ2 := by
  have : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  rw [share_eq hn]; field_simp; ring

theorem share_antitone {n m : ℕ} (hn : 0 < n) (hnm : n ≤ m) {σ2 ρ : ℝ} (hσ : 0 ≤ σ2)
    (hρ1 : ρ ≤ 1) : share m σ2 ρ ≤ share n σ2 ρ := by
  have hm : 0 < m := lt_of_lt_of_le hn hnm
  rw [share_eq hn, share_eq hm]
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hnm' : (n : ℝ) ≤ m := by exact_mod_cast hnm
  -- share = ρσ² + (1 − ρ)σ² / n
  have e : ∀ k : ℝ, 0 < k → σ2 * (1 + (k - 1) * ρ) / k = ρ * σ2 + (1 - ρ) * σ2 / k := by
    intro k hk; field_simp; ring
  rw [e _ hn', e _ hm']
  have := div_le_div_of_nonneg_left (mul_nonneg (sub_nonneg.2 hρ1) hσ) hn' hnm'
  linarith

/-- Example: σ² = 1, ρ = 1/4. A pool of 1 has share 1, a pool of 100 has share 1/4 + 3/400,
and no pool goes below 1/4. -/
theorem example_100 : share 100 1 (1 / 4) = 103 / 400 := by
  rw [share_eq (by norm_num)]; norm_num


/-- Non-vacuity witness for `floor` and `share_antitone`: `100`
members, variance `σ2 = 1`, correlation `ρ = 1 / 4`. Per-member
variance share is `103 / 400`, above the correlation floor `1 / 4`,
below the `10`-member share, and the boundary cases are
`share 100 1 0 = 1 / 100` (independence) and `share 100 1 1 = 1`
(perfect correlation). -/
theorem witness_share_antitone :
    share 100 1 (1 / 4) = 103 / 400 ∧
    (1 / 4 : ℝ) * 1 ≤ share 100 1 (1 / 4) ∧
    share 100 1 (1 / 4) ≤ share 10 1 (1 / 4) ∧
    share 100 1 0 = 1 / 100 ∧
    share 100 1 1 = 1 := by
  refine ⟨example_100, floor (by norm_num) (by norm_num) (by norm_num),
    share_antitone (by norm_num) (by norm_num) (by norm_num) (by norm_num),
    ?_, perfect (by norm_num) 1⟩
  have h := independent (n := 100) (by norm_num) (1 : ℝ)
  norm_num at h
  exact h

/-- NEGATIVE for `floor`, dropping the named hypothesis `hρ1 : ρ ≤ 1`.
Same `100` members and `σ2 = 1` with correlation `ρ = 2`: the share is
`(1 + 99 * 2) / 100 = 199 / 100 < 2 = ρ * σ2`, so the correlation
floor fails outside the correlation range. -/
theorem floor_NEGATIVE :
    ¬ ((2 : ℝ) ≤ 1) ∧
    ¬ (2 : ℝ) * 1 ≤ share 100 1 2 := by
  have h := share_eq (n := 100) (by norm_num) (1 : ℝ) (2 : ℝ)
  refine ⟨by norm_num, ?_⟩
  rw [h]
  norm_num
end CorrelatedPool

#print axioms CorrelatedPool.cov_diag
#print axioms CorrelatedPool.cov_off
#print axioms CorrelatedPool.var_total
#print axioms CorrelatedPool.share_eq
#print axioms CorrelatedPool.independent
#print axioms CorrelatedPool.floor
#print axioms CorrelatedPool.perfect
#print axioms CorrelatedPool.share_antitone
#print axioms CorrelatedPool.example_100
#print axioms CorrelatedPool.witness_share_antitone
#print axioms CorrelatedPool.floor_NEGATIVE
