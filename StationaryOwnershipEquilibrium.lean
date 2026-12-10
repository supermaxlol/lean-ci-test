/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import Mathlib
import SelfReproduction

/-!
# The stationary ownership equilibrium is the reproduction path (Stage 878)

Stage 876 built a reproduction path (one stock that reproduces itself forever) and ownership
prices with a residual return `π`, but no household chose anything. This module puts households
into that economy over an infinite horizon and shows that the reproduction path is an
equilibrium.

**The economy.** Goods `G`, one process per good, a non-negative input-output matrix `A` and
labour coefficients `l j > 0`. Households `i` supply labour `L i > 0`, own the shares `θ₀ i` of
the capital advanced, and consume a fixed basket `cb` with utility `∑ β ^ t log z_t`, where `z_t`
is the number of baskets at date `t`. The only asset is ownership of the advance: one unit of
value advanced at date `t` returns `1 + π` at date `t + 1` as a residual after workers are paid.
There is no loan, bond or forward contract.

**Proved (`stationary_ownership_equilibrium`).** If `A` is productive, `(1 + π) A` is productive
by rows and `β (1 + π) = 1`, there are prices `p`, a stock `x`, a scale `Z > 0` and consumption
levels `zs i > 0` such that
* prices satisfy `p j = (1 + π) (p A) j + w l j` (owners get `1 + π` times their advance);
* the stock satisfies `x = A x + Z cb`, so it is the reproduction path of Stage 876;
* labour, goods and ownership clear at every date;
* each household's stationary plan meets its budget with equality, and it beats every feasible
  debt-free path: the discounted log gain of any other path up to date `N` is at most
  `β ^ N / (P zs) (θ₀ K - a_N)`, and any limit of these gains is `≤ 0`.

**Failure side (`no_stationary_equilibrium`).** If some row vector `q` has `q A ≥ q` and
`q · cb > 0`, no stock reproduces any positive multiple of the basket, so no stationary
equilibrium with positive consumption exists.

**Not claimed.** Tastes over goods are fixed proportions (one basket); labour supply is fixed;
the return `π` is tied to patience by `β (1 + π) = 1`. Convergence of the finite-horizon
equilibrium of Stage 874 to this state is not proved.
-/

noncomputable section
open scoped BigOperators
open Filter Topology

namespace StationaryOwnershipEquilibrium

open SelfReproduction

section Algebra

variable {G : Type*} [Fintype G]

/-- Value of inputs: `p · (A x) = (p A) · x`. -/
theorem sum_mulVec_swap (A : G → G → ℝ) (p x : G → ℝ) :
    ∑ g, p g * mulVec A x g = ∑ j, vecMul p A j * x j := by
  unfold mulVec vecMul
  simp only [Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun g _ => by ring

/-- **Income identity.** At ownership prices, the value of consumption equals the owners'
residual `π K` plus wages, where `K = (p A) · x` is the capital advanced. -/
theorem value_identity {A : G → G → ℝ} {π w : ℝ} {l p x c : G → ℝ}
    (hp : ∀ j, p j = (1 + π) * vecMul p A j + w * l j)
    (hx : ∀ g, x g = mulVec A x g + c g) :
    ∑ g, p g * c g = π * ∑ j, vecMul p A j * x j + w * ∑ j, l j * x j := by
  have h1 : ∑ g, p g * x g = ∑ g, p g * mulVec A x g + ∑ g, p g * c g := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun g _ => by rw [hx g]; ring
  have h2 : ∑ j, p j * x j =
      (1 + π) * ∑ j, vecMul p A j * x j + w * ∑ j, l j * x j := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => by rw [hp j]; ring
  rw [sum_mulVec_swap] at h1
  linarith

end Algebra

/-- **Stationary plans are optimal.** A household with labour income `y`, initial ownership `a₀`
and log utility discounted by `β` faces gross return `R` with `β R = 1`. Its stationary plan
consumes `zs` with `P zs = y + (R - 1) a₀` and keeps `a₀`. Every other path with `z_t > 0`,
`a_t ≥ 0` meeting the date budgets has discounted log gain at most `β ^ N / (P zs) (a₀ - a_N)` up
to date `N`, and every limit of these gains is `≤ 0`. -/
theorem stationary_dominance {β R P y a₀ zs : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1)
    (hβR : β * R = 1) (hP : 0 < P) (hzs : 0 < zs) (hbud : P * zs = y + (R - 1) * a₀)
    (ha₀ : 0 ≤ a₀) (z a : ℕ → ℝ) (hz : ∀ t, 0 < z t) (ha : ∀ t, 0 ≤ a t)
    (h0 : P * z 0 + a 0 ≤ y + R * a₀)
    (hs : ∀ t, P * z (t + 1) + a (t + 1) ≤ y + R * a t) :
    (∀ N : ℕ, ∑ t ∈ Finset.range (N + 1), β ^ t * (Real.log (z t) - Real.log zs) ≤
        β ^ N / (P * zs) * (a₀ - a N)) ∧
    (∀ Lim : ℝ, Tendsto (fun N : ℕ => ∑ t ∈ Finset.range (N + 1),
        β ^ t * (Real.log (z t) - Real.log zs)) atTop (𝓝 Lim) → Lim ≤ 0) := by
  have hPz : 0 < P * zs := mul_pos hP hzs
  have hlog : ∀ t, Real.log (z t) - Real.log zs ≤ (z t - zs) / zs := by
    intro t
    have h := Real.log_le_sub_one_of_pos (div_pos (hz t) hzs)
    rw [Real.log_div (hz t).ne' hzs.ne'] at h
    have he : z t / zs - 1 = (z t - zs) / zs := by
      rw [sub_div, div_self hzs.ne']
    linarith
  have hS : ∀ N : ℕ, ∑ t ∈ Finset.range (N + 1), β ^ t * (P * (z t - zs)) ≤
      β ^ N * (a₀ - a N) := by
    intro N
    induction N with
    | zero =>
      simp only [zero_add, Finset.sum_range_one, pow_zero, one_mul]
      nlinarith [h0, hbud]
    | succ n ih =>
      rw [Finset.sum_range_succ]
      have hstep : P * (z (n + 1) - zs) ≤ R * (a n - a₀) - (a (n + 1) - a₀) := by
        nlinarith [hs n, hbud]
      have hb : 0 < β ^ (n + 1) := pow_pos hβ0 _
      have hpow : β ^ (n + 1) * R = β ^ n := by rw [pow_succ, mul_assoc, hβR, mul_one]
      calc _ ≤ β ^ n * (a₀ - a n) +
            β ^ (n + 1) * (R * (a n - a₀) - (a (n + 1) - a₀)) :=
            add_le_add ih (mul_le_mul_of_nonneg_left hstep hb.le)
        _ = β ^ (n + 1) * (a₀ - a (n + 1)) := by linear_combination (a n - a₀) * hpow
  have hmain : ∀ N : ℕ, ∑ t ∈ Finset.range (N + 1), β ^ t * (Real.log (z t) - Real.log zs) ≤
      β ^ N / (P * zs) * (a₀ - a N) := by
    intro N
    calc ∑ t ∈ Finset.range (N + 1), β ^ t * (Real.log (z t) - Real.log zs)
        ≤ ∑ t ∈ Finset.range (N + 1), β ^ t * (P * (z t - zs)) / (P * zs) := by
          refine Finset.sum_le_sum fun t _ => ?_
          have hb : 0 ≤ β ^ t := (pow_pos hβ0 t).le
          rw [mul_div_assoc, mul_div_mul_left _ _ hP.ne']
          exact mul_le_mul_of_nonneg_left (hlog t) hb
      _ = (∑ t ∈ Finset.range (N + 1), β ^ t * (P * (z t - zs))) / (P * zs) := by
          rw [Finset.sum_div]
      _ ≤ β ^ N * (a₀ - a N) / (P * zs) := div_le_div_of_nonneg_right (hS N) hPz.le
      _ = β ^ N / (P * zs) * (a₀ - a N) := by ring
  refine ⟨hmain, fun Lim hLim => ?_⟩
  have hb : Tendsto (fun N : ℕ => β ^ N / (P * zs) * a₀) atTop (𝓝 0) := by
    have := ((tendsto_pow_atTop_nhds_zero_of_lt_one hβ0.le hβ1).div_const (P * zs)).mul_const a₀
    simpa using this
  refine le_of_tendsto_of_tendsto' hLim hb fun N => (hmain N).trans ?_
  have h1 : 0 ≤ β ^ N / (P * zs) := div_nonneg (pow_pos hβ0 N).le hPz.le
  exact mul_le_mul_of_nonneg_left (by linarith [ha N]) h1

variable {G I : Type*} [Fintype G] [Fintype I] [Nonempty I]

/-- **The stationary ownership equilibrium is the reproduction path.** With a productive
technology, ownership prices at return `π` and patience `β (1 + π) = 1`, there are prices `p`,
a stock `x`, a scale `Z` and consumption levels `zs` such that the stock is the Stage 876
reproduction path for consumption `Z cb`, labour, goods and ownership clear at every date, and
every household's stationary plan beats every feasible debt-free path. `K` is the value of the
capital advanced and `P` the price of the basket. -/
theorem stationary_ownership_equilibrium
    {A : G → G → ℝ} (hA : ∀ g j, 0 ≤ A g j) (hP : Productive A)
    {β π : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (hβπ : β * (1 + π) = 1)
    (hPπ : Productive (fun j g => (1 + π) * A g j))
    {w : ℝ} (hw : 0 < w) {l : G → ℝ} (hl : ∀ j, 0 < l j)
    {cb : G → ℝ} (hcb : ∀ g, 0 ≤ cb g) (hcb1 : 0 < ∑ g, cb g)
    {L θ₀ : I → ℝ} (hL : ∀ i, 0 < L i) (hθ : ∀ i, 0 ≤ θ₀ i) (hθ1 : ∑ i, θ₀ i = 1) :
    ∃ (p x : G → ℝ) (Z K P : ℝ) (zs : I → ℝ),
      K = ∑ j, vecMul p A j * x j ∧ P = ∑ g, p g * cb g ∧
      -- ownership prices with residual return `π`
      (∀ j, 0 ≤ p j) ∧ (∀ j, p j = (1 + π) * vecMul p A j + w * l j) ∧
      0 < P ∧ 0 ≤ K ∧ 0 < π ∧
      -- the stock is the reproduction path
      (∀ g, 0 ≤ x g) ∧ (∀ g, x g = mulVec A x g + Z * cb g) ∧ 0 < Z ∧
      -- labour, goods and ownership clear at every date
      (∑ j, l j * x j = ∑ i, L i) ∧ (∀ g, ∑ i, zs i * cb g = Z * cb g) ∧
      (∑ i, θ₀ i * K = K) ∧
      -- stationary plans meet the budget with equality
      (∀ i, 0 < zs i ∧ P * zs i + θ₀ i * K = w * L i + (1 + π) * (θ₀ i * K)) ∧
      -- and beat every feasible debt-free path
      (∀ i (z a : ℕ → ℝ), (∀ t, 0 < z t) → (∀ t, 0 ≤ a t) →
        P * z 0 + a 0 ≤ w * L i + (1 + π) * (θ₀ i * K) →
        (∀ t, P * z (t + 1) + a (t + 1) ≤ w * L i + (1 + π) * a t) →
        (∀ N : ℕ, ∑ t ∈ Finset.range (N + 1), β ^ t * (Real.log (z t) - Real.log (zs i)) ≤
          β ^ N / (P * zs i) * (θ₀ i * K - a N)) ∧
        (∀ Lim : ℝ, Tendsto (fun N : ℕ => ∑ t ∈ Finset.range (N + 1),
          β ^ t * (Real.log (z t) - Real.log (zs i))) atTop (𝓝 Lim) → Lim ≤ 0)) := by
  classical
  have hπ : 0 < π := by
    by_contra h
    push Not at h
    nlinarith
  obtain ⟨p, hp0, hp⟩ := ownership_prices hA hπ.le hPπ hw.le (fun j => (hl j).le)
  obtain ⟨xb, hxb0, hxb⟩ := leontief_solution hA hP hcb
  have hpA : ∀ j, 0 ≤ vecMul p A j := fun j =>
    Finset.sum_nonneg fun g _ => mul_nonneg (hp0 g) (hA g j)
  have hppos : ∀ j, 0 < p j := fun j => by
    have h1 := mul_nonneg (by linarith : (0 : ℝ) ≤ 1 + π) (hpA j)
    have h2 := mul_pos hw (hl j)
    linarith [hp j]
  obtain ⟨g0, hg0⟩ : ∃ g, 0 < cb g := by
    by_contra h
    push Not at h
    have : ∑ g, cb g ≤ 0 := Finset.sum_nonpos fun g _ => h g
    linarith
  have hAxb : ∀ g, 0 ≤ mulVec A xb g := fun g =>
    Finset.sum_nonneg fun j _ => mul_nonneg (hA g j) (hxb0 j)
  have hxg0 : 0 < xb g0 := by linarith [hxb g0, hAxb g0]
  have hlx : 0 < ∑ j, l j * xb j :=
    lt_of_lt_of_le (mul_pos (hl g0) hxg0)
      (Finset.single_le_sum (f := fun j => l j * xb j)
        (fun j _ => mul_nonneg (hl j).le (hxb0 j)) (Finset.mem_univ g0))
  have hLs : 0 < ∑ i, L i := Finset.sum_pos (fun i _ => hL i) Finset.univ_nonempty
  obtain ⟨Z, hZ⟩ : ∃ Z : ℝ, Z = (∑ i, L i) / (∑ j, l j * xb j) := ⟨_, rfl⟩
  have hZpos : 0 < Z := by rw [hZ]; exact div_pos hLs hlx
  obtain ⟨x, hxd⟩ : ∃ x : G → ℝ, x = fun g => Z * xb g := ⟨_, rfl⟩
  have hxg : ∀ g, x g = Z * xb g := fun g => by rw [hxd]
  have hx0 : ∀ g, 0 ≤ x g := fun g => by rw [hxg g]; exact mul_nonneg hZpos.le (hxb0 g)
  have hx : ∀ g, x g = mulVec A x g + Z * cb g := fun g => by
    rw [hxg g, hxd, mulVec_smul, hxb g]; ring
  have hlab : ∑ j, l j * x j = ∑ i, L i := by
    have h1 : ∑ j, l j * x j = Z * ∑ j, l j * xb j := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by rw [hxg j]; ring
    rw [h1, hZ, div_mul_cancel₀ _ hlx.ne']
  obtain ⟨K, hK⟩ : ∃ K : ℝ, K = ∑ j, vecMul p A j * x j := ⟨_, rfl⟩
  obtain ⟨P, hPd⟩ : ∃ P : ℝ, P = ∑ g, p g * cb g := ⟨_, rfl⟩
  have hK0 : 0 ≤ K := by
    rw [hK]; exact Finset.sum_nonneg fun j _ => mul_nonneg (hpA j) (hx0 j)
  have hPpos : 0 < P := by
    rw [hPd]
    exact lt_of_lt_of_le (mul_pos (hppos g0) hg0)
      (Finset.single_le_sum (f := fun g => p g * cb g)
        (fun g _ => mul_nonneg (hp0 g) (hcb g)) (Finset.mem_univ g0))
  have hval : ∑ g, p g * (Z * cb g) =
      π * ∑ j, vecMul p A j * x j + w * ∑ j, l j * x j :=
    value_identity (c := fun g => Z * cb g) hp hx
  have hZP : Z * P = π * K + w * ∑ i, L i := by
    rw [hPd, hK, ← hlab, ← hval, Finset.mul_sum]
    exact Finset.sum_congr rfl fun g _ => by ring
  obtain ⟨zs, hzs⟩ : ∃ zs : I → ℝ, ∀ i, zs i = (w * L i + π * (θ₀ i * K)) / P :=
    ⟨_, fun _ => rfl⟩
  have hzsP : ∀ i, P * zs i = w * L i + π * (θ₀ i * K) := fun i => by
    have hPne : P ≠ 0 := hPpos.ne'
    rw [hzs i]
    field_simp
  have hsum : (∑ i, zs i) * P = Z * P := by
    rw [Finset.sum_mul, hZP]
    have h1 : ∀ i, zs i * P = w * L i + π * K * θ₀ i := fun i => by
      rw [mul_comm (zs i) P, hzsP i]; ring
    rw [Finset.sum_congr rfl fun i _ => h1 i, Finset.sum_add_distrib, ← Finset.mul_sum,
      ← Finset.mul_sum, hθ1]
    ring
  have hsumZ : ∑ i, zs i = Z := mul_right_cancel₀ hPpos.ne' hsum
  refine ⟨p, x, Z, K, P, zs, hK, hPd, hp0, hp, hPpos, hK0, hπ, hx0, hx, hZpos, hlab,
    fun g => by rw [← Finset.sum_mul, hsumZ], by rw [← Finset.sum_mul, hθ1, one_mul],
    fun i => ⟨?_, by rw [hzsP i]; ring⟩, ?_⟩
  · have h1 : 0 ≤ π * (θ₀ i * K) := mul_nonneg hπ.le (mul_nonneg (hθ i) hK0)
    rw [hzs i]
    exact div_pos (by linarith [mul_pos hw (hL i)]) hPpos
  · intro i z a hz ha h0 hs
    have hzi : 0 < zs i := by
      have h1 : 0 ≤ π * (θ₀ i * K) := mul_nonneg hπ.le (mul_nonneg (hθ i) hK0)
      rw [hzs i]
      exact div_pos (by linarith [mul_pos hw (hL i)]) hPpos
    exact stationary_dominance hβ0 hβ1 hβπ hPpos hzi (by rw [hzsP i]; ring)
      (mul_nonneg (hθ i) hK0) z a hz ha h0 hs

/-- **Failure side.** If some row vector `q` has `q A ≥ q` and `q · cb > 0`, no non-negative
stock reproduces any positive multiple of the basket, so there is no stationary equilibrium
with positive consumption. -/
theorem no_stationary_equilibrium {A : G → G → ℝ} {q cb : G → ℝ}
    (hqA : ∀ j, q j ≤ vecMul q A j) (hqc : 0 < ∑ g, q g * cb g) {Z : ℝ} (hZ : 0 < Z) :
    ¬ ∃ x : G → ℝ, (∀ g, 0 ≤ x g) ∧ ∀ g, x g = mulVec A x g + Z * cb g := by
  have h : 0 < ∑ g, q g * (Z * cb g) := by
    have : ∑ g, q g * (Z * cb g) = Z * ∑ g, q g * cb g := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun g _ => by ring
    rw [this]; exact mul_pos hZ hqc
  exact no_reproduction (c := fun g => Z * cb g) hqA h

end StationaryOwnershipEquilibrium

#print axioms StationaryOwnershipEquilibrium.value_identity
#print axioms StationaryOwnershipEquilibrium.stationary_dominance
#print axioms StationaryOwnershipEquilibrium.stationary_ownership_equilibrium
#print axioms StationaryOwnershipEquilibrium.no_stationary_equilibrium
