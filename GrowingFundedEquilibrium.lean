/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import Mathlib
import SelfReproduction
import BalancedGrowth
import StationaryOwnershipEquilibrium

/-!
# A growing ownership equilibrium with a fund that owns enterprises (Stage 880)

Stage 878 proved that the stationary reproduction path is an equilibrium. Stage 879 proved that a
productive technology can grow. This module joins them and adds a fund that keeps a reserve
across dates and owns part of the enterprises.

**The economy.** Goods `G`, a non-negative input-output matrix `A`, labour coefficients
`l j > 0`. Output at date `t + 1` needs the inputs `A x_{t+1}` advanced at date `t`. Household `i`
supplies labour `L i (1 + γ) ^ t`, so labour grows at rate `γ ≥ 0`. Households consume a fixed
basket `cb` with utility `∑ β ^ t log z_t`. The only asset is ownership of the capital advanced:
one unit advanced at date `t` returns `1 + π` at date `t + 1`, as a residual after wages.

**The fund.** A fund owns the share `φ` of the capital advanced at every date. That stake is a
reserve carried from date to date: at each date the fund receives `1 + π` on its stake, keeps
enough to hold the share `φ` of the larger advance, and pays the rest out to households by
evidence shares `σ i`. Households own the remaining `1 - φ` in the shares `θ i`. There is no loan,
bond or forward contract.

**Proved.**
* `growth_dominance`: with `β R = 1 + γ`, a household whose plan grows at rate `γ` and meets its
  budget with equality beats every feasible debt-free path.
* `growing_funded_equilibrium`: if `(1 + γ) A` is productive, `(1 + π) A` is productive by rows and
  `β (1 + π) = 1 + γ`, there is an equilibrium that grows at rate `γ` forever. The stock follows a
  balanced path; labour, goods and ownership clear at every date; the fund's reserve balances at
  every date; and every household's growing plan beats every feasible debt-free path.
  `φ = 0` gives an economy without a fund; `γ = 0` gives Stage 878.
* `growth_productive`: every productive `A` makes `(1 + γ) A` productive for some `γ > 0`, so the
  growth hypothesis can always be met with a positive rate.

**Not claimed.** The growth rate of labour is given, not chosen; tastes are one basket; `π` is tied
to patience and growth by `β (1 + π) = 1 + γ`. Convergence of the finite-horizon equilibrium of
Stage 874 to this path is not proved.
-/

noncomputable section
open scoped BigOperators
open Filter Topology

namespace GrowingFundedEquilibrium

open SelfReproduction StationaryOwnershipEquilibrium

/-- Scaling the matrix scales the input vector. -/
theorem mulVec_scale {G : Type*} [Fintype G] (A : G → G → ℝ) (s : ℝ) (v : G → ℝ) (g : G) :
    mulVec (fun g j => s * A g j) v g = s * mulVec A v g := by
  unfold mulVec; rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by ring

/-- **Growing plans are optimal.** A household with income `y (1 + γ) ^ t` at date `t`, log
utility discounted by `β`, and gross return `R` with `β R = g = 1 + γ`. Its plan consumes
`zs g ^ t` and holds `h g ^ (t + 1)`, where `P zs + h g = y + R h`. Every other path with
`z_t > 0`, `a_t ≥ 0` meeting the date budgets has discounted log gain at most
`(β ^ N h g - (β / g) ^ N a_N) / (P zs)` up to date `N`, and every limit of these gains is `≤ 0`. -/
theorem growth_dominance {β g R P y h zs : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (hg : 0 < g)
    (hβR : β * R = g) (hP : 0 < P) (hzs : 0 < zs)
    (hbud : P * zs + h * g = y + R * h)
    (z a : ℕ → ℝ) (hz : ∀ t, 0 < z t) (ha : ∀ t, 0 ≤ a t)
    (h0 : P * z 0 + a 0 ≤ y + R * h)
    (hs : ∀ t, P * z (t + 1) + a (t + 1) ≤ y * g ^ (t + 1) + R * a t) :
    (∀ N : ℕ, ∑ t ∈ Finset.range (N + 1), β ^ t * (Real.log (z t) - Real.log (zs * g ^ t)) ≤
        (β ^ N * (h * g) - (β / g) ^ N * a N) / (P * zs)) ∧
    (∀ Lim : ℝ, Tendsto (fun N : ℕ => ∑ t ∈ Finset.range (N + 1),
        β ^ t * (Real.log (z t) - Real.log (zs * g ^ t))) atTop (𝓝 Lim) → Lim ≤ 0) := by
  have hPz : 0 < P * zs := mul_pos hP hzs
  have hg0 : g ≠ 0 := hg.ne'
  have hP0 : P ≠ 0 := hP.ne'
  have hzs0 : zs ≠ 0 := hzs.ne'
  have hq : β / g * R = 1 := by rw [div_mul_eq_mul_div, hβR, div_self hg0]
  have hq0 : 0 ≤ β / g := (div_pos hβ0 hg).le
  have hlog : ∀ t, Real.log (z t) - Real.log (zs * g ^ t) ≤
      (z t - zs * g ^ t) / (zs * g ^ t) := by
    intro t
    have hzt : 0 < zs * g ^ t := mul_pos hzs (pow_pos hg t)
    have h := Real.log_le_sub_one_of_pos (div_pos (hz t) hzt)
    rw [Real.log_div (hz t).ne' hzt.ne'] at h
    have he : z t / (zs * g ^ t) - 1 = (z t - zs * g ^ t) / (zs * g ^ t) := by
      rw [sub_div, div_self hzt.ne']
    linarith
  have hS : ∀ N : ℕ, ∑ t ∈ Finset.range (N + 1), (β / g) ^ t * (P * (z t - zs * g ^ t)) ≤
      (β / g) ^ N * (h * g ^ (N + 1) - a N) := by
    intro N
    induction N with
    | zero =>
      simp only [zero_add, Finset.sum_range_one, pow_zero, pow_one, one_mul, mul_one]
      nlinarith [h0, hbud]
    | succ n ih =>
      rw [Finset.sum_range_succ]
      have e : (P * zs + h * g) * g ^ (n + 1) = (y + R * h) * g ^ (n + 1) := by rw [hbud]
      have hstep : P * (z (n + 1) - zs * g ^ (n + 1)) ≤
          R * (a n - h * g ^ (n + 1)) - (a (n + 1) - h * g ^ (n + 1 + 1)) := by
        have e2 : g ^ (n + 1 + 1) = g ^ (n + 1) * g := pow_succ g (n + 1)
        rw [e2]
        nlinarith [hs n, e]
      have hb : 0 ≤ (β / g) ^ (n + 1) := pow_nonneg hq0 _
      have hpow : (β / g) ^ (n + 1) * R = (β / g) ^ n := by
        rw [pow_succ, mul_assoc, hq, mul_one]
      calc _ ≤ (β / g) ^ n * (h * g ^ (n + 1) - a n) +
            (β / g) ^ (n + 1) *
              (R * (a n - h * g ^ (n + 1)) - (a (n + 1) - h * g ^ (n + 1 + 1))) :=
            add_le_add ih (mul_le_mul_of_nonneg_left hstep hb)
        _ = (β / g) ^ (n + 1) * (h * g ^ (n + 1 + 1) - a (n + 1)) := by
            linear_combination (a n - h * g ^ (n + 1)) * hpow
  have hmain : ∀ N : ℕ, ∑ t ∈ Finset.range (N + 1),
      β ^ t * (Real.log (z t) - Real.log (zs * g ^ t)) ≤
      (β ^ N * (h * g) - (β / g) ^ N * a N) / (P * zs) := by
    intro N
    have e : (β / g) ^ N * g ^ (N + 1) = β ^ N * g := by
      rw [div_pow, pow_succ, ← mul_assoc, div_mul_cancel₀ _ (pow_ne_zero N hg0)]
    calc ∑ t ∈ Finset.range (N + 1), β ^ t * (Real.log (z t) - Real.log (zs * g ^ t))
        ≤ ∑ t ∈ Finset.range (N + 1), (β / g) ^ t * (P * (z t - zs * g ^ t)) / (P * zs) := by
          refine Finset.sum_le_sum fun t _ => ?_
          have hgt : g ^ t ≠ 0 := pow_ne_zero t hg0
          have ew : (β / g) ^ t * (P * (z t - zs * g ^ t)) / (P * zs) =
              β ^ t * ((z t - zs * g ^ t) / (zs * g ^ t)) := by
            rw [div_pow]; field_simp
          rw [ew]
          exact mul_le_mul_of_nonneg_left (hlog t) (pow_pos hβ0 t).le
      _ = (∑ t ∈ Finset.range (N + 1), (β / g) ^ t * (P * (z t - zs * g ^ t))) / (P * zs) := by
          rw [Finset.sum_div]
      _ ≤ (β / g) ^ N * (h * g ^ (N + 1) - a N) / (P * zs) :=
          div_le_div_of_nonneg_right (hS N) hPz.le
      _ = (β ^ N * (h * g) - (β / g) ^ N * a N) / (P * zs) := by
          congr 1; linear_combination h * e
  refine ⟨hmain, fun Lim hLim => ?_⟩
  have hb : Tendsto (fun N : ℕ => β ^ N * (h * g) / (P * zs)) atTop (𝓝 0) := by
    have := ((tendsto_pow_atTop_nhds_zero_of_lt_one hβ0.le hβ1).mul_const (h * g)).div_const
      (P * zs)
    simpa using this
  refine le_of_tendsto_of_tendsto' hLim hb fun N => (hmain N).trans ?_
  have : 0 ≤ (β / g) ^ N * a N := mul_nonneg (pow_nonneg hq0 N) (ha N)
  exact div_le_div_of_nonneg_right (by linarith) hPz.le

/-- **A positive growth rate can always be chosen.** Every productive `A` makes `(1 + γ) A`
productive for some `γ > 0`. -/
theorem growth_productive {G : Type*} [Fintype G] [Nonempty G] {A : G → G → ℝ}
    (hA : ∀ g j, 0 ≤ A g j) (hP : Productive A) :
    ∃ γ : ℝ, 0 < γ ∧ Productive (fun g j => (1 + γ) * A g j) := by
  obtain ⟨γ, hγ, x, hx, h⟩ := BalancedGrowth.growth_rate_exists hA hP
  exact ⟨γ, hγ, x, hx, fun g => by rw [mulVec_scale]; exact h g⟩

variable {G I : Type*} [Fintype G] [Fintype I] [Nonempty I]

/-- **A growing ownership equilibrium with a fund.** If `(1 + γ) A` is productive, `(1 + π) A` is
productive by rows and `β (1 + π) = 1 + γ`, there are prices `p`, a stock `x`, a scale `Z`, the
value `K` of the inputs per unit of the path, the basket price `P`, the fund's payout `D` and
consumption levels `zs` such that the economy grows at rate `γ` forever:
* the stock `(1 + γ) ^ t x` covers next date's inputs and consumption `(1 + γ) ^ t Z cb`;
* labour, goods and ownership clear at every date;
* the fund holds the share `φ` of every date's advance, receives `1 + π` on it, pays out
  `D (1 + γ) ^ t` and reinvests the rest, so its reserve balances at every date;
* every household's growing plan meets its budget with equality and beats every feasible
  debt-free path. -/
theorem growing_funded_equilibrium
    {A : G → G → ℝ} (hA : ∀ g j, 0 ≤ A g j) {γ : ℝ} (hγ : 0 ≤ γ)
    (hP : Productive (fun g j => (1 + γ) * A g j))
    {β π : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (hβπ : β * (1 + π) = 1 + γ)
    (hPπ : Productive (fun j g => (1 + π) * A g j))
    {w : ℝ} (hw : 0 < w) {l : G → ℝ} (hl : ∀ j, 0 < l j)
    {cb : G → ℝ} (hcb : ∀ g, 0 ≤ cb g) (hcb1 : 0 < ∑ g, cb g)
    {L θ σ : I → ℝ} (hL : ∀ i, 0 < L i) (hθ : ∀ i, 0 ≤ θ i) (hθ1 : ∑ i, θ i = 1)
    (hσ : ∀ i, 0 ≤ σ i) (hσ1 : ∑ i, σ i = 1) {φ : ℝ} (hφ0 : 0 ≤ φ) (hφ1 : φ ≤ 1) :
    ∃ (p x : G → ℝ) (Z K P D : ℝ) (zs : I → ℝ),
      K = ∑ j, vecMul p A j * x j ∧ P = ∑ g, p g * cb g ∧ D = (π - γ) * (φ * K) ∧
      -- ownership prices with residual return `π`
      (∀ j, 0 ≤ p j) ∧ (∀ j, p j = (1 + π) * vecMul p A j + w * l j) ∧
      0 < P ∧ 0 ≤ K ∧ γ < π ∧ 0 ≤ D ∧
      -- the stock grows at rate `γ` and covers inputs and consumption at every date
      (∀ g, 0 ≤ x g) ∧ 0 < Z ∧
      (∀ (t : ℕ) g, mulVec A (fun j => (1 + γ) ^ (t + 1) * x j) g + (1 + γ) ^ t * (Z * cb g) =
        (1 + γ) ^ t * x g) ∧
      -- labour clears at every date
      (∀ t : ℕ, ∑ j, l j * ((1 + γ) ^ t * x j) = ∑ i, (1 + γ) ^ t * L i) ∧
      -- goods clear at every date
      (∀ (t : ℕ) g, ∑ i, zs i * (1 + γ) ^ t * cb g = (1 + γ) ^ t * (Z * cb g)) ∧
      -- the fund's stake and the households' stakes make up the whole advance
      φ * K + ∑ i, (1 - φ) * θ i * K = K ∧
      -- the fund's reserve balances at every date
      (∀ t : ℕ, (1 + π) * (φ * K * (1 + γ) ^ t) = D * (1 + γ) ^ t + φ * K * (1 + γ) ^ (t + 1)) ∧
      -- growing plans meet the budget with equality
      (∀ i, 0 < zs i ∧ P * zs i + (1 - φ) * θ i * K * (1 + γ) =
          w * L i + σ i * D + (1 + π) * ((1 - φ) * θ i * K)) ∧
      -- and beat every feasible debt-free path
      (∀ i (z a : ℕ → ℝ), (∀ t, 0 < z t) → (∀ t, 0 ≤ a t) →
        P * z 0 + a 0 ≤ w * L i + σ i * D + (1 + π) * ((1 - φ) * θ i * K) →
        (∀ t, P * z (t + 1) + a (t + 1) ≤
          (w * L i + σ i * D) * (1 + γ) ^ (t + 1) + (1 + π) * a t) →
        (∀ N : ℕ, ∑ t ∈ Finset.range (N + 1),
            β ^ t * (Real.log (z t) - Real.log (zs i * (1 + γ) ^ t)) ≤
          (β ^ N * ((1 - φ) * θ i * K * (1 + γ)) - (β / (1 + γ)) ^ N * a N) / (P * zs i)) ∧
        (∀ Lim : ℝ, Tendsto (fun N : ℕ => ∑ t ∈ Finset.range (N + 1),
          β ^ t * (Real.log (z t) - Real.log (zs i * (1 + γ) ^ t))) atTop (𝓝 Lim) →
          Lim ≤ 0)) := by
  classical
  have hg : 0 < 1 + γ := by linarith
  have h1π : 0 < 1 + π := by
    by_contra h
    push Not at h
    nlinarith
  have hπγ : γ < π := by nlinarith
  have hπ : 0 ≤ π := by linarith
  obtain ⟨p, hp0, hp⟩ := ownership_prices hA hπ hPπ hw.le (fun j => (hl j).le)
  have hA' : ∀ g j, 0 ≤ (1 + γ) * A g j := fun g j => mul_nonneg hg.le (hA g j)
  obtain ⟨xb, hxb0, hxb⟩ := leontief_solution hA' hP hcb
  have hpA : ∀ j, 0 ≤ vecMul p A j := fun j =>
    Finset.sum_nonneg fun g _ => mul_nonneg (hp0 g) (hA g j)
  have hppos : ∀ j, 0 < p j := fun j => by
    have h1 := mul_nonneg h1π.le (hpA j)
    have h2 := mul_pos hw (hl j)
    linarith [hp j]
  obtain ⟨g0, hg0⟩ : ∃ g, 0 < cb g := by
    by_contra h
    push Not at h
    have : ∑ g, cb g ≤ 0 := Finset.sum_nonpos fun g _ => h g
    linarith
  have hAxb : ∀ g, 0 ≤ mulVec (fun g j => (1 + γ) * A g j) xb g := fun g =>
    Finset.sum_nonneg fun j _ => mul_nonneg (hA' g j) (hxb0 j)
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
  have hx : ∀ g, x g = (1 + γ) * mulVec A x g + Z * cb g := fun g => by
    have h1 := hxb g
    rw [mulVec_scale] at h1
    rw [hxg g, hxd, mulVec_smul, h1]; ring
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
  have hx2 : ∀ g, x g = mulVec A x g + (Z * cb g + γ * mulVec A x g) := fun g => by
    linarith [hx g]
  have hval := value_identity (c := fun g => Z * cb g + γ * mulVec A x g) hp hx2
  have e1 : ∑ g, p g * (Z * cb g + γ * mulVec A x g) = Z * P + γ * K := by
    rw [hPd, hK, ← sum_mulVec_swap, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun g _ => by ring
  rw [hlab, ← hK] at hval
  have hZP : Z * P = (π - γ) * K + w * ∑ i, L i := by linarith [hval, e1]
  obtain ⟨D, hD⟩ : ∃ D : ℝ, D = (π - γ) * (φ * K) := ⟨_, rfl⟩
  have hD0 : 0 ≤ D := by rw [hD]; exact mul_nonneg (by linarith) (mul_nonneg hφ0 hK0)
  obtain ⟨zs, hzs⟩ : ∃ zs : I → ℝ,
      ∀ i, zs i = (w * L i + σ i * D + (π - γ) * ((1 - φ) * θ i * K)) / P :=
    ⟨_, fun _ => rfl⟩
  have hzsP : ∀ i, P * zs i = w * L i + σ i * D + (π - γ) * ((1 - φ) * θ i * K) := fun i => by
    have hPne : P ≠ 0 := hPpos.ne'
    rw [hzs i]
    field_simp
  have hzpos : ∀ i, 0 < zs i := fun i => by
    have h1 : 0 ≤ σ i * D := mul_nonneg (hσ i) hD0
    have h2 : 0 ≤ (π - γ) * ((1 - φ) * θ i * K) :=
      mul_nonneg (by linarith) (mul_nonneg (mul_nonneg (by linarith) (hθ i)) hK0)
    rw [hzs i]
    exact div_pos (by linarith [mul_pos hw (hL i)]) hPpos
  have hsum : (∑ i, zs i) * P = Z * P := by
    have h1 : ∀ i, zs i * P = w * L i + D * σ i + (π - γ) * (1 - φ) * K * θ i := fun i => by
      rw [mul_comm (zs i) P, hzsP i]; ring
    rw [Finset.sum_mul, Finset.sum_congr rfl fun i _ => h1 i, Finset.sum_add_distrib,
      Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum, hθ1, hσ1,
      hZP, hD]
    ring
  have hsumZ : ∑ i, zs i = Z := mul_right_cancel₀ hPpos.ne' hsum
  refine ⟨p, x, Z, K, P, D, zs, hK, hPd, hD, hp0, hp, hPpos, hK0, hπγ, hD0, hx0, hZpos,
    (BalancedGrowth.balanced_path_iff A γ x (fun g => Z * cb g)).mpr hx, ?_, ?_, ?_, ?_,
    fun i => ⟨hzpos i, by rw [hzsP i]; ring⟩, ?_⟩
  · intro t
    have h1 : ∑ j, l j * ((1 + γ) ^ t * x j) = (1 + γ) ^ t * ∑ j, l j * x j := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by ring
    rw [h1, hlab, Finset.mul_sum]
  · intro t g
    rw [← Finset.sum_mul, ← Finset.sum_mul, hsumZ]
    ring
  · have h1 : ∑ i, (1 - φ) * θ i * K = (1 - φ) * K := by
      rw [← Finset.sum_mul, ← Finset.mul_sum, hθ1]; ring
    rw [h1]; ring
  · intro t
    rw [hD, pow_succ]; ring
  · intro i z a hz ha h0 hs
    exact growth_dominance hβ0 hβ1 hg hβπ hPpos (hzpos i) (by rw [hzsP i]; ring)
      z a hz ha h0 hs

end GrowingFundedEquilibrium

#print axioms GrowingFundedEquilibrium.mulVec_scale
#print axioms GrowingFundedEquilibrium.growth_dominance
#print axioms GrowingFundedEquilibrium.growth_productive
#print axioms GrowingFundedEquilibrium.growing_funded_equilibrium
