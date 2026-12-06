import ConcaveRevealed

/-!
# Stage 849: Exact concave decomposition fails for continuous non-Lipschitz excess demand (Finding 89)

Stages 763 (`ConcaveRevealed`) and 783 (`ConcaveApprox`) established two sides of Gap D (concave
variant) on the `ε`-interior `Pε` of the price cap:
* every **Lipschitz** Walrasian excess demand `z` on `Pε` admits an exact finite decomposition into
  continuous, monotone, **concave** utilities (Stage 763);
* every **continuous** Walrasian excess demand `z` on `Pε` is uniformly approximated within any
  `δ > 0` by a finite concave economy (Stage 783).

The exact concave decomposition of a continuous, non-Lipschitz excess demand was left OPEN
(Finding 89 in `docs/ROADMAP.md` and `docs/INTEGRATION_STATUS.md`).

This module settles Finding 89 **negatively and unconditionally** on `S = Fin 2`:

1. **Elementary concave Lagrange multiplier (`concave_multiplier`).**
   Without Hahn–Banach or topology, any concave utility `U` on a convex domain `X` (covering both
   Stage 763's `Set.univ` trade space and standard non-negative consumption `c = ω + y ≥ 0` with
   `ω > 0`) that is maximized at `x₀` (`dot p x₀ = 0`) and strictly increases along `+1` admits an
   exact multiplier `λ > 0` satisfying `U y ≤ U x₀ + λ * dot p y` for all `y ∈ X`.

2. **Two-good Afriat monotonicity & three-point midpoint bound (`two_good_ratio_mono`,
   `two_good_midpoint_pos`, `two_good_midpoint_neg`).**
   Along the unit-circle price arc `p(θ) = (cos θ, sin θ)`, every budget-balanced trade has
   `z(θ) = f(θ) (sin θ, -cos θ)` and `dot (p θ) (z φ - z θ) = f φ * sin (φ - θ)`.
   * `θ ↦ f θ / λ θ` is monotone non-decreasing, so `f` changes sign at most once (`< 0`, `= 0`, `> 0`).
   * On any subinterval `[a₀, b₀]` where `f > 0`, `g θ = λ θ / f θ > 0` is non-increasing, and
     combining the Afriat inequalities at `a < m < b` (`m = (a + b) / 2`) yields
     `f m - (f a + f b) / 2 ≤ (M / g b₀) * (g a - g b)` (and symmetrically for `f < 0`).

3. **Uniform-grid cancellation identity (`grid_second_diff_abs_bound`).**
   On any uniform `N`-grid `a₀ = t₀ < ... < t_N = b₀` with midpoints `m_k`, the unshifted and
   shifted second-difference sums `∑ A_k + ∑ B_k` cancel identically in the interior to two
   boundary terms bounded by `2 M`. Hence `|∑ A_k(f_i)|` is uniformly bounded in `N` for every
   concave consumer `i`, and therefore `|∑ A_k(f)| ≤ B` uniformly in `N` for any finite sum
   `f = ∑_i f_i` on a common constant-sign subinterval.

4. **Explicit continuous non-Lipschitz counterexample (`non_lipschitz_no_concave_decomp`).**
   Define `saw x = arccos (cos (2 π x)) / (2 π)` and `W x = ∑' j : ℕ, (1 / 2)^j * saw (4^j * x)`.
   Then `z(p) = W (Real.arctan (p 1 / p 0)) * (p 1, -p 0)` is continuous and bounded on `Pε` and
   satisfies Walras' law `dot p (z p) = 0`, yet on every 4-adic subinterval `[p / 4^r, (p + 1) / 4^r]`
   the `4^n`-grid second-difference sum equals `2^n / 2^(r + 1) → +∞`. Therefore `z` **cannot** be
   written as the sum of trades of **any** finite number of consumers with concave, strictly
   increasing-in-`1` utilities (either on `Set.univ` as in Stage 763 or on consumption space `ℝ_+²`).

Together with Stages 763 and 783, this completely closes Gap D (concave variant).
-/

noncomputable section
open scoped BigOperators
open Set Finset Filter Topology

namespace ConcaveSMDImpossibility

open ContinuousMantel

/-! ### Part 1: Elementary concave Lagrange multiplier (no Hahn–Banach needed) -/

/-- For any concave `U` on a convex set `X ⊆ (S → ℝ)` maximized at `x₀ ∈ X` (`dot p x₀ = 0`)
among `{y ∈ X | dot p y ≤ 0}`, if `x₀ + 1 ∈ X` gives strictly higher utility and some `z ∈ X`
has `dot p z < 0` (e.g. `x₀ - 1` when `X = univ`, or `-ω` when `X = {y | -ω ≤ y}`), then there
exists `λ > 0` satisfying the global Afriat inequality `U y ≤ U x₀ + λ * dot p y` for all `y ∈ X`. -/
theorem concave_multiplier {S : Type*} [Fintype S]
    {X : Set (S → ℝ)} (hX : Convex ℝ X)
    {U : (S → ℝ) → ℝ} (hU : ConcaveOn ℝ X U)
    {p x₀ : S → ℝ}
    (hopt : ∀ y ∈ X, dot p y ≤ 0 → U y ≤ U x₀)
    {u₁ : S → ℝ} (hu₁ : u₁ ∈ X) (hu₁_dot : 0 < dot p u₁) (hu₁_gt : U x₀ < U u₁)
    {z₀ : S → ℝ} (hz₀ : z₀ ∈ X) (hz₀_dot : dot p z₀ < 0) :
    ∃ lam : ℝ, 0 < lam ∧ ∀ y ∈ X, U y ≤ U x₀ + lam * dot p y := by
  have hdot_comb : ∀ (a b : ℝ) (y₁ y₂ : S → ℝ),
      dot p (a • y₁ + b • y₂) = a * dot p y₁ + b * dot p y₂ := fun a b y₁ y₂ => by
    unfold dot
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_add, Finset.sum_add_distrib,
      Finset.mul_sum]
    congr 1 <;> exact Finset.sum_congr rfl fun s _ => by ring
  have hcross : ∀ y ∈ X, 0 < dot p y → ∀ z ∈ X, dot p z < 0 →
      (U y - U x₀) / dot p y ≤ (U x₀ - U z) / (-dot p z) := by
    intro y hy hpy z hz hpz
    have hden : 0 < dot p y - dot p z := by linarith
    set t := (-dot p z) / (dot p y - dot p z)
    have ht0 : 0 < t := div_pos (by linarith) hden
    have h1t : 0 < 1 - t := by
      have e : 1 - t = dot p y / (dot p y - dot p z) := by simp only [t]; field_simp [hden.ne']; ring
      rw [e]; exact div_pos hpy hden
    have h1teq : 1 - t = dot p y / (dot p y - dot p z) := by
      simp only [t]; field_simp [hden.ne']; ring
    have hwX : (1 - t) • z + t • y ∈ X := hX hz hy h1t.le ht0.le (by ring)
    have hw_dot : dot p ((1 - t) • z + t • y) = 0 := by
      rw [hdot_comb, h1teq]; simp only [t]; field_simp [hden.ne']; ring
    have hw_opt : U ((1 - t) • z + t • y) ≤ U x₀ := hopt _ hwX hw_dot.le
    have hconc := hU.2 hz hy h1t.le ht0.le (by ring)
    simp only [smul_eq_mul] at hconc
    have hle : t * (U y - U x₀) ≤ (1 - t) * (U x₀ - U z) := by linarith
    rw [div_le_div_iff₀ hpy (by linarith)]
    have h1 : (-dot p z) * (U y - U x₀) ≤ dot p y * (U x₀ - U z) := by
      have hm := mul_le_mul_of_nonneg_left hle hden.le
      have e1 : (dot p y - dot p z) * (t * (U y - U x₀)) = (-dot p z) * (U y - U x₀) := by
        simp only [t]; field_simp [hden.ne']
      have e2 : (dot p y - dot p z) * ((1 - t) * (U x₀ - U z)) = dot p y * (U x₀ - U z) := by
        rw [h1teq]; field_simp [hden.ne']
      linarith
    linarith
  set Sset : Set ℝ := (fun y => (U y - U x₀) / dot p y) '' {y | y ∈ X ∧ 0 < dot p y}
  have hSne : Sset.Nonempty := ⟨(U u₁ - U x₀) / dot p u₁, u₁, ⟨hu₁, hu₁_dot⟩, rfl⟩
  have hSbdd : BddAbove Sset := by
    refine ⟨(U x₀ - U z₀) / (-dot p z₀), ?_⟩
    rintro _ ⟨y, ⟨hy, hpy⟩, rfl⟩
    exact hcross y hy hpy z₀ hz₀ hz₀_dot
  set lam := sSup Sset
  have hlam_pos : 0 < lam := by
    have hmem : (U u₁ - U x₀) / dot p u₁ ∈ Sset := ⟨u₁, ⟨hu₁, hu₁_dot⟩, rfl⟩
    exact lt_of_lt_of_le (div_pos (by linarith) hu₁_dot) (le_csSup hSbdd hmem)
  refine ⟨lam, hlam_pos, fun y hy => ?_⟩
  rcases lt_trichotomy (dot p y) 0 with hneg | hzero | hpos
  · have hle : lam ≤ (U x₀ - U y) / (-dot p y) := by
      refine csSup_le hSne ?_
      rintro _ ⟨y', ⟨hy', hpy'⟩, rfl⟩
      exact hcross y' hy' hpy' y hy hneg
    rw [le_div_iff₀ (by linarith)] at hle
    linarith
  · rw [hzero, mul_zero, add_zero]
    exact hopt y hy hzero.le
  · have hmem : (U y - U x₀) / dot p y ∈ Sset := ⟨y, ⟨hy, hpos⟩, rfl⟩
    have hle : (U y - U x₀) / dot p y ≤ lam := le_csSup hSbdd hmem
    rw [div_le_iff₀ hpos] at hle
    linarith

/-! ### Part 2: Two-good Afriat reduction, three-point midpoint bound, and uniform-grid cancellation -/

/-- Unit-circle price vector `p(θ) = (cos θ, sin θ)` on `Fin 2`. -/
def pArc (θ : ℝ) : Fin 2 → ℝ := ![Real.cos θ, Real.sin θ]

/-- Scalar trade coordinate along the tangent vector `(sin θ, -cos θ)`. -/
def scalarTrade (z : (Fin 2 → ℝ) → Fin 2 → ℝ) (θ : ℝ) : ℝ :=
  Real.sin θ * z (pArc θ) 0 - Real.cos θ * z (pArc θ) 1

theorem pArc_cap {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < Real.pi / 2) :
    pArc θ ∈ (Cap : Set (Fin 2 → ℝ)) := by
  refine ⟨?_, fun s => ?_⟩
  · unfold dot pArc
    rw [Fin.sum_univ_two]
    simpa [sq] using Real.cos_sq_add_sin_sq θ
  · fin_cases s
    · exact Real.cos_pos_of_mem_Ioo ⟨by linarith, hθ1⟩
    · exact Real.sin_pos_of_pos_of_lt_pi hθ0 (by linarith)

lemma dot_pArc_trade_at {z : (Fin 2 → ℝ) → Fin 2 → ℝ} {θ φ : ℝ}
    (hWφ : dot (pArc φ) (z (pArc φ)) = 0) :
    dot (pArc θ) (z (pArc φ)) = scalarTrade z φ * Real.sin (φ - θ) := by
  have hp0 : ∀ α, pArc α 0 = Real.cos α := fun α => by simp [pArc]
  have hp1 : ∀ α, pArc α 1 = Real.sin α := fun α => by simp [pArc]
  have hφ : Real.cos φ * z (pArc φ) 0 + Real.sin φ * z (pArc φ) 1 = 0 := by
    have h := hWφ
    unfold dot at h
    rw [Fin.sum_univ_two, hp0, hp1] at h
    exact h
  have hcs := Real.cos_sq_add_sin_sq φ
  have h1 : z (pArc φ) 0 = scalarTrade z φ * Real.sin φ := by
    calc z (pArc φ) 0
        = z (pArc φ) 0 * (Real.cos φ ^ 2 + Real.sin φ ^ 2) := by rw [hcs, mul_one]
      _ = Real.cos φ * (Real.cos φ * z (pArc φ) 0 + Real.sin φ * z (pArc φ) 1)
          + (Real.sin φ * z (pArc φ) 0 - Real.cos φ * z (pArc φ) 1) * Real.sin φ := by ring
      _ = scalarTrade z φ * Real.sin φ := by rw [hφ]; unfold scalarTrade; ring
  have h2 : z (pArc φ) 1 = -scalarTrade z φ * Real.cos φ := by
    calc z (pArc φ) 1
        = z (pArc φ) 1 * (Real.cos φ ^ 2 + Real.sin φ ^ 2) := by rw [hcs, mul_one]
      _ = Real.sin φ * (Real.cos φ * z (pArc φ) 0 + Real.sin φ * z (pArc φ) 1)
          - (Real.sin φ * z (pArc φ) 0 - Real.cos φ * z (pArc φ) 1) * Real.cos φ := by ring
      _ = -scalarTrade z φ * Real.cos φ := by rw [hφ]; unfold scalarTrade; ring
  unfold dot
  rw [Fin.sum_univ_two, hp0, hp1, h1, h2, Real.sin_sub]
  ring

theorem dot_pArc_trade {z : (Fin 2 → ℝ) → Fin 2 → ℝ}
    (hW : ∀ θ, dot (pArc θ) (z (pArc θ)) = 0) (θ φ : ℝ) :
    dot (pArc θ) (z (pArc φ)) = scalarTrade z φ * Real.sin (φ - θ) :=
  dot_pArc_trade_at (hW φ)

lemma grid_cancel_gen (f : ℝ → ℝ) (t m : ℕ → ℝ) (n : ℕ) :
    (∑ k ∈ Finset.range (n + 1), (f (m k) - (f (t k) + f (t (k + 1))) / 2))
      + (∑ k ∈ Finset.range n, (f (t (k + 1)) - (f (m k) + f (m (k + 1))) / 2))
      = (f (m 0) - f (t 0)) / 2 + (f (m n) - f (t (n + 1))) / 2 := by
  induction n with
  | zero =>
    simp only [Nat.zero_add, Finset.range_one, Finset.sum_singleton, Finset.range_zero,
      Finset.sum_empty, add_zero]
    ring
  | succ n ih =>
    have h1 : ∑ k ∈ Finset.range (n + 2), (f (m k) - (f (t k) + f (t (k + 1))) / 2) =
        (∑ k ∈ Finset.range (n + 1), (f (m k) - (f (t k) + f (t (k + 1))) / 2))
          + (f (m (n + 1)) - (f (t (n + 1)) + f (t (n + 2))) / 2) :=
      Finset.sum_range_succ _ (n + 1)
    have h2 : ∑ k ∈ Finset.range (n + 1), (f (t (k + 1)) - (f (m k) + f (m (k + 1))) / 2) =
        (∑ k ∈ Finset.range n, (f (t (k + 1)) - (f (m k) + f (m (k + 1))) / 2))
          + (f (t (n + 1)) - (f (m n) + f (m (n + 1))) / 2) :=
      Finset.sum_range_succ _ n
    linarith

/-- **Uniform-grid cancellation identity:** on any uniform `N`-grid `t_k = a + k * h` (`N ≥ 1`),
the unshifted and shifted second-difference sums cancel in the interior to two boundary terms. -/
theorem grid_second_diff_cancel (f : ℝ → ℝ) (a b : ℝ) {N : ℕ} (hN : 1 ≤ N) :
    let h := (b - a) / (N : ℝ)
    let t : ℕ → ℝ := fun k => a + (k : ℝ) * h
    let m : ℕ → ℝ := fun k => a + ((k : ℝ) + 1 / 2) * h
    (∑ k ∈ Finset.range N, (f (m k) - (f (t k) + f (t (k + 1))) / 2))
      + (∑ k ∈ Finset.range (N - 1), (f (t (k + 1)) - (f (m k) + f (m (k + 1))) / 2))
      = (f (m 0) - f (t 0)) / 2 + (f (m (N - 1)) - f (t N)) / 2 := by
  intro h t m
  obtain ⟨n, rfl⟩ : ∃ n : ℕ, N = n + 1 := ⟨N - 1, by omega⟩
  simpa only [Nat.add_sub_cancel] using grid_cancel_gen f t m n

/-- **Three-point midpoint bound for positive concave trades:** if `f > 0` and `lam > 0` satisfy
the two-good Afriat inequality on `[a₀, b₀] ⊆ (0, π / 2)` and `f ≤ M`, then `g θ = lam θ / f θ`
is non-increasing and `f ((a + b) / 2) - (f a + f b) / 2 ≤ (M / g b₀) * (g a - g b)`. -/
theorem two_good_midpoint_pos {a₀ b₀ M : ℝ} (ha₀ : 0 < a₀) (hb₀ : b₀ < Real.pi / 2)
    {U f lam : ℝ → ℝ}
    (hf_pos : ∀ θ ∈ Icc a₀ b₀, 0 < f θ) (hf_le : ∀ θ ∈ Icc a₀ b₀, f θ ≤ M)
    (hlam_pos : ∀ θ ∈ Icc a₀ b₀, 0 < lam θ)
    (haf : ∀ θ ∈ Icc a₀ b₀, ∀ φ ∈ Icc a₀ b₀, U φ - U θ ≤ lam θ * f φ * Real.sin (φ - θ)) :
    let g : ℝ → ℝ := fun θ => lam θ / f θ
    (∀ θ ∈ Icc a₀ b₀, 0 < g θ) ∧
    (∀ θ ∈ Icc a₀ b₀, ∀ φ ∈ Icc a₀ b₀, θ ≤ φ → g φ ≤ g θ) ∧
    ∀ a ∈ Icc a₀ b₀, ∀ b ∈ Icc a₀ b₀, a < b →
      f ((a + b) / 2) - (f a + f b) / 2 ≤ (M / g b₀) * (g a - g b) := by
  intro g
  have hg_pos : ∀ θ ∈ Icc a₀ b₀, 0 < g θ := fun θ hθ => div_pos (hlam_pos θ hθ) (hf_pos θ hθ)
  have hg_anti : ∀ θ ∈ Icc a₀ b₀, ∀ φ ∈ Icc a₀ b₀, θ ≤ φ → g φ ≤ g θ := by
    intro θ hθ φ hφ hle
    rcases hle.eq_or_lt with rfl | hlt
    · exact le_rfl
    · have h1 := haf θ hθ φ hφ
      have h2 := haf φ hφ θ hθ
      have hsin_neg : Real.sin (θ - φ) = -Real.sin (φ - θ) := by
        rw [← Real.sin_neg]; congr 1; ring
      rw [hsin_neg] at h2
      have hsin_pos : 0 < Real.sin (φ - θ) :=
        Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [hθ.1, hφ.2])
      have hprod : lam φ * f θ ≤ lam θ * f φ := by nlinarith
      unfold g
      rw [div_le_div_iff₀ (hf_pos φ hφ) (hf_pos θ hθ)]
      linarith
  refine ⟨hg_pos, hg_anti, fun a ha b hb hab => ?_⟩
  set m := (a + b) / 2 with hmdef
  set δ := (b - a) / 2 with hδdef
  have hm : m ∈ Icc a₀ b₀ := ⟨by linarith [ha.1, hb.1, hmdef], by linarith [ha.2, hb.2, hmdef]⟩
  have hδ0 : 0 < δ := by linarith [hδdef]
  have hδpi : δ < Real.pi / 2 := by linarith [ha.1, hb.2, hδdef]
  have hsinδ : 0 < Real.sin δ := Real.sin_pos_of_pos_of_lt_pi hδ0 (by linarith)
  have h1 := haf a ha b hb
  have h2 := haf m hm a ha
  have h3 := haf b hb m hm
  have hba : b - a = 2 * δ := by simp only [δ]; ring
  have ham : a - m = -δ := by simp only [m, δ]; ring
  have hmb : m - b = -δ := by simp only [m, δ]; ring
  rw [hba, Real.sin_two_mul] at h1
  rw [ham, Real.sin_neg] at h2
  rw [hmb, Real.sin_neg] at h3
  have hlam_eq : ∀ θ ∈ Icc a₀ b₀, lam θ = g θ * f θ := fun θ hθ =>
    (div_mul_cancel₀ _ (hf_pos θ hθ).ne').symm
  have hU_up : U b - U a ≤ 2 * g a * f a * f b * Real.sin δ := by
    rw [hlam_eq a ha] at h1
    have hcos : Real.cos δ ≤ 1 := Real.cos_le_one δ
    have hnn : 0 ≤ 2 * g a * f a * f b * Real.sin δ := by
      have := hg_pos a ha; have := hf_pos a ha; have := hf_pos b hb; positivity
    have hmul : g a * f a * f b * (2 * Real.sin δ * Real.cos δ)
        = (2 * g a * f a * f b * Real.sin δ) * Real.cos δ := by ring
    nlinarith
  have hU_lo1 : g b * f m * f a * Real.sin δ ≤ U m - U a := by
    rw [hlam_eq m hm] at h2
    have hgm : g b ≤ g m := hg_anti m hm b hb (by linarith)
    have hnn : 0 ≤ f m * f a * Real.sin δ := by
      have := hf_pos m hm; have := hf_pos a ha; positivity
    nlinarith
  have hU_lo2 : g b * f b * f m * Real.sin δ ≤ U b - U m := by
    rw [hlam_eq b hb] at h3
    nlinarith
  have hcomb : g b * f m * (f a + f b) ≤ 2 * g a * f a * f b := by nlinarith
  have hhm : 2 * f a * f b ≤ (f a + f b) ^ 2 / 2 := by nlinarith [sq_nonneg (f a - f b)]
  have hga0 : 0 < g a := hg_pos a ha
  have hgb0 : 0 < g b := hg_pos b hb
  have hfab : 0 < f a + f b := add_pos (hf_pos a ha) (hf_pos b hb)
  have hstep1 : g b * f m * (f a + f b) ≤ g a * ((f a + f b) ^ 2 / 2) := by nlinarith
  have hstep2 : g b * f m ≤ g a * ((f a + f b) / 2) := by nlinarith
  have hstep3 : g b * (f m - (f a + f b) / 2) ≤ (g a - g b) * ((f a + f b) / 2) := by linarith
  have hMle : (f a + f b) / 2 ≤ M := by linarith [hf_le a ha, hf_le b hb]
  have hgab_nn : 0 ≤ g a - g b := sub_nonneg.2 (hg_anti a ha b hb hab.le)
  have hstep4 : g b * (f m - (f a + f b) / 2) ≤ (g a - g b) * M := by nlinarith
  have hgb_ge : g b₀ ≤ g b := hg_anti b hb b₀ ⟨ha.1.trans (hab.le.trans hb.2), le_rfl⟩ hb.2
  have hgb0_pos : 0 < g b₀ := hg_pos b₀ ⟨ha.1.trans (hab.le.trans hb.2), le_rfl⟩
  have hdiv : f m - (f a + f b) / 2 ≤ (g a - g b) * M / g b := (le_div_iff₀ hgb0).2 (by linarith)
  have hdiv2 : (g a - g b) * M / g b ≤ (g a - g b) * M / g b₀ :=
    div_le_div_of_nonneg_left (mul_nonneg hgab_nn (by linarith [hf_pos a ha])) hgb0_pos hgb_ge
  have e : (g a - g b) * M / g b₀ = M / g b₀ * (g a - g b) := by ring
  linarith

/-- Symmetric bound for negative concave trades `f < 0` on `[a₀, b₀]`. -/
theorem two_good_midpoint_neg {a₀ b₀ M : ℝ} (ha₀ : 0 < a₀) (hb₀ : b₀ < Real.pi / 2)
    {U f lam : ℝ → ℝ}
    (hf_neg : ∀ θ ∈ Icc a₀ b₀, f θ < 0) (hf_ge : ∀ θ ∈ Icc a₀ b₀, -M ≤ f θ)
    (hlam_pos : ∀ θ ∈ Icc a₀ b₀, 0 < lam θ)
    (haf : ∀ θ ∈ Icc a₀ b₀, ∀ φ ∈ Icc a₀ b₀, U φ - U θ ≤ lam θ * f φ * Real.sin (φ - θ)) :
    let q : ℝ → ℝ := fun θ => lam θ / (-f θ)
    (∀ θ ∈ Icc a₀ b₀, 0 < q θ) ∧
    (∀ θ ∈ Icc a₀ b₀, ∀ φ ∈ Icc a₀ b₀, θ ≤ φ → q θ ≤ q φ) ∧
    ∀ a ∈ Icc a₀ b₀, ∀ b ∈ Icc a₀ b₀, a < b →
      (-f ((a + b) / 2)) - ((-f a) + (-f b)) / 2 ≤ (M / q a₀) * (q b - q a) := by
  intro q
  have hq_pos : ∀ θ ∈ Icc a₀ b₀, 0 < q θ := fun θ hθ =>
    div_pos (hlam_pos θ hθ) (by linarith [hf_neg θ hθ])
  have hq_mono : ∀ θ ∈ Icc a₀ b₀, ∀ φ ∈ Icc a₀ b₀, θ ≤ φ → q θ ≤ q φ := by
    intro θ hθ φ hφ hle
    rcases hle.eq_or_lt with rfl | hlt
    · exact le_rfl
    · have h1 := haf θ hθ φ hφ
      have h2 := haf φ hφ θ hθ
      have hsin_neg : Real.sin (θ - φ) = -Real.sin (φ - θ) := by
        rw [← Real.sin_neg]; congr 1; ring
      rw [hsin_neg] at h2
      have hsin_pos : 0 < Real.sin (φ - θ) :=
        Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [hθ.1, hφ.2])
      have hprod : lam φ * f θ ≤ lam θ * f φ := by nlinarith
      unfold q
      rw [div_le_div_iff₀ (by linarith [hf_neg θ hθ]) (by linarith [hf_neg φ hφ])]
      nlinarith
  refine ⟨hq_pos, hq_mono, fun a ha b hb hab => ?_⟩
  set h : ℝ → ℝ := fun θ => -f θ
  have hh_pos : ∀ θ ∈ Icc a₀ b₀, 0 < h θ := fun θ hθ => by simp only [h]; linarith [hf_neg θ hθ]
  set m := (a + b) / 2 with hmdef
  set δ := (b - a) / 2 with hδdef
  have hm : m ∈ Icc a₀ b₀ := ⟨by linarith [ha.1, hb.1, hmdef], by linarith [ha.2, hb.2, hmdef]⟩
  have hδ0 : 0 < δ := by linarith [hδdef]
  have hδpi : δ < Real.pi / 2 := by linarith [ha.1, hb.2, hδdef]
  have hsinδ : 0 < Real.sin δ := Real.sin_pos_of_pos_of_lt_pi hδ0 (by linarith)
  have h1 := haf b hb a ha
  have h2 := haf a ha m hm
  have h3 := haf m hm b hb
  have hab' : a - b = -(2 * δ) := by simp only [δ]; ring
  have hma : m - a = δ := by simp only [m, δ]; ring
  have hbm : b - m = δ := by simp only [m, δ]; ring
  rw [hab', Real.sin_neg, Real.sin_two_mul] at h1
  rw [hma] at h2
  rw [hbm] at h3
  have hlam_eq : ∀ θ ∈ Icc a₀ b₀, lam θ = q θ * h θ := fun θ hθ =>
    (div_mul_cancel₀ _ (hh_pos θ hθ).ne').symm
  have hU_up : U a - U b ≤ 2 * q b * h b * h a * Real.sin δ := by
    rw [hlam_eq b hb] at h1
    have hf_eq : f a = -h a := by simp only [h]; ring
    rw [hf_eq] at h1
    have hcos : Real.cos δ ≤ 1 := Real.cos_le_one δ
    have hnn : 0 ≤ 2 * q b * h b * h a * Real.sin δ := by
      have := hq_pos b hb; have := hh_pos b hb; have := hh_pos a ha; positivity
    nlinarith
  have hU_lo1 : q a * h a * h m * Real.sin δ ≤ U a - U m := by
    rw [hlam_eq a ha] at h2
    have hf_eq : f m = -h m := by simp only [h]; ring
    rw [hf_eq] at h2
    linarith
  have hU_lo2 : q a * h m * h b * Real.sin δ ≤ U m - U b := by
    rw [hlam_eq m hm] at h3
    have hf_eq : f b = -h b := by simp only [h]; ring
    rw [hf_eq] at h3
    have hqm : q a ≤ q m := hq_mono a ha m hm (by linarith)
    have hnn : 0 ≤ h m * h b * Real.sin δ := by
      have := hh_pos m hm; have := hh_pos b hb; positivity
    nlinarith
  have hcomb : q a * h m * (h a + h b) ≤ 2 * q b * h a * h b := by nlinarith
  have hhm : 2 * h a * h b ≤ (h a + h b) ^ 2 / 2 := by nlinarith [sq_nonneg (h a - h b)]
  have hqa0 : 0 < q a := hq_pos a ha
  have hqb0 : 0 < q b := hq_pos b hb
  have hhab : 0 < h a + h b := add_pos (hh_pos a ha) (hh_pos b hb)
  have hstep2 : q a * h m ≤ q b * ((h a + h b) / 2) := by nlinarith
  have hstep3 : q a * (h m - (h a + h b) / 2) ≤ (q b - q a) * ((h a + h b) / 2) := by linarith
  have hMle : (h a + h b) / 2 ≤ M := by simp only [h]; linarith [hf_ge a ha, hf_ge b hb]
  have hqba_nn : 0 ≤ q b - q a := sub_nonneg.2 (hq_mono a ha b hb hab.le)
  have hstep4 : q a * (h m - (h a + h b) / 2) ≤ (q b - q a) * M := by nlinarith
  have hqa_ge : q a₀ ≤ q a := hq_mono a₀ ⟨le_rfl, ha.1.trans (hab.le.trans hb.2)⟩ a ha ha.1
  have hqa0_pos : 0 < q a₀ := hq_pos a₀ ⟨le_rfl, ha.1.trans (hab.le.trans hb.2)⟩
  have hdiv : h m - (h a + h b) / 2 ≤ (q b - q a) * M / q a := (le_div_iff₀ hqa0).2 (by linarith)
  have hdiv2 : (q b - q a) * M / q a ≤ (q b - q a) * M / q a₀ :=
    div_le_div_of_nonneg_left (mul_nonneg hqba_nn (by linarith [hh_pos a ha])) hqa0_pos hqa_ge
  have e : (q b - q a) * M / q a₀ = M / q a₀ * (q b - q a) := by ring
  show h m - (h a + h b) / 2 ≤ M / q a₀ * (q b - q a)
  linarith

/-- Uniform second-difference bound on `[a₀, b₀]` for any single bounded function satisfying a
telescoping midpoint bound `f ((a + b) / 2) - (f a + f b) / 2 ≤ G a - G b` (`G` non-increasing). -/
theorem grid_second_diff_abs_bound {a₀ b₀ M : ℝ} (hab : a₀ < b₀) {f G : ℝ → ℝ}
    (hM : ∀ θ ∈ Icc a₀ b₀, |f θ| ≤ M)
    (hG_anti : ∀ a ∈ Icc a₀ b₀, ∀ b ∈ Icc a₀ b₀, a ≤ b → G b ≤ G a)
    (hmid : ∀ a ∈ Icc a₀ b₀, ∀ b ∈ Icc a₀ b₀, a < b →
      f ((a + b) / 2) - (f a + f b) / 2 ≤ G a - G b)
    {N : ℕ} (hN : 1 ≤ N) :
    let h := (b₀ - a₀) / (N : ℝ)
    let t : ℕ → ℝ := fun k => a₀ + (k : ℝ) * h
    let m : ℕ → ℝ := fun k => a₀ + ((k : ℝ) + 1 / 2) * h
    |∑ k ∈ Finset.range N, (f (m k) - (f (t k) + f (t (k + 1))) / 2)|
      ≤ 2 * M + (G a₀ - G b₀) := by
  intro h t m
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.2 (by omega)
  have hh_pos : 0 < h := div_pos (by linarith) hNpos
  have ht_mem : ∀ k ≤ N, t k ∈ Icc a₀ b₀ := fun k hk => by
    refine ⟨by simp only [t]; nlinarith [Nat.cast_nonneg (α := ℝ) k], ?_⟩
    simp only [t, h]
    have hk' : (k : ℝ) ≤ (N : ℝ) := Nat.cast_le.2 hk
    have : (k : ℝ) * ((b₀ - a₀) / (N : ℝ)) ≤ (N : ℝ) * ((b₀ - a₀) / (N : ℝ)) :=
      mul_le_mul_of_nonneg_right hk' hh_pos.le
    rw [mul_div_cancel₀ _ hNpos.ne'] at this
    linarith
  have hm_mem : ∀ k < N, m k ∈ Icc a₀ b₀ := fun k hk => by
    have hk1 : k + 1 ≤ N := hk
    have h1 := ht_mem k (by omega)
    have h2 := ht_mem (k + 1) hk1
    have hmeq : m k = (t k + t (k + 1)) / 2 := by
      simp only [m, t]; push_cast; ring
    rw [hmeq]
    exact ⟨by linarith [h1.1, h2.1], by linarith [h1.2, h2.2]⟩
  have hA_le : ∑ k ∈ Finset.range N, (f (m k) - (f (t k) + f (t (k + 1))) / 2) ≤ G a₀ - G b₀ := by
    have hterm : ∀ k ∈ Finset.range N,
        f (m k) - (f (t k) + f (t (k + 1))) / 2 ≤ G (t k) - G (t (k + 1)) := by
      intro k hk
      rw [Finset.mem_range] at hk
      have hmeq : m k = (t k + t (k + 1)) / 2 := by simp only [m, t]; push_cast; ring
      rw [hmeq]
      exact hmid (t k) (ht_mem k (by omega)) (t (k + 1)) (ht_mem (k + 1) hk)
        (by simp only [t]; push_cast; linarith)
    calc ∑ k ∈ Finset.range N, (f (m k) - (f (t k) + f (t (k + 1))) / 2)
        ≤ ∑ k ∈ Finset.range N, (G (t k) - G (t (k + 1))) := Finset.sum_le_sum hterm
      _ = G (t 0) - G (t N) := by
          have := Finset.sum_range_sub' (fun k => G (t k)) N
          simpa using this
      _ = G a₀ - G b₀ := by
          have ht0 : t 0 = a₀ := by simp [t]
          have htN : t N = b₀ := by simp only [t, h]; rw [mul_div_cancel₀ _ hNpos.ne']; ring
          rw [ht0, htN]
  have hB_le : ∑ k ∈ Finset.range (N - 1), (f (t (k + 1)) - (f (m k) + f (m (k + 1))) / 2) ≤ G a₀ - G b₀ := by
    rcases eq_or_lt_of_le hN with rfl | hN2
    · simp only [Nat.sub_self, Finset.range_zero, Finset.sum_empty]
      exact sub_nonneg.2 (hG_anti a₀ ⟨le_rfl, hab.le⟩ b₀ ⟨hab.le, le_rfl⟩ hab.le)
    · have hterm : ∀ k ∈ Finset.range (N - 1),
          f (t (k + 1)) - (f (m k) + f (m (k + 1))) / 2 ≤ G (m k) - G (m (k + 1)) := by
        intro k hk
        rw [Finset.mem_range] at hk
        have hteq : t (k + 1) = (m k + m (k + 1)) / 2 := by simp only [m, t]; push_cast; ring
        rw [hteq]
        exact hmid (m k) (hm_mem k (by omega)) (m (k + 1)) (hm_mem (k + 1) (by omega))
          (by simp only [m]; push_cast; linarith)
      have htel : ∑ k ∈ Finset.range (N - 1), (G (m k) - G (m (k + 1))) = G (m 0) - G (m (N - 1)) := by
        simpa using Finset.sum_range_sub' (fun k => G (m k)) (N - 1)
      have hm0 := hm_mem 0 (by omega)
      have hmN := hm_mem (N - 1) (by omega)
      have hg1 : G (m 0) ≤ G a₀ := hG_anti a₀ ⟨le_rfl, hab.le⟩ (m 0) hm0 hm0.1
      have hg2 : G b₀ ≤ G (m (N - 1)) := hG_anti (m (N - 1)) hmN b₀ ⟨hab.le, le_rfl⟩ hmN.2
      have := Finset.sum_le_sum hterm
      linarith
  have hcan : (∑ k ∈ Finset.range N, (f (m k) - (f (t k) + f (t (k + 1))) / 2))
      + (∑ k ∈ Finset.range (N - 1), (f (t (k + 1)) - (f (m k) + f (m (k + 1))) / 2))
      = (f (m 0) - f (t 0)) / 2 + (f (m (N - 1)) - f (t N)) / 2 :=
    grid_second_diff_cancel f a₀ b₀ hN
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM a₀ ⟨le_rfl, hab.le⟩)
  have hm0_b := abs_le.1 (hM (m 0) (hm_mem 0 (by omega)))
  have ht0_b := abs_le.1 (hM (t 0) (ht_mem 0 (by omega)))
  have hmN_b := abs_le.1 (hM (m (N - 1)) (hm_mem (N - 1) (by omega)))
  have htN_b := abs_le.1 (hM (t N) (ht_mem N le_rfl))
  rw [abs_le]
  constructor <;> linarith

/-- Finite collection of monotone-sign functions `f i` admits a non-degenerate closed subinterval
`[a₀, b₀] ⊆ [c, d]` on which each `f i` has constant sign (`< 0`, `= 0`, or `> 0`). -/
theorem exists_constant_sign_subinterval {K : Type*} [Fintype K] {c d : ℝ} (hcd : c < d)
    (f : K → ℝ → ℝ)
    (hsign : ∀ i, ∀ θ ∈ Icc c d, ∀ φ ∈ Icc c d, θ ≤ φ →
      (f i φ < 0 → f i θ < 0) ∧ (0 < f i θ → 0 < f i φ)) :
    ∃ a₀ b₀ : ℝ, c ≤ a₀ ∧ a₀ < b₀ ∧ b₀ ≤ d ∧
      ∀ i, (∀ θ ∈ Icc a₀ b₀, f i θ < 0) ∨ (∀ θ ∈ Icc a₀ b₀, f i θ = 0) ∨
        (∀ θ ∈ Icc a₀ b₀, 0 < f i θ) := by
  classical
  have hrec : ∀ (s : Finset K) {c d : ℝ}, c < d →
      (∀ i ∈ s, ∀ θ ∈ Icc c d, ∀ φ ∈ Icc c d, θ ≤ φ →
        (f i φ < 0 → f i θ < 0) ∧ (0 < f i θ → 0 < f i φ)) →
      ∃ a₀ b₀ : ℝ, c ≤ a₀ ∧ a₀ < b₀ ∧ b₀ ≤ d ∧
        ∀ i ∈ s, (∀ θ ∈ Icc a₀ b₀, f i θ < 0) ∨ (∀ θ ∈ Icc a₀ b₀, f i θ = 0) ∨
          (∀ θ ∈ Icc a₀ b₀, 0 < f i θ) := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      intro c d hcd _
      exact ⟨c, d, le_rfl, hcd, le_rfl, fun _ hi => absurd hi (Finset.notMem_empty _)⟩
    | insert k s hks ih =>
      intro c d hcd hs
      obtain ⟨a₁, b₁, ha₁, hab₁, hb₁, hsub⟩ :=
        ih hcd (fun i hi => hs i (Finset.mem_insert_of_mem hi))
      have hk := hs k (Finset.mem_insert_self k s)
      -- Split [a₁, b₁] into thirds and test sign of f k at the two interior trisection points
      set x₁ := a₁ + (b₁ - a₁) / 3 with hx1def
      set x₂ := a₁ + 2 * (b₁ - a₁) / 3 with hx2def
      have hx1_mem : x₁ ∈ Icc c d := ⟨by linarith [hx1def], by linarith [hx1def]⟩
      have hx2_mem : x₂ ∈ Icc c d := ⟨by linarith [hx2def], by linarith [hx2def]⟩
      have hkeep : ∀ a₀ b₀, a₁ ≤ a₀ → b₀ ≤ b₁ →
          ∀ i ∈ s, (∀ θ ∈ Icc a₀ b₀, f i θ < 0) ∨ (∀ θ ∈ Icc a₀ b₀, f i θ = 0) ∨
            (∀ θ ∈ Icc a₀ b₀, 0 < f i θ) := fun a₀ b₀ ha hb i hi => by
        rcases hsub i hi with h1 | h2 | h3
        · exact Or.inl fun θ hθ => h1 θ ⟨ha.trans hθ.1, hθ.2.trans hb⟩
        · exact Or.inr (Or.inl fun θ hθ => h2 θ ⟨ha.trans hθ.1, hθ.2.trans hb⟩)
        · exact Or.inr (Or.inr fun θ hθ => h3 θ ⟨ha.trans hθ.1, hθ.2.trans hb⟩)
      by_cases hneg : f k x₁ < 0
      · refine ⟨a₁, x₁, ha₁, by linarith [hx1def], by linarith [hx1def], fun i hi => ?_⟩
        rw [Finset.mem_insert] at hi
        rcases hi with rfl | his
        · exact Or.inl fun θ hθ => (hk θ ⟨by linarith [hθ.1], by linarith [hθ.2, hx1def]⟩ x₁ hx1_mem hθ.2).1 hneg
        · exact hkeep a₁ x₁ le_rfl (by linarith [hx1def]) i his
      · push Not at hneg
        by_cases hpos : 0 < f k x₂
        · refine ⟨x₂, b₁, by linarith [hx2def], by linarith [hx2def], hb₁, fun i hi => ?_⟩
          rw [Finset.mem_insert] at hi
          rcases hi with rfl | his
          · exact Or.inr (Or.inr fun θ hθ => (hk x₂ hx2_mem θ ⟨by linarith [hθ.1, hx2def], by linarith [hθ.2]⟩ hθ.1).2 hpos)
          · exact hkeep x₂ b₁ (by linarith [hx2def]) le_rfl i his
        · push Not at hpos
          refine ⟨x₁, x₂, by linarith [hx1def], by linarith [hx1def, hx2def], by linarith [hx2def], fun i hi => ?_⟩
          rw [Finset.mem_insert] at hi
          rcases hi with rfl | his
          · refine Or.inr (Or.inl fun θ hθ => ?_)
            have hθcd : θ ∈ Icc c d := ⟨by linarith [hθ.1, hx1def], by linarith [hθ.2, hx2def]⟩
            have hge0 : 0 ≤ f i θ := by
              by_contra hlt
              push Not at hlt
              have := (hk x₁ hx1_mem θ hθcd hθ.1).1 hlt
              linarith
            have hle0 : f i θ ≤ 0 := by
              by_contra hgt
              push Not at hgt
              have := (hk θ hθcd x₂ hx2_mem hθ.2).2 hgt
              linarith
            exact le_antisymm hle0 hge0
          · exact hkeep x₁ x₂ (by linarith [hx1def]) (by linarith [hx2def]) i his
  obtain ⟨a₀, b₀, ha, hab, hb, hall⟩ := hrec Finset.univ hcd (fun i _ => hsign i)
  exact ⟨a₀, b₀, ha, hab, hb, fun i => hall i (Finset.mem_univ i)⟩

/-! ### Part 3: Explicit continuous non-Lipschitz wave `W` with unbounded second-difference sums -/

/-- Smooth-constructed periodic triangle wave `saw x = arccos (cos (2 π x)) / (2 π)` on `ℝ`:
continuous everywhere, values in `[0, 1/2]`, zero at integers, `1/2` at half-integers, and
exactly linear on every half-integer interval `[m / 2, (m + 1) / 2]`. -/
def saw (x : ℝ) : ℝ := Real.arccos (Real.cos (2 * Real.pi * x)) / (2 * Real.pi)

theorem saw_continuous : Continuous saw := by
  unfold saw
  fun_prop

theorem saw_nonneg (x : ℝ) : 0 ≤ saw x :=
  div_nonneg (Real.arccos_nonneg _) (by positivity)

theorem saw_le_half (x : ℝ) : saw x ≤ 1 / 2 := by
  unfold saw
  rw [div_le_div_iff₀ (by positivity) two_pos]
  have h := Real.arccos_le_pi (Real.cos (2 * Real.pi * x))
  linarith

theorem saw_int (k : ℤ) : saw (k : ℝ) = 0 := by
  unfold saw
  have h : 2 * Real.pi * (k : ℝ) = (k : ℝ) * (2 * Real.pi) := by ring
  rw [h, Real.cos_int_mul_two_pi, Real.arccos_one, zero_div]

theorem saw_half_int (k : ℤ) : saw ((k : ℝ) + 1 / 2) = 1 / 2 := by
  unfold saw
  have h : 2 * Real.pi * ((k : ℝ) + 1 / 2) = Real.pi + (k : ℝ) * (2 * Real.pi) := by ring
  rw [h, Real.cos_add_int_mul_two_pi, Real.cos_pi, Real.arccos_neg_one]
  field_simp [Real.pi_pos.ne']

theorem saw_on_first_half {k : ℤ} {x : ℝ} (h1 : (k : ℝ) ≤ x) (h2 : x ≤ (k : ℝ) + 1 / 2) :
    saw x = x - (k : ℝ) := by
  unfold saw
  have hcos : Real.cos (2 * Real.pi * x) = Real.cos (2 * Real.pi * (x - (k : ℝ))) := by
    have e : 2 * Real.pi * x = 2 * Real.pi * (x - (k : ℝ)) + (k : ℝ) * (2 * Real.pi) := by ring
    rw [e, Real.cos_add_int_mul_two_pi]
  rw [hcos, Real.arccos_cos (by nlinarith [Real.pi_pos]) (by nlinarith [Real.pi_pos])]
  field_simp [Real.pi_pos.ne']

theorem saw_on_second_half {k : ℤ} {x : ℝ} (h1 : (k : ℝ) + 1 / 2 ≤ x) (h2 : x ≤ (k : ℝ) + 1) :
    saw x = (k : ℝ) + 1 - x := by
  unfold saw
  have hcos : Real.cos (2 * Real.pi * x) = Real.cos (2 * Real.pi * ((k : ℝ) + 1 - x)) := by
    have e : 2 * Real.pi * x = -(2 * Real.pi * ((k : ℝ) + 1 - x)) + ((k + 1 : ℤ) : ℝ) * (2 * Real.pi) := by
      push_cast; ring
    rw [e, Real.cos_add_int_mul_two_pi, Real.cos_neg]
  rw [hcos, Real.arccos_cos (by nlinarith [Real.pi_pos]) (by nlinarith [Real.pi_pos])]
  field_simp [Real.pi_pos.ne']

/-- On any interval `[u, v]` contained inside `[m / 2, (m + 1) / 2]` for some `m : ℤ`,
`saw` is affine, so its midpoint second difference vanishes identically. -/
theorem saw_second_diff_zero_of_half {m : ℤ} {u v : ℝ}
    (hu1 : (m : ℝ) / 2 ≤ u) (hv2 : v ≤ ((m : ℝ) + 1) / 2) (huv : u ≤ v) :
    saw ((u + v) / 2) - (saw u + saw v) / 2 = 0 := by
  rcases Int.even_or_odd m with ⟨k, hk⟩ | ⟨k, hk⟩
  · have hm : (m : ℝ) = 2 * (k : ℝ) := by rw [hk]; push_cast; ring
    have h1 : (k : ℝ) ≤ u := by linarith
    have h2 : v ≤ (k : ℝ) + 1 / 2 := by linarith
    rw [saw_on_first_half (k := k) (by linarith) (by linarith),
      saw_on_first_half (k := k) h1 (by linarith), saw_on_first_half (k := k) (by linarith) h2]
    ring
  · have hm : (m : ℝ) = 2 * (k : ℝ) + 1 := by rw [hk]; push_cast; ring
    have h1 : (k : ℝ) + 1 / 2 ≤ u := by linarith
    have h2 : v ≤ (k : ℝ) + 1 := by linarith
    rw [saw_on_second_half (k := k) (by linarith) (by linarith),
      saw_on_second_half (k := k) h1 (by linarith), saw_on_second_half (k := k) (by linarith) h2]
    ring

/-- Continuous non-Lipschitz Takagi-type wave `W(x) = ∑' j, (1/2)^j * saw (4^j * x)`. -/
def wave (x : ℝ) : ℝ := ∑' j : ℕ, (1 / 2 : ℝ) ^ j * saw ((4 : ℝ) ^ j * x)

theorem wave_summable (x : ℝ) : Summable (fun j : ℕ => (1 / 2 : ℝ) ^ j * saw ((4 : ℝ) ^ j * x)) := by
  refine Summable.of_nonneg_of_le (fun j => mul_nonneg (by positivity) (saw_nonneg _))
    (fun j => mul_le_of_le_one_right (by positivity) ((saw_le_half _).trans (by norm_num)))
    (summable_geometric_of_lt_one (by norm_num) (by norm_num))

theorem wave_continuous : Continuous wave := by
  unfold wave
  refine continuous_tsum (fun j => continuous_const.mul (saw_continuous.comp (continuous_const.mul continuous_id)))
    (summable_geometric_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num)) (fun j x => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (by positivity) (saw_nonneg _))]
  exact mul_le_of_le_one_right (by positivity) ((saw_le_half _).trans (by norm_num))

theorem wave_abs_le (x : ℝ) : |wave x| ≤ 2 := by
  have hnn : 0 ≤ wave x := tsum_nonneg fun j => mul_nonneg (by positivity) (saw_nonneg _)
  rw [abs_of_nonneg hnn]
  have hle : wave x ≤ ∑' j : ℕ, (1 / 2 : ℝ) ^ j :=
    (wave_summable x).tsum_le_tsum (fun j => mul_le_of_le_one_right (by positivity)
      ((saw_le_half _).trans (by norm_num))) (summable_geometric_of_lt_one (by norm_num) (by norm_num))
  rw [tsum_geometric_of_lt_one (by norm_num) (by norm_num)] at hle
  linarith

/-- On any 4-adic interval `[p / 4^r, (p + 1) / 4^r]` with `N = 4^n` uniform subintervals, the
second-difference sum of `wave` equals `2^n / 2^(r + 1)` exactly. -/
theorem wave_grid_sum (p : ℤ) (r n : ℕ) :
    let a₀ := (p : ℝ) / (4 : ℝ) ^ r
    let b₀ := ((p : ℝ) + 1) / (4 : ℝ) ^ r
    let h := (b₀ - a₀) / ((4 ^ n : ℕ) : ℝ)
    let t : ℕ → ℝ := fun k => a₀ + (k : ℝ) * h
    let m : ℕ → ℝ := fun k => a₀ + ((k : ℝ) + 1 / 2) * h
    ∑ k ∈ Finset.range (4 ^ n), (wave (m k) - (wave (t k) + wave (t (k + 1))) / 2)
      = (2 : ℝ) ^ n / (2 : ℝ) ^ (r + 1) := by
  intro a₀ b₀ h t m
  have hh_eq : h = 1 / (4 : ℝ) ^ (r + n) := by
    simp only [h, a₀, b₀]
    push_cast
    rw [pow_add]
    field_simp
    ring
  have hterm : ∀ k ∈ Finset.range (4 ^ n),
      wave (m k) - (wave (t k) + wave (t (k + 1))) / 2 = (1 / 2 : ℝ) ^ (r + n) * (1 / 2) := by
    intro k _
    have hsm : Summable (fun j : ℕ => (1 / 2 : ℝ) ^ j * saw ((4 : ℝ) ^ j * m k)) := wave_summable (m k)
    have hst1 : Summable (fun j : ℕ => (1 / 2 : ℝ) ^ j * saw ((4 : ℝ) ^ j * t k)) := wave_summable (t k)
    have hst2 : Summable (fun j : ℕ => (1 / 2 : ℝ) ^ j * saw ((4 : ℝ) ^ j * t (k + 1))) :=
      wave_summable (t (k + 1))
    have hcomb : wave (m k) - (wave (t k) + wave (t (k + 1))) / 2
        = ∑' j : ℕ, (1 / 2 : ℝ) ^ j *
          (saw ((4 : ℝ) ^ j * m k) - (saw ((4 : ℝ) ^ j * t k) + saw ((4 : ℝ) ^ j * t (k + 1))) / 2) := by
      unfold wave
      rw [← hst1.tsum_add hst2, ← tsum_div_const, ← hsm.tsum_sub ((hst1.add hst2).div_const 2)]
      refine tsum_congr fun j => by ring
    rw [hcomb, tsum_eq_single (r + n)]
    · have h4t1 : (4 : ℝ) ^ (r + n) * t k = ((p * (4 : ℤ) ^ n + (k : ℤ) : ℤ) : ℝ) := by
        simp only [t, a₀, hh_eq]; rw [pow_add]; push_cast; field_simp
      have h4t2 : (4 : ℝ) ^ (r + n) * t (k + 1) = ((p * (4 : ℤ) ^ n + (k : ℤ) + 1 : ℤ) : ℝ) := by
        simp only [t, a₀, hh_eq]; rw [pow_add]; push_cast; field_simp; ring
      have h4m : (4 : ℝ) ^ (r + n) * m k = ((p * (4 : ℤ) ^ n + (k : ℤ) : ℤ) : ℝ) + 1 / 2 := by
        simp only [m, a₀, hh_eq]; rw [pow_add]; push_cast; field_simp; ring
      rw [h4t1, h4t2, h4m, saw_int, saw_int, saw_half_int]; ring
    · intro j hj
      rcases lt_or_gt_of_ne hj with hlt | hgt
      · -- j < r + n: 4^j * [t k, t (k+1)] has length 4^j / 4^(r+n) ≤ 1/4 and lies inside [q/2, (q+1)/2]
        set d := (r + n) - j
        have hd1 : 1 ≤ d := by omega
        set N0 : ℤ := p * (4 : ℤ) ^ n + (k : ℤ)
        set D0 : ℤ := (4 : ℤ) ^ d
        have hD0_pos : (0 : ℤ) < D0 := pow_pos (by norm_num) d
        have hD0_even : 2 ∣ D0 := by
          obtain ⟨d', hd'⟩ : ∃ d', d = d' + 1 := ⟨d - 1, by omega⟩
          exact ⟨2 * 4 ^ d', by simp only [D0, hd', pow_succ]; ring⟩
        set H : ℤ := D0 / 2
        have hH_pos : (0 : ℤ) < H := Int.ediv_pos_of_pos_of_dvd hD0_pos (by norm_num) hD0_even
        have h2H : 2 * H = D0 := Int.mul_ediv_cancel' hD0_even
        set q : ℤ := N0 / H
        have hq1 : q * H ≤ N0 := Int.ediv_mul_le N0 hH_pos.ne'
        have hq2 : N0 + 1 ≤ (q + 1) * H := by
          have hlt' : N0 < q * H + H := by
            have := Int.lt_ediv_add_one_mul_self N0 hH_pos
            linarith
          linarith
        have h4t1 : (4 : ℝ) ^ j * t k = (N0 : ℝ) / (D0 : ℝ) := by
          simp only [t, a₀, hh_eq, N0, D0]
          have hpow : (4 : ℝ) ^ (r + n) = (4 : ℝ) ^ j * (4 : ℝ) ^ d := by
            rw [← pow_add]; congr 1; omega
          have h1 : (p : ℝ) / (4 : ℝ) ^ r + (k : ℝ) * (1 / (4 : ℝ) ^ (r + n))
              = ((p : ℝ) * (4 : ℝ) ^ n + (k : ℝ)) / (4 : ℝ) ^ (r + n) := by
            rw [pow_add]; field_simp
          rw [h1, hpow]; push_cast; field_simp
        have h4t2 : (4 : ℝ) ^ j * t (k + 1) = ((N0 : ℝ) + 1) / (D0 : ℝ) := by
          simp only [t, a₀, hh_eq, N0, D0]
          have hpow : (4 : ℝ) ^ (r + n) = (4 : ℝ) ^ j * (4 : ℝ) ^ d := by
            rw [← pow_add]; congr 1; omega
          have h1 : (p : ℝ) / (4 : ℝ) ^ r + ((k + 1 : ℕ) : ℝ) * (1 / (4 : ℝ) ^ (r + n))
              = ((p : ℝ) * (4 : ℝ) ^ n + (k : ℝ) + 1) / (4 : ℝ) ^ (r + n) := by
            rw [pow_add]; push_cast; field_simp; ring
          rw [h1, hpow]; push_cast; field_simp
        have h4m : (4 : ℝ) ^ j * m k = ((4 : ℝ) ^ j * t k + (4 : ℝ) ^ j * t (k + 1)) / 2 := by
          simp only [m, t]; push_cast; ring
        have hD0r : (D0 : ℝ) = 2 * (H : ℝ) := by exact_mod_cast h2H.symm
        have hHr_pos : (0 : ℝ) < (H : ℝ) := Int.cast_pos.2 hH_pos
        have hu1 : (q : ℝ) / 2 ≤ (4 : ℝ) ^ j * t k := by
          rw [h4t1, hD0r, div_le_div_iff₀ two_pos (by positivity)]
          have : (q : ℝ) * (H : ℝ) ≤ (N0 : ℝ) := by exact_mod_cast hq1
          linarith
        have hv2 : (4 : ℝ) ^ j * t (k + 1) ≤ ((q : ℝ) + 1) / 2 := by
          rw [h4t2, hD0r, div_le_div_iff₀ (by positivity) two_pos]
          have : (N0 : ℝ) + 1 ≤ ((q : ℝ) + 1) * (H : ℝ) := by exact_mod_cast hq2
          linarith
        have huv : (4 : ℝ) ^ j * t k ≤ (4 : ℝ) ^ j * t (k + 1) := by
          rw [h4t1, h4t2]; exact div_le_div_of_nonneg_right (by linarith) (by positivity)
        rw [h4m, saw_second_diff_zero_of_half hu1 hv2 huv, mul_zero]
      · -- j > r + n: 4^j * t k, 4^j * t (k+1), and 4^j * m k are all integers
        obtain ⟨d, hd⟩ : ∃ d : ℕ, j = (r + n) + (d + 1) := ⟨j - (r + n) - 1, by omega⟩
        set M1 : ℤ := (p * (4 : ℤ) ^ n + (k : ℤ)) * (4 : ℤ) ^ (d + 1)
        set M2 : ℤ := (p * (4 : ℤ) ^ n + (k : ℤ) + 1) * (4 : ℤ) ^ (d + 1)
        set Mm : ℤ := (p * (4 : ℤ) ^ n + (k : ℤ)) * (4 : ℤ) ^ (d + 1) + 2 * (4 : ℤ) ^ d
        have h4t1 : (4 : ℝ) ^ j * t k = (M1 : ℝ) := by
          simp only [t, a₀, hh_eq, hd, M1]; rw [pow_add, pow_add]; push_cast; field_simp
        have h4t2 : (4 : ℝ) ^ j * t (k + 1) = (M2 : ℝ) := by
          simp only [t, a₀, hh_eq, hd, M2]; rw [pow_add, pow_add]; push_cast; field_simp; ring
        have h4m : (4 : ℝ) ^ j * m k = (Mm : ℝ) := by
          simp only [m, a₀, hh_eq, hd, Mm]; rw [pow_add, pow_add, pow_succ]; push_cast; field_simp; ring
        rw [h4t1, h4t2, h4m, saw_int, saw_int, saw_int]; ring
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have e4 : ((4 ^ n : ℕ) : ℝ) = (2 : ℝ) ^ n * (2 : ℝ) ^ n := by
    push_cast; rw [← mul_pow]; norm_num
  rw [e4, pow_add, one_div_pow, one_div_pow, pow_succ]
  field_simp

/-! ### Part 4: The explicit continuous excess demand with NO exact concave decomposition -/

/-- Explicit continuous Walrasian excess demand on `Fin 2`:
`zWave p = wave (arctan (p 1 / p 0)) * (p 1, -p 0)`. -/
def zWave (p : Fin 2 → ℝ) : Fin 2 → ℝ :=
  ![wave (Real.arctan (p 1 / p 0)) * p 1, -(wave (Real.arctan (p 1 / p 0)) * p 0)]

theorem zWave_walras (p : Fin 2 → ℝ) : dot p (zWave p) = 0 := by
  unfold dot zWave
  rw [Fin.sum_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  ring

theorem zWave_continuousOn {ε : ℝ} (hε : 0 < ε) :
    ContinuousOn zWave {p : Fin 2 → ℝ | p ∈ (Cap : Set (Fin 2 → ℝ)) ∧ ∀ s, ε ≤ p s} := by
  refine continuousOn_pi.2 fun s => ?_
  have hp0 : ∀ p ∈ {p : Fin 2 → ℝ | p ∈ (Cap : Set (Fin 2 → ℝ)) ∧ ∀ s, ε ≤ p s}, p 0 ≠ 0 :=
    fun p hp => (lt_of_lt_of_le hε (hp.2 0)).ne'
  have hdiv : ContinuousOn (fun p : Fin 2 → ℝ => p 1 / p 0)
      {p : Fin 2 → ℝ | p ∈ (Cap : Set (Fin 2 → ℝ)) ∧ ∀ s, ε ≤ p s} :=
    (continuous_apply 1).continuousOn.div (continuous_apply 0).continuousOn hp0
  have hw : ContinuousOn (fun p : Fin 2 → ℝ => wave (Real.arctan (p 1 / p 0)))
      {p : Fin 2 → ℝ | p ∈ (Cap : Set (Fin 2 → ℝ)) ∧ ∀ s, ε ≤ p s} :=
    wave_continuous.comp_continuousOn (Real.continuous_arctan.comp_continuousOn hdiv)
  fin_cases s
  · exact hw.mul (continuous_apply 1).continuousOn
  · exact (hw.mul (continuous_apply 0).continuousOn).neg

theorem zWave_scalar {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < Real.pi / 2) :
    scalarTrade zWave θ = wave θ := by
  have hat : Real.arctan (Real.sin θ / Real.cos θ) = θ := by
    rw [← Real.tan_eq_sin_div_cos, Real.arctan_tan (by linarith) hθ1]
  unfold scalarTrade zWave pArc
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, hat]
  have hcs := Real.cos_sq_add_sin_sq θ
  calc Real.sin θ * (wave θ * Real.sin θ) - Real.cos θ * -(wave θ * Real.cos θ)
      = wave θ * (Real.cos θ ^ 2 + Real.sin θ ^ 2) := by ring
    _ = wave θ := by rw [hcs, mul_one]

/-- **Negative resolution of Finding 89 (non-Lipschitz concave SMD is impossible):**
for any `0 < ε < 1 / 2`, the continuous bounded Walrasian excess demand `zWave` on the `ε`-interior
`Pε` of the 2-good price cap CANNOT be written as the sum of trades of ANY finite number of
consumers whose utilities are concave on a convex domain `X_k` (covering both Stage 763's `Set.univ`
and standard consumption space `{y | -ω_k ≤ y}` with `ω_k > 0`) and strictly increasing along `+1`. -/
theorem non_lipschitz_no_concave_decomp {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1 / 2) :
    let P : Set (Fin 2 → ℝ) := {p | p ∈ (Cap : Set (Fin 2 → ℝ)) ∧ ∀ s, ε ≤ p s}
    -- zWave satisfies every hypothesis of Stages 763/783 except Lipschitz continuity
    ContinuousOn zWave P ∧
    (∀ p ∈ P, dot p (zWave p) = 0) ∧
    (∀ p ∈ P, ∀ s, |zWave p s| ≤ 2) ∧
    -- Yet NO finite concave rationalization exists
    ¬∃ (K : Type) (_ : Fintype K) (X : K → Set (Fin 2 → ℝ)) (U : K → (Fin 2 → ℝ) → ℝ)
        (x : K → (Fin 2 → ℝ) → Fin 2 → ℝ) (M : K → ℝ),
      (∀ k, Convex ℝ (X k)) ∧
      (∀ k, ConcaveOn ℝ (X k) (U k)) ∧
      (∀ k, ∀ p ∈ P, x k p ∈ X k) ∧
      (∀ k, ∀ p ∈ P, dot p (x k p) = 0) ∧
      (∀ k, ∀ p ∈ P, ∀ s, |x k p s| ≤ M k) ∧
      (∀ k, ∀ p ∈ P, ∀ y ∈ X k, dot p y ≤ 0 → U k y ≤ U k (x k p)) ∧
      (∀ k, ∀ p ∈ P, ∃ u₁ ∈ X k, 0 < dot p u₁ ∧ U k (x k p) < U k u₁) ∧
      (∀ k, ∀ p ∈ P, ∃ z₀ ∈ X k, dot p z₀ < 0) ∧
      (∀ p ∈ P, ∀ s, zWave p s = ∑ k, x k p s) := by
  intro P
  refine ⟨zWave_continuousOn hε0, fun p _ => zWave_walras p, fun p hp s => ?_, ?_⟩
  · have hps : |p s| ≤ 1 := by
      rw [abs_of_pos (hp.1.2 s)]; exact RevealedUtility.coord_le_one hp.1 s
    fin_cases s
    · change |wave (Real.arctan (p 1 / p 0)) * p 1| ≤ 2
      rw [abs_mul]
      have hp1 : |p 1| ≤ 1 := by rw [abs_of_pos (hp.1.2 1)]; exact RevealedUtility.coord_le_one hp.1 1
      have hw := wave_abs_le (Real.arctan (p 1 / p 0))
      nlinarith [abs_nonneg (wave (Real.arctan (p 1 / p 0))), abs_nonneg (p 1)]
    · change |-(wave (Real.arctan (p 1 / p 0)) * p 0)| ≤ 2
      rw [abs_neg, abs_mul]
      have hp0 : |p 0| ≤ 1 := by rw [abs_of_pos (hp.1.2 0)]; exact RevealedUtility.coord_le_one hp.1 0
      have hw := wave_abs_le (Real.arctan (p 1 / p 0))
      nlinarith [abs_nonneg (wave (Real.arctan (p 1 / p 0))), abs_nonneg (p 0)]
  · rintro ⟨K, hFK, X, U, x, M, hX, hU, hxX, hxbud, hxM, hxopt, hmono, hslater, hdecomp⟩
    -- Arc interval [c, d] = [π / 6, π / 3] lies strictly inside P for ε < 1/2
    set c : ℝ := Real.pi / 6 with hcdef
    set d : ℝ := Real.pi / 3 with hddef
    have hcd : c < d := by linarith [hcdef, hddef, Real.pi_pos]
    have harc_mem : ∀ θ ∈ Icc c d, pArc θ ∈ P := by
      intro θ hθ
      have hθ0 : 0 < θ := by linarith [hθ.1, hcdef, Real.pi_pos]
      have hθ1 : θ < Real.pi / 2 := by linarith [hθ.2, hddef, Real.pi_pos]
      refine ⟨pArc_cap hθ0 hθ1, fun s => ?_⟩
      fin_cases s
      · show ε ≤ Real.cos θ
        have hcos : Real.cos (Real.pi / 3) ≤ Real.cos θ :=
          Real.cos_le_cos_of_nonneg_of_le_pi hθ0.le (by linarith [Real.pi_pos]) hθ.2
        rw [Real.cos_pi_div_three] at hcos
        linarith
      · show ε ≤ Real.sin θ
        have hsin : Real.sin (Real.pi / 6) ≤ Real.sin θ :=
          Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos]) hθ1.le hθ.1
        rw [Real.sin_pi_div_six] at hsin
        linarith
    have hdot_cd : ∀ k, ∀ θ ∈ Icc c d, ∀ φ ∈ Icc c d,
        dot (pArc θ) (x k (pArc φ)) = scalarTrade (x k) φ * Real.sin (φ - θ) :=
      fun k _ _ φ hφ => dot_pArc_trade_at (hxbud k (pArc φ) (harc_mem φ hφ))
    have hmul' : ∀ k, ∀ θ ∈ Icc c d, ∃ lam : ℝ, 0 < lam ∧
        ∀ φ ∈ Icc c d, U k (x k (pArc φ)) - U k (x k (pArc θ))
          ≤ lam * scalarTrade (x k) φ * Real.sin (φ - θ) := by
      intro k θ hθ
      have hp := harc_mem θ hθ
      obtain ⟨u₁, hu₁X, hu₁d, hu₁gt⟩ := hmono k (pArc θ) hp
      obtain ⟨z₀, hz₀X, hz₀d⟩ := hslater k (pArc θ) hp
      obtain ⟨lam, hlam0, hlaf⟩ := concave_multiplier (hX k) (hU k)
        (hxopt k _ hp) hu₁X hu₁d hu₁gt hz₀X hz₀d
      refine ⟨lam, hlam0, fun φ hφ => ?_⟩
      have h1 := hlaf (x k (pArc φ)) (hxX k _ (harc_mem φ hφ))
      rw [hdot_cd k θ hθ φ hφ] at h1
      linarith
    have hmul_all : ∀ k θ, ∃ lam : ℝ, 0 < lam ∧
        (θ ∈ Icc c d → ∀ φ ∈ Icc c d,
          U k (x k (pArc φ)) - U k (x k (pArc θ))
            ≤ lam * scalarTrade (x k) φ * Real.sin (φ - θ)) := fun k θ => by
      by_cases h : θ ∈ Icc c d
      · obtain ⟨lam, hlam0, hlaf⟩ := hmul' k θ h
        exact ⟨lam, hlam0, fun _ => hlaf⟩
      · exact ⟨1, zero_lt_one, fun h' => absurd h' h⟩
    choose lam hlam_pos' hlam_af' using hmul_all
    have hlam_pos : ∀ k, ∀ θ ∈ Icc c d, 0 < lam k θ := fun k θ _ => hlam_pos' k θ
    have hlam_af : ∀ k, ∀ θ ∈ Icc c d, ∀ φ ∈ Icc c d,
        U k (x k (pArc φ)) - U k (x k (pArc θ))
          ≤ lam k θ * scalarTrade (x k) φ * Real.sin (φ - θ) := fun k θ hθ φ hφ =>
      hlam_af' k θ hθ φ hφ
    -- Each consumer's scalar trade has monotone sign on [c, d]
    have hsign : ∀ k, ∀ θ ∈ Icc c d, ∀ φ ∈ Icc c d, θ ≤ φ →
        (scalarTrade (x k) φ < 0 → scalarTrade (x k) θ < 0) ∧
        (0 < scalarTrade (x k) θ → 0 < scalarTrade (x k) φ) := by
      intro k θ hθ φ hφ hle
      rcases hle.eq_or_lt with rfl | hlt
      · exact ⟨id, id⟩
      · have h1 := hlam_af k θ hθ φ hφ
        have h2 := hlam_af k φ hφ θ hθ
        have hsn : Real.sin (θ - φ) = -Real.sin (φ - θ) := by
          rw [← Real.sin_neg]; congr 1; ring
        rw [hsn] at h2
        have hsp : 0 < Real.sin (φ - θ) :=
          Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [hθ.1, hφ.2, hcdef, hddef, Real.pi_pos])
        have hprod : lam k φ * scalarTrade (x k) θ ≤ lam k θ * scalarTrade (x k) φ := by nlinarith
        have hl1 := hlam_pos k θ hθ
        have hl2 := hlam_pos k φ hφ
        exact ⟨fun hneg => by nlinarith, fun hpos => by nlinarith⟩
    -- Pick a constant-sign subinterval [a₁, b₁] ⊆ [c, d], then a 4-adic subinterval [a₀, b₀] ⊆ [a₁, b₁]
    obtain ⟨a₁, b₁, ha₁c, hab₁, hb₁d, hcsign⟩ :=
      exists_constant_sign_subinterval hcd (fun k => scalarTrade (x k)) hsign
    -- Choose r so 2 / 4^r < b₁ - a₁, then integer p with a₁ ≤ p / 4^r and (p + 1) / 4^r ≤ b₁
    obtain ⟨r, hr⟩ : ∃ r : ℕ, 2 / (4 : ℝ) ^ r < b₁ - a₁ := by
      have htend : Tendsto (fun r : ℕ => 2 * (1 / 4 : ℝ) ^ r) atTop (𝓝 (2 * 0)) :=
        tendsto_const_nhds.mul (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num))
      rw [mul_zero] at htend
      obtain ⟨r, hr⟩ := (htend.eventually (gt_mem_nhds (sub_pos.2 hab₁))).exists
      refine ⟨r, ?_⟩
      simpa [div_eq_mul_inv, one_div_pow] using hr
    set p0 : ℤ := ⌈a₁ * (4 : ℝ) ^ r⌉
    set a₀ : ℝ := (p0 : ℝ) / (4 : ℝ) ^ r
    set b₀ : ℝ := ((p0 : ℝ) + 1) / (4 : ℝ) ^ r
    have h4r : (0 : ℝ) < (4 : ℝ) ^ r := by positivity
    have ha1_le : a₁ ≤ a₀ := by
      rw [show a₀ = (p0 : ℝ) / (4 : ℝ) ^ r from rfl, le_div_iff₀ h4r]
      exact Int.le_ceil _
    have hb0_le : b₀ ≤ b₁ := by
      rw [show b₀ = ((p0 : ℝ) + 1) / (4 : ℝ) ^ r from rfl, div_le_iff₀ h4r]
      have hlt : (p0 : ℝ) < a₁ * (4 : ℝ) ^ r + 1 := Int.ceil_lt_add_one _
      have hr' : 2 < (b₁ - a₁) * (4 : ℝ) ^ r := (div_lt_iff₀ h4r).1 hr
      linarith
    have ha₀b₀ : a₀ < b₀ := by simp only [a₀, b₀]; exact div_lt_div_of_pos_right (by linarith) h4r
    have hsub_cd : Icc a₀ b₀ ⊆ Icc c d := fun θ hθ =>
      ⟨le_trans ha₁c (le_trans ha1_le hθ.1), le_trans hθ.2 (le_trans hb0_le hb₁d)⟩
    have ha₀_pos : 0 < a₀ := by linarith [ha₁c, ha1_le, hcdef, Real.pi_pos]
    have hb₀_lt : b₀ < Real.pi / 2 := by linarith [hb₁d, hb0_le, hddef, Real.pi_pos]
    -- Bound |∑_k A_k(f_i)| uniformly in N for every consumer i
    have hcons_bnd : ∀ i : K, ∃ B : ℝ, ∀ {N : ℕ}, 1 ≤ N →
        let h := (b₀ - a₀) / (N : ℝ)
        let t : ℕ → ℝ := fun k => a₀ + (k : ℝ) * h
        let m : ℕ → ℝ := fun k => a₀ + ((k : ℝ) + 1 / 2) * h
        |∑ k ∈ Finset.range N, (scalarTrade (x i) (m k)
          - (scalarTrade (x i) (t k) + scalarTrade (x i) (t (k + 1))) / 2)| ≤ B := by
      intro i
      have hMi : ∀ θ ∈ Icc a₀ b₀, |scalarTrade (x i) θ| ≤ 2 * |M i| := fun θ hθ => by
        have hp := harc_mem θ (hsub_cd hθ)
        have h0 := hxM i _ hp 0
        have h1 := hxM i _ hp 1
        have hs1 : |Real.sin θ| ≤ 1 := Real.abs_sin_le_one θ
        have hc1 : |Real.cos θ| ≤ 1 := Real.abs_cos_le_one θ
        have hM0 : 0 ≤ M i := (abs_nonneg _).trans h0
        rw [abs_of_nonneg hM0]
        unfold scalarTrade
        calc |Real.sin θ * x i (pArc θ) 0 - Real.cos θ * x i (pArc θ) 1|
            ≤ |Real.sin θ * x i (pArc θ) 0| + |Real.cos θ * x i (pArc θ) 1| := abs_sub _ _
          _ = |Real.sin θ| * |x i (pArc θ) 0| + |Real.cos θ| * |x i (pArc θ) 1| := by rw [abs_mul, abs_mul]
          _ ≤ 1 * M i + 1 * M i := by nlinarith [abs_nonneg (x i (pArc θ) 0), abs_nonneg (x i (pArc θ) 1)]
          _ = 2 * M i := by ring
      rcases hcsign i with hneg | hzero | hpos
      · have hmp := two_good_midpoint_neg (M := 2 * |M i|) ha₀_pos hb₀_lt
          (fun θ hθ => hneg θ ⟨le_trans ha1_le hθ.1, le_trans hθ.2 hb0_le⟩)
          (fun θ hθ => by linarith [(abs_le.1 (hMi θ hθ)).1])
          (fun θ hθ => hlam_pos i θ (hsub_cd hθ))
          (fun θ hθ φ hφ => hlam_af i θ (hsub_cd hθ) φ (hsub_cd hφ))
        set q := fun θ => lam i θ / (-scalarTrade (x i) θ)
        set C := 2 * |M i| / q a₀
        have hC0 : 0 ≤ C := div_nonneg (by positivity) (hmp.1 a₀ ⟨le_rfl, ha₀b₀.le⟩).le
        refine ⟨2 * (2 * |M i|) + (C * (-q a₀) - C * (-q b₀)), fun {N} hN => ?_⟩
        have hb := grid_second_diff_abs_bound (f := fun θ => -scalarTrade (x i) θ)
          (G := fun θ => C * (-q θ)) ha₀b₀
          (fun θ hθ => by simpa using hMi θ hθ)
          (fun a ha b hb hab => by
            have := hmp.2.1 a ha b hb hab
            nlinarith)
          (fun a ha b hb hab => by
            have := hmp.2.2 a ha b hb hab
            linarith) hN
        have hneg_sum : ∑ k ∈ Finset.range N, ((-scalarTrade (x i) (a₀ + ((k : ℝ) + 1 / 2) * ((b₀ - a₀) / (N : ℝ))))
              - ((-scalarTrade (x i) (a₀ + (k : ℝ) * ((b₀ - a₀) / (N : ℝ))))
                + (-scalarTrade (x i) (a₀ + ((k + 1 : ℕ) : ℝ) * ((b₀ - a₀) / (N : ℝ))))) / 2)
            = -(∑ k ∈ Finset.range N, (scalarTrade (x i) (a₀ + ((k : ℝ) + 1 / 2) * ((b₀ - a₀) / (N : ℝ)))
              - (scalarTrade (x i) (a₀ + (k : ℝ) * ((b₀ - a₀) / (N : ℝ)))
                + scalarTrade (x i) (a₀ + ((k + 1 : ℕ) : ℝ) * ((b₀ - a₀) / (N : ℝ)))) / 2)) := by
          rw [← Finset.sum_neg_distrib]
          exact Finset.sum_congr rfl fun k _ => by ring
        dsimp only at hb
        dsimp only
        rw [hneg_sum, abs_neg] at hb
        exact hb
      · refine ⟨0, fun {N} hN => ?_⟩
        have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.2 (by omega)
        have hsum0 : ∑ k ∈ Finset.range N, (scalarTrade (x i) (a₀ + ((k : ℝ) + 1 / 2) * ((b₀ - a₀) / (N : ℝ)))
            - (scalarTrade (x i) (a₀ + (k : ℝ) * ((b₀ - a₀) / (N : ℝ)))
              + scalarTrade (x i) (a₀ + ((k + 1 : ℕ) : ℝ) * ((b₀ - a₀) / (N : ℝ)))) / 2) = 0 := by
          refine Finset.sum_eq_zero fun k hk => ?_
          rw [Finset.mem_range] at hk
          have hh0 : 0 < (b₀ - a₀) / (N : ℝ) := div_pos (by linarith) hNpos
          have hkN : ((k + 1 : ℕ) : ℝ) ≤ (N : ℝ) := Nat.cast_le.2 hk
          have hkN0 : (k : ℝ) ≤ (N : ℝ) := Nat.cast_le.2 hk.le
          have h1 : a₀ + (k : ℝ) * ((b₀ - a₀) / (N : ℝ)) ∈ Icc a₁ b₁ :=
            ⟨by nlinarith [Nat.cast_nonneg (α := ℝ) k], by
              have : (k : ℝ) * ((b₀ - a₀) / (N : ℝ)) ≤ (N : ℝ) * ((b₀ - a₀) / (N : ℝ)) :=
                mul_le_mul_of_nonneg_right hkN0 hh0.le
              rw [mul_div_cancel₀ _ hNpos.ne'] at this; linarith⟩
          have h2 : a₀ + ((k + 1 : ℕ) : ℝ) * ((b₀ - a₀) / (N : ℝ)) ∈ Icc a₁ b₁ :=
            ⟨by nlinarith [Nat.cast_nonneg (α := ℝ) (k + 1)], by
              have : ((k + 1 : ℕ) : ℝ) * ((b₀ - a₀) / (N : ℝ)) ≤ (N : ℝ) * ((b₀ - a₀) / (N : ℝ)) :=
                mul_le_mul_of_nonneg_right hkN hh0.le
              rw [mul_div_cancel₀ _ hNpos.ne'] at this; linarith⟩
          have h3 : a₀ + ((k : ℝ) + 1 / 2) * ((b₀ - a₀) / (N : ℝ)) ∈ Icc a₁ b₁ :=
            ⟨by linarith [h1.1, h2.1], by
              have : ((k : ℝ) + 1 / 2) * ((b₀ - a₀) / (N : ℝ)) ≤ ((k + 1 : ℕ) : ℝ) * ((b₀ - a₀) / (N : ℝ)) :=
                mul_le_mul_of_nonneg_right (by push_cast; linarith) hh0.le
              linarith [h2.2]⟩
          rw [hzero _ h1, hzero _ h2, hzero _ h3]; ring
        dsimp only
        rw [hsum0, abs_zero]
      · have hmp := two_good_midpoint_pos ha₀_pos hb₀_lt
          (fun θ hθ => hpos θ ⟨le_trans ha1_le hθ.1, le_trans hθ.2 hb0_le⟩)
          (fun θ hθ => (abs_le.1 (hMi θ hθ)).2)
          (fun θ hθ => hlam_pos i θ (hsub_cd hθ))
          (fun θ hθ φ hφ => hlam_af i θ (hsub_cd hθ) φ (hsub_cd hφ))
        set g := fun θ => lam i θ / scalarTrade (x i) θ
        set C := 2 * |M i| / g b₀
        have hC0 : 0 ≤ C := div_nonneg (by positivity) (hmp.1 b₀ ⟨ha₀b₀.le, le_rfl⟩).le
        refine ⟨2 * (2 * |M i|) + (C * g a₀ - C * g b₀), fun {N} hN => ?_⟩
        exact grid_second_diff_abs_bound (f := scalarTrade (x i))
          (G := fun θ => C * g θ) ha₀b₀ hMi
          (fun a ha b hb hab => mul_le_mul_of_nonneg_left (hmp.2.1 a ha b hb hab) hC0)
          (fun a ha b hb hab => by
            have := hmp.2.2 a ha b hb hab
            linarith) hN
    choose B hB using hcons_bnd
    -- Aggregate scalar trade equals wave on [a₀, b₀]
    have hsum_wave : ∀ θ ∈ Icc a₀ b₀, wave θ = ∑ i : K, scalarTrade (x i) θ := by
      intro θ hθ
      have hθcd := hsub_cd hθ
      have hθ0 : 0 < θ := by linarith [hθcd.1, hcdef, Real.pi_pos]
      have hθ1 : θ < Real.pi / 2 := by linarith [hθcd.2, hddef, Real.pi_pos]
      rw [← zWave_scalar hθ0 hθ1]
      unfold scalarTrade
      rw [hdecomp (pArc θ) (harc_mem θ hθcd) 0, hdecomp (pArc θ) (harc_mem θ hθcd) 1,
        Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    -- Contradict ∑ i, B i against wave_grid_sum = 2^n / 2^(r+1) → ∞
    have hagg_le : ∀ n : ℕ, (2 : ℝ) ^ n / (2 : ℝ) ^ (r + 1) ≤ ∑ i : K, B i := by
      intro n
      have h4n : 1 ≤ 4 ^ n := Nat.one_le_pow n 4 (by norm_num)
      have hgrid := wave_grid_sum p0 r n
      dsimp only at hgrid
      have hNpos : (0 : ℝ) < ((4 ^ n : ℕ) : ℝ) := Nat.cast_pos.2 (by omega)
      have hh0 : 0 < (b₀ - a₀) / ((4 ^ n : ℕ) : ℝ) := div_pos (by linarith) hNpos
      have hmem_t : ∀ k : ℕ, k ≤ 4 ^ n → a₀ + (k : ℝ) * ((b₀ - a₀) / ((4 ^ n : ℕ) : ℝ)) ∈ Icc a₀ b₀ := fun k hk => by
        refine ⟨by nlinarith [Nat.cast_nonneg (α := ℝ) k], ?_⟩
        have hk' : (k : ℝ) ≤ ((4 ^ n : ℕ) : ℝ) := Nat.cast_le.2 hk
        have : (k : ℝ) * ((b₀ - a₀) / ((4 ^ n : ℕ) : ℝ))
            ≤ ((4 ^ n : ℕ) : ℝ) * ((b₀ - a₀) / ((4 ^ n : ℕ) : ℝ)) :=
          mul_le_mul_of_nonneg_right hk' hh0.le
        rw [mul_div_cancel₀ _ hNpos.ne'] at this; linarith
      have hmem_m : ∀ k : ℕ, k < 4 ^ n → a₀ + ((k : ℝ) + 1 / 2) * ((b₀ - a₀) / ((4 ^ n : ℕ) : ℝ)) ∈ Icc a₀ b₀ := fun k hk => by
        have h1 := hmem_t k hk.le
        have h2 := hmem_t (k + 1) hk
        have : ((k : ℝ) + 1 / 2) * ((b₀ - a₀) / ((4 ^ n : ℕ) : ℝ))
            ≤ ((k + 1 : ℕ) : ℝ) * ((b₀ - a₀) / ((4 ^ n : ℕ) : ℝ)) :=
          mul_le_mul_of_nonneg_right (by push_cast; linarith) hh0.le
        exact ⟨by linarith [h1.1], by linarith [h2.2]⟩
      have hrew : (2 : ℝ) ^ n / (2 : ℝ) ^ (r + 1)
          = ∑ i : K, ∑ k ∈ Finset.range (4 ^ n),
            (scalarTrade (x i) (a₀ + ((k : ℝ) + 1 / 2) * ((b₀ - a₀) / ((4 ^ n : ℕ) : ℝ)))
              - (scalarTrade (x i) (a₀ + (k : ℝ) * ((b₀ - a₀) / ((4 ^ n : ℕ) : ℝ)))
                + scalarTrade (x i) (a₀ + ((k + 1 : ℕ) : ℝ) * ((b₀ - a₀) / ((4 ^ n : ℕ) : ℝ)))) / 2) := by
        rw [← hgrid, Finset.sum_comm]
        refine Finset.sum_congr rfl fun k hk => ?_
        rw [Finset.mem_range] at hk
        rw [hsum_wave _ (hmem_m k hk), hsum_wave _ (hmem_t k hk.le), hsum_wave _ (hmem_t (k + 1) hk)]
        simp only [Finset.sum_sub_distrib, ← Finset.sum_add_distrib, ← Finset.sum_div]
      rw [hrew]
      refine Finset.sum_le_sum fun i _ => ?_
      have hBi := hB i h4n
      dsimp only at hBi
      exact (le_abs_self _).trans hBi
    -- Pick n large enough that 2^n > 2^(r+1) * (∑ i, B i)
    obtain ⟨n, hn⟩ := exists_nat_gt ((2 : ℝ) ^ (r + 1) * (∑ i : K, B i))
    have h2n : (n : ℝ) < (2 : ℝ) ^ n := by
      have hnat : n < 2 ^ n := Nat.lt_two_pow_self
      exact_mod_cast hnat
    have hle := hagg_le n
    rw [div_le_iff₀ (by positivity)] at hle
    linarith

end ConcaveSMDImpossibility

#print axioms ConcaveSMDImpossibility.concave_multiplier
#print axioms ConcaveSMDImpossibility.grid_second_diff_cancel
#print axioms ConcaveSMDImpossibility.two_good_midpoint_pos
#print axioms ConcaveSMDImpossibility.two_good_midpoint_neg
#print axioms ConcaveSMDImpossibility.wave_grid_sum
#print axioms ConcaveSMDImpossibility.non_lipschitz_no_concave_decomp
