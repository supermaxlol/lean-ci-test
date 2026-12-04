import Mathlib

/-! Stage 842: uniqueness and convergence of equilibrium prices.

Stages 233 and 353 show that continuity, homogeneity and Walras' law restrict aggregate excess demand very little,
so equilibrium need be neither unique nor stable in general. This stage proves both under stated conditions on
excess demand `z`.

(i)   `unique_of_grossSub`: if `z` has strict gross substitutes (raising some prices while holding the price of `k`
      fixed strictly raises the excess demand for `k`) and is homogeneous of degree zero, then any two strictly
      positive equilibrium price vectors are proportional. The normalised equilibrium is unique.
(ii)  `dist_le`, `convergence`: discrete price adjustment `p (t+1) = p t + h z (p t)`. Under Walras' law along the
      path, and a quantitative revealed-preference condition `p*·z(p t) ≥ m Σ z(p t)²` with `m > 0` and
      `0 < h ≤ m`:
      * the squared distance to `p*` never rises (stability in the sense of Lyapunov);
      * the excess demand tends to zero, `Σ_s z(p t) s² → 0`;
      * the path is bounded, and every limit point of it is an equilibrium when `z` is continuous.

Supplied: the conditions on `z`. They are not derived from preferences here. Strict gross substitutes holds for
example for Cobb–Douglas exchange economies, but fails with complements (Scarf's example is not stable).
Not claimed: that the price path converges to a single point (only its limit points are equilibria).
-/

noncomputable section
open scoped BigOperators
open Filter Topology

namespace GrossSubstitutes

variable {S : Type*} [Fintype S]

/-- Strict gross substitutes, in discrete form. -/
def GrossSub (z : (S → ℝ) → S → ℝ) : Prop :=
  ∀ p q : S → ℝ, (∀ s, 0 < p s) → (∀ s, p s ≤ q s) → p ≠ q → ∀ k, p k = q k → z p k < z q k

/-- Homogeneity of degree zero. -/
def Homog (z : (S → ℝ) → S → ℝ) : Prop :=
  ∀ p : S → ℝ, (∀ s, 0 < p s) → ∀ t : ℝ, 0 < t → z (t • p) = z p

/-- **Uniqueness.** Two strictly positive equilibria are proportional. -/
theorem unique_of_grossSub [Nonempty S] {z : (S → ℝ) → S → ℝ} (hgs : GrossSub z) (hh : Homog z)
    {p q : S → ℝ} (hp : ∀ s, 0 < p s) (hq : ∀ s, 0 < q s) (hzp : z p = 0) (hzq : z q = 0) :
    ∃ t : ℝ, 0 < t ∧ q = t • p := by
  obtain ⟨k, -, hk⟩ := Finset.exists_max_image Finset.univ (fun s => q s / p s) Finset.univ_nonempty
  set t := q k / p k with ht
  have ht0 : 0 < t := div_pos (hq k) (hp k)
  refine ⟨t, ht0, ?_⟩
  by_contra hne
  have hle : ∀ s, q s ≤ (t • p) s := by
    intro s
    have h1 := hk s (Finset.mem_univ s)
    simp only [Pi.smul_apply, smul_eq_mul]
    rwa [div_le_iff₀ (hp s)] at h1
  have hkk : q k = (t • p) k := by
    simp only [Pi.smul_apply, smul_eq_mul, ht]; field_simp [(hp k).ne']
  have := hgs q (t • p) hq hle hne k hkk
  rw [hh p hp t ht0, hzp, hzq] at this
  simp at this

/-- Squared distance. -/
def d2 (p r : S → ℝ) : ℝ := ∑ s, (p s - r s) ^ 2

/-- Size of excess demand. -/
def N (v : S → ℝ) : ℝ := ∑ s, v s ^ 2

theorem N_nonneg (v : S → ℝ) : 0 ≤ N v := Finset.sum_nonneg (fun s _ => sq_nonneg _)

theorem d2_nonneg (p r : S → ℝ) : 0 ≤ d2 p r := Finset.sum_nonneg (fun s _ => sq_nonneg _)

/-- One adjustment step lowers the squared distance by at least `h m N`. -/
theorem step {z : (S → ℝ) → S → ℝ} {pstar p : S → ℝ} {h m : ℝ} (hh : 0 < h) (hhm : h ≤ m)
    (hw : ∑ s, p s * z p s = 0) (hr : m * N (z p) ≤ ∑ s, pstar s * z p s) :
    d2 (p + h • z p) pstar ≤ d2 p pstar - h * m * N (z p) := by
  have e : d2 (p + h • z p) pstar =
      d2 p pstar + 2 * h * (∑ s, p s * z p s) - 2 * h * (∑ s, pstar s * z p s) + h ^ 2 * N (z p) := by
    simp only [d2, N, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, ← Finset.sum_sub_distrib,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun s _ => by ring)
  rw [e, hw]
  have hN := N_nonneg (z p)
  have : h ^ 2 * N (z p) ≤ h * m * N (z p) := by
    have : h ^ 2 ≤ h * m := by nlinarith
    exact mul_le_mul_of_nonneg_right this hN
  nlinarith

variable {z : (S → ℝ) → S → ℝ} {pstar : S → ℝ} {h m : ℝ} {p : ℕ → S → ℝ}

/-- The adjustment path. -/
def IsPath (z : (S → ℝ) → S → ℝ) (h : ℝ) (p : ℕ → S → ℝ) : Prop := ∀ t, p (t + 1) = p t + h • z (p t)

/-- **Stability (Lyapunov).** The squared distance to `p*` never rises. -/
theorem dist_le (hh : 0 < h) (hm : 0 < m) (hhm : h ≤ m) (hp : IsPath z h p)
    (hw : ∀ t, ∑ s, p t s * z (p t) s = 0) (hr : ∀ t, m * N (z (p t)) ≤ ∑ s, pstar s * z (p t) s) (t : ℕ) :
    d2 (p (t + 1)) pstar ≤ d2 (p t) pstar := by
  rw [hp t]
  have := step hh hhm (hw t) (hr t)
  have : 0 ≤ h * m * N (z (p t)) := mul_nonneg (mul_pos hh hm).le (N_nonneg _)
  linarith

theorem partial_sum (hh : 0 < h) (hhm : h ≤ m) (hp : IsPath z h p)
    (hw : ∀ t, ∑ s, p t s * z (p t) s = 0) (hr : ∀ t, m * N (z (p t)) ≤ ∑ s, pstar s * z (p t) s) (n : ℕ) :
    h * m * ∑ t ∈ Finset.range n, N (z (p t)) ≤ d2 (p 0) pstar - d2 (p n) pstar := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, mul_add]
    have := step hh hhm (hw n) (hr n)
    rw [← hp n] at this
    linarith

/-- **Convergence.** Excess demand tends to zero along the adjustment path. -/
theorem convergence (hh : 0 < h) (hm : 0 < m) (hhm : h ≤ m) (hp : IsPath z h p)
    (hw : ∀ t, ∑ s, p t s * z (p t) s = 0) (hr : ∀ t, m * N (z (p t)) ≤ ∑ s, pstar s * z (p t) s) :
    Tendsto (fun t => N (z (p t))) atTop (𝓝 0) := by
  have hc : 0 < h * m := mul_pos hh hm
  have hs : Summable (fun t => N (z (p t))) := by
    refine summable_of_sum_range_le (c := d2 (p 0) pstar / (h * m)) (fun t => N_nonneg _) (fun n => ?_)
    rw [le_div_iff₀ hc, mul_comm]
    have := partial_sum hh hhm hp hw hr n
    have := d2_nonneg (p n) pstar
    linarith
  exact hs.tendsto_atTop_zero

theorem coord_le (p r : S → ℝ) (s : S) : (p s - r s) ^ 2 ≤ d2 p r :=
  Finset.single_le_sum (f := fun s => (p s - r s) ^ 2) (fun s _ => sq_nonneg _) (Finset.mem_univ s)

/-- The path stays in a ball around `p*`. -/
theorem bounded (hh : 0 < h) (hm : 0 < m) (hhm : h ≤ m) (hp : IsPath z h p)
    (hw : ∀ t, ∑ s, p t s * z (p t) s = 0) (hr : ∀ t, m * N (z (p t)) ≤ ∑ s, pstar s * z (p t) s) (t : ℕ) :
    p t ∈ Metric.closedBall pstar (Real.sqrt (d2 (p 0) pstar)) := by
  have hd : d2 (p t) pstar ≤ d2 (p 0) pstar := by
    induction t with
    | zero => exact le_rfl
    | succ n ih => exact (dist_le hh hm hhm hp hw hr n).trans ih
  rw [Metric.mem_closedBall, dist_eq_norm]
  refine (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).2 (fun s => ?_)
  rw [Pi.sub_apply, Real.norm_eq_abs]
  exact Real.abs_le_sqrt ((coord_le _ _ s).trans hd)

/-- **Limit points are equilibria.** With `z` continuous, the bounded path has a convergent subsequence, and its
limit `p̄` satisfies `z p̄ = 0`. -/
theorem limit_equilibrium (hz : Continuous z) (hh : 0 < h) (hm : 0 < m) (hhm : h ≤ m) (hp : IsPath z h p)
    (hw : ∀ t, ∑ s, p t s * z (p t) s = 0) (hr : ∀ t, m * N (z (p t)) ≤ ∑ s, pstar s * z (p t) s) :
    ∃ pbar : S → ℝ, ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (p ∘ φ) atTop (𝓝 pbar) ∧ z pbar = 0 := by
  obtain ⟨a, -, φ, hφ, hlim⟩ := tendsto_subseq_of_bounded Metric.isBounded_closedBall
    (bounded hh hm hhm hp hw hr)
  refine ⟨a, φ, hφ, hlim, ?_⟩
  have hNc : Continuous (fun v : S → ℝ => N v) :=
    continuous_finset_sum _ (fun s _ => (continuous_apply s).pow 2)
  have h1 : Tendsto (fun n => N (z (p (φ n)))) atTop (𝓝 (N (z a))) :=
    ((hNc.comp hz).tendsto a).comp hlim
  have h2 : Tendsto (fun n => N (z (p (φ n)))) atTop (𝓝 0) :=
    (convergence hh hm hhm hp hw hr).comp hφ.tendsto_atTop
  have h0 : N (z a) = 0 := tendsto_nhds_unique h1 h2
  funext s
  have := (Finset.sum_eq_zero_iff_of_nonneg (fun s _ => sq_nonneg (z a s))).1 h0 s (Finset.mem_univ s)
  simpa using this

end GrossSubstitutes

#print axioms GrossSubstitutes.unique_of_grossSub
#print axioms GrossSubstitutes.step
#print axioms GrossSubstitutes.dist_le
#print axioms GrossSubstitutes.convergence
#print axioms GrossSubstitutes.bounded
#print axioms GrossSubstitutes.limit_equilibrium
