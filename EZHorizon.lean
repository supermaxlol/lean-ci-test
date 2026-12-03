import EISPlan
import EISBox

/-! Stage 676 (draft): long-horizon saving for any elasticity of intertemporal substitution and any homogeneous
certainty equivalent (670's open item "other utilities"; 670/671 covered log utility only).

The household has recursive (Epstein–Zin) preferences with power felicity `U ρ c = c^ρ / ρ`
(`ρ = 1 − 1/ψ < 1`, `ρ ≠ 0`, elasticity `ψ`), discount factor `β > 0`, and risk handled by a certainty
equivalent `M` of next period's wealth that is homogeneous of degree one (CRRA of any risk aversion, 516/660;
risk neutral, 659; mixed, 661/668). `m` is the best certainty equivalent per unit spent at prices `q`
(`M z ≤ m · q·z`, attained by `z*`, `q·z* = 1`). Terminal wealth is valued by `U`.

With `n` periods left the value is `A n · U W`. Because `M` is homogeneous, the continuation value of portfolio `z`
is `A n · U (M z)`, so one Bellman step is exactly stage 669's problem with `γ = β · A n`.

(i)   `value_eq`: at 669's explicit plan, `U c₀ + γ U(m (y − c₀)) = (1 + κ)^(1−ρ) U y`, `κ = kap γ ρ m`
      (673's `kap`), with `c₀ = y / (1 + κ)`.
(ii)  `bellman_step`: every affordable `(c, z)` gives `U c + β A U(M z) ≤ nextA · U y`, with
      `nextA = (1 + kap (β A) ρ m)^(1−ρ)`.
(iii) `bellman_attained`: consuming `c₀` and holding `(y − c₀) z*` is affordable and reaches the bound.
(iv)  `Aseq`, `Aseq_pos`, `horizon_value`: `A 0 = 1`, `A (n+1) = nextA (A n)`, all positive; for every horizon,
      the value with `n + 1` periods left is `A (n+1) U W`, reached by consuming the fraction
      `1 / (1 + kap (β A n) ρ m)` of wealth and saving the rest in `z*`; by 669 `consumption_unique` no other
      consumption is optimal.

So a long-horizon household with any elasticity and any homogeneous risk attitude behaves like 669's one-period
household with `γ = β A n`: the same portfolio `z*`, a consumption RATE independent of wealth, depending on prices
only through `m`. This extends 670 beyond log utility.
Not claimed: the plan-level (history-by-history) induction is the dynamic-programming step stated here, as in 670,
applied period by period; the infinite-horizon limit of `A n` (it exists when `β m^ρ` is small enough, on paper);
time-varying prices in this non-log case (671 covers them for log only).
Status: PROVED ON PAPER, Lean draft not yet compiled. -/
noncomputable section
open Finset

namespace EZHorizon
open EISPlan EISBox

variable {J : Type*} [Fintype J]

/-- The next value coefficient. -/
def nextA (ρ β m A : ℝ) : ℝ := (1 + kap (β * A) ρ m) ^ (1 - ρ)

/-- Optimal consumption with continuation coefficient `A`. -/
def c0 (ρ β m A y : ℝ) : ℝ := y / (1 + kap (β * A) ρ m)

/-- (i) The value of 669's plan. -/
theorem value_eq {ρ γ y m : ℝ} (hρ1 : ρ < 1) (hγ : 0 < γ) (hy : 0 < y) (hm : 0 < m) :
    U ρ (y / (1 + kap γ ρ m)) + γ * U ρ (m * (y - y / (1 + kap γ ρ m))) =
      (1 + kap γ ρ m) ^ (1 - ρ) * U ρ y := by
  have hA : 0 < γ * m ^ ρ := mul_pos hγ (Real.rpow_pos_of_pos hm ρ)
  have hk : 0 < kap γ ρ m := kap_pos hγ hm
  have hkk : kap γ ρ m ^ (1 - ρ) = γ * m ^ ρ := by
    show ((γ * m ^ ρ) ^ (1 / (1 - ρ))) ^ (1 - ρ) = γ * m ^ ρ
    rw [← Real.rpow_mul hA.le, show 1 / (1 - ρ) * (1 - ρ) = 1 by
      field_simp [show (1 : ℝ) - ρ ≠ 0 by linarith], Real.rpow_one]
  set k := kap γ ρ m with hkdef
  have h1k : 0 < 1 + k := by linarith
  have hkρ : γ * m ^ ρ * k ^ ρ = k := by
    rw [← hkk, ← Real.rpow_add hk, show 1 - ρ + ρ = 1 by ring, Real.rpow_one]
  have hc0 : 0 < y / (1 + k) := div_pos hy h1k
  have hyc : y - y / (1 + k) = k * (y / (1 + k)) := by
    have := div_mul_cancel₀ y h1k.ne'
    linear_combination -this
  unfold U
  rw [hyc, Real.mul_rpow hm.le (mul_pos hk hc0).le, Real.mul_rpow hk.le hc0.le,
    Real.div_rpow hy.le h1k.le, Real.rpow_sub h1k, Real.rpow_one]
  linear_combination (y ^ ρ / (1 + k) ^ ρ / ρ) * hkρ

/-- (ii) The Bellman bound. -/
theorem bellman_step {ρ β A y m : ℝ} (hρ1 : ρ < 1) (hρ0 : ρ ≠ 0) (hβ : 0 < β) (hA : 0 < A)
    (hm : 0 < m) (hy : 0 < y) {M : (J → ℝ) → ℝ} {q : J → ℝ}
    (hbound : ∀ z : J → ℝ, (∀ j, 0 ≤ z j) → M z ≤ m * ∑ j, q j * z j)
    {c : ℝ} {z : J → ℝ} (hc : 0 < c) (hz : ∀ j, 0 ≤ z j) (hbud : c + ∑ j, q j * z j ≤ y)
    (hMz : 0 < M z) :
    U ρ c + β * A * U ρ (M z) ≤ nextA ρ β m A * U ρ y := by
  have hγ : 0 < β * A := mul_pos hβ hA
  have hf := foc_solution hρ1 hγ hy hm
  dsimp only at hf
  obtain ⟨h1, h2, h3⟩ := hf
  have := plan_optimal hρ1 hρ0 hγ hm hbound h1 h2 h3 hc hz hbud hMz
  unfold nextA
  rw [← value_eq hρ1 hγ hy hm]
  exact this

/-- (iii) The Bellman bound is attained. -/
theorem bellman_attained {ρ β A y m : ℝ} (hρ1 : ρ < 1) (hβ : 0 < β) (hA : 0 < A) (hm : 0 < m)
    (hy : 0 < y) {M : (J → ℝ) → ℝ} {q : J → ℝ}
    (hhom : ∀ (z : J → ℝ) (t : ℝ), (∀ j, 0 ≤ z j) → 0 < t → M (t • z) = t * M z)
    {zs : J → ℝ} (hzs : ∀ j, 0 ≤ zs j) (hq : ∑ j, q j * zs j = 1) (hMs : M zs = m) :
    c0 ρ β m A y + ∑ j, q j * ((y - c0 ρ β m A y) • zs) j = y ∧
      U ρ (c0 ρ β m A y) + β * A * U ρ (M ((y - c0 ρ β m A y) • zs)) = nextA ρ β m A * U ρ y := by
  have hγ : 0 < β * A := mul_pos hβ hA
  have hk : 0 < kap (β * A) ρ m := kap_pos hγ hm
  have hc0y : c0 ρ β m A y < y := by
    unfold c0
    rw [div_lt_iff₀ (by linarith)]
    nlinarith
  obtain ⟨hb, hv⟩ := attained (ρ := ρ) (γ := β * A) hhom hzs hq hMs hc0y
  refine ⟨hb, ?_⟩
  rw [hv]
  unfold nextA c0
  exact value_eq hρ1 hγ hy hm

/-- (iv) The value coefficients over the horizon. -/
def Aseq (ρ β m : ℝ) : ℕ → ℝ
  | 0 => 1
  | n + 1 => nextA ρ β m (Aseq ρ β m n)

lemma Aseq_pos {ρ β m : ℝ} (hβ : 0 < β) (hm : 0 < m) (n : ℕ) : 0 < Aseq ρ β m n := by
  induction n with
  | zero => show (0 : ℝ) < 1; norm_num
  | succ n ih =>
    show 0 < nextA ρ β m (Aseq ρ β m n)
    exact Real.rpow_pos_of_pos (by linarith [kap_pos (ρ := ρ) (mul_pos hβ ih) hm]) _

/-- (iv) With `n + 1` periods left the value is `A (n+1) U W`: bound, attainment, unique consumption. -/
theorem horizon_value {ρ β y m : ℝ} (hρ1 : ρ < 1) (hρ0 : ρ ≠ 0) (hβ : 0 < β) (hm : 0 < m)
    (hy : 0 < y) {M : (J → ℝ) → ℝ} {q : J → ℝ}
    (hhom : ∀ (z : J → ℝ) (t : ℝ), (∀ j, 0 ≤ z j) → 0 < t → M (t • z) = t * M z)
    (hbound : ∀ z : J → ℝ, (∀ j, 0 ≤ z j) → M z ≤ m * ∑ j, q j * z j)
    {zs : J → ℝ} (hzs : ∀ j, 0 ≤ zs j) (hq : ∑ j, q j * zs j = 1) (hMs : M zs = m) (n : ℕ) :
    (∀ (c : ℝ) (z : J → ℝ), 0 < c → (∀ j, 0 ≤ z j) → c + ∑ j, q j * z j ≤ y → 0 < M z →
        U ρ c + β * Aseq ρ β m n * U ρ (M z) ≤ Aseq ρ β m (n + 1) * U ρ y) ∧
      U ρ (c0 ρ β m (Aseq ρ β m n) y) +
          β * Aseq ρ β m n * U ρ (M ((y - c0 ρ β m (Aseq ρ β m n) y) • zs)) =
        Aseq ρ β m (n + 1) * U ρ y :=
  ⟨fun _ _ hc hz hbud hMz =>
      bellman_step hρ1 hρ0 hβ (Aseq_pos hβ hm n) hm hy hbound hc hz hbud hMz,
    (bellman_attained hρ1 hβ (Aseq_pos hβ hm n) hm hy hhom hzs hq hMs).2⟩

end EZHorizon

end

#print axioms EZHorizon.bellman_step
#print axioms EZHorizon.bellman_attained
#print axioms EZHorizon.horizon_value
