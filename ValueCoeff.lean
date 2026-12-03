import EZHorizon

/-! Stage 719 (draft): closed form of the value coefficient (694/695's open item, non-reactive case).

676/694 define the value coefficient by the recursion `A_0 = 1`, `A_{n+1} = (1 + κ(β A_n, ρ, m))^{1−ρ}`
(`EZHorizon.Aseq`), with `κ(γ, ρ, m) = (γ m^ρ)^{1/(1−ρ)}`. With a constant best certainty-equivalent return `m`:

(i)   `kap_split`: `κ(β B^{1−ρ}, ρ, m) = a · B` with `a = (β m^ρ)^{1/(1−ρ)}`, the effective discount factor.
(ii)  `Aseq_closed`: `A_n = (1 + a + a² + … + aⁿ)^{1−ρ}`.
(iii) `c0_closed`: with `n` periods of continuation, optimal consumption out of wealth `y` is
      `y / (1 + a + … + a^{n+1})`: the familiar finite-horizon annuity share. As `n → ∞` and `a < 1` it tends to
      `(1 − a) y`.

This holds for every `ρ < 1`, including the log case `ρ = 0` (then `a = β`, the share is `1/(1+β+…+β^{n+1})`).

Under reaction (695) the coefficient depends on the environment state `e`, and wealth drops out of the Bellman
equation (695 `best_scale`), so `C(n, e)` solves a recursion on `(n, e)` alone: PROVED ON PAPER from 695. A closed
form for general reaction stays OPEN.
Status: PROVED ON PAPER, Lean draft not yet compiled. 
Update 2026-12-02: closed by later stages: value coefficient: dated, Markov, ρ≠0 limit (725, 733, 741).
-/
noncomputable section
open Finset Filter Topology

namespace ValueCoeff
open EISBox EZHorizon

variable {ρ β m : ℝ}

/-- The effective discount factor. -/
def aeff (ρ β m : ℝ) : ℝ := (β * m ^ ρ) ^ (1 / (1 - ρ))

lemma aeff_nonneg (hβ : 0 < β) (hm : 0 < m) : 0 ≤ aeff ρ β m :=
  Real.rpow_nonneg (mul_pos hβ (Real.rpow_pos_of_pos hm ρ)).le _

/-- (i) The continuation term is linear in the root coefficient. -/
lemma kap_split (hρ1 : ρ < 1) (hβ : 0 < β) (hm : 0 < m) {B : ℝ} (hB : 0 ≤ B) :
    kap (β * B ^ (1 - ρ)) ρ m = aeff ρ β m * B := by
  unfold kap aeff
  rw [show β * B ^ (1 - ρ) * m ^ ρ = (β * m ^ ρ) * B ^ (1 - ρ) by ring,
    Real.mul_rpow (mul_pos hβ (Real.rpow_pos_of_pos hm ρ)).le (Real.rpow_nonneg hB _),
    ← Real.rpow_mul hB, mul_one_div_cancel (by linarith : (1 - ρ) ≠ 0), Real.rpow_one]

lemma geom_succ (a : ℝ) (n : ℕ) :
    ∑ k ∈ range (n + 1 + 1), a ^ k = 1 + a * ∑ k ∈ range (n + 1), a ^ k := by
  rw [sum_range_succ', mul_sum]
  simp only [pow_succ', pow_zero]
  ring

/-- (ii) Closed form of the value coefficient. -/
theorem Aseq_closed (hρ1 : ρ < 1) (hβ : 0 < β) (hm : 0 < m) (n : ℕ) :
    Aseq ρ β m n = (∑ k ∈ range (n + 1), aeff ρ β m ^ k) ^ (1 - ρ) := by
  have ha := aeff_nonneg (ρ := ρ) hβ hm
  induction n with
  | zero => show (1 : ℝ) = _; simp
  | succ n ih =>
    show nextA ρ β m (Aseq ρ β m n) = _
    rw [ih]
    unfold nextA
    rw [kap_split hρ1 hβ hm (sum_nonneg fun k _ => pow_nonneg ha k), geom_succ]

/-- (iii) Optimal consumption share in closed form. -/
theorem c0_closed (hρ1 : ρ < 1) (hβ : 0 < β) (hm : 0 < m) (n : ℕ) (y : ℝ) :
    c0 ρ β m (Aseq ρ β m n) y = y / ∑ k ∈ range (n + 1 + 1), aeff ρ β m ^ k := by
  have ha := aeff_nonneg (ρ := ρ) hβ hm
  unfold c0
  rw [Aseq_closed hρ1 hβ hm, kap_split hρ1 hβ hm (sum_nonneg fun k _ => pow_nonneg ha k), geom_succ]

/-- (iii) Infinite-horizon limit: with `a < 1` the consumption share tends to `1 − a`. -/
theorem c0_limit (hρ1 : ρ < 1) (hβ : 0 < β) (hm : 0 < m) (ha1 : aeff ρ β m < 1) (y : ℝ) :
    Tendsto (fun n => c0 ρ β m (Aseq ρ β m n) y) atTop (𝓝 ((1 - aeff ρ β m) * y)) := by
  have ha := aeff_nonneg (ρ := ρ) hβ hm
  have h := (hasSum_geometric_of_lt_one ha ha1).tendsto_sum_nat
  have hs : Tendsto (fun n => ∑ k ∈ range (n + 1 + 1), aeff ρ β m ^ k) atTop (𝓝 (1 - aeff ρ β m)⁻¹) :=
    (tendsto_add_atTop_iff_nat 2).2 h
  have hinv := hs.inv₀ (inv_ne_zero (by linarith : (1 - aeff ρ β m) ≠ 0))
  rw [inv_inv] at hinv
  rw [show (1 - aeff ρ β m) * y = y * (1 - aeff ρ β m) by ring]
  refine (hinv.const_mul y).congr fun n => ?_
  rw [c0_closed hρ1 hβ hm, div_eq_mul_inv]

end ValueCoeff

end

#print axioms ValueCoeff.Aseq_closed
#print axioms ValueCoeff.c0_closed
#print axioms ValueCoeff.c0_limit
