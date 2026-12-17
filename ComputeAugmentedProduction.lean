/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed

**Batch F hollow audit.** PROVED for the production function objective only. Factor quantities are supplied parameters. No quantity choice or clearing is proved.

-/
import FactorPrices

/-!
# Compute-augmented production (Stage 1167)

Through Stage 1166 compute is a consumption/spending good (Stage 1146's taste
share `θ`) or a standalone industry. Goods production
`FactorPrices.output A α K L = A * K ^ α * L ^ (1 - α)` has no compute
argument. This stage opens Wave 3: compute becomes a productive input,

`Y = A * K ^ α * L ^ (1 - α - γ) * C ^ γ`,

with `0 < α`, `0 < γ` and `α + γ < 1`, so the three exponents `α`,
`1 - α - γ` and `γ` are positive and sum to one. Here `C` is dispatched
serviceable compute (the Stage 1151 quantity), not installed stock; the
identification of `C` with a dated dispatch path is for the clearing stages
that follow, not this one.

**Supplied:** productivity `A`, shares `α` and `γ`, factor quantities
`K`, `L`, `C`. **Derived:** output, the three marginal products, the Euler
factor split.

* `output_pos`: output is positive at positive factor quantities.
* `homogeneous`: constant returns in `(K, L, C)` jointly,
  `Y (cK) (cL) (cC) = c * Y K L C` for `c > 0`.
* `prices_pos`: the three marginal products `rentC`, `wageC`, `rC` are
  positive.
* `factor_shares`: paying each factor its marginal product gives it exactly
  its exponent share of output: `rentC * K = α * Y`,
  `wageC * L = (1 - α - γ) * Y`, `rC * C = γ * Y`. In particular the
  compute rental price satisfies `rC = γ * Y / C` (`rC_eq`).
* `euler_augmented`: `rentC * K + wageC * L + rC * C = Y`. Paying each
  factor its marginal product uses all output, extending
  `FactorPrices.euler`; the shares re-split, they do not stack.
* `euler_augmented_extends_factor_prices` (composition with Stage
  1005): at shared `A`, `α`, `K`, `L`, `C` with `0 < α`, `0 < γ`
  and `α + γ < 1`, the three-factor Euler identity and positive
  three-factor prices hold, and at the `γ = 0` boundary `rentC`
  and `wageC` are exactly `FactorPrices.rent` and
  `FactorPrices.wage`, `rC` is zero, and both Euler identities
  exhaust the same output: the augmented payments at `γ = 0` and
  the two-factor payments of `FactorPrices.euler` each sum to
  `FactorPrices.output A α K L`, with two-factor prices positive
  by `FactorPrices.prices_pos`. The earlier theorems are applied,
  not merely named.
* `hasDerivAt_K`, `hasDerivAt_L`, `hasDerivAt_C`: the marginal products are
  the partial derivatives of output, by the `FactorPrices` pattern.
* `rC_strictAntiOn_C`: the marginal product of compute falls strictly as
  compute rises, other factors fixed.
* `recovers_factor_prices`: at `γ = 0` (and `C > 0`) output is exactly
  `FactorPrices.output A α K L`. The two-factor economy is the `γ = 0`
  boundary, stated as an identity, not a limit.
* `no_compute_no_output` (NEGATIVE): with `γ > 0`, `C = 0` gives `Y = 0`
  while the two-factor output at the same `K`, `L` is positive. Essential
  compute means the pre-1167 economy is not a special case at `C = 0`, only
  at `γ = 0`; compute is not a pure add-on to Stage 1131 output.
  `shares_must_resplit` makes the same point on the payment side: the wage
  bill is `(1 - α - γ) * Y`, strictly below the two-factor share
  `(1 - α) * Y`, so any claim that factor payments carry over unchanged
  once compute is productive is false: equilibrium must be re-solved.

**Built on.** Stage 1005 (`FactorPrices.output`, applied in
`recovers_factor_prices` and `no_compute_no_output`;
`FactorPrices.euler` and `FactorPrices.prices_pos`, applied in
`euler_augmented_extends_factor_prices` at the same `A`, `α`, `K`,
`L` as the augmented identity). The two-factor `homogeneous`,
`hasDerivAt_K` and `hasDerivAt_L` are the pattern for the
three-factor proofs here; they are not cited as dependence. The economy compute
enters is Stage 1131's; the stock behind `C` is Stage 1147's, dispatched
per Stage 1151. Neither is imported: no result here cites them, and the
dated identification belongs to later stages.

**Status: PROVED. Production function objective only. Quantities are supplied parameters. No quantity is chosen. No clearing is proved. Net output is Stage 1168.
homogeneity, marginal products, Euler split, recovery boundary and
essentiality boundary are proved as stated. Equilibrium is not claimed:
no factor quantity is chosen, no price clears, and the resource cost of
compute is not deducted from goods output (Stage 1168). Cobb–Douglas
essentiality of compute is a modelling choice, flagged as such; relaxing
it is a substitution question for later stages, not settled here.

**Not claimed.** Any equilibrium, any number about a real economy.
-/

noncomputable section
open Set

namespace ComputeAugmentedProduction

/-- Goods output with compute as a productive input:
`Y = A * K ^ α * L ^ (1 - α - γ) * C ^ γ`. -/
def Y (A α γ K L C : ℝ) : ℝ := A * K ^ α * L ^ (1 - α - γ) * C ^ γ

/-- The rent: marginal product of goods capital. -/
def rentC (A α γ K L C : ℝ) : ℝ := α * A * K ^ (α - 1) * L ^ (1 - α - γ) * C ^ γ

/-- The wage: marginal product of labour. -/
def wageC (A α γ K L C : ℝ) : ℝ := (1 - α - γ) * A * K ^ α * L ^ (-α - γ) * C ^ γ

/-- The compute rental price: marginal product of compute. -/
def rC (A α γ K L C : ℝ) : ℝ := γ * A * K ^ α * L ^ (1 - α - γ) * C ^ (γ - 1)

theorem output_pos (A α γ K L C : ℝ) (hA : 0 < A) (hK : 0 < K) (hL : 0 < L)
    (hC : 0 < C) : 0 < Y A α γ K L C := by
  unfold Y
  exact mul_pos (mul_pos (mul_pos hA (Real.rpow_pos_of_pos hK α))
    (Real.rpow_pos_of_pos hL (1 - α - γ))) (Real.rpow_pos_of_pos hC γ)

theorem homogeneous (A α γ K L C c : ℝ) (hc : 0 < c) (hK : 0 < K) (hL : 0 < L)
    (hC : 0 < C) :
    Y A α γ (c * K) (c * L) (c * C) = c * Y A α γ K L C := by
  have hprod : c ^ α * c ^ (1 - α - γ) * c ^ γ = c := by
    rw [← Real.rpow_add hc, ← Real.rpow_add hc,
      show α + (1 - α - γ) + γ = (1 : ℝ) by ring, Real.rpow_one]
  unfold Y
  rw [Real.mul_rpow hc.le hK.le, Real.mul_rpow hc.le hL.le,
    Real.mul_rpow hc.le hC.le]
  calc A * (c ^ α * K ^ α) * (c ^ (1 - α - γ) * L ^ (1 - α - γ)) * (c ^ γ * C ^ γ)
      = (c ^ α * c ^ (1 - α - γ) * c ^ γ) * (A * K ^ α * L ^ (1 - α - γ) * C ^ γ) := by
        ring
    _ = c * (A * K ^ α * L ^ (1 - α - γ) * C ^ γ) := by rw [hprod]

theorem prices_pos (A α γ K L C : ℝ) (hα : 0 < α) (hγ : 0 < γ)
    (hαγ : α + γ < 1) (hA : 0 < A) (hK : 0 < K) (hL : 0 < L) (hC : 0 < C) :
    0 < rentC A α γ K L C ∧ 0 < wageC A α γ K L C ∧ 0 < rC A α γ K L C := by
  have hlab : 0 < 1 - α - γ := by linarith
  refine ⟨?_, ?_, ?_⟩
  · unfold rentC
    exact mul_pos (mul_pos (mul_pos (mul_pos hα hA)
      (Real.rpow_pos_of_pos hK (α - 1))) (Real.rpow_pos_of_pos hL (1 - α - γ)))
      (Real.rpow_pos_of_pos hC γ)
  · unfold wageC
    exact mul_pos (mul_pos (mul_pos (mul_pos hlab hA)
      (Real.rpow_pos_of_pos hK α)) (Real.rpow_pos_of_pos hL (-α - γ)))
      (Real.rpow_pos_of_pos hC γ)
  · unfold rC
    exact mul_pos (mul_pos (mul_pos (mul_pos hγ hA)
      (Real.rpow_pos_of_pos hK α)) (Real.rpow_pos_of_pos hL (1 - α - γ)))
      (Real.rpow_pos_of_pos hC (γ - 1))

theorem factor_shares (A α γ K L C : ℝ) (hK : 0 < K) (hL : 0 < L) (hC : 0 < C) :
    rentC A α γ K L C * K = α * Y A α γ K L C ∧
    wageC A α γ K L C * L = (1 - α - γ) * Y A α γ K L C ∧
    rC A α γ K L C * C = γ * Y A α γ K L C := by
  have hK' : K ^ (α - 1) * K = K ^ α := by
    rw [Real.rpow_sub_one hK.ne', div_mul_cancel₀ _ hK.ne']
  have hL' : L ^ (-α - γ) * L = L ^ (1 - α - γ) := by
    rw [← Real.rpow_add_one hL.ne']
    congr 1
    ring
  have hC' : C ^ (γ - 1) * C = C ^ γ := by
    rw [Real.rpow_sub_one hC.ne', div_mul_cancel₀ _ hC.ne']
  refine ⟨?_, ?_, ?_⟩
  · unfold rentC Y
    calc α * A * K ^ (α - 1) * L ^ (1 - α - γ) * C ^ γ * K
        = α * (A * (K ^ (α - 1) * K) * L ^ (1 - α - γ) * C ^ γ) := by ring
      _ = α * (A * K ^ α * L ^ (1 - α - γ) * C ^ γ) := by rw [hK']
  · unfold wageC Y
    calc (1 - α - γ) * A * K ^ α * L ^ (-α - γ) * C ^ γ * L
        = (1 - α - γ) * (A * K ^ α * (L ^ (-α - γ) * L) * C ^ γ) := by ring
      _ = (1 - α - γ) * (A * K ^ α * L ^ (1 - α - γ) * C ^ γ) := by rw [hL']
  · unfold rC Y
    calc γ * A * K ^ α * L ^ (1 - α - γ) * C ^ (γ - 1) * C
        = γ * (A * K ^ α * L ^ (1 - α - γ) * (C ^ (γ - 1) * C)) := by ring
      _ = γ * (A * K ^ α * L ^ (1 - α - γ) * C ^ γ) := by rw [hC']

/-- The compute rental price in share form: `rC = γ * Y / C`. -/
theorem rC_eq (A α γ K L C : ℝ) (hK : 0 < K) (hL : 0 < L) (hC : 0 < C) :
    rC A α γ K L C = γ * Y A α γ K L C / C := by
  rw [eq_div_iff hC.ne']
  exact (factor_shares A α γ K L C hK hL hC).2.2

theorem euler_augmented (A α γ K L C : ℝ) (hK : 0 < K) (hL : 0 < L) (hC : 0 < C) :
    rentC A α γ K L C * K + wageC A α γ K L C * L + rC A α γ K L C * C
      = Y A α γ K L C := by
  obtain ⟨h1, h2, h3⟩ := factor_shares A α γ K L C hK hL hC
  rw [h1, h2, h3]
  ring

theorem hasDerivAt_K (A α γ K L C : ℝ) (hK : 0 < K) :
    HasDerivAt (fun x => Y A α γ x L C) (rentC A α γ K L C) K := by
  have h := (((Real.hasDerivAt_rpow_const (p := α) (Or.inl hK.ne')).const_mul A).mul_const
    (L ^ (1 - α - γ))).mul_const (C ^ γ)
  unfold Y rentC
  exact h.congr_deriv (by ring)

theorem hasDerivAt_L (A α γ K L C : ℝ) (hL : 0 < L) :
    HasDerivAt (fun x => Y A α γ K x C) (wageC A α γ K L C) L := by
  have h := ((Real.hasDerivAt_rpow_const (p := 1 - α - γ)
    (Or.inl hL.ne')).const_mul (A * K ^ α)).mul_const (C ^ γ)
  rw [show (1 : ℝ) - α - γ - 1 = -α - γ by ring] at h
  unfold Y wageC
  exact h.congr_deriv (by ring)

theorem hasDerivAt_C (A α γ K L C : ℝ) (hC : 0 < C) :
    HasDerivAt (fun x => Y A α γ K L x) (rC A α γ K L C) C := by
  have h := (Real.hasDerivAt_rpow_const (p := γ) (Or.inl hC.ne')).const_mul
    (A * K ^ α * L ^ (1 - α - γ))
  unfold Y rC
  exact h.congr_deriv (by ring)

theorem rC_strictAntiOn_C (A α γ K L : ℝ) (hα : 0 < α) (hγ : 0 < γ)
    (hαγ : α + γ < 1) (hA : 0 < A) (hK : 0 < K) (hL : 0 < L) :
    StrictAntiOn (fun C => rC A α γ K L C) (Ioi 0) := by
  intro a ha b _ hab
  have hc : 0 < γ * A * K ^ α * L ^ (1 - α - γ) :=
    mul_pos (mul_pos (mul_pos hγ hA) (Real.rpow_pos_of_pos hK α))
      (Real.rpow_pos_of_pos hL (1 - α - γ))
  have hp : b ^ (γ - 1) < a ^ (γ - 1) :=
    Real.rpow_lt_rpow_of_neg (Set.mem_Ioi.mp ha) hab (by linarith)
  show γ * A * K ^ α * L ^ (1 - α - γ) * b ^ (γ - 1)
      < γ * A * K ^ α * L ^ (1 - α - γ) * a ^ (γ - 1)
  exact mul_lt_mul_of_pos_left hp hc

theorem recovers_factor_prices (A α K L C : ℝ) (_hC : 0 < C) :
    Y A α 0 K L C = FactorPrices.output A α K L := by
  unfold Y FactorPrices.output
  simp

/-- **Composition with Stage 1005: the augmented Euler identity
extends the two-factor one.** At shared `A`, `α`, `K`, `L`, `C`
with `0 < α`, `0 < γ`, `α + γ < 1` and positive quantities, the
three-factor payments exhaust `Y` and all three prices are
positive. At the `γ = 0` boundary the augmented rent and wage are
exactly `FactorPrices.rent` and `FactorPrices.wage`, the compute
price is zero, the augmented payments exhaust
`FactorPrices.output A α K L` (through `euler_augmented` at
`γ = 0` and `recovers_factor_prices`), and the two-factor payments
exhaust that same output by `FactorPrices.euler` itself, with
positive two-factor prices by `FactorPrices.prices_pos`. The
hypotheses are satisfiable, for example `A = K = L = C = 1` with
`α = γ = 1 / 4`. Quantities remain supplied; no clearing is
claimed. -/
theorem euler_augmented_extends_factor_prices (A α γ K L C : ℝ)
    (hα : 0 < α) (hγ : 0 < γ) (hαγ : α + γ < 1) (hA : 0 < A)
    (hK : 0 < K) (hL : 0 < L) (hC : 0 < C) :
    rentC A α γ K L C * K + wageC A α γ K L C * L
        + rC A α γ K L C * C = Y A α γ K L C ∧
    rentC A α 0 K L C = FactorPrices.rent A α K L ∧
    wageC A α 0 K L C = FactorPrices.wage A α K L ∧
    rC A α 0 K L C = 0 ∧
    rentC A α 0 K L C * K + wageC A α 0 K L C * L
        + rC A α 0 K L C * C = FactorPrices.output A α K L ∧
    FactorPrices.wage A α K L * L + FactorPrices.rent A α K L * K
        = FactorPrices.output A α K L ∧
    0 < FactorPrices.wage A α K L ∧ 0 < FactorPrices.rent A α K L ∧
    0 < rentC A α γ K L C ∧ 0 < wageC A α γ K L C
      ∧ 0 < rC A α γ K L C := by
  have hα1 : α < 1 := by linarith
  have hboundary :=
    euler_augmented A α 0 K L C hK hL hC
  rw [recovers_factor_prices A α K L C hC] at hboundary
  refine ⟨euler_augmented A α γ K L C hK hL hC, ?_, ?_, ?_,
    hboundary, FactorPrices.euler A α K L hK hL,
    (FactorPrices.prices_pos A α K L hα hα1 hA hK hL).1,
    (FactorPrices.prices_pos A α K L hα hα1 hA hK hL).2,
    prices_pos A α γ K L C hα hγ hαγ hA hK hL hC⟩
  · unfold rentC FactorPrices.rent
    simp
  · unfold wageC FactorPrices.wage
    simp
  · unfold rC
    simp

theorem no_compute_no_output (A α γ K L : ℝ) (hγ : 0 < γ) (hA : 0 < A)
    (hK : 0 < K) (hL : 0 < L) :
    Y A α γ K L 0 = 0 ∧ 0 < FactorPrices.output A α K L ∧
      Y A α γ K L 0 ≠ FactorPrices.output A α K L := by
  have hY : Y A α γ K L 0 = 0 := by
    unfold Y
    simp [Real.zero_rpow hγ.ne']
  have hout : 0 < FactorPrices.output A α K L := by
    unfold FactorPrices.output
    exact mul_pos (mul_pos hA (Real.rpow_pos_of_pos hK α))
      (Real.rpow_pos_of_pos hL (1 - α))
  exact ⟨hY, hout, by rw [hY]; exact ne_of_lt hout⟩

theorem shares_must_resplit (A α γ K L C : ℝ) (hγ : 0 < γ) (hA : 0 < A)
    (hK : 0 < K) (hL : 0 < L) (hC : 0 < C) :
    wageC A α γ K L C * L < (1 - α) * Y A α γ K L C ∧
    0 < rC A α γ K L C * C := by
  obtain ⟨-, h2, h3⟩ := factor_shares A α γ K L C hK hL hC
  have hY : 0 < Y A α γ K L C := output_pos A α γ K L C hA hK hL hC
  constructor
  · rw [h2]
    have : (1 - α - γ) * Y A α γ K L C < (1 - α) * Y A α γ K L C := by
      apply mul_lt_mul_of_pos_right _ hY
      linarith
    exact this
  · rw [h3]
    exact mul_pos hγ hY

end ComputeAugmentedProduction

#print axioms ComputeAugmentedProduction.output_pos
#print axioms ComputeAugmentedProduction.homogeneous
#print axioms ComputeAugmentedProduction.prices_pos
#print axioms ComputeAugmentedProduction.factor_shares
#print axioms ComputeAugmentedProduction.rC_eq
#print axioms ComputeAugmentedProduction.euler_augmented
#print axioms ComputeAugmentedProduction.euler_augmented_extends_factor_prices
#print axioms ComputeAugmentedProduction.hasDerivAt_K
#print axioms ComputeAugmentedProduction.hasDerivAt_L
#print axioms ComputeAugmentedProduction.hasDerivAt_C
#print axioms ComputeAugmentedProduction.rC_strictAntiOn_C
#print axioms ComputeAugmentedProduction.recovers_factor_prices
#print axioms ComputeAugmentedProduction.no_compute_no_output
#print axioms ComputeAugmentedProduction.shares_must_resplit
