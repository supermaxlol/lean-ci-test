/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import ComputeAugmentedProduction
import ComputationalOwnershipEquilibrium

/-!
# Firm optimal compute demand (Stage 1169)

Compute demand so far is household taste (Stage 1146: spending
`M_t = θ (1 - αβ) Y_t`, zero at `θ = 0`) or supplied spending (Stage 1133).
Stage 1167 made compute a productive input,
`Y = A * K ^ α * L ^ (1 - α - γ) * C ^ γ`, but no firm chose `C`. This stage
adds that choice: given the compute price `p > 0` and given `K`, `L`, the
goods firm chooses compute `C ≥ 0` to maximise

`profit C = Y A α γ K L C - p * C - rent * K - wage * L`,

with `rent`, `wage` the supplied prices of the fixed factors. Derived demand
is

`Cstar p = (γ * A * K ^ α * L ^ (1 - α - γ) / p) ^ (1 / (1 - γ))`,

for `0 < γ < 1`. No condition on `α` is needed for the demand results: `K`
and `L` are fixed here, so `A * K ^ α * L ^ (1 - α - γ)` enters only as a
positive constant. Joint choice of `K`, `L` and `C`, and clearing of the
compute price against operator supply, are later stages.

**Supplied:** price `p`, fixed factors `K`, `L`, shares `α`, `γ`,
productivity `A`, fixed-factor prices `rent`, `wage`.
**Derived:** optimal compute `Cstar`, expenditure `p * Cstar`, the output
response to price.

* `cstar_pos`, `cstar_pow`: derived demand is positive and satisfies
  `Cstar ^ (1 - γ) = γ * A * K ^ α * L ^ (1 - α - γ) / p`.
* `demand_derived`: expenditure at the optimum is exactly the compute
  share of output, `p * Cstar = γ * Y A α γ K L Cstar`. The share form is
  an optimum here, not an accounting identity.
* `marginal_at_cstar`: the Stage 1167 marginal product of compute at
  `Cstar` equals the price, `rC A α γ K L Cstar = p`.
* `profit_max`: `Cstar` is the unique global maximiser of profit over
  `C ≥ 0`, proved by weighted AM–GM (concavity of `C ^ γ`), not by a
  second-derivative argument. Every other feasible `C` earns strictly
  less.
* `optimal_iff_marginal`: for `C > 0`, `C` maximises profit over all
  feasible compute iff marginal product equals price,
  `γ * Y A α γ K L C / C = p`.
* `demand_strictAntiOn_price`, `output_strictAntiOn_price`: derived demand
  and goods output at the optimum are both strictly decreasing in `p`.
* `demand_scaling`, `price_output_tradeoff`: exact comparative statics.
  Scaling the price by `t > 0` scales demand by `t ^ (-(1 / (1 - γ)))`
  (price elasticity `-1 / (1 - γ)`); doubling `p` scales demand by
  `2 ^ (-(1 / (1 - γ)))` and output by `2 ^ (-(γ / (1 - γ)))`.
* `theta_not_needed`: at `θ = 0` Stage 1146 taste spending is zero
  (`ComputationalOwnershipEquilibrium.no_compute_demand`), yet productive
  derived demand is positive with expenditure `γ * Y`. The compute
  industry does not need compute-as-consumption to have demand.
* `demand_vanishes_high_price` (NEGATIVE): as `p → ∞`, `Cstar → 0` and
  optimal output `Y → 0` (essentiality, Stage 1167). There is no
  positive-output optimum at arbitrarily expensive compute.
* `demand_unbounded_low_price` (NEGATIVE): as `p → 0⁺`, `Cstar → ∞`.
  The firm side alone does not pin the price; supply must (clearing is a
  later stage). Firm demand by itself is not an equilibrium.

**Built on.** Stage 1167 (`ComputeAugmentedProduction.Y`, `rC`, `rC_eq`,
`output_pos` — output, marginal product and essentiality). Stage 1146
(`ComputationalOwnershipEquilibrium.no_compute_demand` — taste demand at
`θ = 0`, cited in `theta_not_needed`). Stage 1136 is the supply-side
mirror (operators choosing inputs given price); it is not imported, since
no result here cites it.

**Status: PARTIAL.** Firm derived demand, its optimality characterisation,
expenditure share, price response and both price boundaries are proved as
stated. But `K` and `L` are given, not jointly chosen; `p` is given, not
cleared against operator supply; and the resource cost of the compute the
firm buys is not netted from goods output here. This is one side of a
market, not an equilibrium.

**Not claimed.** Any equilibrium, any number about a real economy.
-/

noncomputable section
open Filter Topology Set

namespace FirmOptimalComputeDemand

/-- The positive constant `A * K ^ α * L ^ (1 - α - γ)` multiplying `C ^ γ`
in Stage 1167 output. -/
def base (A α γ K L : ℝ) : ℝ := A * K ^ α * L ^ (1 - α - γ)

/-- Firm profit at compute quantity `C`, price `p`, with `K`, `L` fixed and
fixed-factor prices `rent`, `wage` supplied. -/
def profit (A α γ K L p rent wage C : ℝ) : ℝ :=
  ComputeAugmentedProduction.Y A α γ K L C - p * C - rent * K - wage * L

/-- Derived demand for compute at price `p`. -/
def Cstar (A α γ K L p : ℝ) : ℝ :=
  (γ * base A α γ K L / p) ^ (1 / (1 - γ))

theorem base_pos (A α γ K L : ℝ) (hA : 0 < A) (hK : 0 < K) (hL : 0 < L) :
    0 < base A α γ K L :=
  mul_pos (mul_pos hA (Real.rpow_pos_of_pos hK α))
    (Real.rpow_pos_of_pos hL (1 - α - γ))

theorem cstar_pos (A α γ K L p : ℝ) (hA : 0 < A) (hK : 0 < K) (hL : 0 < L)
    (hγ : 0 < γ) (hp : 0 < p) : 0 < Cstar A α γ K L p :=
  Real.rpow_pos_of_pos
    (div_pos (mul_pos hγ (base_pos A α γ K L hA hK hL)) hp) _

theorem cstar_pow (A α γ K L p : ℝ) (hA : 0 < A) (hK : 0 < K) (hL : 0 < L)
    (hγ : 0 < γ) (hγ1 : γ < 1) (hp : 0 < p) :
    Cstar A α γ K L p ^ (1 - γ) = γ * base A α γ K L / p := by
  unfold Cstar
  rw [show (1 : ℝ) / (1 - γ) = (1 - γ)⁻¹ by rw [one_div],
    Real.rpow_inv_rpow
      (div_pos (mul_pos hγ (base_pos A α γ K L hA hK hL)) hp).le
      (sub_ne_zero.mpr (ne_of_gt hγ1))]

/-- Expenditure at the optimum is the compute share of output. -/
theorem demand_derived (A α γ K L p : ℝ) (hA : 0 < A) (hK : 0 < K)
    (hL : 0 < L) (hγ : 0 < γ) (hγ1 : γ < 1) (hp : 0 < p) :
    p * Cstar A α γ K L p
      = γ * ComputeAugmentedProduction.Y A α γ K L (Cstar A α γ K L p) := by
  set s := Cstar A α γ K L p with hs
  have hspos : 0 < s := cstar_pos A α γ K L p hA hK hL hγ hp
  have hsplit : s ^ γ * s ^ (1 - γ) = s := by
    rw [← Real.rpow_add hspos, show γ + (1 - γ) = (1 : ℝ) by ring,
      Real.rpow_one]
  have hpow := cstar_pow A α γ K L p hA hK hL hγ hγ1 hp
  have hY : ComputeAugmentedProduction.Y A α γ K L s = base A α γ K L * s ^ γ := by
    unfold ComputeAugmentedProduction.Y base
    ring
  rw [hY]
  calc p * s = p * (s ^ γ * s ^ (1 - γ)) := by rw [hsplit]
    _ = p * (s ^ γ * (γ * base A α γ K L / p)) := by rw [hpow]
    _ = γ * (base A α γ K L * s ^ γ) := by field_simp [hp.ne']

/-- Marginal product of compute at derived demand equals the price. -/
theorem marginal_at_cstar (A α γ K L p : ℝ) (hA : 0 < A) (hK : 0 < K)
    (hL : 0 < L) (hγ : 0 < γ) (hγ1 : γ < 1) (hp : 0 < p) :
    ComputeAugmentedProduction.rC A α γ K L (Cstar A α γ K L p) = p := by
  have hspos : 0 < Cstar A α γ K L p := cstar_pos A α γ K L p hA hK hL hγ hp
  rw [ComputeAugmentedProduction.rC_eq A α γ K L _ hK hL hspos,
    ← demand_derived A α γ K L p hA hK hL hγ hγ1 hp]
  rw [mul_div_assoc, div_self hspos.ne', mul_one]

/-- `Cstar` is the unique global profit maximiser over feasible compute. -/
theorem profit_max (A α γ K L p rent wage : ℝ) (hA : 0 < A) (hK : 0 < K)
    (hL : 0 < L) (hγ : 0 < γ) (hγ1 : γ < 1) (hp : 0 < p) :
    (∀ C : ℝ, 0 ≤ C →
      profit A α γ K L p rent wage C
        ≤ profit A α γ K L p rent wage (Cstar A α γ K L p)) ∧
    (∀ C : ℝ, 0 ≤ C → C ≠ Cstar A α γ K L p →
      profit A α γ K L p rent wage C
        < profit A α γ K L p rent wage (Cstar A α γ K L p)) := by
  set s := Cstar A α γ K L p with hs
  have hspos : 0 < s := cstar_pos A α γ K L p hA hK hL hγ hp
  have hb : 0 < base A α γ K L := base_pos A α γ K L hA hK hL
  have hY : ∀ C : ℝ, ComputeAugmentedProduction.Y A α γ K L C
      = base A α γ K L * C ^ γ := by
    intro C
    unfold ComputeAugmentedProduction.Y base
    ring
  have hexp := demand_derived A α γ K L p hA hK hL hγ hγ1 hp
  -- Key bound: output at any feasible `C` is at most `p * C + (1 - γ) * Y s`,
  -- strict unless `C = s`. This is weighted AM–GM at `C / s`.
  have key : ∀ C : ℝ, 0 ≤ C →
      base A α γ K L * C ^ γ ≤ p * C + (1 - γ) * (base A α γ K L * s ^ γ) ∧
      (C ≠ s → base A α γ K L * C ^ γ
        < p * C + (1 - γ) * (base A α γ K L * s ^ γ)) := by
    intro C hC
    have hsγne : s ^ γ ≠ 0 := (Real.rpow_pos_of_pos hspos γ).ne'
    have hx : 0 ≤ C / s := div_nonneg hC hspos.le
    have hle := Real.geom_mean_le_arith_mean2_weighted hγ.le
      (sub_nonneg.mpr hγ1.le) hx zero_le_one (by ring : γ + (1 - γ) = 1)
    have hlt : C ≠ s → (C / s) ^ γ * (1 : ℝ) ^ (1 - γ)
        < γ * (C / s) + (1 - γ) * 1 := by
      intro hne
      rw [Real.geom_mean_lt_arith_mean2_weighted_iff_of_pos hγ
        (sub_pos.mpr hγ1) hx zero_le_one (by ring : γ + (1 - γ) = 1)]
      intro h1
      apply hne
      have : C / s = 1 := h1
      field_simp [hspos.ne'] at this
      linarith [this]
    have hscale : ∀ z : ℝ, (C / s) ^ γ * (1 : ℝ) ^ (1 - γ) ≤ z →
        base A α γ K L * C ^ γ ≤ base A α γ K L * s ^ γ * z := by
      intro z hz
      rw [Real.one_rpow, mul_one, Real.div_rpow hC hspos.le] at hz
      have hmul := mul_le_mul_of_nonneg_left hz
        (mul_pos hb (Real.rpow_pos_of_pos hspos γ)).le
      calc base A α γ K L * C ^ γ
          = base A α γ K L * s ^ γ * (C ^ γ / s ^ γ) := by
            rw [← mul_div_assoc, eq_div_iff hsγne]; ring
        _ ≤ base A α γ K L * s ^ γ * z := hmul
    have hscale_lt : ∀ z : ℝ, (C / s) ^ γ * (1 : ℝ) ^ (1 - γ) < z →
        base A α γ K L * C ^ γ < base A α γ K L * s ^ γ * z := by
      intro z hz
      rw [Real.one_rpow, mul_one, Real.div_rpow hC hspos.le] at hz
      have hmul := mul_lt_mul_of_pos_left hz
        (mul_pos hb (Real.rpow_pos_of_pos hspos γ))
      calc base A α γ K L * C ^ γ
          = base A α γ K L * s ^ γ * (C ^ γ / s ^ γ) := by
            rw [← mul_div_assoc, eq_div_iff hsγne]; ring
        _ < base A α γ K L * s ^ γ * z := hmul
    have hrhs : base A α γ K L * s ^ γ * (γ * (C / s) + (1 - γ) * 1)
        = p * C + (1 - γ) * (base A α γ K L * s ^ γ) := by
      have hγY : γ * (base A α γ K L * s ^ γ) = p * s := by
        have hexp' : p * s = γ * (base A α γ K L * s ^ γ) := by
          rw [← hY s]
          exact hexp
        linarith [hexp']
      calc base A α γ K L * s ^ γ * (γ * (C / s) + (1 - γ) * 1)
          = (γ * (base A α γ K L * s ^ γ)) * C / s
            + (1 - γ) * (base A α γ K L * s ^ γ) := by ring
        _ = (p * s) * C / s + (1 - γ) * (base A α γ K L * s ^ γ) := by
            rw [hγY]
        _ = p * C + (1 - γ) * (base A α γ K L * s ^ γ) := by
            field_simp [hspos.ne']
    constructor
    · rw [← hrhs]
      exact hscale _ hle
    · intro hne
      rw [← hrhs]
      exact hscale_lt _ (hlt hne)
  have hprofit : ∀ C : ℝ, profit A α γ K L p rent wage C
      = base A α γ K L * C ^ γ - p * C - rent * K - wage * L := by
    intro C
    unfold profit
    rw [hY C]
  have hsval : profit A α γ K L p rent wage s
      = (1 - γ) * (base A α γ K L * s ^ γ) - rent * K - wage * L := by
    rw [hprofit s]
    have hγY : γ * (base A α γ K L * s ^ γ) = p * s := by
      have hexp' : p * s = γ * (base A α γ K L * s ^ γ) := by
        rw [← hY s]
        exact hexp
      linarith [hexp']
    linarith [hγY]
  constructor
  · intro C hC
    rw [hprofit C, hsval]
    have := (key C hC).1
    linarith
  · intro C hC hne
    rw [hprofit C, hsval]
    have := (key C hC).2 hne
    linarith

/-- Interior optimum iff marginal product equals price. -/
theorem optimal_iff_marginal (A α γ K L p rent wage C : ℝ) (hA : 0 < A)
    (hK : 0 < K) (hL : 0 < L) (hγ : 0 < γ) (hγ1 : γ < 1) (hp : 0 < p)
    (hC : 0 < C) :
    (∀ D : ℝ, 0 ≤ D → profit A α γ K L p rent wage D
        ≤ profit A α γ K L p rent wage C)
      ↔ γ * ComputeAugmentedProduction.Y A α γ K L C / C = p := by
  obtain ⟨hmax, hstrict⟩ := profit_max A α γ K L p rent wage hA hK hL hγ hγ1 hp
  constructor
  · intro hopt
    by_contra hne
    -- If the first-order condition fails then `C ≠ Cstar`, and `Cstar`
    -- earns strictly more, contradicting optimality of `C`.
    have hCne : C ≠ Cstar A α γ K L p := by
      intro hEq
      apply hne
      rw [hEq, ← demand_derived A α γ K L p hA hK hL hγ hγ1 hp]
      rw [mul_div_assoc,
        div_self (cstar_pos A α γ K L p hA hK hL hγ hp).ne', mul_one]
    have h1 := hopt (Cstar A α γ K L p)
      (cstar_pos A α γ K L p hA hK hL hγ hp).le
    have h2 := hstrict C hC.le hCne
    linarith
  · intro hfoc
    -- The first-order condition pins `C ^ (1 - γ)`, hence `C = Cstar`.
    have hb : 0 < base A α γ K L := base_pos A α γ K L hA hK hL
    have hY : ComputeAugmentedProduction.Y A α γ K L C
        = base A α γ K L * C ^ γ := by
      unfold ComputeAugmentedProduction.Y base
      ring
    have hpin : C ^ (1 - γ) = γ * base A α γ K L / p := by
      have hsplit : C ^ γ * C ^ (1 - γ) = C := by
        rw [← Real.rpow_add hC, show γ + (1 - γ) = (1 : ℝ) by ring,
          Real.rpow_one]
      rw [hY] at hfoc
      have hfoc' : γ * base A α γ K L * C ^ γ = p * C := by
        field_simp [hC.ne'] at hfoc
        linarith [hfoc]
      have hCγ : (0:ℝ) < C ^ γ := Real.rpow_pos_of_pos hC γ
      rw [eq_div_iff hp.ne']
      apply mul_right_cancel₀ hCγ.ne'
      calc C ^ (1 - γ) * p * C ^ γ = p * (C ^ γ * C ^ (1 - γ)) := by ring
        _ = p * C := by rw [hsplit]
        _ = γ * base A α γ K L * C ^ γ := hfoc'.symm
    have hEq : C = Cstar A α γ K L p := by
      unfold Cstar
      rw [← hpin, show (1 : ℝ) / (1 - γ) = (1 - γ)⁻¹ by rw [one_div],
        Real.rpow_rpow_inv hC.le (sub_ne_zero.mpr (ne_of_gt hγ1))]
    rw [hEq]
    exact hmax

theorem demand_strictAntiOn_price (A α γ K L : ℝ) (hA : 0 < A) (hK : 0 < K)
    (hL : 0 < L) (hγ : 0 < γ) (hγ1 : γ < 1) :
    StrictAntiOn (fun p => Cstar A α γ K L p) (Ioi 0) := by
  intro p hp q hq hpq
  have hb : 0 < base A α γ K L := base_pos A α γ K L hA hK hL
  have hnum : 0 < γ * base A α γ K L := mul_pos hγ hb
  have hdiv : γ * base A α γ K L / q < γ * base A α γ K L / p :=
    div_lt_div_of_pos_left hnum (mem_Ioi.mp hp) hpq
  unfold Cstar
  exact Real.rpow_lt_rpow (div_pos hnum (mem_Ioi.mp hq)).le hdiv
    (by positivity : (0:ℝ) < 1 / (1 - γ))

theorem output_strictAntiOn_price (A α γ K L : ℝ) (hA : 0 < A) (hK : 0 < K)
    (hL : 0 < L) (hγ : 0 < γ) (hγ1 : γ < 1) :
    StrictAntiOn
      (fun p => ComputeAugmentedProduction.Y A α γ K L (Cstar A α γ K L p))
      (Ioi 0) := by
  intro p hp q hq hpq
  have hdem := demand_strictAntiOn_price A α γ K L hA hK hL hγ hγ1 hp hq hpq
  have hb : 0 < base A α γ K L := base_pos A α γ K L hA hK hL
  have hY : ∀ C : ℝ, ComputeAugmentedProduction.Y A α γ K L C
      = base A α γ K L * C ^ γ := by
    intro C
    unfold ComputeAugmentedProduction.Y base
    ring
  simp only [hY]
  apply mul_lt_mul_of_pos_left _ hb
  exact Real.rpow_lt_rpow
    (cstar_pos A α γ K L q hA hK hL hγ (mem_Ioi.mp hq)).le hdem hγ

/-- Exact scaling: price elasticity of derived demand is `-1 / (1 - γ)`. -/
theorem demand_scaling (A α γ K L p t : ℝ) (hA : 0 < A) (hK : 0 < K)
    (hL : 0 < L) (hγ : 0 < γ) (hp : 0 < p) (ht : 0 < t) :
    Cstar A α γ K L (t * p)
      = t ^ (-(1 / (1 - γ))) * Cstar A α γ K L p := by
  have hb : 0 < base A α γ K L := base_pos A α γ K L hA hK hL
  have hnum : 0 < γ * base A α γ K L := mul_pos hγ hb
  unfold Cstar
  have harg : γ * base A α γ K L / (t * p)
      = t⁻¹ * (γ * base A α γ K L / p) := by field_simp [ht.ne', hp.ne']
  rw [harg, Real.mul_rpow (inv_nonneg.mpr ht.le) (div_pos hnum hp).le,
    Real.inv_rpow ht.le, Real.rpow_neg ht.le]

/-- Doubling the price: exact demand and output responses. -/
theorem price_output_tradeoff (A α γ K L p : ℝ) (hA : 0 < A) (hK : 0 < K)
    (hL : 0 < L) (hγ : 0 < γ) (hγ1 : γ < 1) (hp : 0 < p) :
    Cstar A α γ K L (2 * p)
        = (2:ℝ) ^ (-(1 / (1 - γ))) * Cstar A α γ K L p ∧
      ComputeAugmentedProduction.Y A α γ K L (Cstar A α γ K L (2 * p))
        = (2:ℝ) ^ (-(γ / (1 - γ)))
          * ComputeAugmentedProduction.Y A α γ K L (Cstar A α γ K L p) := by
  have hdem := demand_scaling A α γ K L p 2 hA hK hL hγ hp (by norm_num)
  refine ⟨hdem, ?_⟩
  have hY : ∀ C : ℝ, ComputeAugmentedProduction.Y A α γ K L C
      = base A α γ K L * C ^ γ := by
    intro C
    unfold ComputeAugmentedProduction.Y base
    ring
  have hspos : 0 < Cstar A α γ K L p := cstar_pos A α γ K L p hA hK hL hγ hp
  have hexp : ((2:ℝ) ^ (-(1 / (1 - γ)))) ^ γ = (2:ℝ) ^ (-(γ / (1 - γ))) := by
    rw [← Real.rpow_mul (by norm_num : (0:ℝ) ≤ 2)]
    congr 1
    field_simp [(sub_ne_zero.mpr (ne_of_gt hγ1))]
  rw [hY, hY, hdem, Real.mul_rpow (Real.rpow_pos_of_pos (by norm_num) _).le
    hspos.le, hexp]
  ring

/-- Productive demand survives `θ = 0`: taste spending is zero, derived
demand is not. -/
theorem theta_not_needed {ι : Type*} [Fintype ι] (A α β K0 : ℝ)
    (hA : 0 < A) (hα : 0 < α) (hβ : 0 < β) (hK0 : 0 < K0)
    (h : JointHouseholdSaving.Households ι K0) (t : ℕ)
    (Af αf γ K L p : ℝ) (hAf : 0 < Af) (hK : 0 < K) (hL : 0 < L)
    (hγ : 0 < γ) (hγ1 : γ < 1) (hp : 0 < p) :
    ComputationalOwnershipEquilibrium.M A α β K0 0 h t = 0 ∧
      0 < Cstar Af αf γ K L p ∧
      p * Cstar Af αf γ K L p
        = γ * ComputeAugmentedProduction.Y Af αf γ K L (Cstar Af αf γ K L p) :=
  ⟨ComputationalOwnershipEquilibrium.no_compute_demand hA hα hβ hK0 h t,
    cstar_pos Af αf γ K L p hAf hK hL hγ hp,
    demand_derived Af αf γ K L p hAf hK hL hγ hγ1 hp⟩

/-- **NEGATIVE: demand and optimal output vanish at high price.** -/
theorem demand_vanishes_high_price (A α γ K L : ℝ) (hA : 0 < A) (hK : 0 < K)
    (hL : 0 < L) (hγ : 0 < γ) (hγ1 : γ < 1) :
    Tendsto (fun p => Cstar A α γ K L p) atTop (𝓝 0) ∧
      Tendsto (fun p =>
        ComputeAugmentedProduction.Y A α γ K L (Cstar A α γ K L p))
        atTop (𝓝 0) := by
  have hb : 0 < base A α γ K L := base_pos A α γ K L hA hK hL
  have hnum : 0 < γ * base A α γ K L := mul_pos hγ hb
  have he : (0:ℝ) < 1 / (1 - γ) := by positivity
  have hform : ∀ p : ℝ, 0 < p → Cstar A α γ K L p
      = (γ * base A α γ K L) ^ (1 / (1 - γ)) * p ^ (-(1 / (1 - γ))) := by
    intro p hp
    unfold Cstar
    rw [Real.div_rpow hnum.le hp.le, Real.rpow_neg hp.le]
    exact div_eq_mul_inv _ _
  have hdem : Tendsto (fun p => Cstar A α γ K L p) atTop (𝓝 0) := by
    have h := (tendsto_rpow_neg_atTop he).const_mul
      ((γ * base A α γ K L) ^ (1 / (1 - γ)))
    rw [mul_zero] at h
    refine h.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with p hp
    exact (hform p hp).symm
  refine ⟨hdem, ?_⟩
  have hY : ∀ C : ℝ, ComputeAugmentedProduction.Y A α γ K L C
      = base A α γ K L * C ^ γ := by
    intro C
    unfold ComputeAugmentedProduction.Y base
    ring
  have hcont : Tendsto (fun C : ℝ => base A α γ K L * C ^ γ) (𝓝 0) (𝓝 0) := by
    have h := (Real.continuousAt_rpow_const 0 γ (Or.inr hγ.le)).tendsto
    rw [Real.zero_rpow hγ.ne'] at h
    have h2 := h.const_mul (base A α γ K L)
    rwa [mul_zero] at h2
  have hcomp := hcont.comp hdem
  refine hcomp.congr (fun p => ?_)
  simp only [Function.comp_apply, hY]

/-- **NEGATIVE: demand is unbounded at low price.** The firm side alone
does not pin the price. -/
theorem demand_unbounded_low_price (A α γ K L : ℝ) (hA : 0 < A) (hK : 0 < K)
    (hL : 0 < L) (hγ : 0 < γ) (hγ1 : γ < 1) :
    Tendsto (fun p => Cstar A α γ K L p) (𝓝[>] 0) atTop := by
  have hb : 0 < base A α γ K L := base_pos A α γ K L hA hK hL
  have hnum : 0 < γ * base A α γ K L := mul_pos hγ hb
  have he : (0:ℝ) < 1 / (1 - γ) := by positivity
  have hform : ∀ p : ℝ, 0 < p → Cstar A α γ K L p
      = (γ * base A α γ K L) ^ (1 / (1 - γ)) * p ^ (-(1 / (1 - γ))) := by
    intro p hp
    unfold Cstar
    rw [Real.div_rpow hnum.le hp.le, Real.rpow_neg hp.le]
    exact div_eq_mul_inv _ _
  have h := (tendsto_rpow_neg_nhdsGT_zero (y := -(1 / (1 - γ)))
      (neg_lt_zero.mpr he)).const_mul_atTop
      (Real.rpow_pos_of_pos hnum (1 / (1 - γ)))
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with p hp
  exact (hform p (mem_Ioi.mp hp)).symm

end FirmOptimalComputeDemand

#print axioms FirmOptimalComputeDemand.base_pos
#print axioms FirmOptimalComputeDemand.cstar_pos
#print axioms FirmOptimalComputeDemand.cstar_pow
#print axioms FirmOptimalComputeDemand.demand_derived
#print axioms FirmOptimalComputeDemand.marginal_at_cstar
#print axioms FirmOptimalComputeDemand.profit_max
#print axioms FirmOptimalComputeDemand.optimal_iff_marginal
#print axioms FirmOptimalComputeDemand.demand_strictAntiOn_price
#print axioms FirmOptimalComputeDemand.output_strictAntiOn_price
#print axioms FirmOptimalComputeDemand.demand_scaling
#print axioms FirmOptimalComputeDemand.price_output_tradeoff
#print axioms FirmOptimalComputeDemand.theta_not_needed
#print axioms FirmOptimalComputeDemand.demand_vanishes_high_price
#print axioms FirmOptimalComputeDemand.demand_unbounded_low_price
