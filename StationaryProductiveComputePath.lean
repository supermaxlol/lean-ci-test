/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import JointGoodsLabourComputeClearing
import EndogenousStationaryGE
import ComputeCapitalTransition
import ComputeReplacementPolicy

/-!
# Stationary productive-compute path (Stage 1175)

Stage 1174 cleared goods, labour and compute at one date, conditional
on household compute spending agreeing with derived firm demand,
`Mh = γ * Y`. This stage closes that equation across dates: a positive
stationary state `(K*, C*, Y*)` at which joint clearing holds, goods
capital is reproduced by the Stage 1130 saving rule applied to output
net of compute's resource cost, and compute capital is reproduced by
replacement investment. The production function is the Cobb–Douglas
form of Stage 1167, `Y = A * K ^ α * L ^ (1 - α - γ) * C ^ γ` with
`L = 1`, chosen over a general `F` so the stationary state is explicit
like Stage 1131's `Ks`, not a fixed-point existence statement; general
`F` is deferred and overlaps Stage 1244's territory.

**Convention, fixed here once.** Household compute spending at the
stationary state is compute's Euler share, `Mh = γ * Y*`, and it is
exactly the resource bill: price equals unit cost `uc` and
`uc * C* = γ * Y*` (Stage 1171 `resource_cost_identity_of_supplied_prices`). Hardware
replacement is funded separately from saving and retained cash (Stage
1173), at cash cost `ph * I*` for `I*` units; the share `lam` of
compute spending allocated to hardware in Stage 1147's accounting is
retained as the rule `I* = lam * (γ * Y*) / ph`, so the compute stock
that reproduces itself is `Kc* = I* / δtot`. Goods investment is
`K* = α * β * (1 - γ) * Y*`: the Stage 1130 saving share `α * β`
applied to output net of the resource bill `(1 - γ) * Y*`, under full
depreciation.

**Supplied:** productivity `A`, shares `α`, `γ`, patience `β`, unit
cost `uc` (with input prices `q` and requirements `a` behind it),
hardware price `ph`, hardware share `lam`, outflow rates
`δw, δr, δo`. **Derived:** stationary goods capital `KsC`, compute
services `Cs`, output `Ys`, compute stock `Kcs`, consumption, and
every identity below.

* `Cs_pow`, `stationary_equations`: the closed form satisfies
  `uc * Cs = γ * Ys`, `KsC = α * β * (1 - γ) * Ys`, and
  `Cs = Cstar uc` — household-funded and firm-optimal quantities agree
  at the stationary state, discharging Stage 1174's
  spending-consistency hypothesis rather than assuming it.
* `stationary_exists_pos` (headline): a positive stationary triple
  exists in the parameter region `α + γ < 1`, `α * β < 1`, by explicit
  construction; no fixed-point machinery.
* `stationary_clearing`: Stage 1174 `JointClearing` holds at the
  stationary state with consumption `(1 - γ) * Ys - KsC ≥ 0` and goods
  investment `KsC`, so the constant path clears every date.
* `stationary_unique`: any positive `(K, C)` satisfying the two
  stationary equations is `(KsC, Cs)`. Aggregates are pinned; the
  ownership and operator splits remain free, as accepted.
* `compute_reproduction`: at `Kc* = I* / δtot` required replacement
  (Stage 1150) is exactly `I*`, shortfall is zero, and the constant
  compute-stock path is preserved.
* `reproduction_exact`: under Stage 1173 funding, goods plus compute
  investment equals saving plus retained cash with no external term,
  and consumption plus goods investment is net output (Stage 1171):
  replacement and resource cost are paid from inside the economy.
* `legs_converge`: the two inherited legs converge — goods capital
  under Stage 1131's law to `Ks`, compute capital under Stage 1147's
  transition to investment over outflow. These are the pre-compute
  dynamics of those stages, cited; convergence of the coupled
  transition is not claimed here (Stage 1185).
* `zero_gamma_recovers`: at `γ = 0` the stationary equation is Stage
  1131's and `K = Ks` — the regression to the economy without
  productive compute. The boundary is `γ = 0`, not `C = 0` (Stage 1167
  essentiality), and the closed form itself degenerates there.
* `stationary_not_free` (NEGATIVE): if the replacement bill exceeds
  saving plus retained cash net of goods investment, replacement is
  not fundable (Stage 1173 `replacement_funded_iff`) — a compute
  sector too expensive to reproduce itself has no funded stationary
  path at those funds.
* `wage_share_boundary` (NEGATIVE): `α + γ ≥ 1` leaves a non-positive
  wage share and wage at any positive state (Stage 1167
  `factor_shares`); the parameter region is a real boundary.

**Built on.** Stage 1174 (`JointClearing`), Stage 1171
(`ResourceFeasible`, `netOutput`, `resource_identity`), Stage 1167
(`Y`, `wageC`, `rentC`, `factor_shares`, `recovers_factor_prices`),
Stage 1169 (`Cstar`, `cstar_pow`, `cstar_pos`), Stage 1173
(`Funding`, `Fundable`, `replacement_funded_iff`), Stage 1150
(`required`, `shortfall`, `target_preserved_iff`), Stage 1147
(`Kc`, `kc_converges`), Stage 1131 (`Ks`, `stationary_iff`,
`converges`), Stage 1136 (`unitCost`).

**Status: PARTIAL.** Existence, uniqueness, clearing, reproduction and
funding of the stationary aggregates are proved in Cobb–Douglas form,
but log utility, full depreciation of goods capital, fixed labour and
common patience are inherited, the saving rule is applied to net
output by the convention above rather than derived from a joint
household problem with productive compute, and coupled transition
convergence is not proved. Partial depreciation and transition
stability are Stages 1184–1185; the integrated equilibrium is Stage
1176. Balanced growth is not claimed.

**Not claimed.** General production functions, chosen labour, unequal
patience, joint dynamics, any number about a real economy.
-/

noncomputable section

namespace StationaryProductiveComputePath

open Filter Topology
open ComputeAugmentedProduction JointComputeFactorChoice
  GoodsComputeResourceConstraint JointGoodsLabourComputeClearing
  JointHouseholdSaving

variable {κ : Type*} [Fintype κ]

/-- The stationary capital–compute ratio: goods reproduction
`K = α * β * (1 - γ) * Y` divided by the compute bill `uc * C = γ * Y`. -/
noncomputable def ratio (α β γ uc : ℝ) : ℝ :=
  α * β * (1 - γ) * uc / γ

/-- Stationary compute services, closed form from
`C ^ (1 - α - γ) = γ * A * ratio ^ α / uc`. -/
noncomputable def Cs (A α β γ uc : ℝ) : ℝ :=
  (γ * A * ratio α β γ uc ^ α / uc) ^ (1 / (1 - α - γ))

/-- Stationary goods capital. -/
noncomputable def KsC (A α β γ uc : ℝ) : ℝ :=
  ratio α β γ uc * Cs A α β γ uc

/-- Stationary gross output at `L = 1`. -/
noncomputable def Ys (A α β γ uc : ℝ) : ℝ :=
  Y A α γ (KsC A α β γ uc) 1 (Cs A α β γ uc)

/-- Stationary compute stock: replacement investment
`lam * (γ * Ys) / ph` over the total outflow rate. -/
noncomputable def Kcs (A α β γ uc lam ph δtot : ℝ) : ℝ :=
  lam * (γ * Ys A α β γ uc) / ph / δtot

/-- **The closed form's defining power identity.** -/
theorem Cs_pow (A α β γ uc : ℝ) (hA : 0 < A) (hα : 0 < α) (hβ : 0 < β)
    (hγ : 0 < γ) (hγ1 : γ < 1) (hαγ : α + γ < 1) (huc : 0 < uc) :
    Cs A α β γ uc ^ (1 - α - γ)
      = γ * A * ratio α β γ uc ^ α / uc := by
  have hr : 0 < ratio α β γ uc := by
    unfold ratio
    positivity
  unfold Cs
  rw [show (1 : ℝ) / (1 - α - γ) = (1 - α - γ)⁻¹ by rw [one_div],
    Real.rpow_inv_rpow (by positivity) (by linarith : (1 - α - γ) ≠ 0)]

/-- **The stationary equations hold at the closed form.** The compute
bill is compute's Euler share, goods capital is reproduced by saving
out of net output, and household-funded quantity equals firm-optimal
quantity. -/
theorem stationary_equations (A α β γ uc : ℝ) (hA : 0 < A) (hα : 0 < α)
    (hβ : 0 < β) (hγ : 0 < γ) (hγ1 : γ < 1) (hαγ : α + γ < 1)
    (huc : 0 < uc) :
    0 < Cs A α β γ uc ∧ 0 < KsC A α β γ uc ∧ 0 < Ys A α β γ uc ∧
      uc * Cs A α β γ uc = γ * Ys A α β γ uc ∧
      KsC A α β γ uc = α * β * (1 - γ) * Ys A α β γ uc ∧
      Cs A α β γ uc
        = FirmOptimalComputeDemand.Cstar A α γ (KsC A α β γ uc) 1 uc := by
  have hr : 0 < ratio α β γ uc := by
    unfold ratio
    positivity
  have hC : 0 < Cs A α β γ uc := by
    unfold Cs
    exact Real.rpow_pos_of_pos (by positivity) _
  have hK : 0 < KsC A α β γ uc := mul_pos hr hC
  have hYpos : 0 < Ys A α β γ uc :=
    output_pos A α γ _ 1 _ hA hK one_pos hC
  have hY : Ys A α β γ uc
      = A * ratio α β γ uc ^ α * Cs A α β γ uc ^ (α + γ) := by
    have hpow : Cs A α β γ uc ^ α * Cs A α β γ uc ^ γ
        = Cs A α β γ uc ^ (α + γ) := (Real.rpow_add hC α γ).symm
    unfold Ys Y KsC
    rw [Real.mul_rpow hr.le hC.le]
    simp only [Real.one_rpow, mul_one]
    linear_combination (A * ratio α β γ uc ^ α) * hpow
  have hCsplit : Cs A α β γ uc
      = Cs A α β γ uc ^ (α + γ) * Cs A α β γ uc ^ (1 - α - γ) := by
    have h := Real.rpow_add hC (α + γ) (1 - α - γ)
    rw [show α + γ + (1 - α - γ) = 1 by ring, Real.rpow_one] at h
    exact h
  have hbill : uc * Cs A α β γ uc = γ * Ys A α β γ uc := by
    have h1 : uc * Cs A α β γ uc
        = Cs A α β γ uc ^ (α + γ) * (γ * A * ratio α β γ uc ^ α) := by
      nth_rewrite 1 [hCsplit]
      rw [Cs_pow A α β γ uc hA hα hβ hγ hγ1 hαγ huc]
      field_simp [huc.ne']
    linear_combination h1 - γ * hY
  have hKeq : KsC A α β γ uc = α * β * (1 - γ) * Ys A α β γ uc := by
    unfold KsC ratio
    rw [div_mul_eq_mul_div, div_eq_iff hγ.ne']
    linear_combination (α * β * (1 - γ)) * hbill
  have hCstar : Cs A α β γ uc
      = FirmOptimalComputeDemand.Cstar A α γ (KsC A α β γ uc) 1 uc := by
    apply (Real.rpow_left_inj hC.le
      (FirmOptimalComputeDemand.cstar_pos A α γ _ 1 uc
        hA hK one_pos hγ huc).le (by linarith : (1 - γ) ≠ 0)).mp
    rw [FirmOptimalComputeDemand.cstar_pow A α γ _ 1 uc
      hA hK one_pos hγ hγ1 huc,
      show (1 : ℝ) - γ = α + (1 - α - γ) by ring,
      Real.rpow_add hC,
      Cs_pow A α β γ uc hA hα hβ hγ hγ1 hαγ huc]
    unfold FirmOptimalComputeDemand.base KsC
    rw [Real.mul_rpow hr.le hC.le]
    simp only [Real.one_rpow, mul_one]
    field_simp
  exact ⟨hC, hK, hYpos, hbill, hKeq, hCstar⟩

/-- **A positive stationary state exists** in the parameter region, by
explicit construction. -/
theorem stationary_exists_pos (A α β γ uc : ℝ) (hA : 0 < A) (hα : 0 < α)
    (hβ : 0 < β) (hγ : 0 < γ) (hγ1 : γ < 1) (hαγ : α + γ < 1)
    (huc : 0 < uc) :
    ∃ K C Ystar : ℝ, 0 < K ∧ 0 < C ∧ uc * C = γ * Ystar ∧
      K = α * β * (1 - γ) * Ystar ∧ Ystar = Y A α γ K 1 C ∧
      C = FirmOptimalComputeDemand.Cstar A α γ K 1 uc := by
  obtain ⟨hC, hK, -, hbill, hKeq, hCstar⟩ :=
    stationary_equations A α β γ uc hA hα hβ hγ hγ1 hαγ huc
  exact ⟨KsC A α β γ uc, Cs A α β γ uc, Ys A α β γ uc,
    hK, hC, hbill, hKeq, rfl, hCstar⟩

/-- **Joint clearing holds at the stationary state**, with consumption
the net-of-resource output not saved, so the constant path clears
every date. -/
theorem stationary_clearing (A α β γ uc : ℝ) (q a : κ → ℝ)
    (hA : 0 < A) (hα : 0 < α) (hβ : 0 < β) (hγ : 0 < γ) (hγ1 : γ < 1)
    (hαγ : α + γ < 1) (hαβ : α * β < 1) (huc : 0 < uc)
    (hqa : unitCost q a = uc) :
    ∃ w r cons : ℝ,
      JointClearing A α γ (KsC A α β γ uc) 1 (Cs A α β γ uc) w r uc
        cons (KsC A α β γ uc) (γ * Ys A α β γ uc) q a ∧
        cons = (1 - γ) * Ys A α β γ uc - KsC A α β γ uc ∧
        0 ≤ cons := by
  obtain ⟨hC, hK, hYpos, hbill, hKeq, hCstar⟩ :=
    stationary_equations A α β γ uc hA hα hβ hγ hγ1 hαγ huc
  have hcons : (1 - γ) * Ys A α β γ uc - KsC A α β γ uc
      = (1 - γ) * Ys A α β γ uc * (1 - α * β) := by
    linear_combination -hKeq
  have hcons_nonneg : 0 ≤ (1 - γ) * Ys A α β γ uc - KsC A α β γ uc := by
    rw [hcons]
    positivity
  refine ⟨wageC A α γ (KsC A α β γ uc) 1 (Cs A α β γ uc),
    rentC A α γ (KsC A α β γ uc) 1 (Cs A α β γ uc),
    (1 - γ) * Ys A α β γ uc - KsC A α β γ uc,
    ⟨⟨hcons_nonneg, hK.le, ?_⟩, rfl, rfl, hqa.symm, hbill, hCstar⟩,
    rfl, hcons_nonneg⟩
  unfold resourceCostOf
  rw [hqa]
  show (1 - γ) * Ys A α β γ uc - KsC A α β γ uc + KsC A α β γ uc
      + uc * Cs A α β γ uc = Ys A α β γ uc
  linarith [hbill]

/-- **Stationary aggregates are unique.** Any positive state
satisfying the compute-bill and goods-reproduction equations is the
closed form. -/
theorem stationary_unique (A α β γ uc K C : ℝ) (hA : 0 < A) (hα : 0 < α)
    (hβ : 0 < β) (hγ : 0 < γ) (hγ1 : γ < 1) (hαγ : α + γ < 1)
    (huc : 0 < uc) (_hK : 0 < K) (hC : 0 < C)
    (hbill : uc * C = γ * Y A α γ K 1 C)
    (hKeq : K = α * β * (1 - γ) * Y A α γ K 1 C) :
    K = KsC A α β γ uc ∧ C = Cs A α β γ uc := by
  have hr : 0 < ratio α β γ uc := by
    unfold ratio
    positivity
  have hKr : K = ratio α β γ uc * C := by
    unfold ratio
    rw [div_mul_eq_mul_div, eq_div_iff hγ.ne']
    linear_combination γ * hKeq - (α * β * (1 - γ)) * hbill
  have hY : Y A α γ K 1 C = A * ratio α β γ uc ^ α * C ^ (α + γ) := by
    have hpow : C ^ α * C ^ γ = C ^ (α + γ) :=
      (Real.rpow_add hC α γ).symm
    unfold Y
    rw [hKr, Real.mul_rpow hr.le hC.le]
    simp only [Real.one_rpow, mul_one]
    linear_combination (A * ratio α β γ uc ^ α) * hpow
  have hCsplit : C = C ^ (α + γ) * C ^ (1 - α - γ) := by
    have h := Real.rpow_add hC (α + γ) (1 - α - γ)
    rw [show α + γ + (1 - α - γ) = 1 by ring, Real.rpow_one] at h
    exact h
  have hpow_eq : C ^ (1 - α - γ) = γ * A * ratio α β γ uc ^ α / uc := by
    have h1 : uc * C = C ^ (α + γ) * (γ * A * ratio α β γ uc ^ α) := by
      rw [hbill, hY]
      ring
    have h2 : C ^ (α + γ) * (uc * C ^ (1 - α - γ))
        = C ^ (α + γ) * (γ * A * ratio α β γ uc ^ α) := by
      have h3 : uc * (C ^ (α + γ) * C ^ (1 - α - γ))
          = C ^ (α + γ) * (γ * A * ratio α β γ uc ^ α) := by
        rw [← hCsplit]
        exact h1
      linear_combination h3
    have h4 : uc * C ^ (1 - α - γ) = γ * A * ratio α β γ uc ^ α :=
      mul_left_cancel₀ (Real.rpow_pos_of_pos hC _).ne' h2
    rw [eq_div_iff huc.ne']
    linear_combination h4
  have hCeq : C = Cs A α β γ uc := by
    apply (Real.rpow_left_inj hC.le
      (stationary_equations A α β γ uc hA hα hβ hγ hγ1 hαγ huc).1.le
      (by linarith : (1 - α - γ) ≠ 0)).mp
    rw [hpow_eq, Cs_pow A α β γ uc hA hα hβ hγ hγ1 hαγ huc]
  exact ⟨by rw [hKr, hCeq]; rfl, hCeq⟩

/-- **Compute capital reproduces itself at `Kcs`.** Required
replacement (Stage 1150) is exactly the hardware investment rule,
shortfall is zero, and the constant stock path is preserved. -/
theorem compute_reproduction (A α β γ uc lam ph δw δr δo : ℝ)
    (hph : 0 < ph) (hδ : 0 < δw + δr + δo) (t : ℕ) :
    ComputeReplacementPolicy.required (fun _ => Kcs A α β γ uc lam ph
        (δw + δr + δo)) (fun _ => δw) (fun _ => δr) (fun _ => δo) t
      = lam * (γ * Ys A α β γ uc) / ph ∧
    ComputeReplacementPolicy.shortfall (fun _ => Kcs A α β γ uc lam ph
        (δw + δr + δo)) (fun _ => lam * (γ * Ys A α β γ uc) / ph)
        (fun _ => δw) (fun _ => δr) (fun _ => δo) t = 0 ∧
    ∀ s : ℕ, (fun _ => Kcs A α β γ uc lam ph (δw + δr + δo)) s
      = Kcs A α β γ uc lam ph (δw + δr + δo) := by
  have hreq : ComputeReplacementPolicy.required
        (fun _ => Kcs A α β γ uc lam ph (δw + δr + δo))
        (fun _ => δw) (fun _ => δr) (fun _ => δo) t
      = lam * (γ * Ys A α β γ uc) / ph := by
    unfold ComputeReplacementPolicy.required Kcs
    field_simp [hph.ne', hδ.ne']
  refine ⟨hreq, ?_, fun _ => rfl⟩
  unfold ComputeReplacementPolicy.shortfall
  rw [hreq]
  ring

/-- **Reproduction is funded from inside the economy.** Under Stage
1173 funding at the stationary state, goods plus compute investment
equals saving plus retained cash, and consumption plus goods
investment is net output with the resource cost deducted exactly
once. -/
theorem reproduction_exact (A α β γ uc lam ph _δw _δr _δo savings retained : ℝ)
    (q a : κ → ℝ)
    (hA : 0 < A) (hα : 0 < α) (hβ : 0 < β) (hγ : 0 < γ) (hγ1 : γ < 1)
    (hαγ : α + γ < 1) (hαβ : α * β < 1) (huc : 0 < uc)
    (hqa : unitCost q a = uc)
    (hfund : FirmComputeInvestmentFunding.Funding savings retained
      (KsC A α β γ uc) (ph * (lam * (γ * Ys A α β γ uc) / ph))) :
    KsC A α β γ uc + ph * (lam * (γ * Ys A α β γ uc) / ph)
        = savings + retained ∧
      ∃ cons : ℝ, cons + KsC A α β γ uc
        = netOutput A α γ (KsC A α β γ uc) 1 (Cs A α β γ uc) q a := by
  obtain ⟨w, r, cons, hclear, -, -⟩ :=
    stationary_clearing A α β γ uc q a hA hα hβ hγ hγ1 hαγ hαβ huc hqa
  exact ⟨hfund.identity, cons,
    resource_identity A α γ _ 1 _ q a cons _ hclear.goods⟩

/-- **The inherited legs converge.** Goods capital under Stage 1131's
law tends to `Ks`; compute capital under Stage 1147's transition tends
to investment over outflow. Coupled transition convergence is not
claimed. -/
theorem legs_converge {ι : Type*} [Fintype ι] (A α β K0 θ lam ph Kc0 δstar : ℝ)
    (δw δr δo : ℕ → ℝ) (h : JointHouseholdSaving.Households ι K0)
    (hA : 0 < A) (hα : 0 < α) (hα1 : α < 1) (hβ : 0 < β) (hK0 : 0 < K0)
    (hph : ph ≠ 0)
    (hδlim : Tendsto (ComputeCapitalTransition.δc δw δr δo) atTop
      (𝓝 δstar)) (hδ0 : 0 < δstar) (hδ1 : δstar ≤ 1)
    (hδle : ∀ t, ComputeCapitalTransition.δc δw δr δo t ≤ 1) :
    Tendsto (Kp A α β K0) atTop (𝓝 (EndogenousStationaryGE.Ks A α β)) ∧
      Tendsto (ComputeCapitalTransition.Kc A α β K0 θ lam ph Kc0 δw δr δo h)
        atTop (𝓝 (lam * (θ * (1 - α * β)
          * (A * EndogenousStationaryGE.Ks A α β ^ α)) / ph / δstar)) :=
  ⟨EndogenousStationaryGE.converges (A := A) (α := α) (β := β) (K0 := K0)
      hA hα hα1 hβ hK0,
    ComputeCapitalTransition.kc_converges (ι := ι) (A := A) (α := α)
      (β := β) (K0 := K0) hA hα hα1 hβ hK0 θ lam ph Kc0 δstar δw δr δo
      hph hδlim hδ0 hδ1 hδle h⟩

/-- **The `γ = 0` regression.** Without productive compute the
stationary equation is Stage 1131's and capital is `Ks`. -/
theorem zero_gamma_recovers (A α β K C : ℝ) (hA : 0 < A) (hα : 0 < α)
    (hα1 : α < 1) (hβ : 0 < β) (hK : 0 < K) (hC : 0 < C)
    (hKeq : K = α * β * Y A α 0 K 1 C) :
    Y A α 0 K 1 C = FactorPrices.output A α K 1 ∧
      K = EndogenousStationaryGE.Ks A α β := by
  have hrec := recovers_factor_prices A α K 1 C hC
  refine ⟨hrec, ?_⟩
  have hstat : α * β * FactorPrices.output A α K 1 = K := by
    rw [← hrec]
    exact hKeq.symm
  exact (EndogenousStationaryGE.stationary_iff (A := A) (α := α) (β := β)
    hA hα hα1 hβ hK).mp hstat

/-- **Stationary is not free (NEGATIVE).** If the replacement bill at
the stationary compute stock exceeds saving plus retained cash net of
goods investment, replacement is not fundable at those funds. -/
theorem stationary_not_free (A α β γ uc lam ph δw δr δo savings retained : ℝ)
    (t : ℕ) (hsav : 0 ≤ savings) (hret : 0 ≤ retained)
    (hbill : savings + retained - KsC A α β γ uc
      < ph * ComputeReplacementPolicy.required
          (fun _ => Kcs A α β γ uc lam ph (δw + δr + δo))
          (fun _ => δw) (fun _ => δr) (fun _ => δo) t) :
    ¬ FirmComputeInvestmentFunding.Fundable savings retained
      (KsC A α β γ uc)
      (ph * ComputeReplacementPolicy.required
          (fun _ => Kcs A α β γ uc lam ph (δw + δr + δo))
          (fun _ => δw) (fun _ => δr) (fun _ => δo) t) := by
  intro hfund
  have hiff := (FirmComputeInvestmentFunding.replacement_funded_iff
    (Kc := fun _ => Kcs A α β γ uc lam ph (δw + δr + δo))
    (I := fun _ => lam * (γ * Ys A α β γ uc) / ph)
    (δw := fun _ => δw) (δr := fun _ => δr) (δo := fun _ => δo)
    (q := ph) (savings := savings) (retained := retained)
    (invGoods := KsC A α β γ uc) t hsav hret).1
  exact absurd (hiff.mp hfund) (not_le_of_gt hbill)

/-- **The wage-share boundary (NEGATIVE).** At `α + γ ≥ 1` the wage
share and the wage itself are non-positive at any positive state; the
stationary parameter region cannot be extended past it. -/
theorem wage_share_boundary (A α γ K C : ℝ) (hK : 0 < K) (hC : 0 < C)
    (hαγ : 1 ≤ α + γ) (hY : 0 < Y A α γ K 1 C) :
    1 - α - γ ≤ 0 ∧ wageC A α γ K 1 C ≤ 0 := by
  have hshare := (factor_shares A α γ K 1 C hK one_pos hC).2.1
  refine ⟨by linarith, ?_⟩
  have hle : wageC A α γ K 1 C * 1 ≤ 0 := by
    rw [hshare]
    exact mul_nonpos_of_nonpos_of_nonneg (by linarith) hY.le
  simpa using hle

end StationaryProductiveComputePath

#print axioms StationaryProductiveComputePath.Cs_pow
#print axioms StationaryProductiveComputePath.stationary_equations
#print axioms StationaryProductiveComputePath.stationary_exists_pos
#print axioms StationaryProductiveComputePath.stationary_clearing
#print axioms StationaryProductiveComputePath.stationary_unique
#print axioms StationaryProductiveComputePath.compute_reproduction
#print axioms StationaryProductiveComputePath.reproduction_exact
#print axioms StationaryProductiveComputePath.legs_converge
#print axioms StationaryProductiveComputePath.zero_gamma_recovers
#print axioms StationaryProductiveComputePath.stationary_not_free
#print axioms StationaryProductiveComputePath.wage_share_boundary
