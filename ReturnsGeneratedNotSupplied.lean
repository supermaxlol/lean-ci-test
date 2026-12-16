/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Shehzad Ahmed
-/
import JointHouseholdSaving
import EndogenousLabourAndHours
import UnequalPatienceComputeGE

/-!
# Returns generated, not supplied (Stage 1672)

Roadmap Closure 1667--1716, Milestone 46, Stage 1672:
`ReturnsGeneratedNotSupplied`. Separate draft; not integrated and
not published. Classified COMPOSE by the overlap audit.

Stage 1116 proved log-owner saving under supplied positive
returns; Stage 1117 proved optimality along a generated return
path but did not feed it into issuance, ownership or clearing.
Stage 1641 bridged dividend/wage readings. This stage states the
generated-return characterisation in one headline: the Stage 1130
return is the marginal product of capital and labour income is
the endowment times the marginal product of labour at the same
stock (`JointHouseholdSaving.rent_eq` / `wage_eq`); at the Stage
1248 compute state rent, wage and compute price are positive
marginal products, factor bills exhaust output, and aggregate
dividend income is the capital share of output
(`EndogenousLabourAndHours.wage_rent_consistency`,
`ComputeAugmentedProduction.prices_pos`); and each heterogeneous
type's Euler equation holds at the generated gross return
`1 - δ + rentC` (Stage 1181
`aggregate_saving_heterogeneous` with Stage 1177 `grossReturn`).
No return sequence is supplied anywhere in the headline.

**Supplied vs derived.**

| Object | Status in this stage |
| --- | --- |
| Technology `A, α, β, K0, ℓ`; parameters `par`, state `s`, `C, L`; validity | Supplied |
| Patience `βi`, paths `a0, Lp, Cp`, date | Supplied |
| Return `= FactorPrices.rent`; labour income `= ℓ * FactorPrices.wage` | Derived (Stage 1130) |
| Rent/wage/compute price positive; factor exhaustion; dividend aggregate `= α * Y` | Derived (Stage 1248) |
| Per-type Euler at generated gross return `1 - δ + rentC` | Derived (Stages 1181/1177) |
| Generated returns fed into issuance/ownership/clearing at one tuple | Not here; Stages 1673--1675 |
| Price beyond marginal products / unit-cost pin | Not claimed; M48 |

**NEGATIVE.** `wage_rent_bills_do_not_exhaust_NEGATIVE`: with
compute present, wage bill plus rent bill is strictly below
output — factor exhaustion leaves exactly the positive compute
bill to the third channel. A two-channel supplied-return reading
cannot exhaust output in the compute economy.

**Non-vacuity.** `witness_concrete`: dated dividend income `1`
and aggregate dividend income `1` at unit data, so the dividend
channel fed by generated returns is inhabited.

**Status: PARTIAL (COMPOSE).** Returns are generated as marginal
products with exhaustion and Euler legs at the same states.
Feeding them into issuance, ownership and clearing is Stages
1673--1675; price formation beyond marginal products is M48.
-/

namespace ReturnsGeneratedNotSupplied

/-- **Headline (COMPOSE, PARTIAL).** Returns generated at marginal
products in both readings, factor exhaustion with dividend
aggregate the capital share, and per-type Euler equations at the
generated gross return. -/
theorem returns_generated_not_supplied_PARTIAL
    {I κ J P : Type*} [Fintype I]
    (A α β K0 ℓ : ℝ) (hA : 0 < A) (hα : 0 < α) (hβ : 0 < β)
    (hK0 : 0 < K0) (t : ℕ)
    (par : DynamicComputeEquilibriumState.ComputeEquilibriumParams
      I κ J)
    (s : DynamicComputeEquilibriumState.DynamicState I P) (C L : ℝ)
    (V : DynamicComputeEquilibriumState.ParamsValid par)
    (hparμ : ∀ i, 0 < par.μ i)
    (hxsimplex : VotedOwnership.Simplex s.x)
    (hK : 0 < s.K) (hC : 0 < C) (hL : 0 < L)
    (βi : I → ℝ) (γ δ a0 : ℝ) (Lp Cp : ℕ → ℝ) :
    WorkerCapital.R α (JointHouseholdSaving.Yp A α β K0)
        (JointHouseholdSaving.Kp A α β K0) t
      = FactorPrices.rent A α (JointHouseholdSaving.Kp A α β K0 t)
          1 ∧
    WorkerCapital.wage α (JointHouseholdSaving.Yp A α β K0) ℓ t
      = ℓ * FactorPrices.wage A α
          (JointHouseholdSaving.Kp A α β K0 t) 1 ∧
    0 < ComputeAugmentedProduction.rentC par.A par.α par.γ s.K L
        C ∧
    0 < ComputeAugmentedProduction.wageC par.A par.α par.γ s.K L
        C ∧
    0 < ComputeAugmentedProduction.rC par.A par.α par.γ s.K L C ∧
    ComputeAugmentedProduction.wageC par.A par.α par.γ s.K L C * L
        + ComputeAugmentedProduction.rentC par.A par.α par.γ s.K L
            C * s.K
        + ComputeAugmentedProduction.rC par.A par.α par.γ s.K L C
            * C
      = ComputeAugmentedProduction.Y par.A par.α par.γ s.K L C ∧
    (∑ i, par.μ i
        * EndogenousLabourAndHours.dividendIncome par s L C i
      = par.α
          * ComputeAugmentedProduction.Y par.A par.α par.γ s.K L
              C) ∧
    ∀ i : I,
      PartialDepreciationHouseholdSaving.policyCons A α γ (βi i) δ
          a0 Lp Cp (t + 1)
        = βi i
          * PartialDepreciationHouseholdSaving.grossReturn A α γ δ
              (PartialDepreciationHouseholdSaving.policyWealth
                A α γ (βi i) δ a0 Lp Cp t) (Lp t) (Cp t)
          * PartialDepreciationHouseholdSaving.policyCons A α γ
              (βi i) δ a0 Lp Cp t := by
  have hrent := JointHouseholdSaving.rent_eq hA hα hβ hK0 t
  have hwage :=
    JointHouseholdSaving.wage_eq (A := A) (α := α) (β := β)
      (K0 := K0) ℓ t
  obtain ⟨hrentC, hwageC, hexhaust, haggdiv⟩ :=
    EndogenousLabourAndHours.wage_rent_consistency par s C L V
      hparμ hxsimplex hK hC hL
  have hrC : 0 < ComputeAugmentedProduction.rC par.A par.α par.γ
      s.K L C :=
    (ComputeAugmentedProduction.prices_pos par.A par.α par.γ s.K L
      C V.toValid.hα V.hγ V.hαγ V.toValid.hA hK hL hC).2.2
  have hagg :=
    UnequalPatienceComputeGE.aggregate_saving_heterogeneous
      (β := βi)
  exact ⟨hrent, hwage, hrentC, hwageC, hrC, hexhaust, haggdiv,
    fun i => hagg.2.2.2.2 A α γ δ a0 Lp Cp t i⟩

/-- **NEGATIVE.** Wage bill plus rent bill is strictly below
output with compute present; the two household income channels do
not exhaust output (Stage 1248 exhaustion plus positive compute
bill). -/
theorem wage_rent_bills_do_not_exhaust_NEGATIVE
    {I κ J P : Type*} [Fintype I]
    (par : DynamicComputeEquilibriumState.ComputeEquilibriumParams
      I κ J)
    (s : DynamicComputeEquilibriumState.DynamicState I P) (C L : ℝ)
    (V : DynamicComputeEquilibriumState.ParamsValid par)
    (hparμ : ∀ i, 0 < par.μ i)
    (hxsimplex : VotedOwnership.Simplex s.x)
    (hK : 0 < s.K) (hC : 0 < C) (hL : 0 < L) :
    ComputeAugmentedProduction.wageC par.A par.α par.γ s.K L C * L
        + ComputeAugmentedProduction.rentC par.A par.α par.γ s.K L
            C * s.K
      < ComputeAugmentedProduction.Y par.A par.α par.γ s.K L C ∧
    ¬ (ComputeAugmentedProduction.wageC par.A par.α par.γ s.K L C
          * L
        + ComputeAugmentedProduction.rentC par.A par.α par.γ s.K L
            C * s.K
      = ComputeAugmentedProduction.Y par.A par.α par.γ s.K L C) := by
  obtain ⟨-, -, hexhaust, -⟩ :=
    EndogenousLabourAndHours.wage_rent_consistency par s C L V
      hparμ hxsimplex hK hC hL
  have hrC : 0 < ComputeAugmentedProduction.rC par.A par.α par.γ
      s.K L C :=
    (ComputeAugmentedProduction.prices_pos par.A par.α par.γ s.K L
      C V.toValid.hα V.hγ V.hαγ V.toValid.hA hK hL hC).2.2
  have hcompute : 0 < ComputeAugmentedProduction.rC par.A par.α
      par.γ s.K L C * C :=
    mul_pos hrC hC
  constructor <;> linarith

/-- **Non-vacuity witness.** Unit data: dated dividend income is
`1` and aggregate dividend income is `1`. -/
theorem witness_concrete :
    TransitionDividendLabour.dividend (fun _ => 1) (fun _ _ => 1)
        (fun _ => 1) (fun _ => 1) (0 : Fin 1) 0 = 1 ∧
    (∑ i : Fin 1, (fun _ => (1 : ℝ)) i
        * TransitionDividendLabour.dividend (fun _ => 1)
            (fun _ _ => 1) (fun _ => 1) (fun _ => 1) i 0 = 1) := by
  constructor
  · unfold TransitionDividendLabour.dividend
    norm_num
  · norm_num [Fin.sum_univ_one, TransitionDividendLabour.dividend]

end ReturnsGeneratedNotSupplied

#print axioms ReturnsGeneratedNotSupplied.returns_generated_not_supplied_PARTIAL
#print axioms ReturnsGeneratedNotSupplied.wage_rent_bills_do_not_exhaust_NEGATIVE
#print axioms ReturnsGeneratedNotSupplied.witness_concrete
