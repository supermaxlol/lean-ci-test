/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Shehzad Ahmed
-/
import JointHouseholdSaving
import EndogenousLabourAndHours

/-!
# Dividend and wage derivation, joint reading (Stage 1641)

Roadmap Joint Endogenous Equilibrium 1617--1666, Milestone 43,
Stage 1641: `DividendWageDerivationJoint`. Separate draft; not
integrated into the formal library and not published. Classified
BRIDGE by the overlap audit: rent and wage as marginal products
already exist (Stage 1130, on Stage 966 `FactorPrices`),
wage/rent consistency with aggregate dividend income already
exists (Stage 1248), and dated dividend income inside chosen
hours already exists (Stage 1179). This file redefines no price,
dividend or hours object. It only identifies dividends and wages
as read off one production/ownership state in each of the three
existing readings, in one headline. Simultaneous clearing of
goods, labour, capital-service and claim prices at the
derived-saving tuple is Stage 1643; the common fixed point is
Stage 1646; neither is claimed here.

**Headline.** `dividend_wage_from_one_state` composes, inside its
proof, `JointHouseholdSaving.rent_eq` and
`JointHouseholdSaving.wage_eq` (Stage 1130: the return households
face is `FactorPrices.rent` and labour income is the endowment
times `FactorPrices.wage`, at the same capital stock),
`EndogenousLabourAndHours.wage_rent_consistency` (Stage 1248:
positive rent and wage, factor bills exhausting output, and
mass-weighted dividend income equal to the capital share of
output, at the same state `s` and aggregates `L`, `C`) and
`TransitionDividendLabour.hours_path` (Stage 1179, applied at
dated dividend income, whose non-negativity is derived from the
sign hypotheses on the dividend primitives, not supplied as a
free income path). The dated mass-weighted dividend aggregate is
identified as `ρ t * Kpath t` from shares summing to one, the
dated counterpart of the Stage 1248 capital-share aggregate. No
identification is supplied or claimed between the dated paths
`w`, `ρ`, `x`, `Kpath`, the Stage 1248 state `s` and parameters
`par`, and the Stage 1130 capital path: the three base models
share no common state, so the headline is an identification of
what the dividend and the wage are in each reading, not a proof
that the three readings coincide at one tuple. That coincidence
is exactly the joint fixed point of Stages 1643 and 1646.

**Supplied vs derived.**

| Object | Status in this stage |
| --- | --- |
| Production parameters `A`, `α`, discount `β`, initial capital `K0`, labour endowment `ℓ`, date `t` | Supplied (Stage 1130 primitives; unit labour, full depreciation, one discount factor there) |
| Stage 1248 parameters `par`, state `s`, aggregates `L`, `C`, validity `V`, simplex shares `s.x` | Supplied |
| Masses `μ`, tastes `φ`, wage path `w`, net-return path `ρ`, ownership shares `x`, capital path `Kpath` | Supplied paths; endogenising them at the joint tuple is Stages 1636 and 1646 |
| Shares summing to one at date `t`, `hxsum` | Supplied hypothesis for the dated aggregate identification |
| Return `= FactorPrices.rent`, labour income `= ℓ * FactorPrices.wage`, at `Kp … t` | Derived (Stage 1130 `rent_eq`, `wage_eq`) |
| Positive `rentC` and `wageC`; wage, rent and compute bills exhaust output; aggregate dividend income `= par.α * Y` | Derived (Stage 1248 `wage_rent_consistency`) |
| Dated dividend income `ρ t * (x t i * Kpath t) / μ i` and its non-negativity | Derived from the dividend primitives (Stage 1179 definition) |
| Dated chosen hours at that dividend income, in `[0, 1)`, aggregating to mass-weighted labour | Derived (Stage 1179 `hours_path`) |
| Dated aggregate dividend income `∑ i, μ i * dividend … i t = ρ t * Kpath t` | Derived here from `hxsum` by algebra only |
| Coincidence of the dated, Stage 1248 and Stage 1130 readings at one tuple; wage path equal to `wageC` or `FactorPrices.wage`; net return equal to rent net of depreciation at clearing prices | Not claimed; Stages 1643, 1646, 1647 |

**NEGATIVE.**
`wage_rent_bills_do_not_exhaust_with_compute_NEGATIVE`: with
compute present, the wage bill plus the rent bill is strictly
below output, by Stage 1248 factor exhaustion together with a
positive compute bill. Dividends and wages do not exhaust output
once the compute share is paid; asserting two-factor exhaustion
in the compute-augmented reading is false, and the missing share
is exactly the compute bill.

**Non-vacuity.** `witness_concrete` inhabits the dated leg at
concrete values on `Fin 1`: unit mass, taste, net return, share
and capital, wage `2`, so dated dividend income is `1`, chosen
hours lie in `[0, 1)` and aggregate dividend income is `1`. The
Stage 1130 primitives and the Stage 1248 parameters/state remain
supplied data and are not witnessed here.

**Status: PARTIAL (BRIDGE).** The dividend/wage identification
is proved as stated from the named base theorems. This is not a
derivation of the wage or return paths, not simultaneous price
clearing, and not the joint fixed point: those remain supplied
or later-stage objects exactly as tabled above.
-/

namespace DividendWageDerivationJoint

/-- **Headline (BRIDGE).** Dividends and wages read off one
production/ownership state in each existing reading: the Stage
1130 return is the marginal product of capital and labour income
is the endowment times the marginal product of labour at the
same stock; at the Stage 1248 state rent and wage are positive,
factor bills exhaust output and aggregate dividend income is the
capital share of output; and dated hours are chosen on dated
dividend income, in `[0, 1)`, with dated aggregate dividend
income equal to the net return on the dated stock. No
identification between the three readings is claimed. -/
theorem dividend_wage_from_one_state {I κ J P : Type*} [Fintype I]
    (A α β K0 ℓ : ℝ) (hA : 0 < A) (hα : 0 < α) (hβ : 0 < β)
    (hK0 : 0 < K0) (t : ℕ)
    (par : DynamicComputeEquilibriumState.ComputeEquilibriumParams
      I κ J)
    (s : DynamicComputeEquilibriumState.DynamicState I P) (C L : ℝ)
    (V : DynamicComputeEquilibriumState.ParamsValid par)
    (hparμ : ∀ i, 0 < par.μ i)
    (hxsimplex : VotedOwnership.Simplex s.x)
    (hK : 0 < s.K) (hC : 0 < C) (hL : 0 < L)
    (μ φ : I → ℝ) (w ρ Kpath : ℕ → ℝ) (x : ℕ → I → ℝ)
    (hw : ∀ t, 0 < w t) (hρ : ∀ t, 0 ≤ ρ t)
    (hx : ∀ t i, 0 ≤ x t i) (hKpath : ∀ t, 0 ≤ Kpath t)
    (hμ : ∀ i, 0 < μ i) (hφ : ∀ i, 0 < φ i)
    (hxsum : ∑ i, x t i = 1) :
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
    (∀ i, TransitionDividendLabour.hours w
        (fun t i => TransitionDividendLabour.dividend ρ x Kpath μ
          i t) φ i t
      = LabourAllTypes.lopt (w t)
          (TransitionDividendLabour.dividend ρ x Kpath μ i t)
          (φ i)) ∧
    (∀ i, 0 ≤ TransitionDividendLabour.hours w
        (fun t i => TransitionDividendLabour.dividend ρ x Kpath μ
          i t) φ i t ∧
      TransitionDividendLabour.hours w
          (fun t i => TransitionDividendLabour.dividend ρ x Kpath
            μ i t) φ i t < 1) ∧
    TransitionDividendLabour.labourAgg μ w
        (fun t i => TransitionDividendLabour.dividend ρ x Kpath μ
          i t) φ t
      = ∑ i, μ i * TransitionDividendLabour.hours w
          (fun t i => TransitionDividendLabour.dividend ρ x Kpath
            μ i t) φ i t ∧
    (∑ i, μ i * TransitionDividendLabour.dividend ρ x Kpath μ i t
      = ρ t * Kpath t) := by
  have hrent := JointHouseholdSaving.rent_eq hA hα hβ hK0 t
  have hwage :=
    JointHouseholdSaving.wage_eq (A := A) (α := α) (β := β)
      (K0 := K0) ℓ t
  obtain ⟨hrentC, hwageC, hexhaust, haggdiv⟩ :=
    EndogenousLabourAndHours.wage_rent_consistency par s C L V
      hparμ hxsimplex hK hC hL
  have hm : ∀ t i, 0 ≤ TransitionDividendLabour.dividend ρ x
      Kpath μ i t := by
    intro t i
    unfold TransitionDividendLabour.dividend
    exact div_nonneg
      (mul_nonneg (hρ t) (mul_nonneg (hx t i) (hKpath t)))
      (hμ i).le
  obtain ⟨hhours, hbounds, haggdef, -, -⟩ :=
    TransitionDividendLabour.hours_path hw hm hφ
      (fun i => (hμ i).le) t
  have hdated_agg : ∑ i, μ i
        * TransitionDividendLabour.dividend ρ x Kpath μ i t
      = ρ t * Kpath t := by
    have hterm : ∀ i, μ i
          * TransitionDividendLabour.dividend ρ x Kpath μ i t
        = ρ t * Kpath t * x t i := by
      intro i
      unfold TransitionDividendLabour.dividend
      field_simp [(hμ i).ne']
    rw [Finset.sum_congr rfl fun i _ => hterm i, ← Finset.mul_sum,
      hxsum, mul_one]
  exact ⟨hrent, hwage, hrentC, hwageC, hexhaust, haggdiv, hhours,
    hbounds, haggdef, hdated_agg⟩

/-- **NEGATIVE.** With compute present the wage bill plus the
rent bill is strictly below output, not equal to it: Stage 1248
factor exhaustion leaves exactly the positive compute bill
unpaid by the two household income channels. -/
theorem wage_rent_bills_do_not_exhaust_with_compute_NEGATIVE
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

/-- **Non-vacuity witness.** On `Fin 1` with unit mass, taste,
net return, ownership share and capital and wage `2`, dated
dividend income is `1`, chosen hours lie in `[0, 1)` and
aggregate dividend income is `1`. -/
theorem witness_concrete :
    TransitionDividendLabour.dividend (fun _ => 1) (fun _ _ => 1)
        (fun _ => 1) (fun _ => 1) (0 : Fin 1) 0 = 1 ∧
    (∀ i : Fin 1, 0 ≤ TransitionDividendLabour.hours (fun _ => 2)
        (fun t i => TransitionDividendLabour.dividend (fun _ => 1)
          (fun _ _ => 1) (fun _ => 1) (fun _ => 1) i t)
        (fun _ => 1) i 0 ∧
      TransitionDividendLabour.hours (fun _ => 2)
          (fun t i => TransitionDividendLabour.dividend
            (fun _ => 1) (fun _ _ => 1) (fun _ => 1) (fun _ => 1)
            i t) (fun _ => 1) i 0 < 1) ∧
    (∑ i : Fin 1, (fun _ => (1 : ℝ)) i
        * TransitionDividendLabour.dividend (fun _ => 1)
            (fun _ _ => 1) (fun _ => 1) (fun _ => 1) i 0 = 1) := by
  have hm : ∀ t (i : Fin 1), 0 ≤ TransitionDividendLabour.dividend
      (fun _ => (1 : ℝ)) (fun _ _ => (1 : ℝ)) (fun _ => (1 : ℝ))
      (fun _ => (1 : ℝ)) i t := by
    intro t i
    unfold TransitionDividendLabour.dividend
    norm_num
  obtain ⟨-, hbounds, -, -, -⟩ :=
    TransitionDividendLabour.hours_path (I := Fin 1)
      (m := fun t i => TransitionDividendLabour.dividend
        (fun _ => (1 : ℝ)) (fun _ _ => (1 : ℝ)) (fun _ => (1 : ℝ))
        (fun _ => (1 : ℝ)) i t)
      (μ := fun _ : Fin 1 => (1 : ℝ))
      (φ := fun _ : Fin 1 => (1 : ℝ)) (w := fun _ : ℕ => (2 : ℝ))
      (fun _ => by norm_num) hm (fun _ => by norm_num)
      (fun _ => by norm_num) 0
  refine ⟨?_, hbounds, ?_⟩
  · unfold TransitionDividendLabour.dividend
    norm_num
  · norm_num [Fin.sum_univ_one, TransitionDividendLabour.dividend]

end DividendWageDerivationJoint

#print axioms DividendWageDerivationJoint.dividend_wage_from_one_state
#print axioms
  DividendWageDerivationJoint.wage_rent_bills_do_not_exhaust_with_compute_NEGATIVE
#print axioms DividendWageDerivationJoint.witness_concrete
