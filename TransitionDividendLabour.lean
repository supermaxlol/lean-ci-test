/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import DividendHours
import StationaryDividendEquilibrium
import StationaryDividendBoundaries
import JointGoodsLabourComputeClearing
import ComputeAugmentedProduction

/-!
# Chosen labour along the transition (Stage 1179)

Stage 1107 put dividend income inside the hours decision, but only at the
stationary state, and Stages 1174–1176 cleared goods, labour and compute
with labour fixed at `L = 1`. This stage dates the hours decision: at each
date `t` a household of type `i` receives dividend income from its ownership
share along the transition,

`m i t = ρ t * (x t i * K t) / μ i`,

where `ρ t` is the dated net return on goods capital (rent net of
depreciation, Stage 1177's return path less one) and `x t i` its share of
the dated stock `K t`. Hours are Stage 1003's chosen hours on that income at
the dated wage, `ℓ i t = lopt (w t) (m i t) (φ i)`, and aggregate labour is
the mass-weighted sum. Labour is therefore a derived path, not a constant.

**Supplied:** the wage path `w`, the net-return path `ρ`, the capital path
`K`, the share path `x` (Stages 1181–1182 endogenise it), masses `μ` and
leisure weights `φ`. **Derived:** dividend income, hours by type and date,
the aggregate labour path, and the dated clearing level of labour.

* `dividend`, `hours`, `labourAgg`: dated dividend income from shares,
  dated chosen hours, and aggregate labour as the mass-weighted sum.
* `hours_path`: at every date hours are the chosen hours on dividend
  income, lie in `[0, 1)`, aggregate labour clears by construction as the
  weighted sum, and never exceeds total mass.
* `labour_transition_exists`: at every date, with dividend income in
  Stage 1107's coefficient form `θ i t * L`, there is exactly one positive
  labour level at which supplied labour equals itself (Stage 1107
  `labour_fixed`, dated). The wage is the dated price; joint consistency
  of the wage with `wageC` at the clearing level is Stage 1184's fixed
  point, not claimed here.
* `dividend_income_effect`: dividend income rises in the ownership share,
  and hours fall weakly in dividend income at the same wage: owners work
  less than non-owners at the same wage, at every date (Stage 1003
  `lopt_antitone_income`, dated).
* `stationary_recovers_A1`: on constant paths the dated hours and
  aggregate labour are the stationary tuple's, and Stage A1's resource
  identity `∑ μ (m + wℓ) + δK = Y` holds; with compute present the factor
  split is stated net of the compute bill, wage plus rent payments being
  the share `1 - γ` of compute-augmented output (Stage 1167
  `factor_shares`).
* `idle_corner_path`: Stage A2's idle corner, dated: type `i` works zero
  hours at date `t` exactly when `w t ≤ φ i * m i t`, while aggregate
  labour stays positive as long as some type is interior.
* `compute_raises_wage_path`: along the transition, deeper compute raises
  the dated wage level at given capital and labour (Stage 1174
  `compute_raises_wage`), so the wage path households face shifts up with
  the compute stock even though hours respond to dividends too.
* `fixed_labour_overstates` (NEGATIVE): when dividend income is high
  enough that `w t ≤ φ i * m i t` for every type, chosen aggregate labour
  is zero and output at chosen labour is zero, while the fixed-`L = 1`
  form of Stages 1174–1176 reports labour one and strictly positive
  output. Imposing `L = 1` overstates labour supply by the full unit and
  output by the whole fixed-labour output; wage clearing at fixed `L`
  need not be household-optimal.

**Built on.** Stage 1107 (`supply`, `supply_antitone`, `labour_fixed`,
`dividend_equilibrium`), Stage 1106 (`hoursAt`, `constant_plan_optimal`),
Stage A1 (`hoursAt_eq`, `equilibrium_exists_unique`, `household_optimal`,
`resources`), Stage A2 (`idle_type_possible`, `no_wage_only_type`),
Stage 1174 (`JointClearing`, `compute_raises_wage`), Stage 1167 (`Y`,
`wageC`, `rentC`, `factor_shares`, `output_pos`), Stage 1003 (`lopt`,
`lopt_mem`, `lopt_corner`, `lopt_antitone_income`, `works_iff`).

**Status: PARTIAL.** Hours, dividends and aggregate labour are derived
along the transition and dated clearing exists and is unique in
coefficient form, but the wage, net-return, capital and share paths are
supplied, not jointly solved: the wage is not yet required to equal
`wageC` at the clearing labour level date by date (Stage 1184), shares
are not yet endogenous (Stages 1181–1182), and worker saving feedback
into the capital path is Stage 1180.

**Not claimed.** Any number about a real economy.
-/

namespace TransitionDividendLabour

open scoped BigOperators
open Finset

variable {I : Type*} [Fintype I]

/-- Dated dividend income of type `i`: net return `ρ t` on its share
`x t i` of the dated capital stock `K t`, per unit mass. This is Stage
1107's `(r - δ) * (x i * K) / μ i` with every quantity dated. -/
noncomputable def dividend (ρ : ℕ → ℝ) (x : ℕ → I → ℝ) (K : ℕ → ℝ)
    (μ : I → ℝ) (i : I) (t : ℕ) : ℝ :=
  ρ t * (x t i * K t) / μ i

/-- Dated chosen hours: Stage 1003's `lopt` at the dated wage on dated
non-labour income `m t i`. -/
noncomputable def hours (w : ℕ → ℝ) (m : ℕ → I → ℝ) (φ : I → ℝ)
    (i : I) (t : ℕ) : ℝ :=
  LabourAllTypes.lopt (w t) (m t i) (φ i)

/-- Aggregate labour at date `t`: the mass-weighted sum of chosen hours. -/
noncomputable def labourAgg (μ : I → ℝ) (w : ℕ → ℝ) (m : ℕ → I → ℝ)
    (φ : I → ℝ) (t : ℕ) : ℝ :=
  ∑ i, μ i * hours w m φ i t

/-- **The hours path.** At every date, hours are the chosen hours on
dividend income, lie in `[0, 1)`, and aggregate labour is exactly the
mass-weighted sum, between zero and total mass. Labour clears at the
derived aggregate, not at an imposed constant. -/
theorem hours_path {μ φ : I → ℝ} {w : ℕ → ℝ} {m : ℕ → I → ℝ}
    (hw : ∀ t, 0 < w t) (hm : ∀ t i, 0 ≤ m t i) (hφ : ∀ i, 0 < φ i)
    (hμ : ∀ i, 0 ≤ μ i) (t : ℕ) :
    (∀ i, hours w m φ i t = LabourAllTypes.lopt (w t) (m t i) (φ i)) ∧
      (∀ i, 0 ≤ hours w m φ i t ∧ hours w m φ i t < 1) ∧
      labourAgg μ w m φ t = ∑ i, μ i * hours w m φ i t ∧
      0 ≤ labourAgg μ w m φ t ∧ labourAgg μ w m φ t ≤ ∑ i, μ i := by
  have hb : ∀ i, 0 ≤ hours w m φ i t ∧ hours w m φ i t < 1 := fun i =>
    LabourAllTypes.lopt_mem (w := w t) (m := m t i) (φ := φ i)
      (hw t) (hm t i) (hφ i)
  refine ⟨fun _ => rfl, hb, rfl, ?_, ?_⟩
  · exact Finset.sum_nonneg fun i _ => mul_nonneg (hμ i) (hb i).1
  · apply Finset.sum_le_sum
    intro i _
    calc μ i * hours w m φ i t ≤ μ i * 1 :=
          mul_le_mul_of_nonneg_left (hb i).2.le (hμ i)
      _ = μ i := mul_one _

/-- **Dated labour clearing exists and is unique.** At every date, with
dividend income in coefficient form `θ i t * L` (Stage 1107's form, with
`θ i t = ρ t * x t i * (K t / L) / μ i` along the transition), exactly one
positive labour level equates supplied labour to itself. This is Stage
1107 `labour_fixed` applied date by date; continuity of supply in `L`
(Stage 1107 `supply_continuous`) is inside that result. -/
theorem labour_transition_exists [Nonempty I] {μ φ : I → ℝ}
    {w : ℕ → ℝ} {θ : ℕ → I → ℝ}
    (hw : ∀ t, 0 < w t) (hμ : ∀ i, 0 < μ i) (hφ : ∀ i, 0 < φ i)
    (hθ : ∀ t i, 0 ≤ θ t i) (t : ℕ) :
    ∃! L : ℝ, 0 < L ∧ DividendHours.supply (w t) μ φ (θ t) L = L :=
  DividendHours.labour_fixed (I := I) (w := w t) (μ := μ) (φ := φ)
    (θ := θ t) (hw t) hμ hφ (hθ t)

omit [Fintype I] in
/-- **The dividend income effect, dated.** Dividend income is monotone in
the ownership share, and chosen hours are weakly decreasing in dividend
income at the same wage. A type whose share rises works weakly less;
owners work less than non-owners at the same wage, at every date. -/
theorem dividend_income_effect {μ φ : I → ℝ} {w ρ K : ℕ → ℝ}
    {x x' : ℕ → I → ℝ} {m m' : ℕ → I → ℝ}
    (hw : ∀ t, 0 < w t) (hφ : ∀ i, 0 < φ i)
    (hρ : ∀ t, 0 ≤ ρ t) (hK : ∀ t, 0 ≤ K t) (hμ : ∀ i, 0 < μ i)
    (hx : ∀ t i, x t i ≤ x' t i) (hm : ∀ t i, m t i ≤ m' t i)
    (t : ℕ) (i : I) :
    dividend ρ x K μ i t ≤ dividend ρ x' K μ i t ∧
      hours w m' φ i t ≤ hours w m φ i t := by
  constructor
  · unfold dividend
    exact (div_le_div_iff_of_pos_right (hμ i)).mpr
      (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right (hx t i) (hK t)) (hρ t))
  · exact LabourAllTypes.lopt_antitone_income (w := w t) (φ := φ i)
      (hw t) (hφ i) (m t i) (m' t i) (hm t i)

/-- **Constant paths recover Stage A1.** If the wage and dividend paths are
constant at a stationary dividend equilibrium's prices and incomes, dated
hours and aggregate labour are the stationary tuple's at every date, and
Stage A1's resource identity holds. With compute present, the factor
split net of the compute bill is the share `1 - γ` of compute-augmented
output (Stage 1167 `factor_shares`): the `γ` share is the compute bill,
not household income. -/
theorem stationary_recovers_A1 {μ φ κ : I → ℝ}
    {A α δ lam β K L w r gam : ℝ} {ℓ x m : I → ℝ}
    (S : IntegratedStationary.IsStationary μ m φ κ A α
      (LabourConverge.sstar α β δ) δ lam K L w r gam ℓ x)
    (hm : ∀ i, m i = (r - δ) * (x i * K) / μ i)
    (hℓ : ∀ i, ℓ i = LabourAllTypes.lopt w (m i) (φ i))
    (hμ : ∀ i, 0 < μ i) :
    (∀ i t, hours (fun _ => w) (fun _ i => m i) φ i t = ℓ i) ∧
      (∀ t, labourAgg μ (fun _ => w) (fun _ i => m i) φ t = L) ∧
      (∑ i, μ i * (m i + w * ℓ i)) + δ * K
        = FactorPrices.output A α K L ∧
      (∀ A₂ α₂ γ₂ K₂ L₂ C₂ : ℝ, 0 < K₂ → 0 < L₂ → 0 < C₂ →
        ComputeAugmentedProduction.wageC A₂ α₂ γ₂ K₂ L₂ C₂ * L₂
          + ComputeAugmentedProduction.rentC A₂ α₂ γ₂ K₂ L₂ C₂ * K₂
          = (1 - γ₂) * ComputeAugmentedProduction.Y A₂ α₂ γ₂ K₂ L₂ C₂) := by
  refine ⟨fun i _ => (hℓ i).symm, fun _ => ?_, ?_, ?_⟩
  · unfold labourAgg hours
    rw [S.clear]
    exact Finset.sum_congr rfl fun i _ => by
      congr 1
      exact (hℓ i).symm
  · exact StationaryDividendEquilibrium.resources (I := I) (μ := μ)
      (φ := φ) (κ := κ) (A := A) (α := α) (δ := δ) (lam := lam)
      (β := β) (K := K) (L := L) (w := w) (r := r) (γ := gam)
      (ℓ := ℓ) (x := x) (m := m) S hm hμ
  · intro A₂ α₂ γ₂ K₂ L₂ C₂ hK₂ hL₂ hC₂
    obtain ⟨h1, h2, -⟩ := ComputeAugmentedProduction.factor_shares
      A₂ α₂ γ₂ K₂ L₂ C₂ hK₂ hL₂ hC₂
    linarith

/-- **The idle corner, dated.** Type `i` works zero hours at date `t`
exactly when the wage does not exceed `φ i` times its dividend income —
Stage A2's `idle_type_possible` condition at a single date — while
aggregate labour remains strictly positive as long as some type is
interior. Individual idleness and positive aggregate labour coexist along
the transition, not only at the stationary state. -/
theorem idle_corner_path {μ φ : I → ℝ} {w : ℕ → ℝ} {m : ℕ → I → ℝ}
    (hw : ∀ t, 0 < w t) (hm : ∀ t i, 0 ≤ m t i) (hφ : ∀ i, 0 < φ i)
    (hμ : ∀ i, 0 < μ i) (t : ℕ) (i : I)
    (hj : ∃ j, φ j * m t j < w t) :
    (hours w m φ i t = 0 ↔ w t ≤ φ i * m t i) ∧
      0 < labourAgg μ w m φ t := by
  have hworks : ∀ j, 0 < hours w m φ j t ↔ φ j * m t j < w t := fun j =>
    LabourAllTypes.works_iff (w := w t) (m := m t j) (φ := φ j)
      (hw t) (hφ j)
  have hnonneg : 0 ≤ hours w m φ i t :=
    (LabourAllTypes.lopt_mem (w := w t) (m := m t i) (φ := φ i)
      (hw t) (hm t i) (hφ i)).1
  constructor
  · constructor
    · intro h0
      by_contra hc
      push Not at hc
      have : 0 < hours w m φ i t := (hworks i).mpr hc
      linarith
    · intro hc
      exact LabourAllTypes.lopt_corner (w := w t) (m := m t i)
        (φ := φ i) (hw t) (hφ i) hc
  · obtain ⟨j, hjj⟩ := hj
    apply Finset.sum_pos'
    · intro k _
      exact mul_nonneg (hμ k).le
        (LabourAllTypes.lopt_mem (w := w t) (m := m t k) (φ := φ k)
          (hw t) (hm t k) (hφ k)).1
    · exact ⟨j, Finset.mem_univ j,
        mul_pos (hμ j) ((hworks j).mpr hjj)⟩

/-- **Compute deepening raises the dated wage.** At given capital and
labour, a deeper compute stock raises the wage households face (Stage
1174 `compute_raises_wage`): the wage path shifts up with compute even
though hours also respond to dividend income. -/
theorem compute_raises_wage_path {A α γ K L p p' C D : ℝ}
    (hA : 0 < A) (hK : 0 < K) (hL : 0 < L) (hγ : 0 < γ) (hγ1 : γ < 1)
    (hαγ : α + γ < 1) (hp : 0 < p) (hp' : 0 < p') (hpp : p' < p)
    (hC : 0 < C) (hCD : C < D) :
    ComputeAugmentedProduction.wageC A α γ K L C
      < ComputeAugmentedProduction.wageC A α γ K L D :=
  (JointGoodsLabourComputeClearing.compute_raises_wage
    A α γ K L p p' hA hK hL hγ hγ1 hαγ hp hp' hpp).1 C D hC hCD

/-- **NEGATIVE: fixed labour overstates.** When dividend income is high
enough that every type is at the idle corner, chosen aggregate labour is
zero and output at chosen labour is zero, while the fixed-`L = 1` form
reports labour one and strictly positive output. The overstatement is the
full unit of labour and the whole fixed-labour output; clearing at fixed
`L` is not household-optimal. -/
theorem fixed_labour_overstates {μ φ : I → ℝ} {w : ℕ → ℝ}
    {m : ℕ → I → ℝ} {A α γ K C : ℝ}
    (hw : ∀ t, 0 < w t) (hφ : ∀ i, 0 < φ i)
    (hA : 0 < A) (hK : 0 < K) (hC : 0 < C) (hαγ : α + γ < 1)
    (t : ℕ) (hidle : ∀ i, w t ≤ φ i * m t i) :
    (∀ i, hours w m φ i t = 0) ∧ labourAgg μ w m φ t = 0 ∧
      (1 : ℝ) - labourAgg μ w m φ t = 1 ∧
      ComputeAugmentedProduction.Y A α γ K 0 C = 0 ∧
      0 < ComputeAugmentedProduction.Y A α γ K 1 C := by
  have hzero : ∀ i, hours w m φ i t = 0 := fun i =>
    LabourAllTypes.lopt_corner (w := w t) (m := m t i) (φ := φ i)
      (hw t) (hφ i) (hidle i)
  have hagg : labourAgg μ w m φ t = 0 := by
    unfold labourAgg
    exact Finset.sum_eq_zero fun i _ => by rw [hzero i, mul_zero]
  refine ⟨hzero, hagg, by rw [hagg]; norm_num, ?_, ?_⟩
  · unfold ComputeAugmentedProduction.Y
    rw [Real.zero_rpow (show (1 - α - γ) ≠ 0 by linarith)]
    ring
  · exact ComputeAugmentedProduction.output_pos A α γ K 1 C
      hA hK one_pos hC

end TransitionDividendLabour

#print axioms TransitionDividendLabour.dividend
#print axioms TransitionDividendLabour.hours
#print axioms TransitionDividendLabour.labourAgg
#print axioms TransitionDividendLabour.hours_path
#print axioms TransitionDividendLabour.labour_transition_exists
#print axioms TransitionDividendLabour.dividend_income_effect
#print axioms TransitionDividendLabour.stationary_recovers_A1
#print axioms TransitionDividendLabour.idle_corner_path
#print axioms TransitionDividendLabour.compute_raises_wage_path
#print axioms TransitionDividendLabour.fixed_labour_overstates
