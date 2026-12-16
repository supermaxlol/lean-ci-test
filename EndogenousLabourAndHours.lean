/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import DynamicComputeEquilibriumState
import LabourAllTypes
import HouseholdPlan
import ComputeAugmentedProduction
import TransitionDividendLabour
import LabourEquilibrium
import DividendHours

/-!
# Endogenous labour and hours (Stage 1248)

Wave 11 eliminates Stage 1244's supplied `DateConsistency` clause by
clause. This stage closes the labour clauses, `labour_eq` and
`labour_pos`, and the frozen-`ℓ` defect: hours are household best
responses at the joined economy's wage `wageC A α γ K L C`, which
itself depends on aggregate labour `L`, and aggregate labour is the
fixed point of the resulting map. No landed stage proves that fixed
point: Stage 1006 is goods-only, Stage 1107 takes the wage path as
given, and Stages 1184/1186 supply the hours consistency hypothesis.

**Income concept, recorded once.** Non-labour income in the joined
economy is dividend income: type `i` holds share `s.x i` of the rent
`rentC * K`, per unit mass `par.μ i`. It replaces the supplied
`par.m` of Stage 1024 in every theorem of this stage. The wage-only
type of `Valid.hm0` is therefore unavailable here (a positive share
means positive dividend income), and labour positivity does not run
through it: it is automatic, for the sign reason below. `par.m`
appears only in the goods-only regression, labelled as such.

**The sign check.** The wage falls in `L` (`wageC` is proportional to
`L ^ (-α - γ)`) and dividend income rises in `L` (rent times capital
is `α * Y`, proportional to `L ^ (1 - α - γ)`). Both effects reduce
chosen hours, and they combine exactly: output cancels in the ratio
of dividend income to the wage, leaving

`hoursOf i = max 0 ((1 - φ i * α * s.x i * L / (par.μ i * (1 - α - γ))) / (1 + φ i))`

for `L > 0`. So the labour map is antitone and continuous on
`(0, ∞)`, bounded above by `∑ i, par.μ i / (1 + φ i) < 1`, and
bounded below near zero by that bound minus a linear term. The fixed
point therefore exists, is unique, lies in `(0, 1)`, and needs no
interiority hypothesis: at small aggregate labour the wage is large
and dividend income is small, so some type always works. The idle
corner is real at large `L` — a type with a large share stops
working — but an all-idle fixed point does not exist.

Two strengthenings of the landed hypotheses are named, not hidden:
every type has positive mass (`∀ i, 0 < par.μ i`; `Valid` gives this
only at `par.i0`, and per-capita dividend income divides by mass),
and masses sum to one (`∑ i, par.μ i = 1`; `Valid` does not state
it). Shares are on the simplex.

* `dividendIncome_aggregate`: mass-weighted dividend income is
  exactly the rent bill `rentC * K`; no income is created.
* `hoursOf_eq`: the explicit hours formula above.
* `labourMap_antitone`, `labourMap_continuousOn_bounds`: the map is
  antitone and continuous on `(0, ∞)`, with values in
  `[0, ∑ i, par.μ i / (1 + φ i)]` and that bound below one.
* `labour_fixed_point_exists_unique`: a unique `L ∈ (0, 1)` with
  `L = labourMap par s C L`, and some type works a positive amount
  there — `labour_pos` derived, interiority not assumed.
* `hours_optimal`: at the fixed point each type's hours meet
  `HouseholdPlan.Intra` at the wage and dividend income, and
  aggregate to `L` — `labour_eq` derived. Successor hours in the
  joined transition are `hoursOf` at the successor state (consumed
  in Stage 1255), not the frozen `s.ℓ`.
* `wage_rent_consistency`: factor prices positive, factor bills
  exhaust output, aggregate dividend income is the capital share
  `α * Y` of output — the income identity Stage 1249 consumes.
* `all_idle_labour_zero` (NEGATIVE): if every type is at the idle
  corner at some `L > 0` then aggregate chosen labour is zero and
  `L` is not a fixed point; fixed labour at such a date overstates
  chosen labour by the whole unit (Stage 1179's warning, at the
  joined wage).
* `labour_regressions`: the goods-only equilibrium of Stage 1006 at
  supplied incomes `par.m`, the supplied-wage fixed point of
  Stage 1107, and the fixed-labour overstatement form, each in its
  own income concept, none conflated with the dividend-income fixed
  point above.

**Built on.** Stage 1237 (`ComputeEquilibriumParams`, `ParamsValid`,
`DynamicState`), Stage 1003 (`lopt`, `lopt_mem`, `works_iff`),
`HouseholdPlan.Intra`/`intra_iff_lopt`, Stage 1167 (`wageC`,
`rentC`, `prices_pos`, `factor_shares`), Stage 1179
(`fixed_labour_overstates`), Stage 1006
(`exists_unique_equilibrium`), Stage 1107 (`labour_fixed`).

**Status: PARTIAL.** Hours and aggregate labour are derived at given
stocks, shares and compute quantity `C`. The compute quantity, the
share transition, expenditure and saving are later stages of this
wave; the successor-hours join into the transition is stated here
and consumed in Stage 1255, not proved as a transition theorem here.

**Not claimed.** Any number about a real economy.
-/

namespace EndogenousLabourAndHours

open Finset DynamicComputeEquilibriumState

variable {I κ J P : Type*} [Fintype I] [DecidableEq I] [Fintype J]
  [DecidableEq J]

/-- Dividend income of type `i`: its share `s.x i` of the rent bill
`rentC * K`, per unit mass. This replaces the supplied `par.m` in
the joined economy. -/
noncomputable def dividendIncome (par : ComputeEquilibriumParams I κ J)
    (s : DynamicState I P) (L C : ℝ) (i : I) : ℝ :=
  s.x i * (ComputeAugmentedProduction.rentC par.A par.α par.γ s.K L C * s.K)
    / par.μ i

/-- Chosen hours of type `i` at aggregate labour `L` and compute
quantity `C`: the Stage 1003 optimum at the joined wage on dividend
income. -/
noncomputable def hoursOf (par : ComputeEquilibriumParams I κ J)
    (s : DynamicState I P) (L C : ℝ) (i : I) : ℝ :=
  LabourAllTypes.lopt
    (ComputeAugmentedProduction.wageC par.A par.α par.γ s.K L C)
    (dividendIncome par s L C i) (par.φ i)

/-- Aggregate chosen labour at candidate aggregate `L`: the
mass-weighted sum of chosen hours. The equilibrium labour of the
date is its fixed point. -/
noncomputable def labourMap (par : ComputeEquilibriumParams I κ J)
    (s : DynamicState I P) (C L : ℝ) : ℝ :=
  ∑ i, par.μ i * hoursOf par s L C i

omit [DecidableEq I] [Fintype J] [DecidableEq J] in
/-- Mass-weighted dividend income is exactly the rent bill: shares
on the simplex distribute the whole rent and nothing else. -/
theorem dividendIncome_aggregate (par : ComputeEquilibriumParams I κ J)
    (s : DynamicState I P) (L C : ℝ)
    (hμ : ∀ i, 0 < par.μ i) (hx : VotedOwnership.Simplex s.x) :
    ∑ i, par.μ i * dividendIncome par s L C i
      = ComputeAugmentedProduction.rentC par.A par.α par.γ s.K L C * s.K := by
  have hterm : ∀ i : I, par.μ i * dividendIncome par s L C i
      = s.x i * (ComputeAugmentedProduction.rentC par.A par.α par.γ s.K L C
          * s.K) := by
    intro i
    unfold dividendIncome
    rw [mul_comm (par.μ i), div_mul_cancel₀ _ (hμ i).ne']
  rw [Finset.sum_congr rfl fun i _ => hterm i, ← Finset.sum_mul, hx.2,
    one_mul]

omit [DecidableEq I] [Fintype J] [DecidableEq J] in
/-- **The explicit hours formula.** Output cancels in the ratio of
dividend income to the wage: chosen hours are the wage-only hours
`1 / (1 + φ i)` cut down linearly in aggregate labour, with slope
proportional to the type's share. Both the falling wage and the
rising dividend income push hours down as `L` rises. -/
theorem hoursOf_eq (par : ComputeEquilibriumParams I κ J)
    (s : DynamicState I P) (C L : ℝ) (V : ParamsValid par)
    (hμ : ∀ i, 0 < par.μ i) (hK : 0 < s.K) (hC : 0 < C) (hL : 0 < L)
    (i : I) :
    hoursOf par s L C i
      = max 0 ((1 - par.φ i * par.α * s.x i * L
          / (par.μ i * (1 - par.α - par.γ))) / (1 + par.φ i)) := by
  have hY : 0 < ComputeAugmentedProduction.Y par.A par.α par.γ s.K L C :=
    ComputeAugmentedProduction.output_pos par.A par.α par.γ s.K L C
      V.toValid.hA hK hL hC
  have hfs := ComputeAugmentedProduction.factor_shares par.A par.α par.γ
    s.K L C hK hL hC
  have hlab : (0 : ℝ) < 1 - par.α - par.γ := by linarith [V.hαγ]
  have hm : dividendIncome par s L C i
      = s.x i * (par.α
          * ComputeAugmentedProduction.Y par.A par.α par.γ s.K L C)
        / par.μ i := by
    unfold dividendIncome
    rw [hfs.1]
  have hwage : ComputeAugmentedProduction.wageC par.A par.α par.γ s.K L C
      = (1 - par.α - par.γ)
          * ComputeAugmentedProduction.Y par.A par.α par.γ s.K L C / L := by
    rw [eq_div_iff hL.ne']
    exact hfs.2.1
  unfold hoursOf LabourAllTypes.lopt LabourChoice.lstar
  rw [hm, hwage]
  congr 1
  have hφ1 : (1 : ℝ) + par.φ i ≠ 0 := by
    have := V.toValid.hφ i
    positivity
  field_simp [hL.ne', (hμ i).ne', hY.ne', hlab.ne', hφ1]

omit [DecidableEq I] [Fintype J] [DecidableEq J] in
/-- The labour map is antitone on positive aggregate labour: more
aggregate labour means a lower wage and higher dividend income, and
both reduce every type's hours. -/
theorem labourMap_antitone (par : ComputeEquilibriumParams I κ J)
    (s : DynamicState I P) (C : ℝ) (V : ParamsValid par)
    (hμ : ∀ i, 0 < par.μ i) (hx : VotedOwnership.Simplex s.x)
    (hK : 0 < s.K) (hC : 0 < C) {L₁ L₂ : ℝ} (hL₁ : 0 < L₁)
    (h : L₁ ≤ L₂) :
    labourMap par s C L₂ ≤ labourMap par s C L₁ := by
  have hlab : (0 : ℝ) < 1 - par.α - par.γ := by linarith [V.hαγ]
  unfold labourMap
  apply Finset.sum_le_sum
  intro i _
  rw [hoursOf_eq par s C L₂ V hμ hK hC (lt_of_lt_of_le hL₁ h) i,
    hoursOf_eq par s C L₁ V hμ hK hC hL₁ i]
  apply mul_le_mul_of_nonneg_left _ (hμ i).le
  apply max_le_max_left
  apply div_le_div_of_nonneg_right _ (by linarith [V.toValid.hφ i])
  have hc : 0 ≤ par.φ i * par.α * s.x i
      / (par.μ i * (1 - par.α - par.γ)) :=
    div_nonneg
      (mul_nonneg (mul_nonneg (V.toValid.hφ i).le V.toValid.hα.le)
        (hx.1 i))
      (mul_nonneg (hμ i).le hlab.le)
  have h1 : par.φ i * par.α * s.x i * L₁
        / (par.μ i * (1 - par.α - par.γ))
      ≤ par.φ i * par.α * s.x i * L₂
        / (par.μ i * (1 - par.α - par.γ)) := by
    have heq : ∀ L : ℝ, par.φ i * par.α * s.x i * L
          / (par.μ i * (1 - par.α - par.γ))
        = (par.φ i * par.α * s.x i
            / (par.μ i * (1 - par.α - par.γ))) * L := by
      intro L
      ring
    rw [heq L₁, heq L₂]
    exact mul_le_mul_of_nonneg_left h hc
  linarith

omit [DecidableEq I] [Fintype J] [DecidableEq J] in
/-- The labour map is continuous on `(0, ∞)` and bounded: values
lie between zero and the wage-only aggregate
`∑ i, par.μ i / (1 + φ i)`, which is below one when masses sum to
one. The lower linear bound near zero is what makes the fixed
point positive without an interiority hypothesis. -/
theorem labourMap_continuousOn_bounds (par : ComputeEquilibriumParams I κ J)
    (s : DynamicState I P) (C : ℝ) (V : ParamsValid par)
    (hμ : ∀ i, 0 < par.μ i) (hμsum : ∑ i, par.μ i = 1)
    (hx : VotedOwnership.Simplex s.x) (hK : 0 < s.K) (hC : 0 < C) :
    ContinuousOn (labourMap par s C) (Set.Ioi 0) ∧
    (∀ L : ℝ, 0 < L → 0 ≤ labourMap par s C L ∧
      labourMap par s C L ≤ ∑ i, par.μ i / (1 + par.φ i)) ∧
    ∑ i, par.μ i / (1 + par.φ i) < 1 := by
  have hlab : (0 : ℝ) < 1 - par.α - par.γ := by linarith [V.hαγ]
  have hform : ∀ L : ℝ, 0 < L → labourMap par s C L
      = ∑ i, par.μ i * max 0 ((1 - par.φ i * par.α * s.x i * L
          / (par.μ i * (1 - par.α - par.γ))) / (1 + par.φ i)) := by
    intro L hL
    unfold labourMap
    exact Finset.sum_congr rfl fun i _ =>
      by rw [hoursOf_eq par s C L V hμ hK hC hL i]
  have hcont : ContinuousOn (labourMap par s C) (Set.Ioi 0) := by
    have hcont' : ContinuousOn
        (fun L => ∑ i, par.μ i * max 0 ((1 - par.φ i * par.α * s.x i * L
            / (par.μ i * (1 - par.α - par.γ))) / (1 + par.φ i)))
        (Set.Ioi 0) := by
      apply Continuous.continuousOn
      apply continuous_finsetSum
      intro i _
      apply Continuous.mul continuous_const
      apply Continuous.max continuous_const
      apply Continuous.div_const
      apply Continuous.sub continuous_const
      apply Continuous.div_const
      exact continuous_const.mul continuous_id
    exact hcont'.congr (fun L hL => hform L hL)
  have hbound : ∀ L : ℝ, 0 < L → 0 ≤ labourMap par s C L ∧
      labourMap par s C L ≤ ∑ i, par.μ i / (1 + par.φ i) := by
    intro L hL
    rw [hform L hL]
    constructor
    · apply Finset.sum_nonneg
      intro i _
      exact mul_nonneg (hμ i).le (le_max_left 0 _)
    · apply Finset.sum_le_sum
      intro i _
      have hc : 0 ≤ par.φ i * par.α * s.x i * L
          / (par.μ i * (1 - par.α - par.γ)) :=
        div_nonneg
          (mul_nonneg
            (mul_nonneg (mul_nonneg (V.toValid.hφ i).le
              V.toValid.hα.le) (hx.1 i)) hL.le)
          (mul_nonneg (hμ i).le hlab.le)
      have hmax : max 0 ((1 - par.φ i * par.α * s.x i * L
            / (par.μ i * (1 - par.α - par.γ))) / (1 + par.φ i))
          ≤ 1 / (1 + par.φ i) := by
        apply max_le
        · exact div_nonneg zero_le_one
            (by linarith [V.toValid.hφ i])
        · apply div_le_div_of_nonneg_right _
            (by linarith [V.toValid.hφ i])
          linarith
      calc par.μ i * max 0 ((1 - par.φ i * par.α * s.x i * L
              / (par.μ i * (1 - par.α - par.γ))) / (1 + par.φ i))
          ≤ par.μ i * (1 / (1 + par.φ i)) :=
            mul_le_mul_of_nonneg_left hmax (hμ i).le
        _ = par.μ i / (1 + par.φ i) := by ring
  have hlt : ∑ i, par.μ i / (1 + par.φ i) < 1 := by
    have hterm : ∀ i : I, par.μ i / (1 + par.φ i) < par.μ i := by
      intro i
      exact div_lt_self (hμ i) (by linarith [V.toValid.hφ i])
    calc ∑ i, par.μ i / (1 + par.φ i)
        < ∑ i, par.μ i :=
          Finset.sum_lt_sum (fun i _ => (hterm i).le)
            ⟨par.i0, Finset.mem_univ par.i0, hterm par.i0⟩
      _ = 1 := hμsum
  exact ⟨hcont, hbound, hlt⟩

omit [DecidableEq I] [Fintype J] [DecidableEq J] in
/-- **The labour fixed point exists and is unique.** Aggregate
labour is the mass-weighted sum of hours chosen at the wage that
aggregate labour itself determines, at dividend income from shares.
It lies in `(0, 1)`, and some type works a positive amount there:
labour positivity is derived, not assumed. Uniqueness is the
antitonicity of the map. -/
theorem labour_fixed_point_exists_unique
    (par : ComputeEquilibriumParams I κ J) (s : DynamicState I P)
    (C : ℝ) (V : ParamsValid par) (hμ : ∀ i, 0 < par.μ i)
    (hμsum : ∑ i, par.μ i = 1) (hx : VotedOwnership.Simplex s.x)
    (hK : 0 < s.K) (hC : 0 < C) :
    ∃! L : ℝ, 0 < L ∧ L < 1 ∧ L = labourMap par s C L ∧
      ∃ i, 0 < hoursOf par s L C i := by
  obtain ⟨hcont, hbound, hlt⟩ :=
    labourMap_continuousOn_bounds par s C V hμ hμsum hx hK hC
  have hlab : (0 : ℝ) < 1 - par.α - par.γ := by linarith [V.hαγ]
  set M₀ : ℝ := ∑ i, par.μ i / (1 + par.φ i) with hM₀
  have hM₀pos : 0 < M₀ := by
    apply Finset.sum_pos _ ⟨par.i0, Finset.mem_univ par.i0⟩
    intro i _
    exact div_pos (hμ i) (by linarith [V.toValid.hφ i])
  set B : ℝ := ∑ i, par.μ i * (par.φ i * par.α * s.x i
    / (par.μ i * (1 - par.α - par.γ)) / (1 + par.φ i)) with hB
  have hBnn : 0 ≤ B := by
    apply Finset.sum_nonneg
    intro i _
    apply mul_nonneg (hμ i).le
    apply div_nonneg _ (by linarith [V.toValid.hφ i])
    exact div_nonneg
      (mul_nonneg (mul_nonneg (V.toValid.hφ i).le V.toValid.hα.le)
        (hx.1 i))
      (mul_nonneg (hμ i).le hlab.le)
  have hlower : ∀ L : ℝ, 0 < L → M₀ - B * L ≤ labourMap par s C L := by
    intro L hL
    have hform : labourMap par s C L
        = ∑ i, par.μ i * max 0 ((1 - par.φ i * par.α * s.x i * L
            / (par.μ i * (1 - par.α - par.γ))) / (1 + par.φ i)) := by
      unfold labourMap
      exact Finset.sum_congr rfl fun i _ =>
        by rw [hoursOf_eq par s C L V hμ hK hC hL i]
    rw [hform]
    have hterm : ∀ i : I, par.μ i / (1 + par.φ i)
          - par.μ i * (par.φ i * par.α * s.x i
              / (par.μ i * (1 - par.α - par.γ)) / (1 + par.φ i)) * L
        ≤ par.μ i * max 0 ((1 - par.φ i * par.α * s.x i * L
            / (par.μ i * (1 - par.α - par.γ))) / (1 + par.φ i)) := by
      intro i
      have hle : (1 - par.φ i * par.α * s.x i * L
            / (par.μ i * (1 - par.α - par.γ))) / (1 + par.φ i)
          ≤ max 0 ((1 - par.φ i * par.α * s.x i * L
            / (par.μ i * (1 - par.α - par.γ))) / (1 + par.φ i)) :=
        le_max_right 0 _
      have := mul_le_mul_of_nonneg_left hle (hμ i).le
      have heq : par.μ i * ((1 - par.φ i * par.α * s.x i * L
            / (par.μ i * (1 - par.α - par.γ))) / (1 + par.φ i))
          = par.μ i / (1 + par.φ i)
            - par.μ i * (par.φ i * par.α * s.x i
                / (par.μ i * (1 - par.α - par.γ))
                / (1 + par.φ i)) * L := by
        have hφ1 : (1 : ℝ) + par.φ i ≠ 0 := by
          have := V.toValid.hφ i
          positivity
        field_simp [(hμ i).ne', hlab.ne', hφ1]
      linarith
    calc M₀ - B * L
        = ∑ i, (par.μ i / (1 + par.φ i)
            - par.μ i * (par.φ i * par.α * s.x i
                / (par.μ i * (1 - par.α - par.γ))
                / (1 + par.φ i)) * L) := by
          rw [Finset.sum_sub_distrib, ← Finset.sum_mul]
      _ ≤ ∑ i, par.μ i * max 0 ((1 - par.φ i * par.α * s.x i * L
            / (par.μ i * (1 - par.α - par.γ))) / (1 + par.φ i)) :=
          Finset.sum_le_sum fun i _ => hterm i
  set L₀ : ℝ := M₀ / (2 * (B + 1)) with hL₀
  have hL₀pos : 0 < L₀ :=
    div_pos hM₀pos (by linarith)
  have hL₀lt : L₀ < 1 := by
    have h1 : L₀ ≤ M₀ / 2 := by
      apply div_le_div_of_nonneg_left hM₀pos.le (by norm_num)
      linarith
    linarith
  have hg₀ : 0 < labourMap par s C L₀ - L₀ := by
    have h := hlower L₀ hL₀pos
    have heq : (B + 1) * L₀ = M₀ / 2 := by
      rw [hL₀]
      have hB1 : B + 1 ≠ 0 := by linarith
      field_simp [hB1]
    linarith
  have hg₁ : labourMap par s C 1 - 1 < 0 := by
    have h := (hbound 1 one_pos).2
    linarith
  have hcontIcc : ContinuousOn (fun L => labourMap par s C L - L)
      (Set.Icc L₀ 1) :=
    (hcont.mono (fun x hx => lt_of_lt_of_le hL₀pos hx.1)).sub
      continuousOn_id
  obtain ⟨L, hLmem, hLfix⟩ := intermediate_value_Icc' hL₀lt.le hcontIcc
    ⟨hg₁.le, hg₀.le⟩
  have hLeq : L = labourMap par s C L := by
    have : labourMap par s C L - L = 0 := hLfix
    linarith
  have hLpos : 0 < L := lt_of_lt_of_le hL₀pos hLmem.1
  have hLlt : L < 1 := by
    have h := (hbound L hLpos).2
    linarith
  have hworks : ∃ i, 0 < hoursOf par s L C i := by
    by_contra hcon
    push Not at hcon
    have hzero : labourMap par s C L = 0 := by
      unfold labourMap
      apply Finset.sum_eq_zero
      intro i _
      have hnn : 0 ≤ hoursOf par s L C i := by
        rw [hoursOf_eq par s C L V hμ hK hC hLpos i]
        exact le_max_left 0 _
      have : hoursOf par s L C i = 0 := le_antisymm (hcon i) hnn
      rw [this, mul_zero]
    linarith
  refine ⟨L, ⟨hLpos, hLlt, hLeq, hworks⟩, ?_⟩
  rintro L' ⟨hL'pos, -, hL'eq, -⟩
  rcases lt_trichotomy L' L with h | h | h
  · have hanti := labourMap_antitone par s C V hμ hx hK hC hL'pos h.le
    linarith
  · exact h
  · have hanti := labourMap_antitone par s C V hμ hx hK hC hLpos h.le
    linarith

omit [DecidableEq I] [Fintype J] [DecidableEq J] in
/-- At the fixed point, every type's hours are intratemporally
optimal at the wage and dividend income, and aggregate to labour:
the `labour_eq` clause, derived. Successor hours are `hoursOf` at
the successor state, not a frozen field. -/
theorem hours_optimal (par : ComputeEquilibriumParams I κ J)
    (s : DynamicState I P) (C L : ℝ) (V : ParamsValid par)
    (hμ : ∀ i, 0 < par.μ i) (hx : VotedOwnership.Simplex s.x)
    (hK : 0 < s.K) (hC : 0 < C) (hL : 0 < L)
    (hfix : L = labourMap par s C L) :
    (∀ i, HouseholdPlan.Intra
        (ComputeAugmentedProduction.wageC par.A par.α par.γ s.K L C)
        (par.φ i)
        (dividendIncome par s L C i
          + ComputeAugmentedProduction.wageC par.A par.α par.γ s.K L C
            * hoursOf par s L C i)
        (hoursOf par s L C i)) ∧
    ∑ i, par.μ i * hoursOf par s L C i = L := by
  have hprices := ComputeAugmentedProduction.prices_pos par.A par.α par.γ
    s.K L C V.toValid.hα V.hγ V.hαγ V.toValid.hA hK hL hC
  constructor
  · intro i
    have hm : 0 ≤ dividendIncome par s L C i := by
      unfold dividendIncome
      exact div_nonneg
        (mul_nonneg (hx.1 i) (mul_nonneg hprices.1.le hK.le))
        (hμ i).le
    have hnn : 0 ≤ hoursOf par s L C i :=
      (LabourAllTypes.lopt_mem (w :=
          ComputeAugmentedProduction.wageC par.A par.α par.γ s.K L C)
        (m := dividendIncome par s L C i) (φ := par.φ i)
        hprices.2.1 hm (V.toValid.hφ i)).1
    exact (HouseholdPlan.intra_iff_lopt hprices.2.1 hm
      (V.toValid.hφ i) hnn).mpr rfl
  · exact hfix.symm

omit [DecidableEq I] [Fintype J] [DecidableEq J] in
/-- Wage and rent consistency at derived labour: factor prices are
positive, factor bills exhaust output, and aggregate dividend
income is the capital share of output. -/
theorem wage_rent_consistency (par : ComputeEquilibriumParams I κ J)
    (s : DynamicState I P) (C L : ℝ) (V : ParamsValid par)
    (hμ : ∀ i, 0 < par.μ i) (hx : VotedOwnership.Simplex s.x)
    (hK : 0 < s.K) (hC : 0 < C) (hL : 0 < L) :
    0 < ComputeAugmentedProduction.rentC par.A par.α par.γ s.K L C ∧
    0 < ComputeAugmentedProduction.wageC par.A par.α par.γ s.K L C ∧
    ComputeAugmentedProduction.wageC par.A par.α par.γ s.K L C * L
      + ComputeAugmentedProduction.rentC par.A par.α par.γ s.K L C * s.K
      + ComputeAugmentedProduction.rC par.A par.α par.γ s.K L C * C
      = ComputeAugmentedProduction.Y par.A par.α par.γ s.K L C ∧
    ∑ i, par.μ i * dividendIncome par s L C i
      = par.α * ComputeAugmentedProduction.Y par.A par.α par.γ s.K L C := by
  have hprices := ComputeAugmentedProduction.prices_pos par.A par.α par.γ
    s.K L C V.toValid.hα V.hγ V.hαγ V.toValid.hA hK hL hC
  have hfs := ComputeAugmentedProduction.factor_shares par.A par.α par.γ
    s.K L C hK hL hC
  refine ⟨hprices.1, hprices.2.1, by linarith [hfs.1, hfs.2.1, hfs.2.2],
    ?_⟩
  rw [dividendIncome_aggregate par s L C hμ hx, hfs.1]

omit [DecidableEq I] [Fintype J] [DecidableEq J] in
/-- **NEGATIVE: all-idle is not a fixed point.** At any positive
candidate labour where every type is at the idle corner, chosen
aggregate labour is zero, so the candidate is not equilibrium
labour; and fixed labour `L = 1` at such a date overstates chosen
labour by the whole unit. Interiority of the fixed point is a
theorem above, not a hypothesis — this is the boundary that makes
that content visible. -/
theorem all_idle_labour_zero (par : ComputeEquilibriumParams I κ J)
    (s : DynamicState I P) (C L : ℝ) (_V : ParamsValid par)
    (_hμ : ∀ i, 0 < par.μ i) (_hx : VotedOwnership.Simplex s.x)
    (_hK : 0 < s.K) (_hC : 0 < C) (hL : 0 < L)
    (hidle : ∀ i, hoursOf par s L C i = 0) :
    labourMap par s C L = 0 ∧ L ≠ labourMap par s C L ∧
    (1 : ℝ) - labourMap par s C L = 1 := by
  have hzero : labourMap par s C L = 0 := by
    unfold labourMap
    exact Finset.sum_eq_zero fun i _ => by rw [hidle i, mul_zero]
  refine ⟨hzero, by rw [hzero]; exact ne_of_gt hL, by rw [hzero]; norm_num⟩

omit [DecidableEq I] [Fintype J] [DecidableEq J] in
/-- Regressions in their own income concepts, none conflated with
the dividend-income fixed point: the goods-only equilibrium at
supplied incomes `par.m` (Stage 1006), the supplied-wage fixed
point (Stage 1107), and fixed labour overstating chosen labour at
an all-idle date (Stage 1179). Unit labour `L = 1` is a parameter
restriction in Stages 1184/1186, not a theorem of this stage. -/
theorem labour_regressions (par : ComputeEquilibriumParams I κ J)
    (s : DynamicState I P) (V : ParamsValid par)
    (hμ : ∀ i, 0 < par.μ i) (hK : 0 < s.K) :
    (∃! L : ℝ, 0 < L ∧ L = LabourAggregate.Lsup par.μ par.m par.φ
        (FactorPrices.wage par.A par.α s.K L)) ∧
    (∀ (w : ℝ) (θ : I → ℝ), 0 < w → (∀ i, 0 ≤ θ i) →
      ∃! L : ℝ, 0 < L ∧ DividendHours.supply w par.μ par.φ θ L = L) ∧
    (∀ (w : ℕ → ℝ) (m : ℕ → I → ℝ) (A α γ K C : ℝ) (t : ℕ),
      (∀ t, 0 < w t) → 0 < A → 0 < K → 0 < C → α + γ < 1 →
      (∀ i, w t ≤ par.φ i * m t i) →
      TransitionDividendLabour.labourAgg par.μ w m par.φ t = 0 ∧
      (1 : ℝ) - TransitionDividendLabour.labourAgg par.μ w m par.φ t
        = 1) := by
  have : Nonempty I := ⟨par.i0⟩
  refine ⟨?_, ?_, ?_⟩
  · exact LabourEquilibrium.exists_unique_equilibrium par.μ par.m par.φ
      par.A par.α s.K (fun i => (hμ i).le) V.toValid.hm V.toValid.hφ
      V.toValid.hα V.toValid.hα1 V.toValid.hA hK par.i0 V.toValid.hm0
      V.toValid.hμ0
  · intro w θ hw hθ
    exact DividendHours.labour_fixed (I := I) (w := w) (μ := par.μ)
      (φ := par.φ) (θ := θ) hw hμ V.toValid.hφ hθ
  · intro w m A α γ K C t hw hA hK' hC hαγ hidle
    have h := TransitionDividendLabour.fixed_labour_overstates
      (μ := par.μ) (φ := par.φ) (w := w) (m := m) (A := A) (α := α)
      (γ := γ) (K := K) (C := C) hw V.toValid.hφ hA hK' hC hαγ t hidle
    exact ⟨h.2.1, h.2.2.1⟩

end EndogenousLabourAndHours

#print axioms EndogenousLabourAndHours.dividendIncome
#print axioms EndogenousLabourAndHours.hoursOf
#print axioms EndogenousLabourAndHours.labourMap
#print axioms EndogenousLabourAndHours.dividendIncome_aggregate
#print axioms EndogenousLabourAndHours.hoursOf_eq
#print axioms EndogenousLabourAndHours.labourMap_antitone
#print axioms EndogenousLabourAndHours.labourMap_continuousOn_bounds
#print axioms EndogenousLabourAndHours.labour_fixed_point_exists_unique
#print axioms EndogenousLabourAndHours.hours_optimal
#print axioms EndogenousLabourAndHours.wage_rent_consistency
#print axioms EndogenousLabourAndHours.all_idle_labour_zero
#print axioms EndogenousLabourAndHours.labour_regressions
