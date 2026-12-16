/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import EndogenousLabourAndHours
import HouseholdComputeDemand
import CRRAComputeHouseholds
import NoBorrowingComputeEquilibrium
import UnequalPatienceComputeGE
import HouseholdBestResponseCorrespondence
import OptimalComputeRetentionPayout
import ComputeBudgetWalrasConsistency
import ComputeMarketClearingMap
import PartialDepreciationHouseholdSaving
import HouseholdSaving
import ComputationalOwnershipEquilibrium
import JointHouseholdSaving
import IntegratedStationary
import ConstrainedShares
import FactorPrices

/-!
# Endogenous income, expenditure and saving (Stage 1249)

Wave 11 eliminates Stage 1244's supplied `DateConsistency` clause by
clause. Stage 1248 derived hours and aggregate labour at the joined
wage. This stage derives household income, saving and expenditure at
that wage, and names the distribution margin as the absorber that
meets the slack-price spending equation `θ * expenditure = γ * Y`.
It closes the `expenditure_pos` and `savings_nonneg` clauses and the
income side of Stage 1243's `BudgetConsistent`, whose `income_le`
clause becomes an equality at the derived fields.

**Income concept, continued from Stage 1248.** Type `i`'s income is
wage income at chosen hours, plus dividend income (its share of the
rent bill, per unit mass), plus its share of the aggregate
distribution `D`: distribution shares are ownership shares per unit
mass, `distShare i = s.x i / par.μ i`, so mass-weighted distributions
are exactly `D`. Aggregate income is then the wage bill plus the
rent bill plus `D`, with nothing created.

**Saving concept, recorded once.** Saving is Stage 1183's
no-borrowing saving, `max 0 (desiredSaving (par.βi i) Rg W y)`, at
resources in hand `W` equal to current income and expected future
income `y` equal to current income — the stationary expectation,
named as such. Future income is not derived here; a non-stationary
expectation is a later stage's content. At `W = y` desired saving is
the fraction `(βi * Rg - 1) / (Rg * (1 + βi))` of income, so actual
saving is `marginalSavingRate (par.βi i) Rg * income` with the rate
in `[0, 1)`: the no-borrowing constraint binds exactly when
`βi * Rg ≤ 1`, with Stage 1183's wedge and shortfall identity, and
the Euler equality `Rg * saving + income = βi * Rg * (income -
saving)` holds when it does not. The Stage 1178 CRRA saving share
`savingShare par.σ (par.βi i) Rg` is a different object (an
infinite-horizon share, defined rather than derived as an argmax);
it is not the saving concept here and appears only in the
regressions, in its own form.

**The absorber and its bounds.** Expenditure is aggregate income
less aggregate saving. Because every marginal saving rate is below
one, expenditure is affine in the distribution with slope
`1 - ∑ i, s.x i * marginalSavingRate (par.βi i) Rg ∈ (0, 1]`:
marginal distributions are never fully saved in this saving
concept, so the absorber cannot fail by full absorption. It can
fail by bound: the distribution is capped by free cash after the
reserve earmarking (Stage 1212 interface, `Dmax` here), and it
cannot reduce expenditure below its zero-distribution level. Both
failures are stated exactly, as the NEGATIVE below. The required
distribution for the spending target `γ * Y / θ` is explicit, and
existence in `[0, Dmax]` is equivalent to the two endpoint
inequalities. Interior taste `0 < par.θ < 1` is a named
strengthening of `ParamsValid` (which gives `par.θ ∈ [0, 1]`):
at `par.θ = 0` the spending target is not finite, and at
`par.θ = 1` household demand has no interior best response.

**Saving weights are not identified.** The share-step weights
`par.κ` of Stage 1024 remain supplied. The saving choice above is
driven by patience `par.βi`, but the share transition cannot
identify the two: `saveStep` is invariant under positive rescaling
of its weights, so weights different from `par.βi` generate the
same successor shares. Identifying `par.κ` with `par.βi` is a
modelling choice for the issuance stage, not a derivation, and is
not made here. What patience does determine is the aggregate
saving weight `aggPatience par.βi s.x`, bounded between the least
and most patient types (Stage 1181).

* `income_aggregate`: mass-weighted income is the wage bill plus
  the rent bill plus the distribution.
* `savings_nonneg_identity`: per-type income is non-negative at
  non-negative distributions and saving is the marginal rate times
  income; aggregate saving is non-negative — `savings_nonneg`
  derived; expenditure plus saving exhausts factor income plus
  distribution; rates lie in `[0, 1)`; the constrained region,
  wedge, shortfall identity and Euler equality in Stage 1183 form.
* `expenditure_affine`: expenditure is affine in the distribution
  with slope in `(0, 1]`, strictly increasing.
* `distribution_meets_spending`: a distribution in `[0, Dmax]`
  meeting the spending target exists exactly when the endpoint
  inequalities hold; the required distribution is explicit and
  unique; expenditure there is positive — `expenditure_pos`
  derived — spends the share `γ * Y` on compute, and Stage 1172
  household demand at that expenditure is optimal with compute
  spending `γ * Y` at any positive price.
* `income_clause_equality`: at the derived expenditure, saving and
  labour, Stage 1243's `income_le` clause holds as an equality.
* `saving_weights_not_identified`: rescaling invariance of
  `saveStep`, weights different from patience with the same
  successor shares, and the Stage 1181 aggregate patience bounds.
* `distribution_cannot_absorb` (NEGATIVE): if the spending target
  exceeds expenditure at the free-cash bound, or lies below
  zero-distribution expenditure, no admissible distribution meets
  it; the slope bounds show the failure is the bound, not full
  absorption.
* `income_saving_regressions`: full-depreciation aggregate
  spending (Stage 1146 form), stationary aggregate consumption,
  the CRRA Euler form (Stage 1178), saving-share continuity
  (Stage 1240), the free-cash distribution bound (Stage 1212), and
  positivity of the canonical gross return (Stage 1177), each in
  its own supplied hypotheses, none conflated with the derived
  quantities above.

**Built on.** Stage 1248 (`dividendIncome`, `hoursOf`, `labourMap`,
`dividendIncome_aggregate`), Stage 1167 (`wageC`, `rentC`, `Y`,
`prices_pos`, `output_pos`), Stage 1172 (`demand_derived`),
Stage 1183 (`desiredSaving`, `wedge`, `constraint_wedge`),
Stage 1181 (`aggPatience`, `aggregate_saving_heterogeneous`),
Stage 1240 (`savingBR_continuous`), Stage 1212
(`reserve_first_constrains`), Stage 1243 (`BudgetConsistent`),
Stage 1177 (`grossReturn`, `grossReturn_pos`), Stage 1024
(`saveStep` weights `par.κ`).

**Status: PARTIAL.** Income, saving and expenditure are derived at
given stocks, shares, compute quantity `C`, derived labour `L`,
gross return `Rg` and distribution bound `Dmax`. The price is not
fixed here (the slack price is a later stage; the demand leg holds
at any positive price), the distribution bound's free-cash content
is Stage 1212's interface rather than a budget derivation, future
income in the saving choice is the stationary expectation, and
`par.κ` remains supplied.

**Not claimed.** Any number about a real economy.
-/

namespace EndogenousIncomeExpenditureSaving

open Finset DynamicComputeEquilibriumState EndogenousLabourAndHours

variable {I κ J P ι : Type*} [Fintype I] [DecidableEq I] [Fintype κ]
  [Fintype J] [DecidableEq J] [Fintype ι]

/-- Distribution share of type `i`: its ownership share per unit
mass, so mass-weighted distribution shares sum to one on the
simplex. -/
noncomputable def distShare (par : ComputeEquilibriumParams I κ J)
    (s : DynamicState I P) (i : I) : ℝ :=
  s.x i / par.μ i

/-- Income of type `i` at aggregate labour `L`, compute quantity
`C` and aggregate distribution `D`: wage income at chosen hours,
dividend income, and its share of the distribution. -/
noncomputable def incomeOf (par : ComputeEquilibriumParams I κ J)
    (s : DynamicState I P) (L C D : ℝ) (i : I) : ℝ :=
  ComputeAugmentedProduction.wageC par.A par.α par.γ s.K L C
      * hoursOf par s L C i
    + dividendIncome par s L C i
    + distShare par s i * D

/-- Marginal saving rate at patience `β` and gross return `R` in
the Stage 1183 concept at stationary expected income: the fraction
of income saved when the no-borrowing constraint does not bind,
zero when it does. -/
noncomputable def marginalSavingRate (β R : ℝ) : ℝ :=
  max 0 ((β * R - 1) / (R * (1 + β)))

/-- Saving of type `i`: Stage 1183 no-borrowing saving at resources
and expected future income both equal to current income. -/
noncomputable def savingOf (par : ComputeEquilibriumParams I κ J)
    (s : DynamicState I P) (L C D Rg : ℝ) (i : I) : ℝ :=
  max 0 (NoBorrowingComputeEquilibrium.desiredSaving (par.βi i) Rg
    (incomeOf par s L C D i) (incomeOf par s L C D i))

/-- Aggregate saving: the mass-weighted sum of type saving. -/
noncomputable def savingsAgg (par : ComputeEquilibriumParams I κ J)
    (s : DynamicState I P) (L C D Rg : ℝ) : ℝ :=
  ∑ i, par.μ i * savingOf par s L C D Rg i

/-- Aggregate expenditure: aggregate income less aggregate saving.
The distribution `D` is the absorber that moves it. -/
noncomputable def expenditureOf (par : ComputeEquilibriumParams I κ J)
    (s : DynamicState I P) (L C D Rg : ℝ) : ℝ :=
  (∑ i, par.μ i * incomeOf par s L C D i) - savingsAgg par s L C D Rg

omit [DecidableEq I] [Fintype κ] [Fintype J] [DecidableEq J] in
/-- Aggregate income is the wage bill plus the rent bill plus the
distribution: factor income and distributions are received by
households and nothing else is created. -/
theorem income_aggregate (par : ComputeEquilibriumParams I κ J)
    (s : DynamicState I P) (L C D : ℝ) (_V : ParamsValid par)
    (hμ : ∀ i, 0 < par.μ i) (hx : VotedOwnership.Simplex s.x)
    (_hK : 0 < s.K) (_hC : 0 < C) (_hL : 0 < L)
    (hfix : L = labourMap par s C L) :
    ∑ i, par.μ i * incomeOf par s L C D i
      = ComputeAugmentedProduction.wageC par.A par.α par.γ s.K L C * L
        + ComputeAugmentedProduction.rentC par.A par.α par.γ s.K L C
            * s.K
        + D := by
  have hterm : ∀ i : I, par.μ i * incomeOf par s L C D i
      = ComputeAugmentedProduction.wageC par.A par.α par.γ s.K L C
            * (par.μ i * hoursOf par s L C i)
        + par.μ i * dividendIncome par s L C i
        + s.x i * D := by
    intro i
    have hdist : par.μ i * (distShare par s i * D) = s.x i * D := by
      unfold distShare
      field_simp [(hμ i).ne']
    unfold incomeOf
    rw [mul_add, mul_add, hdist]
    ring
  have hhours : ∑ i, par.μ i * hoursOf par s L C i = L := hfix.symm
  rw [Finset.sum_congr rfl fun i _ => hterm i, Finset.sum_add_distrib,
    Finset.sum_add_distrib, ← Finset.mul_sum, hhours,
    dividendIncome_aggregate par s L C hμ hx, ← Finset.sum_mul, hx.2,
    one_mul]

omit [Fintype κ] [DecidableEq I] [Fintype J] [DecidableEq J] in
/-- Saving derived: income is non-negative at non-negative
distributions and saving is the marginal rate times income;
aggregate saving is non-negative; expenditure plus saving exhausts
factor income plus distribution; marginal rates lie in `[0, 1)`;
the no-borrowing constraint binds exactly in the region
`βi * Rg ≤ 1` with Stage 1183's wedge and shortfall identity, and
the Euler equality holds outside it. -/
theorem savings_nonneg_identity (par : ComputeEquilibriumParams I κ J)
    (s : DynamicState I P) (L C Rg : ℝ) (V : ParamsValid par)
    (hμ : ∀ i, 0 < par.μ i) (hx : VotedOwnership.Simplex s.x)
    (hK : 0 < s.K) (hC : 0 < C) (hL : 0 < L)
    (hfix : L = labourMap par s C L) (hRg : 0 < Rg) (D : ℝ) :
    (∀ i, 0 ≤ D → 0 ≤ incomeOf par s L C D i ∧
      savingOf par s L C D Rg i
        = marginalSavingRate (par.βi i) Rg * incomeOf par s L C D i) ∧
    0 ≤ savingsAgg par s L C D Rg ∧
    expenditureOf par s L C D Rg + savingsAgg par s L C D Rg
      = ComputeAugmentedProduction.wageC par.A par.α par.γ s.K L C * L
        + ComputeAugmentedProduction.rentC par.A par.α par.γ s.K L C
            * s.K
        + D ∧
    (∀ i, 0 ≤ marginalSavingRate (par.βi i) Rg ∧
      marginalSavingRate (par.βi i) Rg < 1) ∧
    (∀ i, 0 < incomeOf par s L C D i → par.βi i * Rg ≤ 1 →
      savingOf par s L C D Rg i = 0 ∧
      0 ≤ NoBorrowingComputeEquilibrium.wedge (par.βi i) Rg
        (incomeOf par s L C D i) (incomeOf par s L C D i) ∧
      max 0 (-NoBorrowingComputeEquilibrium.desiredSaving (par.βi i) Rg
          (incomeOf par s L C D i) (incomeOf par s L C D i))
        = NoBorrowingComputeEquilibrium.wedge (par.βi i) Rg
            (incomeOf par s L C D i) (incomeOf par s L C D i)
          * (incomeOf par s L C D i * incomeOf par s L C D i
            / (Rg * (1 + par.βi i)))) ∧
    (∀ i, 0 ≤ D → 1 < par.βi i * Rg →
      Rg * savingOf par s L C D Rg i + incomeOf par s L C D i
        = par.βi i * Rg
          * (incomeOf par s L C D i - savingOf par s L C D Rg i)) := by
  have hprices := ComputeAugmentedProduction.prices_pos par.A par.α par.γ
    s.K L C V.toValid.hα V.hγ V.hαγ V.toValid.hA hK hL hC
  have hdes : ∀ i : I,
      NoBorrowingComputeEquilibrium.desiredSaving (par.βi i) Rg
          (incomeOf par s L C D i) (incomeOf par s L C D i)
        = ((par.βi i * Rg - 1) / (Rg * (1 + par.βi i)))
          * incomeOf par s L C D i := by
    intro i
    unfold NoBorrowingComputeEquilibrium.desiredSaving
    have hβ1 : (1 : ℝ) + par.βi i ≠ 0 := by
      have := V.hβi i
      positivity
    field_simp [mul_ne_zero hRg.ne' hβ1]
  have hinc : ∀ i : I, 0 ≤ D → 0 ≤ incomeOf par s L C D i := by
    intro i hD
    have hhours : 0 ≤ hoursOf par s L C i := by
      rw [hoursOf_eq par s C L V hμ hK hC hL i]
      exact le_max_left 0 _
    have hdiv : 0 ≤ dividendIncome par s L C i := by
      unfold dividendIncome
      exact div_nonneg
        (mul_nonneg (hx.1 i) (mul_nonneg hprices.1.le hK.le)) (hμ i).le
    have hdist : 0 ≤ distShare par s i * D := by
      unfold distShare
      exact mul_nonneg (div_nonneg (hx.1 i) (hμ i).le) hD
    unfold incomeOf
    exact add_nonneg
      (add_nonneg (mul_nonneg hprices.2.1.le hhours) hdiv) hdist
  have hrate : ∀ i : I, 0 ≤ D →
      savingOf par s L C D Rg i
        = marginalSavingRate (par.βi i) Rg * incomeOf par s L C D i := by
    intro i hD
    unfold savingOf marginalSavingRate
    rw [hdes i]
    rcases le_or_gt 0 ((par.βi i * Rg - 1) / (Rg * (1 + par.βi i)))
        with hk | hk
    · rw [max_eq_right (mul_nonneg hk (hinc i hD)), max_eq_right hk]
    · rw [max_eq_left
          (mul_nonpos_of_nonpos_of_nonneg hk.le (hinc i hD)),
        max_eq_left hk.le, zero_mul]
  have hbounds : ∀ i : I, 0 ≤ marginalSavingRate (par.βi i) Rg ∧
      marginalSavingRate (par.βi i) Rg < 1 := by
    intro i
    unfold marginalSavingRate
    refine ⟨le_max_left 0 _, max_lt zero_lt_one ?_⟩
    rw [div_lt_one (mul_pos hRg (by have := V.hβi i; linarith))]
    have heq : Rg * (1 + par.βi i) = Rg + par.βi i * Rg := by ring
    rw [heq]
    linarith
  refine ⟨fun i hD => ⟨hinc i hD, hrate i hD⟩, ?_, ?_, hbounds, ?_, ?_⟩
  · unfold savingsAgg
    apply Finset.sum_nonneg
    intro i _
    exact mul_nonneg (hμ i).le (le_max_left 0 _)
  · unfold expenditureOf
    rw [income_aggregate par s L C D V hμ hx hK hC hL hfix]
    ring
  · intro i hW hle
    have hcw := NoBorrowingComputeEquilibrium.constraint_wedge
      (H := PUnit.{1}) (par.βi i) Rg (V.hβi i) hRg
      (fun _ => incomeOf par s L C D i) (fun _ => incomeOf par s L C D i)
      (fun _ => hW) (fun _ => hW)
    have hcond : par.βi i * Rg * incomeOf par s L C D i
        ≤ incomeOf par s L C D i :=
      mul_le_of_le_one_left hW.le hle
    obtain ⟨hwedge, hshort⟩ := hcw.2.2 PUnit.unit hcond
    have hk : (par.βi i * Rg - 1) / (Rg * (1 + par.βi i)) ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (by linarith)
        (mul_pos hRg (by have := V.hβi i; linarith)).le
    refine ⟨?_, hwedge, hshort⟩
    unfold savingOf
    rw [hdes i, max_eq_left
      (mul_nonpos_of_nonpos_of_nonneg hk hW.le)]
  · intro i hD hgt
    have hk : marginalSavingRate (par.βi i) Rg
        = (par.βi i * Rg - 1) / (Rg * (1 + par.βi i)) := by
      unfold marginalSavingRate
      exact max_eq_right
        (div_pos (by linarith)
          (mul_pos hRg (by have := V.hβi i; linarith))).le
    rw [hrate i hD, hk]
    have hβ1 : (1 : ℝ) + par.βi i ≠ 0 := by
      have := V.hβi i
      positivity
    field_simp [mul_ne_zero hRg.ne' hβ1]
    ring

omit [Fintype κ] [DecidableEq I] [Fintype J] [DecidableEq J] in
/-- Expenditure is affine in the distribution with slope
`1 - ∑ i, s.x i * marginalSavingRate (par.βi i) Rg` in `(0, 1]`:
marginal distributions are partly spent, never fully saved, and
expenditure is strictly increasing in the distribution. -/
theorem expenditure_affine (par : ComputeEquilibriumParams I κ J)
    (s : DynamicState I P) (L C Rg : ℝ) (V : ParamsValid par)
    (hμ : ∀ i, 0 < par.μ i) (hx : VotedOwnership.Simplex s.x)
    (hK : 0 < s.K) (hC : 0 < C) (hL : 0 < L)
    (hfix : L = labourMap par s C L) (hRg : 0 < Rg) :
    (∀ D : ℝ, 0 ≤ D → expenditureOf par s L C D Rg
      = expenditureOf par s L C 0 Rg
        + (1 - ∑ i, s.x i * marginalSavingRate (par.βi i) Rg) * D) ∧
    0 < 1 - ∑ i, s.x i * marginalSavingRate (par.βi i) Rg ∧
    1 - ∑ i, s.x i * marginalSavingRate (par.βi i) Rg ≤ 1 ∧
    ∀ D₁ D₂ : ℝ, 0 ≤ D₁ → D₁ < D₂ →
      expenditureOf par s L C D₁ Rg < expenditureOf par s L C D₂ Rg := by
  have h2 := fun D => savings_nonneg_identity par s L C Rg V hμ hx hK hC
    hL hfix hRg D
  have hslope_pos : 0 < 1
      - ∑ i, s.x i * marginalSavingRate (par.βi i) Rg := by
    obtain ⟨j, hj⟩ : ∃ j, 0 < s.x j := by
      by_contra hcon
      push Not at hcon
      have hsum : ∑ i, s.x i = 0 :=
        Finset.sum_eq_zero fun i _ => le_antisymm (hcon i) (hx.1 i)
      rw [hx.2] at hsum
      norm_num at hsum
    have hlt : ∑ i, s.x i * marginalSavingRate (par.βi i) Rg < 1 := by
      calc ∑ i, s.x i * marginalSavingRate (par.βi i) Rg
          < ∑ i, s.x i :=
            Finset.sum_lt_sum
              (fun i _ => by
                have hb := (h2 0).2.2.2.1 i
                calc s.x i * marginalSavingRate (par.βi i) Rg
                    ≤ s.x i * 1 :=
                      mul_le_mul_of_nonneg_left hb.2.le (hx.1 i)
                  _ = s.x i := mul_one _)
              ⟨j, Finset.mem_univ j, by
                have hb := (h2 0).2.2.2.1 j
                calc s.x j * marginalSavingRate (par.βi j) Rg
                    < s.x j * 1 := mul_lt_mul_of_pos_left hb.2 hj
                  _ = s.x j := mul_one _⟩
        _ = 1 := hx.2
    linarith
  have hslope_le : 1 - ∑ i, s.x i * marginalSavingRate (par.βi i) Rg
      ≤ 1 := by
    have hnn : 0 ≤ ∑ i, s.x i * marginalSavingRate (par.βi i) Rg :=
      Finset.sum_nonneg fun i _ =>
        mul_nonneg (hx.1 i) ((h2 0).2.2.2.1 i).1
    linarith
  have haffine : ∀ D : ℝ, 0 ≤ D → expenditureOf par s L C D Rg
      = expenditureOf par s L C 0 Rg
        + (1 - ∑ i, s.x i * marginalSavingRate (par.βi i) Rg) * D := by
    intro D hD
    have hsav : savingsAgg par s L C D Rg
        = savingsAgg par s L C 0 Rg
          + (∑ i, s.x i * marginalSavingRate (par.βi i) Rg) * D := by
      unfold savingsAgg
      have hterm : ∀ i : I, par.μ i * savingOf par s L C D Rg i
          = par.μ i * savingOf par s L C 0 Rg i
            + (s.x i * marginalSavingRate (par.βi i) Rg) * D := by
        intro i
        rw [((h2 D).1 i hD).2, ((h2 0).1 i le_rfl).2]
        have hincD : incomeOf par s L C D i
            = incomeOf par s L C 0 i + distShare par s i * D := by
          unfold incomeOf
          ring
        rw [hincD]
        unfold distShare
        field_simp [(hμ i).ne']
      rw [Finset.sum_congr rfl fun i _ => hterm i, Finset.sum_add_distrib,
        ← Finset.sum_mul]
    have hidD := (h2 D).2.2.1
    have hid0 := (h2 0).2.2.1
    linarith
  refine ⟨haffine, hslope_pos, hslope_le, fun D₁ D₂ hD₁ hlt => ?_⟩
  have hmul : (1 - ∑ i, s.x i * marginalSavingRate (par.βi i) Rg) * D₁
      < (1 - ∑ i, s.x i * marginalSavingRate (par.βi i) Rg) * D₂ :=
    mul_lt_mul_of_pos_left hlt hslope_pos
  have h1 := haffine D₁ hD₁
  have h2' := haffine D₂ (le_trans hD₁ hlt.le)
  linarith

omit [Fintype κ] [DecidableEq I] [Fintype J] [DecidableEq J] in
/-- The distribution meets the spending target exactly within its
bound: existence in `[0, Dmax]` is equivalent to the endpoint
inequalities, the required distribution is explicit and unique,
expenditure there is positive and spends `γ * Y` on compute, and
Stage 1172 demand at that expenditure is optimal at any positive
price. Interior taste is the named strengthening. -/
theorem distribution_meets_spending (par : ComputeEquilibriumParams I κ J)
    (s : DynamicState I P) (L C Rg : ℝ) (V : ParamsValid par)
    (hμ : ∀ i, 0 < par.μ i) (hx : VotedOwnership.Simplex s.x)
    (hK : 0 < s.K) (hC : 0 < C) (hL : 0 < L)
    (hfix : L = labourMap par s C L) (hRg : 0 < Rg)
    (hθ0 : 0 < par.θ) (hθ1 : par.θ < 1)
    (Dmax : ℝ) (hDmax : 0 ≤ Dmax) :
    ((∃ D : ℝ, D ∈ Set.Icc 0 Dmax ∧
        expenditureOf par s L C D Rg
          = par.γ * ComputeAugmentedProduction.Y par.A par.α par.γ s.K L C
            / par.θ)
      ↔ expenditureOf par s L C 0 Rg
          ≤ par.γ * ComputeAugmentedProduction.Y par.A par.α par.γ s.K L C
            / par.θ
        ∧ par.γ * ComputeAugmentedProduction.Y par.A par.α par.γ s.K L C
            / par.θ
          ≤ expenditureOf par s L C Dmax Rg) ∧
    (∀ D : ℝ, 0 ≤ D →
      expenditureOf par s L C D Rg
        = par.γ * ComputeAugmentedProduction.Y par.A par.α par.γ s.K L C
          / par.θ →
      D = (par.γ * ComputeAugmentedProduction.Y par.A par.α par.γ s.K L C
            / par.θ - expenditureOf par s L C 0 Rg)
          / (1 - ∑ i, s.x i * marginalSavingRate (par.βi i) Rg) ∧
      0 < expenditureOf par s L C D Rg ∧
      par.θ * expenditureOf par s L C D Rg
        = par.γ * ComputeAugmentedProduction.Y par.A par.α par.γ s.K L C) ∧
    (∀ D₁ D₂ : ℝ, 0 ≤ D₁ → 0 ≤ D₂ →
      expenditureOf par s L C D₁ Rg = expenditureOf par s L C D₂ Rg →
      D₁ = D₂) ∧
    (∀ (p D : ℝ), 0 < p → 0 ≤ D →
      expenditureOf par s L C D Rg
        = par.γ * ComputeAugmentedProduction.Y par.A par.α par.γ s.K L C
          / par.θ →
      HouseholdComputeDemand.HouseholdDemand par.θ p
          (expenditureOf par s L C D Rg)
          (HouseholdComputeDemand.goodsDemand par.θ
            (expenditureOf par s L C D Rg))
          (HouseholdComputeDemand.computeDemand par.θ p
            (expenditureOf par s L C D Rg)) ∧
      p * HouseholdComputeDemand.computeDemand par.θ p
          (expenditureOf par s L C D Rg)
        = par.γ * ComputeAugmentedProduction.Y par.A par.α par.γ s.K L C) := by
  obtain ⟨haffine, hslope_pos, -, hmono⟩ :=
    expenditure_affine par s L C Rg V hμ hx hK hC hL hfix hRg
  set eStar : ℝ := par.γ
    * ComputeAugmentedProduction.Y par.A par.α par.γ s.K L C / par.θ
    with heStar
  have heStar_pos : 0 < eStar :=
    div_pos (mul_pos V.hγ
      (ComputeAugmentedProduction.output_pos par.A par.α par.γ s.K L C
        V.toValid.hA hK hL hC)) hθ0
  have hθe : par.θ * eStar
      = par.γ * ComputeAugmentedProduction.Y par.A par.α par.γ s.K L C := by
    rw [heStar]
    field_simp [hθ0.ne']
  have hle_of_le : ∀ D₁ D₂ : ℝ, 0 ≤ D₁ → D₁ ≤ D₂ →
      expenditureOf par s L C D₁ Rg ≤ expenditureOf par s L C D₂ Rg := by
    intro D₁ D₂ hD₁ hle
    rcases hle.lt_or_eq with hlt | heq
    · exact (hmono D₁ D₂ hD₁ hlt).le
    · rw [heq]
  refine ⟨⟨fun h => ?_, fun h => ?_⟩, fun D hD hDexp => ?_,
    fun D₁ D₂ hD₁ hD₂ heq => ?_, fun p D hp hD hDexp => ?_⟩
  · obtain ⟨D, hDmem, hDexp⟩ := h
    exact ⟨by rw [← hDexp]; exact hle_of_le 0 D le_rfl hDmem.1,
      by rw [← hDexp]; exact hle_of_le D Dmax hDmem.1 hDmem.2⟩
  · obtain ⟨hlo, hhi⟩ := h
    refine ⟨(eStar - expenditureOf par s L C 0 Rg)
          / (1 - ∑ i, s.x i * marginalSavingRate (par.βi i) Rg),
      ⟨div_nonneg (by linarith) hslope_pos.le, ?_⟩, ?_⟩
    · rw [div_le_iff₀ hslope_pos]
      have hmax := haffine Dmax hDmax
      nlinarith [hhi, hmax]
    · rw [haffine _ (div_nonneg (by linarith) hslope_pos.le)]
      field_simp [hslope_pos.ne']
      ring
  · have haff := haffine D hD
    refine ⟨?_, by rw [hDexp]; exact heStar_pos, by rw [hDexp]; exact hθe⟩
    rw [eq_div_iff hslope_pos.ne']
    linarith [haff, hDexp]
  · rcases lt_trichotomy D₁ D₂ with hlt | heq' | hgt
    · exact absurd heq (ne_of_lt (hmono D₁ D₂ hD₁ hlt))
    · exact heq'
    · exact absurd heq.symm (ne_of_lt (hmono D₂ D₁ hD₂ hgt))
  · have hexp_pos : 0 < expenditureOf par s L C D Rg := by
      rw [hDexp]
      exact heStar_pos
    have hdem := HouseholdComputeDemand.demand_derived (θ := par.θ)
      (p := p) (e := expenditureOf par s L C D Rg) hθ0 hθ1 hp hexp_pos
    refine ⟨hdem.1, ?_⟩
    rw [hdem.2.2.1, hDexp]
    exact hθe

omit [Fintype ι] [Fintype κ] [DecidableEq I] [DecidableEq J] in
/-- At the derived expenditure, saving and labour, Stage 1243's
`income_le` clause holds as an equality: the income side of budget
consistency is derived, not assumed. -/
theorem income_clause_equality (par : ComputeEquilibriumParams I κ J)
    (s : DynamicState I P) (L C D Rg : ℝ) (V : ParamsValid par)
    (hμ : ∀ i, 0 < par.μ i) (hx : VotedOwnership.Simplex s.x)
    (hK : 0 < s.K) (hC : 0 < C) (hL : 0 < L)
    (hfix : L = labourMap par s C L) (hRg : 0 < Rg)
    (ctx : ComputeMarketClearingMap.ClearingContext J ι) (t : ℕ)
    (p alloc : ℝ) (x : J → ℝ)
    (hBC : ComputeBudgetWalrasConsistency.BudgetConsistent par ctx s t p
      C x alloc)
    (hE : ctx.expenditure = expenditureOf par s L C D Rg)
    (hS : ctx.savings = savingsAgg par s L C D Rg)
    (hLab : ctx.labour = L)
    (hDist : s.budget.distributions t = D) :
    ctx.expenditure + ctx.savings
      = ComputeAugmentedProduction.wageC par.A par.α par.γ s.K
            ctx.labour C * ctx.labour
        + ComputeAugmentedProduction.rentC par.A par.α par.γ s.K
            ctx.labour C * s.K
        + s.budget.distributions t := by
  have _hineq := hBC.income_le
  rw [hE, hS, hLab, hDist]
  exact (savings_nonneg_identity par s L C Rg V hμ hx hK hC hL hfix hRg
    D).2.2.1

omit [DecidableEq I] [Fintype κ] [Fintype J] [DecidableEq J] in
/-- Saving weights are not identified by the share transition:
`saveStep` is invariant under rescaling its weights, so weights
different from patience generate the same successor shares, and
`par.κ` remains supplied. Patience determines the aggregate saving
weight only within its type bounds (Stage 1181). -/
theorem saving_weights_not_identified (par : ComputeEquilibriumParams I κ J)
    (s : DynamicState I P) (V : ParamsValid par)
    (hx : VotedOwnership.Simplex s.x) :
    (∀ (c : ℝ) (w : I → ℝ), c ≠ 0 →
      ConstrainedShares.saveStep (fun i => c * w i) s.x
        = ConstrainedShares.saveStep w s.x) ∧
    (∃ w : I → ℝ, (∀ i, 0 < w i) ∧ w ≠ par.βi ∧
      ConstrainedShares.saveStep w s.x
        = ConstrainedShares.saveStep par.βi s.x) ∧
    (∀ B : ℝ, (∀ i, par.βi i ≤ B) →
      UnequalPatienceComputeGE.aggPatience par.βi s.x ≤ B) ∧
    (∀ b : ℝ, (∀ i, b ≤ par.βi i) →
      b ≤ UnequalPatienceComputeGE.aggPatience par.βi s.x) := by
  have hscale : ∀ (c : ℝ) (w : I → ℝ), c ≠ 0 →
      ConstrainedShares.saveStep (fun i => c * w i) s.x
        = ConstrainedShares.saveStep w s.x := by
    intro c w hc
    funext i
    unfold ConstrainedShares.saveStep
    show c * w i * s.x i / (∑ j, c * w j * s.x j)
      = w i * s.x i / ∑ j, w j * s.x j
    have hden : ∑ j, c * w j * s.x j = c * ∑ j, w j * s.x j := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by ring
    rw [hden]
    have hnum : c * w i * s.x i = c * (w i * s.x i) := by ring
    rw [hnum, mul_div_mul_left _ _ hc]
  have hagg := UnequalPatienceComputeGE.aggregate_saving_heterogeneous
    (β := par.βi)
  refine ⟨hscale, ⟨fun i => 2 * par.βi i,
    fun i => mul_pos (by norm_num) (V.hβi i), ?_, hscale 2 par.βi
      (by norm_num)⟩,
    fun B hB => hagg.1 s.x hx B hB, fun b hb => hagg.2.1 s.x hx b hb⟩
  intro heq
  have hi0 : 2 * par.βi par.i0 = par.βi par.i0 := congrFun heq par.i0
  have hpos := V.hβi par.i0
  linarith

omit [Fintype κ] [DecidableEq I] [Fintype J] [DecidableEq J] in
/-- **NEGATIVE: the distribution cannot always absorb.** If the
spending target exceeds expenditure at the free-cash bound, no
admissible distribution meets it; if it lies below
zero-distribution expenditure, no non-negative distribution meets
it either, since distributions only raise expenditure. The slope
bounds are included to show the failure is the bound and the base,
not full absorption of marginal distributions. -/
theorem distribution_cannot_absorb (par : ComputeEquilibriumParams I κ J)
    (s : DynamicState I P) (L C Rg : ℝ) (V : ParamsValid par)
    (hμ : ∀ i, 0 < par.μ i) (hx : VotedOwnership.Simplex s.x)
    (hK : 0 < s.K) (hC : 0 < C) (hL : 0 < L)
    (hfix : L = labourMap par s C L) (hRg : 0 < Rg)
    (Dmax : ℝ) (_hDmax : 0 ≤ Dmax) :
    (expenditureOf par s L C Dmax Rg
        < par.γ * ComputeAugmentedProduction.Y par.A par.α par.γ s.K L C
          / par.θ →
      ∀ D : ℝ, D ∈ Set.Icc 0 Dmax →
        expenditureOf par s L C D Rg
          ≠ par.γ * ComputeAugmentedProduction.Y par.A par.α par.γ s.K L C
            / par.θ) ∧
    (par.γ * ComputeAugmentedProduction.Y par.A par.α par.γ s.K L C
          / par.θ
        < expenditureOf par s L C 0 Rg →
      ∀ D : ℝ, 0 ≤ D →
        expenditureOf par s L C D Rg
          ≠ par.γ * ComputeAugmentedProduction.Y par.A par.α par.γ s.K L C
            / par.θ) ∧
    0 < 1 - ∑ i, s.x i * marginalSavingRate (par.βi i) Rg ∧
    1 - ∑ i, s.x i * marginalSavingRate (par.βi i) Rg ≤ 1 := by
  obtain ⟨haffine, hslope_pos, hslope_le, hmono⟩ :=
    expenditure_affine par s L C Rg V hμ hx hK hC hL hfix hRg
  have hle_of_le : ∀ D₁ D₂ : ℝ, 0 ≤ D₁ → D₁ ≤ D₂ →
      expenditureOf par s L C D₁ Rg ≤ expenditureOf par s L C D₂ Rg := by
    intro D₁ D₂ hD₁ hle
    rcases hle.lt_or_eq with hlt | heq
    · exact (hmono D₁ D₂ hD₁ hlt).le
    · rw [heq]
  refine ⟨fun hbound D hDmem hDexp => ?_, fun hbase D hD hDexp => ?_,
    hslope_pos, hslope_le⟩
  · have hle := hle_of_le D Dmax hDmem.1 hDmem.2
    linarith
  · have hle := hle_of_le 0 D le_rfl hD
    linarith

omit [DecidableEq I] [Fintype κ] [Fintype J] [DecidableEq J] in
/-- Regressions in their own supplied hypotheses, none conflated
with the derived quantities above: full-depreciation aggregate
spending, where the saving share is a supplied parameter rather
than derived saving; stationary aggregate consumption; the CRRA
Euler form; saving-share continuity in the return; the free-cash
bound on distributions that supplies `Dmax`; and positivity of the
canonical gross return that supplies `Rg`. -/
theorem income_saving_regressions (par : ComputeEquilibriumParams I κ J)
    (s : DynamicState I P) (L C Rg : ℝ) (V : ParamsValid par)
    (hK : 0 < s.K) (hC : 0 < C) (hL : 0 < L) (hRg : 0 < Rg) :
    (∀ (A α β K0 θ : ℝ) (h : JointHouseholdSaving.Households I K0)
        (t : ℕ), 0 < A → 0 < α → 0 < β → 0 < K0 →
      ComputationalOwnershipEquilibrium.M A α β K0 θ h t
        = θ * (1 - α * β) * JointHouseholdSaving.Yp A α β K0 t) ∧
    (∀ (μ m φ κw : I → ℝ) (A α sv δ lam K L' w r γ : ℝ) (ℓ x : I → ℝ),
      IntegratedStationary.IsStationary μ m φ κw A α sv δ lam K L' w r γ
          ℓ x →
      0 < L' →
      (r - δ) * K + w * L' = (1 - sv) * FactorPrices.output A α K L') ∧
    (∀ σ β R x y : ℝ, 0 < σ → 0 < β → 0 < R → 0 < x → 0 < y →
      (x ^ (-σ) = β * R * y ^ (-σ) ↔ y = (β * R) ^ (1 / σ) * x)) ∧
    ContinuousOn
      (fun R => CRRAComputeHouseholds.savingShare par.σ (par.βi par.i0) R)
      (Set.Ici Rg) ∧
    (∀ (P' : Type*) (b : RecognisedReceipts.DatedBook P')
        (lines : ComputeFirmBudgetPath.Budget) (t : ℕ) (xs : List ℝ),
      (∀ i, 0 ≤ s.x i) → ∑ i, s.x i = 1 →
      0 ≤ lines.distributions t →
      lines.distributions t
        ≤ (EscFinancedProject.escBudget b lines).freeCash t
          - FormationLedgerCore.bufferNeeded xs →
      lines.distributions t
          ≤ (EscFinancedProject.escBudget b lines).freeCash t ∧
      ∑ i, s.x i * lines.distributions t = lines.distributions t) ∧
    0 < PartialDepreciationHouseholdSaving.grossReturn par.A par.α par.γ
      par.δ s.K L C := by
  refine ⟨fun A α β K0 θ h t hA hα hβ hK0 =>
      ComputationalOwnershipEquilibrium.spending_derived (ι := I)
        (A := A) (α := α) (β := β) (K0 := K0) hA hα hβ hK0 θ h t,
    fun μ m φ κw A α sv δ lam K L' w r γ ℓ x hS hL' =>
      HouseholdSaving.aggregate_consumption (μ := μ) (m := m) (φ := φ)
        (κ := κw) (A := A) (α := α) (s := sv) (δ := δ) (lam := lam)
        (K := K) (L := L') (w := w) (r := r) (γ := γ) (ℓ := ℓ) (x := x)
        hS hL',
    fun σ β R x y hσ hβ hR hx hy =>
      CRRAComputeHouseholds.euler_crra (σ := σ) (β := β) (R := R)
        (x := x) (y := y) hσ hβ hR hx hy,
    (HouseholdBestResponseCorrespondence.savingBR_continuous
      (σ := par.σ) (β := par.βi par.i0) (Rmin := Rg) V.hσ
      (V.hβi par.i0) hRg).1,
    fun P' b lines t xs hx0 hxsum hd0 hd => ?_,
    PartialDepreciationHouseholdSaving.grossReturn_pos (A := par.A)
      (α := par.α) (γ := par.γ) (δ := par.δ) (K := s.K) (L := L)
      (C := C) V.toValid.hα V.hγ V.hαγ V.toValid.hA V.toValid.hδ1.le
      hK hL hC⟩
  have h := OptimalComputeRetentionPayout.reserve_first_constrains
    (P := P') (H := I) (b := b) (lines := lines) s.x hx0 hxsum t xs hd0 hd
  exact ⟨h.1, h.2.2.1⟩

end EndogenousIncomeExpenditureSaving

#print axioms EndogenousIncomeExpenditureSaving.distShare
#print axioms EndogenousIncomeExpenditureSaving.incomeOf
#print axioms EndogenousIncomeExpenditureSaving.marginalSavingRate
#print axioms EndogenousIncomeExpenditureSaving.savingOf
#print axioms EndogenousIncomeExpenditureSaving.savingsAgg
#print axioms EndogenousIncomeExpenditureSaving.expenditureOf
#print axioms EndogenousIncomeExpenditureSaving.income_aggregate
#print axioms EndogenousIncomeExpenditureSaving.savings_nonneg_identity
#print axioms EndogenousIncomeExpenditureSaving.expenditure_affine
#print axioms EndogenousIncomeExpenditureSaving.distribution_meets_spending
#print axioms EndogenousIncomeExpenditureSaving.income_clause_equality
#print axioms EndogenousIncomeExpenditureSaving.saving_weights_not_identified
#print axioms EndogenousIncomeExpenditureSaving.distribution_cannot_absorb
#print axioms EndogenousIncomeExpenditureSaving.income_saving_regressions
