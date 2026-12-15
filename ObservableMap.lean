/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import ComputeEquilibriumMultiplicityBoundaries
import ConcentrationBounds
import HouseholdComputeDemand

/-!
# Observable map: model quantities to data concepts (Stage 1309)

Milestone 10 opens the calibration bridge. This stage fixes the
interface only: which model quantities map to which data concepts,
in which units, aggregated how, and what each observable can and
cannot pin down. No dataset, estimator, sampling theory, or
country object enters here; the checking of predictions against
data is empirical and stays outside "proved" (the Stage 1099
boundary, and Stage 1245's exact-fibre notion of identification).

**Results.**

* `ModelQuantities` is the supplied input: pledgeability `chi`,
  land value, debt, goods and compute investment, output, the
  ownership share vector, and the mass of default states out of
  the total state mass. Stages 1295 (collateral), 1297 (ownership
  dynamics) and 1298 (default) supply these quantities from the
  debt-versus-ownership economy; they are not re-derived here, and
  this stage is drafted against the interface so the definitions
  freeze before the comparative statics of Stages 1310–1312.
* `observableMap` sends model quantities to the observable vector:
  land share of collateral `chi * landValue / debt` (dimensionless
  share, per loan book at a date), investment rate
  `(invG + invC) / output` (share of one period's output, flow over
  flow at the same date), top ownership share and Herfindahl index
  of the share vector (dimensionless, at a date; the index is
  Stage 1262's `CaptureConcentration.herf` form), and default rate
  `defaultMass / stateMass` (probability mass, over the stated
  state space and horizon). `measurementSpec` names, per
  observable, the kind of series that would measure it, its unit
  and its time aggregation, as interface fields — names of series
  kinds, not data.
* `observable_ranges`: under stated validity conditions (positive
  denominators, pledgeable land value not exceeding debt,
  investment not exceeding output, shares on the simplex, default
  mass not exceeding state mass) every observable lies in
  `[0, 1]`, with the Herfindahl leg cited from
  `CaptureConcentration.herfindahl_le_one`.
* `concentration_observable_bounds`: with a share floor `f`, the
  top-share and Herfindahl observables obey Stage 1262
  `floor_bounds_top`, cited, not re-derived.
* `observable_scale_invariant`: the ratio observables are invariant
  under common rescaling of numerator and denominator — units of
  account and economy size are not identified by ratios alone.
* `observable_not_parameter` (NEGATIVE, headline): two distinct
  model-quantity points — different pledgeability, land value,
  investment levels, output, share split and default masses —
  produce the identical observable vector. In Stage 1245's terms
  the second point lies in the identified set of the first and the
  point is not parameter-identified from this observable list.
  Aggregates pin ratios and totals; splits and levels are free,
  exactly the Stage 1245 boundary.
* `share_rationalises` (NEGATIVE companion): Stage 1172
  `theta_endogenous_share` transported — any interior observed
  expenditure share is rationalised by setting the taste weight
  equal to it, and the same share is produced at distinct
  price/income pairs. A constant share alone identifies neither
  preferences beyond the rationalisation nor prices and incomes.
* `observable_witness`: the fibre pair at explicit numbers —
  observables `(1/2, 1/2, 3/4, 5/8, 1/4)`, all validity conditions
  discharged, the two points distinct, the identified set
  containing both.

**Built on.** Stage 1245
(`ComputeEquilibriumMultiplicityBoundaries.IdentifiedSet`,
`ParameterIdentified`, `fibre_characterisation`,
`aggregates_unique_splits_free` in prose), Stage 1262
(`ConcentrationBounds.floor_bounds_top`) and the Herfindahl form
`CaptureConcentration.herf` with `herfindahl_le_one`, Stage 1172
(`HouseholdComputeDemand.theta_endogenous_share`,
`computeDemand`). Stages 1295/1297/1298 are the intended suppliers
of `ModelQuantities` fields; no name from those stages is cited
here, so nothing is asserted about their landed form.

**Status: PARTIAL.** Definitions plus identification legs. The
observable list is a supplied modelling choice; a richer list
(split-level series, interest payments, audit expenditure) has
smaller fibres, which is Stage 1313's subject. No prediction sign
is proved here (Stages 1310–1312), no parameter region (Stage
1314), no data checklist (Stage 1315, documentation).

**Not claimed.** That any named series exists, is available, or
measures the model quantity without error; that the observable
vector identifies the regime (Stage 1313 proves the opposite for
this list); any number about a real economy.
-/

namespace ObservableMap

open Finset

variable {I : Type*} [Fintype I]

/-- Supplied model quantities at one date (and, for the default
masses, over one stated state space and horizon). Each field is
supplied by the economy stages; this stage only maps them to
observables. -/
structure ModelQuantities (I : Type*) where
  chi : ℝ
  landValue : ℝ
  debt : ℝ
  invG : ℝ
  invC : ℝ
  output : ℝ
  shares : I → ℝ
  defaultMass : ℝ
  stateMass : ℝ

#print axioms ObservableMap.ModelQuantities

/-- The observable vector: dimensionless shares and rates only.
Levels, prices and splits are deliberately absent — that absence
is what the identification legs measure. -/
structure ObservableVector where
  landCollateralShare : ℝ
  investmentRate : ℝ
  topShare : ℝ
  herf : ℝ
  defaultRate : ℝ

#print axioms ObservableMap.ObservableVector

/-- Measurement interface for one observable: the kind of series
that would measure it, its unit, and its time aggregation. Names
of series kinds only; no data enters. -/
structure MeasurementSpec where
  seriesKind : String
  unit : String
  aggregation : String

#print axioms ObservableMap.MeasurementSpec

/-- The measurement interface for the five observables, in
`ObservableVector` field order. -/
def measurementSpec : List MeasurementSpec :=
  [⟨"land-collateralised share of loan book", "share",
      "stock at date"⟩,
   ⟨"gross investment over output", "share of period output",
      "flow over same period"⟩,
   ⟨"largest holder share of ownership claims", "share",
      "stock at date"⟩,
   ⟨"sum of squared holder shares", "index in [0,1]",
      "stock at date"⟩,
   ⟨"defaulted mass over total state mass", "probability mass",
      "over stated horizon"⟩]

#print axioms ObservableMap.measurementSpec

/-- Top ownership share: the largest entry of the share vector. -/
noncomputable def topShare [Nonempty I] (x : I → ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty x

#print axioms ObservableMap.topShare

theorem le_topShare [Nonempty I] (x : I → ℝ) (i : I) :
    x i ≤ topShare x :=
  Finset.le_sup' x (Finset.mem_univ i)

#print axioms ObservableMap.le_topShare

theorem topShare_le [Nonempty I] {x : I → ℝ} {a : ℝ}
    (h : ∀ i, x i ≤ a) : topShare x ≤ a :=
  Finset.sup'_le Finset.univ_nonempty x
    (fun i _ => h i)

#print axioms ObservableMap.topShare_le

/-- The observable map. Ratios and concentration indices of the
supplied model quantities; nothing else. -/
noncomputable def observableMap [Nonempty I]
    (q : ModelQuantities I) : ObservableVector where
  landCollateralShare := q.chi * q.landValue / q.debt
  investmentRate := (q.invG + q.invC) / q.output
  topShare := topShare q.shares
  herf := CaptureConcentration.herf q.shares
  defaultRate := q.defaultMass / q.stateMass

#print axioms ObservableMap.observableMap

/-- Validity conditions under which the observables are shares
and rates in `[0, 1]`. Named hypotheses, not derived: supplying
quantities that meet them is the economy stages' work. -/
structure QuantitiesValid [Nonempty I] (q : ModelQuantities I) :
    Prop where
  chi_nonneg : 0 ≤ q.chi
  landValue_nonneg : 0 ≤ q.landValue
  debt_pos : 0 < q.debt
  pledgeable_le_debt : q.chi * q.landValue ≤ q.debt
  invG_nonneg : 0 ≤ q.invG
  invC_nonneg : 0 ≤ q.invC
  output_pos : 0 < q.output
  investment_le_output : q.invG + q.invC ≤ q.output
  shares_nonneg : ∀ i, 0 ≤ q.shares i
  shares_sum : ∑ i, q.shares i = 1
  defaultMass_nonneg : 0 ≤ q.defaultMass
  stateMass_pos : 0 < q.stateMass
  default_le_state : q.defaultMass ≤ q.stateMass

#print axioms ObservableMap.QuantitiesValid

/-- **Observable ranges.** Under validity, every observable lies
in `[0, 1]`. -/
theorem observable_ranges [Nonempty I] {q : ModelQuantities I}
    (hq : QuantitiesValid q) :
    (observableMap q).landCollateralShare ∈ Set.Icc (0 : ℝ) 1 ∧
    (observableMap q).investmentRate ∈ Set.Icc (0 : ℝ) 1 ∧
    (observableMap q).topShare ∈ Set.Icc (0 : ℝ) 1 ∧
    (observableMap q).herf ∈ Set.Icc (0 : ℝ) 1 ∧
    (observableMap q).defaultRate ∈ Set.Icc (0 : ℝ) 1 := by
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · exact div_nonneg (mul_nonneg hq.chi_nonneg
      hq.landValue_nonneg) hq.debt_pos.le
  · exact (div_le_one hq.debt_pos).mpr hq.pledgeable_le_debt
  · exact div_nonneg (add_nonneg hq.invG_nonneg hq.invC_nonneg)
      hq.output_pos.le
  · exact (div_le_one hq.output_pos).mpr hq.investment_le_output
  · obtain ⟨i⟩ := ‹Nonempty I›
    exact (hq.shares_nonneg i).trans (le_topShare q.shares i)
  · refine topShare_le (fun i => ?_)
    exact Finset.single_le_sum
      (fun j _ => hq.shares_nonneg j) (Finset.mem_univ i) |>.trans_eq
      hq.shares_sum
  · exact Finset.sum_nonneg (fun i _ => sq_nonneg (q.shares i))
  · exact CaptureConcentration.herfindahl_le_one
      hq.shares_nonneg hq.shares_sum
  · exact div_nonneg hq.defaultMass_nonneg hq.stateMass_pos.le
  · exact (div_le_one hq.stateMass_pos).mpr hq.default_le_state

#print axioms ObservableMap.observable_ranges

/-- **Concentration observables under a share floor.** Stage 1262
`floor_bounds_top` at the observable level: top share and index
are at most `1 - (card I - 1) * f`, the index at least
`1 / card I`. Cited, not re-derived. -/
theorem concentration_observable_bounds [Nonempty I] [DecidableEq I]
    {q : ModelQuantities I} {f : ℝ}
    (hq0 : ∀ i, 0 ≤ q.shares i) (hq1 : ∑ i, q.shares i = 1)
    (hf : ∀ i, f ≤ q.shares i) :
    (observableMap q).topShare ≤
        1 - ((Fintype.card I : ℝ) - 1) * f ∧
    (observableMap q).herf ≤
        1 - ((Fintype.card I : ℝ) - 1) * f ∧
    1 / (Fintype.card I : ℝ) ≤ (observableMap q).herf := by
  obtain ⟨htop, hherf, hlow⟩ :=
    ConcentrationBounds.floor_bounds_top (I := I) hq0 hq1 hf
  refine ⟨topShare_le htop, hherf, hlow⟩

#print axioms ObservableMap.concentration_observable_bounds

/-- **Ratio observables do not see scale.** Rescaling land value
and debt, investment and output, and the two masses by a common
nonzero factor leaves the observable vector unchanged: unit of
account and economy size are not identified by this list. -/
theorem observable_scale_invariant [Nonempty I]
    (q : ModelQuantities I) {t : ℝ} (ht : t ≠ 0) :
    observableMap
        { q with
          landValue := t * q.landValue
          debt := t * q.debt
          invG := t * q.invG
          invC := t * q.invC
          output := t * q.output
          defaultMass := t * q.defaultMass
          stateMass := t * q.stateMass } =
      observableMap q := by
  unfold observableMap
  congr 1 <;> field_simp

#print axioms ObservableMap.observable_scale_invariant

/-- First fibre point: pledgeability `1/2`, land value `4`, debt
`4`, investment `1 + 1` over output `4`, shares `(3/4, 1/4)`,
default mass `1` of `4`. -/
noncomputable def fibrePoint₁ : ModelQuantities (Fin 2) where
  chi := 1 / 2
  landValue := 4
  debt := 4
  invG := 1
  invC := 1
  output := 4
  shares := ![3 / 4, 1 / 4]
  defaultMass := 1
  stateMass := 4

#print axioms ObservableMap.fibrePoint₁

/-- Second fibre point: pledgeability `1/4`, land value `8`, debt
`4`, investment `2 + 2` over output `8`, shares `(1/4, 3/4)`,
default mass `2` of `8`. Every level and split differs; every
observable agrees. -/
noncomputable def fibrePoint₂ : ModelQuantities (Fin 2) where
  chi := 1 / 4
  landValue := 8
  debt := 4
  invG := 2
  invC := 2
  output := 8
  shares := ![1 / 4, 3 / 4]
  defaultMass := 2
  stateMass := 8

#print axioms ObservableMap.fibrePoint₂

theorem topShare_fibre₁ : topShare fibrePoint₁.shares = 3 / 4 := by
  apply le_antisymm
  · refine topShare_le (fun i => ?_)
    fin_cases i <;> norm_num [fibrePoint₁]
  · have h := le_topShare fibrePoint₁.shares 0
    norm_num [fibrePoint₁] at h ⊢
    exact h

#print axioms ObservableMap.topShare_fibre₁

theorem topShare_fibre₂ : topShare fibrePoint₂.shares = 3 / 4 := by
  apply le_antisymm
  · refine topShare_le (fun i => ?_)
    fin_cases i <;> norm_num [fibrePoint₂]
  · have h := le_topShare fibrePoint₂.shares 1
    norm_num [fibrePoint₂] at h ⊢
    exact h

#print axioms ObservableMap.topShare_fibre₂

/-- **NEGATIVE: the observable is not the parameter.** Two
distinct model-quantity points give the identical observable
vector; in Stage 1245's terms the second lies in the identified
set of the first, and the first is not parameter-identified from
this observable list. What the list pins is ratios and
concentration; pledgeability, levels, output, the identity of the
top holder, and the masses are free inside the fibre. -/
theorem observable_not_parameter :
    fibrePoint₁ ≠ fibrePoint₂ ∧
    observableMap fibrePoint₁ = observableMap fibrePoint₂ ∧
    fibrePoint₂ ∈
      ComputeEquilibriumMultiplicityBoundaries.IdentifiedSet
        observableMap (observableMap fibrePoint₁) ∧
    ¬ ComputeEquilibriumMultiplicityBoundaries.ParameterIdentified
        observableMap fibrePoint₁ := by
  have hobs : observableMap fibrePoint₁ =
      observableMap fibrePoint₂ := by
    unfold observableMap
    simp only [fibrePoint₁, fibrePoint₂,
      CaptureConcentration.herf, Fin.sum_univ_two,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [show topShare ![3 / 4, 1 / 4] = 3 / 4 from topShare_fibre₁,
      show topShare ![1 / 4, 3 / 4] = 3 / 4 from topShare_fibre₂]
    norm_num
  refine ⟨?_, hobs, hobs.symm, fun hid => ?_⟩
  · intro h
    have hchi := congrArg ModelQuantities.chi h
    norm_num [fibrePoint₁, fibrePoint₂] at hchi
  · exact absurd (hid fibrePoint₂ hobs.symm) (by
      intro h
      have hchi := congrArg ModelQuantities.chi h
      norm_num [fibrePoint₂, fibrePoint₁] at hchi)

#print axioms ObservableMap.observable_not_parameter

/-- **NEGATIVE companion: a constant share rationalises, it does
not identify.** Stage 1172 `theta_endogenous_share` transported:
every interior observed share is produced by setting the taste
weight equal to it, and one share value is produced at distinct
price/income pairs with distinct quantities. -/
theorem share_rationalises :
    (∀ s p e : ℝ, 0 < s → s < 1 → 0 < p → 0 < e →
      p * HouseholdComputeDemand.computeDemand s p e / e = s) ∧
    (1 : ℝ) * HouseholdComputeDemand.computeDemand (1 / 2) 1 2 / 2 =
      (2 : ℝ) * HouseholdComputeDemand.computeDemand (1 / 2) 2 2 / 2 ∧
    HouseholdComputeDemand.computeDemand (1 / 2) 1 2 ≠
      HouseholdComputeDemand.computeDemand (1 / 2) 2 2 := by
  refine ⟨fun s p e hs0 hs1 hp he =>
    (HouseholdComputeDemand.theta_endogenous_share (θ := s) hp he).2 s hs0 hs1,
    ?_, ?_⟩ <;>
    norm_num [HouseholdComputeDemand.computeDemand]

#print axioms ObservableMap.share_rationalises

/-- **Non-vacuity witness.** Both fibre points are valid, their
observable vector is `(1/2, 1/2, 3/4, 5/8, 1/4)` — non-degenerate
shares and rates, strictly inside `[0, 1]` — and the fibre
contains both distinct points, so the NEGATIVE is exhibited at
numbers where every validity hypothesis holds. -/
theorem observable_witness :
    QuantitiesValid fibrePoint₁ ∧ QuantitiesValid fibrePoint₂ ∧
    observableMap fibrePoint₁ =
      ⟨1 / 2, 1 / 2, 3 / 4, 5 / 8, 1 / 4⟩ ∧
    fibrePoint₁ ≠ fibrePoint₂ ∧
    fibrePoint₁ ∈
      ComputeEquilibriumMultiplicityBoundaries.IdentifiedSet
        observableMap (observableMap fibrePoint₁) ∧
    fibrePoint₂ ∈
      ComputeEquilibriumMultiplicityBoundaries.IdentifiedSet
        observableMap (observableMap fibrePoint₁) := by
  have hvalid₁ : QuantitiesValid fibrePoint₁ := by
    refine ⟨by norm_num [fibrePoint₁], by norm_num [fibrePoint₁],
      by norm_num [fibrePoint₁], by norm_num [fibrePoint₁],
      by norm_num [fibrePoint₁], by norm_num [fibrePoint₁],
      by norm_num [fibrePoint₁], by norm_num [fibrePoint₁],
      ?_, ?_, by norm_num [fibrePoint₁],
      by norm_num [fibrePoint₁], by norm_num [fibrePoint₁]⟩
    · intro i
      fin_cases i <;> norm_num [fibrePoint₁]
    · norm_num [fibrePoint₁, Fin.sum_univ_two]
  have hvalid₂ : QuantitiesValid fibrePoint₂ := by
    refine ⟨by norm_num [fibrePoint₂], by norm_num [fibrePoint₂],
      by norm_num [fibrePoint₂], by norm_num [fibrePoint₂],
      by norm_num [fibrePoint₂], by norm_num [fibrePoint₂],
      by norm_num [fibrePoint₂], by norm_num [fibrePoint₂],
      ?_, ?_, by norm_num [fibrePoint₂],
      by norm_num [fibrePoint₂], by norm_num [fibrePoint₂]⟩
    · intro i
      fin_cases i <;> norm_num [fibrePoint₂]
    · norm_num [fibrePoint₂, Fin.sum_univ_two]
  obtain ⟨hne, hobs, hmem, -⟩ := observable_not_parameter
  refine ⟨hvalid₁, hvalid₂, ?_, hne, rfl, hmem⟩
  unfold observableMap
  simp only [fibrePoint₁, CaptureConcentration.herf,
    Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [show topShare ![3 / 4, 1 / 4] = 3 / 4 from topShare_fibre₁]
  norm_num

#print axioms ObservableMap.observable_witness

end ObservableMap
