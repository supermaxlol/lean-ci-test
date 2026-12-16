/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import ObservableMap
import IdentificationLimits
import BridgeCapstone

/-!
# Empirical identification and calibration (Stage 1360)

Milestone 9, robustness and empirical. This stage states what
calibration against the Stage 1309 observable list could and could
not deliver, before any data is in hand — and none is: Stage 1315's
checklist records no series confirmed in hand, and Stage 1316's
bridge table therefore stands at `untested` on every row. No
dataset, estimate, standard error, or country value enters here,
and no target vector below is data: every target is a supplied
hypothetical, so the theorems say what would follow *if* such a
target were supplied, never that it has been.

**Results.**

* `IdentificationFibre`: the exact fibre of an observable map over
  a target — every economy the map sends to that target. Membership
  is the equality itself (`mem_fibre_iff`); calibration to a target
  is, set-theoretically, selection from its fibre, nothing more.
* `ApproxConsistent` / `approxFibre`: the tolerance version,
  coordinatewise within `ε` on the five Stage 1309 observables.
  `exact_fibre_subset_approx`: exact consistency is approximate
  consistency at any nonnegative tolerance. `approx_fibre_mono`:
  widening the tolerance only widens the fibre — a looser
  calibration target admits weakly more economies, never fewer, so
  tolerance cannot manufacture identification.
* `calibration_bounds` (calibration bounds): a valid economy
  approximately consistent with a target at tolerance `ε` forces
  every target coordinate into `[-ε, 1 + ε]`, from Stage 1309
  `observable_ranges`. A target outside that band has empty
  approximate fibre among valid economies
  (`approx_fibre_empty_outside_band`, land-share coordinate):
  such a target rejects the validity conditions or the
  measurement, and no parameter choice repairs it.
* `chi_calibration_bounds`: the one parameter the land-share
  coordinate does bound. If land value is positive and the
  land-collateral share lies between supplied bounds, pledgeability
  `chi` lies between those bounds scaled by `debt / landValue` —
  an interval, with width set by the share interval, not a point.
* `ConsistentWith` / `ConfirmsRegime` and
  `consistent_not_confirmed` (consistent ≠ confirmed discipline,
  formalised): consistency is equality with the target;
  confirmation of a regime would require every valid economy in
  the fibre to carry that regime. At the Stage 1313 witness target
  `(1, 1/2, 3/4, 5/8, 1/4)` neither regime is confirmed, because
  both regimes have a valid economy in the fibre. A future
  `consistent` status (Stage 1316) may therefore never be read as
  regime confirmation from this observable list.
* `regime_not_identified_from_observables` (NEGATIVE, headline,
  cited from Stage 1313): the regime is not identified from the
  observables — an R0 economy with low audit rate and an R1
  economy with binding collateral generate the identical
  observable vector, each lies in the other's identified set,
  neither is parameter-identified, no estimator reading only the
  observable vector returns the right regime for both, and more
  of the same data does not help. Separators (Stage 1313
  `separators_differ`) break this fibre; whether any separator
  series exists is Stage 1315's to-confirm, not proved here.
* `nothing_in_hand_status`: Stage 1316's table, cited — every row
  `untested`. This is documentation state, stated so that any
  future change is a visible edit backed by a confirmed series,
  never a silent reinterpretation of consistency as confirmation.
* `calibration_witness` (non-vacuity): the witness pair at
  numbers — both valid, identical observables, both in the exact
  fibre and in the `ε = 1/10` approximate fibre, separators
  distinct, neither regime confirmed at that target.

**Built on.** Stage 1309 (`ObservableMap.ModelQuantities`,
`ObservableVector`, `observableMap`, `QuantitiesValid`,
`observable_ranges`), Stage 1313 (`IdentificationLimits.Regime`,
`RegimeEconomy`, `RegimeValid`, `regimeObservables`, `r0Economy`,
`r1Economy`, `observables_pair`,
`regime_not_identified_from_observables`, `separators_differ`,
`more_of_same_data_no_help`, `identification_not_estimation`),
Stage 1316 (`BridgeCapstone.bridgeTable`, `bridge_table_shape`,
`Status`), and Stage 1315's data checklist (documentation only:
nothing in hand, every series to-confirm). Identification
statements are cited from Stage 1313, not re-derived.

**Status: PARTIAL.** The fibre, tolerance, and bounds apparatus
and the consistent ≠ confirmed discipline are proved at the
interface; the empirical content is absent by construction — no
series is in hand (Stage 1315), no target below is measured, and
the gap to a calibrated economy is real data plus separator
series, not further theorem-proving on this observable list.

**Not claimed.** That any target vector is observed; that any
series exists, has coverage, or takes any value; that the witness
pair resembles any real economy; any estimate, test, sampling
statement, or standard error; that separators identify the regime
in general (Stage 1313 proves they break this fibre). Consistent
is not confirmed, and here not even the regime is selected.
-/

namespace EmpiricalIdentificationAndCalibration

variable {I : Type*} [Fintype I]

/-- The identification fibre of an observable map over a target:
every point the map sends exactly to the target. Calibration to a
target is selection from this set; if the fibre contains points
differing in what one wants to learn, the target does not teach
it. -/
def IdentificationFibre {α : Type*} {β : Type*}
    (obs : α → β) (y : β) : Set α :=
  {x | obs x = y}

#print axioms EmpiricalIdentificationAndCalibration.IdentificationFibre

/-- Fibre membership is the observable equality itself. -/
theorem mem_fibre_iff {α : Type*} {β : Type*}
    (obs : α → β) (y : β) (x : α) :
    x ∈ IdentificationFibre obs y ↔ obs x = y :=
  Iff.rfl

#print axioms EmpiricalIdentificationAndCalibration.mem_fibre_iff

/-- Approximate consistency of an observable vector with a target
at tolerance `ε`, coordinatewise on the five Stage 1309
observables. Each field on its own line with its own type. The
target is supplied; no target in this module is data. -/
structure ApproxConsistent
    (y : ObservableMap.ObservableVector) (ε : ℝ)
    (v : ObservableMap.ObservableVector) : Prop where
  landCollateralShare_close :
    |v.landCollateralShare - y.landCollateralShare| ≤ ε
  investmentRate_close :
    |v.investmentRate - y.investmentRate| ≤ ε
  topShare_close :
    |v.topShare - y.topShare| ≤ ε
  herf_close :
    |v.herf - y.herf| ≤ ε
  defaultRate_close :
    |v.defaultRate - y.defaultRate| ≤ ε

#print axioms EmpiricalIdentificationAndCalibration.ApproxConsistent

/-- The approximate fibre: regime economies whose Stage 1309
observables are within tolerance `ε` of the target. -/
def approxFibre [Nonempty I]
    (y : ObservableMap.ObservableVector) (ε : ℝ) :
    Set (IdentificationLimits.RegimeEconomy I) :=
  {e | ApproxConsistent y ε
    (IdentificationLimits.regimeObservables e)}

#print axioms EmpiricalIdentificationAndCalibration.approxFibre

/-- **Exact consistency is approximate consistency.** At any
nonnegative tolerance the exact fibre sits inside the approximate
fibre: tolerance only ever adds economies. -/
theorem exact_fibre_subset_approx [Nonempty I]
    (y : ObservableMap.ObservableVector) {ε : ℝ} (hε : 0 ≤ ε) :
    IdentificationFibre
        (IdentificationLimits.regimeObservables (I := I)) y ⊆
      approxFibre y ε := by
  intro e he
  have hobs : IdentificationLimits.regimeObservables e = y := he
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> rw [hobs] <;> simp [hε]

#print axioms EmpiricalIdentificationAndCalibration.exact_fibre_subset_approx

/-- **Tolerance monotonicity.** Widening the tolerance widens the
fibre. A looser calibration target admits weakly more economies,
so tolerance cannot manufacture identification that the exact
fibre lacks. -/
theorem approx_fibre_mono [Nonempty I]
    (y : ObservableMap.ObservableVector) {ε δ : ℝ} (hεδ : ε ≤ δ) :
    approxFibre (I := I) y ε ⊆ approxFibre (I := I) y δ := by
  intro e he
  have he' : ApproxConsistent y ε
      (IdentificationLimits.regimeObservables e) := he
  exact ⟨he'.landCollateralShare_close.trans hεδ,
    he'.investmentRate_close.trans hεδ,
    he'.topShare_close.trans hεδ,
    he'.herf_close.trans hεδ,
    he'.defaultRate_close.trans hεδ⟩

#print axioms EmpiricalIdentificationAndCalibration.approx_fibre_mono

/-- **Calibration bounds.** A valid economy approximately
consistent with a target at tolerance `ε` forces every target
coordinate into `[-ε, 1 + ε]`: the observables of a valid economy
lie in `[0, 1]` (Stage 1309 `observable_ranges`), and the target
is within `ε` of them. -/
theorem calibration_bounds [Nonempty I]
    {e : IdentificationLimits.RegimeEconomy I}
    (he : IdentificationLimits.RegimeValid e)
    {y : ObservableMap.ObservableVector} {ε : ℝ}
    (hclose : ApproxConsistent y ε
      (IdentificationLimits.regimeObservables e)) :
    y.landCollateralShare ∈ Set.Icc (-ε) (1 + ε) ∧
    y.investmentRate ∈ Set.Icc (-ε) (1 + ε) ∧
    y.topShare ∈ Set.Icc (-ε) (1 + ε) ∧
    y.herf ∈ Set.Icc (-ε) (1 + ε) ∧
    y.defaultRate ∈ Set.Icc (-ε) (1 + ε) := by
  have hranges :
      (IdentificationLimits.regimeObservables e).landCollateralShare
          ∈ Set.Icc (0 : ℝ) 1 ∧
      (IdentificationLimits.regimeObservables e).investmentRate
          ∈ Set.Icc (0 : ℝ) 1 ∧
      (IdentificationLimits.regimeObservables e).topShare
          ∈ Set.Icc (0 : ℝ) 1 ∧
      (IdentificationLimits.regimeObservables e).herf
          ∈ Set.Icc (0 : ℝ) 1 ∧
      (IdentificationLimits.regimeObservables e).defaultRate
          ∈ Set.Icc (0 : ℝ) 1 :=
    ObservableMap.observable_ranges he.quantities_valid
  have hland := abs_le.mp hclose.landCollateralShare_close
  have hinv := abs_le.mp hclose.investmentRate_close
  have htop := abs_le.mp hclose.topShare_close
  have hherf := abs_le.mp hclose.herf_close
  have hdef := abs_le.mp hclose.defaultRate_close
  refine ⟨⟨by linarith [hranges.1.1], by linarith [hranges.1.2]⟩,
    ⟨by linarith [hranges.2.1.1], by linarith [hranges.2.1.2]⟩,
    ⟨by linarith [hranges.2.2.1.1], by linarith [hranges.2.2.1.2]⟩,
    ⟨by linarith [hranges.2.2.2.1.1],
      by linarith [hranges.2.2.2.1.2]⟩,
    ⟨by linarith [hranges.2.2.2.2.1],
      by linarith [hranges.2.2.2.2.2]⟩⟩

#print axioms EmpiricalIdentificationAndCalibration.calibration_bounds

/-- **Outside the band, the fibre is empty.** If the target's
land-collateral share exceeds `1 + ε`, no valid economy is
approximately consistent with it at tolerance `ε`. Such a target
rejects the validity conditions or the measurement; no parameter
choice repairs it. -/
theorem approx_fibre_empty_outside_band [Nonempty I]
    {y : ObservableMap.ObservableVector} {ε : ℝ}
    (hy : 1 + ε < y.landCollateralShare)
    (e : IdentificationLimits.RegimeEconomy I)
    (he : IdentificationLimits.RegimeValid e) :
    e ∉ approxFibre y ε := by
  intro hclose
  have hclose' : ApproxConsistent y ε
      (IdentificationLimits.regimeObservables e) := hclose
  have hbound := (calibration_bounds he hclose').1.2
  linarith

#print axioms EmpiricalIdentificationAndCalibration.approx_fibre_empty_outside_band

/-- **Pledgeability calibration bounds.** The land-share coordinate
bounds `chi` to an interval: with positive land value and debt, a
share between supplied bounds `sLo` and `sHi` puts `chi` between
those bounds scaled by `debt / landValue`. The width of the `chi`
interval is the width of the share interval, scaled — calibration
delivers an interval here, not a point. -/
theorem chi_calibration_bounds [Nonempty I]
    {q : ObservableMap.ModelQuantities I}
    (hland : 0 < q.landValue) (hdebt : 0 < q.debt) {sLo sHi : ℝ}
    (hlo : sLo ≤ (ObservableMap.observableMap q).landCollateralShare)
    (hhi : (ObservableMap.observableMap q).landCollateralShare ≤ sHi) :
    sLo * q.debt / q.landValue ≤ q.chi ∧
    q.chi ≤ sHi * q.debt / q.landValue := by
  have hshare : (ObservableMap.observableMap q).landCollateralShare =
      q.chi * q.landValue / q.debt := rfl
  rw [hshare] at hlo hhi
  exact ⟨(div_le_iff₀ hland).mpr ((le_div_iff₀ hdebt).mp hlo),
    (le_div_iff₀ hland).mpr ((div_le_iff₀ hdebt).mp hhi)⟩

#print axioms EmpiricalIdentificationAndCalibration.chi_calibration_bounds

/-- Exact consistency of an economy with a target: its Stage 1309
observables equal the target. Consistency is a property of the
fibre, and by itself selects nothing inside it. -/
def ConsistentWith [Nonempty I]
    (e : IdentificationLimits.RegimeEconomy I)
    (y : ObservableMap.ObservableVector) : Prop :=
  IdentificationLimits.regimeObservables e = y

#print axioms EmpiricalIdentificationAndCalibration.ConsistentWith

/-- What regime confirmation by a target would have to mean:
every valid economy consistent with the target carries that
regime. This is the standard a `consistent` status would need to
meet before it could be read as confirmation — and, by the next
theorem, does not meet at the witness target. -/
def ConfirmsRegime [Nonempty I]
    (y : ObservableMap.ObservableVector)
    (r : IdentificationLimits.Regime) : Prop :=
  ∀ e : IdentificationLimits.RegimeEconomy I,
    IdentificationLimits.RegimeValid e →
    ConsistentWith e y → e.regime = r

#print axioms EmpiricalIdentificationAndCalibration.ConfirmsRegime

/-- **Consistent is not confirmed.** At the Stage 1313 witness
target `(1, 1/2, 3/4, 5/8, 1/4)` both regimes have a valid
economy consistent with the target, so the target confirms
neither regime. Any future consistency finding on this observable
list inherits this discipline: it reports fibre membership, not
regime selection, unless separator data (Stage 1313) is added. -/
theorem consistent_not_confirmed :
    ConsistentWith IdentificationLimits.r0Economy
        ⟨1, 1 / 2, 3 / 4, 5 / 8, 1 / 4⟩ ∧
    ConsistentWith IdentificationLimits.r1Economy
        ⟨1, 1 / 2, 3 / 4, 5 / 8, 1 / 4⟩ ∧
    ¬ ConfirmsRegime (I := Fin 2) ⟨1, 1 / 2, 3 / 4, 5 / 8, 1 / 4⟩
        IdentificationLimits.Regime.R0 ∧
    ¬ ConfirmsRegime (I := Fin 2) ⟨1, 1 / 2, 3 / 4, 5 / 8, 1 / 4⟩
        IdentificationLimits.Regime.R1 := by
  obtain ⟨ho0, ho1⟩ := IdentificationLimits.observables_pair
  refine ⟨ho0, ho1, ?_, ?_⟩
  · intro hconfirm
    have h := hconfirm IdentificationLimits.r1Economy
      IdentificationLimits.r1_valid ho1
    simp [IdentificationLimits.r1Economy] at h
  · intro hconfirm
    have h := hconfirm IdentificationLimits.r0Economy
      IdentificationLimits.r0_valid ho0
    simp [IdentificationLimits.r0Economy] at h

#print axioms EmpiricalIdentificationAndCalibration.consistent_not_confirmed

/-- **NEGATIVE (headline): the regime is not identified from the
observables.** Cited from Stage 1313, not re-derived: both
economies valid, regimes distinct, audit rate low in R0,
collateral binding in R1, identical observable vectors, each in
the other's identified set, neither parameter-identified; no
estimator reading only the observable vector returns the right
regime for both; and more of the same data does not help — every
function of the observable vector agrees on the pair. The fibre
is exact, so calibration against this list, at any sample size,
cannot select the regime; separators are required, and whether
separator series exist is Stage 1315's to-confirm. -/
theorem regime_not_identified_from_observables :
    IdentificationLimits.RegimeValid
        IdentificationLimits.r0Economy ∧
    IdentificationLimits.RegimeValid
        IdentificationLimits.r1Economy ∧
    IdentificationLimits.r0Economy.regime =
        IdentificationLimits.Regime.R0 ∧
    IdentificationLimits.r1Economy.regime =
        IdentificationLimits.Regime.R1 ∧
    IdentificationLimits.r0Economy ≠
        IdentificationLimits.r1Economy ∧
    IdentificationLimits.regimeObservables
        IdentificationLimits.r0Economy =
      IdentificationLimits.regimeObservables
        IdentificationLimits.r1Economy ∧
    (¬ ∃ est : ObservableMap.ObservableVector →
          IdentificationLimits.Regime,
        est (IdentificationLimits.regimeObservables
            IdentificationLimits.r0Economy) =
          IdentificationLimits.Regime.R0 ∧
        est (IdentificationLimits.regimeObservables
            IdentificationLimits.r1Economy) =
          IdentificationLimits.Regime.R1) ∧
    (∀ (β : Type*)
        (g : ObservableMap.ObservableVector → β),
      g (IdentificationLimits.regimeObservables
          IdentificationLimits.r0Economy) =
        g (IdentificationLimits.regimeObservables
          IdentificationLimits.r1Economy)) := by
  obtain ⟨hv0, hv1, hr0, hr1, -, -, hne, hobs, -⟩ :=
    IdentificationLimits.regime_not_identified_from_observables
  exact ⟨hv0, hv1, hr0, hr1, hne, hobs,
    IdentificationLimits.identification_not_estimation,
    IdentificationLimits.more_of_same_data_no_help.1⟩

#print axioms EmpiricalIdentificationAndCalibration.regime_not_identified_from_observables

/-- **Nothing in hand, stated plainly.** Stage 1316's bridge
table, cited: three prediction rows (Stages 1310–1312), every
status `untested`, because Stage 1315 records no series confirmed
in hand. Documentation state, not a theorem about any economy;
a status change requires a confirmed series, and even then
`consistent` is not `confirmed` by
`consistent_not_confirmed`. -/
theorem nothing_in_hand_status :
    BridgeCapstone.bridgeTable.length = 3 ∧
    BridgeCapstone.bridgeTable.map
        BridgeCapstone.PredictionRow.stage = [1310, 1311, 1312] ∧
    BridgeCapstone.bridgeTable.map
        BridgeCapstone.PredictionRow.status =
      [BridgeCapstone.Status.untested,
        BridgeCapstone.Status.untested,
        BridgeCapstone.Status.untested] :=
  BridgeCapstone.bridge_table_shape

#print axioms EmpiricalIdentificationAndCalibration.nothing_in_hand_status

/-- **Non-vacuity witness.** The Stage 1313 pair at numbers: both
valid, identical observables `(1, 1/2, 3/4, 5/8, 1/4)`, both in
the exact fibre over that target and hence in its `ε = 1/10`
approximate fibre, separators computed and distinct, and neither
regime confirmed at the target. Every hypothesis of the NEGATIVE
and the discipline theorem is discharged where they are stated. -/
theorem calibration_witness :
    IdentificationLimits.RegimeValid
        IdentificationLimits.r0Economy ∧
    IdentificationLimits.RegimeValid
        IdentificationLimits.r1Economy ∧
    IdentificationLimits.r0Economy ∈
      IdentificationFibre
        IdentificationLimits.regimeObservables
        ⟨1, 1 / 2, 3 / 4, 5 / 8, 1 / 4⟩ ∧
    IdentificationLimits.r1Economy ∈
      IdentificationFibre
        IdentificationLimits.regimeObservables
        ⟨1, 1 / 2, 3 / 4, 5 / 8, 1 / 4⟩ ∧
    IdentificationLimits.r0Economy ∈
      approxFibre (I := Fin 2) ⟨1, 1 / 2, 3 / 4, 5 / 8, 1 / 4⟩
        (1 / 10) ∧
    IdentificationLimits.r1Economy ∈
      approxFibre (I := Fin 2) ⟨1, 1 / 2, 3 / 4, 5 / 8, 1 / 4⟩
        (1 / 10) ∧
    IdentificationLimits.separatorVector
        IdentificationLimits.r0Economy = ⟨1 / 10, 0, 0, 0, 0⟩ ∧
    IdentificationLimits.separatorVector
        IdentificationLimits.r1Economy = ⟨0, 1 / 2, 1, 1, 1 / 2⟩ ∧
    ¬ ConfirmsRegime (I := Fin 2) ⟨1, 1 / 2, 3 / 4, 5 / 8, 1 / 4⟩
        IdentificationLimits.Regime.R0 ∧
    ¬ ConfirmsRegime (I := Fin 2) ⟨1, 1 / 2, 3 / 4, 5 / 8, 1 / 4⟩
        IdentificationLimits.Regime.R1 := by
  obtain ⟨hv0, hv1, -, -, -, -, -, -, -⟩ :=
    IdentificationLimits.regime_not_identified_from_observables
  obtain ⟨ho0, ho1⟩ := IdentificationLimits.observables_pair
  obtain ⟨hs0, hs1, -⟩ := IdentificationLimits.separators_differ
  obtain ⟨-, -, hnc0, hnc1⟩ := consistent_not_confirmed
  have happrox := exact_fibre_subset_approx (I := Fin 2)
    ⟨1, 1 / 2, 3 / 4, 5 / 8, 1 / 4⟩ (by norm_num : (0:ℝ) ≤ 1 / 10)
  exact ⟨hv0, hv1, ho0, ho1, happrox ho0, happrox ho1,
    hs0, hs1, hnc0, hnc1⟩

#print axioms EmpiricalIdentificationAndCalibration.calibration_witness


/-- **Headline witness.** Calibration bounds applied to the
first witness economy at the witness target. The tolerance is
one tenth. Every coordinate lies in the stated band. -/
theorem calibration_bounds_witness :
    (⟨1, 1 / 2, 3 / 4, 5 / 8, 1 / 4⟩ :
        ObservableMap.ObservableVector).landCollateralShare
        ∈ Set.Icc (-(1 / 10 : ℝ)) (1 + 1 / 10) ∧
      (⟨1, 1 / 2, 3 / 4, 5 / 8, 1 / 4⟩ :
        ObservableMap.ObservableVector).herf
        ∈ Set.Icc (-(1 / 10 : ℝ)) (1 + 1 / 10) := by
  have h := calibration_bounds calibration_witness.1
    calibration_witness.2.2.2.2.1
  exact ⟨h.1, h.2.2.2.1⟩

#print axioms EmpiricalIdentificationAndCalibration.calibration_bounds_witness

/-- **NEGATIVE.** The same valid economy cannot fit a target
with land share two at tolerance one tenth. The target lies
outside the band. The approximate fibre excludes the economy. -/
theorem outside_band_NEGATIVE :
    IdentificationLimits.r0Economy ∉
      approxFibre (I := Fin 2) ⟨2, 1 / 2, 3 / 4, 5 / 8, 1 / 4⟩
        (1 / 10) :=
  approx_fibre_empty_outside_band (by norm_num)
    IdentificationLimits.r0Economy calibration_witness.1

#print axioms EmpiricalIdentificationAndCalibration.outside_band_NEGATIVE

end EmpiricalIdentificationAndCalibration
