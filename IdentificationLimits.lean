/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import ObservableMap
import ComputeEquilibriumMultiplicityBoundaries
import DebtContractPrimitive

/-!
# Identification limits: regime not identified from observables
(Stage 1313)

Milestone 10's principal NEGATIVE. Stage 1309 fixed an observable
list — land share of collateral, investment rate, top ownership
share, Herfindahl index, default rate — as ratios and concentration
indices of supplied model quantities. This stage proves that list
cannot tell the two Milestone 8 regimes apart: an R0 economy
(interest-bearing debt banned, ownership and profit-sharing only)
with a low audit rate and an R1 economy (debt allowed) with a
binding collateral constraint generate the identical observable
vector. The fibre is exact, in Stage 1245's sense, not sampling
noise: no estimator that reads only this observable list returns
the right regime for both economies, and replicating the same
observables any number of times does not help.

**Results.**

* `RegimeEconomy` is the supplied interface: a regime tag, Stage
  1309 `ModelQuantities`, and the separator quantities the
  observable list omits — audit rate and audit/verification
  expenditure, interest payments, contractual default events,
  collateral composition of loans, and the investment response to
  land revaluation. Stages 1295 (collateral), 1301 (audit bound)
  and 1312 (revaluation response) are the intended suppliers of
  the regime-side conditions; their drafts are complete and
  integrate before this stage in stage order, but the conditions
  still enter here as named validity fields, no name from those
  stages is cited, and tying the fields to Stage 1295's binding
  condition and Stage 1301's derived `auditBound` is a named
  interface remainder, not proved here. In R0 the `debt` field of
  `ModelQuantities` is read as the ownership-financing book the
  land share is taken over; the observable map itself is Stage
  1309's, unchanged.
* `binding_share_one`: a binding collateral constraint
  (`debt = chi * landValue`) forces the land-collateral-share
  observable to `1`. Binding is therefore visible in that one
  coordinate — and still does not identify the regime, because
  the R0 economy below sits at the same coordinate.
* `regime_not_identified_from_observables` (NEGATIVE, headline):
  an explicit pair. R0: pledgeability `1/2`, land value `4`,
  financing book `2`, investment `1 + 1` over output `4`, shares
  `(3/4, 1/4)`, failure mass `1` of `4`, audit rate `1/10` (low
  against the stated `1/2` benchmark; the derived audit bound is
  Stage 1301's, not claimed here), no interest payments, no
  contractual default events. R1: pledgeability `1/4`, land value
  `8`, debt `2` with the collateral constraint binding exactly,
  investment `2 + 2` over output `8`, shares `(1/4, 3/4)`,
  default mass `2` of `8`, interest payments equal to the Stage
  1291 witness premium `1/2`, one contractual default event.
  Both are valid, the regimes differ, and the observable vectors
  are identical: `(1, 1/2, 3/4, 5/8, 1/4)`. In Stage 1245's
  terms the R1 economy lies in the identified set of the R0
  economy and neither regime point is parameter-identified from
  this list. The observable default rate is a failure/default
  mass ratio present in both regimes; contractual default events,
  which exist only in R1, are a separator, not part of the list.
* `separators_differ`: the data that would separate the pair,
  each computed for both economies — audit/verification
  expenditure (`1/10` in R0, `0` in R1: profit-sharing needs
  verified output, Stage 1301's subject), interest payments
  (`0` against the Stage 1291 premium `1/2`: interest exists
  only in R1), contractual default events (`0` against `1`:
  default on a fixed claim exists only in R1, Stage 1291),
  collateral composition of loans (`0` against `1`: land-backed
  loan share is an R1 object), and revaluation response (`0`
  against `1/2`: positive only when pledgeability binds, Stage
  1312's subject). The enriched observable — Stage 1309 vector
  paired with the separator vector — separates the pair.
* `more_of_same_data_no_help` (NEGATIVE companion): every
  function of the observable vector alone agrees on the pair, and
  the replicated sample of any size `n` is identical. The fibre
  is exact (Stage 1245 `fibre_characterisation` form); a larger
  sample of the same observables does not separate the regimes.
* `identification_not_estimation` (NEGATIVE companion): there is
  no estimator reading only the observable vector that returns
  the correct regime for both economies. This is an exact-fibre
  statement about the stated list, not a sampling claim; no
  estimator, standard error, or country statement is made.
* `identification_witness`: the pair at numbers — validity of
  both economies discharged field by field, observables computed,
  separators computed, identified-set membership both ways.

**Built on.** Stage 1309 (`ObservableMap.ModelQuantities`,
`ObservableVector`, `observableMap`, `QuantitiesValid`,
`topShare`, `le_topShare`, `topShare_le`), Stage 1245
(`ComputeEquilibriumMultiplicityBoundaries.IdentifiedSet`,
`ParameterIdentified`), Stage 1291
(`DebtContractPrimitive.premium`, `witnessContract`,
`debt_contract_witness` for the interest-payment separator).
Stages 1295/1301/1310–1312 are named suppliers of the regime
conditions, not cited: no name from those stages is used.

**Status: PARTIAL, principal NEGATIVE.** The non-identification
is proved for the Stage 1309 list at an explicit valid pair; the
regime-side conditions (low audits in R0, binding collateral in
R1) are named validity fields whose derivation from equilibrium
is Stages 1295/1301's work. A richer observable list has smaller
fibres — the separator list says exactly which additions break
this fibre, and `separators_differ` proves they break it for
this pair, not that they identify the regime in general.

**Not claimed.** That any real economy is either member of the
pair; that the separator series exist or are measurable without
error; that low audits cause the R0 quantities (the audit bound
is Stage 1301's); any estimate, test, or number about a real
economy. Consistent is not confirmed, and here not even the
regime is selected.
-/

namespace IdentificationLimits

open Finset

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- The two Milestone 8 regimes: `R0` interest-bearing debt
banned, ownership and profit-sharing only; `R1` debt allowed. -/
inductive Regime where
  | R0 : Regime
  | R1 : Regime
deriving DecidableEq

#print axioms IdentificationLimits.Regime

/-- A regime economy at the calibration interface: regime tag,
Stage 1309 model quantities, and the separator quantities the
Stage 1309 observable list omits. Each field on its own line
with its own type; all supplied, none derived here. -/
structure RegimeEconomy (I : Type*) where
  regime : Regime
  quantities : ObservableMap.ModelQuantities I
  auditRate : ℝ
  auditSpend : ℝ
  interestPayments : ℝ
  defaultEvents : ℝ
  collateralComposition : ℝ
  revaluationResponse : ℝ

#print axioms IdentificationLimits.RegimeEconomy

/-- Validity at the interface. The regime conditions are named
fields: R0 pays no interest and has no contractual default
events; R1's collateral constraint binds exactly. Deriving
quantities that meet these from equilibrium is the economy
stages' work (1295, 1301), not this stage's. -/
structure RegimeValid [Nonempty I] (e : RegimeEconomy I) :
    Prop where
  quantities_valid : ObservableMap.QuantitiesValid e.quantities
  auditRate_nonneg : 0 ≤ e.auditRate
  auditRate_le_one : e.auditRate ≤ 1
  auditSpend_nonneg : 0 ≤ e.auditSpend
  interestPayments_nonneg : 0 ≤ e.interestPayments
  defaultEvents_nonneg : 0 ≤ e.defaultEvents
  collateralComposition_nonneg : 0 ≤ e.collateralComposition
  collateralComposition_le_one : e.collateralComposition ≤ 1
  revaluationResponse_nonneg : 0 ≤ e.revaluationResponse
  r0_no_interest :
    e.regime = Regime.R0 → e.interestPayments = 0
  r0_no_default_events :
    e.regime = Regime.R0 → e.defaultEvents = 0
  r1_collateral_binds :
    e.regime = Regime.R1 →
      e.quantities.debt =
        e.quantities.chi * e.quantities.landValue

#print axioms IdentificationLimits.RegimeValid

/-- The observables of a regime economy: Stage 1309's map applied
to its quantities. The regime tag and every separator are
invisible to this list by construction. -/
noncomputable def regimeObservables [Nonempty I]
    (e : RegimeEconomy I) : ObservableMap.ObservableVector :=
  ObservableMap.observableMap e.quantities

#print axioms IdentificationLimits.regimeObservables

/-- The separator vector: the data the Stage 1309 list omits.
Audit/verification expenditure, interest payments, contractual
default events, collateral composition of loans, revaluation
response — each field on its own line with its own type. -/
structure SeparatorVector where
  auditSpend : ℝ
  interestPayments : ℝ
  defaultEvents : ℝ
  collateralComposition : ℝ
  revaluationResponse : ℝ

#print axioms IdentificationLimits.SeparatorVector

/-- The separators of a regime economy, read off its supplied
fields. -/
def separatorVector (e : RegimeEconomy I) : SeparatorVector where
  auditSpend := e.auditSpend
  interestPayments := e.interestPayments
  defaultEvents := e.defaultEvents
  collateralComposition := e.collateralComposition
  revaluationResponse := e.revaluationResponse

#print axioms IdentificationLimits.separatorVector

omit [DecidableEq I] in
/-- **Binding collateral is visible in one coordinate.** If the
collateral constraint binds exactly and debt is positive, the
land-collateral-share observable equals `1`. The headline
NEGATIVE is that this still does not identify the regime: the
R0 economy of the pair sits at the same coordinate. -/
theorem binding_share_one [Nonempty I] {e : RegimeEconomy I}
    (hbind : e.quantities.debt =
      e.quantities.chi * e.quantities.landValue)
    (hdebt : 0 < e.quantities.debt) :
    (regimeObservables e).landCollateralShare = 1 := by
  unfold regimeObservables ObservableMap.observableMap
  rw [← hbind]
  exact div_self hdebt.ne'

#print axioms IdentificationLimits.binding_share_one

/-- R0 quantities: pledgeability `1/2`, land value `4`,
ownership-financing book `2`, investment `1 + 1` over output
`4`, shares `(3/4, 1/4)`, failure mass `1` of `4`. -/
noncomputable def r0Quantities :
    ObservableMap.ModelQuantities (Fin 2) where
  chi := 1 / 2
  landValue := 4
  debt := 2
  invG := 1
  invC := 1
  output := 4
  shares := ![3 / 4, 1 / 4]
  defaultMass := 1
  stateMass := 4

#print axioms IdentificationLimits.r0Quantities

/-- R1 quantities: pledgeability `1/4`, land value `8`, debt `2`
with `chi * landValue = 2`, so the collateral constraint binds
exactly; investment `2 + 2` over output `8`, shares
`(1/4, 3/4)`, default mass `2` of `8`. -/
noncomputable def r1Quantities :
    ObservableMap.ModelQuantities (Fin 2) where
  chi := 1 / 4
  landValue := 8
  debt := 2
  invG := 2
  invC := 2
  output := 8
  shares := ![1 / 4, 3 / 4]
  defaultMass := 2
  stateMass := 8

#print axioms IdentificationLimits.r1Quantities

/-- The R0 member of the indistinguishable pair: low audit rate
`1/10`, audit expenditure `1/10`, no interest payments, no
contractual default events, no land-backed loan composition, no
revaluation response. -/
noncomputable def r0Economy : RegimeEconomy (Fin 2) where
  regime := Regime.R0
  quantities := r0Quantities
  auditRate := 1 / 10
  auditSpend := 1 / 10
  interestPayments := 0
  defaultEvents := 0
  collateralComposition := 0
  revaluationResponse := 0

#print axioms IdentificationLimits.r0Economy

/-- The R1 member: binding collateral, interest payments equal
to the Stage 1291 witness premium, one contractual default
event, fully land-backed loan composition, positive revaluation
response. Audit rate and expenditure are `0`: verification of
output is not what debt contracts pay for. -/
noncomputable def r1Economy : RegimeEconomy (Fin 2) where
  regime := Regime.R1
  quantities := r1Quantities
  auditRate := 0
  auditSpend := 0
  interestPayments :=
    DebtContractPrimitive.premium
      DebtContractPrimitive.witnessContract
  defaultEvents := 1
  collateralComposition := 1
  revaluationResponse := 1 / 2

#print axioms IdentificationLimits.r1Economy

theorem topShare_r0 :
    ObservableMap.topShare r0Quantities.shares = 3 / 4 := by
  apply le_antisymm
  · refine ObservableMap.topShare_le (fun i => ?_)
    fin_cases i <;> norm_num [r0Quantities]
  · have h := ObservableMap.le_topShare r0Quantities.shares 0
    norm_num [r0Quantities] at h ⊢
    exact h

#print axioms IdentificationLimits.topShare_r0

theorem topShare_r1 :
    ObservableMap.topShare r1Quantities.shares = 3 / 4 := by
  apply le_antisymm
  · refine ObservableMap.topShare_le (fun i => ?_)
    fin_cases i <;> norm_num [r1Quantities]
  · have h := ObservableMap.le_topShare r1Quantities.shares 1
    norm_num [r1Quantities] at h ⊢
    exact h

#print axioms IdentificationLimits.topShare_r1

theorem r0_valid : RegimeValid r0Economy := by
  refine ⟨⟨by norm_num [r0Economy, r0Quantities],
      by norm_num [r0Economy, r0Quantities],
      by norm_num [r0Economy, r0Quantities],
      by norm_num [r0Economy, r0Quantities],
      by norm_num [r0Economy, r0Quantities],
      by norm_num [r0Economy, r0Quantities],
      by norm_num [r0Economy, r0Quantities],
      by norm_num [r0Economy, r0Quantities], ?_, ?_,
      by norm_num [r0Economy, r0Quantities],
      by norm_num [r0Economy, r0Quantities],
      by norm_num [r0Economy, r0Quantities]⟩,
    by norm_num [r0Economy], by norm_num [r0Economy],
    by norm_num [r0Economy], by norm_num [r0Economy],
    by norm_num [r0Economy], by norm_num [r0Economy],
    by norm_num [r0Economy], by norm_num [r0Economy],
    fun _ => rfl, fun _ => rfl, fun h => by
      simp [r0Economy] at h⟩
  · intro i
    fin_cases i <;> norm_num [r0Economy, r0Quantities]
  · norm_num [r0Economy, r0Quantities, Fin.sum_univ_two]

#print axioms IdentificationLimits.r0_valid

theorem r1_valid : RegimeValid r1Economy := by
  have hprem :
      0 ≤ DebtContractPrimitive.premium
        DebtContractPrimitive.witnessContract := by
    rw [DebtContractPrimitive.debt_contract_witness.2.1]
    norm_num
  refine ⟨⟨by norm_num [r1Economy, r1Quantities],
      by norm_num [r1Economy, r1Quantities],
      by norm_num [r1Economy, r1Quantities],
      by norm_num [r1Economy, r1Quantities],
      by norm_num [r1Economy, r1Quantities],
      by norm_num [r1Economy, r1Quantities],
      by norm_num [r1Economy, r1Quantities],
      by norm_num [r1Economy, r1Quantities], ?_, ?_,
      by norm_num [r1Economy, r1Quantities],
      by norm_num [r1Economy, r1Quantities],
      by norm_num [r1Economy, r1Quantities]⟩,
    by norm_num [r1Economy], by norm_num [r1Economy],
    by norm_num [r1Economy], hprem,
    by norm_num [r1Economy], by norm_num [r1Economy],
    by norm_num [r1Economy], by norm_num [r1Economy],
    fun h => by simp [r1Economy] at h,
    fun h => by simp [r1Economy] at h,
    fun _ => by norm_num [r1Economy, r1Quantities]⟩
  · intro i
    fin_cases i <;> norm_num [r1Economy, r1Quantities]
  · norm_num [r1Economy, r1Quantities, Fin.sum_univ_two]

#print axioms IdentificationLimits.r1_valid

theorem observables_pair :
    regimeObservables r0Economy = ⟨1, 1 / 2, 3 / 4, 5 / 8, 1 / 4⟩ ∧
    regimeObservables r1Economy = ⟨1, 1 / 2, 3 / 4, 5 / 8, 1 / 4⟩ := by
  have htop0 : ObservableMap.topShare ![3 / 4, 1 / 4] = 3 / 4 :=
    topShare_r0
  have htop1 : ObservableMap.topShare ![1 / 4, 3 / 4] = 3 / 4 :=
    topShare_r1
  constructor
  · unfold regimeObservables ObservableMap.observableMap
    simp only [r0Economy, r0Quantities,
      CaptureConcentration.herf, Fin.sum_univ_two,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [htop0]
    norm_num
  · unfold regimeObservables ObservableMap.observableMap
    simp only [r1Economy, r1Quantities,
      CaptureConcentration.herf, Fin.sum_univ_two,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [htop1]
    norm_num

#print axioms IdentificationLimits.observables_pair

/-- **NEGATIVE, headline: the regime is not identified from the
Stage 1309 observables.** A valid R0 economy with low audit rate
`1/10` and a valid R1 economy with binding collateral generate
the identical observable vector. In Stage 1245's terms each lies
in the other's identified set and neither point is
parameter-identified from this list. Same observed data, two
regimes: the list does not separate ownership-with-low-audits
from debt-with-binding-collateral. -/
theorem regime_not_identified_from_observables :
    RegimeValid r0Economy ∧ RegimeValid r1Economy ∧
    r0Economy.regime = Regime.R0 ∧
    r1Economy.regime = Regime.R1 ∧
    r0Economy.auditRate < 1 / 2 ∧
    r1Economy.quantities.debt =
      r1Economy.quantities.chi *
        r1Economy.quantities.landValue ∧
    r0Economy ≠ r1Economy ∧
    regimeObservables r0Economy = regimeObservables r1Economy ∧
    r1Economy ∈
      ComputeEquilibriumMultiplicityBoundaries.IdentifiedSet
        regimeObservables (regimeObservables r0Economy) ∧
    r0Economy ∈
      ComputeEquilibriumMultiplicityBoundaries.IdentifiedSet
        regimeObservables (regimeObservables r1Economy) ∧
    ¬ ComputeEquilibriumMultiplicityBoundaries.ParameterIdentified
        regimeObservables r0Economy ∧
    ¬ ComputeEquilibriumMultiplicityBoundaries.ParameterIdentified
        regimeObservables r1Economy := by
  obtain ⟨h0, h1⟩ := observables_pair
  have hobs : regimeObservables r0Economy =
      regimeObservables r1Economy := h0.trans h1.symm
  have hne : r0Economy ≠ r1Economy := by
    intro h
    have hr := congrArg RegimeEconomy.regime h
    simp [r0Economy, r1Economy] at hr
  refine ⟨r0_valid, r1_valid, rfl, rfl,
    by norm_num [r0Economy],
    by norm_num [r1Economy, r1Quantities], hne, hobs,
    hobs.symm, hobs, fun hid => hne (hid r1Economy hobs.symm).symm,
    fun hid => hne (hid r0Economy hobs)⟩

#print axioms IdentificationLimits.regime_not_identified_from_observables

/-- **The separating data, computed for both economies.** Audit
expenditure, interest payments, contractual default events,
collateral composition and revaluation response each differ
across the pair, in the stated direction; the enriched
observable (Stage 1309 vector paired with separators) therefore
separates this pair. Which stage proves each difference in
general: audit expenditure Stage 1301, interest and default
Stage 1291, collateral composition Stage 1295, revaluation
response Stage 1312. Here the values are the pair's, computed. -/
theorem separators_differ :
    separatorVector r0Economy = ⟨1 / 10, 0, 0, 0, 0⟩ ∧
    separatorVector r1Economy = ⟨0, 1 / 2, 1, 1, 1 / 2⟩ ∧
    r1Economy.auditSpend < r0Economy.auditSpend ∧
    r0Economy.interestPayments < r1Economy.interestPayments ∧
    r0Economy.defaultEvents < r1Economy.defaultEvents ∧
    r0Economy.collateralComposition <
      r1Economy.collateralComposition ∧
    r0Economy.revaluationResponse <
      r1Economy.revaluationResponse ∧
    (regimeObservables r0Economy, separatorVector r0Economy) ≠
      (regimeObservables r1Economy, separatorVector r1Economy) := by
  have hprem :
      DebtContractPrimitive.premium
          DebtContractPrimitive.witnessContract = 1 / 2 :=
    DebtContractPrimitive.debt_contract_witness.2.1
  refine ⟨rfl, ?_, by norm_num [r0Economy, r1Economy],
    by simp only [r0Economy, r1Economy]; rw [hprem]; norm_num,
    by norm_num [r0Economy, r1Economy],
    by norm_num [r0Economy, r1Economy],
    by norm_num [r0Economy, r1Economy], fun h => ?_⟩
  · unfold separatorVector
    simp only [r1Economy]
    rw [hprem]
  · have hsep := congrArg Prod.snd h
    have haudit := congrArg SeparatorVector.auditSpend hsep
    norm_num [separatorVector, r0Economy, r1Economy] at haudit

#print axioms IdentificationLimits.separators_differ

/-- **NEGATIVE companion: more of the same data does not help.**
Every function of the observable vector alone agrees on the
pair, and a replicated sample of any size `n` is identical for
the two economies. The fibre is exact, not sampling noise
(Stage 1245 form): separation requires different data — the
separators — not more of this list. -/
theorem more_of_same_data_no_help :
    (∀ (β : Type*) (g : ObservableMap.ObservableVector → β),
      g (regimeObservables r0Economy) =
        g (regimeObservables r1Economy)) ∧
    (∀ n : ℕ,
      (fun _ : Fin n => regimeObservables r0Economy) =
        (fun _ : Fin n => regimeObservables r1Economy)) := by
  obtain ⟨h0, h1⟩ := observables_pair
  have hobs : regimeObservables r0Economy =
      regimeObservables r1Economy := h0.trans h1.symm
  exact ⟨fun _ g => by rw [hobs], fun _ => by rw [hobs]⟩

#print axioms IdentificationLimits.more_of_same_data_no_help

/-- **NEGATIVE companion: identification is not estimation.**
No estimator reading only the observable vector returns the
correct regime for both economies. Exact-fibre statement about
the stated list; no sampling theory, standard error, or
real-economy claim is made or needed. -/
theorem identification_not_estimation :
    ¬ ∃ est : ObservableMap.ObservableVector → Regime,
      est (regimeObservables r0Economy) = Regime.R0 ∧
      est (regimeObservables r1Economy) = Regime.R1 := by
  rintro ⟨est, h0, h1⟩
  obtain ⟨ho0, ho1⟩ := observables_pair
  rw [ho0] at h0
  rw [ho1] at h1
  rw [h0] at h1
  exact Regime.noConfusion h1

#print axioms IdentificationLimits.identification_not_estimation

/-- **Non-vacuity witness.** Both economies valid with every
hypothesis discharged at numbers, regimes distinct, audit rate
low in R0, collateral binding in R1, observables identical and
non-degenerate — investment rate `1/2`, top share `3/4`,
Herfindahl `5/8`, default rate `1/4`, land share `1` forced by
binding — separators computed and distinct, identified-set
membership both ways. The NEGATIVE is exhibited where all its
conditions hold. -/
theorem identification_witness :
    RegimeValid r0Economy ∧ RegimeValid r1Economy ∧
    regimeObservables r0Economy = ⟨1, 1 / 2, 3 / 4, 5 / 8, 1 / 4⟩ ∧
    regimeObservables r1Economy = ⟨1, 1 / 2, 3 / 4, 5 / 8, 1 / 4⟩ ∧
    separatorVector r0Economy = ⟨1 / 10, 0, 0, 0, 0⟩ ∧
    separatorVector r1Economy = ⟨0, 1 / 2, 1, 1, 1 / 2⟩ ∧
    r0Economy ∈
      ComputeEquilibriumMultiplicityBoundaries.IdentifiedSet
        regimeObservables (regimeObservables r1Economy) ∧
    r1Economy ∈
      ComputeEquilibriumMultiplicityBoundaries.IdentifiedSet
        regimeObservables (regimeObservables r0Economy) := by
  obtain ⟨ho0, ho1⟩ := observables_pair
  obtain ⟨hs0, hs1, -⟩ := separators_differ
  exact ⟨r0_valid, r1_valid, ho0, ho1, hs0, hs1,
    ho0.trans ho1.symm, ho1.trans ho0.symm⟩

#print axioms IdentificationLimits.identification_witness

end IdentificationLimits
