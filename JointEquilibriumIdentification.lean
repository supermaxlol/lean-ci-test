/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Shehzad Ahmed
-/
import ObservableImplicationsOfOwnershipEconomies
import IdentificationLimits
import StructuralIdentificationAndCalibration

/-!
# Joint equilibrium identification (Stage 1664)

Roadmap Joint Endogenous Equilibrium 1617--1666, Milestone 45,
Stage 1664: `JointEquilibriumIdentification`. Separate draft; not
integrated into the formal library and not published. Classified
COMPOSE by the overlap audit: the new content is a falsifiable
observable prediction distinguishing a joint equilibrium from mere
viable-path or accounting existence, together with the exact
non-identification boundaries of that prediction. Drafts 1462, 1489
and 1610 are names only and are not composed. No observable, regime
economy or calibration system is redefined here; all three are the
published objects of Stages 1407, 1313 and 1408.

**Headline.** `joint_equilibrium_falsifiable_predictions` composes,
inside its proof, Stage 1407
`ObservableImplicationsOfOwnershipEconomies.ownership_income_implication`,
Stage 1313 `IdentificationLimits.observables_pair` and Stage 1408
`StructuralIdentificationAndCalibration.observational_equivalence_boundary`
at one observable system `s` and one calibration system `c`. The
prediction that can fail is stated against independently observed
incomes `observedBroad` and `observedTop`, not against the defined
incomes: if the observed incomes are the joint-equilibrium incomes
`broadIncome s` and `topIncome s`, with ownership shares summing to
one and non-zero profit, then each observed income share of profit
equals its ownership share and the observed incomes sum to profit.
The contrapositives are in the same statement: an observed broad
income share different from `s.broadShare` refutes the
joint-equilibrium income prediction, and observed incomes not
summing to profit refute the pair of predictions jointly. A viable
or accounting-consistent path makes neither prediction by itself,
as the NEGATIVE exhibits. The same headline carries the two
boundaries that stop the prediction being over-read: the Stage 1309
observable vector does not identify the regime (a valid
ownership-only economy and a valid debt economy share it exactly),
and a product moment does not identify its two parameters
separately (rescaling one up and the other down leaves it fixed;
recovery of the second parameter needs the first supplied and
non-zero).

**Supplied vs derived.**

| Object | Status in this stage |
| --- | --- |
| Observable system `s`: output, absorption, wage bill, profit, broad/top ownership shares, stocks, claims, reserves | Supplied (Stage 1407 `ObservableSystem` fields) |
| Shares summing to one `hshares`; non-zero profit `hprofit` | Supplied hypotheses of the prediction |
| Observed incomes `observedBroad`, `observedTop` | Supplied data, independent of the defined incomes; this independence is what makes the prediction falsifiable |
| Identification of observed with joint-equilibrium incomes | Hypothesis of each prediction leg, refuted by the contrapositive legs when the data disagree; not assumed |
| Calibration system `c` with parameters `c.alpha`, `c.beta` | Supplied (Stage 1408 `CalibrationSystem` fields) |
| Observed income shares equal ownership shares; observed incomes sum to profit | Derived (Stage 1407 `ownership_income_implication` in the headline proof) |
| Falsifier contrapositives | Derived in the headline proof from the same Stage 1407 legs |
| Regime non-identification from the observable vector | Derived (Stage 1313 `observables_pair` in the headline proof) |
| Product-moment rescaling invariance; parameter recovery only with the other parameter supplied non-zero | Derived (Stage 1408 `observational_equivalence_boundary` in the headline proof) |
| That any real economy is at a joint equilibrium; measurement of shares, profit or observed incomes; separator data separating the regimes in general; derivation of `s`, household fractions or non-labour incomes in the Stage 1024 economy | Not claimed; empirical measurement and Stages 1630, 1636, 1656 |

**NEGATIVE.** `accounting_viable_not_joint_equilibrium_NEGATIVE`:
at the Stage 1407 witness system the accounting residual is zero,
so the path is accounting-consistent, yet an observed broad income
of `150` is not the joint-equilibrium broad income `180` and its
share of profit `1 / 2` is not the broad ownership share `3 / 5`.
Accounting or viable-path existence therefore does not imply the
joint-equilibrium prediction, and the prediction is exhibited
failing where accounting holds.

**Non-vacuity.** `witness_concrete` reuses Stage 1407
`witness_concrete` and Stage 1313 `identification_witness`: at the
witness system the prediction holds with broad income `180`, top
income `120`, incomes summing to profit `300`, shares summing to
one and broad income share `3 / 5`; and the two regime economies
are valid with the identical observable vector and distinct
separator vectors, so both the prediction and its
non-identification boundary are inhabited.

**Status: PARTIAL (COMPOSE).** The falsifiable prediction, its
contrapositives and the two non-identification boundaries are
proved as stated from the three named base theorems. This is not
an empirical identification result and not evidence that any
observed economy is a joint equilibrium: the shares, profit and
observed incomes are supplied data, regime separation needs the
separator data of Stage 1313 rather than the observable vector
alone, and the Stage 1024 supplied objects remain exactly as
tabled above.
-/

namespace JointEquilibriumIdentification

open ObservableImplicationsOfOwnershipEconomies
open IdentificationLimits
open StructuralIdentificationAndCalibration

/-- **Headline (COMPOSE).** Falsifiable joint-equilibrium income
predictions against independently observed incomes, with their
contrapositives, joined to the regime and product-moment
non-identification boundaries in one statement. -/
theorem joint_equilibrium_falsifiable_predictions
    (s : ObservableSystem) (c : CalibrationSystem)
    (observedBroad observedTop : ℝ)
    (hshares : s.broadShare + s.topShare = 1)
    (hprofit : s.profit ≠ 0) :
    (observedBroad = broadIncome s →
      ratioOf observedBroad s.profit = s.broadShare) ∧
    (observedTop = topIncome s →
      ratioOf observedTop s.profit = s.topShare) ∧
    (observedBroad = broadIncome s → observedTop = topIncome s →
      observedBroad + observedTop = s.profit) ∧
    (ratioOf observedBroad s.profit ≠ s.broadShare →
      observedBroad ≠ broadIncome s) ∧
    (observedBroad + observedTop ≠ s.profit →
      ¬ (observedBroad = broadIncome s ∧
        observedTop = topIncome s)) ∧
    (regimeObservables r0Economy = regimeObservables r1Economy ∧
      r0Economy.regime = Regime.R0 ∧
      r1Economy.regime = Regime.R1 ∧ r0Economy ≠ r1Economy) ∧
    (∀ factor : ℝ, factor ≠ 0 →
      productMomentOf (factor * c.alpha) (c.beta / factor)
        = productMomentOf c.alpha c.beta) ∧
    (c.alpha ≠ 0 →
      c.beta = productMomentOf c.alpha c.beta / c.alpha) := by
  obtain ⟨-, -, hsum, hratioBroad, hratioTop, -, -⟩ :=
    ownership_income_implication s
  obtain ⟨ho0, ho1⟩ := observables_pair
  obtain ⟨hrescale, -, -, -, -, hrecover⟩ :=
    observational_equivalence_boundary c
  have hne : r0Economy ≠ r1Economy := by
    intro h
    have hregime : Regime.R0 = Regime.R1 :=
      congrArg RegimeEconomy.regime h
    exact Regime.noConfusion hregime
  refine ⟨fun h => by rw [h]; exact hratioBroad hprofit,
    fun h => by rw [h]; exact hratioTop hprofit,
    fun hb ht => by rw [hb, ht]; exact hsum hshares,
    fun hneRatio h => hneRatio (by rw [h]; exact hratioBroad hprofit),
    fun hneSum hpair => hneSum (by
      rw [hpair.1, hpair.2]; exact hsum hshares),
    ⟨ho0.trans ho1.symm, rfl, rfl, hne⟩, hrescale, hrecover⟩

/-- **NEGATIVE.** Accounting consistency does not imply the
joint-equilibrium income prediction: at the witness system the
accounting residual is zero, yet observed broad income `150`
differs from the predicted `180` and its profit share `1 / 2`
differs from the broad ownership share `3 / 5`. -/
theorem accounting_viable_not_joint_equilibrium_NEGATIVE :
    accountingResidual witnessSystem = 0 ∧
    (150 : ℝ) ≠ broadIncome witnessSystem ∧
    ratioOf 150 witnessSystem.profit ≠ witnessSystem.broadShare := by
  refine ⟨ObservableImplicationsOfOwnershipEconomies.witness_concrete.1,
    ?_, ?_⟩
  · norm_num [ObservableImplicationsOfOwnershipEconomies.broadIncome,
      ObservableImplicationsOfOwnershipEconomies.shareOf,
      ObservableImplicationsOfOwnershipEconomies.witnessSystem]
  · norm_num [ObservableImplicationsOfOwnershipEconomies.ratioOf,
      ObservableImplicationsOfOwnershipEconomies.witnessSystem]

/-- **Non-vacuity witness.** The prediction holds at the Stage 1407
witness numbers, and the Stage 1313 regime pair is valid with
identical observables and distinct separators. -/
theorem witness_concrete :
    broadIncome witnessSystem = 180 ∧
    topIncome witnessSystem = 120 ∧
    broadIncome witnessSystem + topIncome witnessSystem = 300 ∧
    witnessSystem.broadShare + witnessSystem.topShare = 1 ∧
    ratioOf (broadIncome witnessSystem) witnessSystem.profit
      = 3 / 5 ∧
    RegimeValid r0Economy ∧ RegimeValid r1Economy ∧
    regimeObservables r0Economy = ⟨1, 1 / 2, 3 / 4, 5 / 8, 1 / 4⟩ ∧
    regimeObservables r1Economy = ⟨1, 1 / 2, 3 / 4, 5 / 8, 1 / 4⟩ ∧
    separatorVector r0Economy = ⟨1 / 10, 0, 0, 0, 0⟩ ∧
    separatorVector r1Economy = ⟨0, 1 / 2, 1, 1, 1 / 2⟩ := by
  obtain ⟨-, -, hbroad, htop, hsum, -, -, -, -, -, -, -, -, -, -, -,
    -, hshares, hratio, -, -⟩ :=
    ObservableImplicationsOfOwnershipEconomies.witness_concrete
  obtain ⟨hvalid0, hvalid1, ho0, ho1, hsep0, hsep1, -, -⟩ :=
    identification_witness
  exact ⟨hbroad, htop, hsum, hshares, hratio, hvalid0, hvalid1,
    ho0, ho1, hsep0, hsep1⟩

end JointEquilibriumIdentification

#print axioms
  JointEquilibriumIdentification.joint_equilibrium_falsifiable_predictions
#print axioms
  JointEquilibriumIdentification.accounting_viable_not_joint_equilibrium_NEGATIVE
#print axioms JointEquilibriumIdentification.witness_concrete
