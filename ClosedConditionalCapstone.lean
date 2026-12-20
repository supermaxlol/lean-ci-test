/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Shehzad Ahmed
-/
import CanonicalJointTuple
import ConstrainedShares
import DatedJointExistence
import PathIdentificationCanonical
import BindingPriceOwnershipPrice
import EnvelopeInteriorityTVC
import UniquenessMultiplicityDichotomy
import BallotRetainedContestability
import HeterogeneityEntryExitESC
import MultiSectorPostWageStability
import StochasticJointGeneral
import ScopeProcessReaudit

/-!
# Closed conditional capstone (Stage 1781) -- composed, PARTIAL

Integrated in v2.34. Final stage of the residual-closure plan
(Stages 1770--1781). This file was a checklist and gate definition:
`closed_conditional_gate_iff` is `Iff.rfl` over supplied evidence
propositions and proves nothing about any residual. That checklist is
kept below, named as a checklist. The headline is now a composed
theorem whose proof imports Stages 1770--1780 and applies their
theorems; it still does not earn the closed-conditional label.

**Composed headline.** `closed_conditional_capstone_PARTIAL` proves
`ComposedResidualLegs par z parD parP residualEvidence scopeGate
processGate` by applying, at the same canonical tuple `(par, z)`
under the explicit named hypothesis
`hJoint : CanonicalJointTuple.JointEquilibrium par z`:

* Stage 1774 `EnvelopeInteriorityTVC.canonical_tuple_interior_coordinates`
  (positive capital, compute capital and claim price, corrected
  successor saving leg at every date);
* Stage 1776 `BallotRetainedContestability.canonical_tuple_ballot_retained_floor`
  (ballot equals shares, floor at rule level, retained split, ESC
  liabilities);
* Stage 1777 `HeterogeneityEntryExitESC.canonical_tuple_active_sector_esc`
  (active-sector entry rule, sector allocations, ESC liabilities);
* Stage 1778 `MultiSectorPostWageStability.canonical_tuple_sector_income`
  (sector allocations, non-labour income, corrected saving leg);
* Stage 1773 `BindingPriceOwnershipPrice.canonical_tuple_price_kappa_ballot`
  (positive claim price, ballot, floor, saving-fraction FOC sum and
  ratios);
* Stage 1770 `CanonicalJointTuple.equilibrium_derived_coordinates`;
* Stage 1770 `CanonicalJointTuple.strong_derived_coordinates`, under
  the explicit `StrongJointEquilibrium par z` hypothesis inside that
  leg (Euler growth, saving fractions, active-sector positivity,
  contestability cap binding, positive issuance/dividends/output).
  Base `hJoint` does not supply the optimality and binding-price
  fields, and Stage 1770's scale-one base witness is not strong, so
  this leg stays conditional;
* Stage 1775 `UniquenessMultiplicityDichotomy.canonical_tuple_multiplicity`
  (two distinct joint equilibria at the witness primitives, ballot and
  saving-fraction sum at both: unconditional uniqueness is false
  there; conditional uniqueness at general `par` is not proved by
  Stage 1775, whose conditional uniqueness is in the Stage 1028 model
  with no identification to this tuple, so it is OPEN);
* Stage 1771 `DatedJointExistence.dated_path_corrected_leg_PARTIAL` at
  `parD` under its sign hypotheses (dated joint equilibrium exists
  from primitives, corrected successor leg at every date);
* Stage 1772 `PathIdentificationCanonical.dated_existence_on_this_tuple`
  at `parP` under its sign hypotheses (equilibrium path with derived
  saving fractions, ballot and positive capital);
* Stage 1779 `StochasticJointGeneral.deterministic_restriction_targets`
  (deterministic canonical restriction target at the witness
  primitives; no identification of a stochastic economy with that
  target is proved, so residual 4 identification is OPEN);
* Stage 1780 `ScopeProcessReaudit.enumeration_complete`,
  `allProcessGates_length` and `pro_rata_scope_NEGATIVE` (44 scope
  stages dispositioned exactly once, 8 process gates, pro-rata
  issuance freezes shares);
* this stage's `kappa_level_saveStep_NEGATIVE` and the
  missing-evidence blocking theorems.

**Hypotheses left, and why.** `hJoint` is supplied because no theorem
constructs a Stage 1770 joint equilibrium for general primitives
(Stage 1770 has witness primitives only), and the Stage 1771 dated
path does not transport into the canonical tuple: its translation
violates the original saving leg (Stages 1771/1772 obstruction
theorems). `parD` and `parP` are separate because Stages 1771 and
1772 define distinct `Primitives` structures with no identification
theorem between them or to the canonical primitives; their sign
hypotheses are the component theorems' own. Legs that cannot apply
at this tuple, each OPEN: Stage 1774 Euler/TVC as stated there (the
canonical tuple has no marginal-utility coordinate); Stage 1776
voting equilibrium and maintained contestability (they need
compute-economy parameters, a constitution, quotas and payoff data
that the canonical primitives do not carry, with no identification
theorem); Stage 1777 free-entry set identification with the canonical
active coordinate (not proved there); Stage 1778 joint convergence
(it needs a labour-corners hypothesis and capital-output ratio
convergence on the owner path, neither derived for `z`); Stage 1773
binding-price path existence on its own tuple (the canonical leg
above is price/kappa/ballot at an assumed equilibrium); Stage 1772
owner-path identification (aggregate-patience, capital-path and
output identification hypotheses are not derived); scope and process
evidence for Stage 1780 (that stage supplies none, and empirical and
external-review gates are outside the Lean stages). Residual,
scope and process evidence propositions therefore remain supplied
checklist inputs, discharged by nothing here.

**Checklist, counts and NEGATIVEs.** `ClosedConditionalLabel` is the
conjunction of twelve residual evidence propositions, a scope gate
and a process gate; `closed_conditional_gate_iff` is its `Iff.rfl`
unfolding and discharges no item. Enumeration: 8 derived-in-tuple, 2
NEGATIVE-bounded (residuals 2 and 6), 1 scope-dispositioned, 1
process-gated. Round-2 status on current evidence: 0
closed-conditional, 2 NEGATIVE-bounded, 10 partial survivors.
`kappa_level_saveStep_NEGATIVE` (legacy name
`unconditional_closure_NEGATIVE`) proves only saving-step scale
invariance at profiles `(1, 2)` and `(2, 4)`; it does not prove
unconditional closure impossible in general.
`joint_equilibrium_hypothesis_NEGATIVE` drops the named hypothesis
`hJoint`: at the witness primitives the zero-scale path is not a
joint equilibrium and the composed legs fail.

**Witness.** `composed_headline_witness` and `witness_concrete`
apply the composed headline at the Stage 1770 witness primitives and
scale-one path, Stage 1771 witness primitives and
`witnessPathPrimitives`, with residual 1 evidence missing, so the
label is blocked with residual 1 named as survivor.

**Changed statements.** Old headline: the `Iff.rfl` checklist
unfolding conjoined with the scale NEGATIVE, over supplied evidence
propositions only. New headline:
`closed_conditional_capstone_PARTIAL` takes `hJoint`, `parD` and
`parP` with their sign hypotheses and proves `ComposedResidualLegs`
by the applications above. Old `witness_concrete` witnessed checklist
bookkeeping under hypothetical evidence; new `witness_concrete`
exports the composed legs at the witness objects with the label
blocked. The checklist definition, enumeration, round-2 counts,
scale NEGATIVE and canonical tuple bridge are unchanged.

**Status: PARTIAL. Closed-conditional is OPEN and not earned.** No
joint fixed point beyond the assumed `hJoint` equilibrium is proved,
no residual/scope/process evidence is discharged, and quoting this
stage as a closed capstone would overclaim.
-/


namespace ClosedConditionalCapstone

/-- How a residual must close for the closed conditional label. -/
inductive RequiredDisposition where
  | derivedInTuple
  | negativeBounded
  | scopeDispositioned
  | processGated
deriving DecidableEq, Repr

/-- The twelve residuals of the feasibility audit, in audit
order. -/
inductive Residual where
  | datedPathIdentification
  | kappaLevelIdentification
  | bindingAndOwnershipPrice
  | stochasticGeneralTuple
  | envelopeEulerTvcInteriority
  | uniquenessMultiplicity
  | governanceBallotDerivedShares
  | retainedContestabilityMaintained
  | heterogeneityEntryExitEsc
  | multiSectorPostWageStability
  | scopeGenerality
  | processGates
deriving DecidableEq, Repr

/-- Required disposition of each residual (audit classification;
see module doc). Residuals 2 and 6 close by NEGATIVE boundary,
permanently; the rest must be derived in-tuple, dispositioned,
or process-gated as named. -/
def requiredDisposition : Residual → RequiredDisposition
  | .datedPathIdentification => .derivedInTuple
  | .kappaLevelIdentification => .negativeBounded
  | .bindingAndOwnershipPrice => .derivedInTuple
  | .stochasticGeneralTuple => .derivedInTuple
  | .envelopeEulerTvcInteriority => .derivedInTuple
  | .uniquenessMultiplicity => .negativeBounded
  | .governanceBallotDerivedShares => .derivedInTuple
  | .retainedContestabilityMaintained => .derivedInTuple
  | .heterogeneityEntryExitEsc => .derivedInTuple
  | .multiSectorPostWageStability => .derivedInTuple
  | .scopeGenerality => .scopeDispositioned
  | .processGates => .processGated

/-- Stage(s) assigned to close each residual. Stage 1770, the
canonical joint tuple, is the common prerequisite for all and
is therefore not listed per residual. -/
def closingStages : Residual → List Nat
  | .datedPathIdentification => [1771, 1772]
  | .kappaLevelIdentification => [1773]
  | .bindingAndOwnershipPrice => [1773]
  | .stochasticGeneralTuple => [1779]
  | .envelopeEulerTvcInteriority => [1774]
  | .uniquenessMultiplicity => [1775]
  | .governanceBallotDerivedShares => [1776]
  | .retainedContestabilityMaintained => [1776]
  | .heterogeneityEntryExitEsc => [1777]
  | .multiSectorPostWageStability => [1778]
  | .scopeGenerality => [1780]
  | .processGates => [1780]

/-- All twelve residuals, in audit order. -/
def allResiduals : List Residual :=
  [.datedPathIdentification, .kappaLevelIdentification,
   .bindingAndOwnershipPrice, .stochasticGeneralTuple,
   .envelopeEulerTvcInteriority, .uniquenessMultiplicity,
   .governanceBallotDerivedShares,
   .retainedContestabilityMaintained, .heterogeneityEntryExitEsc,
   .multiSectorPostWageStability, .scopeGenerality, .processGates]

theorem allResiduals_length : allResiduals.length = 12 := by decide

theorem allResiduals_nodup : allResiduals.Nodup := by decide

/-- Disposition counts: 8 derived-in-tuple, 2 NEGATIVE-bounded,
1 scope-dispositioned, 1 process-gated. -/
theorem disposition_counts :
    (allResiduals.filter
        (fun r => requiredDisposition r = .derivedInTuple)).length = 8
      ∧ (allResiduals.filter
          (fun r => requiredDisposition r = .negativeBounded)).length = 2
      ∧ (allResiduals.filter
          (fun r => requiredDisposition r = .scopeDispositioned)).length
          = 1
      ∧ (allResiduals.filter
          (fun r => requiredDisposition r = .processGated)).length
          = 1 := by decide

/-- **Enumeration theorem.** Twelve residuals, no duplicates,
counts `8 + 2 + 1 + 1 = 12`: every residual carries exactly one
required disposition, so residual count `0` under the checklist
below means every residual dispositioned, none dropped. -/
theorem enumeration_complete :
    allResiduals.length = 12
      ∧ allResiduals.Nodup
      ∧ (allResiduals.filter
            (fun r => requiredDisposition r = .derivedInTuple)).length
          + (allResiduals.filter
              (fun r => requiredDisposition r = .negativeBounded)).length
          + (allResiduals.filter
              (fun r =>
                requiredDisposition r = .scopeDispositioned)).length
          + (allResiduals.filter
              (fun r => requiredDisposition r = .processGated)).length
        = allResiduals.length := by
  refine ⟨allResiduals_length, allResiduals_nodup, ?_⟩
  rw [disposition_counts.1, disposition_counts.2.1,
    disposition_counts.2.2.1, disposition_counts.2.2.2,
    allResiduals_length]

/-- Every closing stage 1771--1780 is assigned to at least one
residual, and no assigned stage lies outside 1771--1780 (1770
is the prerequisite, 1781 is this checklist). -/
theorem stage_mapping_covers :
    (∀ n ∈ List.range' 1771 10,
      ∃ r ∈ allResiduals, n ∈ closingStages r)
      ∧ ∀ r ∈ allResiduals, ∀ n ∈ closingStages r,
          1771 ≤ n ∧ n ≤ 1780 := by decide

/-- Checklist definition of the closed conditional label,
relative to supplied evidence propositions: disposition
evidence for every residual, the Stage 1780 scope gate, and
the process gates. This is a definition, not a theorem. The
evidence propositions are hypotheses; this stage supplies and
discharges none of them, and closed-conditional is OPEN. -/
def ClosedConditionalLabel
    (residualEvidence : Residual → Prop)
    (scopeGate processGate : Prop) : Prop :=
  (∀ r : Residual, residualEvidence r) ∧ scopeGate ∧ processGate

/-- **Checklist unfolding, by `Iff.rfl`.** This restates the
definition of `ClosedConditionalLabel` and nothing more. It
discharges no residual, scope or process evidence, and it is
not evidence that the label is earned. Closed-conditional
remains OPEN until each checklist item is supplied and
audited against named theorems. -/
theorem closed_conditional_gate_iff
    (residualEvidence : Residual → Prop)
    (scopeGate processGate : Prop) :
    ClosedConditionalLabel residualEvidence scopeGate processGate
      ↔ (∀ r : Residual, residualEvidence r)
        ∧ scopeGate ∧ processGate :=
  Iff.rfl

/-- Survivors under an evidence assignment: residuals whose
disposition evidence is missing. -/
def Survivors (residualEvidence : Residual → Prop) : Set Residual :=
  {r | ¬ residualEvidence r}

/-- **PARTIAL of a missing residual (NEGATIVE for the label).**
Any residual without disposition evidence blocks the label and
is a named survivor. -/
theorem partial_of_missing_residual
    {residualEvidence : Residual → Prop} {scopeGate processGate : Prop}
    {r : Residual} (hr : ¬ residualEvidence r) :
    ¬ ClosedConditionalLabel residualEvidence scopeGate processGate
      ∧ r ∈ Survivors residualEvidence :=
  ⟨fun h => hr (h.1 r), hr⟩

/-- **PARTIAL of a missing scope/process gate.** Even with all
residual evidence supplied, a missing scope gate or process
gate blocks the label: scope exclusions and process validation
are part of the headline, not footnotes. -/
theorem partial_of_missing_scope_or_process
    {residualEvidence : Residual → Prop} {scopeGate processGate : Prop}
    (h : ¬ scopeGate ∨ ¬ processGate) :
    ¬ ClosedConditionalLabel residualEvidence scopeGate processGate := by
  intro hlabel
  cases h with
  | inl hs => exact hs hlabel.2.1
  | inr hp => exact hp hlabel.2.2

theorem survivors_nonempty_of_missing
    {residualEvidence : Residual → Prop}
    (h : ∃ r : Residual, ¬ residualEvidence r) :
    (Survivors residualEvidence).Nonempty := by
  obtain ⟨r, hr⟩ := h
  exact ⟨r, hr⟩

/-- The narrow claim refuted below: successor shares from
`ConstrainedShares.saveStep` alone determine the weight profile
itself, level included. Nothing broader is defined or refuted
here. -/
def UnconditionalKappaLevel : Prop :=
  ∀ κ κ' : Fin 2 → ℝ, ∀ s : Fin 2 → ℝ,
    ConstrainedShares.saveStep κ s = ConstrainedShares.saveStep κ' s
      → κ = κ'

/-- **NEGATIVE, narrowly stated: saving-step scale
invariance only.** Distinct positive weight profiles `(1, 2)`
and `(2, 4)` give the identical `ConstrainedShares.saveStep`
successor at equal shares, computed from the base definition,
so that step alone does not determine the weight level.
Residual 2 closes only as ratios modulo scale plus a named
normalisation, insofar as its closure route is through that
saving step. This does not prove that unconditional closure in
general is impossible, and it covers no other residual or
coordinate. Also stated below under the legacy name
`unconditional_closure_NEGATIVE`, with the same narrow scope. -/
theorem kappa_level_saveStep_NEGATIVE :
    ¬ UnconditionalKappaLevel := by
  intro h
  have hstep :
      ConstrainedShares.saveStep
          (fun i : Fin 2 => if i = 0 then (1 : ℝ) else 2)
          (fun _ => 1 / 2)
        = ConstrainedShares.saveStep
            (fun i : Fin 2 => if i = 0 then (2 : ℝ) else 4)
            (fun _ => 1 / 2) := by
    funext i
    fin_cases i <;>
      norm_num [ConstrainedShares.saveStep, Fin.sum_univ_two]
  have heq := h _ _ _ hstep
  have h0 := congrFun heq 0
  norm_num at h0

  · exact (partial_of_missing_residual (scopeGate := True) (processGate := True)
      (r := Residual.datedPathIdentification) (by simp)).1
  · exact (partial_of_missing_residual (scopeGate := True) (processGate := True)
      (r := Residual.datedPathIdentification) (by simp)).2

/-- Round-2 evidence status of a residual, on current evidence.
`closedConditional` would require a proved theorem deriving
the coordinate inside the Stage 1770 canonical tuple under
named primitives; no residual currently has that (Stage 1770 is
imported here only for its witness). `negativeBounded` means the proved
NEGATIVE boundary is the closure shape. `partialSurvivor`
means named evidence is still missing. -/
inductive Round2Status where
  | closedConditional
  | negativeBounded
  | partialSurvivor
deriving DecidableEq, Repr

/-- Round-2 status assignment (audit classification on current
evidence, not proof). Residuals 2 (κ level: scale fibre,
`kappa_level_saveStep_NEGATIVE` above) and 6
(uniqueness/multiplicity: conditional uniqueness plus true
two-equilibrium multiplicity, Stage 1775) are NEGATIVE-bounded.
Every other residual is a partial survivor: residual 1 (dated
path, Stages 1771--1772) and residual 3 (binding/ownership
price, Stage 1773) are reconciled to the tuple only
as translations, with StrongSavingLeg obstructing; residuals
4, 5, 7, 8, 9, 10 rest on PARTIAL Stages 1779, 1774, 1776,
1776, 1777, 1778 whose headline legs are stated off-tuple,
with only named coordinate conclusions composed at the
canonical tuple and identification OPEN; residual 11 is
dispositioned by the Stage 1780 enumeration but scope
evidence is not earned, and residual 12 process evidence is
not earned. No residual is `closedConditional`, because none
is proved derived inside the canonical tuple. -/
def round2Status : Residual → Round2Status
  | .datedPathIdentification => .partialSurvivor
  | .kappaLevelIdentification => .negativeBounded
  | .bindingAndOwnershipPrice => .partialSurvivor
  | .stochasticGeneralTuple => .partialSurvivor
  | .envelopeEulerTvcInteriority => .partialSurvivor
  | .uniquenessMultiplicity => .negativeBounded
  | .governanceBallotDerivedShares => .partialSurvivor
  | .retainedContestabilityMaintained => .partialSurvivor
  | .heterogeneityEntryExitEsc => .partialSurvivor
  | .multiSectorPostWageStability => .partialSurvivor
  | .scopeGenerality => .partialSurvivor
  | .processGates => .partialSurvivor

/-- The round-2 partial survivors, in audit order: residuals
1, 3, 4, 5, 7, 8, 9, 10, 11, 12. -/
def round2Survivors : List Residual :=
  allResiduals.filter (fun r => round2Status r = .partialSurvivor)

/-- **Round-2 counts.** `0` closed-conditional, `2`
NEGATIVE-bounded (residuals 2 and 6), `10` partial survivors;
`0 + 2 + 10 = 12`. The closed-conditional label is not earned
on current evidence. -/
theorem round2_counts :
    (allResiduals.filter
        (fun r => round2Status r = .closedConditional)).length = 0
      ∧ (allResiduals.filter
          (fun r => round2Status r = .negativeBounded)).length = 2
      ∧ (allResiduals.filter
          (fun r => round2Status r = .partialSurvivor)).length = 10
      ∧ ¬ ∃ r ∈ allResiduals,
          round2Status r = .closedConditional := by decide

/-- **Round-2 survivors list.** Exactly residuals 1, 3, 4, 5,
7, 8, 9, 10, 11, 12 survive as partial; residuals 2 and 6 are
exactly the NEGATIVE-bounded pair. -/
theorem round2_survivors :
    round2Survivors
        = [.datedPathIdentification, .bindingAndOwnershipPrice,
           .stochasticGeneralTuple,
           .envelopeEulerTvcInteriority,
           .governanceBallotDerivedShares,
           .retainedContestabilityMaintained,
           .heterogeneityEntryExitEsc,
           .multiSectorPostWageStability, .scopeGenerality,
           .processGates]
      ∧ (allResiduals.filter
          (fun r => round2Status r = .negativeBounded))
        = [.kappaLevelIdentification, .uniquenessMultiplicity]
      ∧ round2Survivors.length = 10 := by decide

/-- **Round-2 label not earned (NEGATIVE for the label).**
Residual 1 is a partial survivor, so under any evidence
assignment that withholds its in-tuple evidence, the
closed-conditional
label is blocked with residual 1 named. -/
theorem round2_label_not_earned
    {residualEvidence : Residual → Prop} {scopeGate processGate : Prop}
    (h : ¬ residualEvidence .datedPathIdentification) :
    round2Status .datedPathIdentification = .partialSurvivor
      ∧ ¬ ClosedConditionalLabel residualEvidence scopeGate
          processGate
      ∧ Residual.datedPathIdentification
          ∈ Survivors residualEvidence :=
  ⟨rfl,
   (partial_of_missing_residual (scopeGate := scopeGate)
     (processGate := processGate) h).1,
   (partial_of_missing_residual (scopeGate := scopeGate)
     (processGate := processGate) h).2⟩


/-- Concrete Stage 1772 primitives for the witness, with the same
numbers as Stage 1771 `DatedJointExistence.witnessPar`. The two
`Primitives` structures are distinct types with no identification
theorem between them, so each is supplied separately. -/
def witnessPathPrimitives :
    PathIdentificationCanonical.Primitives (Fin 1) (Fin 1)
      (Fin 1) where
  β := fun _ => 1 / 2
  A := 2
  α := 1 / 2
  γ := 1 / 2
  δ := 1 / 2
  lam := 1
  Lbar := 1
  K0 := 1
  x0 := fun _ => 1
  q := fun _ => 1
  a := fun _ => 1
  cap := fun _ => 1 / 4
  retainedRate := 1 / 4
  floorRate := 1 / 8
#print axioms ClosedConditionalCapstone.witnessPathPrimitives

/-- **Composed residual legs (PARTIAL).** Each leg is the conclusion
of a named component theorem applied in
`closed_conditional_capstone_PARTIAL` below: Stage 1774 interior
coordinates, Stage 1776 ballot/retained/floor/ESC, Stage 1777 active
sector/ESC, Stage 1778 sector/income, Stage 1773 price/kappa/ballot,
Stage 1770 derived coordinates, Stage 1770 strong derived coordinates
under the explicit `StrongJointEquilibrium` hypothesis, Stage 1775
multiplicity at the witness primitives, Stage 1771 dated existence
with corrected successor leg, Stage 1772 dated existence on its tuple,
Stage 1779 deterministic restriction target, Stage 1780 scope
enumeration and pro-rata boundary, the saving-step scale NEGATIVE,
and the checklist blocked under missing evidence. Legs that cannot
apply at this tuple are not included; the module doc names each one
and exactly why. -/
def ComposedResidualLegs {I G J : Type*} [Fintype I] [Fintype G]
    [Fintype J]
    (par : CanonicalJointTuple.Primitives I J)
    (z : ℕ → CanonicalJointTuple.JointState I G J)
    {I' κ' J' : Type*} [Fintype I'] [Fintype κ'] [Fintype J']
    (parD : DatedJointExistence.Primitives I' κ' J')
    (parP : PathIdentificationCanonical.Primitives I' κ' J')
    (residualEvidence : Residual → Prop)
    (scopeGate processGate : Prop) : Prop :=
  (∀ t : ℕ, 0 < (z t).K ∧ 0 < (z t).Kc ∧ 0 < (z t).ph ∧
      (1 - par.delta) * (z t).K + (z t).s * (z t).Y
        = (∑ i, par.beta i * (z t).x i)
          * ((1 - par.delta) * (z t).K + (z t).div
            + (z t).retained)) ∧
  (∀ t : ℕ, (z t).ballot = (z t).x ∧ (z t).floor = par.floorRule ∧
      (z t).retained
        = par.retainedShare
          * ((z t).Y - (z t).w * ∑ i, (z t).hours i) ∧
      (z t).escLiabilities = (z t).K + (z t).Kc) ∧
  (∀ t : ℕ,
    (∀ j, (z t).active j = true
      ↔ par.entryCost j ≤ (z t).ph * par.sectorTech j) ∧
    (∀ j, 0 ≤ (z t).sector j) ∧
    ∑ j, (z t).sector j = (z t).K ∧
    (z t).escLiabilities = (z t).K + (z t).Kc) ∧
  (∀ t : ℕ, (∀ j, 0 ≤ (z t).sector j) ∧
    ∑ j, (z t).sector j = (z t).K ∧
    (∀ i, (z t).m i = (z t).div * (z t).x i + par.endowment i) ∧
    (1 - par.delta) * (z t).K + (z t).s * (z t).Y
      = (∑ i, par.beta i * (z t).x i)
        * ((1 - par.delta) * (z t).K + (z t).div
          + (z t).retained)) ∧
  (∀ t : ℕ, 0 < (z t).ph ∧ (z t).ballot = (z t).x ∧
      (z t).floor = par.floorRule ∧
      ∑ i, (z t).kappaS i
        = ∑ i, par.beta i / (1 + par.beta i) ∧
      ∀ i j : I, par.beta j ≠ 0 →
        (z t).kappaS i / (z t).kappaS j
          = (par.beta i / (1 + par.beta i))
            / (par.beta j / (1 + par.beta j))) ∧
  (∀ t : ℕ, (1 - par.delta) * (z t).K + (z t).s * (z t).Y
        = (∑ i, par.beta i * (z t).x i)
          * ((1 - par.delta) * (z t).K + (z t).div
            + (z t).retained) ∧
      (∀ i, (z t).m i = (z t).div * (z t).x i + par.endowment i) ∧
      (z t).ballot = (z t).x ∧
      (z t).floor = par.floorRule ∧
      (z t).escLiabilities = (z t).K + (z t).Kc ∧
      ∑ i, (z t).kappaS i
        = ∑ i, par.beta i / (1 + par.beta i)) ∧
  (∀ _hStrong : CanonicalJointTuple.StrongJointEquilibrium par z,
    ∀ t : ℕ, (∀ i, (z (t + 1)).c i
        = par.beta i
          * CanonicalJointTuple.claimGrossReturn (z t) (z (t + 1))
          * (z t).c i) ∧
      (∀ i, (z t).kappaS i = par.beta i / (1 + par.beta i)) ∧
      (∀ j, 0 < (z t).sector j ↔ (z t).active j = true) ∧
      (∀ j, 0 < (z t).sector j →
        par.entryCost j ≤ (z t).ph * par.sectorTech j) ∧
      (∃ i, (z t).x i = 1 - (z t).floor) ∧
      0 < (z t).invK + (z t).invC ∧ 0 < (z t).div ∧
      0 < (z t).Y) ∧
  (∃ z₁ z₂ : ℕ → CanonicalJointTuple.JointState (Fin 1) (Fin 1)
        (Fin 1),
      CanonicalJointTuple.JointEquilibrium
          CanonicalJointTuple.witnessPrimitives z₁ ∧
        CanonicalJointTuple.JointEquilibrium
          CanonicalJointTuple.witnessPrimitives z₂ ∧ z₁ ≠ z₂ ∧
        ∀ t, (z₁ t).ballot = (z₁ t).x ∧ (z₂ t).ballot = (z₂ t).x ∧
          ∑ i, (z₁ t).kappaS i = (1 / 3 : ℝ) ∧
          ∑ i, (z₂ t).kappaS i = (1 / 3 : ℝ)) ∧
  (∃ zD : ℕ → DatedJointExistence.JointState I' κ' J',
      DatedJointExistence.JointEquilibrium parD zD ∧
        ∀ t, DatedJointExistence.CorrectedSuccessorLeg parD
          (zD t)) ∧
  (∃ zP : ℕ → PathIdentificationCanonical.JointState I' κ' J',
      PathIdentificationCanonical.JointEquilibrium parP zP ∧
        (∀ t, (zP t).kappa
          = PathIdentificationCanonical.focKappa parP) ∧
        (∀ t, (zP t).ballot = (zP t).x) ∧
        (∀ t, 0 < (zP t).K)) ∧
  (∃ z₀ : ℕ → CanonicalJointTuple.JointState (Fin 1) (Fin 1)
        (Fin 1),
      CanonicalJointTuple.JointEquilibrium
          CanonicalJointTuple.witnessPrimitives z₀ ∧
        ∀ t, (z₀ t).ballot = (z₀ t).x ∧
          ∑ i, (z₀ t).kappaS i = (1 / 3 : ℝ)) ∧
  ((ScopeProcessReaudit.allStages.length = 44 ∧
      ScopeProcessReaudit.allStages.Nodup ∧
      ScopeProcessReaudit.allStages.map
          ScopeProcessReaudit.stageNumber
        = List.range' 1726 44 ∧
      (ScopeProcessReaudit.allStages.filter
            (fun s => ScopeProcessReaudit.disposition s
              = .projection)).length
          + (ScopeProcessReaudit.allStages.filter
              (fun s => ScopeProcessReaudit.disposition s
                = .negativeBounded)).length
          + (ScopeProcessReaudit.allStages.filter
              (fun s => ScopeProcessReaudit.disposition s
                = .exclusion)).length
        = ScopeProcessReaudit.allStages.length) ∧
    ScopeProcessReaudit.allProcessGates.length = 8 ∧
    ∀ (γ : ℕ → ℝ), (∀ t : ℕ, 0 ≤ γ t) → ∀ (n x0 : ℝ) (t : ℕ),
      ShareConvergence.path γ 1 n x0 t = x0) ∧
  ¬ UnconditionalKappaLevel ∧
  ((∀ r : Residual, ¬ residualEvidence r →
      ¬ ClosedConditionalLabel residualEvidence scopeGate
          processGate ∧ r ∈ Survivors residualEvidence) ∧
    ((¬ scopeGate ∨ ¬ processGate) →
      ¬ ClosedConditionalLabel residualEvidence scopeGate
        processGate))
#print axioms ClosedConditionalCapstone.ComposedResidualLegs

/-- **Composed headline (PARTIAL, closed-conditional OPEN).** Every
leg of `ComposedResidualLegs` is obtained by applying a named
component theorem: Stages 1774, 1776, 1777, 1778, 1773 and 1770 at
the same canonical tuple `(par, z)` under the explicit hypothesis
`hJoint`; Stage 1770 strong coordinates under the explicit strong
hypothesis inside that leg; Stage 1775 multiplicity at the witness
primitives; Stage 1771 dated existence at `parD` and Stage 1772 dated
existence at `parP` under their sign hypotheses; Stage 1779
deterministic restriction target; Stage 1780 enumeration and pro-rata
boundary; and this stage's scale NEGATIVE and missing-evidence
blocking. No leg is a supplied conjunct or the `Iff.rfl` checklist
unfolding, and no residual, scope or process evidence is discharged:
the label remains OPEN. -/
theorem closed_conditional_capstone_PARTIAL
    {I G J : Type*} [Fintype I] [Fintype G] [Fintype J]
    {par : CanonicalJointTuple.Primitives I J}
    {z : ℕ → CanonicalJointTuple.JointState I G J}
    (hJoint : CanonicalJointTuple.JointEquilibrium par z)
    {I' κ' J' : Type*} [Fintype I'] [Fintype κ'] [Fintype J']
    [Nonempty I']
    (parD : DatedJointExistence.Primitives I' κ' J')
    (hβD : ∀ i, 0 < parD.β i) (hAD : 0 < parD.A)
    (hαD : 0 < parD.α) (hδD : parD.δ ≤ 1) (hK0D : 0 < parD.K0)
    (hx0D : ∀ i, 0 < parD.x0 i)
    (hx0sumD : (∑ i, parD.x0 i) = 1)
    (parP : PathIdentificationCanonical.Primitives I' κ' J')
    (hβP : ∀ i, 0 < parP.β i) (hAP : 0 < parP.A)
    (hαP : 0 < parP.α) (hδP : parP.δ ≤ 1) (hK0P : 0 < parP.K0)
    (hx0P : ∀ i, 0 < parP.x0 i)
    (hx0sumP : (∑ i, parP.x0 i) = 1)
    (residualEvidence : Residual → Prop)
    (scopeGate processGate : Prop) :
    ComposedResidualLegs par z parD parP residualEvidence
      scopeGate processGate :=
  ⟨fun t => EnvelopeInteriorityTVC.canonical_tuple_interior_coordinates
      hJoint t,
   fun t => BallotRetainedContestability.canonical_tuple_ballot_retained_floor
      hJoint t,
   fun t => HeterogeneityEntryExitESC.canonical_tuple_active_sector_esc
      hJoint t,
   fun t => MultiSectorPostWageStability.canonical_tuple_sector_income
      hJoint t,
   fun t => BindingPriceOwnershipPrice.canonical_tuple_price_kappa_ballot
      hJoint t,
   fun t => CanonicalJointTuple.equilibrium_derived_coordinates
      hJoint t,
   fun hStrong t =>
     CanonicalJointTuple.strong_derived_coordinates hStrong t,
   UniquenessMultiplicityDichotomy.canonical_tuple_multiplicity,
   DatedJointExistence.dated_path_corrected_leg_PARTIAL parD hβD
     hAD hαD hδD hK0D hx0D hx0sumD,
   PathIdentificationCanonical.dated_existence_on_this_tuple parP
     hβP hAP hαP hδP hK0P hx0P hx0sumP,
   (StochasticJointGeneral.deterministic_restriction_targets parD
     hβD hAD hαD hδD hK0D hx0D hx0sumD).1,
   ⟨ScopeProcessReaudit.enumeration_complete,
     ScopeProcessReaudit.allProcessGates_length,
     fun γ hγ n x0 t =>
       ScopeProcessReaudit.pro_rata_scope_NEGATIVE γ hγ n x0 t⟩,
   kappa_level_saveStep_NEGATIVE,
   ⟨fun r hr => partial_of_missing_residual hr,
     fun h => partial_of_missing_scope_or_process h⟩⟩
#print axioms
  ClosedConditionalCapstone.closed_conditional_capstone_PARTIAL

/-- **Non-vacuity witness for the composed headline.** The composed
headline is applied at the Stage 1770 witness primitives and constant
scale-one witness path, Stage 1771 witness primitives and
`witnessPathPrimitives`, with residual 1 evidence missing: the label
is blocked with residual 1 named as survivor, and the round-2 counts
are `0` closed-conditional, `2` NEGATIVE-bounded, `10` partial
survivors. Closed-conditional remains OPEN. -/
theorem composed_headline_witness :
    ∃ (par : CanonicalJointTuple.Primitives (Fin 1) (Fin 1))
      (z : ℕ → CanonicalJointTuple.JointState (Fin 1) (Fin 1)
        (Fin 1))
      (parD : DatedJointExistence.Primitives (Fin 1) (Fin 1)
        (Fin 1))
      (parP : PathIdentificationCanonical.Primitives (Fin 1)
        (Fin 1) (Fin 1)),
      par = CanonicalJointTuple.witnessPrimitives ∧
        z = (fun _ => CanonicalJointTuple.witnessState 1) ∧
        parD = DatedJointExistence.witnessPar ∧
        parP = witnessPathPrimitives ∧
        ComposedResidualLegs par z parD parP
            (fun r => r ≠ Residual.datedPathIdentification)
            True True ∧
        ¬ ClosedConditionalLabel
            (fun r => r ≠ Residual.datedPathIdentification)
            True True ∧
        Residual.datedPathIdentification
          ∈ Survivors
            (fun r => r ≠ Residual.datedPathIdentification) ∧
        (allResiduals.filter
            (fun r => round2Status r
              = .closedConditional)).length = 0 ∧
        (allResiduals.filter
            (fun r => round2Status r
              = .negativeBounded)).length = 2 ∧
        (allResiduals.filter
            (fun r => round2Status r
              = .partialSurvivor)).length = 10 := by
  refine ⟨CanonicalJointTuple.witnessPrimitives,
    fun _ => CanonicalJointTuple.witnessState 1,
    DatedJointExistence.witnessPar, witnessPathPrimitives,
    rfl, rfl, rfl, rfl,
    closed_conditional_capstone_PARTIAL
      (CanonicalJointTuple.witness_equilibrium one_pos)
      DatedJointExistence.witnessPar
      (fun _ => by norm_num [DatedJointExistence.witnessPar])
      (by norm_num [DatedJointExistence.witnessPar])
      (by norm_num [DatedJointExistence.witnessPar])
      (by norm_num [DatedJointExistence.witnessPar])
      (by norm_num [DatedJointExistence.witnessPar])
      (fun _ => by norm_num [DatedJointExistence.witnessPar])
      (by simp [DatedJointExistence.witnessPar])
      witnessPathPrimitives
      (fun _ => by norm_num [witnessPathPrimitives])
      (by norm_num [witnessPathPrimitives])
      (by norm_num [witnessPathPrimitives])
      (by norm_num [witnessPathPrimitives])
      (by norm_num [witnessPathPrimitives])
      (fun _ => by norm_num [witnessPathPrimitives])
      (by simp [witnessPathPrimitives])
      (fun r => r ≠ Residual.datedPathIdentification) True True,
    (partial_of_missing_residual (scopeGate := True)
      (processGate := True)
      (r := Residual.datedPathIdentification) (by simp)).1,
    (partial_of_missing_residual (scopeGate := True)
      (processGate := True)
      (r := Residual.datedPathIdentification) (by simp)).2,
    round2_counts.1, round2_counts.2.1, round2_counts.2.2.1⟩
#print axioms ClosedConditionalCapstone.composed_headline_witness

/-- **NEGATIVE (dropped named hypothesis `hJoint`).** At the witness
primitives, the constant zero-scale path is not a joint equilibrium
and the composed legs fail: the Stage 1774 interior leg would require
`0 < 0`. The other headline inputs are the witness objects of
`composed_headline_witness`, whose sign hypotheses hold there, so
`hJoint` is load-bearing and cannot be dropped. -/
theorem joint_equilibrium_hypothesis_NEGATIVE :
    ¬ CanonicalJointTuple.JointEquilibrium
        CanonicalJointTuple.witnessPrimitives
        (fun _ => CanonicalJointTuple.witnessState 0) ∧
      ¬ ComposedResidualLegs
          CanonicalJointTuple.witnessPrimitives
          (fun _ => CanonicalJointTuple.witnessState 0)
          DatedJointExistence.witnessPar witnessPathPrimitives
          (fun _ => True) True True := by
  constructor
  · intro h
    have hK := (h.viable 0).1
    exact lt_irrefl 0 hK
  · intro h
    have hK := (h.1 0).1
    exact lt_irrefl 0 hK
#print axioms
  ClosedConditionalCapstone.joint_equilibrium_hypothesis_NEGATIVE

/-- Non-vacuity witness under the standard witness name: the composed
headline applied at the witness objects, as in
`composed_headline_witness`. Changed statement: this previously
witnessed only checklist bookkeeping under hypothetical evidence; it
now exports the composed legs. -/
theorem witness_concrete :
    ∃ (par : CanonicalJointTuple.Primitives (Fin 1) (Fin 1))
      (z : ℕ → CanonicalJointTuple.JointState (Fin 1) (Fin 1)
        (Fin 1))
      (parD : DatedJointExistence.Primitives (Fin 1) (Fin 1)
        (Fin 1))
      (parP : PathIdentificationCanonical.Primitives (Fin 1)
        (Fin 1) (Fin 1)),
      par = CanonicalJointTuple.witnessPrimitives ∧
        z = (fun _ => CanonicalJointTuple.witnessState 1) ∧
        parD = DatedJointExistence.witnessPar ∧
        parP = witnessPathPrimitives ∧
        ComposedResidualLegs par z parD parP
            (fun r => r ≠ Residual.datedPathIdentification)
            True True ∧
        ¬ ClosedConditionalLabel
            (fun r => r ≠ Residual.datedPathIdentification)
            True True ∧
        Residual.datedPathIdentification
          ∈ Survivors
            (fun r => r ≠ Residual.datedPathIdentification) ∧
        (allResiduals.filter
            (fun r => round2Status r
              = .closedConditional)).length = 0 ∧
        (allResiduals.filter
            (fun r => round2Status r
              = .negativeBounded)).length = 2 ∧
        (allResiduals.filter
            (fun r => round2Status r
              = .partialSurvivor)).length = 10 :=
  composed_headline_witness

/-- Legacy name. Scope is only the saving-step kappa scale
fibre proved above, not unconditional closure in general. -/
theorem unconditional_closure_NEGATIVE :
    ¬ UnconditionalKappaLevel :=
  kappa_level_saveStep_NEGATIVE

/-- **Canonical tuple bridge (non-vacuity only).** Stage 1770
has a strong joint equilibrium witness. The checklist label
above is not thereby earned. -/
theorem canonical_tuple_bridge :
    CanonicalJointTuple.StrongJointEquilibrium
      CanonicalJointTuple.witnessPrimitives
      (fun _ => CanonicalJointTuple.witnessState (1 / 2)) :=
  CanonicalJointTuple.witness_strong_equilibrium

end ClosedConditionalCapstone

#print axioms ClosedConditionalCapstone.enumeration_complete
#print axioms ClosedConditionalCapstone.partial_of_missing_residual
#print axioms ClosedConditionalCapstone.kappa_level_saveStep_NEGATIVE
#print axioms ClosedConditionalCapstone.witness_concrete
#print axioms ClosedConditionalCapstone.unconditional_closure_NEGATIVE
#print axioms ClosedConditionalCapstone.canonical_tuple_bridge
#print axioms ClosedConditionalCapstone.round2_counts
#print axioms ClosedConditionalCapstone.round2_survivors
#print axioms ClosedConditionalCapstone.round2_label_not_earned
