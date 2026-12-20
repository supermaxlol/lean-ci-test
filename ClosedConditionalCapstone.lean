/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Shehzad Ahmed
-/
import CanonicalJointTuple
import ConstrainedShares

/-!
# Closed conditional capstone (Stage 1781)

Integrated in v2.34. Final stage of
the residual-closure plan (Stages 1770--1781): one canonical
joint tuple, every coordinate derived in-tuple under named
primitive assumptions or bounded by a proved NEGATIVE at the
same tuple, residual count `0` by that definition, scope
exclusions in the headline.

**This file is a checklist and gate definition, not the
capstone proof, and closed-conditional is OPEN: not earned.**
Stage 1770 is imported only for `canonical_tuple_bridge`,
which records its strong joint equilibrium witness as
non-vacuity; no Stage 1770--1780 residual, scope or process
evidence is proved or discharged here, and that witness does
not earn the label. `ClosedConditionalLabel` is
defined as the conjunction of twelve residual evidence
propositions, a scope gate proposition and a process gate
proposition, all supplied as hypotheses.
`closed_conditional_gate_iff` is `Iff.rfl`: it unfolds that
definition and proves nothing about any residual, scope or
process evidence. It is a checklist restatement, not a gate
theorem with mathematical content, and it must not be quoted
as evidence that any item on the checklist holds. What is
proved here is the enumeration and counts, that missing
evidence blocks the label by definition with the missing
residual named as a survivor, and one narrow NEGATIVE about
saving-fraction scale, stated below. The label would be earned
only if disposition evidence is supplied for every one of the
twelve residuals, together with the Stage 1780 scope gate and
process gates, and that evidence is audited against named
theorems; on the evidence in this file, none, the honest label
is PARTIAL and closed-conditional is OPEN.

## Results

1. **Residual enumeration** (`enumeration_complete`): the twelve
   residuals of the feasibility audit, each assigned exactly one
   required disposition -- `derivedInTuple` (8: residuals
   1, 3, 4, 5, 7, 8, 9, 10), `negativeBounded` (2: residuals
   2 κ-scale and 6 uniqueness/multiplicity, where the NEGATIVE
   *is* the closure), `scopeDispositioned` (1: residual 11,
   Stage 1780), `processGated` (1: residual 12). Counts
   `8 + 2 + 1 + 1 = 12`.
2. **Stage mapping** (`stage_mapping_covers`): residual-closing
   stages are 1771--1780 (1770 canonical tuple is the common
   prerequisite), each of 1771--1780 assigned to at least one
   residual, no stage outside 1770--1780 used.
3. **Checklist definition** (`ClosedConditionalLabel`, with
   `closed_conditional_gate_iff` as its `Iff.rfl` unfolding):
   the label is defined to be the conjunction of every
   residual evidence proposition, the scope gate proposition
   and the process gate proposition. The iff is definitional
   and discharges no item. Evidence for a `derivedInTuple`
   residual would mean a proved theorem deriving that
   coordinate inside the canonical tuple under named
   primitives; for a `negativeBounded` residual, the NEGATIVE
   restated at that tuple plus the conditional statement it
   bounds (κ ratios modulo scale with a named normalisation;
   conditional uniqueness plus a true two-equilibrium
   multiplicity exhibit). None of that evidence is supplied
   here.
4. **PARTIAL with survivors** (`partial_of_missing_residual`,
   `partial_of_missing_scope_or_process`): if any residual,
   scope, or process evidence proposition is false, the label
   does not hold, by the definition, and the missing residual
   is a named survivor. On the evidence supplied in this file,
   none, closed-conditional is **OPEN and not earned**;
   quoting this stage as a closed capstone would overclaim.
5. **Saving-fraction scale NEGATIVE, narrowly stated**
   (`kappa_level_saveStep_NEGATIVE`, also stated under the
   legacy name `unconditional_closure_NEGATIVE`): this
   theorem proves
   only that `ConstrainedShares.saveStep` is invariant under
   rescaling its weight profile, exhibited by profiles `(1, 2)`
   and `(2, 4)` at equal shares, so successor shares from that
   step alone do not determine the weight level. It does not
   prove that unconditional closure in general is impossible,
   and it says nothing about any other residual, coordinate or
   equilibrium notion. Residual 2 can close only as
   ratios modulo scale plus a named normalisation, insofar as
   its closure route is through that saving step.

## Built on

`ConstrainedShares.saveStep (κ s : I → ℝ) : I → ℝ :=
fun i => κ i * s i / ∑ j, κ j * s j` (exact base definition;
the scale-fibre exhibit restates the Stage 1677 NEGATIVE from
the base definition; the only neighbouring-stage import is
Stage 1770, for the bridge witness at the end). Residual
list, classes, kill criteria and stage plan from
`RESIDUAL_FEASIBILITY_AUDIT.md` and `ROADMAP_1770_PLUS.md`;
scope/process gate shape from Stage 1780's design (restated as
evidence hypotheses here; the checklist itself imports no
residual evidence theorem).

## Supplied vs derived

| Object | Status in this stage |
| --- | --- |
| Residual list, required dispositions, stage mapping | Supplied (audit classification) |
| Residual/scope/process evidence predicates | Supplied as hypotheses to the checklist; not discharged here |
| Enumeration, counts, mapping coverage, survivor theorems, saving-step scale NEGATIVE | Derived in-proof |
| Checklist definition and its iff unfolding | Definition and `Iff.rfl`; no evidence discharged |
| Residual, scope or process evidence for Stages 1770--1780 discharged here; scope/process gates passed; closed-conditional earned | Not claimed; OPEN. Stage 1770 is imported only for the bridge witness |

## Status

**PARTIAL (checklist). Closed-conditional is OPEN and not
earned.** Complete only as a checklist definition with an
enumeration, survivor bookkeeping, the narrow saving-step
scale NEGATIVE, and the Stage 1770 bridge witness. The label itself would be earned only when
Stages 1770--1780 supply the evidence named above with
compile/lane/CI verdicts and that evidence is audited item by
item against named theorems; the `Iff.rfl` checklist unfolding
contributes no evidence toward that. If some residual stops at
its kill criterion, this stage stands as the atlas of its
survivors, in the manner of Stages 1716/1758/1769.

## Not claimed

No joint fixed point, conditional or otherwise, is proved here.
No Stage 1770--1780 residual, scope or process evidence is
discharged here; Stage 1770 is used only for the bridge
witness, which earns no checklist item.
Closed-conditional is OPEN. The saving-step scale NEGATIVE
covers only weight-level identification from that step; it is
not a proof that unconditional closure in general is
impossible. Empirical, legal/Shariah and external-review
validation are process gates, outside the Lean stage count.

**NEGATIVE.** `kappa_level_saveStep_NEGATIVE` (legacy name
`unconditional_closure_NEGATIVE`, same narrow scope),
`partial_of_missing_residual`,
`partial_of_missing_scope_or_process`.

**Non-vacuity.** `witness_concrete`: concrete counts; the
checklist label holds under full hypothetical evidence
propositions; blocked with residual 1 named as survivor under
a concrete assignment missing exactly its evidence; and the
saving-step scale exhibit computed. Hypothetical evidence
assignments witness the checklist bookkeeping, not the
programme's current evidence, and closed-conditional remains
OPEN.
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

/-- **Headline checklist (PARTIAL, closed-conditional
OPEN).** The checklist definition unfolds by `Iff.rfl` to full
residual, scope and process evidence propositions, none of
which is discharged here, and the narrow saving-step scale
NEGATIVE holds. The label is not earned on the evidence in
this file. -/
theorem closed_conditional_capstone_PARTIAL
    (residualEvidence : Residual → Prop)
    (scopeGate processGate : Prop) :
    (ClosedConditionalLabel residualEvidence scopeGate processGate
      ↔ (∀ r : Residual, residualEvidence r)
        ∧ scopeGate ∧ processGate)
      ∧ ¬ UnconditionalKappaLevel :=
  ⟨closed_conditional_gate_iff residualEvidence scopeGate processGate,
   kappa_level_saveStep_NEGATIVE⟩

/-- **Non-vacuity witness.** Concrete counts; checklist label
holds under full hypothetical evidence propositions; blocked
with residual 1 (dated path identification) named as survivor
under a concrete assignment missing exactly its evidence.
Closed-conditional remains OPEN. -/
theorem witness_concrete :
    allResiduals.length = 12
      ∧ ClosedConditionalLabel (fun _ => True) True True
      ∧ ¬ ClosedConditionalLabel
          (fun r => r ≠ Residual.datedPathIdentification) True True
      ∧ Residual.datedPathIdentification
          ∈ Survivors (fun r => r ≠ Residual.datedPathIdentification)
      ∧ ¬ UnconditionalKappaLevel
      ∧ ((ClosedConditionalLabel (fun _ => True) True True
            ↔ (∀ r : Residual, (fun _ => True) r) ∧ True ∧ True)
          ∧ ¬ UnconditionalKappaLevel) := by
  refine ⟨allResiduals_length, ⟨fun _ => trivial, trivial, trivial⟩,
    ?_, ?_, kappa_level_saveStep_NEGATIVE,
    closed_conditional_capstone_PARTIAL (fun _ => True) True True⟩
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
#print axioms ClosedConditionalCapstone.closed_conditional_capstone_PARTIAL
#print axioms ClosedConditionalCapstone.partial_of_missing_residual
#print axioms ClosedConditionalCapstone.kappa_level_saveStep_NEGATIVE
#print axioms ClosedConditionalCapstone.witness_concrete
#print axioms ClosedConditionalCapstone.unconditional_closure_NEGATIVE
#print axioms ClosedConditionalCapstone.canonical_tuple_bridge
#print axioms ClosedConditionalCapstone.round2_counts
#print axioms ClosedConditionalCapstone.round2_survivors
#print axioms ClosedConditionalCapstone.round2_label_not_earned
