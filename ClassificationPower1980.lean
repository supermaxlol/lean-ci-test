/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Shehzad Ahmed
-/
import EpistemicAuthority1979
import ClassificationCorrectness1826
import MaterialPowerCapstone1976

/-!
# Classification power (Stage 1980, Wave III)

Plan theorem target, with its conditions stated: an actor
controlling a classification rule can affect access to
opportunities without owning the underlying assets or possessing
direct enforcement authority, **provided the classification is an
operative input to the relevant gate**. Classification power is
not automatically effective in every institutional arrangement:
with the operative leg dropped, no classifier changes access at
all (`classification_inert_without_operative_gate`).

Credit-score recursion (plan Wave III, steps 1–6): data observed,
classification produced, classification gates financing, financing
changes next period's data, new data feeds the next
classification. `creditStep` is that recursion in-model: the
canonical farmer, classified ineligible, is denied financing, so
repayment history does not improve and the next classification is
again ineligible — a proved fixed point of exclusion. A farmer
above the threshold is financed and stays eligible. The recursion
is conditional on the stipulated transition; it is not an
empirical claim about real credit markets.

Overlap audit (exact): reuses Stage 1823 `Classification` /
`ActorData` / `bankClassify` / `employerClassify` / `farmerData` /
`modular_classification_differs` / `no_universal_classification`,
Stage 1826 `CorrectRelativeTo` / `bankTarget` / `employerTarget`.
No second classification type or score is defined (1947's
no-universal-profile constraint is respected: classifications are
categorical and mandate-relative). Cross-wave join (rewire 7.2,
done): `MaterialPowerCapstone1976` is imported and the
asset-inertness leg is restated below against Stage 1970
`OwnershipClaim`/`MajorityControl` and Stage 1974
`HasTitle`/`EffectiveControl` types: changing the herd
quantity moves neither the bank classification nor the
ownership/control distribution over the machinery.

**Status: PARTIAL (conditional).** Operative-gate condition and
recursion are proved in-model; real gate wiring, transition
magnitudes and legitimacy of criteria are OPEN.
Counts 0/2/10 unchanged. Merged to main; not a tagged release.
-/

namespace EpistemicPower

open InstitutionalAccessControl MaterialPower PowerArchitecture

/-- Access through a gate whose operative input may or may not be
the classification. `operative = true` is the plan's condition:
the classification actually decides access. With
`operative = false` the classification is recorded but inert. -/
def accessUnder (operative : Bool)
    (classify : ActorData → Classification) (d : ActorData) :
    Bool :=
  operative && decide (classify d = Classification.eligible)

/-- General inertness: without the operative leg, access is
constant in the classifier — classification alone, however
controlled, changes no access. -/
theorem classification_inert_without_operative_gate
    (c₁ c₂ : ActorData → Classification) (d : ActorData) :
    accessUnder false c₁ d = accessUnder false c₂ d := rfl

/-- The bank classification does not read herd quantity: control
of this classification rule is not ownership of the underlying
asset, and changing the asset holding alone changes nothing. -/
theorem bank_classification_asset_inert (d : ActorData) (n : Nat) :
    bankClassify { d with herdQuantity := n } = bankClassify d := by
  unfold bankClassify
  rfl

/-- Headline (PARTIAL as a stage, proved in-model): with the
classification operative at the gate, the classifier controller
decides access — bank rule denies the canonical farmer, employer
rule admits the same farmer — although the two controllers are
distinct institutions and the classification is asset-inert.
Without the operative leg both give the same (closed) access. -/
theorem classificationPower1980_PARTIAL :
    accessUnder true bankClassify farmerData = false ∧
      accessUnder true employerClassify farmerData = true ∧
      accessUnder false bankClassify farmerData =
        accessUnder false employerClassify farmerData ∧
      bankClassifier.institution ≠ employerClassifier.institution ∧
      bankClassify { farmerData with herdQuantity := 0 } =
        bankClassify farmerData :=
  ⟨by decide, by decide,
    classification_inert_without_operative_gate _ _ _,
    modular_classification_differs.2.2.2.1,
    bank_classification_asset_inert farmerData 0⟩

/-- One period of the credit-score recursion: financing follows
the operative bank classification; financed repayment history
improves by the stipulated increment, denied history is frozen.
Next period's classification reads the new data. -/
def creditStep (d : ActorData) : ActorData :=
  { d with repayment :=
      if accessUnder true bankClassify d then d.repayment + 3
      else d.repayment }

/-- Recursion, exclusion fixed point: the canonical farmer is
denied, repayment history does not move, and the next period's
classification is again ineligible. Steps 3–6 of the plan's
credit-score loop, closed in-model. -/
theorem credit_recursion_exclusion_fixed_point :
    creditStep farmerData = farmerData ∧
      bankClassify (creditStep farmerData) =
        Classification.ineligible ∧
      accessUnder true bankClassify (creditStep farmerData) =
        false :=
  ⟨by decide, by decide, by decide⟩

/-- Recursion, inclusion path: a farmer at the threshold is
financed, history improves, and eligibility persists next period.
The same rule produces both trajectories; initial classification
is load-bearing. -/
theorem credit_recursion_inclusion_persists :
    bankClassify { farmerData with repayment := 5 } =
        Classification.eligible ∧
      (creditStep { farmerData with repayment := 5 }).repayment =
        8 ∧
      bankClassify (creditStep { farmerData with repayment := 5 }) =
        Classification.eligible :=
  ⟨by decide, by decide, by decide⟩

/-- Witness (Test A): headline applied with Stage 1823/1826
composition — both classifications are correct relative to their
own stated targets, no universal classification exists, and the
operative gate converts exactly that difference into access. -/
theorem witness_1980 :
    CorrectRelativeTo bankClassify bankTarget farmerData ∧
      CorrectRelativeTo employerClassify employerTarget
        farmerData ∧
      accessUnder true bankClassify farmerData = false ∧
      accessUnder true employerClassify farmerData = true :=
  ⟨classification_correct_relative_targets.1,
    classification_correct_relative_targets.2.1,
    classificationPower1980_PARTIAL.1,
    classificationPower1980_PARTIAL.2.1⟩

/-- NEGATIVE (Test B, dropped hypothesis: operative gate input).
Drop operativeness and the employer's eligible classification
admits nobody: classification power without gate wiring is not
access power. This bounds the headline exactly as the plan
requires. -/
theorem operative_gate_drop_NEGATIVE :
    employerClassify farmerData = Classification.eligible ∧
      accessUnder false employerClassify farmerData = false ∧
      accessUnder true employerClassify farmerData = true :=
  ⟨by decide, by decide, by decide⟩

/-- Hollow audit (Test D): access is not a supplied field of the
actor — same data, classifier flip moves access only when
operative; asset flip moves neither classification nor access. -/
theorem access_not_supplied_hollow :
    accessUnder true bankClassify farmerData ≠
        accessUnder true employerClassify farmerData ∧
      accessUnder false bankClassify farmerData =
        accessUnder false employerClassify farmerData ∧
      accessUnder true bankClassify
          { farmerData with herdQuantity := 99 } =
        accessUnder true bankClassify farmerData :=
  ⟨by decide,
    classification_inert_without_operative_gate _ _ _, by decide⟩

/-- Asset-inertness restated against Stages 1970/1974
(rewire 7.2): the bank classification does not read herd
quantity, while on the same path the bank holds majority
control rights without title and the registry holds title
without effective control. Classification power, ownership
rights and effective control are three separate legs. -/
theorem classification_asset_inert_vs_ownership_control :
    bankClassify { farmerData with herdQuantity := 0 } =
        bankClassify farmerData ∧
      MajorityControl bankMachineryClaim ∧
      ¬ MajorityControl registryMachineryClaim ∧
      HasTitle canonicalControlArrangement registry ∧
      ¬ EffectiveControl canonicalControlArrangement registry ∧
      EffectiveControl canonicalControlArrangement bank :=
  ⟨classificationPower1980_PARTIAL.2.2.2.2,
    ownershipPower1970_canonical_check_PARTIAL.2.2.2.2.2.2.1,
    ownershipPower1970_canonical_check_PARTIAL.2.2.2.2.2.2.2,
    ownership_not_equivalent_effective_control1974_canonical_check_PARTIAL.1,
    ownership_not_equivalent_effective_control1974_canonical_check_PARTIAL.2.2.1,
    ownership_not_equivalent_effective_control1974_canonical_check_PARTIAL.2.2.2.1⟩

/-- Bridge witness (Test A): operative classification decides
access on the same path where title and effective control are
separated (1974 headline composed). -/
theorem material1976_classification_bridge_witness :
    accessUnder true bankClassify farmerData = false ∧
      accessUnder true employerClassify farmerData = true ∧
      HasTitle canonicalControlArrangement registry ∧
      EffectiveControl canonicalControlArrangement bank :=
  ⟨classificationPower1980_PARTIAL.1,
    classificationPower1980_PARTIAL.2.1,
    classification_asset_inert_vs_ownership_control.2.2.2.1,
    classification_asset_inert_vs_ownership_control.2.2.2.2.2⟩

/-- Bridge NEGATIVE (Test B, dropped hypothesis: operative
gate input). Same model: without operativeness the eligible
classification admits nobody, and title alone still does not
give the registry effective control. -/
theorem material1976_classification_bridge_NEGATIVE :
    accessUnder false employerClassify farmerData = false ∧
      ¬ EffectiveControl canonicalControlArrangement registry ∧
      MajorityControl bankMachineryClaim :=
  ⟨operative_gate_drop_NEGATIVE.2.1,
    classification_asset_inert_vs_ownership_control.2.2.2.2.1,
    classification_asset_inert_vs_ownership_control.2.1⟩

/-- Bridge hollow audit (Test D): access flips with the
classifier while herd quantity, title and control legs stand
unchanged; no leg is a supplied field of another. -/
theorem material1976_classification_bridge_hollow :
    accessUnder true bankClassify farmerData ≠
        accessUnder true employerClassify farmerData ∧
      bankClassify { farmerData with herdQuantity := 99 } =
        bankClassify farmerData ∧
      HasTitle canonicalControlArrangement registry :=
  ⟨access_not_supplied_hollow.1, bank_classification_asset_inert farmerData 99,
    classification_asset_inert_vs_ownership_control.2.2.2.1⟩

end EpistemicPower

#print axioms EpistemicPower.classification_asset_inert_vs_ownership_control
#print axioms EpistemicPower.material1976_classification_bridge_witness
#print axioms EpistemicPower.material1976_classification_bridge_NEGATIVE
#print axioms EpistemicPower.material1976_classification_bridge_hollow
#print axioms EpistemicPower.classificationPower1980_PARTIAL
#print axioms EpistemicPower.credit_recursion_exclusion_fixed_point
#print axioms EpistemicPower.witness_1980
#print axioms EpistemicPower.operative_gate_drop_NEGATIVE
#print axioms EpistemicPower.access_not_supplied_hollow
