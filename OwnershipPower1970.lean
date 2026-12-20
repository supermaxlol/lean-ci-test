/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Shehzad Ahmed
-/
import ProductivePower1969

/-!
# Ownership power (Stage 1970, Wave II)

Plan: ownership claims, residual rights, control rights and
income entitlements. The three rights are separate
coordinates of one claim over the same machinery as Stage
1969: a holder can carry the majority of residual and income
rights while carrying a minority of control rights. That
separation is what Stage 1974 turns into the key theorem
that ownership is not equivalent to effective control.

Overlap audit (exact): Stage 1969 `machineryCapacity` /
`MaterialAsset.machinery` / `machineryOperator` composed;
Stage 1865 `canonicalResources` holders reused by identity.
Earlier ownership-share ontologies (share-times-value wealth
over supplied shares) are a different ontology and are not
imported or identified; per-mille rights shares here are a
rights bundle, not a wealth coordinate. ESC Stages
1953-1960 are drafted, but their schema (holdings, shares,
capacity, contract compliance) carries no residual, income
and control rights coordinates, so deriving these claims
from it would require new supplied outcome fields; that
derivation stays OPEN named (kill criterion met, no
parameter-fitting), claims remain stipulated terms, not
ESC-recognised statuses, and the stage is PARTIAL for it.

**Status: PARTIAL (conditional).** Rights shares are
stipulated; how claims are issued, transferred, recognised
or enforced is OPEN. Counts 0/2/10 unchanged. Merged to main; not a tagged release.
-/

namespace MaterialPower

open InstitutionalAccessControl

/-- An ownership claim: residual, income and control rights
as separate per-mille shares over one asset. Collapsing
them into one ownership share is exactly what this stage
refuses. -/
structure OwnershipClaim where
  holder : Institution
  asset : MaterialAsset
  residualShare : Nat
  incomeShare : Nat
  controlShare : Nat
  deriving DecidableEq, Repr

/-- Income entitlement: income share applied to surplus, in
model units. Only the income coordinate enters. -/
def incomeEntitlement (c : OwnershipClaim) (surplus : Nat) :
    Nat :=
  c.incomeShare * surplus

/-- Majority control: strictly more than half the control
rights. Only the control coordinate enters. -/
def MajorityControl (c : OwnershipClaim) : Prop :=
  500 < c.controlShare

instance (c : OwnershipClaim) : Decidable (MajorityControl c) := by
  unfold MajorityControl
  infer_instance

/-- Canonical claim of the registry over the machinery:
majority residual and income rights, minority control
rights. The control majority sits with the financing bank
below, through contract. -/
def registryMachineryClaim : OwnershipClaim :=
  ⟨registry, MaterialAsset.machinery, 600, 600, 400⟩

/-- Canonical claim of the bank over the same machinery:
minority residual and income rights, majority control
rights acquired through the financing contract of Stage
1971. -/
def bankMachineryClaim : OwnershipClaim :=
  ⟨bank, MaterialAsset.machinery, 400, 400, 600⟩

/-- General theorem: income entitlement depends only on the
income coordinate; two claims differing only in residual
and control shares pay the same income on the same surplus. -/
theorem income_depends_only_on_income_share
    (c d : OwnershipClaim) (surplus : Nat)
    (h : c.incomeShare = d.incomeShare) :
    incomeEntitlement c surplus =
      incomeEntitlement d surplus := by
  unfold incomeEntitlement
  rw [h]

/-- Headline (PARTIAL as a stage, proved in-model): the two
canonical claims over the Stage 1969 machinery exhaust each
rights coordinate separately (residual, income and control
each sum to 1000 per mille), while the registry holds the
residual and income majorities and the bank holds the
control majority. Ownership rights are conserved per
coordinate and distributed differently per coordinate. -/
theorem ownershipPower1970_canonical_check_PARTIAL :
    registryMachineryClaim.asset = machineryCapacity.asset ∧
      registryMachineryClaim.residualShare +
          bankMachineryClaim.residualShare = 1000 ∧
      registryMachineryClaim.incomeShare +
          bankMachineryClaim.incomeShare = 1000 ∧
      registryMachineryClaim.controlShare +
          bankMachineryClaim.controlShare = 1000 ∧
      500 < registryMachineryClaim.residualShare ∧
      500 < registryMachineryClaim.incomeShare ∧
      MajorityControl bankMachineryClaim ∧
      ¬ MajorityControl registryMachineryClaim := by
  refine ⟨rfl, rfl, rfl, rfl, by decide, by decide,
    by decide, ?_⟩
  intro h
  unfold MajorityControl at h
  exact absurd h (by decide)

/-- Witness (Test A): on surplus 10 the registry's income
entitlement is 6000 model units and the bank's is 4000,
exhausting the surplus at per-mille scale, while control
majority remains with the bank. -/
theorem witness_1970 :
    incomeEntitlement registryMachineryClaim 10 = 6000 ∧
      incomeEntitlement bankMachineryClaim 10 = 4000 ∧
      incomeEntitlement registryMachineryClaim 10 +
          incomeEntitlement bankMachineryClaim 10 = 1000 * 10 ∧
      MajorityControl bankMachineryClaim := by
  exact ⟨rfl, rfl, rfl, by decide⟩

/-- NEGATIVE (Test B, dropped hypothesis: control rights).
A claim carrying the registry's full residual and income
shares but no control rights pays the same income and
controls nothing: income entitlement does not imply control,
and residual majority does not repair the absence. -/
theorem income_without_control_NEGATIVE :
    incomeEntitlement
        { registryMachineryClaim with controlShare := 0 } 10 =
      incomeEntitlement registryMachineryClaim 10 ∧
      ¬ MajorityControl
        { registryMachineryClaim with controlShare := 0 } ∧
      500 < ({ registryMachineryClaim with
        controlShare := 0 } : OwnershipClaim).residualShare := by
  refine ⟨income_depends_only_on_income_share _ _ 10 rfl,
    ?_, by decide⟩
  intro h
  unfold MajorityControl at h
  exact absurd h (by decide)

/-- Hollow audit (Test D): the residual share is not the
control verdict. The registry claim has the larger residual
share and no control majority; the bank claim has the
smaller residual share and the control majority, so no
headline conclusion is one field unfolded. -/
theorem residual_not_control_hollow :
    bankMachineryClaim.residualShare <
        registryMachineryClaim.residualShare ∧
      MajorityControl bankMachineryClaim ∧
      ¬ MajorityControl registryMachineryClaim ∧
      registryMachineryClaim.holder = machineryOperator := by
  refine ⟨by decide, by decide,
    ownershipPower1970_canonical_check_PARTIAL.2.2.2.2.2.2.2, rfl⟩

/-- General headline (Stage 1970, hollow-headline fix): quantified
statement proved by applying the in-file general lemma. The closed
canonical conjunction is retained as `ownershipPower1970_canonical_check_PARTIAL`;
canonical values and composition legs stay there. PARTIAL: the
general statement is narrower than the canonical conjunction. -/
theorem ownershipPower1970_PARTIAL (c d : OwnershipClaim) (surplus : Nat)
    (h : c.incomeShare = d.incomeShare) :
    incomeEntitlement c surplus = incomeEntitlement d surplus :=
  income_depends_only_on_income_share c d surplus h

#print axioms MaterialPower.ownershipPower1970_canonical_check_PARTIAL
#print axioms MaterialPower.ownershipPower1970_PARTIAL
#print axioms MaterialPower.income_without_control_NEGATIVE
#print axioms MaterialPower.witness_1970

end MaterialPower
