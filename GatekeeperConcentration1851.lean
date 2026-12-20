/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Shehzad Ahmed
-/
import CommonStandardsInteroperability1850

/-!
# Gatekeeper concentration: Gamma and its distinct dimensions (Stage 1851)

Plan objective (Phase E): formalize concentration of critical
institutional capabilities. The preliminary measure is
`Gamma = (critical functions controlled by the largest authority) /
(total critical functions)`, here over the nine powers of Stage
1845: canonical Gamma is 3/9, concentrated Gamma is 1.

The plan requires distinguishing ownership, information,
authorization, amendment and effective-control concentration, and
the headline NEGATIVE shows why: under captured governance the
nominal Gamma is still 3/9 while effective Gamma is 1 -- one parent
effectively controls all nine powers through nominally separate
institutions. Preliminary Gamma alone certifies a captured system as
dispersed. Each dimension is therefore measured separately over the
same matrix: information powers (observation, recording,
verification), authorization, amendment, ownership (institutions
under one ultimate controller), and effective control.

Salvage (audited, 0 keep as-is): concentration-measure idea of the
superseded draft; its Herfindahl over supplied shares is not the
plan's Gamma ratio and is dropped, not identified with Gamma.
Earlier repo concentration results (share dynamics over supplied
weights) are a different ontology and are not imported.

Composition (exact): Stage 1845 `holderCount` / `canonicalMatrix` /
`concentratedMatrix`, Stage 1846 `EffectiveControls`, Stage 1839
`capturedGovernance`.

**Status: PARTIAL.** Gamma and dimension counts proved in-model over
the stipulated matrix; veto power, dependencies between functions
and real ownership data are not modelled. Counts 0/2/10 unchanged.

-/

namespace InstitutionalAccessControl

/-- Largest holding among a list of holders, by assignment count. -/
def largestCount (m : AuthorityMatrix) : List Institution → Nat
  | [] => 0
  | i :: rest => max (holderCount m i) (largestCount m rest)

/-- Preliminary gatekeeper concentration Gamma: critical functions
controlled by the largest authority over total critical functions
(assignments), as a rational. -/
def gamma (m : AuthorityMatrix) (holders : List Institution) : Rat :=
  (largestCount m holders : Rat) / (m.assignments.length : Rat)

/-- Count of a named set of powers held by one institution. -/
def controlsBool (m : AuthorityMatrix) (i : Institution)
    (p : Power) : Bool :=
  decide (Controls m i p)

def dimensionCount (m : AuthorityMatrix) (i : Institution)
    (powers : List Power) : Nat :=
  (powers.filter (controlsBool m i)).length

/-- Information powers: observation, recording, verification. -/
def informationPowers : List Power :=
  [Power.observation, Power.recording, Power.verification]

/-- Institutions under one ultimate controller, counted over a holder
list: the ownership-concentration numerator. -/
def controlledBy (gov : Governance) (c i : Institution) : Bool :=
  decide (gov.controller i = c)

def controlledCount (gov : Governance) (c : Institution)
    (holders : List Institution) : Nat :=
  (holders.filter (controlledBy gov c)).length

/-- Effective powers of one ultimate controller, counted over all
nine powers. -/
def assignmentEffective (gov : Governance) (c : Institution)
    (p : Power) (a : Institution × Power) : Bool :=
  decide (a.2 = p ∧ gov.controller a.1 = c)

def effectiveControlsBool (gov : Governance) (m : AuthorityMatrix)
    (c : Institution) (p : Power) : Bool :=
  m.assignments.any (assignmentEffective gov c p)

def effectiveCount (gov : Governance) (m : AuthorityMatrix)
    (c : Institution) : Nat :=
  (allPowers.filter (effectiveControlsBool gov m c)).length

/-- Canonical Gamma computed: largest holding three of nine. -/
theorem gamma_canonical :
    gamma canonicalMatrix canonicalHolders = 1 / 3 := by
  norm_num [gamma,
    show largestCount canonicalMatrix canonicalHolders = 3 from by decide,
    show canonicalMatrix.assignments.length = 9 from rfl]

/-- Concentrated Gamma computed: largest holding nine of nine. -/
theorem gamma_concentrated :
    gamma concentratedMatrix [registry] = 1 := by
  norm_num [gamma,
    show largestCount concentratedMatrix [registry] = 9 from by decide,
    show concentratedMatrix.assignments.length = 9 from rfl]

/-- Headline (PARTIAL as a stage, proved in-model): canonical Gamma
is 3/9 = 1/3, the concentrated matrix has Gamma 1, and the five
dimensions take distinct canonical values -- information is split
2/1 between registry and verifier with none at the bank,
authorization sits only at the bank, amendment only at the rule
authority, ownership under canonical governance is one institution
per controller, effective control matches nominal holding. -/
theorem canonical_concentration :
    gamma canonicalMatrix canonicalHolders = 1 / 3 ∧
      gamma concentratedMatrix [registry] = 1 ∧
      dimensionCount canonicalMatrix registry informationPowers = 2 ∧
      dimensionCount canonicalMatrix verifierInst informationPowers = 1 ∧
      dimensionCount canonicalMatrix bank informationPowers = 0 ∧
      dimensionCount canonicalMatrix bank [Power.authorization] = 1 ∧
      dimensionCount canonicalMatrix registry [Power.authorization] = 0 ∧
      dimensionCount canonicalMatrix ruleAuthority [Power.amendment] = 1 ∧
      dimensionCount canonicalMatrix bank [Power.amendment] = 0 ∧
      controlledCount canonicalGovernance registry canonicalHolders = 1 ∧
      effectiveCount canonicalGovernance canonicalMatrix registry = 3 := by
  refine ⟨gamma_canonical, gamma_concentrated, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide, by decide,
    by decide⟩

/-- Witness: no canonical holder reaches half the critical functions,
and Gamma is strictly below the concentrated value -- dispersion on
the common path is a counted fact, not an assumption. -/
theorem witness_1851 :
    gamma canonicalMatrix canonicalHolders < 1 / 2 ∧
      gamma canonicalMatrix canonicalHolders <
        gamma concentratedMatrix [registry] ∧
      largestCount canonicalMatrix canonicalHolders = 3 ∧
      canonicalMatrix.assignments.length = 9 := by
  refine ⟨by rw [gamma_canonical]; norm_num,
    by rw [gamma_canonical, gamma_concentrated]; norm_num,
    by decide, rfl⟩

/-- NEGATIVE (dropped hypothesis: distinct ultimate control).
Preliminary Gamma does not detect capture: under captured governance
nominal Gamma remains 1/3, yet the single parent owns all five
holders and effectively controls all nine powers, so effective
concentration is 1 while Gamma reports dispersion. Ownership and
effective-control concentration are distinct measures from Gamma,
exactly as the plan requires. -/
theorem gamma_misses_capture_NEGATIVE :
    gamma canonicalMatrix canonicalHolders = 1 / 3 ∧
      controlledCount capturedGovernance ⟨9⟩ canonicalHolders = 5 ∧
      effectiveCount capturedGovernance canonicalMatrix ⟨9⟩ = 9 ∧
      (effectiveCount capturedGovernance canonicalMatrix ⟨9⟩ : Rat) /
          (allPowers.length : Rat) = 1 ∧
      ¬ EffectivelySeparated capturedGovernance canonicalMatrix := by
  refine ⟨gamma_canonical, by decide, by decide, ?_,
    nominal_not_effective_NEGATIVE.2.1⟩
  norm_num [allPowers,
    show effectiveCount capturedGovernance canonicalMatrix ⟨9⟩ = 9
      from by decide]

end InstitutionalAccessControl

#print axioms InstitutionalAccessControl.gamma_canonical
#print axioms InstitutionalAccessControl.gamma_concentrated
#print axioms InstitutionalAccessControl.canonical_concentration
#print axioms InstitutionalAccessControl.witness_1851
#print axioms InstitutionalAccessControl.gamma_misses_capture_NEGATIVE
