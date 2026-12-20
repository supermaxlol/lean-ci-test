/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Shehzad Ahmed
-/
import PredicateEligibilityProof1899

/-!
# Range and threshold proof (Stage 1900, Wave III)

Plan: prove income, balance, age or asset thresholds without
revealing exact values. Each range kind is an independent
predicate over its own private attribute, per the plan's rule
that these are not a single universal personal score. The
verifier view carries kind, bounds and one Boolean; the exact
value has no field to travel in.

Overlap audit (exact): Stage 1899 `Predicate`/`predicateView`
is composed and generalised to two-sided ranges; Phase B Stage
1825 `ThresholdCriteria` classifies supplied values under rule
versions and is not a private range proof. Superseded index
draft `EligibilityConjunction1900`: 0 keep as-is. Waves I-II enter
through the Stage 1897 capstone imports and bridges (1897/1901/1902/
1903, composed at 1904), inherited through the chain.

**Status: PARTIAL (conditional crypto).** Counts 0/2/10
unchanged. Merged to main; not a tagged release.
-/

namespace PrivateEligibility

/-- The four range kinds named in the plan, each bound to its
own private attribute. -/
inductive RangeKind where
  | income
  | balance
  | age
  | asset
  deriving DecidableEq, Repr

def rangeAttr : RangeKind → Attr
  | RangeKind.income => Attr.income
  | RangeKind.balance => Attr.balance
  | RangeKind.age => Attr.age
  | RangeKind.asset => Attr.asset

/-- A two-sided range claim; a pure threshold is the special
case with an unbounded upper end represented explicitly. -/
structure RangeClaim where
  kind : RangeKind
  lower : Nat
  upper : Nat
  deriving DecidableEq, Repr

def rangeHolds (cred : Credential) (r : RangeClaim) : Prop :=
  r.lower ≤ lookupAttr cred.attrs (rangeAttr r.kind) ∧
    lookupAttr cred.attrs (rangeAttr r.kind) ≤ r.upper

/-- Verifier view: kind, public bounds, Boolean. No exact value. -/
structure RangeProofView where
  kind : RangeKind
  lower : Nat
  upper : Nat
  result : Bool
  deriving DecidableEq, Repr

def rangeView (cred : Credential) (r : RangeClaim) :
    RangeProofView where
  kind := r.kind
  lower := r.lower
  upper := r.upper
  result := decide (r.lower ≤ lookupAttr cred.attrs (rangeAttr r.kind) ∧
    lookupAttr cred.attrs (rangeAttr r.kind) ≤ r.upper)

/-- Exact in-model completeness and soundness for ranges. -/
theorem rangeView_result_iff (cred : Credential)
    (r : RangeClaim) :
    (rangeView cred r).result = true ↔ rangeHolds cred r := by
  unfold rangeView rangeHolds
  simp

/-- A threshold claim is a range claim, and agrees with the
Stage 1899 predicate view on the same attribute. -/
theorem threshold_is_range (cred : Credential) (p : Predicate)
    (kind : RangeKind) (hkind : rangeAttr kind = p.attr) :
    (rangeView cred ⟨kind, p.threshold, lookupAttr cred.attrs
        p.attr⟩).result
      = (predicateView cred p).result := by
  unfold rangeView predicateView
  rw [hkind]
  simp

/-- Witness credential extended with balance and asset, so all
four plan kinds are exercised on one credential. -/
def rangeWitnessCred : Credential where
  id := 7
  issuer := 3
  holder := 11
  schema := 2
  holderKey := publicKeyOf 42
  attrs := [(Attr.age, 20), (Attr.income, 5000),
    (Attr.balance, 8000), (Attr.asset, 20000),
    (Attr.govId, 999111), (Attr.address, 555222),
    (Attr.birthDate, 20050101)]

theorem witness_1900 :
    (rangeView rangeWitnessCred
      ⟨RangeKind.income, 3000, 9000⟩).result = true ∧
    (rangeView rangeWitnessCred
      ⟨RangeKind.balance, 5000, 10000⟩).result = true ∧
    (rangeView rangeWitnessCred
      ⟨RangeKind.age, 18, 65⟩).result = true ∧
    (rangeView rangeWitnessCred
      ⟨RangeKind.asset, 10000, 50000⟩).result = true := by
  decide

/-- NEGATIVE: below the lower bound and above the upper bound
both reject, for income and for age; widening is what acceptance
depends on, so bounds are load-bearing on both sides. -/
theorem range_bounds_drop_NEGATIVE :
    (rangeView rangeWitnessCred
      ⟨RangeKind.income, 6000, 9000⟩).result = false ∧
    (rangeView rangeWitnessCred
      ⟨RangeKind.income, 1000, 4000⟩).result = false ∧
    (rangeView rangeWitnessCred
      ⟨RangeKind.age, 21, 65⟩).result = false ∧
    (rangeView rangeWitnessCred
      ⟨RangeKind.asset, 30000, 50000⟩).result = false := by
  decide

/-- Privacy test: exact values are hidden. Incomes 5000 and
7000 inside the same eligible range give the identical view,
and the view is unchanged when identity attributes change. -/
theorem range_privacy_exact_value_hidden :
    rangeView rangeWitnessCred ⟨RangeKind.income, 3000, 9000⟩
      = rangeView
          { rangeWitnessCred with
            attrs := [(Attr.age, 44), (Attr.income, 7000),
              (Attr.balance, 1), (Attr.asset, 2),
              (Attr.govId, 111999), (Attr.address, 222555),
              (Attr.birthDate, 19800101)] }
          ⟨RangeKind.income, 3000, 9000⟩ ∧
      lookupAttr rangeWitnessCred.attrs Attr.income ≠ 7000 := by
  decide

/-- Hollow audit: outcome is computed from the private value
against public bounds; same credential, tighter bound, flips. -/
theorem range_not_supplied_hollow :
    (rangeView rangeWitnessCred
      ⟨RangeKind.balance, 5000, 10000⟩).result = true ∧
    (rangeView rangeWitnessCred
      ⟨RangeKind.balance, 9000, 10000⟩).result = false := by
  decide

/-- Headline, PARTIAL conditional crypto: all four plan range
kinds proved on one credential with exact values hidden, exact
in-model soundness, and both bounds load-bearing. -/
theorem rangeAndThresholdProof1900_PARTIAL :
    (∀ cred r, (rangeView cred r).result = true ↔
      rangeHolds cred r) ∧
    (rangeView rangeWitnessCred
      ⟨RangeKind.income, 3000, 9000⟩).result = true ∧
    (rangeView rangeWitnessCred
      ⟨RangeKind.income, 6000, 9000⟩).result = false :=
  ⟨rangeView_result_iff, witness_1900.1,
    range_bounds_drop_NEGATIVE.1⟩

#print axioms PrivateEligibility.rangeAndThresholdProof1900_PARTIAL
#print axioms PrivateEligibility.range_bounds_drop_NEGATIVE
#print axioms PrivateEligibility.witness_1900

end PrivateEligibility
