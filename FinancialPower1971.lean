/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Shehzad Ahmed
-/
import OwnershipPower1970

/-!
# Financial power (Stage 1971, Wave II)

Plan: credit access, liquidity, risk-bearing, capital
allocation and financing conditions. The bank finances the
registry's machinery operation of Stages 1969-1970: it sets
a credit limit below its own wealth, provides liquidity up
to that limit, bears a stated share of loss, and takes the
machinery as collateral. Financing power is the gate, not
the wealth stock behind it.

Overlap audit (exact): Stage 1865 `bankResources` (wealth
10) and `convertWealthToInfra` composed; Stage 1867
`canonicalFinancingGateEconomics` / `accessRent` /
`witness_1867` composed -- the financing gate already
extracts rent on the common path, and this stage adds the
credit terms that gate operates. Stage 1970
`bankMachineryClaim` is the control-rights counterpart of
these terms over the same asset. ESC Stages 1953-1960 are
drafted, but their schema carries no credit limit, liquidity
or risk-share fields, so deriving these terms from it would
require new supplied outcome fields; that derivation stays
OPEN named (kill criterion met, no parameter-fitting) and
terms remain stipulated, not ESC contract states.

**Status: PARTIAL (conditional).** Terms are stipulated;
credit assessment, interest-free contract structure,
default and real capital allocation are OPEN. Counts
0/2/10 unchanged. Merged to main; not a tagged release.
-/

namespace MaterialPower

open InstitutionalAccessControl

/-- Financing terms: who finances whom, the credit limit,
liquidity actually provided, the financier's per-mille
share of loss, and the collateral asset. -/
structure FinancingTerms where
  financier : Institution
  borrower : Institution
  creditLimit : Nat
  liquidityProvided : Nat
  riskShare : Nat
  collateral : MaterialAsset
  deriving DecidableEq, Repr

/-- Approved financing for a stated need: the need is met
in full within the limit and refused beyond it. The gate
is the limit, not the financier's wealth. -/
def approvedFinancing (t : FinancingTerms) (need : Nat) :
    Nat :=
  if need ≤ t.creditLimit then need else 0

/-- Loss borne by the financier at its risk share, in model
units. Risk-bearing is a coordinate of the terms, separate
from the credit limit. -/
def financierLoss (t : FinancingTerms) (loss : Nat) : Nat :=
  t.riskShare * loss

/-- Canonical terms on the common path: the bank finances
the registry up to 5, provides 5 liquidity, bears the same
400 per mille as its Stage 1970 income share, against the
machinery as collateral. -/
def canonicalFinancingTerms : FinancingTerms :=
  ⟨bank, registry, 5, 5, 400, MaterialAsset.machinery⟩

/-- General theorem: approved financing never exceeds the
credit limit, whatever the need. -/
theorem approved_le_limit (t : FinancingTerms) (need : Nat) :
    approvedFinancing t need ≤ t.creditLimit := by
  unfold approvedFinancing
  split <;> omega

/-- General theorem: within the limit the need is met in
full; the gate binds only beyond it. -/
theorem approved_of_within_limit (t : FinancingTerms)
    (need : Nat) (h : need ≤ t.creditLimit) :
    approvedFinancing t need = need := by
  unfold approvedFinancing
  simp only [h, ↓reduceIte]

/-- Headline (PARTIAL as a stage, proved in-model): the
canonical limit 5 sits strictly below the bank's Stage 1865
wealth 10, liquidity provided equals the limit, the risk
share matches the bank's Stage 1970 claim, the collateral
is the Stage 1969 machinery, and the same financing gate
already extracts access rent 12 on the common path
(Stage 1867). Financial power is exercised through terms,
not read off the wealth stock. -/
theorem financialPower1971_canonical_check_PARTIAL :
    canonicalFinancingTerms.creditLimit < bankResources.wealth ∧
      canonicalFinancingTerms.liquidityProvided =
        canonicalFinancingTerms.creditLimit ∧
      canonicalFinancingTerms.riskShare =
        bankMachineryClaim.incomeShare ∧
      canonicalFinancingTerms.collateral =
        machineryCapacity.asset ∧
      accessRent canonicalFinancingGateEconomics = 12 ∧
      canonicalFinancingTerms.financier = bank ∧
      canonicalFinancingTerms.borrower = machineryOperator := by
  exact ⟨by decide, rfl, rfl, rfl, witness_1867.1, rfl, rfl⟩

/-- Witness (Test A): a need of 5 is approved in full, a
need of 6 is refused entirely, and on loss 10 the bank
bears 4000 model units at its risk share. -/
theorem witness_1971 :
    approvedFinancing canonicalFinancingTerms 5 = 5 ∧
      approvedFinancing canonicalFinancingTerms 6 = 0 ∧
      financierLoss canonicalFinancingTerms 10 = 4000 ∧
      approvedFinancing canonicalFinancingTerms 6 ≤
        canonicalFinancingTerms.creditLimit := by
  exact ⟨rfl, rfl, rfl,
    approved_le_limit canonicalFinancingTerms 6⟩

/-- NEGATIVE (Test B, dropped hypothesis: within-limit
need). The borrower owns the majority residual claim on the
machinery (Stage 1970) and still cannot obtain financing
beyond the limit: ownership of the productive asset does
not create credit access, and the bank's greater wealth
does not raise the gate. -/
theorem ownership_not_credit_access_NEGATIVE :
    500 < registryMachineryClaim.residualShare ∧
      approvedFinancing canonicalFinancingTerms 6 = 0 ∧
      6 ≤ bankResources.wealth ∧
      approvedFinancing
          { canonicalFinancingTerms with creditLimit := 6 } 6 =
        6 := by
  exact ⟨by decide, rfl, by decide, rfl⟩

/-- Hollow audit (Test D): wealth is not financing power.
Two financiers with the bank's wealth but different limits
approve differently, and the canonical approval flips when
only the limit field changes, so no headline conclusion is
the wealth field unfolded. -/
theorem wealth_not_financing_power_hollow :
    approvedFinancing canonicalFinancingTerms 6 = 0 ∧
      approvedFinancing
          { canonicalFinancingTerms with creditLimit := 10 } 6 =
        6 ∧
      bankResources.wealth = 10 ∧
      canonicalFinancingTerms.creditLimit ≠
        bankResources.wealth := by
  exact ⟨rfl, rfl, rfl, by decide⟩

/-- General headline (Stage 1971, hollow-headline fix): quantified
statement proved by applying the in-file general lemma. The closed
canonical conjunction is retained as `financialPower1971_canonical_check_PARTIAL`;
canonical values and composition legs stay there. PARTIAL: the
general statement is narrower than the canonical conjunction. -/
theorem financialPower1971_PARTIAL (t : FinancingTerms) (need : Nat) :
    approvedFinancing t need ≤ t.creditLimit ∧
      (need ≤ t.creditLimit → approvedFinancing t need = need) :=
  ⟨approved_le_limit t need, approved_of_within_limit t need⟩

#print axioms MaterialPower.financialPower1971_canonical_check_PARTIAL
#print axioms MaterialPower.financialPower1971_PARTIAL
#print axioms MaterialPower.ownership_not_credit_access_NEGATIVE
#print axioms MaterialPower.witness_1971

end MaterialPower
