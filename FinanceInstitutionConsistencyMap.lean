/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import ESCBookBudgetDynamics
import ContractGovernanceCorrespondence

/-!
# Finance and institution consistency map (Stage 1623)

Author: Shehzad Ahmed

Roadmap Joint Endogenous Equilibrium 1617--1666, Milestone 41,
Stage 1623: `FinanceInstitutionConsistencyMap`. Separate draft in
`drafts-1617-1666/`; not integrated into the formal library, not
published, and no neighbouring draft stage is claimed. Drafts
1567/1574/1586 are cited by name and question only; no scalar margin
from them is composed here.

**Classification: COMPOSE.** The genuinely new join is stock-flow,
solvency, recognition, enforcement and governance consistency
evaluated at one tuple: the same dated stocks, recognition fraction
path, clearing-quantity path and date that Stage 1622's market
residuals are evaluated at, together with the fixed governance rule
under agreement. The headline proof actually uses the published ESC
book theorems -- Stage 1252
`ESCBookBudgetDynamics.budget_lines_derived` and
`ESCBookBudgetDynamics.solvency_preserved` -- and Stage 1241
`ContractGovernanceCorrespondence.fixed_rule_esc_determinate`. No ESC
settlement, budget, book or governance object is redefined; the
residual vector below is a projection of differences of the existing
derived budget lines.

**What the headline proves.** The finance residual vector (receipts,
wages, retained cash and net flow, each measured against the clearing
bill Stage 1252 derives it from) is zero; the successor stocks keep
reserve a non-negative earmarking inside cash, cash and escrow
non-negative, and successor cash independent of escrow held, so
escrow is never double-counted as reserve; and at the fixed rule
under agreement the constitution's audit budget is exactly the
Stage 1220 deterrence threshold, attestation error at the
constitution's quorum is the regime's joint error and sits at or
above the common-mode floor, the vote-cap condition at the
constitution's cap is `CapHolds` at the agreed cap, and admissible
contracts trigger obligations only between subscribers at the
contract amount. Recognition enters in its exact haircut form:
receipts are `psi * p * C + falseSettled`, not sales at par. The
NEGATIVE proves that distinction is real: at `psi < 1` with positive
sales and no false leg, receipts fall short of sales by a nonzero
recognition residual, so finance consistency cannot be stated at par
receipts without perfect gates.

**Supplied-vs-derived table.**

| Object | Status in this stage |
| --- | --- |
| Initial dated stocks `s0`, recognition path `psi`, clearing-quantity path `q`, date `t` | Supplied interface, exactly as Stage 1252 takes them; generating `q` from clearing is Stages 1248--1251/1255, generating `psi` from gates is Stage 1252's `recognitionFraction` with constitution wiring at Stage 1253 |
| Reserve-first earmarking bound, draw bound, free-cash cap, escrow coverage, opening solvency | Supplied policy hypotheses, named exactly as `solvency_preserved` requires them; no distribution policy is derived here |
| Audit market `m`, attestation regime `reg`, agreed cap, rule `r`, agreement `ruleAgreement` | Supplied, as in Stage 1241; the rule menu and endogenous amendment are not modelled |
| Budget lines, retained residual, net flow | Derived: Stage 1252 `budgetOf`/`budgetLinesOf` lines, read off through `budget_lines_derived` |
| Successor solvency and escrow independence | Derived: `solvency_preserved` at the same stocks and quantities |
| Audit-budget, attestation, cap and admissible-contract determinacy | Derived: `fixed_rule_esc_determinate` under agreement |
| Recognition residual at par receipts | Derived nonzero in the NEGATIVE; the false-settled leg is priced in the receipts line, not eliminated |
| Enforcement beyond admissible-contract obligations; dispute outcomes; event truth | Not derived: supplied/recorded in the base objects, metering truth remains open in the base |

**Status: PARTIAL.** The consistency join is complete as stated at a
supplied clearing-quantity path and a fixed rule under agreement.
The full roadmap content -- these residuals vanishing inside the
common fixed point with derived saving, issuance, prices and
endogenous governance, institutional maintenance financed inside the
household and firm budgets, and no double counting across the whole
claim stock -- is not proved here and is not claimed. Supplier
participation (dropped Stage 1642's residual) is not folded in here;
it remains for the firm/issuance block. Stage 1028's supplied
`s`, `kappa_i`, `m_i` are untouched by this file.

**Not claimed.** Endogenous amendment or governance choice (Stage
1241's discrete-rule boundary stands: no convexification of rule
space); solvency for arbitrary distributions outside the named
policy hypotheses; receipts at par under imperfect recognition;
truth of settled events. The witness numbers are stated numbers, not
measurements.
-/

namespace FinanceInstitutionConsistencyMap

open Finset

variable {ι K J : Type*} [Fintype ι] [DecidableEq K]

/-- The finance residual vector at one date: derived budget receipts,
wages, retained cash and net flow, each less the clearing bill or
split Stage 1252 derives it from. A projection of differences of the
existing ESC book objects, not a new accounting system and not a
margin beside them. -/
def financeResidualVector (s0 : ESCBookBudgetDynamics.DatedStocks J)
    (psi : ℕ → ℝ)
    (q : ℕ → ESCBookBudgetDynamics.ClearingQuantities J) (t : ℕ) :
    ℝ × ℝ × ℝ × ℝ :=
  ((ESCBookBudgetDynamics.budgetOf s0 psi q).receipts t
      - (psi t * (q t).p * (q t).C + (q t).falseSettled),
    (ESCBookBudgetDynamics.budgetOf s0 psi q).wages t
      - (q t).wage * (q t).labour,
    FirmComputeInvestmentFunding.retainedOf
        (ESCBookBudgetDynamics.budgetOf s0 psi q) t
      - ESCBookBudgetDynamics.retainedOfLines
          (ESCBookBudgetDynamics.budgetLinesOf (psi t) (q t)),
    ESCBookBudgetDynamics.netOf
        (ESCBookBudgetDynamics.budgetLinesOf (psi t) (q t))
      - (ESCBookBudgetDynamics.retainedOfLines
            (ESCBookBudgetDynamics.budgetLinesOf (psi t) (q t))
          + (q t).financeIn - (q t).capex))

/-- The finance residual vector is zero at every date, by Stage 1252
`budget_lines_derived`: every derived line is its clearing bill, in
exact recognition-haircut form for receipts. -/
theorem financeResidualVector_eq_zero
    (s0 : ESCBookBudgetDynamics.DatedStocks J) (psi : ℕ → ℝ)
    (q : ℕ → ESCBookBudgetDynamics.ClearingQuantities J) (t : ℕ) :
    financeResidualVector s0 psi q t = (0, 0, 0, 0) := by
  obtain ⟨hreceipts, hwages, -, -, -, -, hretained, hnet⟩ :=
    ESCBookBudgetDynamics.budget_lines_derived s0 psi q t
  simp [financeResidualVector, hreceipts, hwages, hretained, hnet]

/-- NEGATIVE: recognition consistency is not par receipts. At
recognition fraction below one, positive sales and no false-settled
leg, derived receipts fall short of sales and the par-receipts
residual is nonzero, by Stage 1252 `receipts_from_clearing`. A
finance-consistency map that imposed receipts equal to sales would
be false at every imperfect gate. -/
theorem recognition_residual_nonzero_NEGATIVE (psi : ℝ)
    (q : ESCBookBudgetDynamics.ClearingQuantities J)
    (s : ESCBookBudgetDynamics.DatedStocks J)
    (hpsi : psi < 1) (hsales : 0 < q.p * q.C)
    (hfalse : q.falseSettled = 0) :
    (ESCBookBudgetDynamics.budgetLinesOf psi q).receipts
        - q.p * q.C ≠ 0 ∧
      (ESCBookBudgetDynamics.budgetLinesOf psi q).receipts
        < q.p * q.C := by
  have hshort := (ESCBookBudgetDynamics.receipts_from_clearing
    psi q s).2.2.2 hpsi hsales hfalse
  exact ⟨sub_ne_zero.mpr (ne_of_lt hshort.1), hshort.1⟩

/-- **Headline composition.** Stock-flow, solvency, recognition,
enforcement and governance residuals at one tuple: the finance
residual vector vanishes at the dated stocks, recognition path,
clearing quantities and date; successor solvency holds there under
the named reserve-first policy, with escrow never counted in cash;
and at the fixed rule under agreement the audit budget, attestation
error, vote cap and admissible-contract obligations are determinate
in the Stage 1241 sense. The proof composes
`ESCBookBudgetDynamics.budget_lines_derived` (through
`financeResidualVector_eq_zero`),
`ESCBookBudgetDynamics.solvency_preserved` and
`ContractGovernanceCorrespondence.fixed_rule_esc_determinate`. -/
theorem finance_institution_consistency_map
    (s0 : ESCBookBudgetDynamics.DatedStocks J) (psi : ℕ → ℝ)
    (q : ℕ → ESCBookBudgetDynamics.ClearingQuantities J) (t : ℕ)
    (hres0 : 0 ≤ (ESCBookBudgetDynamics.stocksPath s0 psi q t).reserve)
    (hresle : (ESCBookBudgetDynamics.stocksPath s0 psi q t).reserve
      ≤ (ESCBookBudgetDynamics.stocksPath s0 psi q t).cash)
    (hearmark : (q t).reserveIn - (q t).reserveDraw
      ≤ ESCBookBudgetDynamics.netOf
          (ESCBookBudgetDynamics.budgetLinesOf (psi t) (q t)))
    (hdraw : (q t).reserveDraw
      ≤ (ESCBookBudgetDynamics.stocksPath s0 psi q t).reserve
        + (q t).reserveIn)
    (hcap : -((ESCBookBudgetDynamics.stocksPath s0 psi q t).cash
        - (ESCBookBudgetDynamics.stocksPath s0 psi q t).reserve)
      ≤ ESCBookBudgetDynamics.netOf
          (ESCBookBudgetDynamics.budgetLinesOf (psi t) (q t)))
    (hesc0 : 0 ≤ (ESCBookBudgetDynamics.stocksPath s0 psi q t).escrow)
    (hescout : (q t).escrowOut
      ≤ (ESCBookBudgetDynamics.stocksPath s0 psi q t).escrow
        + (q t).escrowIn)
    (m : ComputeAuditBudgetEquilibrium.AuditMarket ι)
    (reg : ComputeCommonModeAttestationEquilibrium.AttestationRegime ι)
    (capPar : ℝ)
    (r : ContractGovernanceCorrespondence.RuleSpace ι)
    (hagree : ContractGovernanceCorrespondence.ruleAgreement
      r.1 m reg capPar)
    (hF : 0 < m.penalty) (hg : ∀ i, 0 ≤ m.gain i)
    (hc : 0 ≤ m.unitCost)
    (hc1 : reg.commonMode ≤ 1) (he0 : 0 ≤ reg.indepErr)
    (he1 : reg.indepErr < 1) :
    financeResidualVector s0 psi q t = (0, 0, 0, 0) ∧
    (0 ≤ (ESCBookBudgetDynamics.stepStocks (psi t) (q t)
        (ESCBookBudgetDynamics.stocksPath s0 psi q t)).reserve ∧
      (ESCBookBudgetDynamics.stepStocks (psi t) (q t)
          (ESCBookBudgetDynamics.stocksPath s0 psi q t)).reserve
        ≤ (ESCBookBudgetDynamics.stepStocks (psi t) (q t)
            (ESCBookBudgetDynamics.stocksPath s0 psi q t)).cash ∧
      0 ≤ (ESCBookBudgetDynamics.stepStocks (psi t) (q t)
        (ESCBookBudgetDynamics.stocksPath s0 psi q t)).cash ∧
      0 ≤ (ESCBookBudgetDynamics.stepStocks (psi t) (q t)
        (ESCBookBudgetDynamics.stocksPath s0 psi q t)).escrow ∧
      (ESCBookBudgetDynamics.stepStocks (psi t) (q t)
          { ESCBookBudgetDynamics.stocksPath s0 psi q t with
            escrow := 0 }).cash
        = (ESCBookBudgetDynamics.stepStocks (psi t) (q t)
            (ESCBookBudgetDynamics.stocksPath s0 psi q t)).cash) ∧
    (ComputeAuditBudgetEquilibrium.auditSpend m
        (ComputeAuditBudgetEquilibrium.requiredAudit m)
        ≤ r.1.auditBudget ↔
      m.unitCost * (∑ i, m.gain i) / m.penalty
        ≤ r.1.auditBudget) ∧
    (reg.commonMode ≤
        ComputeCommonModeAttestationEquilibrium.jointError reg
          r.1.attestK ∧
      ComputeCommonModeAttestationEquilibrium.jointError reg
          r.1.attestK
        = ComputeCommonModeAttestationEquilibrium.jointError reg
            reg.k) ∧
    (∀ w : ι → ℝ,
      DynamicOwnershipVoteCaps.CapHolds r.1.voteCap r.1.quota w ↔
        DynamicOwnershipVoteCaps.CapHolds capPar r.1.quota w) ∧
    (∀ (cs : List (EscPrimitives.Contract ι K)),
      cs ∈ ContractGovernanceCorrespondence.admissibleContracts r →
      ∀ c ∈ cs,
        ∀ (h : List (EscPrimitives.Event K)) (R : Finset ℕ),
          ∀ o ∈ EscPrimitives.triggered c h R,
            o.payer ∈ r.2.subscribers ∧
              o.payee ∈ r.2.subscribers ∧ o.amount = c.amount) := by
  have hsolv := ESCBookBudgetDynamics.solvency_preserved
    (psi t) (q t) (ESCBookBudgetDynamics.stocksPath s0 psi q t)
    hres0 hresle hearmark hdraw hcap hesc0 hescout
  exact ⟨financeResidualVector_eq_zero s0 psi q t, hsolv,
    (ContractGovernanceCorrespondence.fixed_rule_esc_determinate.{_, _, 0} (K := K)
      m reg capPar r hagree hF hg hc hc1 he0 he1).1,
    (ContractGovernanceCorrespondence.fixed_rule_esc_determinate.{_, _, 0} (K := K)
      m reg capPar r hagree hF hg hc hc1 he0 he1).2.1,
    (ContractGovernanceCorrespondence.fixed_rule_esc_determinate.{_, _, 0} (K := K)
      m reg capPar r hagree hF hg hc hc1 he0 he1).2.2.1,
    (show (∀ (cs : List (EscPrimitives.Contract ι K)),
        cs ∈ ContractGovernanceCorrespondence.admissibleContracts r →
        ∀ c ∈ cs,
          ∀ (h : List (EscPrimitives.Event K)) (R : Finset ℕ),
            ∀ o ∈ EscPrimitives.triggered c h R,
              o.payer ∈ r.2.subscribers ∧
                o.payee ∈ r.2.subscribers ∧ o.amount = c.amount) from
      (ContractGovernanceCorrespondence.fixed_rule_esc_determinate.{_, _, 0} (K := K)
        m reg capPar r hagree hF hg hc hc1 he0 he1).2.2.2.1)⟩

/-- Concrete clearing quantities for the witness: every bill zero. -/
def witnessQuantities :
    ESCBookBudgetDynamics.ClearingQuantities (Fin 1) :=
  ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    fun _ => 0, [], DisputeFinality.init⟩

/-- Concrete dated stocks for the witness: cash 10, reserve 2 inside
cash, escrow 3 held outside cash. -/
def witnessStocks : ESCBookBudgetDynamics.DatedStocks (Fin 1) :=
  ⟨10, 2, 0, 3, fun _ => 0, [], DisputeFinality.init⟩

/-- Non-vacuity witness: at the concrete stocks and zero quantities
with full recognition, the finance residual vector vanishes and the
successor stocks are solvent in the Stage 1252 sense, reserve inside
cash and escrow outside it. The headline's ESC hypotheses are
inhabited at stated numbers. -/
theorem witness_concrete :
    financeResidualVector witnessStocks (fun _ => 1)
        (fun _ => witnessQuantities) 0 = (0, 0, 0, 0) ∧
      0 ≤ (ESCBookBudgetDynamics.stepStocks 1 witnessQuantities
        witnessStocks).reserve ∧
      (ESCBookBudgetDynamics.stepStocks 1 witnessQuantities
          witnessStocks).reserve
        ≤ (ESCBookBudgetDynamics.stepStocks 1 witnessQuantities
            witnessStocks).cash ∧
      0 ≤ (ESCBookBudgetDynamics.stepStocks 1 witnessQuantities
        witnessStocks).cash ∧
      0 ≤ (ESCBookBudgetDynamics.stepStocks 1 witnessQuantities
        witnessStocks).escrow := by
  have hsolv := ESCBookBudgetDynamics.solvency_preserved (J := Fin 1)
    1 witnessQuantities witnessStocks
    (by norm_num [witnessStocks]) (by norm_num [witnessStocks])
    (by norm_num [ESCBookBudgetDynamics.netOf,
      ESCBookBudgetDynamics.budgetLinesOf, witnessQuantities])
    (by norm_num [witnessStocks, witnessQuantities])
    (by norm_num [ESCBookBudgetDynamics.netOf,
      ESCBookBudgetDynamics.budgetLinesOf, witnessStocks,
      witnessQuantities])
    (by norm_num [witnessStocks])
    (by norm_num [witnessStocks, witnessQuantities])
  exact ⟨financeResidualVector_eq_zero (J := Fin 1) witnessStocks (fun _ => 1)
    (fun _ => witnessQuantities) 0,
    hsolv.1, hsolv.2.1, hsolv.2.2.1, hsolv.2.2.2.1⟩

end FinanceInstitutionConsistencyMap

#print axioms FinanceInstitutionConsistencyMap.financeResidualVector
#print axioms
  FinanceInstitutionConsistencyMap.financeResidualVector_eq_zero
#print axioms
  FinanceInstitutionConsistencyMap.recognition_residual_nonzero_NEGATIVE
#print axioms
  FinanceInstitutionConsistencyMap.finance_institution_consistency_map
#print axioms FinanceInstitutionConsistencyMap.witnessQuantities
#print axioms FinanceInstitutionConsistencyMap.witnessStocks
#print axioms FinanceInstitutionConsistencyMap.witness_concrete
