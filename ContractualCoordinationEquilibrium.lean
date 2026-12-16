/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import ContractGovernanceCorrespondence

/-!
# Contractual coordination equilibrium (Stage 1561)

TEER roadmap 1517--1616, Milestone 35 (1557--1566), endogenous economic coordination, Stage 1561: `ContractualCoordinationEquilibrium`.
Separate draft in `workspace/drafts-1517-1616/`; not integrated into the
formal library, and neighbouring draft stages are prose-cited only, not
imported. Roadmap requirement: Characterise coordination through contracts, contingent claims and negotiated arrangements.

Overlap: landed `ContractFormation`, `ContractGovernanceCorrespondence` and `RiskSharingContracts` already treat contract formation and sharing; this file is a bridge/interface layer joining surplus-split participation to the landed formation example.

**Results.**

* `firstGain`
* `secondGain`
* `gains_exhaust_surplus`
* `both_gains_nonneg`
* `one_sided_split_NEGATIVE`
* `headline` (proof uses `ContractGovernanceCorrespondence.fixed_rule_esc_determinate`)
* `witness_concrete`

The NEGATIVE and the concrete witness are among the results above.

**Supplied:** the coordination surplus, the split share, and the contract in the headline.
**Derived:** each party's gain, that gains exhaust the surplus, participation bounds, and the NEGATIVE.

**Built on.** `ContractGovernanceCorrespondence.fixed_rule_esc_determinate`, used directly in the `headline` proof; the scalar quantity is linked to the existing quantity by hypothesis, not conjoined as a separate leg.

**Status: PARTIAL.** The stated layer above is complete as stated. Not
yet joined: the full canonical TEER state and transition, derivation of
the supplied quantities from earlier TEER stages, empirical measurement,
and integration with neighbouring stages.

**Not claimed.** No claim that the split is bargained fairly, that contracts are complete, or that consent is uncoerced. Witness numbers are stated numbers, not measurements.
-/

namespace ContractualCoordinationEquilibrium

noncomputable section

def firstGain (surplus share : ℝ) : ℝ := share * surplus

def secondGain (surplus share : ℝ) : ℝ := (1 - share) * surplus

theorem gains_exhaust_surplus (surplus share : ℝ) :
    firstGain surplus share + secondGain surplus share = surplus := by
  unfold firstGain secondGain; ring

theorem both_gains_nonneg (surplus share : ℝ)
    (hs : 0 ≤ surplus) (h0 : 0 ≤ share) (h1 : share ≤ 1) :
    0 ≤ firstGain surplus share ∧ 0 ≤ secondGain surplus share := by
  unfold firstGain secondGain
  constructor
  · exact mul_nonneg h0 hs
  · exact mul_nonneg (by linarith) hs

/-- NEGATIVE: a share above one makes the second party's gain negative;
the split still exhausts the surplus but participation fails. -/
theorem one_sided_split_NEGATIVE :
    firstGain 100 2 = 200 ∧ secondGain 100 2 = -100 ∧
    secondGain 100 2 < 0 := by
  unfold firstGain secondGain; norm_num

theorem headline {ι K : Type*} [Fintype ι] [DecidableEq K]
    (m : ComputeAuditBudgetEquilibrium.AuditMarket ι)
    (reg : ComputeCommonModeAttestationEquilibrium.AttestationRegime ι)
    (κ share : ℝ) (r : ContractGovernanceCorrespondence.RuleSpace ι)
    (hagree : ContractGovernanceCorrespondence.ruleAgreement r.1 m reg κ)
    (hF : 0 < m.penalty) (hg : ∀ i, 0 ≤ m.gain i) (hc : 0 ≤ m.unitCost)
    (hc1 : reg.commonMode ≤ 1) (he0 : 0 ≤ reg.indepErr) (he1 : reg.indepErr < 1)
    (hspend : ComputeAuditBudgetEquilibrium.auditSpend m
        (ComputeAuditBudgetEquilibrium.requiredAudit m) ≤ r.1.auditBudget)
    (h0 : 0 ≤ share) (h1 : share ≤ 1) :
    0 ≤ firstGain (r.1.auditBudget - (m.unitCost * ∑ i, m.gain i) / m.penalty) share ∧
    0 ≤ secondGain (r.1.auditBudget - (m.unitCost * ∑ i, m.gain i) / m.penalty) share := by
  have h := (ContractGovernanceCorrespondence.fixed_rule_esc_determinate.{_, _, 0} (K := K)
    m reg κ r hagree hF hg hc hc1 he0 he1).1.mp hspend
  exact both_gains_nonneg _ share (by linarith) h0 h1

theorem witness_concrete :
    firstGain 100 (1 / 4) = 25 ∧ secondGain 100 (1 / 4) = 75 ∧
    firstGain 100 (1 / 4) + secondGain 100 (1 / 4) = 100 := by
  unfold firstGain secondGain; norm_num

#print axioms ContractualCoordinationEquilibrium.firstGain
#print axioms ContractualCoordinationEquilibrium.secondGain
#print axioms ContractualCoordinationEquilibrium.gains_exhaust_surplus
#print axioms ContractualCoordinationEquilibrium.both_gains_nonneg
#print axioms ContractualCoordinationEquilibrium.one_sided_split_NEGATIVE
#print axioms ContractualCoordinationEquilibrium.headline
#print axioms ContractualCoordinationEquilibrium.witness_concrete

end

end ContractualCoordinationEquilibrium
