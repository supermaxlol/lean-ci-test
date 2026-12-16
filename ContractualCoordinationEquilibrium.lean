/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import ContractGovernanceCorrespondence

/-!
# Contractual coordination equilibrium (Stage 1561)

TEER roadmap 1517--1616, Milestone 35 (1557--1566), endogenous economic coordination, Stage 1561: `ContractualCoordinationEquilibrium`.
Integrated stage in `workspace/drafts-1517-1616/`; integrated into the
formal library, and neighbouring stages are prose-cited only, not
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
    ∃ m : ComputeAuditBudgetEquilibrium.AuditMarket (Fin 1),
      ∃ _reg :
          ComputeCommonModeAttestationEquilibrium.AttestationRegime
            (Fin 1),
        ∃ r : ContractGovernanceCorrespondence.RuleSpace (Fin 1),
          r.1.auditBudget = 10 ∧
          0 ≤ firstGain
            (r.1.auditBudget -
              (m.unitCost * ∑ i, m.gain i) / m.penalty) (1 / 4) ∧
          0 ≤ secondGain
            (r.1.auditBudget -
              (m.unitCost * ∑ i, m.gain i) / m.penalty) (1 / 4) ∧
          firstGain 9 (1 / 4) = 9 / 4 ∧
          secondGain 9 (1 / 4) = 27 / 4 := by
  set m : ComputeAuditBudgetEquilibrium.AuditMarket (Fin 1) :=
    { gain := fun _ => 2, penalty := 2, unitCost := 1,
      budget := 10 } with hm
  set reg :
      ComputeCommonModeAttestationEquilibrium.AttestationRegime
        (Fin 1) :=
    { auth := {0}, k := 1, commonMode := 1 / 2, indepErr := 1 / 2,
      reward := 1, slash := 1, gain := 1 } with hreg
  set r : ContractGovernanceCorrespondence.RuleSpace (Fin 1) :=
    ({ lo := 0, quota := 1 / 2, amendQuota := 1 / 2, voteCap := 1,
        auditBudget := 10, attestK := 1, attestWindow := 1,
        version := 0 },
      { auth := {0}, subscribers := {0}, quota := 1 / 2,
        version := 0 }) with hr
  have hagree :
      ContractGovernanceCorrespondence.ruleAgreement r.1 m reg 1 := by
    rw [hr, hm, hreg]
    unfold ContractGovernanceCorrespondence.ruleAgreement
    exact ⟨rfl, rfl, rfl⟩
  have hspend :
      ComputeAuditBudgetEquilibrium.auditSpend m
          (ComputeAuditBudgetEquilibrium.requiredAudit m) ≤
        r.1.auditBudget := by
    rw [hr, hm]
    simp only [ComputeAuditBudgetEquilibrium.auditSpend,
      ComputeAuditBudgetEquilibrium.requiredAudit,
      Fin.sum_univ_one]
    norm_num
  have h := headline (ι := Fin 1) (K := Fin 1) m reg 1 (1 / 4) r
    hagree (by rw [hm]; norm_num)
    (by intro i; rw [hm]; norm_num)
    (by rw [hm]; norm_num)
    (by rw [hreg]; norm_num)
    (by rw [hreg]; norm_num)
    (by rw [hreg]; norm_num)
    hspend (by norm_num) (by norm_num)
  refine ⟨m, reg, r, ?_, h.1, h.2, ?_, ?_⟩
  · rw [hr]
  · unfold firstGain; norm_num
  · unfold secondGain; norm_num

#print axioms ContractualCoordinationEquilibrium.firstGain
#print axioms ContractualCoordinationEquilibrium.secondGain
#print axioms ContractualCoordinationEquilibrium.gains_exhaust_surplus
#print axioms ContractualCoordinationEquilibrium.both_gains_nonneg
#print axioms ContractualCoordinationEquilibrium.one_sided_split_NEGATIVE
#print axioms ContractualCoordinationEquilibrium.headline
#print axioms ContractualCoordinationEquilibrium.witness_concrete

end

end ContractualCoordinationEquilibrium
