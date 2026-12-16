/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import AdversarialComputeEvidence
import ComputeAuditBudgetEquilibrium
import ComputeEventStateContracts
import CostlyVerification

/-!
# The evidence layer: profit-sharing needs verified output (Stage 1301)

Milestone 8 compares one restricted economy with interest-bearing
debt banned (R0, ownership and profit-sharing only) and allowed
(R1). Profit-sharing pays on recognised output, so R0 inherits the
evidence layer of Stages 1142-1143 and 1220: a false report gains
`price - a * F` per unit, where `a` is the audit rate and `F` the
fine. Debt needs verification only on default (Stage 301). The
verification burden therefore differs by regime, and it is
quantified here rather than asserted.

**Results.**

* `deterrence_iff_audit_bound`: deterrence holds exactly when the
  audit rate meets the stated bound `a ≥ price / F` (Stage 1143
  `false_job_unprofitable`, transported to profit-share reports).
* `deterrence_budget_form`: deterring every operator fits budget
  `B` exactly when `c * (∑ i, gain i) / F ≤ B` (Stages 1143, 1220).
* `audit_cost_is_real`: the deterrence spend is strictly positive
  and does not pay for itself (Stage 1220
  `audit_not_self_financing`), so R0 investment net of audit cost
  is strictly below gross investment. The honest comparison
  quantity is the net one.
* `debt_verifies_only_on_default`: standard debt verifies exactly
  on the default set and dominates profit-sharing with an audit in
  every state (Stage 301 `townsend`, `full_audit_dominated`).
* `underaudited_r0_worse` (NEGATIVE, headline): below the bound,
  underreporting leakage per false unit is positive and scalable
  without bound, so net R0 investment falls below any fixed R1
  investment level. Under-audited profit-sharing is worse than
  debt on investment, whatever its other merits.
* `recognition_not_truth` (NEGATIVE): recognised is not done, in
  either regime (Stage 1142 `certified_not_done`).
* `evidence_witness`: `price = 1`, `F = 4`, bound `a ≥ 1/4`;
  at `a = 1/8` leakage is `1/2` per false unit.

**Built on.** Stage 301 (`CostlyVerification.townsend`,
`full_audit_dominated`), Stage 1142
(`ComputeEventStateContracts.certified_not_done`), Stage 1143
(`AdversarialComputeEvidence.false_job_unprofitable`,
`underaudit_profits`, `audit_budget_sum_form`), Stage 1220
(`ComputeAuditBudgetEquilibrium.deterrence_budget_exact`,
`audit_not_self_financing`).

**Status: PARTIAL.** Audit technology (`a`, `F`, unit cost) is
supplied; the bound, budget form and leakage are derived. The
1299 welfare exhibits enter through their investment levels only;
no Pareto claim is made here.

**Not claimed.** Metering truth (still open, Stage 1252), that
real fines are collectable, or any number about a real audit
market. Recognition is not truth in either regime.
-/

namespace EvidenceLayerLink

/-- The stated audit bound: the least audit rate that deters a
false profit-share report gaining `price` against fine `F`. -/
noncomputable def auditBound (price F : ℝ) : ℝ := price / F

/-- Leakage per false unit at audit rate `a`: the reporter's net
gain, charged against the funds profit-sharing was meant to
invest. -/
def leakage (price a F : ℝ) : ℝ := price - a * F

/-- **Deterrence is exactly the audit bound.** A false report does
not pay if and only if `a ≥ price / F`. -/
theorem deterrence_iff_audit_bound {price a F : ℝ} (hF : 0 < F) :
    leakage price a F ≤ 0 ↔ auditBound price F ≤ a := by
  unfold leakage auditBound
  constructor
  · intro h
    rw [div_le_iff₀ hF]
    linarith
  · intro h
    have h' : price ≤ a * F := by
      have := (div_le_iff₀ hF).mp h
      linarith [this]
    exact AdversarialComputeEvidence.false_job_unprofitable
      (price := price) (a := a) (F := F) h'

/-- **Below the bound, leakage is positive and unbounded in
scale** (Stage 1143 `underaudit_profits`, transported). -/
theorem leakage_unbounded {price a F : ℝ} (h : a * F < price)
    (bound : ℝ) :
    0 < leakage price a F ∧
      ∃ m : ℕ, bound < m * leakage price a F :=
  AdversarialComputeEvidence.underaudit_profits
    (price := price) (a := a) (F := F) h bound

/-- **The deterrence budget form.** Deterring every operator at
the least rates fits the financed budget exactly when
`unitCost * (∑ i, gain i) / penalty ≤ budget` (Stage 1220). -/
theorem deterrence_budget_form {ι : Type*} [Fintype ι]
    (m : ComputeAuditBudgetEquilibrium.AuditMarket ι)
    (hF : 0 < m.penalty) (hg : ∀ i, 0 ≤ m.gain i)
    (hc : 0 ≤ m.unitCost) :
    ComputeAuditBudgetEquilibrium.auditSpend m
        (ComputeAuditBudgetEquilibrium.requiredAudit m) ≤ m.budget ↔
      m.unitCost * (∑ i, m.gain i) / m.penalty ≤ m.budget :=
  (ComputeAuditBudgetEquilibrium.deterrence_budget_exact m hF hg hc).1

/-- **Audit cost is a real claim on R0 investment.** At deterrence
the spend is strictly positive and never collected back, so
investment net of audit cost is strictly below gross investment
(Stage 1220 `audit_not_self_financing`). -/
theorem audit_cost_is_real {ι : Type*} [Fintype ι]
    (m : ComputeAuditBudgetEquilibrium.AuditMarket ι)
    (hF : 0 < m.penalty) (hg : ∀ i, 0 ≤ m.gain i)
    (hc : 0 < m.unitCost) (hex : ∃ i, 0 < m.gain i)
    (gross : ℝ) :
    0 < ComputeAuditBudgetEquilibrium.auditSpend m
        (ComputeAuditBudgetEquilibrium.requiredAudit m) ∧
      gross - ComputeAuditBudgetEquilibrium.auditSpend m
        (ComputeAuditBudgetEquilibrium.requiredAudit m) < gross :=
  ⟨(ComputeAuditBudgetEquilibrium.audit_not_self_financing
      m hF hg hc hex).1,
    (ComputeAuditBudgetEquilibrium.audit_not_self_financing
      m hF hg hc hex).2.2.2.2 gross⟩

/-- **Debt verifies only on default.** Standard debt with face
`D` verifies exactly on states with output below `D`, and
dominates profit-sharing audited in every state: weakly higher
payments, verification on a subset (Stage 301). The R1
verification burden is the default set; the R0 burden is every
state, or the audit bound above. -/
theorem debt_verifies_only_on_default {S : Type*} [Fintype S]
    (π : S → ℝ) (hπ : ∀ s, 0 ≤ π s) (c : ℝ) (hc : 0 ≤ c)
    (y r : S → ℝ) (hLL : CostlyVerification.LL y r)
    (D : ℝ) (hcap : ∀ s, r s ≤ D) :
    (∀ s, r s ≤ CostlyVerification.dpay y D s) ∧
      CostlyVerification.lnet π c r Finset.univ ≤
        CostlyVerification.lnet π c (CostlyVerification.dpay y D)
          (CostlyVerification.dver y D) ∧
      ∀ s, s ∈ CostlyVerification.dver y D ↔ y s < D :=
  ⟨(CostlyVerification.full_audit_dominated π hπ c hc y r hLL D hcap).1,
    (CostlyVerification.full_audit_dominated π hπ c hc y r hLL D hcap).2,
    fun s => by
      simp [CostlyVerification.dver]⟩

/-- **NEGATIVE (headline): under-audited R0 is worse than R1.**
Below the audit bound, leakage per false unit is positive, so
for enough false units net R0 investment — gross investment
minus leakage — falls strictly below any fixed R1 investment
level. Profit-sharing without the audit bound does not merely
fail to help; it underperforms debt on investment. -/
theorem underaudited_r0_worse {price a F : ℝ} (h : a * F < price)
    (grossR0 invR1 : ℝ) :
    0 < leakage price a F ∧
      ∃ m : ℕ, grossR0 - m * leakage price a F < invR1 := by
  obtain ⟨hpos, m, hm⟩ := leakage_unbounded h (grossR0 - invR1)
  exact ⟨hpos, m, by linarith⟩

/-- **NEGATIVE: recognition is not truth, in either regime.**
A quorum on time gets a job recognised and paid for, done or
not (Stage 1142). Audits bound the gain from exploiting this;
they do not make recognition into truth. -/
theorem recognition_not_truth {P A : Type*} {auth : Finset A}
    {k w t : ℕ} {r : A → Bool} (buyer op : P) (price : ℕ)
    (e : EscPrimitives.Event ComputeEventStateContracts.JobKind)
    (hdone : e.kind = .done)
    (hk : k ≤ EvidenceAdmission.authYes auth r)
    (h1 : e.time ≤ t) (h2 : t ≤ e.time + w) :
    EvidenceAdmission.Admits auth k w r t e ∧
      RightsObligations.total
        (EscPrimitives.triggered
          (ComputeEventStateContracts.useContract buyer op price)
          [e] {e.id}) = price :=
  ComputeEventStateContracts.certified_not_done
    buyer op price e hdone hk h1 h2

/-- **Non-vacuity witness.** `price = 1`, `F = 4`: the bound is
`a ≥ 1/4`; at `a = 1/4` leakage is zero, at `a = 1/8` leakage
is `1/2` per false unit and eight false units take net R0
investment from gross `2` to `-2`, below an R1 level of `1`.
Every hypothesis of the headline theorems holds with numbers. -/
theorem evidence_witness :
    auditBound 1 4 = 1 / 4 ∧
      leakage 1 (1 / 4) 4 = 0 ∧
      leakage 1 (1 / 8) 4 = 1 / 2 ∧
      (2 : ℝ) - 8 * leakage 1 (1 / 8) 4 = -2 ∧
      (2 : ℝ) - 8 * leakage 1 (1 / 8) 4 < 1 ∧
      ∃ m : ℕ, (2 : ℝ) - m * leakage 1 (1 / 8) 4 < 1 := by
  refine ⟨by norm_num [auditBound], by norm_num [leakage],
    by norm_num [leakage], by norm_num [leakage],
    by norm_num [leakage], ?_⟩
  exact (underaudited_r0_worse (price := 1) (a := 1 / 8) (F := 4)
    (by norm_num) 2 1).2

end EvidenceLayerLink

#print axioms EvidenceLayerLink.auditBound
#print axioms EvidenceLayerLink.leakage
#print axioms EvidenceLayerLink.deterrence_iff_audit_bound
#print axioms EvidenceLayerLink.leakage_unbounded
#print axioms EvidenceLayerLink.deterrence_budget_form
#print axioms EvidenceLayerLink.audit_cost_is_real
#print axioms EvidenceLayerLink.debt_verifies_only_on_default
#print axioms EvidenceLayerLink.underaudited_r0_worse
#print axioms EvidenceLayerLink.recognition_not_truth
#print axioms EvidenceLayerLink.evidence_witness
