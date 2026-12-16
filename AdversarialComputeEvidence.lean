/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed

**Batch F hollow audit.** PARTIAL corollary bundle. Audit, budget, meter and appeal formulas are cited arithmetic or probability legs. Collusion and job falsity are not modelled in the threshold result.

-/
import ComputeEventStateContracts
import TruthfulReporting
import OptimalAudit
import CorrelatedAttesters
import AppealsCorrection

/-!
# Adversarial compute evidence (Stage 1143)

Stage 1142 showed that a certified job is paid whether or not it was done. Here an operator may
report jobs it did not run, meters may fail together, and buyers may appeal.

* `false_job_unprofitable`: if each job is audited with probability `a` and a false report is
  fined `F`, a false job gains `price - a F ≤ 0` once `price ≤ a F` (Stage 1052 `slash_truthful`).
* `underaudit_profits` (NEGATIVE): when `a F < price` every false job gains `price - a F > 0`, so
  `m` false jobs gain `m (price - a F)`, without bound in `m`.
* `audit_budget_sum_form`: deterring every operator `i`, whose gain from cheating is `G i`, at cost `c`
  per unit of audit probability, fits a budget `B` exactly when `c Σ G / F ≤ B` (Stage 1053).
* `budget_short_someone_cheats` (NEGATIVE): with a smaller budget, any audit plan leaves some
  operator below its deterring audit rate (Stage 1053 `budget_short`).
* `independent_meters`: if `n` meters fail independently with probability `e < 1`, the chance all
  fail tends to zero (Stage 1055).
* `common_mode_floor` (NEGATIVE): with a common failure of probability `c` (shared firmware, one
  power feed), the chance all meters fail is `c + (1 - c) eⁿ`, which tends to `c`, not zero. More
  meters of the same kind do not remove it.
* `appeals_clear_errors`: with `k` independent appeal rounds of error `e₂ < 1`, expected wrong
  payments `price · m · e₁ · e₂ᵏ` tend to zero (Stage 1056).
* `authorised_threshold_admits_and_pays` (NEGATIVE): `k` colluding authorised attesters get a job recognised and
  paid that was not done (Stages 1062, 1142). The honesty bound of fewer than `k` dishonest
  attesters is exactly what fails.

**Built on.** Stage 1052 (`slash_truthful`), Stage 1053 (`deter_all_iff`, `budget_short`), Stage
1055 (`all_wrong_vanishes`), Stage 1056 (`rounds_error`, `rounds_vanish`), Stage 1062
(`false_recognised`), Stage 1142 (`certified_not_done`).

**Status: PARTIAL. Corollary bundle. Arithmetic and probability formulas only. Collusion and falsity of a job are not modelled in the threshold theorem.

**Not claimed.** That real fines can be collected. Any number about real meters.
-/

namespace AdversarialComputeEvidence

open Filter Topology

/-- **A false job does not pay when the expected fine covers the price.** -/
theorem false_job_unprofitable {price a F : ℝ} (h : price ≤ a * F) : price - a * F ≤ 0 :=
  TruthfulReporting.slash_truthful h

/-- **NEGATIVE: under-audited, false jobs pay without bound.** -/
theorem underaudit_profits {price a F : ℝ} (h : a * F < price) (B : ℝ) :
    0 < price - a * F ∧ ∃ m : ℕ, B < m * (price - a * F) := by
  have hg : 0 < price - a * F := by linarith
  obtain ⟨m, hm⟩ := exists_nat_gt (B / (price - a * F))
  exact ⟨hg, m, (div_lt_iff₀ hg).mp hm⟩

/-- **The audit budget that deters every operator.** -/
theorem audit_budget_sum_form {ι : Type*} (s : Finset ι) (G : ι → ℝ) {F c B : ℝ} :
    ∑ i ∈ s, c * (G i / F) ≤ B ↔ c * (∑ i ∈ s, G i) / F ≤ B :=
  OptimalAudit.deter_all_iff s G

/-- **NEGATIVE: a short budget leaves someone under-audited.** -/
theorem budget_short_someone_cheats {ι : Type*} (s : Finset ι) (G a : ι → ℝ) {F c B : ℝ}
    (hc : 0 < c) (hplan : ∑ i ∈ s, c * a i ≤ B) (hshort : B < ∑ i ∈ s, c * (G i / F)) :
    ∃ i ∈ s, a i < G i / F :=
  OptimalAudit.budget_short s G a hc hplan hshort

/-- **Independent meters: the chance all fail vanishes.** -/
theorem independent_meters {e : ℝ} (h0 : 0 ≤ e) (h1 : e < 1) :
    Tendsto (fun n : ℕ => e ^ n) atTop (𝓝 0) :=
  CorrelatedAttesters.all_wrong_vanishes h0 h1

/-- **NEGATIVE: a common failure mode puts a floor under the error.** -/
theorem common_mode_floor {c e : ℝ} (hc1 : c ≤ 1) (h0 : 0 ≤ e) (h1 : e < 1) :
    (∀ n : ℕ, c ≤ c + (1 - c) * e ^ n) ∧
      Tendsto (fun n : ℕ => c + (1 - c) * e ^ n) atTop (𝓝 c) := by
  refine ⟨fun n => by have := mul_nonneg (sub_nonneg.mpr hc1) (pow_nonneg h0 n); linarith, ?_⟩
  simpa using ((independent_meters h0 h1).const_mul (1 - c)).const_add c

/-- **Appeals clear billing errors.** -/
theorem appeals_clear_errors {e₂ : ℝ} (price m e₁ : ℝ) (h0 : 0 ≤ e₂) (h1 : e₂ < 1) :
    (∀ k : ℕ, price * m * (fun x => x * e₂)^[k] e₁ = price * m * (e₁ * e₂ ^ k)) ∧
      Tendsto (fun k : ℕ => price * m * (e₁ * e₂ ^ k)) atTop (𝓝 0) := by
  refine ⟨fun k => by rw [AppealsCorrection.rounds_error], ?_⟩
  simpa using (AppealsCorrection.rounds_vanish e₁ h0 h1).const_mul (price * m)

/-- **NEGATIVE: `k` colluding attesters get an undone job paid.** -/
theorem authorised_threshold_admits_and_pays {P A : Type*} {auth : Finset A} {k w t : ℕ} {r : A → Bool}
    (buyer op : P) (price : ℕ) (e : EscPrimitives.Event ComputeEventStateContracts.JobKind)
    (hdone : e.kind = .done) (hk : k ≤ EvidenceAdmission.authYes auth r) (h1 : e.time ≤ t)
    (h2 : t ≤ e.time + w) :
    EvidenceAdmission.Admits auth k w r t e ∧
      RightsObligations.total (EscPrimitives.triggered
        (ComputeEventStateContracts.useContract buyer op price) [e] {e.id}) = price :=
  ComputeEventStateContracts.certified_not_done buyer op price e hdone hk h1 h2

end AdversarialComputeEvidence

#print axioms AdversarialComputeEvidence.false_job_unprofitable
#print axioms AdversarialComputeEvidence.underaudit_profits
#print axioms AdversarialComputeEvidence.audit_budget_sum_form
#print axioms AdversarialComputeEvidence.budget_short_someone_cheats
#print axioms AdversarialComputeEvidence.independent_meters
#print axioms AdversarialComputeEvidence.common_mode_floor
#print axioms AdversarialComputeEvidence.appeals_clear_errors
#print axioms AdversarialComputeEvidence.authorised_threshold_admits_and_pays
