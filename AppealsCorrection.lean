/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import Mathlib
import DisputeAudit
import DisputeFinality
import FormedDispute

/-!
# Disputes, appeals and correction (Stage 1056)

A first decision is wrong with probability `e₁`. Every wrong decision is appealed, and the appeal
corrects it except with probability `e₂`.

* `appeal_helps`: the final decision is wrong with probability `e₁ e₂`, never more than `e₁`.
* `rounds_error`: with `k` independent appeal rounds of error `e₂`, the final error is
  `e₁ e₂^k`, which goes to zero for `e₂ < 1` (`rounds_vanish`).

Built on earlier stages: Stage 413's `conservation` and `no_pay_while_disputed`
(`dispute_conservation_413`, `no_pay_disputed_413`). Stage 1068's `reversed_unpaid`
(`reversed_unpaid_1068`). Stage 793's `formed_dispute` (`funded_dispute_793`).

**Not claimed here.** That appeals are always brought. Appeal costs and delays.
-/

namespace AppealsCorrection

theorem appeal_helps {e₁ e₂ : ℝ} (h1 : 0 ≤ e₁) (h2 : e₂ ≤ 1) : e₁ * e₂ ≤ e₁ := by nlinarith

theorem rounds_error (e₁ e₂ : ℝ) (k : ℕ) :
    (fun x => x * e₂)^[k] e₁ = e₁ * e₂ ^ k := by
  induction k with
  | zero => simp
  | succ k ih => rw [Function.iterate_succ_apply', ih, pow_succ, mul_assoc]

theorem rounds_vanish {e₂ : ℝ} (e₁ : ℝ) (h0 : 0 ≤ e₂) (h1 : e₂ < 1) :
    Filter.Tendsto (fun k : ℕ => e₁ * e₂ ^ k) Filter.atTop (nhds 0) := by
  simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one h0 h1).const_mul e₁

/-- Stage 413: disputes keep pool accounting exact. -/
alias dispute_conservation_413 := DisputeAudit.conservation
/-- Stage 413: nothing is paid while disputed. -/
alias no_pay_disputed_413 := DisputeAudit.no_pay_while_disputed
/-- Stage 1068: a reversed event is never paid. -/
alias reversed_unpaid_1068 := DisputeFinality.reversed_unpaid
/-- Stage 793: a funded dispute process. -/
alias funded_dispute_793 := FormedDispute.formed_dispute

end AppealsCorrection

#print axioms AppealsCorrection.appeal_helps
#print axioms AppealsCorrection.rounds_error
#print axioms AppealsCorrection.rounds_vanish
#print axioms AppealsCorrection.dispute_conservation_413
#print axioms AppealsCorrection.no_pay_disputed_413
#print axioms AppealsCorrection.reversed_unpaid_1068
#print axioms AppealsCorrection.funded_dispute_793
