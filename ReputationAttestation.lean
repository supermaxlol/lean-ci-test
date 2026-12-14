/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import Mathlib
import StakeSlash

/-!
# Reputation and repeated attestation (Stage 1058)

An attester earns `g > 0` each period it stays honest. A false report pays `b` once; it is then
found and the attester is excluded for good. Future periods are discounted by `δ ∈ [0, 1)`.

* `honest_value`: the value of honesty from tomorrow on is `δ g / (1 - δ)`.
* `reputation_deters`: a false report does not pay exactly when `b ≤ δ g / (1 - δ)`.
* `patience_helps`: a more patient attester is deterred by every bribe a less patient one is.
* `myopic_fails` (NEGATIVE): with `δ = 0` any positive bribe pays.

Built on earlier stages: Stage 541's `truthful_equilibrium` (`one_shot_541`), the one-shot
version with stakes.

**Not claimed here.** Imperfect detection. That excluded attesters cannot return under another name.
-/

namespace ReputationAttestation

theorem honest_value {δ g : ℝ} (h0 : 0 ≤ δ) (h1 : δ < 1) :
    HasSum (fun t : ℕ => δ ^ (t + 1) * g) (δ * g / (1 - δ)) := by
  have h := (hasSum_geometric_of_lt_one h0 h1).mul_left (δ * g)
  convert h using 1
  · funext t; ring
  · field_simp

theorem reputation_deters {b δ g : ℝ} : b - δ * g / (1 - δ) ≤ 0 ↔ b ≤ δ * g / (1 - δ) := sub_nonpos

theorem patience_helps {δ δ' g : ℝ} (hg : 0 ≤ g) (h : δ ≤ δ') (h1 : δ' < 1) :
    δ * g / (1 - δ) ≤ δ' * g / (1 - δ') := by
  have a : 0 < 1 - δ := by linarith
  have b : 0 < 1 - δ' := by linarith
  rw [div_le_div_iff₀ a b]
  nlinarith [mul_nonneg hg (sub_nonneg.mpr h)]

theorem myopic_fails {b g : ℝ} (hb : 0 < b) : ¬ b ≤ 0 * g / (1 - 0) := by simpa using hb

/-- Stage 541: one-shot truthful equilibrium with stakes. -/
alias one_shot_541 := StakeSlash.truthful_equilibrium

end ReputationAttestation

#print axioms ReputationAttestation.honest_value
#print axioms ReputationAttestation.reputation_deters
#print axioms ReputationAttestation.patience_helps
#print axioms ReputationAttestation.myopic_fails
#print axioms ReputationAttestation.one_shot_541
