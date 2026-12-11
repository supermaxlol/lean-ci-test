/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import Mathlib
import ConstrainedShares

/-!
# Issuance weighted by labour (Stage 929)

Stage 909's issuance gives the fraction `λ` of new shares pro rata and the rest in equal parts.
Here the rest goes by labour supplied: household `i` gets the weight `ℓ_i`, with `ℓ_i ≥ 0` and
`Σ ℓ_i = 1`.

* `issueL_simplex`: the rule keeps shares on the simplex.
* `issueL_equal`: with `ℓ_i = 1 / n` it is Stage 909's rule.
* `labour_single_saver`: with one saver `i0`, the share path is stationary from date one, from
  any start in which `i0` holds a positive share.
* `labour_shares`: `i0` holds `((1 + λ γ) + (1 - λ) γ ℓ_{i0}) / (1 + γ)` and every other household
  holds `(1 - λ) γ ℓ_i / (1 + γ)`.

So the floor that issuance gives non-savers becomes proportional to the labour they supply.
Wages and issuance stay separate mechanisms: wages pay for labour out of output (Stage 921),
while issuance allocates new ownership claims. Labour enters issuance here only as a weight.
A household that supplies no labour and does not save holds nothing at rest.

**Not claimed here.** Which weights an economy should choose, and labour supply chosen by
households.
-/

noncomputable section
open scoped BigOperators
open Finset

namespace LabourIssuance
open VotedOwnership ConstrainedShares

variable {I : Type*} [Fintype I]

/-- Issuance whose non-pro-rata part goes by labour weights `ℓ`. -/
def issueL (γ lam : ℝ) (ℓ s : I → ℝ) : I → ℝ :=
  fun i => ((1 + lam * γ) * s i + (1 - lam) * γ * ℓ i) / (1 + γ)

def pathL (γ lam : ℝ) (ℓ κ s0 : I → ℝ) : ℕ → I → ℝ
  | 0 => s0
  | t + 1 => issueL γ lam ℓ (saveStep κ (pathL γ lam ℓ κ s0 t))

theorem issueL_simplex (γ lam : ℝ) (ℓ s : I → ℝ) (hγ : 0 ≤ γ) (hl0 : 0 ≤ lam) (hl1 : lam ≤ 1)
    (hℓ : Simplex ℓ) (hs : Simplex s) : Simplex (issueL γ lam ℓ s) := by
  have h1 : 0 ≤ 1 + lam * γ := by nlinarith
  have h2 : 0 ≤ (1 - lam) * γ := mul_nonneg (by linarith) hγ
  refine ⟨fun i => div_nonneg (add_nonneg (mul_nonneg h1 (hs.1 i))
    (mul_nonneg h2 (hℓ.1 i))) (by linarith), ?_⟩
  unfold issueL
  rw [← sum_div, sum_add_distrib, ← mul_sum, ← mul_sum, hs.2, hℓ.2]
  field_simp
  ring

theorem issueL_equal (γ lam : ℝ) (s : I → ℝ) :
    issueL γ lam (fun _ => 1 / (Fintype.card I : ℝ)) s = issue γ lam s := by
  funext i
  simp only [issueL, issue]
  ring

theorem labour_single_saver [DecidableEq I] (γ lam : ℝ) (ℓ κ s0 : I → ℝ) (i0 : I)
    (hγ : 0 ≤ γ) (hl0 : 0 ≤ lam) (hl1 : lam ≤ 1) (hℓ : ∀ i, 0 ≤ ℓ i) (hsave : 0 < κ i0)
    (hκ0 : ∀ i, i ≠ i0 → κ i = 0) (hi0 : 0 < s0 i0) (t : ℕ) :
    pathL γ lam ℓ κ s0 (t + 1) = issueL γ lam ℓ (fun i => if i = i0 then 1 else 0) := by
  have h1 : 0 < 1 + lam * γ := by nlinarith
  have hp : 0 < issueL γ lam ℓ (fun i => if i = i0 then (1 : ℝ) else 0) i0 := by
    unfold issueL
    simp only [ite_true, mul_one]
    exact div_pos (add_pos_of_pos_of_nonneg h1
      (mul_nonneg (mul_nonneg (by linarith) hγ) (hℓ i0))) (by linarith)
  induction t with
  | zero =>
    show issueL γ lam ℓ (saveStep κ s0) = _
    rw [single_saver_step κ s0 i0 hκ0 (mul_pos hsave hi0)]
  | succ t ih =>
    show issueL γ lam ℓ (saveStep κ (pathL γ lam ℓ κ s0 (t + 1))) = _
    rw [ih, single_saver_step κ _ i0 hκ0 (mul_pos hsave hp)]

omit [Fintype I] in
theorem labour_shares [DecidableEq I] (γ lam : ℝ) (ℓ : I → ℝ) (i0 : I) :
    issueL γ lam ℓ (fun i => if i = i0 then (1 : ℝ) else 0) i0 =
      ((1 + lam * γ) + (1 - lam) * γ * ℓ i0) / (1 + γ) ∧
    ∀ i, i ≠ i0 → issueL γ lam ℓ (fun i => if i = i0 then (1 : ℝ) else 0) i =
      (1 - lam) * γ * ℓ i / (1 + γ) := by
  refine ⟨by simp [issueL], fun i h => by simp [issueL, h]⟩

end LabourIssuance

#print axioms LabourIssuance.issueL_simplex
#print axioms LabourIssuance.issueL_equal
#print axioms LabourIssuance.labour_single_saver
#print axioms LabourIssuance.labour_shares
