/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import Mathlib
import ForwardVoting

/-!
# Issuance rules that change over time (Stage 898)

Stage 893 fixed the pro-rata fraction `λ`. Here `λ_k` may change every date, as when each date's
vote picks it. Let `ρ(λ) = (1 + λγ)/(1 + γ)`.

* `gap_upper`: if every `λ_k ≤ λ̄`, then `|s_t(i) - 1/n| ≤ ρ(λ̄)^t |s₀(i) - 1/n|`.
* `gap_lower`: if every `λ_k ≥ λ_lo ≥ 0`, then `|s_t(i) - 1/n| ≥ ρ(λ_lo)^t |s₀(i) - 1/n|`.
* `varying_converges`: if `γ > 0` and every `λ_k ≤ λ̄ < 1`, every share converges to `1/n`.

So a changing rule converges as long as it stays below some `λ̄ < 1`. The speed sits between
the speeds of the two fixed rules `λ_lo` and `λ̄`.

**Not claimed.** Convergence when `λ_k → 1`; the path then may or may not converge, depending on
how fast.
-/

noncomputable section

open scoped BigOperators
open Finset Filter Topology

namespace VaryingIssueConvergence

open VotedOwnership ForwardVoting

variable {I : Type*} [Fintype I]

theorem rho_lt_one (γ lam : ℝ) (hγ : 0 < γ) (hl1 : lam < 1) : rho γ lam < 1 := by
  unfold rho
  rw [div_lt_one (by linarith)]
  nlinarith

theorem prod_le_pow (γ hi : ℝ) (lam : ℕ → ℝ) (hγ : 0 ≤ γ) (hl0 : ∀ k, 0 ≤ lam k)
    (hhi : ∀ k, lam k ≤ hi) (t : ℕ) :
    ∏ k ∈ range t, rho γ (lam k) ≤ rho γ hi ^ t := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [prod_range_succ, pow_succ]
    exact mul_le_mul ih (rho_mono γ _ _ hγ (hhi t)) (rho_pos γ _ hγ (hl0 t)).le
      (pow_nonneg (rho_pos γ hi hγ (le_trans (hl0 0) (hhi 0))).le t)

theorem prod_nonneg' (γ : ℝ) (lam : ℕ → ℝ) (hγ : 0 ≤ γ) (hl0 : ∀ k, 0 ≤ lam k) (t : ℕ) :
    0 ≤ ∏ k ∈ range t, rho γ (lam k) :=
  prod_nonneg fun k _ => (rho_pos γ _ hγ (hl0 k)).le

theorem gap_abs [Nonempty I] (γ : ℝ) (lam : ℕ → ℝ) (s0 : I → ℝ) (hγ : 0 ≤ γ)
    (hl0 : ∀ k, 0 ≤ lam k) (i : I) (t : ℕ) :
    |planPath γ lam s0 t i - 1 / (Fintype.card I : ℝ)|
      = (∏ k ∈ range t, rho γ (lam k)) * |s0 i - 1 / (Fintype.card I : ℝ)| := by
  rw [plan_dev γ lam s0 hγ i t, abs_mul, abs_of_nonneg (prod_nonneg' γ lam hγ hl0 t)]

theorem gap_upper [Nonempty I] (γ hi : ℝ) (lam : ℕ → ℝ) (s0 : I → ℝ) (hγ : 0 ≤ γ)
    (hl0 : ∀ k, 0 ≤ lam k) (hhi : ∀ k, lam k ≤ hi) (i : I) (t : ℕ) :
    |planPath γ lam s0 t i - 1 / (Fintype.card I : ℝ)|
      ≤ rho γ hi ^ t * |s0 i - 1 / (Fintype.card I : ℝ)| := by
  rw [gap_abs γ lam s0 hγ hl0 i t]
  exact mul_le_mul_of_nonneg_right (prod_le_pow γ hi lam hγ hl0 hhi t) (abs_nonneg _)

theorem gap_lower [Nonempty I] (γ lo : ℝ) (lam : ℕ → ℝ) (s0 : I → ℝ) (hγ : 0 ≤ γ)
    (hlo0 : 0 ≤ lo) (hlo : ∀ k, lo ≤ lam k) (i : I) (t : ℕ) :
    rho γ lo ^ t * |s0 i - 1 / (Fintype.card I : ℝ)|
      ≤ |planPath γ lam s0 t i - 1 / (Fintype.card I : ℝ)| := by
  rw [gap_abs γ lam s0 hγ (fun k => le_trans hlo0 (hlo k)) i t]
  exact mul_le_mul_of_nonneg_right (prod_lower γ lo lam hγ hlo0 hlo t) (abs_nonneg _)

/-- **A changing rule kept below `λ̄ < 1` still reaches equal shares.** -/
theorem varying_converges [Nonempty I] (γ hi : ℝ) (lam : ℕ → ℝ) (s0 : I → ℝ) (hγ : 0 < γ)
    (hl0 : ∀ k, 0 ≤ lam k) (hhi : ∀ k, lam k ≤ hi) (hhi1 : hi < 1) (i : I) :
    Tendsto (fun t => planPath γ lam s0 t i) atTop (𝓝 (1 / (Fintype.card I : ℝ))) := by
  have hr0 := (rho_pos γ hi hγ.le (le_trans (hl0 0) (hhi 0))).le
  have hr1 := rho_lt_one γ hi hγ hhi1
  have h := (tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hr1).mul_const
    |s0 i - 1 / (Fintype.card I : ℝ)|
  rw [zero_mul] at h
  have hz : Tendsto (fun t => planPath γ lam s0 t i - 1 / (Fintype.card I : ℝ)) atTop (𝓝 0) :=
    squeeze_zero_norm (fun t => by
      rw [Real.norm_eq_abs]
      exact gap_upper γ hi lam s0 hγ.le hl0 hhi i t) h
  simpa using hz.add_const (1 / (Fintype.card I : ℝ))


/-- Batch H witness and composition: two households, issue size `1`,
constant sold fraction `1 / 2` and starting shares `1 / 4` and
`3 / 4`. `varying_converges` gives convergence to equal shares and
`gap_upper` bounds the gap at every date. -/
theorem varying_witness_composition :
    Filter.Tendsto
        (fun t => ForwardVoting.planPath 1 (fun _ => 1 / 2)
          (fun b : Bool => if b then (3 / 4 : ℝ) else 1 / 4) t false)
        Filter.atTop (nhds (1 / (Fintype.card Bool : ℝ))) ∧
    (∀ t, |ForwardVoting.planPath 1 (fun _ => 1 / 2)
          (fun b : Bool => if b then (3 / 4 : ℝ) else 1 / 4) t false -
        1 / (Fintype.card Bool : ℝ)| ≤
      VotedOwnership.rho 1 (1 / 2) ^ t *
        |(fun b : Bool => if b then (3 / 4 : ℝ) else 1 / 4) false -
          1 / (Fintype.card Bool : ℝ)|) := by
  constructor
  · exact varying_converges 1 (1 / 2) (fun _ => 1 / 2) _ one_pos
      (fun _ => by norm_num) (fun _ => le_rfl) (by norm_num) false
  · intro t
    exact gap_upper 1 (1 / 2) (fun _ => 1 / 2) _ (by norm_num)
      (fun _ => by norm_num) (fun _ => le_rfl) false t

/-- Batch H NEGATIVE: dropping the bound `hi < 1` in the same
varying-rule model, with sold fraction `1` at every date the gap
from equal shares stays at its starting size `1 / 4`. -/
theorem gap_persists_at_lam_one_NEGATIVE (t : ℕ) :
    |ForwardVoting.planPath 1 (fun _ => 1)
        (fun b : Bool => if b then (3 / 4 : ℝ) else 1 / 4) t false -
      1 / (Fintype.card Bool : ℝ)| = 1 / 4 := by
  rw [gap_abs 1 (fun _ => 1) _ (by norm_num) (fun _ => by norm_num) false t]
  have hrho : ∀ k : ℕ, VotedOwnership.rho 1 ((fun _ => (1 : ℝ)) k) = 1 := by
    intro k
    unfold VotedOwnership.rho
    norm_num
  simp only [hrho, Finset.prod_const_one, one_mul, Fintype.card_bool]
  norm_num

#print axioms VaryingIssueConvergence.varying_witness_composition
#print axioms VaryingIssueConvergence.gap_persists_at_lam_one_NEGATIVE

end VaryingIssueConvergence

end

#print axioms VaryingIssueConvergence.rho_lt_one
#print axioms VaryingIssueConvergence.prod_le_pow
#print axioms VaryingIssueConvergence.prod_nonneg'
#print axioms VaryingIssueConvergence.gap_abs
#print axioms VaryingIssueConvergence.gap_upper
#print axioms VaryingIssueConvergence.gap_lower
#print axioms VaryingIssueConvergence.varying_converges
