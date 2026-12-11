/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import Mathlib
import VotedOwnership

/-!
# Forward-looking voters on the issuance rule (Stage 883)

Stage 882 let households vote on the issuance rule one date at a time. Each voter looked only at
the next date. This stage lets voters judge a whole plan of rules `λ_0, λ_1, …` over any horizon.

**Part A. The voted rule is a proper rule.** `votedRule_le_one`, `lo_le_votedRule`: with
`lo ≤ 1`, the voted rule lies in `[lo, 1]`. `votedPath_simplex`: if `0 ≤ lo ≤ 1`, the voted path
keeps shares a distribution at every date, for any voting weights.

**Part B. Any plan of rules.** `planPath` issues with rule `λ_t` at date `t`.
`plan_dev`: the deviation from equal shares after `t` dates is the product of the factors
`ρ(λ_k)` times the first deviation.

**Part C. The best plan.** Fix rules in `[lo, 1]`.
* `below_best_plan`: a household below the equal share does best, at every date, under the
  constant plan `lo`.
* `above_best_plan`: a household at or above the equal share does best, at every date, under the
  constant plan `1`, which keeps its share.
* `forward_below_best`, `forward_above_best`: the same holds for any non-negative discounted sum
  of future shares over any horizon.
* `forward_prefers_lower_iff`: between two constant plans `l < l'`, a forward voter prefers the
  lower one exactly when it starts below the equal share. This is the same test as the one-date
  vote of Stage 882.

So looking further ahead does not change any household's vote. A plan that switches rules is
never a household's strict favourite.

**Not claimed.** Voters who expect their own vote to change future votes strategically, and
voting weights that change in ways the voter can exploit.
-/

noncomputable section
open scoped BigOperators
open Finset Filter Topology

namespace ForwardVoting
open VotedOwnership

variable {I : Type*} [Fintype I]

/-! ## Part A. The voted rule lies in `[lo, 1]` -/

theorem votedRule_le_one (lo : ℝ) (w s : I → ℝ) (hlo1 : lo ≤ 1) : votedRule lo w s ≤ 1 := by
  unfold votedRule
  split_ifs <;> linarith

theorem lo_le_votedRule (lo : ℝ) (w s : I → ℝ) (hlo1 : lo ≤ 1) : lo ≤ votedRule lo w s := by
  unfold votedRule
  split_ifs <;> linarith

theorem votedPath_simplex [Nonempty I] (γ lo : ℝ) (wt : (I → ℝ) → I → ℝ) (s0 : I → ℝ)
    (hγ : 0 ≤ γ) (hlo0 : 0 ≤ lo) (hlo1 : lo ≤ 1) (hs0 : Simplex s0) (t : ℕ) :
    Simplex (votedPath γ lo wt s0 t) := by
  induction t with
  | zero => exact hs0
  | succ t ih =>
    show Simplex (issue γ (votedRule lo (wt (votedPath γ lo wt s0 t)) (votedPath γ lo wt s0 t))
      (votedPath γ lo wt s0 t))
    exact issue_simplex γ _ _ hγ (votedRule_nonneg _ _ _ hlo0) (votedRule_le_one _ _ _ hlo1) ih

/-! ## Part B. Plans of rules -/

/-- Shares when the rule `lam t` is used at date `t`. -/
def planPath (γ : ℝ) (lam : ℕ → ℝ) (s0 : I → ℝ) : ℕ → I → ℝ
  | 0 => s0
  | t + 1 => issue γ (lam t) (planPath γ lam s0 t)

theorem plan_dev [Nonempty I] (γ : ℝ) (lam : ℕ → ℝ) (s0 : I → ℝ) (hγ : 0 ≤ γ) (i : I) (t : ℕ) :
    planPath γ lam s0 t i - 1 / (Fintype.card I : ℝ)
      = (∏ k ∈ range t, rho γ (lam k)) * (s0 i - 1 / (Fintype.card I : ℝ)) := by
  induction t with
  | zero => simp [planPath]
  | succ t ih =>
    show issue γ (lam t) (planPath γ lam s0 t) i - _ = _
    rw [issue_dev _ _ _ _ hγ, ih, prod_range_succ]
    ring

theorem planPath_simplex [Nonempty I] (γ : ℝ) (lam : ℕ → ℝ) (s0 : I → ℝ) (hγ : 0 ≤ γ)
    (hl0 : ∀ k, 0 ≤ lam k) (hl1 : ∀ k, lam k ≤ 1) (hs0 : Simplex s0) (t : ℕ) :
    Simplex (planPath γ lam s0 t) := by
  induction t with
  | zero => exact hs0
  | succ t ih => exact issue_simplex γ _ _ hγ (hl0 t) (hl1 t) ih

theorem const_plan [Nonempty I] (γ l : ℝ) (s0 : I → ℝ) (hγ : 0 ≤ γ) (i : I) (t : ℕ) :
    planPath γ (fun _ => l) s0 t i
      = 1 / (Fintype.card I : ℝ) + rho γ l ^ t * (s0 i - 1 / (Fintype.card I : ℝ)) := by
  have e := plan_dev γ (fun _ => l) s0 hγ i t
  simp only [prod_const, card_range] at e
  linarith

theorem rho_mono (γ l l' : ℝ) (hγ : 0 ≤ γ) (h : l ≤ l') : rho γ l ≤ rho γ l' := by
  unfold rho
  exact (div_le_div_iff_of_pos_right (by linarith)).2 (by nlinarith)

theorem rho_strictMono (γ l l' : ℝ) (hγ : 0 < γ) (h : l < l') : rho γ l < rho γ l' := by
  unfold rho
  exact (div_lt_div_iff_of_pos_right (by linarith)).2 (by nlinarith)

theorem prod_lower (γ lo : ℝ) (lam : ℕ → ℝ) (hγ : 0 ≤ γ) (hlo0 : 0 ≤ lo)
    (hlam : ∀ k, lo ≤ lam k) (t : ℕ) :
    rho γ lo ^ t ≤ ∏ k ∈ range t, rho γ (lam k) := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [pow_succ, prod_range_succ]
    exact mul_le_mul ih (rho_mono γ _ _ hγ (hlam t)) (rho_pos γ lo hγ hlo0).le
      (prod_nonneg fun k _ => (rho_pos γ _ hγ (le_trans hlo0 (hlam k))).le)

theorem prod_upper (γ : ℝ) (lam : ℕ → ℝ) (hγ : 0 ≤ γ) (hl0 : ∀ k, 0 ≤ lam k)
    (hl1 : ∀ k, lam k ≤ 1) (t : ℕ) :
    ∏ k ∈ range t, rho γ (lam k) ≤ 1 := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [prod_range_succ]
    calc (∏ k ∈ range t, rho γ (lam k)) * rho γ (lam t) ≤ 1 * 1 :=
          mul_le_mul ih (rho_le_one γ _ hγ (hl1 t)) (rho_pos γ _ hγ (hl0 t)).le zero_le_one
      _ = 1 := one_mul 1

/-! ## Part C. The best plan for each household -/

/-- A household at or below the equal share does best under the constant plan `lo`. -/
theorem below_best_plan [Nonempty I] (γ lo : ℝ) (lam : ℕ → ℝ) (s0 : I → ℝ) (hγ : 0 ≤ γ)
    (hlo0 : 0 ≤ lo) (hlam : ∀ k, lo ≤ lam k) (i : I)
    (hi : s0 i ≤ 1 / (Fintype.card I : ℝ)) (t : ℕ) :
    planPath γ lam s0 t i ≤ planPath γ (fun _ => lo) s0 t i := by
  have e1 := plan_dev γ lam s0 hγ i t
  have e2 := const_plan γ lo s0 hγ i t
  have hP := prod_lower γ lo lam hγ hlo0 hlam t
  have hd : s0 i - 1 / (Fintype.card I : ℝ) ≤ 0 := by linarith
  have := mul_le_mul_of_nonpos_right hP hd
  linarith

/-- The constant plan `1` keeps shares unchanged. -/
theorem planPath_one (γ : ℝ) (s0 : I → ℝ) (hγ : 0 ≤ γ) (t : ℕ) :
    planPath γ (fun _ => 1) s0 t = s0 := by
  induction t with
  | zero => rfl
  | succ t ih =>
    show issue γ 1 (planPath γ (fun _ => 1) s0 t) = s0
    rw [ih, issue_one γ s0 hγ]

/-- A household at or above the equal share does best under the constant plan `1`. -/
theorem above_best_plan [Nonempty I] (γ : ℝ) (lam : ℕ → ℝ) (s0 : I → ℝ) (hγ : 0 ≤ γ)
    (hl0 : ∀ k, 0 ≤ lam k) (hl1 : ∀ k, lam k ≤ 1) (i : I)
    (hi : 1 / (Fintype.card I : ℝ) ≤ s0 i) (t : ℕ) :
    planPath γ lam s0 t i ≤ planPath γ (fun _ => 1) s0 t i := by
  rw [planPath_one γ s0 hγ t]
  have e1 := plan_dev γ lam s0 hγ i t
  have hP := prod_upper γ lam hγ hl0 hl1 t
  have hP0 : 0 ≤ ∏ k ∈ range t, rho γ (lam k) :=
    prod_nonneg (fun k _ => (rho_pos γ _ hγ (hl0 k)).le)
  have hd : 0 ≤ s0 i - 1 / (Fintype.card I : ℝ) := by linarith
  have := mul_le_of_le_one_left hd hP
  linarith

/-- Discounted sum of a household's shares over dates `1, …, T`. -/
def fwdValue (γ : ℝ) (δ : ℕ → ℝ) (T : ℕ) (lam : ℕ → ℝ) (s0 : I → ℝ) (i : I) : ℝ :=
  ∑ t ∈ range T, δ t * planPath γ lam s0 (t + 1) i

theorem forward_below_best [Nonempty I] (γ lo : ℝ) (δ : ℕ → ℝ) (T : ℕ) (lam : ℕ → ℝ)
    (s0 : I → ℝ) (hγ : 0 ≤ γ) (hlo0 : 0 ≤ lo) (hlam : ∀ k, lo ≤ lam k) (hδ : ∀ t, 0 ≤ δ t)
    (i : I) (hi : s0 i ≤ 1 / (Fintype.card I : ℝ)) :
    fwdValue γ δ T lam s0 i ≤ fwdValue γ δ T (fun _ => lo) s0 i :=
  sum_le_sum fun t _ => mul_le_mul_of_nonneg_left
    (below_best_plan γ lo lam s0 hγ hlo0 hlam i hi (t + 1)) (hδ t)

theorem forward_above_best [Nonempty I] (γ : ℝ) (δ : ℕ → ℝ) (T : ℕ) (lam : ℕ → ℝ)
    (s0 : I → ℝ) (hγ : 0 ≤ γ) (hl0 : ∀ k, 0 ≤ lam k) (hl1 : ∀ k, lam k ≤ 1)
    (hδ : ∀ t, 0 ≤ δ t) (i : I) (hi : 1 / (Fintype.card I : ℝ) ≤ s0 i) :
    fwdValue γ δ T lam s0 i ≤ fwdValue γ δ T (fun _ => 1) s0 i :=
  sum_le_sum fun t _ => mul_le_mul_of_nonneg_left
    (above_best_plan γ lam s0 hγ hl0 hl1 i hi (t + 1)) (hδ t)

theorem fwd_const_gap [Nonempty I] (γ l l' : ℝ) (δ : ℕ → ℝ) (T : ℕ) (s0 : I → ℝ)
    (hγ : 0 ≤ γ) (i : I) :
    fwdValue γ δ T (fun _ => l') s0 i - fwdValue γ δ T (fun _ => l) s0 i
      = (s0 i - 1 / (Fintype.card I : ℝ))
          * ∑ t ∈ range T, δ t * (rho γ l' ^ (t + 1) - rho γ l ^ (t + 1)) := by
  unfold fwdValue
  rw [← sum_sub_distrib, mul_sum]
  refine sum_congr rfl fun t _ => ?_
  rw [const_plan γ l' s0 hγ i, const_plan γ l s0 hγ i]
  ring

/-- **Forward voters vote like one-date voters.** Between constant plans `l < l'` in `[0, 1]`,
with non-negative weights that are positive at some date in the horizon, a household prefers
the lower rule exactly when it starts below the equal share. -/
theorem forward_prefers_lower_iff [Nonempty I] (γ l l' : ℝ) (δ : ℕ → ℝ) (T : ℕ)
    (s0 : I → ℝ) (hγ : 0 < γ) (hl0 : 0 ≤ l) (hll : l < l') (hδ : ∀ t, 0 ≤ δ t)
    (t0 : ℕ) (ht0 : t0 < T) (hδ0 : 0 < δ t0) (i : I) :
    fwdValue γ δ T (fun _ => l') s0 i < fwdValue γ δ T (fun _ => l) s0 i
      ↔ s0 i < 1 / (Fintype.card I : ℝ) := by
  have hgap := fwd_const_gap γ l l' δ T s0 hγ.le i
  have hr0 : 0 ≤ rho γ l := (rho_pos γ l hγ.le hl0).le
  have hrl : rho γ l < rho γ l' := rho_strictMono γ l l' hγ hll
  have hpos : 0 < ∑ t ∈ range T, δ t * (rho γ l' ^ (t + 1) - rho γ l ^ (t + 1)) := by
    refine sum_pos' (fun t _ => mul_nonneg (hδ t) (sub_nonneg.2 (pow_le_pow_left₀ hr0 hrl.le _)))
      ⟨t0, mem_range.2 ht0, mul_pos hδ0 (sub_pos.2 (pow_lt_pow_left₀ hrl hr0 (Nat.succ_ne_zero _)))⟩
  constructor
  · intro h
    by_contra hc
    have : 0 ≤ (s0 i - 1 / (Fintype.card I : ℝ))
        * ∑ t ∈ range T, δ t * (rho γ l' ^ (t + 1) - rho γ l ^ (t + 1)) :=
      mul_nonneg (by linarith [not_lt.1 hc]) hpos.le
    linarith
  · intro h
    have : (s0 i - 1 / (Fintype.card I : ℝ))
        * ∑ t ∈ range T, δ t * (rho γ l' ^ (t + 1) - rho γ l ^ (t + 1)) < 0 :=
      mul_neg_of_neg_of_pos (by linarith) hpos
    linarith

end ForwardVoting

end

#print axioms ForwardVoting.votedRule_le_one
#print axioms ForwardVoting.lo_le_votedRule
#print axioms ForwardVoting.votedPath_simplex
#print axioms ForwardVoting.plan_dev
#print axioms ForwardVoting.planPath_simplex
#print axioms ForwardVoting.const_plan
#print axioms ForwardVoting.rho_mono
#print axioms ForwardVoting.rho_strictMono
#print axioms ForwardVoting.prod_lower
#print axioms ForwardVoting.prod_upper
#print axioms ForwardVoting.below_best_plan
#print axioms ForwardVoting.planPath_one
#print axioms ForwardVoting.above_best_plan
#print axioms ForwardVoting.forward_below_best
#print axioms ForwardVoting.forward_above_best
#print axioms ForwardVoting.fwd_const_gap
#print axioms ForwardVoting.forward_prefers_lower_iff
