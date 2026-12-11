/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import Mathlib
import ForwardVoting

/-!
# Strategic voters gain nothing from voting strategically (Stage 890)

Stage 883 compared constant plans. A strategic voter might instead vote today to steer
tomorrow's vote. Here we prove that this channel is closed, and that today's best vote does not
depend on what the voter expects later.

Weights `w` are fixed. The vote is the Stage 882 rule: `lo` if the households below the equal
share outweigh those above, `1` otherwise.

* `rule_frozen`: under every issuance plan with rules in `[0, ∞)`, the vote at every date equals
  the vote at date 0. Issuance moves every share toward `1/n` but never across it, so nobody
  changes side. Today's vote cannot change tomorrow's.
* `votedPath_const`: the voted path is the constant plan at the date-0 vote.
* `switch_dev`: with rule `a` today and rule `r` at every later date, the share gap from `1/n`
  at date `t + 1` is `ρ(a) ρ(r)^t (s₀ - 1/n)`.
* `today_gap`: the value of voting `1` rather than `lo` today is
  `(ρ(1) - ρ(lo)) (s₀ - 1/n) Σ δ_t ρ(r)^t`.
* `today_prefers_one_iff`: for every future rule `r ≥ 0`, a household strictly prefers `1`
  today exactly when it starts above `1/n`. This is the one-date vote. Sincere voting is a best
  reply, whatever the voter expects others to do later.

**Not claimed.** Weights that change with shares (Stage 882's general `wt`); coalitions that
transfer shares outside the issuance step.
-/

noncomputable section

open scoped BigOperators
open Finset

namespace SincereVoting

open VotedOwnership ForwardVoting

variable {I : Type*} [Fintype I]

/-- **The vote never changes.** -/
theorem rule_frozen [Nonempty I] (γ lo : ℝ) (lam : ℕ → ℝ) (w s0 : I → ℝ) (hγ : 0 ≤ γ)
    (hl0 : ∀ k, 0 ≤ lam k) (t : ℕ) :
    votedRule lo w (planPath γ lam s0 t) = votedRule lo w s0 := by
  induction t with
  | zero => rfl
  | succ t ih =>
    show votedRule lo w (issue γ (lam t) (planPath γ lam s0 t)) = votedRule lo w s0
    rw [votedRule_issue γ (lam t) lo w _ hγ (hl0 t), ih]

/-- **The voted path is the constant plan at the date-0 vote.** -/
theorem votedPath_const [Nonempty I] (γ lo : ℝ) (w s0 : I → ℝ) (hγ : 0 ≤ γ) (hlo0 : 0 ≤ lo)
    (t : ℕ) :
    votedPath γ lo (fun _ => w) s0 t = planPath γ (fun _ => votedRule lo w s0) s0 t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    show issue γ (votedRule lo w (votedPath γ lo (fun _ => w) s0 t)) (votedPath γ lo (fun _ => w) s0 t)
      = issue γ (votedRule lo w s0) (planPath γ (fun _ => votedRule lo w s0) s0 t)
    rw [ih, rule_frozen γ lo _ w s0 hγ (fun _ => votedRule_nonneg lo w s0 hlo0)]

/-- Rule `a` today, rule `r` at every later date. -/
def switch (a r : ℝ) : ℕ → ℝ := fun k => if k = 0 then a else r

theorem switch_dev [Nonempty I] (γ a r : ℝ) (s0 : I → ℝ) (hγ : 0 ≤ γ) (i : I) (t : ℕ) :
    planPath γ (switch a r) s0 (t + 1) i - 1 / (Fintype.card I : ℝ)
      = rho γ a * rho γ r ^ t * (s0 i - 1 / (Fintype.card I : ℝ)) := by
  rw [plan_dev γ _ s0 hγ i (t + 1), prod_range_succ']
  have h1 : ∏ k ∈ range t, rho γ (switch a r (k + 1)) = rho γ r ^ t := by simp [switch]
  have h2 : switch a r 0 = a := by simp [switch]
  rw [h1, h2]
  ring

theorem today_gap [Nonempty I] (γ lo r : ℝ) (δ : ℕ → ℝ) (T : ℕ) (s0 : I → ℝ) (hγ : 0 ≤ γ)
    (i : I) :
    fwdValue γ δ T (switch 1 r) s0 i - fwdValue γ δ T (switch lo r) s0 i
      = (rho γ 1 - rho γ lo) * (s0 i - 1 / (Fintype.card I : ℝ))
          * ∑ t ∈ range T, δ t * rho γ r ^ t := by
  unfold fwdValue
  rw [← sum_sub_distrib, mul_sum]
  refine sum_congr rfl fun t _ => ?_
  have hA := switch_dev γ 1 r s0 hγ i t
  have hB := switch_dev γ lo r s0 hγ i t
  linear_combination δ t * hA - δ t * hB

/-- **Sincere voting is a best reply, whatever is expected later.** -/
theorem today_prefers_one_iff [Nonempty I] (γ lo r : ℝ) (δ : ℕ → ℝ) (T : ℕ) (s0 : I → ℝ)
    (hγ : 0 < γ) (hlo1 : lo < 1) (hr : 0 ≤ r) (hδ : ∀ t, 0 ≤ δ t) (t0 : ℕ) (ht0 : t0 < T)
    (hδ0 : 0 < δ t0) (i : I) :
    fwdValue γ δ T (switch lo r) s0 i < fwdValue γ δ T (switch 1 r) s0 i
      ↔ 1 / (Fintype.card I : ℝ) < s0 i := by
  have hgap := today_gap γ lo r δ T s0 hγ.le i
  have hrho : 0 < rho γ 1 - rho γ lo := sub_pos.2 (rho_strictMono γ lo 1 hγ hlo1)
  have hr0 : 0 < rho γ r := rho_pos γ r hγ.le hr
  have hpos : 0 < ∑ t ∈ range T, δ t * rho γ r ^ t :=
    sum_pos' (fun t _ => mul_nonneg (hδ t) (pow_nonneg hr0.le _))
      ⟨t0, mem_range.2 ht0, mul_pos hδ0 (pow_pos hr0 _)⟩
  have hk : 0 < (rho γ 1 - rho γ lo) * ∑ t ∈ range T, δ t * rho γ r ^ t := mul_pos hrho hpos
  have hgap' : fwdValue γ δ T (switch 1 r) s0 i - fwdValue γ δ T (switch lo r) s0 i
      = (s0 i - 1 / (Fintype.card I : ℝ))
          * ((rho γ 1 - rho γ lo) * ∑ t ∈ range T, δ t * rho γ r ^ t) := by
    rw [hgap]; ring
  constructor
  · intro h
    by_contra hc
    have : (s0 i - 1 / (Fintype.card I : ℝ))
        * ((rho γ 1 - rho γ lo) * ∑ t ∈ range T, δ t * rho γ r ^ t) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (by linarith [not_lt.1 hc]) hk.le
    linarith
  · intro h
    have : 0 < (s0 i - 1 / (Fintype.card I : ℝ))
        * ((rho γ 1 - rho γ lo) * ∑ t ∈ range T, δ t * rho γ r ^ t) :=
      mul_pos (by linarith) hk
    linarith

/-- Below the equal share, the household strictly prefers `lo` today, whatever comes later. -/
theorem today_prefers_lo_iff [Nonempty I] (γ lo r : ℝ) (δ : ℕ → ℝ) (T : ℕ) (s0 : I → ℝ)
    (hγ : 0 < γ) (hlo1 : lo < 1) (hr : 0 ≤ r) (hδ : ∀ t, 0 ≤ δ t) (t0 : ℕ) (ht0 : t0 < T)
    (hδ0 : 0 < δ t0) (i : I) :
    fwdValue γ δ T (switch 1 r) s0 i < fwdValue γ δ T (switch lo r) s0 i
      ↔ s0 i < 1 / (Fintype.card I : ℝ) := by
  have hgap := today_gap γ lo r δ T s0 hγ.le i
  have hrho : 0 < rho γ 1 - rho γ lo := sub_pos.2 (rho_strictMono γ lo 1 hγ hlo1)
  have hr0 : 0 < rho γ r := rho_pos γ r hγ.le hr
  have hpos : 0 < ∑ t ∈ range T, δ t * rho γ r ^ t :=
    sum_pos' (fun t _ => mul_nonneg (hδ t) (pow_nonneg hr0.le _))
      ⟨t0, mem_range.2 ht0, mul_pos hδ0 (pow_pos hr0 _)⟩
  have hk : 0 < (rho γ 1 - rho γ lo) * ∑ t ∈ range T, δ t * rho γ r ^ t := mul_pos hrho hpos
  have hgap' : fwdValue γ δ T (switch 1 r) s0 i - fwdValue γ δ T (switch lo r) s0 i
      = (s0 i - 1 / (Fintype.card I : ℝ))
          * ((rho γ 1 - rho γ lo) * ∑ t ∈ range T, δ t * rho γ r ^ t) := by
    rw [hgap]; ring
  constructor
  · intro h
    by_contra hc
    have : 0 ≤ (s0 i - 1 / (Fintype.card I : ℝ))
        * ((rho γ 1 - rho γ lo) * ∑ t ∈ range T, δ t * rho γ r ^ t) :=
      mul_nonneg (by linarith [not_lt.1 hc]) hk.le
    linarith
  · intro h
    have : (s0 i - 1 / (Fintype.card I : ℝ))
        * ((rho γ 1 - rho γ lo) * ∑ t ∈ range T, δ t * rho γ r ^ t) < 0 :=
      mul_neg_of_neg_of_pos (by linarith) hk
    linarith

end SincereVoting

end

#print axioms SincereVoting.rule_frozen
#print axioms SincereVoting.votedPath_const
#print axioms SincereVoting.switch_dev
#print axioms SincereVoting.today_gap
#print axioms SincereVoting.today_prefers_one_iff
#print axioms SincereVoting.today_prefers_lo_iff
