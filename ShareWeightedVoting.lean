/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import Mathlib
import VotedOwnership

/-!
# One share, one vote: the voted rule still never changes (Stage 891)

Stage 890 fixed the voting weights. Here each household votes with its current share, so the
weights move with the shares. This is Stage 882's `votedPath` with `wt s = s`.

* `above_shrinks`, `below_grows`: under any issuance rule in `[0,1]`, the share weight above the
  equal share does not rise and the weight below does not fall. Issuance moves shares toward
  `1/n` and nobody crosses it.
* `step_frozen`: one step of the share-weighted voted path keeps the vote. If the vote was `1`,
  nothing moves (pro-rata issuance leaves shares unchanged). If it was `lo`, the side that won
  grows and the side that lost shrinks.
* `share_rule_frozen`: along the whole share-weighted voted path, the vote at every date is the
  date-0 vote.

So under share-weighted voting too, today's vote cannot steer later votes.

**Not claimed.** Other share-dependent weights, for example concave or capped votes.
-/

noncomputable section

open scoped BigOperators
open Finset

namespace ShareWeightedVoting

open VotedOwnership

variable {I : Type*} [Fintype I]

theorem above_shrinks [Nonempty I] (γ lam : ℝ) (s : I → ℝ) (hγ : 0 ≤ γ) (hl0 : 0 ≤ lam)
    (hl1 : lam ≤ 1) : above (issue γ lam s) (issue γ lam s) ≤ above s s := by
  rw [above_issue γ lam _ s hγ hl0]
  unfold above
  refine sum_le_sum fun h hh => ?_
  have hA := (mem_filter.1 hh).2
  have e := issue_dev γ lam s h hγ
  have hr := rho_le_one γ lam hγ hl1
  have : rho γ lam * (s h - 1 / (Fintype.card I : ℝ)) ≤ s h - 1 / (Fintype.card I : ℝ) :=
    mul_le_of_le_one_left (by linarith) hr
  linarith

theorem below_grows [Nonempty I] (γ lam : ℝ) (s : I → ℝ) (hγ : 0 ≤ γ) (hl0 : 0 ≤ lam)
    (hl1 : lam ≤ 1) : below s s ≤ below (issue γ lam s) (issue γ lam s) := by
  rw [below_issue γ lam _ s hγ hl0]
  unfold below
  refine sum_le_sum fun h hh => ?_
  have hB := (mem_filter.1 hh).2
  have e := issue_dev γ lam s h hγ
  have hr := rho_le_one γ lam hγ hl1
  have hr0 := (rho_pos γ lam hγ hl0).le
  have : rho γ lam * (s h - 1 / (Fintype.card I : ℝ)) ≥ s h - 1 / (Fintype.card I : ℝ) := by
    nlinarith [mul_nonneg (sub_nonneg.2 hr) (sub_nonneg.2 hB.le)]
  linarith

/-- **One step keeps the share-weighted vote.** -/
theorem step_frozen [Nonempty I] (γ lo : ℝ) (s : I → ℝ) (hγ : 0 ≤ γ) (hlo0 : 0 ≤ lo)
    (hlo1 : lo ≤ 1) :
    votedRule lo (issue γ (votedRule lo s s) s) (issue γ (votedRule lo s s) s)
      = votedRule lo s s := by
  by_cases h : above s s < below s s
  · have hr : votedRule lo s s = lo := by unfold votedRule; simp [h]
    rw [hr]
    have h1 := above_shrinks γ lo s hγ hlo0 hlo1
    have h2 := below_grows γ lo s hγ hlo0 hlo1
    have h3 : above (issue γ lo s) (issue γ lo s) < below (issue γ lo s) (issue γ lo s) := by
      linarith
    unfold votedRule; simp [h3]
  · have hr : votedRule lo s s = 1 := by unfold votedRule; simp [h]
    rw [hr, issue_one γ s hγ]
    exact hr

/-- **The share-weighted vote never changes.** -/
theorem share_rule_frozen [Nonempty I] (γ lo : ℝ) (s0 : I → ℝ) (hγ : 0 ≤ γ) (hlo0 : 0 ≤ lo)
    (hlo1 : lo ≤ 1) (t : ℕ) :
    votedRule lo (votedPath γ lo (fun s => s) s0 t) (votedPath γ lo (fun s => s) s0 t)
      = votedRule lo s0 s0 := by
  induction t with
  | zero => rfl
  | succ t ih =>
    show votedRule lo
        (issue γ (votedRule lo (votedPath γ lo (fun s => s) s0 t) (votedPath γ lo (fun s => s) s0 t))
          (votedPath γ lo (fun s => s) s0 t))
        (issue γ (votedRule lo (votedPath γ lo (fun s => s) s0 t) (votedPath γ lo (fun s => s) s0 t))
          (votedPath γ lo (fun s => s) s0 t)) = votedRule lo s0 s0
    rw [step_frozen γ lo _ hγ hlo0 hlo1, ih]

end ShareWeightedVoting

end

#print axioms ShareWeightedVoting.above_shrinks
#print axioms ShareWeightedVoting.below_grows
#print axioms ShareWeightedVoting.step_frozen
#print axioms ShareWeightedVoting.share_rule_frozen
