/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import Mathlib

/-!
# Many households (Stage 931)

Stages 909 and 928 give closed forms that depend on the number of households `n`. This stage
asks what happens as `n` grows.

* `holder_share_falls`, `holder_share_limit`: the holder's fraction of consumption,
  `α + (1 - α) / n` (Stage 928), falls as `n` rises and tends to `α`, the capital share.
* `saver_share_limit`: the single saver's ownership share,
  `((1 + λ γ) + (1 - λ) γ / n) / (1 + γ)` (Stage 909), tends to `(1 + λ γ) / (1 + γ)`.
* `floor_limit`: the floor `(1 - λ) γ / n / (1 + γ)` held by each other household tends to `0`.

So in a large economy the holder keeps a fixed fraction of consumption and of ownership, while
each other household's floor shrinks toward zero. The floor protects every household from
vanishing at any finite `n`. Its size per household does not survive a large `n`.

**Not claimed here.** Anything about economies with infinitely many households.
-/

noncomputable section
open Filter Topology

namespace LargeEconomy

theorem holder_share_falls (α n m : ℝ) (hα1 : α < 1) (hn : 0 < n) (hnm : n < m) :
    α + (1 - α) / m < α + (1 - α) / n := by
  have := div_lt_div_of_pos_left (by linarith : (0 : ℝ) < 1 - α) hn hnm
  linarith

theorem holder_share_limit (α : ℝ) :
    Tendsto (fun n : ℕ => α + (1 - α) / (n : ℝ)) atTop (𝓝 α) := by
  have h : Tendsto (fun n : ℕ => α + (1 - α) / (n : ℝ)) atTop (𝓝 (α + 0)) :=
    tendsto_const_nhds.add (tendsto_const_div_atTop_nhds_zero_nat _)
  rwa [add_zero] at h

theorem saver_share_limit (γ lam : ℝ) :
    Tendsto (fun n : ℕ => ((1 + lam * γ) + (1 - lam) * γ / (n : ℝ)) / (1 + γ)) atTop
      (𝓝 ((1 + lam * γ) / (1 + γ))) := by
  have h : Tendsto (fun n : ℕ => (1 + lam * γ) + (1 - lam) * γ / (n : ℝ)) atTop
      (𝓝 ((1 + lam * γ) + 0)) :=
    tendsto_const_nhds.add (tendsto_const_div_atTop_nhds_zero_nat _)
  rw [add_zero] at h
  exact h.div_const _

theorem floor_limit (γ lam : ℝ) :
    Tendsto (fun n : ℕ => (1 - lam) * γ / (n : ℝ) / (1 + γ)) atTop (𝓝 0) := by
  have h : Tendsto (fun n : ℕ => (1 - lam) * γ / (n : ℝ)) atTop (𝓝 0) :=
    tendsto_const_div_atTop_nhds_zero_nat _
  have h2 := h.div_const (1 + γ)
  rwa [zero_div] at h2

end LargeEconomy

#print axioms LargeEconomy.holder_share_falls
#print axioms LargeEconomy.holder_share_limit
#print axioms LargeEconomy.saver_share_limit
#print axioms LargeEconomy.floor_limit
