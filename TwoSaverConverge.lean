/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import Mathlib
import TwoSaverMonotone
import TwoSaverUnique

/-!
# The two-saver share path reaches the unique split from any start (Stage 964)

Two households save the fractions `κ₁, κ₂ > 0`. New issuance grows the share base by `γ > 0`, and
the part `1 - λ > 0` of it is shared equally.

* `limit_fixed`: if the share path converges, its limit is a fixed point of `g`.
* `converges`: from every starting share `x₀ ∈ [0, 1]`, the share path converges to the unique
  split `x*` of Stages 961 and 962.
* `converges_frugal`: if `κ₂ < κ₁`, the share of household 1 converges to a limit strictly
  between `1/2` and `1`.

The argument: `g` is increasing (Stage 963), so the path moves one way and stays in `[0, 1]`. A
bounded monotone path converges. Its limit is a fixed point by continuity, and the fixed point is
unique by Stage 962.

**Not claimed here.** A rate of convergence, and the case of three or more savers.
-/

noncomputable section
open Set Filter Topology

namespace TwoSaverConverge
open TwoSaverSplit TwoSaverUnique TwoSaverMonotone

variable {κ₁ κ₂ γ lam : ℝ}

theorem limit_fixed (h1 : 0 < κ₁) (h2 : 0 < κ₂) (x0 L : ℝ) (hL : L ∈ Icc (0 : ℝ) 1)
    (h : Tendsto (gpath κ₁ κ₂ γ lam x0) atTop (𝓝 L)) : g κ₁ κ₂ γ lam L = L := by
  have hs : Tendsto (fun t => gpath κ₁ κ₂ γ lam x0 (t + 1)) atTop (𝓝 L) :=
    h.comp (tendsto_add_atTop_nat 1)
  have hg : Tendsto (fun t => g κ₁ κ₂ γ lam (gpath κ₁ κ₂ γ lam x0 t)) atTop
      (𝓝 (g κ₁ κ₂ γ lam L)) := (g_cont h1 h2 L hL).tendsto.comp h
  exact tendsto_nhds_unique hg hs

theorem converges (h1 : 0 < κ₁) (h2 : 0 < κ₂) (hγ : 0 < γ) (hl0 : 0 ≤ lam) (hl1 : lam < 1)
    (xs : ℝ) (hxs : xs ∈ Icc (0 : ℝ) 1) (hfix : g κ₁ κ₂ γ lam xs = xs)
    (x0 : ℝ) (hx0 : x0 ∈ Icc (0 : ℝ) 1) :
    Tendsto (gpath κ₁ κ₂ γ lam x0) atTop (𝓝 xs) := by
  have hmem := path_mem h1 h2 hγ.le hl0 hl1.le x0 hx0
  rcases le_total x0 (g κ₁ κ₂ γ lam x0) with hup | hdn
  · have hm := path_up h1 h2 hγ.le hl0 hl1.le x0 hx0 hup
    have hb : BddAbove (range (gpath κ₁ κ₂ γ lam x0)) :=
      ⟨1, by rintro _ ⟨t, rfl⟩; exact (hmem t).2⟩
    have ht := tendsto_atTop_ciSup hm hb
    have hL : (⨆ t, gpath κ₁ κ₂ γ lam x0 t) ∈ Icc (0 : ℝ) 1 :=
      ⟨(hmem 0).1.trans (le_ciSup hb 0), ciSup_le (fun t => (hmem t).2)⟩
    have hf := limit_fixed h1 h2 x0 _ hL ht
    rw [unique κ₁ κ₂ γ lam _ xs h1 h2 hγ hl1 hL hxs hf hfix] at ht
    exact ht
  · have hm := path_down h1 h2 hγ.le hl0 hl1.le x0 hx0 hdn
    have hb : BddBelow (range (gpath κ₁ κ₂ γ lam x0)) :=
      ⟨0, by rintro _ ⟨t, rfl⟩; exact (hmem t).1⟩
    have ht := tendsto_atTop_ciInf hm hb
    have hL : (⨅ t, gpath κ₁ κ₂ γ lam x0 t) ∈ Icc (0 : ℝ) 1 :=
      ⟨le_ciInf (fun t => (hmem t).1), (ciInf_le hb 0).trans (hmem 0).2⟩
    have hf := limit_fixed h1 h2 x0 _ hL ht
    rw [unique κ₁ κ₂ γ lam _ xs h1 h2 hγ hl1 hL hxs hf hfix] at ht
    exact ht

theorem converges_frugal (h2 : 0 < κ₂) (h21 : κ₂ < κ₁) (hγ : 0 < γ) (hl0 : 0 ≤ lam)
    (hl1 : lam < 1) (x0 : ℝ) (hx0 : x0 ∈ Icc (0 : ℝ) 1) :
    ∃ xs, 1 / 2 < xs ∧ xs < 1 ∧ Tendsto (gpath κ₁ κ₂ γ lam x0) atTop (𝓝 xs) := by
  obtain ⟨xs, hlo, hhi, hfix⟩ := exists_split_strict κ₁ κ₂ γ lam h2 h21 hγ hl1 hl0
  exact ⟨xs, hlo, hhi, converges (h2.trans h21) h2 hγ hl0 hl1 xs
    ⟨by linarith, hhi.le⟩ hfix x0 hx0⟩

end TwoSaverConverge

#print axioms TwoSaverConverge.limit_fixed
#print axioms TwoSaverConverge.converges
#print axioms TwoSaverConverge.converges_frugal
