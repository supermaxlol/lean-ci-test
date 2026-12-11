/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import Mathlib
import SolowStep

/-!
# Partial depreciation: convergence from any start (Stage 952)

Iterate the map of Stage 951, `K_{t+1} = s A K_t^α + (1 - δ) K_t`, from any `K_0 > 0`.

* `up`: from below the rest stock, the path rises and stays below it.
* `down`: from above, the path falls and stays above it.
* `converges`: from every `K_0 > 0`, `K_t → K_s = (s A / δ)^(1/(1-α))`.

The proof is monotone and bounded, then the limit is a rest point, and `K_s` is the only positive
rest point (Stage 951, `grow` and `shrink`).

**Not claimed here.** That the fixed share `s` is optimal. With `δ < 1` the optimal policy has no
closed form; its convergence is open. With `s = α β` and `δ = 1` this is the optimal path of
Stages 945 to 948.
-/

noncomputable section
open Filter Topology

namespace SolowConverge
open SolowStep

def sp (α A δ s K0 : ℝ) : ℕ → ℝ
  | 0 => K0
  | t + 1 => fs α A δ s (sp α A δ s K0 t)

variable {α A δ s : ℝ}

theorem up (hα : 0 < α) (hα1 : α < 1) (hA : 0 < A) (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hs : 0 < s)
    (K0 : ℝ) (hK0 : 0 < K0) (hle : K0 ≤ kss α A δ s) :
    ∀ t, 0 < sp α A δ s K0 t ∧ sp α A δ s K0 t ≤ kss α A δ s ∧
      sp α A δ s K0 t ≤ sp α A δ s K0 (t + 1) := by
  have step : ∀ K, 0 < K → K ≤ kss α A δ s → K ≤ fs α A δ s K := fun K hK hk => by
    rcases hk.lt_or_eq with h | h
    · exact (grow hα1 hA hδ hs K hK h).le
    · rw [h, fixed hα1 hA hδ hs]
  intro t
  induction t with
  | zero => exact ⟨hK0, hle, step K0 hK0 hle⟩
  | succ t ih =>
    obtain ⟨p, b, m⟩ := ih
    have p' : 0 < sp α A δ s K0 (t + 1) := lt_of_lt_of_le p m
    have b' : sp α A δ s K0 (t + 1) ≤ kss α A δ s := by
      show fs α A δ s (sp α A δ s K0 t) ≤ _
      calc fs α A δ s (sp α A δ s K0 t) ≤ fs α A δ s (kss α A δ s) :=
            mono hα hA hδ1 hs _ _ p b
        _ = kss α A δ s := fixed hα1 hA hδ hs
    exact ⟨p', b', step _ p' b'⟩

theorem down (hα : 0 < α) (hα1 : α < 1) (hA : 0 < A) (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hs : 0 < s)
    (K0 : ℝ) (hge : kss α A δ s ≤ K0) :
    ∀ t, kss α A δ s ≤ sp α A δ s K0 t ∧ sp α A δ s K0 (t + 1) ≤ sp α A δ s K0 t := by
  have hk := kss_pos (α := α) hA hδ hs
  have step : ∀ K, kss α A δ s ≤ K → fs α A δ s K ≤ K := fun K hK => by
    rcases hK.lt_or_eq with h | h
    · exact (shrink hα1 hA hδ hs K h).le
    · rw [← h, fixed hα1 hA hδ hs]
  intro t
  induction t with
  | zero => exact ⟨hge, step K0 hge⟩
  | succ t ih =>
    obtain ⟨b, m⟩ := ih
    have b' : kss α A δ s ≤ sp α A δ s K0 (t + 1) := by
      show _ ≤ fs α A δ s (sp α A δ s K0 t)
      calc kss α A δ s = fs α A δ s (kss α A δ s) := (fixed hα1 hA hδ hs).symm
        _ ≤ fs α A δ s (sp α A δ s K0 t) := mono hα hA hδ1 hs _ _ hk b
    exact ⟨b', step _ b'⟩

theorem limit_fixed (_hα : 0 < α) (K0 L : ℝ) (hL : 0 < L)
    (h : Tendsto (sp α A δ s K0) atTop (𝓝 L)) : fs α A δ s L = L := by
  have h2 : Tendsto (fun t => fs α A δ s (sp α A δ s K0 t)) atTop (𝓝 (fs α A δ s L)) := by
    unfold fs
    exact ((h.rpow_const (Or.inl hL.ne')).const_mul (s * A)).add (h.const_mul (1 - δ))
  have h3 : Tendsto (fun t => fs α A δ s (sp α A δ s K0 t)) atTop (𝓝 L) :=
    h.comp (tendsto_add_atTop_nat 1)
  exact tendsto_nhds_unique h2 h3

theorem converges (hα : 0 < α) (hα1 : α < 1) (hA : 0 < A) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hs : 0 < s) (K0 : ℝ) (hK0 : 0 < K0) :
    Tendsto (sp α A δ s K0) atTop (𝓝 (kss α A δ s)) := by
  have hk := kss_pos (α := α) hA hδ hs
  rcases le_total K0 (kss α A δ s) with hle | hge
  · have hu := up hα hα1 hA hδ hδ1 hs K0 hK0 hle
    have hmono : Monotone (sp α A δ s K0) := monotone_nat_of_le_succ (fun t => (hu t).2.2)
    have hbdd : BddAbove (Set.range (sp α A δ s K0)) :=
      ⟨kss α A δ s, by rintro _ ⟨t, rfl⟩; exact (hu t).2.1⟩
    have h := tendsto_atTop_ciSup hmono hbdd
    set L := ⨆ t, sp α A δ s K0 t
    have hL0 : K0 ≤ L := le_ciSup hbdd 0
    have hLk : L ≤ kss α A δ s := ciSup_le (fun t => (hu t).2.1)
    have hL : 0 < L := lt_of_lt_of_le hK0 hL0
    have hfix := limit_fixed hα K0 L hL h
    have : L = kss α A δ s := by
      rcases hLk.lt_or_eq with hlt | heq
      · have := grow hα1 hA hδ hs L hL hlt
        linarith
      · exact heq
    rwa [this] at h
  · have hd := down hα hα1 hA hδ hδ1 hs K0 hge
    have hanti : Antitone (sp α A δ s K0) := antitone_nat_of_succ_le (fun t => (hd t).2)
    have hbdd : BddBelow (Set.range (sp α A δ s K0)) :=
      ⟨kss α A δ s, by rintro _ ⟨t, rfl⟩; exact (hd t).1⟩
    have h := tendsto_atTop_ciInf hanti hbdd
    set L := ⨅ t, sp α A δ s K0 t
    have hLk : kss α A δ s ≤ L := le_ciInf (fun t => (hd t).1)
    have hL : 0 < L := lt_of_lt_of_le hk hLk
    have hfix := limit_fixed hα K0 L hL h
    have : L = kss α A δ s := by
      rcases hLk.lt_or_eq with hlt | heq
      · have := shrink hα1 hA hδ hs L hlt
        linarith
      · exact heq.symm
    rwa [this] at h

end SolowConverge

#print axioms SolowConverge.up
#print axioms SolowConverge.down
#print axioms SolowConverge.limit_fixed
#print axioms SolowConverge.converges
