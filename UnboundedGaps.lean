import IntermittentContrib

/-! Stage 639 (draft): intermittent contributors with UNBOUNDED gaps between contributions.

Stage 610 gave a uniform share floor when every `K`-period window contains a contribution of at least `ε`, and left
unbounded gaps OPEN. Both directions are settled here.

(i)  `gap_floor` (any returns in `[g_min, ·]`, any contributions, every path): if the household contributed at least
     `ε` at time `s`, then at every later time `t > s` its share is at least `(ε / D) (g_min / D)^(t − 1 − s)`.
     The floor depends only on the time since the LAST contribution; the household is never wiped out, and each
     contribution restores the share to at least `ε / D`.
(ii) `no_uniform_floor` (sharpness): two households, equal returns `g = 1`, the other contributes `1` every period.
     In each period without a contribution the intermittent share exactly halves (`halve`). So after an idle stretch
     of `G` periods its share is at most `2^(−G)` (`gap_decay`), and if the idle stretches are unbounded the share
     falls below every `δ > 0` (`no_uniform_floor`), however often the household contributes in between.

With 610 (bounded gaps ⇒ uniform floor) this is the complete answer: a uniform floor needs bounded gaps in general,
and with unbounded gaps the floor is the explicit gap-dependent one of (i). CLOSED.
Status: PROVED ON PAPER, Lean draft not yet compiled. -/
noncomputable section
open scoped BigOperators
open Finset

namespace UnboundedGaps
open ShareDynamics IntermittentContrib

variable {Hh : Type*} [Fintype Hh]

/-- (i) The gap-dependent floor, on every path. -/
theorem gap_floor {x : ℕ → Hh → ℝ} {g e : ℕ → Hh → ℝ} (hx : ∀ t h, 0 ≤ x t h)
    (hx1 : ∀ t, ∑ k, x t k = 1) (he : ∀ t h, 0 ≤ e t h) {gmin D ε : ℝ} (hgmin : 0 < gmin)
    (hg : ∀ t h, gmin ≤ g t h) (hD : ∀ t, ∑ k, g t k + ∑ k, e t k ≤ D) (hgD : gmin ≤ D) (hε : 0 < ε)
    (hnext : ∀ t, x (t + 1) = next (x t) (g t) (e t)) {h : Hh} {s : ℕ} (hs : ε ≤ e s h) :
    ∀ i, ε / D * (gmin / D) ^ i ≤ x (s + 1 + i) h := by
  have hD0 : 0 < D := hgmin.trans_le hgD
  have hρ0 : 0 ≤ gmin / D := div_nonneg hgmin.le hD0.le
  have hstep : ∀ r, x r h * (gmin / D) ≤ x (r + 1) h := fun r => by
    rw [hnext r]
    refine le_trans ?_ (step_lower (hx r) (hx1 r) (he r) hgmin (hg r) (hD r) h)
    rw [mul_div_assoc']
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (hg r h) (hx r h)) hD0.le
  intro i
  induction i with
  | zero =>
    rw [pow_zero, mul_one, add_zero, hnext s]
    exact contrib_floor (hx s) (hx1 s) (he s) hgmin (hg s) (hD s) hε hs
  | succ i ih =>
    rw [pow_succ, ← mul_assoc, ← add_assoc]
    exact (mul_le_mul_of_nonneg_right ih hρ0).trans (hstep _)

/-! (ii) The two-household example. Household `0` contributes `c t ≥ 0`, household `1` contributes `1`,
both returns are `1`. -/

/-- Contributions in the example. -/
def ex (c : ℕ → ℝ) (t : ℕ) : Fin 2 → ℝ := fun j => if j = 0 then c t else 1

/-- An idle period halves household `0`'s share. -/
theorem halve {x : Fin 2 → ℝ} (hx1 : ∑ k, x k = 1) {c : ℝ} (hc : c = 0) :
    next x (fun _ => 1) (fun j => if j = 0 then c else 1) 0 = x 0 / 2 := by
  have hs : x 0 + x 1 = 1 := by simpa [Fin.sum_univ_two] using hx1
  unfold next raw
  simp only [Fin.sum_univ_two, mul_one, hc, if_pos rfl, if_neg (by decide : (1 : Fin 2) ≠ 0), ite_true, if_true]
  rw [show x 0 + 0 + (x 1 + 1) = 2 by linarith, add_zero]

/-- After `G` idle periods the share is at most `2^(−G)`. -/
theorem gap_decay {x : ℕ → Fin 2 → ℝ} {c : ℕ → ℝ} (hx : ∀ t h, 0 ≤ x t h) (hx1 : ∀ t, ∑ k, x t k = 1)
    (hnext : ∀ t, x (t + 1) = next (x t) (fun _ => 1) (ex c t)) {s G : ℕ}
    (hidle : ∀ i, i < G → c (s + i) = 0) : x (s + G) 0 ≤ (1 / 2 : ℝ) ^ G := by
  induction G with
  | zero =>
    rw [pow_zero, add_zero]
    have := single_le_sum (f := fun k => x s k) (fun k _ => hx s k) (mem_univ 0)
    rw [hx1 s] at this
    exact this
  | succ G ih =>
    have ih' := ih fun i hi => hidle i (by omega)
    rw [← add_assoc, hnext]
    unfold ex
    rw [halve (hx1 (s + G)) (hidle G (by omega)), pow_succ]
    linarith

/-- (ii) Unbounded idle stretches: no uniform floor. -/
theorem no_uniform_floor {x : ℕ → Fin 2 → ℝ} {c : ℕ → ℝ} (hx : ∀ t h, 0 ≤ x t h)
    (hx1 : ∀ t, ∑ k, x t k = 1) (hnext : ∀ t, x (t + 1) = next (x t) (fun _ => 1) (ex c t))
    (hgaps : ∀ G : ℕ, ∃ s, ∀ i, i < G → c (s + i) = 0) :
    ∀ δ : ℝ, 0 < δ → ∃ t, x t 0 < δ := by
  intro δ hδ
  obtain ⟨G, hG⟩ := exists_pow_lt_of_lt_one hδ (by norm_num : (1 / 2 : ℝ) < 1)
  obtain ⟨s, hs⟩ := hgaps G
  exact ⟨s + G, (gap_decay hx hx1 hnext hs).trans_lt hG⟩

/-- In the example a contribution of `ε` restores at least `ε / (2 + ε)`: the share recurs above a floor at
contribution times while dipping below every level in between. -/
theorem restore {x : Fin 2 → ℝ} (hx : ∀ h, 0 ≤ x h) (hx1 : ∑ k, x k = 1) {ε : ℝ} (hε : 0 < ε) :
    ε / (2 + ε) ≤ next x (fun _ => 1) (fun j => if j = 0 then ε else 1) 0 := by
  have hs : x 0 + x 1 = 1 := by simpa [Fin.sum_univ_two] using hx1
  unfold next raw
  simp only [Fin.sum_univ_two, mul_one, if_pos rfl, if_neg (by decide : (1 : Fin 2) ≠ 0), ite_true, if_true]
  rw [show x 0 + ε + (x 1 + 1) = 2 + ε by linarith]
  exact div_le_div_of_nonneg_right (by linarith [hx 0]) (by linarith)

end UnboundedGaps

end

#print axioms UnboundedGaps.gap_floor
#print axioms UnboundedGaps.gap_decay
#print axioms UnboundedGaps.no_uniform_floor
#print axioms UnboundedGaps.restore
