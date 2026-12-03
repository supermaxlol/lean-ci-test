import RandomContrib

/-! Stage 610 (draft): households that contribute only some of the time.

Stage 607 (`RandomContrib.floor`) gives a contributor a share floor in the period after each contribution. Here the
household contributes only intermittently: at least `ε` in every window of `K` consecutive periods, with returns
`g ∈ [g_min, ·]`, `g_min > 0`, and `∑ g + ∑ e ≤ D` in every period. Nothing is assumed about the returns beyond these
bounds: they may be random, correlated, or chosen by an adversary.

(i)   `step_lower`: in any period, a share falls by at most the factor `g_min / D`:
      `x' h ≥ x h · g h / D`.
(ii)  `contrib_floor`: after a contribution of at least `ε`, the share is at least `ε / D`.
(iii) `intermittent_floor`: from period `K` on, the share never falls below `(ε / D) · (g_min / D)^(K−1)`, on every
      path.

So intermittent contributors are never squeezed out, however the returns fall, provided the gaps between their
contributions are bounded. A household whose gaps grow without bound has no such guarantee. With stage 607 (iii)
(a household that never contributes vanishes against a higher expected log return), this leaves only the case of
unbounded gaps between contributions, which depends on how fast the gaps grow, and is not treated here.
Status: PROVED ON PAPER, Lean draft not yet compiled. -/
noncomputable section
open scoped BigOperators
open Finset

namespace IntermittentContrib
open OwnershipDynamics

variable {Hh : Type*} [Fintype Hh]

theorem raw_sum_le {x g e : Hh → ℝ} (hx : ∀ h, 0 ≤ x h) (hx1 : ∑ k, x k = 1) (hg : ∀ h, 0 ≤ g h) :
    ∑ k, raw x g e k ≤ ∑ k, g k + ∑ k, e k := by
  have hxk : ∀ k, x k ≤ 1 := fun k => by
    rw [← hx1]; exact single_le_sum (fun j _ => hx j) (mem_univ k)
  unfold raw
  rw [sum_add_distrib]
  have : ∑ k, x k * g k ≤ ∑ k, g k :=
    sum_le_sum fun k _ => by nlinarith [hxk k, hx k, hg k]
  linarith

theorem raw_sum_pos {x g e : Hh → ℝ} (hx : ∀ h, 0 ≤ x h) (hx1 : ∑ k, x k = 1) (he : ∀ h, 0 ≤ e h)
    {gmin : ℝ} (hgmin : 0 < gmin) (hg : ∀ h, gmin ≤ g h) : 0 < ∑ k, raw x g e k := by
  have h1 : gmin ≤ ∑ k, x k * g k := by
    calc gmin = ∑ k, x k * gmin := by rw [← sum_mul, hx1, one_mul]
      _ ≤ ∑ k, x k * g k := sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (hg k) (hx k)
  have h2 : ∑ k, x k * g k ≤ ∑ k, raw x g e k := sum_le_sum fun k _ => by unfold raw; linarith [he k]
  linarith

/-- (i) One period costs a share at most the factor `g h / D`. -/
theorem step_lower {x g e : Hh → ℝ} (hx : ∀ h, 0 ≤ x h) (hx1 : ∑ k, x k = 1) (he : ∀ h, 0 ≤ e h)
    {gmin D : ℝ} (hgmin : 0 < gmin) (hg : ∀ h, gmin ≤ g h) (hD : ∑ k, g k + ∑ k, e k ≤ D) (h : Hh) :
    x h * g h / D ≤ next x g e h := by
  have hg0 : ∀ k, 0 ≤ g k := fun k => hgmin.le.trans (hg k)
  have hpos := raw_sum_pos hx hx1 he hgmin hg
  have hsum := (raw_sum_le (e := e) hx hx1 hg0).trans hD
  have hrh : x h * g h ≤ raw x g e h := by unfold raw; linarith [he h]
  unfold next
  calc x h * g h / D ≤ x h * g h / ∑ k, raw x g e k :=
        div_le_div_of_nonneg_left (mul_nonneg (hx h) (hg0 h)) hpos hsum
    _ ≤ raw x g e h / ∑ k, raw x g e k := div_le_div_of_nonneg_right hrh hpos.le

/-- (ii) A contribution of at least `ε` lifts the share to at least `ε / D`. -/
theorem contrib_floor {x g e : Hh → ℝ} (hx : ∀ h, 0 ≤ x h) (hx1 : ∑ k, x k = 1) (he : ∀ h, 0 ≤ e h)
    {gmin D ε : ℝ} (hgmin : 0 < gmin) (hg : ∀ h, gmin ≤ g h) (hD : ∑ k, g k + ∑ k, e k ≤ D) {h : Hh}
    (hε : 0 < ε) (heh : ε ≤ e h) : ε / D ≤ next x g e h := by
  have hg0 : ∀ k, 0 ≤ g k := fun k => hgmin.le.trans (hg k)
  have hpos := raw_sum_pos hx hx1 he hgmin hg
  have hsum := (raw_sum_le (e := e) hx hx1 hg0).trans hD
  have hrh : ε ≤ raw x g e h := by unfold raw; nlinarith [hx h, hg0 h]
  unfold next
  calc ε / D ≤ ε / ∑ k, raw x g e k := div_le_div_of_nonneg_left hε.le hpos hsum
    _ ≤ raw x g e h / ∑ k, raw x g e k := div_le_div_of_nonneg_right hrh hpos.le

/-- (iii) Bounded gaps between contributions give a uniform share floor on every path. -/
theorem intermittent_floor {x : ℕ → Hh → ℝ} {g e : ℕ → Hh → ℝ} (hx : ∀ t h, 0 ≤ x t h)
    (hx1 : ∀ t, ∑ k, x t k = 1) (he : ∀ t h, 0 ≤ e t h) {gmin D ε : ℝ} (hgmin : 0 < gmin)
    (hg : ∀ t h, gmin ≤ g t h) (hD : ∀ t, ∑ k, g t k + ∑ k, e t k ≤ D) (hgD : gmin ≤ D) (hε : 0 < ε)
    (hnext : ∀ t, x (t + 1) = next (x t) (g t) (e t)) {h : Hh} {K : ℕ}
    (hwin : ∀ t, ∃ j, j < K ∧ ε ≤ e (t + j) h) :
    ∀ t, ε / D * (gmin / D) ^ (K - 1) ≤ x (t + K) h := by
  have hD0 : 0 < D := hgmin.trans_le hgD
  have hρ0 : 0 ≤ gmin / D := div_nonneg hgmin.le hD0.le
  have hρ1 : gmin / D ≤ 1 := (div_le_one hD0).2 hgD
  -- one period without help costs at most the factor `gmin / D`
  have hstep : ∀ s, x s h * (gmin / D) ≤ x (s + 1) h := fun s => by
    rw [hnext s]
    refine le_trans ?_ (step_lower (hx s) (hx1 s) (he s) hgmin (hg s) (hD s) h)
    rw [mul_div_assoc']
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (hg s h) (hx s h)) hD0.le
  -- after a contribution at `s`, `i` further periods leave at least `(ε / D) (gmin / D)^i`
  have hdecay : ∀ s, ε ≤ e s h → ∀ i, ε / D * (gmin / D) ^ i ≤ x (s + 1 + i) h := by
    intro s hs i
    induction i with
    | zero =>
      rw [pow_zero, mul_one, add_zero, hnext s]
      exact contrib_floor (hx s) (hx1 s) (he s) hgmin (hg s) (hD s) hε hs
    | succ i ih =>
      rw [pow_succ, ← mul_assoc, ← add_assoc]
      exact (mul_le_mul_of_nonneg_right ih hρ0).trans (hstep _)
  intro t
  obtain ⟨j, hj, hs⟩ := hwin t
  have e1 : t + K = t + j + 1 + (K - 1 - j) := by omega
  rw [e1]
  refine le_trans ?_ (hdecay (t + j) hs (K - 1 - j))
  exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hρ0 hρ1 (by omega))
    (div_nonneg hε.le hD0.le)

end IntermittentContrib

end

#print axioms IntermittentContrib.step_lower
#print axioms IntermittentContrib.contrib_floor
#print axioms IntermittentContrib.intermittent_floor
