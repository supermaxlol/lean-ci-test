import Mathlib

/-! Stage 531 (draft): ownership shares over many periods.

Shares `x h` evolve by `x' h = (x h · g h + e h) / ∑ (x k · g k + e k)`, where `g h ≥ 0` is household `h`'s return
factor this period and `e h ≥ 0` its new contribution.

(i) `shares_sum`, `shares_nonneg`: shares stay a distribution.
(ii) `ratio_step`: without contributions, the ratio of two shares is multiplied by the ratio of returns.
(iii) `concentrates`: if `g k ≤ c · g h` every period with `c < 1`, then `x k / x h → 0` (concentration).
(iv) `excluded`: a household with zero share and no contribution keeps zero share (exclusion without entry).
(v) `entry`: any positive contribution gives a positive share next period.
(vi) `equal_returns`: with equal returns and no contributions, shares never change.

Limits: returns are given, not derived from an equilibrium; convergence of shares under random returns is open. -/
noncomputable section
open scoped BigOperators
open Filter Topology

namespace OwnershipDynamics

variable {H : Type*} [Fintype H]

def raw (x g e : H → ℝ) (h : H) : ℝ := x h * g h + e h

def next (x g e : H → ℝ) (h : H) : ℝ := raw x g e h / ∑ k, raw x g e k

theorem shares_sum {x g e : H → ℝ} (hpos : 0 < ∑ k, raw x g e k) : ∑ h, next x g e h = 1 := by
  unfold next; rw [← Finset.sum_div]; exact div_self hpos.ne'

omit [Fintype H] in
theorem raw_nonneg {x g e : H → ℝ} (hx : ∀ h, 0 ≤ x h) (hg : ∀ h, 0 ≤ g h)
    (he : ∀ h, 0 ≤ e h) (h : H) : 0 ≤ raw x g e h :=
  add_nonneg (mul_nonneg (hx h) (hg h)) (he h)

theorem shares_nonneg {x g e : H → ℝ} (hx : ∀ h, 0 ≤ x h) (hg : ∀ h, 0 ≤ g h)
    (he : ∀ h, 0 ≤ e h) (h : H) : 0 ≤ next x g e h :=
  div_nonneg (raw_nonneg hx hg he h) (Finset.sum_nonneg fun k _ => raw_nonneg hx hg he k)

/-- (ii) Without contributions, share ratios move by return ratios. -/
theorem ratio_step {x g : H → ℝ} (hpos : 0 < ∑ k, raw x g 0 k) {h k : H} (_hh : 0 < x h * g h) :
    next x g 0 k / next x g 0 h = (x k * g k) / (x h * g h) := by
  have hp : (∑ k, x k * g k) ≠ 0 := by simpa [raw] using hpos.ne'
  unfold next raw
  simp only [Pi.zero_apply, add_zero]
  exact div_div_div_cancel_right₀ hp _ _

omit [Fintype H] in
/-- (iii) Concentration: a household whose returns are uniformly lower vanishes relative to another. -/
theorem concentrates {x : ℕ → H → ℝ} {g : ℕ → H → ℝ} {h k : H} {c : ℝ} (hc0 : 0 ≤ c) (hc : c < 1)
    (hxh : ∀ t, 0 < x t h) (hgh : ∀ t, 0 < g t h)
    (hle : ∀ t, g t k ≤ c * g t h) (hxk : ∀ t, 0 ≤ x t k)
    (hstep : ∀ t, x (t + 1) k / x (t + 1) h = (x t k * g t k) / (x t h * g t h)) :
    Tendsto (fun t => x t k / x t h) atTop (𝓝 0) := by
  have hr : ∀ t, x (t + 1) k / x (t + 1) h ≤ c * (x t k / x t h) := fun t => by
    rw [hstep t, div_le_iff₀ (mul_pos (hxh t) (hgh t))]
    have := mul_le_mul_of_nonneg_left (hle t) (hxk t)
    have e : c * (x t k / x t h) * (x t h * g t h) = x t k * (c * g t h) := by
      field_simp [(hxh t).ne']
    linarith
  have hind : ∀ t, x t k / x t h ≤ c ^ t * (x 0 k / x 0 h) := fun t => by
    induction t with
    | zero => simp
    | succ n ih =>
        calc x (n + 1) k / x (n + 1) h ≤ c * (c ^ n * (x 0 k / x 0 h)) :=
              le_trans (hr n) (mul_le_mul_of_nonneg_left ih hc0)
          _ = _ := by ring
  have hlim := (tendsto_pow_atTop_nhds_zero_of_lt_one hc0 hc).mul_const (x 0 k / x 0 h)
  rw [zero_mul] at hlim
  exact squeeze_zero (fun t => div_nonneg (hxk t) (hxh t).le) hind hlim

/-- (iv) Zero share and no contribution stays zero. -/
theorem excluded {x g e : H → ℝ} {h : H} (hx : x h = 0) (he : e h = 0) : next x g e h = 0 := by
  unfold next raw; rw [hx, he]; simp

/-- (v) A positive contribution gives a positive share. -/
theorem entry {x g e : H → ℝ} (hx : ∀ h, 0 ≤ x h) (hg : ∀ h, 0 ≤ g h) (he : ∀ h, 0 ≤ e h)
    {h : H} (heh : 0 < e h) : 0 < next x g e h := by
  have hrh : 0 < raw x g e h := add_pos_of_nonneg_of_pos (mul_nonneg (hx h) (hg h)) heh
  refine div_pos hrh (lt_of_lt_of_le hrh ?_)
  exact Finset.single_le_sum (fun k _ => raw_nonneg hx hg he k) (Finset.mem_univ h)

/-- (vi) Equal returns and no contributions leave a distribution unchanged. -/
theorem equal_returns {x : H → ℝ} (hx : ∑ k, x k = 1) {γ : ℝ} (hγ : 0 < γ) (h : H) :
    next x (fun _ => γ) 0 h = x h := by
  unfold next raw
  simp only [Pi.zero_apply, add_zero]
  rw [← Finset.sum_mul, hx, one_mul, mul_div_cancel_right₀ _ hγ.ne']

end OwnershipDynamics

end

#print axioms OwnershipDynamics.shares_sum
#print axioms OwnershipDynamics.ratio_step
#print axioms OwnershipDynamics.concentrates
#print axioms OwnershipDynamics.excluded
#print axioms OwnershipDynamics.entry
#print axioms OwnershipDynamics.equal_returns
