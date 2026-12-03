import PoolVote

/-! Stage 500 (draft): hidden income limits the pooling rate that can be voted.

Stage 494 assumed incomes are observed. Here a member with true income `y` may report `y - d`, where
`0 ≤ d`. Reporting less lowers its contribution by `τ d` and its equal share by `τ d / N`, so hiding
keeps `g d` with `g = τ (1 - 1/N)`. With probability `a` the report is audited and the member pays the
fine `F d` on the amount hidden. Others' reports are fixed; `x > 0` is the member's income
after the pool under an honest report.

(i) `honest_optimal_iff`: for `0 < a < 1`, truthful reporting maximises expected log utility over all
    amounts the member can hide and still pay the fine exactly when `g ≤ a F`.
(ii) `cap`: equivalently `τ ≤ a F N / (N - 1)`.
(iii) `honest_vote`: among the incentive-compatible rates an undefeated pooling rate exists.
(iv) `no_audit_no_pool`: without audits no positive rate is truthful.

Audit probability and fine are given and audits are accurate: the truth of a report is established
by evidence outside the model. Audit costs and collusion are not included. -/
noncomputable section
open scoped BigOperators
open scoped Classical
open Set Filter Topology

namespace HonestPool

/-- Expected log utility when hiding `d`. -/
def U (a F g x d : ℝ) : ℝ :=
  (1 - a) * Real.log (x + g * d) + a * Real.log (x + g * d - F * d)

/-- Gain from hiding one unit at pooling rate `τ` with `N` members. -/
def gain (τ N : ℝ) : ℝ := τ * (1 - 1 / N)

/-- Income after the pool when the member hides `d`, if not audited. -/
theorem hide_gain {N : ℝ} (τ y d T : ℝ) :
    y - τ * (y - d) + τ * ((T + (y - d)) / N)
      = (y - τ * y + τ * ((T + y) / N)) + gain τ N * d := by
  unfold gain; ring

/-- (i) Honesty is optimal exactly when the gain is at most the expected fine rate. -/
theorem honest_optimal_iff {a F g x : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (hx : 0 < x)
    (hg : 0 ≤ g) :
    (∀ d, 0 ≤ d → 0 < x + g * d - F * d → U a F g x d ≤ U a F g x 0) ↔ g ≤ a * F := by
  have h0 : U a F g x 0 = Real.log x := by unfold U; simp; ring
  constructor
  · intro H
    by_contra hc
    have hlt : 0 < g - a * F := by linarith [not_le.1 hc]
    let k : ℝ → ℝ := fun d => (1 - a) * (g / (x + g * d)) + a * ((g - F) / (x + g * d - F * d))
    have hk0 : 0 < k 0 := by
      have e : k 0 = (g - a * F) / x := by
        simp only [k, mul_zero, add_zero, sub_zero]; field_simp; ring
      rw [e]; exact div_pos hlt hx
    have hcont : ContinuousAt k 0 := by
      refine ContinuousAt.add (ContinuousAt.mul continuousAt_const
        (ContinuousAt.div continuousAt_const (by fun_prop) ?_))
        (ContinuousAt.mul continuousAt_const
          (ContinuousAt.div continuousAt_const (by fun_prop) ?_))
      · simpa using hx.ne'
      · simpa using hx.ne'
    have hpos : ∀ᶠ d in 𝓝 (0 : ℝ), 0 < x + g * d - F * d := by
      have hc2 : ContinuousAt (fun d : ℝ => x + g * d - F * d) 0 := by fun_prop
      exact hc2.eventually (lt_mem_nhds (by simpa using hx))
    obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1
      ((hcont.eventually (lt_mem_nhds hk0)).and hpos)
    have hd : 0 < ε / 2 := half_pos hε
    obtain ⟨h1, h2⟩ := hball (y := ε / 2) (by
      rw [Real.dist_eq, sub_zero, abs_of_pos hd]; linarith)
    have h3 := H (ε / 2) hd.le h2
    set d := ε / 2 with hddef
    have hp1 : 0 < x + g * d := add_pos_of_pos_of_nonneg hx (mul_nonneg hg hd.le)
    have low : ∀ w : ℝ, 0 < w → (w - x) / w ≤ Real.log w - Real.log x := fun w hw => by
      have hl := Real.log_le_sub_one_of_pos (div_pos hx hw)
      rw [Real.log_div hx.ne' hw.ne'] at hl
      have e : (w - x) / w = 1 - x / w := by field_simp
      linarith
    have l1 := mul_le_mul_of_nonneg_left (low _ hp1) (sub_pos.2 ha1).le
    have l2 := mul_le_mul_of_nonneg_left (low _ h2) ha0.le
    have e1 : (1 - a) * ((x + g * d - x) / (x + g * d))
        + a * ((x + g * d - F * d - x) / (x + g * d - F * d)) = d * k d := by
      simp only [k]; ring
    have h4 : 0 < d * k d := mul_pos hd h1
    rw [h0] at h3
    unfold U at h3
    linarith
  · intro hgF d hd hpos
    have hp1 : 0 < x + g * d := add_pos_of_pos_of_nonneg hx (mul_nonneg hg hd)
    have up : ∀ w : ℝ, 0 < w → Real.log w ≤ Real.log x + (w - x) / x := fun w hw => by
      have hl := Real.log_le_sub_one_of_pos (div_pos hw hx)
      rw [Real.log_div hw.ne' hx.ne'] at hl
      have e : (w - x) / x = w / x - 1 := by field_simp
      linarith
    have l1 := mul_le_mul_of_nonneg_left (up _ hp1) (sub_pos.2 ha1).le
    have l2 := mul_le_mul_of_nonneg_left (up _ hpos) ha0.le
    have e1 : (1 - a) * ((x + g * d - x) / x) + a * ((x + g * d - F * d - x) / x)
        = (g - a * F) * d / x := by field_simp; ring
    have h2 : (g - a * F) * d / x ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonpos_of_nonneg (by linarith) hd) hx.le
    rw [h0]
    unfold U
    linarith

/-- (ii) The cap on the pooling rate. -/
theorem cap {N a F τ : ℝ} (hN : 1 < N) : gain τ N ≤ a * F ↔ τ ≤ a * F * N / (N - 1) := by
  have h1 : 0 < N - 1 := by linarith
  have h0 : 0 < N := by linarith
  rw [le_div_iff₀ h1]
  have e : gain τ N * N = τ * (N - 1) := by unfold gain; field_simp
  rw [← e]
  exact (mul_le_mul_iff_left₀ h0).symm

/-- (iv) Without fines in expectation, no positive rate is truthful. -/
theorem no_audit_no_pool {N F τ : ℝ} (hN : 1 < N) (hτ : 0 < τ) : ¬ gain τ N ≤ 0 * F := by
  rw [cap hN]
  simpa using hτ

variable {Sx Hh : Type*} [Fintype Sx] [Fintype Hh]

/-- (iii) An undefeated rate among the incentive-compatible ones. -/
theorem honest_vote [Nonempty Hh] {p : Hh → Sx → ℝ} (hp : ∀ h s, 0 ≤ p h s) {y : Hh → Sx → ℝ}
    (hy : ∀ h s, 0 < y h s) {w : Hh → ℝ} (hw : ∀ h, 0 ≤ w h) {N a F : ℝ} (hN : 1 < N)
    (haF : 0 ≤ a * F) :
    ∃ m ∈ Icc (0 : ℝ) 1, gain m N ≤ a * F ∧ ∀ x ∈ Icc (0 : ℝ) 1, gain x N ≤ a * F →
      ∑ k, w k ≤ 2 * ∑ k ∈ Finset.univ.filter
        (fun k => PoolVote.V (p k) (y k) (PoolVote.mean y) x
          ≤ PoolVote.V (p k) (y k) (PoolVote.mean y) m), w k := by
  set c := min 1 (a * F * N / (N - 1)) with hc
  have hq : 0 ≤ a * F * N / (N - 1) := div_nonneg (mul_nonneg haF (by linarith)) (by linarith)
  have hc0 : 0 ≤ c := le_min zero_le_one hq
  have hc1 : c ≤ 1 := min_le_left _ _
  have hmem : ∀ t ∈ Icc (0 : ℝ) 1, c * t ∈ Icc (0 : ℝ) 1 := fun t ht =>
    ⟨mul_nonneg hc0 ht.1, le_trans (mul_le_of_le_one_left ht.1 hc1) ht.2⟩
  have hconc : ∀ h, ConcaveOn ℝ (Icc (0 : ℝ) 1)
      (fun t => PoolVote.V (p h) (y h) (PoolVote.mean y) (c * t)) := fun h => by
    have hV := PoolVote.V_concave (hp h) (hy h) (PoolVote.mean_pos hy)
    refine ⟨convex_Icc 0 1, fun t ht r hr α β hα hβ hαβ => ?_⟩
    have := hV.2 (hmem t ht) (hmem r hr) hα hβ hαβ
    simp only [smul_eq_mul] at this ⊢
    rw [show c * (α * t + β * r) = α * (c * t) + β * (c * r) by ring]
    exact this
  have hpeak : ∀ h, ∃ t ∈ Icc (0 : ℝ) 1, ∀ x ∈ Icc (0 : ℝ) 1,
      PoolVote.V (p h) (y h) (PoolVote.mean y) (c * x)
        ≤ PoolVote.V (p h) (y h) (PoolVote.mean y) (c * t) := fun h => by
    have hcont : ContinuousOn (fun t => PoolVote.V (p h) (y h) (PoolVote.mean y) (c * t))
        (Icc (0 : ℝ) 1) :=
      (PoolVote.V_continuousOn (p := p h) (hy h) (PoolVote.mean_pos hy)).comp
        (by fun_prop) hmem
    obtain ⟨t, ht, hm⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.2 zero_le_one) hcont
    exact ⟨t, ht, fun x hx => hm hx⟩
  choose t ht hpk using hpeak
  obtain ⟨m, hm, hcon, _⟩ := PoolVote.condorcet w t hw _ hconc ht hpk
  refine ⟨c * m, hmem m hm, ?_, fun x hx hxg => ?_⟩
  · rw [cap hN]
    exact le_trans (mul_le_of_le_one_right hc0 hm.2) (min_le_right _ _)
  · have hxc : x ≤ c := le_min hx.2 ((cap hN).1 hxg)
    rcases eq_or_lt_of_le hc0 with h0 | h0
    · have hx0 : x = 0 := le_antisymm (h0 ▸ hxc) hx.1
      have := hcon 0 (left_mem_Icc.2 zero_le_one)
      rw [mul_zero] at this
      rw [hx0]; exact this
    · have := hcon (x / c) ⟨div_nonneg hx.1 hc0, (div_le_one h0).2 hxc⟩
      rwa [mul_div_cancel₀ x h0.ne'] at this

end HonestPool

end

#print axioms HonestPool.hide_gain
#print axioms HonestPool.honest_optimal_iff
#print axioms HonestPool.cap
#print axioms HonestPool.no_audit_no_pool
#print axioms HonestPool.honest_vote
