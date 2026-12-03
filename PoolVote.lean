import Mathlib

/-! Stage 494 (draft): the pooling rate is voted on, and the pool covers private losses.

Household `h` has income `y h s > 0` in state `s`; a state lists every household's outcome, so a loss
may be private to one household. Pooling at rate `τ ∈ [0,1]` leaves `(1-τ) y h s + τ Y s`, where
`Y s` is mean income. Households value it by expected log utility with their own beliefs.

(i) `weighted_median`, `condorcet`: with voting weights `w ≥ 0` and concave preferences on `[0,1]`,
    the weighted median peak is a Condorcet winner: against any alternative, voters
    holding at least half of the weight weakly prefer it.
(ii) `pool_vote`: a pooling rate that no rival rate defeats exists, for any voting weights.
(iii) `wants_pool_iff`: household `h` prefers some positive pooling to none exactly when
      `Σ_s π_hs Y_s / y_hs > 1`.
(iv) `full_pool_iff`: full pooling is `h`'s best rate exactly when `Σ_s π_hs y_hs / Y_s ≤ 1`.
(v) `full_pool_all`: under common beliefs all households rank full pooling first only if each
    has expected income share `Σ_s π_s y_hs / Y_s` exactly one. Otherwise somebody loses.
(vi) `pool_vote`, last part: if households wanting some pooling hold a strict majority of votes,
     that rate is strictly positive.

Limits: incomes are observed and not affected by the rate (no moral hazard, no hidden losses);
membership is compulsory once the vote is taken. -/
noncomputable section
open scoped BigOperators
open scoped Classical
open Set

namespace PoolVote

section vote
variable {ι : Type*} [Fintype ι] [Nonempty ι]

/-- (i) A weighted median of the peaks. -/
theorem weighted_median (w t : ι → ℝ) (hw : ∀ i, 0 ≤ w i) :
    ∃ i, ∑ k, w k ≤ 2 * ∑ k ∈ Finset.univ.filter (fun k => t k ≤ t i), w k ∧
      ∑ k, w k ≤ 2 * ∑ k ∈ Finset.univ.filter (fun k => t i ≤ t k), w k := by
  have htot : 0 ≤ ∑ k, w k := Finset.sum_nonneg fun k _ => hw k
  let A : Finset ι := Finset.univ.filter fun i =>
    ∑ k, w k ≤ 2 * ∑ k ∈ Finset.univ.filter (fun k => t k ≤ t i), w k
  have hA : A.Nonempty := by
    obtain ⟨i, _, hi⟩ := Finset.exists_max_image Finset.univ t Finset.univ_nonempty
    refine ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ i, ?_⟩⟩
    rw [Finset.filter_true_of_mem fun k hk => hi k hk]
    linarith
  obtain ⟨i, hiA, hmin⟩ := Finset.exists_min_image A t hA
  refine ⟨i, (Finset.mem_filter.1 hiA).2, ?_⟩
  have hsplit := Finset.sum_filter_add_sum_filter_not Finset.univ (fun k => t i ≤ t k) w
  have hlow : 2 * ∑ k ∈ Finset.univ.filter (fun k => ¬ t i ≤ t k), w k ≤ ∑ k, w k := by
    rcases (Finset.univ.filter (fun k => ¬ t i ≤ t k)).eq_empty_or_nonempty with h | h
    · rw [h, Finset.sum_empty]; linarith
    · obtain ⟨j, hj, hmax⟩ := Finset.exists_max_image _ t h
      have hji : t j < t i := not_le.1 (Finset.mem_filter.1 hj).2
      have hjA : j ∉ A := fun hc => absurd (hmin j hc) (not_le.2 hji)
      have hj2 : 2 * ∑ k ∈ Finset.univ.filter (fun k => t k ≤ t j), w k < ∑ k, w k := by
        by_contra hc
        exact hjA (Finset.mem_filter.2 ⟨Finset.mem_univ j, not_lt.1 hc⟩)
      have heq : Finset.univ.filter (fun k => ¬ t i ≤ t k)
          = Finset.univ.filter (fun k => t k ≤ t j) := by
        ext k
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · intro hk
          exact hmax k (Finset.mem_filter.2 ⟨Finset.mem_univ k, hk⟩)
        · intro hk
          exact not_le.2 (lt_of_le_of_lt hk hji)
      rw [heq]; exact hj2.le
  linarith

/-- (i) The weighted median peak defeats or ties every rival. -/
theorem condorcet (w t : ι → ℝ) (hw : ∀ i, 0 ≤ w i) (V : ι → ℝ → ℝ)
    (hV : ∀ i, ConcaveOn ℝ (Icc (0 : ℝ) 1) (V i)) (ht : ∀ i, t i ∈ Icc (0 : ℝ) 1)
    (hpk : ∀ i, ∀ x ∈ Icc (0 : ℝ) 1, V i x ≤ V i (t i)) :
    ∃ m ∈ Icc (0 : ℝ) 1,
      (∀ x ∈ Icc (0 : ℝ) 1,
        ∑ k, w k ≤ 2 * ∑ k ∈ Finset.univ.filter (fun k => V k x ≤ V k m), w k) ∧
      ∑ k, w k ≤ 2 * ∑ k ∈ Finset.univ.filter (fun k => t k ≤ m), w k := by
  obtain ⟨i, h1, h2⟩ := weighted_median w t hw
  refine ⟨t i, ht i, fun x hx => ?_, h1⟩
  have key : ∀ P : ι → Prop, (∀ k, P k → V k x ≤ V k (t i)) →
      ∑ k, w k ≤ 2 * ∑ k ∈ Finset.univ.filter P, w k →
      ∑ k, w k ≤ 2 * ∑ k ∈ Finset.univ.filter (fun k => V k x ≤ V k (t i)), w k := by
    intro P hP hs
    have hsub : Finset.univ.filter P ⊆ Finset.univ.filter (fun k => V k x ≤ V k (t i)) :=
      fun k hk => Finset.mem_filter.2 ⟨Finset.mem_univ k, hP k (Finset.mem_filter.1 hk).2⟩
    have := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun k _ _ => hw k)
    linarith
  rcases le_total x (t i) with hxm | hxm
  · refine key (fun k => t i ≤ t k) (fun k hk => ?_) h2
    have := (hV k).min_le_of_mem_Icc hx (ht k) ⟨hxm, hk⟩
    rwa [min_eq_left (hpk k x hx)] at this
  · refine key (fun k => t k ≤ t i) (fun k hk => ?_) h1
    have := (hV k).min_le_of_mem_Icc (ht k) hx ⟨hk, hxm⟩
    rwa [min_eq_right (hpk k x hx)] at this

end vote

section pool
variable {Sx Hh : Type*} [Fintype Sx] [Fintype Hh]

/-- Mean income. -/
def mean (y : Hh → Sx → ℝ) (s : Sx) : ℝ := (∑ h, y h s) / Fintype.card Hh

/-- Income after pooling at rate `τ`. -/
def after (a Y : Sx → ℝ) (τ : ℝ) (s : Sx) : ℝ := (1 - τ) * a s + τ * Y s

/-- Expected log utility of income after pooling. -/
def V (p a Y : Sx → ℝ) (τ : ℝ) : ℝ := ∑ s, p s * Real.log (after a Y τ s)

omit [Fintype Sx] in
theorem after_pos {a Y : Sx → ℝ} (ha : ∀ s, 0 < a s) (hY : ∀ s, 0 < Y s) {τ : ℝ}
    (hτ : τ ∈ Icc (0 : ℝ) 1) (s : Sx) : 0 < after a Y τ s := by
  unfold after
  rcases eq_or_lt_of_le hτ.2 with h | h
  · rw [h]; simpa using hY s
  · exact add_pos_of_pos_of_nonneg (mul_pos (sub_pos.2 h) (ha s)) (mul_nonneg hτ.1 (hY s).le)

theorem V_concave {p a Y : Sx → ℝ} (hp : ∀ s, 0 ≤ p s) (ha : ∀ s, 0 < a s) (hY : ∀ s, 0 < Y s) :
    ConcaveOn ℝ (Icc (0 : ℝ) 1) (V p a Y) := by
  refine ⟨convex_Icc 0 1, fun x hx z hz α β hα hβ hαβ => ?_⟩
  unfold V
  simp only [smul_eq_mul]
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun s _ => ?_
  have hc := strictConcaveOn_log_Ioi.concaveOn.2 (after_pos ha hY hx s) (after_pos ha hY hz s)
    hα hβ hαβ
  simp only [smul_eq_mul] at hc
  have e : after a Y (α * x + β * z) s = α * after a Y x s + β * after a Y z s := by
    unfold after
    linear_combination (-a s) * hαβ
  rw [e]
  have := mul_le_mul_of_nonneg_left hc (hp s)
  linarith

theorem V_continuousOn {p a Y : Sx → ℝ} (ha : ∀ s, 0 < a s) (hY : ∀ s, 0 < Y s) :
    ContinuousOn (V p a Y) (Icc (0 : ℝ) 1) := by
  unfold V
  refine continuousOn_finsetSum _ fun s _ => ContinuousOn.mul continuousOn_const ?_
  refine ContinuousOn.log ?_ fun x hx => (after_pos ha hY hx s).ne'
  unfold after
  fun_prop

/-- Each household has a best rate. -/
theorem peak_exists {p a Y : Sx → ℝ} (ha : ∀ s, 0 < a s) (hY : ∀ s, 0 < Y s) :
    ∃ t ∈ Icc (0 : ℝ) 1, ∀ x ∈ Icc (0 : ℝ) 1, V p a Y x ≤ V p a Y t := by
  obtain ⟨t, ht, hm⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.2 zero_le_one)
    (V_continuousOn (p := p) ha hY)
  exact ⟨t, ht, fun x hx => hm hx⟩

theorem V_zero (p a Y : Sx → ℝ) : V p a Y 0 = ∑ s, p s * Real.log (a s) := by
  unfold V after; simp

theorem V_one (p a Y : Sx → ℝ) : V p a Y 1 = ∑ s, p s * Real.log (Y s) := by
  unfold V after; simp

/-- Gain over no pooling, upper bound. -/
theorem gain_le {p a Y : Sx → ℝ} (hp : ∀ s, 0 ≤ p s) (hp1 : ∑ s, p s = 1) (ha : ∀ s, 0 < a s)
    (hY : ∀ s, 0 < Y s) {τ : ℝ} (hτ : τ ∈ Icc (0 : ℝ) 1) :
    V p a Y τ - V p a Y 0 ≤ τ * (∑ s, p s * (Y s / a s) - 1) := by
  rw [V_zero]
  unfold V
  rw [← Finset.sum_sub_distrib]
  have e : τ * (∑ s, p s * (Y s / a s) - 1) = ∑ s, p s * (τ * (Y s / a s) - τ) := by
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hp1, Finset.mul_sum]
    congr 1
    · exact Finset.sum_congr rfl fun s _ => by ring
    · ring
  rw [e]
  refine Finset.sum_le_sum fun s _ => ?_
  have hpos := after_pos ha hY hτ s
  have hl := Real.log_le_sub_one_of_pos (div_pos hpos (ha s))
  rw [Real.log_div hpos.ne' (ha s).ne'] at hl
  have e2 : after a Y τ s / a s - 1 = τ * (Y s / a s) - τ := by
    have := (ha s).ne'
    unfold after; field_simp; ring
  rw [e2] at hl
  have := mul_le_mul_of_nonneg_left hl (hp s)
  linarith

/-- (iii) Some pooling is wanted exactly when `Σ p Y/a > 1`. -/
theorem wants_pool_iff {p a Y : Sx → ℝ} (hp : ∀ s, 0 ≤ p s) (hp1 : ∑ s, p s = 1)
    (ha : ∀ s, 0 < a s) (hY : ∀ s, 0 < Y s) :
    (∃ τ ∈ Icc (0 : ℝ) 1, V p a Y 0 < V p a Y τ) ↔ 1 < ∑ s, p s * (Y s / a s) := by
  constructor
  · rintro ⟨τ, hτ, h⟩
    by_contra hc
    have h1 := gain_le hp hp1 ha hY hτ
    have h2 : τ * (∑ s, p s * (Y s / a s) - 1) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hτ.1 (by linarith [not_lt.1 hc])
    linarith
  · intro h
    let g : ℝ → ℝ := fun τ => ∑ s, p s * ((Y s - a s) / after a Y τ s)
    have hg0 : 0 < g 0 := by
      have e : g 0 = ∑ s, p s * (Y s / a s) - 1 := by
        rw [← hp1, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun s _ => ?_
        have := (ha s).ne'
        unfold after; simp only [sub_zero, one_mul, zero_mul, add_zero]
        field_simp
      rw [e]; linarith
    have hcont : ContinuousAt g 0 := by
      refine tendsto_finsetSum _ fun s _ => ?_
      refine ContinuousAt.mul continuousAt_const
        (ContinuousAt.div continuousAt_const ?_ ?_)
      · unfold after; fun_prop
      · exact (after_pos ha hY (left_mem_Icc.2 zero_le_one) s).ne'
    have hev := hcont.eventually (lt_mem_nhds hg0)
    obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 hev
    have hmin : 0 < min (ε / 2) 1 := lt_min (by linarith) one_pos
    have hτ : min (ε / 2) 1 ∈ Icc (0 : ℝ) 1 := ⟨hmin.le, min_le_right _ _⟩
    refine ⟨min (ε / 2) 1, hτ, ?_⟩
    set τ := min (ε / 2) 1 with hτdef
    have hgτ : 0 < g τ := hball (by
      rw [Real.dist_eq, sub_zero, abs_of_pos hmin]
      exact lt_of_le_of_lt (min_le_left _ _) (by linarith))
    have hlow : τ * g τ ≤ V p a Y τ - V p a Y 0 := by
      rw [V_zero]
      unfold V
      rw [← Finset.sum_sub_distrib, Finset.mul_sum]
      refine Finset.sum_le_sum fun s _ => ?_
      have hpos := after_pos ha hY hτ s
      have hl := Real.log_le_sub_one_of_pos (div_pos (ha s) hpos)
      rw [Real.log_div (ha s).ne' hpos.ne'] at hl
      have e2 : a s / after a Y τ s - 1 = -(τ * ((Y s - a s) / after a Y τ s)) := by
        have hne := hpos.ne'
        rw [div_sub_one hne, ← mul_div_assoc, ← neg_div]
        congr 1
        unfold after; ring
      rw [e2] at hl
      have h3 : p s * (τ * ((Y s - a s) / after a Y τ s))
          ≤ p s * (Real.log (after a Y τ s) - Real.log (a s)) :=
        mul_le_mul_of_nonneg_left (by linarith) (hp s)
      linarith
    have := mul_pos hmin hgτ
    linarith

/-- Pooling is the same problem read from the other end. -/
theorem V_swap (p a Y : Sx → ℝ) (τ : ℝ) : V p a Y τ = V p Y a (1 - τ) := by
  unfold V after
  refine Finset.sum_congr rfl fun s _ => ?_
  congr 2; ring

/-- (iv) Full pooling is best exactly when `Σ p a/Y ≤ 1`. -/
theorem full_pool_iff {p a Y : Sx → ℝ} (hp : ∀ s, 0 ≤ p s) (hp1 : ∑ s, p s = 1)
    (ha : ∀ s, 0 < a s) (hY : ∀ s, 0 < Y s) :
    (∀ τ ∈ Icc (0 : ℝ) 1, V p a Y τ ≤ V p a Y 1) ↔ ∑ s, p s * (a s / Y s) ≤ 1 := by
  have h := wants_pool_iff hp hp1 hY ha
  rw [← not_lt, ← h]
  push Not
  have e1 : V p a Y 1 = V p Y a 0 := by rw [V_swap]; norm_num
  constructor
  · intro H τ hτ
    have := H (1 - τ) ⟨by linarith [hτ.2], by linarith [hτ.1]⟩
    rw [e1, V_swap] at this
    simpa using this
  · intro H τ hτ
    rw [e1, V_swap]
    exact H (1 - τ) ⟨by linarith [hτ.2], by linarith [hτ.1]⟩

omit [Fintype Sx] in
theorem mean_pos [Nonempty Hh] {y : Hh → Sx → ℝ} (hy : ∀ h s, 0 < y h s) (s : Sx) :
    0 < mean y s :=
  div_pos (Finset.sum_pos (fun h _ => hy h s) Finset.univ_nonempty)
    (by exact_mod_cast Fintype.card_pos)

/-- Expected income shares average to one under common beliefs. -/
theorem share_sum [Nonempty Hh] {p : Sx → ℝ} (hp1 : ∑ s, p s = 1) {y : Hh → Sx → ℝ}
    (hy : ∀ h s, 0 < y h s) :
    ∑ h, ∑ s, p s * (y h s / mean y s) = Fintype.card Hh := by
  rw [Finset.sum_comm]
  have hN : (Fintype.card Hh : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have : ∀ s, ∑ h, p s * (y h s / mean y s) = p s * Fintype.card Hh := fun s => by
    rw [← Finset.mul_sum, ← Finset.sum_div]
    congr 1
    have hs : (∑ h, y h s) ≠ 0 := (Finset.sum_pos (fun h _ => hy h s) Finset.univ_nonempty).ne'
    unfold mean
    field_simp
  simp only [this]
  rw [← Finset.sum_mul, hp1, one_mul]

/-- (v) Unanimity for full pooling requires equal expected income shares. -/
theorem full_pool_all [Nonempty Hh] {p : Sx → ℝ} (hp : ∀ s, 0 ≤ p s) (hp1 : ∑ s, p s = 1)
    {y : Hh → Sx → ℝ} (hy : ∀ h s, 0 < y h s) :
    (∀ h, ∀ τ ∈ Icc (0 : ℝ) 1, V p (y h) (mean y) τ ≤ V p (y h) (mean y) 1)
      ↔ ∀ h, ∑ s, p s * (y h s / mean y s) = 1 := by
  have hiff : ∀ h, (∀ τ ∈ Icc (0 : ℝ) 1, V p (y h) (mean y) τ ≤ V p (y h) (mean y) 1)
      ↔ ∑ s, p s * (y h s / mean y s) ≤ 1 := fun h =>
    full_pool_iff hp hp1 (hy h) (mean_pos hy)
  simp only [hiff]
  constructor
  · intro H
    have hs : ∑ h, (1 - ∑ s, p s * (y h s / mean y s)) = 0 := by
      rw [Finset.sum_sub_distrib, share_sum hp1 hy]; simp
    intro h
    have := (Finset.sum_eq_zero_iff_of_nonneg fun k _ => sub_nonneg.2 (H k)).1 hs h
      (Finset.mem_univ h)
    linarith
  · intro H h
    exact (H h).le

/-- (ii), (vi) A Condorcet pooling rate exists, and is positive when a strict majority of votes
wants some pooling. -/
theorem pool_vote [Nonempty Hh] {p : Hh → Sx → ℝ} (hp : ∀ h s, 0 ≤ p h s) {y : Hh → Sx → ℝ}
    (hy : ∀ h s, 0 < y h s) {w : Hh → ℝ} (hw : ∀ h, 0 ≤ w h) :
    ∃ m ∈ Icc (0 : ℝ) 1,
      (∀ x ∈ Icc (0 : ℝ) 1, ∑ k, w k ≤ 2 * ∑ k ∈ Finset.univ.filter
        (fun k => V (p k) (y k) (mean y) x ≤ V (p k) (y k) (mean y) m), w k) ∧
      ((∀ h, ∑ s, p h s = 1) → ∑ k, w k < 2 * ∑ k ∈ Finset.univ.filter
        (fun k => 1 < ∑ s, p k s * (mean y s / y k s)), w k → 0 < m) := by
  choose t ht hpk using fun h => peak_exists (p := p h) (hy h) (mean_pos hy)
  obtain ⟨m, hm, hc, hmed⟩ := condorcet w t hw (fun h => V (p h) (y h) (mean y))
    (fun h => V_concave (hp h) (hy h) (mean_pos hy)) ht hpk
  refine ⟨m, hm, hc, fun hp1 hmaj => ?_⟩
  rcases eq_or_lt_of_le hm.1 with h0 | h0
  swap
  · exact h0
  exfalso
  have hsub : Finset.univ.filter (fun k => t k ≤ m)
      ⊆ Finset.univ.filter (fun k => ¬ 1 < ∑ s, p k s * (mean y s / y k s)) := by
    intro k hk
    refine Finset.mem_filter.2 ⟨Finset.mem_univ k, fun hlt => ?_⟩
    obtain ⟨τ, hτ, hlt⟩ := (wants_pool_iff (hp k) (hp1 k) (hy k) (mean_pos hy)).2 hlt
    have htk : t k = 0 := le_antisymm (h0 ▸ (Finset.mem_filter.1 hk).2) (ht k).1
    have := hpk k τ hτ
    rw [htk] at this
    linarith
  have h1 := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun k _ _ => hw k)
  have h2 := Finset.sum_filter_add_sum_filter_not Finset.univ
    (fun k => 1 < ∑ s, p k s * (mean y s / y k s)) w
  linarith

end pool
end PoolVote

end

#print axioms PoolVote.weighted_median
#print axioms PoolVote.condorcet
#print axioms PoolVote.peak_exists
#print axioms PoolVote.wants_pool_iff
#print axioms PoolVote.full_pool_iff
#print axioms PoolVote.share_sum
#print axioms PoolVote.full_pool_all
#print axioms PoolVote.pool_vote
