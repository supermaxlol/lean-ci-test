import PoolVote

/-! Stage 548 (draft): owners who value both growth and today's payout.

Stage 540 lets owners vote on the scale share `σ` when they value only the growth bound. Here owner `k` values
`V k σ = p k σ + g k σ`: a payout part `p k` (what is paid out now, which falls with `σ`) and a growth part `g k`.

(i) `payout_vote`: if both parts are concave on `[0, 1]` and continuous, some share is beaten by no other share by any
    majority of weight (stage 494's `condorcet`).
(ii) `growth_not_chosen`: an explicit case where every owner strictly prefers `σ = 0` to the share that maximises the
     growth bound, so the vote can settle below the growth-maximising share.

Status: PROVED. Concavity is assumed, not derived: the min-of-sides bound of stage 537 is concave when both sides are
(e.g. affine), and payout `1 − σ` is affine. Owners who value payout highly may vote for less scale than growth
alone would pick; whether that is good is not a question this stage answers. -/
noncomputable section
open scoped BigOperators
open scoped Classical
open Set

namespace PayoutVote

variable {ι : Type*} [Fintype ι] [Nonempty ι]

/-- (i) Concave payout and growth parts: some share is beaten by no share. -/
theorem payout_vote (w : ι → ℝ) (hw : ∀ k, 0 ≤ w k) {p g : ι → ℝ → ℝ}
    (hp : ∀ k, ConcaveOn ℝ (Icc (0 : ℝ) 1) (p k)) (hg : ∀ k, ConcaveOn ℝ (Icc (0 : ℝ) 1) (g k))
    (hpc : ∀ k, ContinuousOn (p k) (Icc 0 1)) (hgc : ∀ k, ContinuousOn (g k) (Icc 0 1)) :
    ∃ m ∈ Icc (0 : ℝ) 1, ∀ σ ∈ Icc (0 : ℝ) 1,
      ∑ k, w k ≤ 2 * ∑ k ∈ Finset.univ.filter
        (fun k => p k σ + g k σ ≤ p k m + g k m), w k := by
  have hbest : ∀ k, ∃ t ∈ Icc (0 : ℝ) 1, ∀ σ ∈ Icc (0 : ℝ) 1, p k σ + g k σ ≤ p k t + g k t :=
    fun k => by
      obtain ⟨t, ht, hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.2 zero_le_one)
        ((hpc k).add (hgc k))
      exact ⟨t, ht, fun σ hσ => hmax hσ⟩
  choose t ht hmax using hbest
  obtain ⟨m, hm, hund, -⟩ := PoolVote.condorcet w t hw (fun k σ => p k σ + g k σ)
    (fun k => (hp k).add (hg k)) ht hmax
  exact ⟨m, hm, hund⟩

/-- Growth bound with sides `1 − σ` and `σ`: maximised at `σ = 1/2`. -/
def φ (σ : ℝ) : ℝ := min (1 - σ) σ

theorem φ_max : ∀ σ ∈ Icc (0 : ℝ) 1, φ σ ≤ φ (1 / 2) := by
  intro σ _
  unfold φ
  rcases le_total σ (1 / 2) with h | h
  · rw [min_eq_right (by linarith), min_eq_right (by norm_num)]; exact h
  · rw [min_eq_left (by linarith), min_eq_right (by norm_num)]; linarith

/-- (ii) Every owner with value `2 (1 − σ) + φ σ` strictly prefers `σ = 0` to the growth maximiser `1/2`. -/
theorem growth_not_chosen :
    (∀ σ ∈ Icc (0 : ℝ) 1, φ σ ≤ φ (1 / 2)) ∧ 2 * (1 - 1 / 2) + φ (1 / 2) < 2 * (1 - 0) + φ 0 := by
  refine ⟨φ_max, ?_⟩
  unfold φ
  norm_num

end PayoutVote

end

#print axioms PayoutVote.payout_vote
#print axioms PayoutVote.growth_not_chosen
