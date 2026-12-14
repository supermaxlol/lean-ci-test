import RetentionIdeal
import CombinedCycle

/-! Stage 745 (draft): ideal retention rates derived for CRRA households (723's assumed concavity, affine case).

Household `k` has relative risk aversion `1 + δ_k` (`δ_k > −1`; `δ_k = 0` is log), beliefs `π_k ≥ 0`, and
resources `a_k(s) > 0` if the whole surplus is paid out and `Y_k(s) > 0` if it is all retained, affine in between:
`(1 − λ)·a_k(s) + λ·Y_k(s)` (524/PoolVote `after`). Its value of the rate is 524's `VC δ_k π_k a_k Y_k λ`.
(i)   `crra_ideals`: every household has an ideal rate in `[0,1]` (524 `VC_continuousOn` + 723 `ideal_exists`).
(ii)  `crra_voted_undefeated`: the weighted median of these ideal rates is undefeated by majority for the
      households' own expected CRRA utilities (524 `VC_concave` + 723 `voted_undefeated`).
So for one-period affine payouts, 712's ideal points and single-peakedness are derived for every CRRA level.
Not claimed: concavity of continuation values inside 711's infinite loop (still OPEN); strategic voting.
Status: PROVED (REPL-clean 2026-12-01). -/
noncomputable section
open scoped BigOperators
open scoped Classical
open Finset Set

namespace RetentionCRRA
open RetentionVote RetentionIdeal CombinedCycle

variable {Sx ι : Type*} [Fintype Sx] [Fintype ι]

omit [Fintype ι] in
/-- (i) Ideal rates exist. -/
theorem crra_ideals (δ : ι → ℝ) {π a Y : ι → Sx → ℝ} (ha : ∀ k s, 0 < a k s) (hY : ∀ k s, 0 < Y k s) :
    ∃ tk : ι → ℝ, ∀ k, tk k ∈ Icc (0 : ℝ) 1 ∧
      ∀ x ∈ Icc (0 : ℝ) 1, VC (δ k) (π k) (a k) (Y k) x ≤ VC (δ k) (π k) (a k) (Y k) (tk k) := by
  have := fun k => ideal_exists (VC_continuousOn (δ k) (p := π k) (ha k) (hY k))
  choose tk htk hmax using this
  exact ⟨tk, fun k => ⟨htk k, hmax k⟩⟩

/-- (ii) The weighted median of the ideal rates is undefeated. -/
theorem crra_voted_undefeated {δ : ι → ℝ} (hδ : ∀ k, -1 < δ k) {π a Y : ι → Sx → ℝ}
    (hπ : ∀ k s, 0 ≤ π k s) (ha : ∀ k s, 0 < a k s) (hY : ∀ k s, 0 < Y k s)
    {w : ι → ℝ} (hw : ∀ k, 0 ≤ w k) :
    ∃ tk : ι → ℝ, (∀ k, tk k ∈ Icc (0 : ℝ) 1 ∧
      ∀ x ∈ Icc (0 : ℝ) 1, VC (δ k) (π k) (a k) (Y k) x ≤ VC (δ k) (π k) (a k) (Y k) (tk k)) ∧
      ∀ x ∈ Icc (0 : ℝ) 1, ∑ k, w k ≤ 2 * ∑ k ∈ univ.filter
        (fun k => VC (δ k) (π k) (a k) (Y k) x ≤ VC (δ k) (π k) (a k) (Y k) (rmed w tk)), w k := by
  obtain ⟨tk, htk⟩ := crra_ideals δ (π := π) ha hY
  refine ⟨tk, htk, fun x hx => ?_⟩
  exact voted_undefeated (Vk := fun k => VC (δ k) (π k) (a k) (Y k)) hw
    (fun k => VC_concave (hδ k) (hπ k) (ha k) (hY k)) (fun k => (htk k).1) (fun k => (htk k).2) x hx

end RetentionCRRA

end

#print axioms RetentionCRRA.crra_voted_undefeated
