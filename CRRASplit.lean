import WealthSplit
import CorrelatedCRRA

/-! Stage 599 (draft): CRRA correlated failure pricing with households of different wealth.

Stage 598 prices correlated projects for one representative CRRA household (`c^e / e`, `e = 1 − γ`). Here there are
households of any wealth `w > 0` (total `W`) with the same `γ` and the same beliefs. Because CRRA utility is
homothetic, `(λ x)^e / e = λ^e · x^e / e`, and final wealth scales (stage 596 `scale`), so at the stage 598 prices:

(i)  `split_optimal`: holding the fraction `w/W` of every project is optimal for a household of wealth `w`.
(ii) with `WealthSplit.split_clears`, these fractions sum to one: every market clears.

So the CRRA prices, the covariance formula and the aggregate discount of stage 598 hold when ownership is spread over
households of any wealth. Status: PROVED ON PAPER, Lean draft not yet compiled. Different `γ` across households and
different beliefs with incomplete markets remain OPEN. -/
noncomputable section
open Finset

namespace CRRASplit
open CorrelatedFailure CorrelatedCRRA

variable {S J : Type*} [Fintype S] [Fintype J]

/-- (i) Holding the wealth share of every project is optimal for every CRRA household. -/
theorem split_optimal {pr : S → ℝ} {W e m : ℝ} {X : J → S → ℝ} (hp : ∀ s, 0 ≤ pr s) (he1 : e < 1)
    (he0 : e ≠ 0) (hW : 0 < W) (hc : ∀ s, 0 < m + D X s) {s0 : S} (h0p : 0 < pr s0)
    (hr : psi pr W X e m = 0) {w : ℝ} (hw : 0 < w) {b : J → ℝ}
    (hb : ∀ s, 0 < wealth w (priceC pr X e m) X b s) :
    UC pr w (priceC pr X e m) X e b ≤ UC pr w (priceC pr X e m) X e (fun _ => w / W) := by
  set q := priceC pr X e m with hq
  have hl : 0 < w / W := div_pos hw hW
  have hs : ∀ (a : J → ℝ) s, wealth w q X a s = (w / W) * wealth W q X (fun j => a j / (w / W)) s :=
    fun a s => WealthSplit.scale hW hw q X a s
  have hpos : ∀ (a : J → ℝ), (∀ s, 0 < wealth w q X a s) →
      ∀ s, 0 < wealth W q X (fun j => a j / (w / W)) s := by
    intro a ha s
    have := ha s
    rw [hs a s] at this
    exact (mul_pos_iff_of_pos_left hl).mp this
  have hU : ∀ (a : J → ℝ), (∀ s, 0 < wealth W q X (fun j => a j / (w / W)) s) →
      UC pr w q X e a = (w / W) ^ e * UC pr W q X e (fun j => a j / (w / W)) := by
    intro a ha
    unfold UC
    rw [mul_sum]
    refine sum_congr rfl fun s _ => ?_
    rw [hs a s, Real.mul_rpow hl.le (ha s).le]
    ring
  have hone : (fun j : J => (fun _ : J => w / W) j / (w / W)) = fun _ => 1 :=
    funext fun _ => div_self hl.ne'
  have h1pos : ∀ s, 0 < wealth W q X (fun j => (fun _ : J => w / W) j / (w / W)) s := by
    intro s; rw [hone, hq, wealth_one hp hc h0p hr s]; exact hc s
  rw [hU b (hpos b hb), hU _ h1pos, hone]
  have := optimal hp he1 he0 hc h0p hr (hpos b hb)
  rw [← hq] at this
  exact mul_le_mul_of_nonneg_left this (Real.rpow_nonneg hl.le e)

end CRRASplit

end

#print axioms CRRASplit.split_optimal
