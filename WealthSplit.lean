import CorrelatedFailure

/-! Stage 596 (draft): correlated failure pricing with many households of different wealth.

Stage 595 prices several projects with correlated failures for one representative log household. Here there are
finitely many households `i` with wealth `w i > 0`, total `W = ∑ w i`, the same beliefs `p` and log utility.
At the stage 595 prices:

(i)  `scale`: a household with wealth `w` holding `b` has final wealth `(w/W) ×` the representative wealth from holding
     `b / (w/W)`.
(ii) `split_optimal`: holding the fraction `w/W` of every project is optimal for a household of wealth `w`.
(iii) `split_clears`: these fractions sum to one, so every project market clears with heterogeneous wealth.

So the prices, the covariance formula and the aggregate discount of stage 595 hold unchanged when ownership is spread
over households of any wealth. Status: PROVED ON PAPER, Lean draft not yet compiled. Different beliefs across
households with correlated projects (incomplete markets) and CRRA remain OPEN. -/
noncomputable section
open Finset

namespace WealthSplit
open CorrelatedFailure

variable {S J I : Type*} [Fintype S] [Fintype J] [Fintype I]

omit [Fintype S] in
/-- (i) Wealth scaling. -/
theorem scale {W w : ℝ} (hW : 0 < W) (hw : 0 < w) (q : J → ℝ) (X : J → S → ℝ) (b : J → ℝ) (s : S) :
    wealth w q X b s = (w / W) * wealth W q X (fun j => b j / (w / W)) s := by
  have hW' := hW.ne'
  have hw' := hw.ne'
  unfold wealth
  have e1 : w / W * W = w := by field_simp
  have e2 : ∑ j, w / W * (q j * (b j / (w / W))) = ∑ j, q j * b j :=
    sum_congr rfl fun j _ => by field_simp
  have e3 : ∑ j, w / W * (b j / (w / W) * X j s) = ∑ j, b j * X j s :=
    sum_congr rfl fun j _ => by field_simp
  rw [mul_add, mul_sub, mul_sum, mul_sum, e1, e2, e3]

/-- (ii) Holding the wealth share of every project is optimal. -/
theorem split_optimal {p : S → ℝ} {W m : ℝ} {X : J → S → ℝ} (hp : ∀ s, 0 ≤ p s) (hp1 : ∑ s, p s = 1)
    (hW : 0 < W) (hc : ∀ s, 0 < m + D X s) (hr : phi p W X m = 0) {w : ℝ} (hw : 0 < w) {b : J → ℝ}
    (hb : ∀ s, 0 < wealth w (price p W X m) X b s) :
    U p w (price p W X m) X b ≤ U p w (price p W X m) X (fun _ => w / W) := by
  set q := price p W X m with hq
  have hl : 0 < w / W := div_pos hw hW
  have hs : ∀ (a : J → ℝ) s, wealth w q X a s = (w / W) * wealth W q X (fun j => a j / (w / W)) s :=
    fun a s => scale hW hw q X a s
  have hpos : ∀ (a : J → ℝ), (∀ s, 0 < wealth w q X a s) →
      ∀ s, 0 < wealth W q X (fun j => a j / (w / W)) s := by
    intro a ha s
    have := ha s
    rw [hs a s] at this
    exact (mul_pos_iff_of_pos_left hl).mp this
  have hU : ∀ (a : J → ℝ), (∀ s, 0 < wealth W q X (fun j => a j / (w / W)) s) →
      U p w q X a = Real.log (w / W) + U p W q X (fun j => a j / (w / W)) := by
    intro a ha
    unfold U
    have e : ∀ s, p s * Real.log (wealth w q X a s)
        = Real.log (w / W) * p s + p s * Real.log (wealth W q X (fun j => a j / (w / W)) s) := by
      intro s
      rw [hs a s, Real.log_mul hl.ne' (ha s).ne']; ring
    rw [sum_congr rfl fun s _ => e s, sum_add_distrib, ← mul_sum, hp1, mul_one]
  have hone : (fun j : J => (fun _ : J => w / W) j / (w / W)) = fun _ => 1 :=
    funext fun _ => div_self hl.ne'
  have h1pos : ∀ s, 0 < wealth W q X (fun j => (fun _ : J => w / W) j / (w / W)) s := by
    intro s; rw [hone, hq, wealth_one hp1 hW hc hr s]; exact hc s
  rw [hU b (hpos b hb), hU _ h1pos, hone]
  have := optimal hp hp1 hW hc hr (hpos b hb)
  rw [← hq] at this
  linarith

/-- (iii) Wealth shares sum to one: every project market clears. -/
theorem split_clears {w : I → ℝ} {W : ℝ} (hW : 0 < W) (hsum : ∑ i, w i = W) :
    ∑ i, w i / W = 1 := by
  rw [← sum_div, hsum, div_self hW.ne']

end WealthSplit

end

#print axioms WealthSplit.scale
#print axioms WealthSplit.split_optimal
#print axioms WealthSplit.split_clears
