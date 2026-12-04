import SequentialEconomy

/-! Stage 843: an infinite horizon with a budget at every date.

Time is an infinite sequence of periods `k = 0, 1, 2, …`. Each period is a finite sequential economy of stage 840:
it has its own dates `d ∈ D` (so production can take inputs at early dates of the period and deliver outputs at
later ones), its own goods, technologies, endowments and capital-call bounds, all of which may change from period to
period. Households and enterprises persist, and ownership shares are the same in every period. A household values a
whole infinite path by `Σ_k β^k U_k(x_k)` with `0 ≤ β < 1` and every `U_k` between `0` and `B`.

`infinite_sequential` proves that there is an infinite-horizon equilibrium: a price path for every period and date,
production plans and consumption paths such that, at every date of every period, enterprises maximise value,
markets clear, every household satisfies its budget for that date, and every owner's wealth at that date is positive;
and no infinite consumption path that satisfies every date budget gives a household higher discounted utility
(the infinite sum converges for every path).

Not claimed: production or storage that links one period to the next (a plan cannot carry goods across periods);
efficiency of the infinite path; uniqueness. Within a period the finite theory of 840 applies unchanged.
-/

noncomputable section
open scoped BigOperators
open Finset GEOverlap MaximumTheorem ArrowDebreu SequentialEconomy

namespace InfiniteSequential

variable {I J D G : Type*} [Fintype I] [Fintype J] [Fintype D] [Fintype G] [Nonempty D] [Nonempty G]
  [DecidableEq D] [DecidableEq G]

/-- Discounted utility of a bounded path is summable. -/
theorem summable_disc {β B : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) (u : ℕ → ℝ) (hu : ∀ k, 0 ≤ u k ∧ u k ≤ B) :
    Summable (fun k => β ^ k * u k) := by
  refine Summable.of_nonneg_of_le (fun k => mul_nonneg (pow_nonneg hβ0 k) (hu k).1)
    (fun k => ?_) ((summable_geometric_of_lt_one hβ0 hβ1).mul_right B)
  exact mul_le_mul_of_nonneg_left (hu k).2 (pow_nonneg hβ0 k)

/-- **An infinite-horizon sequential equilibrium.** -/
theorem infinite_sequential (E : ℕ → SeqEconomy I J D G) (hθ : ∀ k, (E k).θ = (E 0).θ)
    (hss : ∀ k (i : I) (x x' : D × G → ℝ), (E k).U i x < (E k).U i x' → ∀ t : ℝ, 0 < t → t < 1 →
      (E k).U i x < (E k).U i ((1 - t) • x + t • x'))
    {β B : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) (hU : ∀ k i x, 0 ≤ (E k).U i x ∧ (E k).U i x ≤ B) :
    ∃ p : ℕ → D × G → ℝ, ∃ x : ℕ → I → D × G → ℝ, ∃ y : ℕ → J → D × G → ℝ,
      (∀ k, p k ∈ Pset D G) ∧
      (∀ k j, y k j ∈ (E k).Y j ∧ ∀ y' ∈ (E k).Y j, val (p k) y' ≤ val (p k) (y k j)) ∧
      (∀ k s, ∑ i, x k i s ≤ ∑ i, (E k).ω i s + ∑ j, y k j s) ∧
      (∀ k i, (∀ s, 0 ≤ x k i s) ∧
        ∀ d, vd (p k) d (x k i) ≤ vd (p k) d ((E k).ω i) + ∑ j, (E 0).θ i j * vd (p k) d (y k j)) ∧
      (∀ k i d, 0 < vd (p k) d ((E k).ω i) + ∑ j, (E 0).θ i j * vd (p k) d (y k j)) ∧
      (∀ i, Summable (fun k => β ^ k * (E k).U i (x k i)) ∧
        ∀ x' : ℕ → D × G → ℝ, (∀ k s, 0 ≤ x' k s) →
          (∀ k d, vd (p k) d (x' k) ≤ vd (p k) d ((E k).ω i) + ∑ j, (E 0).θ i j * vd (p k) d (y k j)) →
          ∑' k, β ^ k * (E k).U i (x' k) ≤ ∑' k, β ^ k * (E k).U i (x k i)) := by
  choose p hp x y hy hx hf using fun k => (E k).sequential_equilibrium (hss k)
  refine ⟨p, x, y, hp, hy, hf, fun k i => ⟨(hx k i).1, fun d => hθ k ▸ (hx k i).2.1 d⟩,
    fun k i d => hθ k ▸ (E k).owner_solvent_each_date (p k) (hp k) (y k) (fun j => (hy k j).1) i d,
    fun i => ⟨summable_disc hβ0 hβ1 _ (fun k => hU k i _), fun x' hx'0 hx'b => ?_⟩⟩
  refine Summable.tsum_le_tsum (fun k => ?_) (summable_disc hβ0 hβ1 _ (fun k => hU k i _))
    (summable_disc hβ0 hβ1 _ (fun k => hU k i _))
  refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg hβ0 k)
  exact (hx k i).2.2 (x' k) (hx'0 k) (fun d => (hθ k).symm ▸ hx'b k d)

end InfiniteSequential

#print axioms InfiniteSequential.summable_disc
#print axioms InfiniteSequential.infinite_sequential
