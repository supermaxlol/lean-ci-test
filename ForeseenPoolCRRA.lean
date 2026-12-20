import EquilibriumContinuity

/-! Stage 652: a foreseen pooling rate in stage 524 with different beliefs and any CRRA.

Stage 524 does not let households foresee the pooling rate when they buy. Stage 525 needs a continuous or
increasing vote map; 534 needs increasing differences, which fail (542); 550/554 need favourites that are continuous
in the anticipated rate, which 554 obtains from values that are jointly continuous and strictly concave; 554 left
both properties OPEN for 524's `VC` beyond log utility.

Strict concavity: stage 585 (`StrictPoolCRRA`), used through 645's `holder_strict`, for every `δ > −1`, whenever
own pre-pool income differs from the mean in some state the household thinks possible. Joint continuity: stage
651 (`EquilibriumContinuity`), from uniqueness + closed equilibrium set + compact range.

`foreseen_pool_of_supplied_equilibrium_graph`: when the market anticipates pooling rate `τ`, let `A k τ` be household `k`'s pre-pool income
(state by state) and `m τ` the mean. If these come from unique equilibria with closed graph and compact range,
positive, and each household's income differs from the mean in some state it thinks possible, then some `τ ∈ [0,1]`
is an equal-weight median of the favourite rates of households anticipating `τ`. With single-peaked values no rate
beats it in a one-household-one-vote majority (stage 494), so the rate households anticipate when they buy is the
rate they then vote for.

The pool rule is 524's: income after pooling at rate `t` is `(1 − t) a + t m` (`PoolVote.after`).
Not claimed: uniqueness of the foreseen rate. Households whose income equals the mean in every state they think
possible are indifferent and are excluded by hypothesis (`hdiff`). The 516 closed-graph and compact-range
conditions are verified on paper in 651.
Status: PARTIAL. Integrated and compiled in the library. -/
noncomputable section
open Set

namespace ForeseenPoolCRRA

/-- A foreseen pooling rate, any CRRA, different beliefs, from a supplied
unique equilibrium graph with closed graph and compact range. The graph
itself is not constructed here. -/
theorem foreseen_pool_of_supplied_equilibrium_graph {ι Sx : Type*} [Fintype ι] [DecidableEq ι] [Fintype Sx]
    {δ : ι → ℝ} (hδ : ∀ k, -1 < δ k) {π : ι → Sx → ℝ} (hπ : ∀ k s, 0 ≤ π k s)
    {Eq : ℝ → (ι → Sx → ℝ) × (ι → Sx → ℝ) × (ι → ℝ) → Prop}
    (hE : IsClosed {p : ℝ × ((ι → Sx → ℝ) × (ι → Sx → ℝ) × (ι → ℝ)) | Eq p.1 p.2})
    {f : ℝ → (ι → Sx → ℝ) × (ι → Sx → ℝ) × (ι → ℝ)} (hU : ∀ τ x, Eq τ x ↔ x = f τ)
    {K : Set ((ι → Sx → ℝ) × (ι → Sx → ℝ) × (ι → ℝ))} (hK : IsCompact K) (hfK : ∀ τ, f τ ∈ K)
    (hmean : ∀ τ k s, (f τ).2.1 k s = (∑ i, (f τ).1 i s) / Fintype.card ι)
    (hone : ∀ τ k, (f τ).2.2 k = 1)
    (hA : ∀ k τ s, 0 < (f τ).1 k s)
    (hdiff : ∀ k τ, ∃ s, 0 < π k s ∧ (f τ).1 k s ≠ (f τ).2.1 k s) :
    ∃ fav : ι → ℝ → ℝ, (∀ k τ, fav k τ ∈ Icc (0 : ℝ) 1 ∧ ∀ a ∈ Icc (0 : ℝ) 1,
        CombinedCycle.VC (δ k) (π k) ((f (BeliefVote.cl τ)).1 k) ((f (BeliefVote.cl τ)).2.1 k) a
          ≤ CombinedCycle.VC (δ k) (π k) ((f (BeliefVote.cl τ)).1 k) ((f (BeliefVote.cl τ)).2.1 k) (fav k τ)) ∧
      ∃ τ ∈ Icc (0 : ℝ) 1,
        (Fintype.card ι : ℝ) ≤ 2 * (Finset.univ.filter (fun k => fav k τ ≤ τ)).card ∧
        (Fintype.card ι : ℝ) ≤ 2 * (Finset.univ.filter (fun k => τ ≤ fav k τ)).card := by
  have hB : ∀ k τ s, 0 < (f τ).2.1 k s := fun k τ s => by
    rw [hmean]
    have hc : (0 : ℝ) < Fintype.card ι := by
      have : Nonempty ι := ⟨k⟩
      exact_mod_cast Fintype.card_pos
    exact div_pos (Finset.sum_pos (fun i _ => hA i τ s) ⟨k, Finset.mem_univ _⟩) hc
  obtain ⟨fav, hfav, τ, hτ, h1, h2⟩ := EquilibriumContinuity.foreseen_vote_unique hδ hπ hE hU hK hfK hA hB hdiff
    (fun k τ => by rw [hone]; exact zero_le_one)
  refine ⟨fav, hfav, τ, hτ, ?_, ?_⟩
  · simpa [hone, Finset.sum_const, Finset.card_univ] using h1
  · simpa [hone, Finset.sum_const, Finset.card_univ] using h2

end ForeseenPoolCRRA

end

#print axioms ForeseenPoolCRRA.foreseen_pool_of_supplied_equilibrium_graph
