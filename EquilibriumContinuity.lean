import BeliefVote

/-! Stage 651: continuity of unique equilibria in a parameter; discharges stage 645's continuity input.

Stage 645 (`BeliefVote.foreseen_vote`) finds a design mixture `τ` that anticipates the share-weighted vote. It
assumes that incomes `A k τ s`, `B k τ s` and voting weights `w k τ` move continuously with `τ`. Here that input
follows from uniqueness:

(i)   `closed_graph_cont`: a map into a compact Hausdorff space with closed graph is continuous (projection along a
      compact factor is closed).
(ii)  `cont_of_unique`: if the equilibrium set `{(τ, x) : Eq τ x}` is closed, each `τ` has exactly one equilibrium
      outcome `f τ`, and all outcomes lie in one compact set `K`, then `f` is continuous.
(iii) `foreseen_vote_unique`: stage 645's conclusion holds with continuity replaced by uniqueness + closed graph +
      compact range of the outcome `(A, B, w)`.

Instance (on paper): stage 516 (`MixedCrra`) with payoffs `(1 − τ) D0 + τ D1`, continuous in `τ`. Uniqueness: state
wealth is unique (`mixed_unique`), and holdings are unique when payoff columns are independent (`hinj`). Closed
graph: the equilibrium conditions (`CEq`: positive prices, Kuhn–Tucker, clearing) are finitely many equalities and
weak inequalities in functions continuous where state wealth is positive. Compact range: holdings lie in
`[0, K]`. Prices lie in the bounded supply-inverse range. State wealth is bounded above by output, and below by
516's interior bound, which is continuous in the payoffs and so uniform on `τ ∈ [0, 1]`.
Status: (i)–(iii) PROVED ON PAPER, Lean draft compiled in the library; instance verification PROVED ON PAPER. -/
noncomputable section
open Set Filter Topology

namespace EquilibriumContinuity

variable {T X : Type*} [TopologicalSpace T] [TopologicalSpace X]

/-- (i) Closed graph into a compact space gives continuity. -/
theorem closed_graph_cont [CompactSpace X] {f : T → X} (hG : IsClosed {p : T × X | p.2 = f p.1}) :
    Continuous f := by
  refine continuous_iff_isClosed.2 fun C hC => ?_
  have e : f ⁻¹' C = Prod.fst '' ({p : T × X | p.2 = f p.1} ∩ (univ ×ˢ C)) := by
    ext t
    constructor
    · intro ht
      exact ⟨(t, f t), ⟨rfl, trivial, ht⟩, rfl⟩
    · rintro ⟨⟨a, b⟩, ⟨hb, -, hbC⟩, rfl⟩
      have hb' : b = f a := hb
      show f a ∈ C
      rw [← hb']; exact hbC
  rw [e]
  exact isClosedMap_fst_of_compactSpace _ (hG.inter (isClosed_univ.prod hC))

/-- (ii) Unique equilibria with a closed equilibrium set and compact range move continuously. -/
theorem cont_of_unique {Eq : T → X → Prop} (hE : IsClosed {p : T × X | Eq p.1 p.2}) {f : T → X}
    (hU : ∀ τ x, Eq τ x ↔ x = f τ) {K : Set X} (hK : IsCompact K) (hfK : ∀ τ, f τ ∈ K) :
    Continuous f := by
  have : CompactSpace K := isCompact_iff_compactSpace.1 hK
  let g : T → K := fun τ => ⟨f τ, hfK τ⟩
  have hG : IsClosed {p : T × K | p.2 = g p.1} := by
    have hc : Continuous fun p : T × K => (p.1, (p.2 : X)) :=
      continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)
    have : {p : T × K | p.2 = g p.1} = (fun p : T × K => (p.1, (p.2 : X))) ⁻¹' {p : T × X | Eq p.1 p.2} := by
      ext ⟨τ, x⟩
      simp only [mem_ofPred_eq, mem_preimage, hU]
      constructor
      · intro h; rw [h]
      · intro h; exact Subtype.ext h
    rw [this]; exact hE.preimage hc
  exact continuous_subtype_val.comp (closed_graph_cont hG)

/-- (iii) Stage 645 with the continuity input replaced by uniqueness. The outcome at `τ` is
`(A τ, B τ, w τ)`: incomes under each design and voting weights. -/
theorem foreseen_vote_unique {ι Sx : Type*} [Fintype ι] [DecidableEq ι] [Fintype Sx]
    {δ : ι → ℝ} (hδ : ∀ k, -1 < δ k) {π : ι → Sx → ℝ} (hπ : ∀ k s, 0 ≤ π k s)
    {Eq : ℝ → (ι → Sx → ℝ) × (ι → Sx → ℝ) × (ι → ℝ) → Prop}
    (hE : IsClosed {p : ℝ × ((ι → Sx → ℝ) × (ι → Sx → ℝ) × (ι → ℝ)) | Eq p.1 p.2})
    {f : ℝ → (ι → Sx → ℝ) × (ι → Sx → ℝ) × (ι → ℝ)} (hU : ∀ τ x, Eq τ x ↔ x = f τ)
    {K : Set ((ι → Sx → ℝ) × (ι → Sx → ℝ) × (ι → ℝ))} (hK : IsCompact K) (hfK : ∀ τ, f τ ∈ K)
    (hA : ∀ k τ s, 0 < (f τ).1 k s) (hB : ∀ k τ s, 0 < (f τ).2.1 k s)
    (hdiff : ∀ k τ, ∃ s, 0 < π k s ∧ (f τ).1 k s ≠ (f τ).2.1 k s) (hw0 : ∀ k τ, 0 ≤ (f τ).2.2 k) :
    ∃ fav : ι → ℝ → ℝ, (∀ k τ, fav k τ ∈ Icc (0 : ℝ) 1 ∧ ∀ a ∈ Icc (0 : ℝ) 1,
        CombinedCycle.VC (δ k) (π k) ((f (BeliefVote.cl τ)).1 k) ((f (BeliefVote.cl τ)).2.1 k) a
          ≤ CombinedCycle.VC (δ k) (π k) ((f (BeliefVote.cl τ)).1 k) ((f (BeliefVote.cl τ)).2.1 k) (fav k τ)) ∧
      ∃ τ ∈ Icc (0 : ℝ) 1,
        ∑ k, (f τ).2.2 k ≤ 2 * ∑ k ∈ Finset.univ.filter (fun k => fav k τ ≤ τ), (f τ).2.2 k ∧
        ∑ k, (f τ).2.2 k ≤ 2 * ∑ k ∈ Finset.univ.filter (fun k => τ ≤ fav k τ), (f τ).2.2 k := by
  have hf := cont_of_unique hE hU hK hfK
  exact BeliefVote.foreseen_vote (A := fun k τ s => (f τ).1 k s) (B := fun k τ s => (f τ).2.1 k s)
    (w := fun k τ => (f τ).2.2 k) hδ hπ
    (fun k s => by fun_prop)
    (fun k s => by fun_prop)
    hA hB hdiff (fun k => (continuous_apply k).comp (continuous_snd.comp (continuous_snd.comp hf))) hw0

/-- Connect witness (Stage 651): `cont_of_unique` for the constant equilibrium
correspondence `Eq τ x := x = 0` on `ℝ` with compact range `{0}`: the unique
equilibrium outcome is continuous in the parameter. -/
theorem witness_cont_of_unique :
    Continuous (fun _ : ℝ => (0 : ℝ)) := by
  refine cont_of_unique (Eq := fun (_ : ℝ) (x : ℝ) => x = 0) (f := fun _ : ℝ => (0 : ℝ)) (K := {(0 : ℝ)}) ?_ (fun τ x => Iff.rfl)
    isCompact_singleton (fun _ => rfl)
  have h : IsClosed {p : ℝ × ℝ | p.2 = 0} :=
    isClosed_eq continuous_snd continuous_const
  exact h

/-- Connect NEGATIVE (Stage 651): dropping the named hypothesis `hG`
(closed graph) in `closed_graph_cont`, same one-parameter shape: the jump
function `fun x => if x = 0 then 1 else 0` is not continuous. -/
theorem closed_graph_cont_NEGATIVE :
    ¬ Continuous (fun x : ℝ => if x = 0 then (1 : ℝ) else 0) := by
  intro hcont
  have hseq : Filter.Tendsto (fun n : ℕ => (1 : ℝ) / (n + 1)) Filter.atTop
      (nhds 0) := by
    have h : Filter.Tendsto (fun n : ℕ => (1 : ℝ) / (n + 1)) Filter.atTop
        (nhds 0) := tendsto_one_div_add_atTop_nhds_zero_nat
    exact h
  have hcomp := (hcont.tendsto 0).comp hseq
  have hval : ∀ n : ℕ, (fun x : ℝ => if x = 0 then (1 : ℝ) else 0)
        ((1 : ℝ) / (n + 1)) = 0 := by
    intro n
    have hne : (1 : ℝ) / (n + 1) ≠ 0 :=
      div_ne_zero one_ne_zero (ne_of_gt (by positivity : (0 : ℝ) < n + 1))
    simp only [hne, ite_false]
  have hcomp' : Filter.Tendsto (fun _ : ℕ => (0 : ℝ)) Filter.atTop
      (nhds 1) := by
    have h := hcomp.congr hval
    simpa only [ite_true] using h
  have hlim := tendsto_nhds_unique hcomp' tendsto_const_nhds
  norm_num at hlim

end EquilibriumContinuity

end

#print axioms EquilibriumContinuity.closed_graph_cont
#print axioms EquilibriumContinuity.cont_of_unique
#print axioms EquilibriumContinuity.foreseen_vote_unique
#print axioms EquilibriumContinuity.witness_cont_of_unique
#print axioms EquilibriumContinuity.closed_graph_cont_NEGATIVE
