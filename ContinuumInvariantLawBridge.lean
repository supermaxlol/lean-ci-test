/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Shehzad Ahmed
-/
import InvariantLawRefinementLimit
import InvariantLaws

/-!
# Continuum agents / invariant law bridge (Stage 1729)

Separate draft in `drafts-1667-closure/`; not integrated into the
formal library and not published. Scope block 1729--1738 of
`ROADMAP_COMPLETE_1667_1758.md`. This file composes exact named
published base theorems in-proof; it redefines no equilibrium
predicate and imports no separate draft. Duplicate handling:
BRIDGE only -- where the base already proves the scope statement,
this stage names and extracts it, it does not reprove it.

**Headline.** Finite-grid invariant laws refine to a limit law in the mean band with vanishing Lipschitz defect (`invariant_law_refinement_limit`, composing `InvariantLawRefinementLimit.invariant_law_refinement_limit`); the two-state law is the concrete stationary instance (`InvariantLaws.two_state_law`). No continuum-agent (measure-space) equilibrium is in the base: the refinement limit is over finite grids, and a supplied continuum type with its own clearing field would be a new supplied field.

**Kill criterion applied.** Any coordinate this scope would need
beyond the named base hypotheses (a new supplied field, or an
identification of this leg with the Stage 1656/1716 joint tuple)
is labelled PARTIAL below and the stage stops there. Legs are
stated separately; unidentified tuples are never conjoined into
one equilibrium claim.

**Supplied vs derived.**

| Object | Status in this stage |
| --- | --- |
| Grid sequence `Q`, band bounds, Lipschitz test functions | Supplied (base hypotheses/fields) |
| Refinement data, mean in band, defect tendsto zero; two-state stationary law | Derived in-proof from the named base theorem |
| Continuum (non-atomic) agent equilibrium; identification of the limit law with the joint tuple's distribution | Not claimed; PARTIAL residual |

**NEGATIVE.** `escaping_no_tightness_NEGATIVE`: stationary laws on escaping grids have no tight bound and no convergent subsequence of means (`InvariantLawRefinementLimit.negative_escaping_no_tightness`) -- tightness is a hypothesis, not automatic.

**Non-vacuity.** `witness_concrete`: at `p = q = 1` the stationary law is `![1/2, 1/2]`.

**Status: PARTIAL (BRIDGE).** The base leg is exact; the scope
residual named above is not discharged and must not be quoted
as closed.
-/

namespace ContinuumInvariantLawBridge

open Filter Topology

/-- **Headline (BRIDGE).** Refinement limit extracted from
`InvariantLawRefinementLimit.invariant_law_refinement_limit`. -/
theorem invariant_law_refinement_limit {S : Type*} [Fintype S]
    (Q : InvariantLawRefinementLimit.GridSequence S) [Nonempty S] :
    ∃ R : InvariantLawRefinementLimit.RefinementData S, R.seq = Q ∧
      (∀ n : ℕ, R.seq.lo ≤ InvariantLawRefinementLimit.meanSeq R n ∧
        InvariantLawRefinementLimit.meanSeq R n ≤ R.seq.hi) ∧
      (∀ (f : ℝ → ℝ) (L : ℝ),
        InvariantLawRefinementLimit.LipschitzBound f L →
        Tendsto (InvariantLawRefinementLimit.defectSeq R f) atTop
          (𝓝 0)) := by
  obtain ⟨R, hseq, hband, -, hdefect, -⟩ :=
    InvariantLawRefinementLimit.invariant_law_refinement_limit Q
  exact ⟨R, hseq, hband, hdefect⟩

/-- **NEGATIVE.** Without tightness, stationary grid laws escape:
no bound and no convergent mean subsequence. -/
theorem escaping_no_tightness_NEGATIVE :
    ∃ (grid : ℕ → ComputeCapitalInvariantLaw.CapitalGrid (Fin 1))
        (μ : ℕ → Fin 1 → ℝ),
      (∀ n : ℕ, MarkovStationary.Law (μ n) ∧
        InvariantLaws.Stationary (fun _ _ => 1) (μ n)) ∧
      (∀ n : ℕ, ComputeCapitalInvariantLaw.gridMean (μ n) (grid n)
        = n) ∧
      (¬ ∃ B : ℝ, ∀ n : ℕ,
        ComputeCapitalInvariantLaw.gridMean (μ n) (grid n) ≤ B) := by
  obtain ⟨grid, μ, hlaw, hmean, hbound, -⟩ :=
    InvariantLawRefinementLimit.negative_escaping_no_tightness
  exact ⟨grid, μ, hlaw, hmean, hbound⟩

/-- **Non-vacuity witness.** Two-state stationary law at `p = q = 1`. -/
theorem witness_concrete :
    InvariantLaws.Stationary (MarkovShocks.kernel 1 1)
      ![1 / 2, 1 / 2] := by
  have h := InvariantLaws.two_state_law (p := 1) (q := 1) (by norm_num)
  norm_num at h ⊢
  exact h

end ContinuumInvariantLawBridge

#print axioms ContinuumInvariantLawBridge.invariant_law_refinement_limit
#print axioms ContinuumInvariantLawBridge.escaping_no_tightness_NEGATIVE
#print axioms ContinuumInvariantLawBridge.witness_concrete
