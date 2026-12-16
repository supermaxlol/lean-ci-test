/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Shehzad Ahmed
-/
import ContinuumAfriat
import ContinuumUnique
import InvariantLawRefinementLimit
import EndogenousWealthDistribution
import StationaryDistributionComputeGE

/-!
# Continuum limit identification (Stage 1761)

Separate draft in `drafts-1667-closure/`; not integrated into the
formal library and not published. Scope-extension block 1759--1769 of
`GAP_SWEEP2_1759_PLUS.md` (§2, proposed stage 1761; the Stage 1729
bridge output is not imported -- no separate draft is imported).
This file composes exact named published base theorems in-proof; it
redefines no equilibrium, law or distribution predicate. Legs are
stated as separate theorems and are never conjoined into one
continuum-equilibrium claim.

**Headline.** The identification is not in the base, and the legs
show why. Stages 330/331 are a continuum of *prices*, not of
agents: Afriat utility on a continuum price set
(`continuum_price_afriat_leg`, Stage 330
`ContinuumAfriat.debreu_constant_weight`) with unique demand
(`continuum_price_unique_leg`, Stage 331
`ContinuumUnique.debreu_constant_weight_unique`). Stage 1333
refines invariant laws over *finite* grids to a limit law in the
mean band with vanishing Lipschitz defect
(`finite_grid_refinement_leg`,
`InvariantLawRefinementLimit.invariant_law_refinement_limit`).
Stage 1352's long-run wealth distribution is a finite-agent share
path concentrating on the most patient holder
(`finite_agent_concentration_leg`,
`EndogenousWealthDistribution.witness_distribution` leg). None of
these identifies a continuum invariant law with the finite-agent
closure tuple's ownership/saving distribution, and selection is
genuinely obstructed: stationary laws need not be unique and need
not be approached (`stationary_selection_NEGATIVE`, Stage 1195
`StationaryDistributionComputeGE.stationary_not_unique_not_convergent`),
and without tightness stationary grid laws escape with no
convergent mean subsequence (`escaping_no_tightness_NEGATIVE`,
Stage 1333 `negative_escaping_no_tightness`).

**Kill criterion applied.** Identifying the finite-`N` closure
tuple with a continuum invariant law, interchanging the limits
`N → ∞`, `t → ∞` and the joint fixed point, or a law-of-large-
numbers / propagation-of-chaos step would each need supplied
fields (a continuum agent type with its clearing field; a coupling
of finite tuples to the limit law) that are not in the named base.
Those claims are PARTIAL and the stage stops at the separate legs
above; "general equilibrium" wording must keep the finite-`N`
scope exclusion until such a field is derived, not supplied.

**Supplied vs derived.**

| Object | Status in this stage |
| --- | --- |
| Continuum price set, grid sequence `Q`, band bounds, finite share path | Supplied (base hypotheses/fields) |
| Afriat utility / unique demand on continuum prices | Derived in-proof from Stage 330 / 331 named theorems |
| Finite-grid refinement limit, mean in band, defect tendsto zero | Derived in-proof from Stage 1333 named theorem |
| Finite-agent concentration tendsto `1` / `0` | Derived in-proof from Stage 1352 named theorem |
| Stationary non-uniqueness / non-convergence; escaping without tightness | Derived in-proof from Stage 1195 / 1333 named theorems |
| Continuum-agent equilibrium; tuple-to-invariant-law identification; limit interchange | Not claimed; PARTIAL residual, stage stops |

**NEGATIVE.** `stationary_selection_NEGATIVE`: two stationary laws
of one kernel give aggregates `0` and `1` for one observable, and a
stationary law need not be approached at all -- the limit law is
not selected by stationarity alone.

**Non-vacuity.** `witness_concrete`: at `p = q = 1` the two-state
stationary law is `![1 / 2, 1 / 2]` (Stage 1195
`two_state_closed_form` leg), so the stationary leg is inhabited.

**Status: PARTIAL (BRIDGE).** The separate legs and obstructions
are exact; continuum-limit identification is not discharged and
must not be quoted as closed.
-/

namespace ContinuumLimitIdentification

open Filter Topology

/-- **Continuum-price leg (Stage 330).** Afriat utility on a
continuum of prices. Not a continuum of agents. -/
theorem continuum_price_afriat_leg {S : Type*} [Fintype S]
    [DecidableEq S] (P : Set (S → ℝ)) (ε c : ℝ) (hε : 0 < ε)
    (hc : 0 < c) (k : S)
    (hP : ∀ q ∈ P, ∑ s, q s ^ 2 = 1)
    (hpos : ∀ q ∈ P, ∀ s, ε ≤ q s) (hne : P.Nonempty) :
    ∃ u : (S → ℝ) → ℝ, Continuous u ∧ ConcaveOn ℝ Set.univ u ∧
      (∀ y z : S → ℝ, (∀ s, y s ≤ z s) → (∃ s, y s < z s) →
        u y < u z) ∧
      ∀ p ∈ P, ContinuumAfriat.dot p
          (fun s => c * ContinuumAfriat.dirk k p s) = 0 ∧
        ∀ y, ContinuumAfriat.dot p y ≤ 0 →
          u y ≤ u (fun s => c * ContinuumAfriat.dirk k p s) :=
  ContinuumAfriat.debreu_constant_weight P ε c hε hc k hP hpos hne

/-- **Continuum-price uniqueness leg (Stage 331).** Unique demand
on a continuum of prices. Not a continuum of agents. -/
theorem continuum_price_unique_leg {S : Type*} [Fintype S]
    [DecidableEq S] (P : Set (S → ℝ)) (ε c : ℝ) (hε : 0 < ε)
    (hc : 0 < c) (k : S)
    (hP : ∀ q ∈ P, ∑ s, q s ^ 2 = 1)
    (hpos : ∀ q ∈ P, ∀ s, ε ≤ q s) (hne : P.Nonempty) :
    ∃ u : (S → ℝ) → ℝ, Continuous u ∧ ConcaveOn ℝ Set.univ u ∧
      (∀ y z : S → ℝ, (∀ s, y s ≤ z s) → (∃ s, y s < z s) →
        u y < u z) ∧
      ∀ p ∈ P, ContinuumUnique.dot p
          (fun s => c * ContinuumUnique.dirk k p s) = 0 ∧
        ∀ y, ContinuumUnique.dot p y ≤ 0 →
          y ≠ (fun s => c * ContinuumUnique.dirk k p s) →
          u y < u (fun s => c * ContinuumUnique.dirk k p s) :=
  ContinuumUnique.debreu_constant_weight_unique P ε c hε hc k hP
    hpos hne

/-- **Finite-grid refinement leg (Stage 1333).** Refinement data,
mean in band, Lipschitz defect tendsto zero. The grids are finite;
no continuum agent type appears. -/
theorem finite_grid_refinement_leg {S : Type*} [Fintype S]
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

/-- **Finite-agent wealth leg (Stage 1352).** The two-holder share
path concentrates: holder `1` tendsto `1`, holder `0` tendsto `0`.
Stated separately; not identified with any invariant law above. -/
theorem finite_agent_concentration_leg :
    Tendsto (fun t =>
          UnequalPatienceComputeGE.sharePath (1 / 4) 1
            ![1 / 2, 5 / 6] ![1 / 2, 1 / 2] t 1)
        atTop (𝓝 1) ∧
      Tendsto (fun t =>
          UnequalPatienceComputeGE.sharePath (1 / 4) 1
            ![1 / 2, 5 / 6] ![1 / 2, 1 / 2] t 0)
        atTop (𝓝 0) :=
  ⟨EndogenousWealthDistribution.witness_distribution.2.2.2.2.1,
    EndogenousWealthDistribution.witness_distribution.2.2.2.2.2.1⟩

/-- **NEGATIVE (Stage 1195).** Stationarity does not select the
limit law: non-unique stationary aggregates and non-convergence. -/
theorem stationary_selection_NEGATIVE :
    ∃ (P : Fin 2 → Fin 2 → ℝ) (μ ν f : Fin 2 → ℝ),
      MarkovStationary.Law μ ∧ InvariantLaws.Stationary P μ ∧
        MarkovStationary.Law ν ∧ InvariantLaws.Stationary P ν ∧
        StationaryDistributionComputeGE.StationaryAggregates μ f
          = 0 ∧
        StationaryDistributionComputeGE.StationaryAggregates ν f
          = 1 ∧
        ¬ StationaryDistributionComputeGE.ErgodicRegime P :=
  StationaryDistributionComputeGE.stationary_not_unique_not_convergent.2

/-- **NEGATIVE (Stage 1333).** Without tightness, stationary grid
laws escape: no bound and no convergent mean subsequence. -/
theorem escaping_no_tightness_NEGATIVE :
    ∃ (grid : ℕ → ComputeCapitalInvariantLaw.CapitalGrid (Fin 1))
        (μ : ℕ → Fin 1 → ℝ),
      (∀ n : ℕ, MarkovStationary.Law (μ n) ∧
        InvariantLaws.Stationary (fun _ _ => 1) (μ n)) ∧
      (∀ n : ℕ,
        ComputeCapitalInvariantLaw.gridMean (μ n) (grid n) = n) ∧
      (¬ ∃ B : ℝ, ∀ n : ℕ,
        ComputeCapitalInvariantLaw.gridMean (μ n) (grid n) ≤ B) ∧
      ¬ ∃ (L : ℝ) (φ : ℕ → ℕ), StrictMono φ ∧
        Tendsto (fun n =>
          ComputeCapitalInvariantLaw.gridMean (μ (φ n))
            (grid (φ n))) atTop (𝓝 L) :=
  InvariantLawRefinementLimit.negative_escaping_no_tightness

/-- **Non-vacuity witness.** Two-state stationary law at
`p = q = 1` (Stage 1195 closed form). -/
theorem witness_concrete :
    InvariantLaws.Stationary (MarkovShocks.kernel 1 1)
      ![1 / 2, 1 / 2] := by
  have h := (StationaryDistributionComputeGE.two_state_closed_form
    (p := 1) (q := 1) (by norm_num) (fun _ => 0)).1
  norm_num at h ⊢
  exact h

end ContinuumLimitIdentification

#print axioms ContinuumLimitIdentification.continuum_price_afriat_leg
#print axioms ContinuumLimitIdentification.continuum_price_unique_leg
#print axioms ContinuumLimitIdentification.finite_grid_refinement_leg
#print axioms
  ContinuumLimitIdentification.finite_agent_concentration_leg
#print axioms ContinuumLimitIdentification.stationary_selection_NEGATIVE
#print axioms ContinuumLimitIdentification.escaping_no_tightness_NEGATIVE
#print axioms ContinuumLimitIdentification.witness_concrete
