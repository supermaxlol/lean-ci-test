/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Shehzad Ahmed
-/
import CanonicalJointTuple
import StochasticWorkerOwnerGEPartialDepreciation
import UnequalPatienceComputeGE
import LucasTransversality
import CanonicalJointTuple
import DatedJointExistence

/-!
# Stochastic joint, general parameters (Stage 1779)

Integrated in v2.34. Residual 4 of
`RESIDUAL_FEASIBILITY_AUDIT.md`, roadmap stage 1779. Stages
1770 and 1771 are imported, and
`deterministic_restriction_targets` states the two
deterministic objects a degenerate restriction would have to
land on: a Stage 1770 canonical joint equilibrium, from
`witness_equilibrium`, with its derived ballot and saving
coordinates, and a Stage 1771 dated joint equilibrium at
given primitives, from `dated_joint_existence_PARTIAL`. The
degenerate restriction below is still proved for the derived
stochastic objects themselves. Identification of the
stochastic economy with either deterministic tuple is OPEN:
the stochastic state is indexed by histories, which neither
deterministic tuple has, its capital, labour and consumption
paths are supplied fields of the base structure, and no
measurable selection or history-contingent fixed point in the
base derives them.
Legs from Stages 1697--1699, 1705 and 1720 are recomposed
here from the published base, not imported.

**Canonical discipline.** Primitives (supplied, legitimately): the
shock process and technology inside the Stage 1193 economy `E`,
parameters `α, γ, β, δ, δc`, heterogeneous patience `βi` with
distribution `dist`, and CRRA curvature `σ`. Derived outcomes
(never supplied fields): the history-contingent saving share
`shareAt`, aggregate patience `aggPatience βi dist`, factor
payments on every history, and the CRRA supergradient `c ^ (-σ)`.
The paths `E.K, E.L, E.C` inside `E` remain supplied fields of
the base structure; deriving them is the residual, and is not
hidden by this stage.

**Headline (PARTIAL).** `stochastic_joint_general_PARTIAL`, at
general `0 < δ < 1` (not only full depreciation, not only Markov):
(i) factor payments exhaust output on every history and date
(Stage 1193 `clearing_every_history`); (ii) the derived
history-contingent saving share equals the supplied-path share
expression and is strictly below the full-depreciation constant
`α * β` when `β < 1` (Stage 1193
`saving_share_state_contingent`); (iii) degenerate restriction:
when productivity is constant across states and capital is
history-independent, `shareAt` and output are history-independent
and equal their deterministic values; (iv) heterogeneous patience
aggregates inside the type bounds (Stage 1181
`aggregate_saving_heterogeneous`), and under the named
identification hypothesis `E.β = aggPatience βi dist` the share
formula holds at aggregate patience; (v) general-`σ` CRRA
supergradient support at interior consumption for every
`σ > 0`, `σ ≠ 1` (Stage 297 `crra_supergradient` at `p = 1 - σ`).

**Kill criterion applied.** A history-contingent joint fixed
point deriving the paths `E.K, E.L, E.C`, ownership successors
and prices from primitives, with heterogeneous patience and
general `σ` inside one equilibrium predicate and degenerate
restriction identified with the Stage 1771 deterministic tuple,
requires measurable-selection / correspondence existence over
histories that is not in the base. Per the kill criterion no
supplied path, selection or identification field is introduced
to fake it: the identification `E.β = aggPatience βi dist` is a
named hypothesis, the legs live on their named objects, and the
label is PARTIAL. Decision gate G3 (stochastic in the core
capstone vs deterministic core first) is not decided by this
draft; the audit recommendation is deterministic core first.

**Supplied vs derived.**

| Object | Status in this stage |
| --- | --- |
| Economy `E` incl. shock process, `α, γ, β, δ`, paths `E.K, E.L, E.C` | Supplied (base structure fields); paths not derived |
| Patience profile `βi`, distribution `dist`, bounds `b, B` | Supplied primitives |
| Curvature `σ > 0`, `σ ≠ 1`, interior `c > 0` | Supplied primitives |
| Identification `E.β = aggPatience βi dist` | Named hypothesis, not derived |
| `shareAt` formula, strict deviation below `α * β` at general `δ` | Derived (Stage 1193) |
| Factor exhaustion every history/date | Derived (Stage 1193) |
| Degenerate restriction of `shareAt` and output | Derived in-proof |
| Aggregate patience between type bounds | Derived (Stage 1181) |
| CRRA supergradient `c ^ (-σ)` support, all `σ ≠ 1` | Derived (Stage 297) |
| Deterministic restriction targets at Stages 1770 and 1771 | Derived there, composing both stages |
| Joint fixed point deriving paths/successors/prices; identification of the stochastic economy with either deterministic tuple; `σ = 1` log case in-equilibrium | Not claimed; PARTIAL residual, OPEN for the history-index mismatch stated above |

**NEGATIVE.** The constant share `α * β` is false at general
partial depreciation: `shareAt ≠ α * β` whenever `β < 1` and
`δ < 1`, on every history. Full-depreciation intuition does not
extend, and any capstone claiming a history-independent share at
general `δ` is claiming a false theorem.

**Non-vacuity.** At `α = β = δ = 1 / 2` the derived share at
unit capital and output is `0`, strictly below `α * β = 1 / 4`;
aggregate patience at `βi = (1 / 2, 3 / 4)`, equal distribution,
is `5 / 8`; at `σ = 2, c = 1` the supergradient is `1`.

**Status: PARTIAL. General-`δ` history-contingent legs,
degenerate restriction, heterogeneous-patience aggregation and
general-`σ` supergradient proved on their named objects, with
the deterministic restriction targets stated at Stages 1770
and 1771; the stochastic joint fixed point and identification
with either deterministic tuple not claimed, OPEN above.**
-/

namespace StochasticJointGeneral

open StochasticWorkerOwnerGEPartialDepreciation

/-- Derived history-contingent saving share at general
depreciation: Stage 1177 `saveShare` evaluated at the realised
productivity and capital of history `h`, date `t`. -/
noncomputable def shareAt {S ι : Type*} [Fintype S] [Fintype ι]
    (E : StochGE S ι) (h : ℕ → S) (t : ℕ) : ℝ :=
  PartialDepreciationHouseholdSaving.saveShare E.α E.β E.δ
    (E.K h t)
    (FactorPrices.output (E.tech.A (h t)) E.α (E.K h t) 1)

theorem output_pos {S ι : Type*} [Fintype S] [Fintype ι]
    (E : StochGE S ι) (h : ℕ → S) (t : ℕ) (hKt : 0 < E.K h t) :
    0 < FactorPrices.output (E.tech.A (h t)) E.α (E.K h t) 1 := by
  unfold FactorPrices.output
  have hA := E.tech.hA (h t)
  positivity

/-- The derived share equals the supplied-path share expression
of Stage 1193, at general `δ`. -/
theorem shareAt_eq {S ι : Type*} [Fintype S] [Fintype ι]
    (E : StochGE S ι) (h : ℕ → S) (t : ℕ) (hKt : 0 < E.K h t) :
    shareAt E h t
      = (E.β * StochasticOwnerSaving.wealth E.δ E.α (E.tech.A (h t))
            (E.K h t) - (1 - E.δ) * E.K h t)
          / FactorPrices.output (E.tech.A (h t)) E.α (E.K h t) 1 := by
  have hshare :=
    (saving_share_state_contingent E h t hKt).1.2.1
  unfold shareAt PartialDepreciationHouseholdSaving.saveShare
  rw [← hshare]

/-- At general partial depreciation the derived share is strictly
below the full-depreciation constant `α * β`. -/
theorem shareAt_lt {S ι : Type*} [Fintype S] [Fintype ι]
    (E : StochGE S ι) (h : ℕ → S) (t : ℕ) (hKt : 0 < E.K h t)
    (hβ1 : E.β < 1) (hδ1 : E.δ < 1) :
    shareAt E h t < E.α * E.β := by
  have hout := output_pos E h t hKt
  have hdev : 0 < (1 - E.β) * (1 - E.δ) * E.K h t
      / FactorPrices.output (E.tech.A (h t)) E.α (E.K h t) 1 :=
    div_pos (mul_pos (mul_pos (sub_pos.mpr hβ1) (sub_pos.mpr hδ1))
      hKt) hout
  unfold shareAt PartialDepreciationHouseholdSaving.saveShare
  linarith

/-- **Degenerate restriction.** Constant productivity and
history-independent capital make the derived share and output
history-independent, equal to their deterministic values. This is
restriction of the derived objects; identification with the
Stage 1771 deterministic tuple is not claimed (kill criterion). -/
theorem degenerate_restriction {S ι : Type*} [Fintype S] [Fintype ι]
    (E : StochGE S ι) {A₀ : ℝ} {K₀ L₀ C₀ : ℕ → ℝ}
    (hA : ∀ s, E.tech.A s = A₀)
    (hK : ∀ h t, E.K h t = K₀ t) (hL : ∀ h t, E.L h t = L₀ t)
    (hC : ∀ h t, E.C h t = C₀ t) (h h' : ℕ → S) (t : ℕ) :
    shareAt E h t
        = PartialDepreciationHouseholdSaving.saveShare E.α E.β E.δ
            (K₀ t) (FactorPrices.output A₀ E.α (K₀ t) 1) ∧
    shareAt E h t = shareAt E h' t ∧
    outPath E h t
      = ComputeAugmentedProduction.Y A₀ E.α E.γ (K₀ t) (L₀ t)
          (C₀ t) := by
  refine ⟨?_, ?_, ?_⟩
  · unfold shareAt
    rw [hA (h t), hK h t]
  · unfold shareAt
    rw [hA (h t), hA (h' t), hK h t, hK h' t]
  · unfold outPath
    rw [hA (h t), hK h t, hL h t, hC h t]

/-- **General-`σ` CRRA supergradient leg.** For every `σ > 0`,
`σ ≠ 1`, marginal utility `c ^ (-σ)` is positive and supports
the power utility at interior `c` on `x > 0` (Stage 297 at
`p = 1 - σ`). A leg, not an equilibrium claim. -/
theorem crra_supergradient_general {σ c : ℝ} (hσ : 0 < σ)
    (hσ1 : σ ≠ 1) (hc : 0 < c) :
    0 < c ^ (-σ) ∧ ∀ x : ℝ, 0 < x →
      1 / (1 - σ) * x ^ (1 - σ)
        ≤ 1 / (1 - σ) * c ^ (1 - σ) + c ^ (-σ) * (x - c) := by
  refine ⟨Real.rpow_pos_of_pos hc _, fun x hx => ?_⟩
  have hp : (1 - σ) ≠ 0 := sub_ne_zero.mpr (Ne.symm hσ1)
  have h := LucasTransversality.crra_supergradient (1 - σ) x c
    (by linarith) hp hx hc
  have hsg : c ^ (1 - σ - 1) = c ^ (-σ) := by
    congr 1
    ring
  rwa [hsg] at h

/-- **Headline (PARTIAL).** General-`δ` factor exhaustion on
every history, derived history-contingent share strictly below
`α * β`, degenerate restriction, heterogeneous-patience
aggregation with the share formula at aggregate patience under
the named identification hypothesis, and the general-`σ`
supergradient leg. The stochastic joint fixed point is not
claimed (kill criterion above). -/
theorem stochastic_joint_general_PARTIAL
    {S ι I : Type*} [Fintype S] [Fintype ι] [Fintype I]
    (E : StochGE S ι)
    {θ p : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) (hp : 0 < p)
    (hK : ∀ h t, 0 < E.K h t) (hL : ∀ h t, 0 < E.L h t)
    (hC : ∀ h t, 0 < E.C h t)
    (_hδ0 : 0 < E.δ) (hδ1 : E.δ < 1) (hβ1 : E.β < 1)
    (βi dist : I → ℝ) (b B : ℝ)
    (hdist : VotedOwnership.Simplex dist)
    (hb : ∀ i, b ≤ βi i) (hB : ∀ i, βi i ≤ B)
    (hβagg : E.β = UnequalPatienceComputeGE.aggPatience βi dist)
    {σ c : ℝ} (hσ : 0 < σ) (hσ1 : σ ≠ 1) (hc : 0 < c)
    (h : ℕ → S) (t : ℕ) :
    (∀ h t,
        ComputeAugmentedProduction.rentC (E.tech.A (h t)) E.α E.γ
            (E.K h t) (E.L h t) (E.C h t) * E.K h t
          + ComputeAugmentedProduction.wageC (E.tech.A (h t)) E.α E.γ
              (E.K h t) (E.L h t) (E.C h t) * E.L h t
          + ComputeAugmentedProduction.rC (E.tech.A (h t)) E.α E.γ
              (E.K h t) (E.L h t) (E.C h t) * E.C h t
          = outPath E h t) ∧
    shareAt E h t < E.α * E.β ∧
    shareAt E h t
      = PartialDepreciationHouseholdSaving.saveShare E.α
          (UnequalPatienceComputeGE.aggPatience βi dist) E.δ
          (E.K h t)
          (FactorPrices.output (E.tech.A (h t)) E.α (E.K h t) 1) ∧
    b ≤ UnequalPatienceComputeGE.aggPatience βi dist ∧
    UnequalPatienceComputeGE.aggPatience βi dist ≤ B ∧
    0 < c ^ (-σ) ∧
    (∀ x : ℝ, 0 < x →
      1 / (1 - σ) * x ^ (1 - σ)
        ≤ 1 / (1 - σ) * c ^ (1 - σ) + c ^ (-σ) * (x - c)) ∧
    (∀ (A₀ : ℝ) (K₀ L₀ C₀ : ℕ → ℝ),
      (∀ s, E.tech.A s = A₀) →
      (∀ h t, E.K h t = K₀ t) → (∀ h t, E.L h t = L₀ t) →
      (∀ h t, E.C h t = C₀ t) → ∀ h' : ℕ → S,
      shareAt E h t
          = PartialDepreciationHouseholdSaving.saveShare E.α E.β E.δ
              (K₀ t) (FactorPrices.output A₀ E.α (K₀ t) 1) ∧
      shareAt E h t = shareAt E h' t ∧
      outPath E h t
        = ComputeAugmentedProduction.Y A₀ E.α E.γ (K₀ t) (L₀ t)
            (C₀ t)) := by
  have hagg :=
    UnequalPatienceComputeGE.aggregate_saving_heterogeneous
      (β := βi)
  obtain ⟨hcpos, hsupp⟩ := crra_supergradient_general hσ hσ1 hc
  refine ⟨fun h t =>
      (clearing_every_history E hθ0 hθ1 hp hK hL hC).1 h t
        |>.2.2.2,
    shareAt_lt E h t (hK h t) hβ1 hδ1, ?_,
    hagg.2.1 dist hdist b hb, hagg.1 dist hdist B hB,
    hcpos, hsupp, fun A₀ K₀ L₀ C₀ hA hK' hL' hC' h' =>
      degenerate_restriction E hA hK' hL' hC' h h' t⟩
  unfold shareAt
  rw [hβagg]

/-- **NEGATIVE.** Constant share `α * β` fails at general partial
depreciation, on every history. -/
theorem constant_share_false_general_NEGATIVE
    {S ι : Type*} [Fintype S] [Fintype ι]
    (E : StochGE S ι) (h : ℕ → S) (t : ℕ) (hKt : 0 < E.K h t)
    (hβ1 : E.β < 1) (hδ1 : E.δ < 1) :
    shareAt E h t ≠ E.α * E.β :=
  ne_of_lt (shareAt_lt E h t hKt hβ1 hδ1)

/-- **Non-vacuity witness.** Derived share `0 < 1 / 4` at
`α = β = δ = 1 / 2`, aggregate patience `5 / 8`, supergradient
`1` at `σ = 2, c = 1`. -/
theorem witness_concrete :
    PartialDepreciationHouseholdSaving.saveShare (1 / 2) (1 / 2)
        (1 / 2) 1 1 = 0 ∧
    PartialDepreciationHouseholdSaving.saveShare (1 / 2) (1 / 2)
        (1 / 2) 1 1 < (1 / 2) * (1 / 2) ∧
    UnequalPatienceComputeGE.aggPatience
        (![1 / 2, 3 / 4] : Fin 2 → ℝ)
        (![1 / 2, 1 / 2] : Fin 2 → ℝ) = 5 / 8 ∧
    (1 : ℝ) ^ (-(2 : ℝ)) = 1 := by
  refine ⟨by norm_num [PartialDepreciationHouseholdSaving.saveShare],
    by norm_num [PartialDepreciationHouseholdSaving.saveShare], ?_,
    by norm_num⟩
  unfold UnequalPatienceComputeGE.aggPatience
  rw [Fin.sum_univ_two]
  norm_num

/-- **Canonical tuple bridge (non-vacuity only).** Stage 1770
has a strong joint equilibrium witness. This does not identify
the headline above with that tuple. Identification is OPEN. -/
theorem canonical_tuple_bridge :
    CanonicalJointTuple.StrongJointEquilibrium
      CanonicalJointTuple.witnessPrimitives
      (fun _ => CanonicalJointTuple.witnessState (1 / 2)) :=
  CanonicalJointTuple.witness_strong_equilibrium

/-- **Deterministic restriction targets, Stages 1770 and
1771.** There is a Stage 1770 canonical joint equilibrium at
the witness primitives, with ballot equal to shares and saving
fractions at the normalisation level at every date, by Stage
1770 `witness_equilibrium` and
`equilibrium_derived_coordinates`; and at any Stage 1771
primitives satisfying the named sign and endowment conditions
there is a Stage 1771 dated joint equilibrium with derived
saving fractions, ballot and positive capital, by Stage 1771
`dated_joint_existence_PARTIAL`. These are the deterministic
objects a degenerate restriction would land on. No
identification of the stochastic economy with either object
is claimed. -/
theorem deterministic_restriction_targets
    {I κ J : Type*} [Fintype I] [Fintype κ] [Fintype J]
    [Nonempty I]
    (par : DatedJointExistence.Primitives I κ J)
    (hβ : ∀ i, 0 < par.β i) (hA : 0 < par.A) (hα : 0 < par.α)
    (hδ : par.δ ≤ 1) (hK0 : 0 < par.K0)
    (hx0 : ∀ i, 0 < par.x0 i) (hx0sum : (∑ i, par.x0 i) = 1) :
    (∃ z : ℕ → CanonicalJointTuple.JointState (Fin 1) (Fin 1)
        (Fin 1),
      CanonicalJointTuple.JointEquilibrium
          CanonicalJointTuple.witnessPrimitives z ∧
        ∀ t, (z t).ballot = (z t).x ∧
          ∑ i, (z t).kappaS i
            = (1 / 3 : ℝ)) ∧
    ∃ z : ℕ → DatedJointExistence.JointState I κ J,
      DatedJointExistence.JointEquilibrium par z ∧
        (∀ t, (z t).kappa = DatedJointExistence.focKappa par) ∧
        (∀ t, (z t).ballot = (z t).x) ∧
        (∀ t, 0 < (z t).K) := by
  obtain ⟨z, hz, -, hkappa, hballot, -, hKpos⟩ :=
    DatedJointExistence.dated_joint_existence_PARTIAL par hβ hA
      hα hδ hK0 hx0 hx0sum
  refine ⟨⟨fun _ => CanonicalJointTuple.witnessState 1,
    CanonicalJointTuple.witness_equilibrium one_pos, fun t => ?_⟩,
    z, hz, hkappa, hballot, hKpos⟩
  obtain ⟨-, -, hb, -, -, hs⟩ :=
    CanonicalJointTuple.equilibrium_derived_coordinates
      (CanonicalJointTuple.witness_equilibrium one_pos) t
  refine ⟨hb, ?_⟩
  rw [hs]
  norm_num [CanonicalJointTuple.witnessPrimitives]

#print axioms
  StochasticJointGeneral.deterministic_restriction_targets

end StochasticJointGeneral

#print axioms StochasticJointGeneral.stochastic_joint_general_PARTIAL
#print axioms
  StochasticJointGeneral.constant_share_false_general_NEGATIVE
#print axioms StochasticJointGeneral.witness_concrete
#print axioms StochasticJointGeneral.canonical_tuple_bridge
