/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Shehzad Ahmed
-/
import PoliticalEconomicFixedPoint1878

/-!
# Institutional stability and basins (Stage 1879)

Plan objective (Phase J): analyze stability, local
conditions and basins of attraction. The plan forbids
hard-coding the earlier proposed phase-space boundaries
such as C ≈ 0.45 or Q ≈ 0.50: those numbers may enter only
from a fully specified and calibrated system. No such
constants appear here. The basin boundary in this system is
derived: it is the Stage 1873 vote margin -- household
seats for A (5) minus gatekeeper seats for B (2) -- and the
threshold theorem below proves the boundary is exactly that
margin, sharp on both sides: capture boost at most the
margin keeps the derived policy A and the dynamics in the
basin of the contestable fixed point; one unit above it
flips the policy to B and the dynamics diverge. If seats or
ballots change, the margin and the basin move with them;
nothing is calibrated to a universal constant.

Local stability is in the same derived units: perturbations
of the capture boost within the margin are absorbed (the
system returns to the fixed point), perturbations beyond it
are not, and budget perturbations that keep governability
do not move the fixed point at all.

Overlap audit (exact): Stage 1878 iterate formulas and
fixed-point characterization, Stage 1877 margin
characterization, Stage 1873 scores composed. Earlier
phase-space boundary proposals in the programme are bridged
by subject only and explicitly not imported as constants.
Superseded index draft for 1879: 0 keep as-is.

**Status: PARTIAL.** Basin characterized exactly in-model;
basins for richer state spaces, stochastic disturbances and
any calibrated boundary OPEN. Counts 0 closed-conditional /
2 NEGATIVE-bounded / 10 PARTIAL unchanged. Merged to main;
not a tagged release.
-/

namespace InstitutionalAccessControl

/-- The derived basin boundary: the Stage 1873 vote margin,
computed from seats and ballots as score A minus score B at
zero capture. Not a stipulated constant. -/
def captureMargin : Nat :=
  proposalScore canonicalMechanism proposalA -
    proposalScore canonicalMechanism proposalB

theorem captureMargin_eq : captureMargin = 3 := by decide

/-- Basin of attraction of the contestable fixed point:
veto active, capture boost within the derived margin,
budget governable. -/
def InContestableBasin (c : InstitutionConfig) : Prop :=
  c.vetoActive = true ∧ c.captureBoost ≤ captureMargin ∧
    65 ≤ c.budget

/-- Sharp threshold: under an active veto the derived policy
is A exactly when the boost is within the margin, and B
exactly when it exceeds the margin. The boundary is the
margin itself, with no slack on either side. -/
theorem basin_threshold_sharp (boost budget : Nat) :
    (configPolicy ⟨boost, budget, true⟩ = some proposalA ↔
        boost ≤ captureMargin) ∧
      (configPolicy ⟨boost, budget, true⟩ = some proposalB ↔
        captureMargin < boost) := by
  have hne : proposalA ≠ proposalB := by decide
  rw [configPolicy_veto_active, captureMargin_eq]
  constructor <;> constructor <;> intro h
  · by_cases hlt : 5 < 2 + boost
    · simp only [hlt, ↓reduceIte, Option.some.injEq] at h
      exact absurd h.symm hne
    · omega
  · simp [show ¬ 5 < 2 + boost by omega]
  · by_cases hlt : 5 < 2 + boost
    · omega
    · simp [hlt, hne] at h
  · simp [show 5 < 2 + boost by omega]

/-- Headline (PARTIAL as a stage, proved in-model): every
configuration in the basin reaches the zero-boost fixed
point within `captureBoost` periods and derives policy A
governably along the way; the basin boundary is the derived
margin; and the fixed point is locally stable -- any boost
perturbation within the margin returns, any budget
perturbation preserving governability leaves the fixed
point fixed. -/
theorem institutionalStabilityAndBasins1879_PARTIAL
    (c : InstitutionConfig) (hc : InContestableBasin c) :
    iterateConfig c.captureBoost c =
        ⟨0, c.budget, true⟩ ∧
      nextConfig ⟨0, c.budget, true⟩ = ⟨0, c.budget, true⟩ ∧
      configPolicy c = some proposalA ∧
      configGovernable ⟨0, c.budget, true⟩ ∧
      captureMargin =
        proposalScore canonicalMechanism proposalA -
          proposalScore canonicalMechanism proposalB := by
  obtain ⟨hveto, hboost, hbudget⟩ := hc
  obtain ⟨boost, budget, veto⟩ := c
  simp only [] at hveto hboost hbudget ⊢
  subst hveto
  have h := politicalEconomicFixedPoint1878_PARTIAL boost budget
    (by rw [captureMargin_eq] at hboost; exact hboost) hbudget
  exact ⟨h.1, h.2.1,
    (basin_threshold_sharp boost budget).1.2 hboost, h.2.2.2.2.1,
    rfl⟩

/-- Witness (Test A): the margin-edge configuration, boost
exactly 3, is in the basin and returns to the contestable
fixed point; local stability at the boundary itself. -/
theorem witness_1879 :
    InContestableBasin ⟨3, 80, true⟩ ∧
      iterateConfig 3 ⟨3, 80, true⟩ = contestableConfig ∧
      configPolicy ⟨3, 80, true⟩ = some proposalA :=
  ⟨⟨rfl, by decide, by decide⟩, by decide, by decide⟩

/-- NEGATIVE (Test B, boundary crossed by one unit). Boost
4 -- margin plus one -- derives B, leaves every basin
condition that matters, and diverges; dropping the veto at
boost 0 derives E instead of A; dropping budget below
governability keeps policy A but loses governability at the
fixed point. Each basin condition is load-bearing, and the
threshold is sharp, not approximate. -/
theorem basin_boundary_NEGATIVE :
    ¬ InContestableBasin ⟨4, 80, true⟩ ∧
      configPolicy ⟨4, 80, true⟩ = some proposalB ∧
      iterateConfig 5 ⟨4, 80, true⟩ = ⟨9, 80, true⟩ ∧
      ¬ InContestableBasin ⟨0, 80, false⟩ ∧
      configPolicy ⟨0, 80, false⟩ = some proposalE ∧
      ¬ InContestableBasin ⟨0, 60, true⟩ ∧
      ¬ configGovernable ⟨0, 60, true⟩ := by
  refine ⟨by
      intro h
      have h2 := h.2.1
      rw [captureMargin_eq] at h2
      dsimp only at h2
      omega, by decide, by decide, by
      intro h
      simp [InContestableBasin] at h, by decide, by
      intro h
      have h2 := h.2.2
      dsimp only at h2
      omega, by
      intro h
      have h1 := h.1
      simp [canonicalRequirements,
        proposalA] at h1⟩

-- Hollow audit (Test D): the basin is not a concentration
-- threshold renamed. Gamma is 1/3 for configurations inside
-- and outside the basin alike, while basin membership tracks
-- the derived margin, veto and budget legs separately; and
-- the margin moves with the mechanism -- doubling gatekeeper
-- seats would change score B and hence the boundary, which
-- no hard-coded constant could express.
theorem basin_not_concentration_hollow :
    gamma canonicalMatrix canonicalHolders = 1 / 3 ∧
      InContestableBasin ⟨3, 80, true⟩ ∧
      ¬ InContestableBasin ⟨4, 80, true⟩ ∧
      proposalScore canonicalMechanism proposalA = 5 ∧
      proposalScore canonicalMechanism proposalB = 2 ∧
      captureMargin = 3 ∧
      proposalScore
          { canonicalMechanism with weights := [5, 3, 4] }
          proposalB = 4 := by
  refine ⟨gamma_canonical, ⟨rfl, by decide, by decide⟩, by
      intro h
      have h2 := h.2.1
      rw [captureMargin_eq] at h2
      dsimp only at h2
      omega, by decide, by decide, captureMargin_eq, by decide⟩

end InstitutionalAccessControl

#print axioms InstitutionalAccessControl.captureMargin_eq
#print axioms InstitutionalAccessControl.basin_threshold_sharp
#print axioms InstitutionalAccessControl.institutionalStabilityAndBasins1879_PARTIAL
#print axioms InstitutionalAccessControl.witness_1879
#print axioms InstitutionalAccessControl.basin_boundary_NEGATIVE
#print axioms InstitutionalAccessControl.basin_not_concentration_hollow
