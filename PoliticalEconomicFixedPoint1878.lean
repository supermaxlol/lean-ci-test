/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Shehzad Ahmed
-/
import InstitutionalConfigurationDynamics1877

/-!
# Political-economic fixed point (Stage 1878)

Plan objective (Phase J): establish a fixed-point or
equilibrium result for the coupled economy and governance
system, under explicit assumptions. The assumptions are
named, not hidden: (i) the institutional veto is active,
(ii) the capture boost does not exceed the Stage 1873 vote
margin, (iii) governance budget covers implementation,
monitoring and revision (Stage 1875). Under (i)-(iii) the
Stage 1877 dynamics reach, in at most `boost` periods, the
unique fixed configuration with zero capture boost, where
the derived policy is A, governable, and balances the Stage
1812 public budget on the dated path. Existence and
uniqueness are proved for the configuration dynamics, and
the equilibrium policy is the mechanism-derived one.

What is not claimed: unconditional existence. Above the
margin there is no fixed point in the captured region at
all -- the boost diverges linearly, proved below -- and
fixed points outside the assumptions need not be
contestable or governable: the brittle configuration is
fixed and ungovernable, the unvetoed configuration is fixed
with policy E. A general fixed-point theorem for arbitrary
mechanisms, ballots and feedback rules is OPEN, and Stage
1874's majority cycle is one reason it cannot be assumed.

Overlap audit (exact): Stage 1877 `nextConfig` /
`iterateConfig` / margin characterization, Stage 1873
derived policy and Stage 1812 balance via
`governmentPolicyChoice1873_PARTIAL`, Stage 1875 feasibility
composed. Repo fixed-point / equilibrium-existence modules
concern price-ownership equilibria under supplied
institutions; bridged by subject, not identified with this
governance-configuration fixed point. Superseded index
draft for 1878: 0 keep as-is.

**Status: PARTIAL.** Fixed point proved in-model under
(i)-(iii); general existence, uniqueness across regimes and
legitimacy OPEN. Counts 0 closed-conditional /
2 NEGATIVE-bounded / 10 PARTIAL unchanged. Merged to main;
not a tagged release.
-/

namespace InstitutionalAccessControl

/-- Below the margin the boost falls one per period until it
reaches zero: exact iterate formula. -/
theorem iterate_below_margin (budget : Nat) :
    ∀ (n boost : Nat), boost ≤ 3 → n ≤ boost →
      iterateConfig n ⟨boost, budget, true⟩ =
        ⟨boost - n, budget, true⟩
  | 0, boost, _, _ => by simp [iterateConfig]
  | n + 1, boost, hboost, hn => by
      have hstep : iterateConfig (n + 1) ⟨boost, budget, true⟩ =
          nextConfig (iterateConfig n ⟨boost, budget, true⟩) :=
        rfl
      rw [hstep,
        iterate_below_margin budget n boost hboost
          (Nat.le_of_succ_le hn)]
      have hfall := contestable_boost_falls (boost - n) budget
        (by omega)
      unfold nextConfig at hfall ⊢
      simp only [] at hfall ⊢
      have hpol : configPolicy ⟨boost - n, budget, true⟩ =
          some proposalA := by
        rw [configPolicy_veto_active]
        simp [show ¬ 5 < 2 + (boost - n) by omega]
      have hne : proposalA ≠ proposalB := by decide
      simp [hpol, hne]
      omega

/-- Above the margin the boost rises one per period without
bound: exact iterate formula in the captured region. -/
theorem iterate_above_margin (budget : Nat) :
    ∀ (n boost : Nat), 3 < boost →
      iterateConfig n ⟨boost, budget, true⟩ =
        ⟨boost + n, budget, true⟩
  | 0, boost, _ => by simp [iterateConfig]
  | n + 1, boost, hboost => by
      have hstep : iterateConfig (n + 1) ⟨boost, budget, true⟩ =
          nextConfig (iterateConfig n ⟨boost, budget, true⟩) :=
        rfl
      rw [hstep, iterate_above_margin budget n boost hboost]
      have hrise := captured_boost_rises (boost + n) budget
        (by omega)
      unfold nextConfig at hrise ⊢
      simp only [] at hrise ⊢
      have hpol : configPolicy ⟨boost + n, budget, true⟩ =
          some proposalB := by
        rw [configPolicy_veto_active]
        simp [show 5 < 2 + (boost + n) by omega]
      simp only [hpol, ↓reduceIte]
      congr 1

/-- Fixed configurations under an active veto are exactly
the zero-boost configurations: uniqueness in the regime. -/
theorem fixed_iff_zero_boost (boost budget : Nat) :
    nextConfig ⟨boost, budget, true⟩ = ⟨boost, budget, true⟩ ↔
      boost = 0 := by
  constructor
  · intro h
    by_cases hgt : 3 < boost
    · have hrise := captured_boost_rises boost budget hgt
      have : (nextConfig ⟨boost, budget, true⟩).captureBoost =
          boost := by rw [h]
      omega
    · have hfall := contestable_boost_falls boost budget
        (Nat.le_of_not_lt hgt)
      have : (nextConfig ⟨boost, budget, true⟩).captureBoost =
          boost := by rw [h]
      omega
  · intro h
    rw [h]
    have hne : proposalA ≠ proposalB := by decide
    simp [nextConfig, configPolicy_veto_active, hne]

/-- Headline (PARTIAL as a stage, proved in-model): under
the explicit assumptions -- veto active, boost at or below
the vote margin, budget at least the governability
requirement 65 -- the dynamics reach the zero-boost fixed
configuration within `boost` periods, that fixed point is
unique in the veto-active regime, its derived policy is A
and governable, and A balances the Stage 1812 public budget
on the Stage 1803/1810 dated path. -/
theorem politicalEconomicFixedPoint1878_PARTIAL
    (boost budget : Nat) (hboost : boost ≤ 3)
    (hbudget : 65 ≤ budget) :
    iterateConfig boost ⟨boost, budget, true⟩ =
        ⟨0, budget, true⟩ ∧
      nextConfig ⟨0, budget, true⟩ = ⟨0, budget, true⟩ ∧
      (∀ b : Nat,
        nextConfig ⟨b, budget, true⟩ = ⟨b, budget, true⟩ →
          b = 0) ∧
      configPolicy ⟨0, budget, true⟩ = some proposalA ∧
      configGovernable ⟨0, budget, true⟩ ∧
      GovernmentPolicyConditioned1812.publicBalance
          JointMarketOwnershipBalance1810.witnessPar1810 0
          JointMarketOwnershipBalance1810.witnessState1810
          (decodeProposal proposalA) = 0 := by
  refine ⟨?_, (fixed_iff_zero_boost 0 budget).2 rfl,
    fun b hb => (fixed_iff_zero_boost b budget).1 hb,
    by rw [configPolicy_veto_active]; simp, ⟨by
      simp [canonicalRequirements, proposalA]; omega,
      by simp [canonicalRequirements],
      by simp [canonicalRequirements]⟩,
    governmentPolicyChoice1873_PARTIAL.2.2.2.2.1⟩
  have h := iterate_below_margin budget boost boost hboost
    (Nat.le_refl boost)
  simpa using h

/-- Witness (Test A): boost 2, budget 80 reaches the
contestable fixed configuration in two periods, applying
the headline. -/
theorem witness_1878 :
    iterateConfig 2 ⟨2, 80, true⟩ = contestableConfig ∧
      nextConfig contestableConfig = contestableConfig ∧
      configPolicy contestableConfig = some proposalA :=
  ⟨(politicalEconomicFixedPoint1878_PARTIAL 2 80 (by decide)
      (by decide)).1,
    (politicalEconomicFixedPoint1878_PARTIAL 2 80 (by decide)
      (by decide)).2.1,
    by decide⟩

/-- NEGATIVE (Test B, assumptions dropped). Above the margin
no configuration is fixed and the boost diverges: boost 4
is at 14 after ten periods. The brittle configuration is a
fixed point that is not governable, and the unvetoed
configuration is a fixed point whose policy is E, not A.
Fixed-point existence alone settles neither contestability
nor governability; the assumptions do the work. -/
theorem fixed_point_assumptions_NEGATIVE :
    (∀ boost budget : Nat, 3 < boost →
      nextConfig ⟨boost, budget, true⟩ ≠
        ⟨boost, budget, true⟩) ∧
      iterateConfig 10 capturedConfig = ⟨14, 80, true⟩ ∧
      nextConfig brittleConfig = brittleConfig ∧
      ¬ configGovernable brittleConfig ∧
      nextConfig unvetoedConfig = unvetoedConfig ∧
      configPolicy unvetoedConfig = some proposalE := by
  refine ⟨fun boost budget hgt hfix =>
      absurd ((fixed_iff_zero_boost boost budget).1 hfix)
        (by omega),
    by decide, by decide, by
      intro h
      have h1 := h.1
      simp [brittleConfig, canonicalRequirements,
        proposalA] at h1, by decide, by decide⟩

-- Hollow audit (Test D): the fixed point is not the
-- configuration field projected. Configurations with the
-- same budget and veto but boosts 0 and 4 have opposite
-- dynamics -- one fixed, one diverging -- and the same
-- zero boost is fixed with policy A or E depending on the
-- veto leg.
theorem fixed_point_not_field_hollow :
    nextConfig ⟨0, 80, true⟩ = ⟨0, 80, true⟩ ∧
      nextConfig ⟨4, 80, true⟩ ≠ ⟨4, 80, true⟩ ∧
      configPolicy ⟨0, 80, true⟩ = some proposalA ∧
      configPolicy ⟨0, 80, false⟩ = some proposalE ∧
      nextConfig ⟨0, 80, false⟩ = ⟨0, 80, false⟩ := by
  refine ⟨by decide, by decide, by decide, by decide, by decide⟩

end InstitutionalAccessControl

#print axioms InstitutionalAccessControl.iterate_below_margin
#print axioms InstitutionalAccessControl.iterate_above_margin
#print axioms InstitutionalAccessControl.fixed_iff_zero_boost
#print axioms InstitutionalAccessControl.politicalEconomicFixedPoint1878_PARTIAL
#print axioms InstitutionalAccessControl.witness_1878
#print axioms InstitutionalAccessControl.fixed_point_assumptions_NEGATIVE
#print axioms InstitutionalAccessControl.fixed_point_not_field_hollow
