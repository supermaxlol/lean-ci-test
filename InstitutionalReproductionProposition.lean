/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import UnifiedConstitution

/-!
# InstitutionalReproductionProposition (Stage 1586)

TEER roadmap 1517--1616, Stage 1586: `InstitutionalReproductionProposition`. Separate draft, not
integrated into the formal library. Overlap-audit class:
BRIDGE (EXTENDS/NEW in audit). It does not redefine the canonical state, the viability
kernel, ESC settlement, ownership rights, organs, or Gamma.

**Headline.** `headline` is wired directly to the audit-named existing
theorem `UnifiedConstitution.unified_constitution` (imported from `UnifiedConstitution`): it applies that theorem to
the same objects and derives the feasible optimal allocation conjuncts of the existence statement. There is no token cited leg
and no conjunction with an unrelated scalar margin.

**Scalar layer.** Kept as the stage interface quantity with its criterion theorems; it is a stated-number layer, not derived from the imported objects, and the headline does not depend on it.
The NEGATIVE is the boundary/failure case at explicit numbers and
`witness_concrete` is the non-vacuity witness at stated numbers.

**Results.** `ReproductionMargins`, `weakestReproductionMargin`, `weakest_le_capacity`, `weakest_le_budget`, `weakest_pos_of_all_pos`, `zero_budget_margin_NEGATIVE`, `headline`, `witness_concrete`.

**Supplied:** the hypotheses of `UnifiedConstitution.unified_constitution` and the stated numbers in
the NEGATIVE/witness. **Derived:** the headline corollary above.

**Built on.** `UnifiedConstitution`: `UnifiedConstitution.unified_constitution`, applied in `headline`.

**Status: PARTIAL.** The bridge/interface layer above is complete as
stated. Not yet joined: derivation of the scalar interface quantities
from the canonical economy, the full roadmap dynamics, and empirical
measurement. 

**Not claimed.** No new proof of `UnifiedConstitution.unified_constitution`, no measured-economy claim,
and no claim that the stated witness numbers are measurements.
-/

namespace InstitutionalReproductionProposition

structure ReproductionMargins where
  capacityMargin : ℝ
  budgetMargin : ℝ
  legitimacyMargin : ℝ

def weakestReproductionMargin (s : ReproductionMargins) : ℝ :=
  min (min s.capacityMargin s.budgetMargin) s.legitimacyMargin

theorem weakest_le_capacity (s : ReproductionMargins) :
    weakestReproductionMargin s ≤ s.capacityMargin :=
  le_trans (min_le_left _ _) (min_le_left _ _)

theorem weakest_le_budget (s : ReproductionMargins) :
    weakestReproductionMargin s ≤ s.budgetMargin :=
  le_trans (min_le_left _ _) (min_le_right _ _)

theorem weakest_pos_of_all_pos (s : ReproductionMargins) :
    0 < s.capacityMargin → 0 < s.budgetMargin → 0 < s.legitimacyMargin → 0 < weakestReproductionMargin s :=
  by intro h1 h2 h3; unfold weakestReproductionMargin; exact lt_min (lt_min h1 h2) h3

/-- NEGATIVE: the boundary/failure case stated in the header, at
explicit numbers. -/
theorem zero_budget_margin_NEGATIVE :
    weakestReproductionMargin ⟨3, 0, 3⟩ = 0 ∧ ¬ 0 < weakestReproductionMargin ⟨3, 0, 3⟩ :=
  by unfold weakestReproductionMargin; norm_num

/-- Headline bridge/interface corollary: applies `UnifiedConstitution.unified_constitution` to the
same objects and derives the quantified statement, instantiated whole. -/
theorem headline {H : Type*} [inst : Fintype H] [inst_1 : Nonempty H] {δ wv yo : H → ℝ} {al be : ℝ → ℝ} {πp wf B k : ℝ} {g A c δs : ℝ} {ι : Type*} [inst_2 : Fintype ι] {cp v : ι → ℝ} {Eg : ℝ} {z : ι → ℝ} {δb K0 Q : ℝ} {δt : ℕ → ℝ} {Lmax T : ℝ} (h1 : (∀ (h : H), 0 < δ h)) (h2 : (∀ (h : H), δ h < 1)) (h3 : (∀ (h : H), 0 < wv h)) (h4 : (∀ (h : H), 0 < yo h)) (h5 : Continuous al) (h6 : Continuous be) (h7 : al 1 * (B + k) ≤ k) (h8 : 0 < g) (h9 : c < A) (h10 : 0 ≤ δs) (h11 : δs < UnanimousTranche.dmin δ) (h12 : 0 < IncomeFixedPoint.S δ wv yo 1) (h13 : TrancheFromProduction.val δs (TrancheFromProduction.D g A c) ≤ IncomeFixedPoint.S δ wv yo 1) (h14 : 0 ≤ GeneralEvidence.flg πp (TrancheFromProduction.D g A c) wf al be 1) (h15 : (∀ (i : ι), 0 ≤ cp i)) (h16 : 0 ≤ Eg) (h17 : EnergyAllocation.feasible cp Eg z) (h18 : 0 ≤ δb) (h19 : δb < EnergyAllocation.value v z) (h20 : 0 < K0) (h21 : (∀ (t : ℕ), δt t ≤ δb)) (h22 : 0 ≤ Q) (h23 : Q ≤ (EnergyAllocation.value v z - δb) * K0) (h24 : 0 < Lmax) (h25 : Lmax < IncomeFixedPoint.S δ wv yo 1) (h26 : 0 < T) :
    ∃ x, EnergyAllocation.feasible cp Eg x ∧ ∀ (x' : ι → ℝ), EnergyAllocation.feasible cp Eg x' → EnergyAllocation.value v x' ≤ EnergyAllocation.value v x := by
  obtain ⟨x, hfeas, hopt, _rest⟩ := @UnifiedConstitution.unified_constitution H inst inst_1 δ wv yo h1 h2 h3 h4 al be h5 h6 πp wf B k h7 g A c δs h8 h9 h10 h11 h12 h13 h14 ι inst_2 cp v Eg h15 h16 z h17 δb K0 Q δt h18 h19 h20 h21 h22 h23 Lmax T h24 h25 h26
  exact ⟨x, hfeas, hopt⟩
theorem witness_concrete : weakestReproductionMargin ⟨4, 3, 5⟩ = 3 ∧ 0 < weakestReproductionMargin ⟨4, 3, 5⟩ :=
  by unfold weakestReproductionMargin; norm_num

end InstitutionalReproductionProposition

#print axioms InstitutionalReproductionProposition.ReproductionMargins
#print axioms InstitutionalReproductionProposition.weakestReproductionMargin
#print axioms InstitutionalReproductionProposition.weakest_le_capacity
#print axioms InstitutionalReproductionProposition.weakest_le_budget
#print axioms InstitutionalReproductionProposition.weakest_pos_of_all_pos
#print axioms InstitutionalReproductionProposition.zero_budget_margin_NEGATIVE
#print axioms InstitutionalReproductionProposition.headline
#print axioms InstitutionalReproductionProposition.witness_concrete
