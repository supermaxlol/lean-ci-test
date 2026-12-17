/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Shehzad Ahmed
-/
import KappaCompatibilityAudit

/-!
# Sector allocation derived, summing to capital (Stage 1792)

Status: PARTIAL. Puzzle piece: dated sector coordinate was
`sector = cap`, so sector sum was total capacity, not capital
(Stage 1785 obstruction). Correction: allocation is derived
from primitive sector capacities as shares of current capital,
`sectorAlloc par K j = K * cap j / ∑ cap`. It is nonnegative
when capacities are, positive exactly on positive-capacity
sectors, zero exactly on zero-capacity sectors, and sums to
`K` at every date of the same dated path. No allocation outcome
is supplied; `cap` is primitive technology/capacity data and
`K` is the path coordinate. Not claimed: the old dated
`StateLegs` sector leg has not yet been restated in
`DatedJointExistence`, entry-cost active set identification,
or sector output shares. Kill criterion: zero total capacity
cannot allocate positive capital; NEGATIVE below.
-/

namespace SectorAllocationDerived

open DatedJointExistence

variable {I κ J : Type*} [Fintype I] [Fintype κ] [Fintype J]
  [Nonempty I]

/-- Derived sector allocation: capital distributed in
primitive capacity proportions. -/
noncomputable def sectorAlloc (par : Primitives I κ J)
    (K : ℝ) : J → ℝ :=
  fun j => K * par.cap j / ∑ l, par.cap l

omit [Fintype I] [Fintype κ] [Nonempty I] in
/-- Allocation sums to capital. Composition is arithmetic on
the derived definition; headline below applies it on path. -/
theorem sectorAlloc_sum (par : Primitives I κ J) (K : ℝ)
    (hcap : (∑ j, par.cap j) ≠ 0) :
    ∑ j, sectorAlloc par K j = K := by
  unfold sectorAlloc
  rw [← Finset.sum_div, ← Finset.mul_sum]
  field_simp

omit [Fintype I] [Fintype κ] [Nonempty I] in
theorem sectorAlloc_nonneg (par : Primitives I κ J)
    {K : ℝ} (hK : 0 ≤ K) (hcap : ∀ j, 0 ≤ par.cap j)
    (hcapsum : 0 < ∑ j, par.cap j) :
    ∀ j, 0 ≤ sectorAlloc par K j := by
  intro j
  unfold sectorAlloc
  exact div_nonneg (mul_nonneg hK (hcap j)) hcapsum.le

omit [Fintype I] [Fintype κ] [Nonempty I] in
/-- Complementary slackness against primitive capacity:
positive allocation exactly on positive-capacity sectors. -/
theorem sectorAlloc_pos_iff (par : Primitives I κ J)
    {K : ℝ} (hK : 0 < K) (hcap : ∀ j, 0 ≤ par.cap j)
    (hcapsum : 0 < ∑ j, par.cap j) (j : J) :
    0 < sectorAlloc par K j ↔ 0 < par.cap j := by
  unfold sectorAlloc
  constructor
  · intro h
    by_contra hj
    have hj0 : par.cap j = 0 := le_antisymm (le_of_not_gt hj) (hcap j)
    rw [hj0] at h
    simp at h
  · intro hj
    exact div_pos (mul_pos hK hj) hcapsum

/-- **Headline PARTIAL.** Same dated path as Stage 1790:
derived sector allocation sums to capital every date, with
capacity complementary slackness. Other coordinates are the
path coordinates themselves. -/
theorem sector_allocation_same_path_PARTIAL
    (par : Primitives I κ J)
    (hbeta : ∀ i, 0 < par.β i) (hA : 0 < par.A)
    (hα : 0 < par.α) (hα1 : par.α < 1) (hδ : par.δ ≤ 1)
    (hK0 : 0 < par.K0) (hx0 : ∀ i, 0 < par.x0 i)
    (hx0sum : (∑ i, par.x0 i) = 1) (hLbar : 0 < par.Lbar)
    (hcap : ∀ j, 0 ≤ par.cap j)
    (hcapsum : 0 < ∑ j, par.cap j) :
    ∃ z : ℕ → JointState I κ J, JointEquilibrium par z ∧
      (∀ t, CorrectedSuccessorLeg par (z t)) ∧
      ∀ t, (∑ j, sectorAlloc par (z t).K j) = (z t).K ∧
        (∀ j, 0 ≤ sectorAlloc par (z t).K j) ∧
        (∀ j, 0 < sectorAlloc par (z t).K j ↔ 0 < par.cap j) := by
  obtain ⟨z, hz, hcorr, -, -, -⟩ :=
    OnePathCapstone.one_path_capstone_PARTIAL par hbeta hA hα hα1
      hδ hK0 hx0 hx0sum hLbar
  refine ⟨z, hz, hcorr, fun t => ?_⟩
  have hK : 0 < (z t).K := (hz.1 t).1
  exact ⟨sectorAlloc_sum par (z t).K hcapsum.ne',
    sectorAlloc_nonneg par hK.le hcap hcapsum,
    fun j => sectorAlloc_pos_iff par hK hcap hcapsum j⟩

/-- **Witness.** Headline applied at witness primitives:
capacity `1/4`, capital `1`, derived allocation `1`. -/
theorem witness_concrete :
    ∃ z : ℕ → JointState (Fin 1) (Fin 1) (Fin 1),
      JointEquilibrium witnessPar z ∧
      (∑ j, sectorAlloc witnessPar (z 0).K j) = (z 0).K ∧
      sectorAlloc witnessPar (z 0).K 0 = 1 := by
  obtain ⟨z, hz, -, h⟩ := sector_allocation_same_path_PARTIAL
    witnessPar (fun _ => by norm_num [witnessPar])
    (by norm_num [witnessPar]) (by norm_num [witnessPar])
    (by norm_num [witnessPar]) (by norm_num [witnessPar])
    (by norm_num [witnessPar])
    (fun _ => by norm_num [witnessPar])
    (by simp [witnessPar]) (by norm_num [witnessPar])
    (fun _ => by norm_num [witnessPar])
    (by norm_num [witnessPar])
  refine ⟨z, hz, (h 0).1, ?_⟩
  rw [hz.2.2.2.1]
  norm_num [sectorAlloc, witnessPar]

/-- **NEGATIVE.** Dropping positive total capacity: zero
capacity allocates zero, not positive capital, same formula. -/
theorem zero_capacity_NEGATIVE :
    ¬ (∑ j : Fin 1, sectorAlloc
        { witnessPar with cap := fun _ => 0 } 1 j) = 1 := by
  norm_num [sectorAlloc]

end SectorAllocationDerived

#print axioms SectorAllocationDerived.sectorAlloc_sum
#print axioms SectorAllocationDerived.sectorAlloc_nonneg
#print axioms SectorAllocationDerived.sectorAlloc_pos_iff
#print axioms
  SectorAllocationDerived.sector_allocation_same_path_PARTIAL
#print axioms SectorAllocationDerived.witness_concrete
#print axioms SectorAllocationDerived.zero_capacity_NEGATIVE
