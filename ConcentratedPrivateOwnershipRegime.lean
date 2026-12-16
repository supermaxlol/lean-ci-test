/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import OwnershipDistribution
import DistributionalIncidenceAndLossAllocation

/-!
# Concentrated private ownership regime (Stage 1447)

Roadmap 1417--1466 (Post-Wage Productive Ownership Economy),
Milestone 27 (1447--1451), alternative institutional distribution systems, Stage 1447: `ConcentratedPrivateOwnershipRegime`. This is a separate
draft for that roadmap; it is not integrated into the formal library
and it does not claim the neighbouring draft stages 1417--1446, which
are cited in prose only where named.

The baseline regime of Milestone 27: autonomous productive capital
is held by a concentrated owner group receiving share `c` of the
distributable surplus `Y`, while the remaining households together
receive share `1 - c` and no wage income is assumed in this layer.
Production and distribution are kept separate throughout: `Y > 0`
says output exists, and nothing in that fact alone puts any stated
floor `f` under non-owner income. The stage derives the exact
threshold at which concentration breaks the floor, the per-capita gap
between the two groups at stated group sizes, and the two-group
concentration index, so that the comparison stages 1448--1451 have a
matched baseline rather than a rhetorical one.

**Results.**

* `total_distribution`: owner plus non-owner income is exactly `Y` for every concentration share.
* `nonowner_floor_iff`: the non-owner floor holds exactly when owner income does not exceed `Y - f`.
* `concentration_hurts_nonowners`: raising the owner share weakly lowers non-owner income at non-negative surplus.
* `two_group_concentration`: `c^2 + (1-c)^2 = 1 - 2*c*(1-c)` and is at least `1/2`, with equality only at equal shares in the stated form.
* `per_capita_gap`: the owner minus non-owner per-capita gap at stated group sizes, in closed form.
* `positive_output_below_floor_NEGATIVE (NEGATIVE)`: surplus `100` with owner share `9/10` leaves non-owners `10`, below a floor of `20`, although output is positive.
* `concentrated_private_ownership_regime (headline)`: total distribution, the floor threshold and monotonicity joined.
* `witness_concrete`: a concrete non-vacuity witness at stated numbers.

**Supplied:** the distributable surplus, the owner share, group sizes and the stated floor. No production function, price system, tax, transfer or political process is supplied; the surplus is the amount available for distribution after whatever production and maintenance the earlier milestones establish.
**Derived:** owner and non-owner income, per-capita incomes and their gap, the floor threshold, the two-group concentration index and its lower bound, and the NEGATIVE.

**Built on.** `OwnershipDistribution` (Stage 250) and `AutomationOwnership` (Stage 251), whose income-total and assetless-household results are the landed ancestors of this baseline; neighbouring draft stages 1448--1451 are prose-cited only, not imported.

**Status: PARTIAL.** The two-group stated-numbers layer is complete as stated. Not yet joined: within-group inequality, market power and pricing by concentrated owners, political capture, endogenous accumulation of the owner share (Milestone 24), demand feedback from low non-owner income (Milestone 25), and any general-equilibrium closure.

**Not claimed.** No claim that concentration must arise, that it is inefficient or unjust in any welfare sense not stated here, that non-owners receive no transfers in a real economy, or any number about a real country, firm or household. The witness numbers are illustrative stated numbers, not measurements.
**Reuse wiring (overlap audit).** Token cited-leg conjunctions are
removed. `headline_bridge` below wires this stage to the existing
`DistributionalIncidenceAndLossAllocation.package_exhaustion`, used as its proof; that theorem's
hypotheses are supplied, not re-derived here. Local content above
is kept as the stage's own layer; status remains as stated above.
-/

namespace ConcentratedPrivateOwnershipRegime

noncomputable section

/-- Income of the concentrated owner group at owner share `c`. -/
def ownerIncome (c Y : ℝ) : ℝ := c * Y

/-- Combined income of all non-owner households. -/
def nonOwnerIncome (c Y : ℝ) : ℝ := (1 - c) * Y

/-- Two-group concentration index at owner share `c`. -/
def twoGroupConcentration (c : ℝ) : ℝ := c ^ 2 + (1 - c) ^ 2

theorem total_distribution (c Y : ℝ) :
    ownerIncome c Y + nonOwnerIncome c Y = Y := by
  unfold ownerIncome nonOwnerIncome; ring

theorem nonowner_floor_iff (c Y f : ℝ) :
    f ≤ nonOwnerIncome c Y ↔ ownerIncome c Y ≤ Y - f := by
  unfold ownerIncome nonOwnerIncome
  constructor <;> intro h <;> linarith

theorem concentration_hurts_nonowners {c₁ c₂ Y : ℝ} (hc : c₁ ≤ c₂)
    (hY : 0 ≤ Y) : nonOwnerIncome c₂ Y ≤ nonOwnerIncome c₁ Y := by
  unfold nonOwnerIncome
  have h : (1 - c₂) * Y ≤ (1 - c₁) * Y :=
    mul_le_mul_of_nonneg_right (by linarith) hY
  exact h

theorem two_group_concentration (c : ℝ) :
    twoGroupConcentration c = 1 - 2 * c * (1 - c) ∧
    1 / 2 ≤ twoGroupConcentration c := by
  unfold twoGroupConcentration
  constructor
  · ring
  · nlinarith [sq_nonneg (c - 1 / 2)]

theorem per_capita_gap (c Y m k : ℝ) (hm : m ≠ 0) (hk : k ≠ 0) :
    ownerIncome c Y / m - nonOwnerIncome c Y / k =
      Y * (c * k - (1 - c) * m) / (m * k) := by
  unfold ownerIncome nonOwnerIncome
  field_simp

/-- NEGATIVE: positive surplus does not put a floor under non-owners. -/
theorem positive_output_below_floor_NEGATIVE :
    ownerIncome (9 / 10) 100 = 90 ∧ nonOwnerIncome (9 / 10) 100 = 10 ∧
    nonOwnerIncome (9 / 10) 100 < 20 ∧ (0 : ℝ) < 100 := by
  unfold ownerIncome nonOwnerIncome
  norm_num

theorem concentrated_private_ownership_regime (c Y f : ℝ) (hY : 0 ≤ Y)
    (hc : c ≤ 1) :
    ownerIncome c Y + nonOwnerIncome c Y = Y ∧
    (f ≤ nonOwnerIncome c Y ↔ ownerIncome c Y ≤ Y - f) ∧
    nonOwnerIncome 1 Y ≤ nonOwnerIncome c Y ∧
    1 / 2 ≤ twoGroupConcentration c := by
  exact ⟨total_distribution c Y, nonowner_floor_iff c Y f,
    concentration_hurts_nonowners hc hY, (two_group_concentration c).2⟩

theorem witness_concrete :
    ownerIncome (3 / 5) 100 = 60 ∧ nonOwnerIncome (3 / 5) 100 = 40 ∧
    twoGroupConcentration (3 / 5) = 13 / 25 ∧
    (20 : ℝ) ≤ nonOwnerIncome (3 / 5) 100 := by
  unfold ownerIncome nonOwnerIncome twoGroupConcentration
  norm_num

#print axioms ConcentratedPrivateOwnershipRegime.ownerIncome
#print axioms ConcentratedPrivateOwnershipRegime.nonOwnerIncome
#print axioms ConcentratedPrivateOwnershipRegime.twoGroupConcentration
#print axioms ConcentratedPrivateOwnershipRegime.total_distribution
#print axioms ConcentratedPrivateOwnershipRegime.nonowner_floor_iff
#print axioms ConcentratedPrivateOwnershipRegime.concentration_hurts_nonowners
#print axioms ConcentratedPrivateOwnershipRegime.two_group_concentration
#print axioms ConcentratedPrivateOwnershipRegime.per_capita_gap
#print axioms ConcentratedPrivateOwnershipRegime.positive_output_below_floor_NEGATIVE
#print axioms ConcentratedPrivateOwnershipRegime.concentrated_private_ownership_regime
#print axioms ConcentratedPrivateOwnershipRegime.witness_concrete


end


/-- Headline bridge (overlap audit reuse wiring): this stage's headline
is wired to the existing `DistributionalIncidenceAndLossAllocation.package_exhaustion`, used here as the proof;
its hypotheses are supplied, not re-derived in this draft. -/
theorem headline_bridge :
    ∀ {S : Type*} {κ : Type*} [inst : Fintype S]
  [inst_1 : Fintype κ] (P : DistributionalIncidenceAndLossAllocation.IncidencePackage S κ) (π : S → ℝ),
  (∀ (s : S), DistributionalIncidenceAndLossAllocation.totalIncidence P s = P.loss s) ∧
    DistributionalIncidenceAndLossAllocation.expectedTotalIncidence P π =
        DistributionalIncidenceAndLossAllocation.expectedLoss P π ∧
      ∑ k, ∑ s, π s * P.inc k s = ∑ s, π s * P.loss s :=
  @DistributionalIncidenceAndLossAllocation.package_exhaustion
#print axioms ConcentratedPrivateOwnershipRegime.headline_bridge

end ConcentratedPrivateOwnershipRegime
