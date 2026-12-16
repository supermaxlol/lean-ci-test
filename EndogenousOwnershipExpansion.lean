/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import AutomationOwnership

/-!
# Endogenous ownership expansion (Stage 1434)

Roadmap 1417--1466, Milestone 24 (1432--1436), Stage 1434: study new
share issuance, cooperative ownership and participation -- how a
household with no ownership enters the ownership distribution without
wage income to buy in.

**Results.**

* `entrant_share_positive`: an entrant starting at zero receives a
  strictly positive share after one period of equal issuance at
  positive growth.
* `entrant_converges`: the entrant's share converges to the equal
  target under continued equal issuance.
* `cooperative_pool`: pooling members' shares gives the cooperative
  exactly the sum of member shares, and its dividend is the sum of
  member dividends.
* `no_issuance_no_entry_NEGATIVE` (NEGATIVE): with zero equal
  issuance, an entrant at zero stays at zero forever; participation
  does not expand by itself.
* `witness_concrete`: growth `1`, equal fraction `1/2`, target `1/4`:
  an entrant moves from `0` to `1/16` in one period.

**Supplied:** growth rate, equal-issuance fraction, target share,
member shares, profit.
**Derived:** entrant positivity and convergence, pooling identity,
the NEGATIVE and the witness arithmetic.

**Built on.** `AutomationOwnership.nextShare`, `shareAt`,
`pro_rata_preserves`, `universal_issuance_converges` (Stage 251),
cited as proved there.

**Status: PARTIAL.** Entry by issuance and pooling arithmetic are
proved as stated. Not yet joined: who authorises issuance, dilution
consent of existing holders, cooperative governance, eligibility rules.

**Not claimed.** No claim that issuance to entrants occurs, is lawful,
or is accepted by existing owners in any real setting.
-/

namespace EndogenousOwnershipExpansion

noncomputable section

open Finset Filter Topology

variable {H : Type*} [Fintype H]

theorem entrant_share_positive (growth frac target : ℝ)
    (hg : 0 < growth) (hf : 0 < frac) (ht : 0 < target) :
    0 < AutomationOwnership.nextShare growth frac target 0 := by
  unfold AutomationOwnership.nextShare
  apply div_pos _ (by linarith)
  nlinarith [mul_pos hg (mul_pos hf ht)]

theorem entrant_converges (growth frac target : ℝ)
    (hg : 0 < growth) (hf : 0 < frac) (hf1 : frac ≤ 1) :
    Tendsto (AutomationOwnership.shareAt growth frac target 0)
      atTop (𝓝 target) :=
  AutomationOwnership.universal_issuance_converges growth frac target 0
    hg hf hf1

theorem cooperative_pool (share : H → ℝ) (profit : ℝ) :
    (∑ h, share h) * profit = ∑ h, share h * profit := by
  rw [Finset.sum_mul]

/-- NEGATIVE: without equal issuance, entry never happens. -/
theorem no_issuance_no_entry_NEGATIVE (growth target : ℝ)
    (hg : 1 + growth ≠ 0) (t : ℕ) :
    AutomationOwnership.shareAt growth 0 target 0 t = 0 :=
  AutomationOwnership.pro_rata_preserves growth target 0 hg t

theorem witness_concrete :
    AutomationOwnership.nextShare 1 (1 / 2) (1 / 4) 0 = 1 / 16 ∧
    (0 : ℝ) < 1 / 16 := by
  exact ⟨by norm_num [AutomationOwnership.nextShare], by norm_num⟩

end

end EndogenousOwnershipExpansion

#print axioms EndogenousOwnershipExpansion.entrant_share_positive
#print axioms EndogenousOwnershipExpansion.entrant_converges
#print axioms EndogenousOwnershipExpansion.cooperative_pool
#print axioms EndogenousOwnershipExpansion.no_issuance_no_entry_NEGATIVE
#print axioms EndogenousOwnershipExpansion.witness_concrete
