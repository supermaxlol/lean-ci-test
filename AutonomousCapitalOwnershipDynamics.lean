/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import AutomationOwnership

/-!
# Autonomous capital ownership dynamics (Stage 1432)

Roadmap 1417--1466, Milestone 24 (1432--1436), Stage 1432: model how
ownership of autonomous capital evolves over time, using the Stage 251
issuance dynamics: the stock grows at rate `growth`, a fraction `frac`
of new units is issued equally (target share `target`), the rest pro
rata.

**Results.**

* `deviation_contracts`: deviation from the target share is multiplied
  by the contraction rate each period, hence equals rate^t times the
  initial deviation.
* `shares_sum_preserved`: if initial shares sum to one and the target
  is the equal share, shares sum to one at every date -- issuance
  redistributes claims, it does not create or destroy total claim.
* `converges_to_target`: positive growth and positive equal issuance
  drive every share to the target.
* `pro_rata_frozen_NEGATIVE` (NEGATIVE): zero equal issuance freezes
  every share at its initial value forever, however fast the stock
  grows.
* `witness_concrete`: growth `1`, equal fraction `1/2`, target `1/4`,
  start `1`: next share is `13/16`, deviation shrinks from `3/4` to
  `9/16`.

**Supplied:** growth rate, equal-issuance fraction, target share,
initial shares.
**Derived:** deviation path, adding-up preservation, convergence, the
NEGATIVE and the witness arithmetic.

**Built on.** `AutomationOwnership.nextShare`, `shareAt`, `rate`,
`shareAt_dev`, `pro_rata_preserves`,
`universal_issuance_converges` (Stage 251), cited as proved there.

**Status: PARTIAL.** One issuance rule is proved as stated. Not yet
joined: secondary trading, buybacks, entry and exit of households,
returns differing by holder, governance.

**Not claimed.** No claim that any real issuance follows this rule or
that growth is positive.
-/

namespace AutonomousCapitalOwnershipDynamics

noncomputable section

open Finset Filter Topology

variable {H : Type*} [Fintype H]

theorem deviation_contracts (growth frac target start : ℝ)
    (hg : 1 + growth ≠ 0) (t : ℕ) :
    AutomationOwnership.shareAt growth frac target start t - target =
      AutomationOwnership.rate growth frac ^ t * (start - target) :=
  AutomationOwnership.shareAt_dev growth frac target start hg t

theorem shares_sum_preserved [Nonempty H] (growth frac : ℝ)
    (hg : 1 + growth ≠ 0) (start : H → ℝ) (hsum : ∑ h, start h = 1)
    (t : ℕ) :
    ∑ h, AutomationOwnership.shareAt growth frac
        (1 / Fintype.card H) (start h) t = 1 := by
  induction t with
  | zero => simpa [AutomationOwnership.shareAt] using hsum
  | succ t ih =>
      have hcard : (Fintype.card H : ℝ) ≠ 0 := by
        exact_mod_cast Fintype.card_ne_zero
      have step : ∀ h : H,
          AutomationOwnership.shareAt growth frac
              (1 / Fintype.card H) (start h) (t + 1) =
            (AutomationOwnership.shareAt growth frac
                (1 / Fintype.card H) (start h) t +
              growth * ((1 - frac) *
                AutomationOwnership.shareAt growth frac
                  (1 / Fintype.card H) (start h) t +
                frac * (1 / Fintype.card H))) / (1 + growth) := by
        intro h
        rfl
      simp only [step, ← Finset.sum_div, Finset.sum_add_distrib,
        ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, ih,
        nsmul_eq_mul]
      field_simp
      ring

theorem converges_to_target (growth frac target start : ℝ)
    (hg : 0 < growth) (hf : 0 < frac) (hf1 : frac ≤ 1) :
    Tendsto (AutomationOwnership.shareAt growth frac target start)
      atTop (𝓝 target) :=
  AutomationOwnership.universal_issuance_converges growth frac target
    start hg hf hf1

/-- NEGATIVE: pro-rata issuance freezes the distribution forever. -/
theorem pro_rata_frozen_NEGATIVE (growth target start : ℝ)
    (hg : 1 + growth ≠ 0) (t : ℕ) :
    AutomationOwnership.shareAt growth 0 target start t = start :=
  AutomationOwnership.pro_rata_preserves growth target start hg t

theorem witness_concrete :
    AutomationOwnership.nextShare 1 (1 / 2) (1 / 4) 1 = 13 / 16 ∧
    AutomationOwnership.nextShare 1 (1 / 2) (1 / 4) 1 - 1 / 4 = 9 / 16 := by
  constructor <;> norm_num [AutomationOwnership.nextShare]

end

end AutonomousCapitalOwnershipDynamics

#print axioms AutonomousCapitalOwnershipDynamics.deviation_contracts
#print axioms AutonomousCapitalOwnershipDynamics.shares_sum_preserved
#print axioms AutonomousCapitalOwnershipDynamics.converges_to_target
#print axioms AutonomousCapitalOwnershipDynamics.pro_rata_frozen_NEGATIVE
#print axioms AutonomousCapitalOwnershipDynamics.witness_concrete
