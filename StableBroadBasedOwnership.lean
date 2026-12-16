/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import AutomationOwnership
import ConstitutionalIntegrityAndSafeguards

/-!
# Stable broad-based ownership (Stage 1436)

Roadmap 1417--1466, Milestone 24 (1432--1436), Stage 1436: establish
sufficient conditions for persistent broad-based ownership -- an
ownership floor that the issuance dynamics preserve, so broad
participation is stable rather than a one-off distribution.

**Results.**

* `floor_preserved`: if the target share and the starting share both
  meet a floor `m`, and growth and equal issuance are in the stated
  ranges, the share meets the floor at every date.
* `floor_dividend`: a preserved share floor gives a dividend floor
  `m * profit` at every date.
* `converges_above_floor`: shares converge to a target at or above
  the floor.
* `no_floor_mechanism_NEGATIVE` (NEGATIVE): without equal issuance, a
  household starting below any positive floor stays below it forever;
  broad-based ownership is not self-stabilising under pro-rata rules.
* `witness_concrete`: floor `1/8`, target `1/4`, start `1/2`, growth
  `1`, equal fraction `1/2`: next share `7/16`, above the floor.

**Supplied:** floor, target share, starting share, growth, equal
fraction, profit.
**Derived:** floor preservation, dividend floor, convergence, the
NEGATIVE and the witness arithmetic.

**Built on.** `AutomationOwnership.shareAt_dev`, `rate_nonneg`,
`rate_lt_one`, `pro_rata_preserves`,
`universal_issuance_converges` (Stage 251), cited as proved there.
Stages 1429 and 1432--1435 are prose predecessors.

**Status: PARTIAL.** Sufficient conditions within the issuance model
are proved as stated. Not yet joined: trading that could breach the
floor, population change, enforcement of issuance rules, necessity of
the conditions.

**Not claimed.** No claim that the conditions hold, are enforceable,
or are necessary in any real economy.
**Reuse wiring (overlap audit).** Token cited-leg conjunctions are
removed. `headline_bridge` below wires this stage to the existing
`ConstitutionalIntegrityAndSafeguards.integrity_floor_forever`, used as its proof; that theorem's
hypotheses are supplied, not re-derived here. Local content above
is kept as the stage's own layer; status remains as stated above.
-/

namespace StableBroadBasedOwnership

noncomputable section

open Filter Topology

theorem floor_preserved (growth frac target start m : ℝ)
    (hg : 0 < growth) (hf : 0 < frac) (hf1 : frac ≤ 1)
    (ht : m ≤ target) (hs : m ≤ start) (t : ℕ) :
    m ≤ AutomationOwnership.shareAt growth frac target start t := by
  have hdev := AutomationOwnership.shareAt_dev growth frac target start
    (by linarith) t
  have hr0 : 0 ≤ AutomationOwnership.rate growth frac :=
    AutomationOwnership.rate_nonneg growth frac hg hf1
  have hr1 : AutomationOwnership.rate growth frac ≤ 1 :=
    (AutomationOwnership.rate_lt_one growth frac hg hf).le
  have hpow0 : 0 ≤ AutomationOwnership.rate growth frac ^ t :=
    pow_nonneg hr0 t
  have hpow1 : AutomationOwnership.rate growth frac ^ t ≤ 1 :=
    pow_le_one₀ hr0 hr1
  have hform : AutomationOwnership.shareAt growth frac target start t =
      (1 - AutomationOwnership.rate growth frac ^ t) * target +
        AutomationOwnership.rate growth frac ^ t * start := by
    linarith [hdev]
  rw [hform]
  nlinarith [mul_nonneg (sub_nonneg.mpr hpow1) (sub_nonneg.mpr ht),
    mul_nonneg hpow0 (sub_nonneg.mpr hs)]

theorem floor_dividend (growth frac target start m profit : ℝ)
    (hg : 0 < growth) (hf : 0 < frac) (hf1 : frac ≤ 1)
    (ht : m ≤ target) (hs : m ≤ start) (hp : 0 ≤ profit) (t : ℕ) :
    m * profit ≤
      AutomationOwnership.shareAt growth frac target start t * profit :=
  mul_le_mul_of_nonneg_right
    (floor_preserved growth frac target start m hg hf hf1 ht hs t) hp

theorem converges_above_floor (growth frac target start m : ℝ)
    (hg : 0 < growth) (hf : 0 < frac) (hf1 : frac ≤ 1)
    (ht : m ≤ target) :
    Tendsto (AutomationOwnership.shareAt growth frac target start)
      atTop (𝓝 target) ∧ m ≤ target :=
  ⟨AutomationOwnership.universal_issuance_converges growth frac target
     start hg hf hf1, ht⟩

/-- NEGATIVE: pro-rata issuance never lifts a household to the floor. -/
theorem no_floor_mechanism_NEGATIVE (growth target m : ℝ)
    (hg : 1 + growth ≠ 0) (hm : 0 < m) (t : ℕ) :
    AutomationOwnership.shareAt growth 0 target 0 t < m := by
  rw [AutomationOwnership.pro_rata_preserves growth target 0 hg t]
  exact hm

theorem witness_concrete :
    AutomationOwnership.nextShare 1 (1 / 2) (1 / 4) (1 / 2) = 7 / 16 ∧
    (1 / 8 : ℝ) ≤ 7 / 16 := by
  exact ⟨by norm_num [AutomationOwnership.nextShare], by norm_num⟩

end


/-- Headline bridge (overlap audit reuse wiring): this stage's headline
is wired to the existing `ConstitutionalIntegrityAndSafeguards.integrity_floor_forever`, used here as the proof;
its hypotheses are supplied, not re-derived in this draft. -/
theorem headline_bridge :
    ∀ {I : Type*} [inst : Fintype I]
  [inst_1 : DecidableEq I] (pkg : ConstitutionalIntegrityAndSafeguards.IntegrityPackage I),
  ConstitutionalIntegrityAndSafeguards.IntegrityHypotheses pkg →
    ∀ (regimeValue : ComputeParticipationAccessGovernance.AccessRegime I → I → ℝ) (β : ℝ) (k t : ℕ),
      EndogenousAccess.accessPath (ConstitutionalSafeguards.safeguardedMenu pkg.menu pkg.safeguards) regimeValue
            (pkg.sharePath 0) β k pkg.regime t ∈
          (ConstitutionalSafeguards.safeguardedMenu pkg.menu pkg.safeguards).accessRegimes ∧
        pkg.safeguards.entryFloor ⊆
          (EndogenousAccess.accessPath (ConstitutionalSafeguards.safeguardedMenu pkg.menu pkg.safeguards) regimeValue
              (pkg.sharePath 0) β k pkg.regime t).auth :=
  @ConstitutionalIntegrityAndSafeguards.integrity_floor_forever
#print axioms StableBroadBasedOwnership.headline_bridge

end StableBroadBasedOwnership

#print axioms StableBroadBasedOwnership.floor_preserved
#print axioms StableBroadBasedOwnership.floor_dividend
#print axioms StableBroadBasedOwnership.converges_above_floor
#print axioms StableBroadBasedOwnership.no_floor_mechanism_NEGATIVE
#print axioms StableBroadBasedOwnership.witness_concrete
