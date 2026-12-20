/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Shehzad Ahmed
-/
import BiopoliticalPopulationPower1995

/-!
# Temporal and option-setting power (Stage 1996, Wave V)

Plan (FULL_PLAN_1961_2040_RECOVERED.md, Wave V): control
over time, waiting capacity, uncertainty and available
future options. The plan's own example is the headline:
two households face the same market price for the productive
asset; the one with reserves can wait and can refuse
unfavourable terms, the other must sell immediately to meet
expenses. Same price, fundamentally different feasible
decisions. Reserves preserve future choices, not just
present output (the boat-viability link in the plan).

Overlap audit (exact): reuses Stages 1993-1995 path, shared
`Actor`/`farmer`, Stage 1817 recognition leg. No prior
reserve, waiting-capacity or feasible-option type exists in
1813-1995 (viability kernels there are institutional /
economic-tuple objects, bridged by subject only, not
identified with household waiting capacity), so
`TemporalHousehold`/`FeasibleOptions` are new and named
here (plan Part V). Part VII negatives: same price does
not imply same options; a legal right to sell does not
imply the practical capacity to refuse.

**Status: PARTIAL (conditional).** Waiting arithmetic
proved in-model over supplied reserves, expenses and price;
price formation, uncertainty and bargaining outcomes are
OPEN. Counts 0/2/10 unchanged. Merged to main; not a tagged release.
-/

namespace SocialTemporalPower

open InstitutionalAccessControl EpistemicPower InstitutionalPower

/-- A household's temporal position: reserves, per-period
expenses, and the market price of its productive asset. -/
structure TemporalHousehold where
  actor : Actor
  reserves : Nat
  expenses : Nat
  price : Nat
  deriving DecidableEq, Repr

/-- Waiting capacity: reserves cover expenses for the given
number of periods. -/
def CanWait (h : TemporalHousehold) (periods : Nat) : Prop :=
  h.expenses * periods ≤ h.reserves

instance (h : TemporalHousehold) (n : Nat) :
    Decidable (CanWait h n) :=
  inferInstanceAs (Decidable (h.expenses * n ≤ h.reserves))

/-- Forced sale pressure: cannot wait even one period. -/
def MustSellNow (h : TemporalHousehold) : Prop :=
  ¬ CanWait h 1

instance (h : TemporalHousehold) : Decidable (MustSellNow h) :=
  inferInstanceAs (Decidable (¬ CanWait h 1))

/-- Temporal options a household may face. -/
inductive TemporalOption where
  | wait
  | sellNow
  | refuseTerms
  deriving DecidableEq, Repr

/-- Feasible options are derived from waiting capacity, not
supplied: able to wait one period keeps waiting and refusal
open; unable leaves immediate sale only. -/
def FeasibleOptions (h : TemporalHousehold) :
    List TemporalOption :=
  if CanWait h 1 then
    [TemporalOption.wait, TemporalOption.sellNow,
      TemporalOption.refuseTerms]
  else [TemporalOption.sellNow]

/-- Household with reserves: can wait three periods. -/
def reserveHousehold : TemporalHousehold := ⟨farmer, 30, 10, 50⟩

/-- Pressed household: same price, cannot wait one period. -/
def pressedHousehold : TemporalHousehold := ⟨⟨2⟩, 5, 10, 50⟩

/-- Waiting capacity is monotone in reserves, generally:
more reserves never remove the ability to wait. -/
theorem canWait_mono_reserves (a : Actor) (r r' e p n : Nat)
    (h : CanWait ⟨a, r, e, p⟩ n) (hr : r ≤ r') :
    CanWait ⟨a, r', e, p⟩ n := by
  exact le_trans h hr

/-- Headline (PARTIAL as a stage, proved in-model): the two
households face the same price 50; the reserve household
can wait three periods and refuse terms; the pressed
household must sell now and refusal is not feasible for it.
Same price, different feasible decisions (plan Wave V). -/
theorem temporalOptionSettingPower1996_canonical_check_PARTIAL :
    reserveHousehold.price = pressedHousehold.price ∧
      CanWait reserveHousehold 3 ∧
      MustSellNow pressedHousehold ∧
      TemporalOption.refuseTerms ∈
        FeasibleOptions reserveHousehold ∧
      TemporalOption.refuseTerms ∉
        FeasibleOptions pressedHousehold ∧
      FeasibleOptions pressedHousehold =
        [TemporalOption.sellNow] :=
  ⟨rfl, by decide, by decide, by decide, by decide, by decide⟩

/-- Witness (Test A): headline applied to the canonical
farmer -- recognised herd claim, reserves covering three
periods at the same price the pressed household faces, and
distress sale norm-sanctioned (1994) exactly where temporal
pressure forces it. -/
theorem witness_1996 :
    reserveHousehold.actor = farmer ∧
      RecognizedClaim herdClaim rulebookV1 10 ∧
      CanWait reserveHousehold 3 ∧
      MustSellNow pressedHousehold ∧
      NormSanctioned canonicalNorms Conduct.distressSale :=
  ⟨rfl, witness_1817.1,
    temporalOptionSettingPower1996_canonical_check_PARTIAL.2.1,
    temporalOptionSettingPower1996_canonical_check_PARTIAL.2.2.1,
    culturalNormativePower1994_canonical_check_PARTIAL.2.1⟩

/-- NEGATIVE (Test B, dropped hypothesis named): drop the
reserves, keeping actor, expenses and price identical, and
the farmer must sell now -- price equality does not imply
option equality, and the right to sell is not the capacity
to refuse (Part VII). -/
theorem temporal_leg_drop_NEGATIVE :
    MustSellNow ⟨farmer, 5, 10, 50⟩ ∧
      (⟨farmer, 5, 10, 50⟩ : TemporalHousehold).price =
        reserveHousehold.price ∧
      ¬ CanWait ⟨farmer, 5, 10, 50⟩ 3 ∧
      FeasibleOptions ⟨farmer, 5, 10, 50⟩ =
        [TemporalOption.sellNow] :=
  ⟨by decide, rfl, by decide, by decide⟩

/-- Hollow audit (Test D): feasibility is not a supplied
field. Same actor, expenses and price; reserves alone flip
waiting capacity and the feasible option list. -/
theorem temporal_not_supplied_hollow :
    CanWait ⟨farmer, 30, 10, 50⟩ 3 ∧
      ¬ CanWait ⟨farmer, 5, 10, 50⟩ 3 ∧
      FeasibleOptions ⟨farmer, 30, 10, 50⟩ ≠
        FeasibleOptions ⟨farmer, 5, 10, 50⟩ :=
  ⟨by decide, by decide, by decide⟩

end SocialTemporalPower

/-- General headline (Stage 1996, hollow-headline fix): quantified
statement proved by applying the in-file general lemma. The closed
canonical conjunction is retained as `temporalOptionSettingPower1996_canonical_check_PARTIAL`;
canonical values and composition legs stay there. PARTIAL: the
general statement is narrower than the canonical conjunction. -/
theorem temporalOptionSettingPower1996_PARTIAL (a : Actor)
    (r r' e p n : Nat) (h : CanWait ⟨a, r, e, p⟩ n) (hr : r ≤ r') :
    CanWait ⟨a, r', e, p⟩ n :=
  canWait_mono_reserves a r r' e p n h hr

#print axioms SocialTemporalPower.canWait_mono_reserves
#print axioms SocialTemporalPower.temporalOptionSettingPower1996_canonical_check_PARTIAL
#print axioms SocialTemporalPower.temporalOptionSettingPower1996_PARTIAL
#print axioms SocialTemporalPower.witness_1996
#print axioms SocialTemporalPower.temporal_leg_drop_NEGATIVE
#print axioms SocialTemporalPower.temporal_not_supplied_hollow
