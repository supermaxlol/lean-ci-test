/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import Entrenchment
import InfiniteAmendmentCycles

/-!
# Constitutional integrity and safeguards (Stage 1340)

Stages 1230–1236 built the constitutional primitives, Stage
1269 priced safeguards as a filter on the governance menu,
Stage 1289 classified which locks are stable forever, and
Stage 1288 showed the majority cycle survives on an infinite
horizon — each at its own tuple. This stage joins them at one
package (one menu, safeguards record, constitution, regime,
share path, maintained floor, identity cost) and states
exactly where the join stops: identity and Sybil resistance
are derived nowhere in the programme, and cannot be recovered
from the cap, quota, or safeguard filter alone. What is
derived is the exact price at which a supplied identity cost
deters splitting, and the exact quota interval in which
safeguards plus a maintained floor give integrity forever.

**The package.** `IntegrityPackage` bundles the supplied
objects; `IntegrityHypotheses` the conditions, each field on
its own line: safeguarded at date zero, constitution and
regime in the (safeguarded) menu, simplex shares with every
share at or above a positive floor `f` at every date,
amendment-quota floor and constitution amendment quota in the
Stage 1289 lock interval `[1 - f, 1)`, regime quota
non-negative. Floor maintenance is a hypothesis (the Stage
1285/1286 interface), as are the identity assignment behind
the index type, the per-identity cost, and the value of
recovered vote weight.

**Results.**

* `integrity_shares_nonneg`, `integrity_floor_forever`,
  `integrity_closure_excluded`, `integrity_floor_weight`: the
  entry floor is authorised at every date of the safeguarded
  access path, closure excluding a floor holder is not in the
  menu, and floor holders keep full auth-gated weight (Stage
  1269, at the package tuple). Mechanism: menu removal.
* `integrity_amendment_unanimity_forever`: amendment needs
  unanimity at every date — floor maintenance keeps the
  amendment-quota floor stabilising (Stage 1289
  `floor_quota_lock`), Stage 1269 transports.
* `integrity_absorption_nonparalysis`: decisive-adoption
  constitution paths staying in the finite menu absorb, the whole electorate is decisive
  at every date, no coalition missing one holder ever is
  (Stage 1289 `entrenchment_headline`). Absorption plus
  non-paralysis, never constancy alone.
* `integrity_stable_choice`: the safeguarded menu has an
  unbeaten element at the floor rule (Stage 1269;
  non-emptiness discharged from the package hypotheses).
  Stability is bought with status-quo bias.
* `integrity_identity_deterrence`: splitting over `n > 1`
  identities recovering the full holding is unprofitable
  exactly when the identity cost reaches the Stage 1231
  threshold, multiplied by `card I` when socialised.
* `constitutional_integrity_headline`: the five legs joined
  at one package — floor forever, unanimity forever,
  absorption without paralysis, stable choice, exact identity
  deterrence — same menu, safeguards, constitution, regime,
  share path, floor, cap and identity cost throughout.
* NEGATIVE `integrity_not_self_enforcing`: the whole
  electorate can lower the amendment quota below the
  safeguard floor in one valid entrenched step (Stage 1289);
  capture of separated powers costs at least each leg, sum
  exact (Stage 1269). Menu removal is the supplied primitive;
  unanimous unlocking is non-paralysis, not capture.
* NEGATIVE `cap_alone_not_sybil_resistance` (principal): at
  every positive cap, splitting over enough identities
  recovers the full uncapped weight while the honest identity
  stays capped. Per-identity instruments inherit exactly the
  strength of the supplied identity assignment and cost.
* NEGATIVE `identity_cost_below_threshold_profitable`: below
  the threshold the splitting gain is strictly positive.
* NEGATIVE `integrity_boundaries`: no floor, every fixed
  quota fails (1289); floor alone does not stop cycling
  (1289); infinite-horizon cycle never settles at majority
  quota (1288); zero identity cost, evasion is a free lunch
  (1231); quota one paralyses, standing threshold makes
  appeal theatre (1269).
* `constitutional_integrity_witness`: non-vacuity instance.

**Built on.** Stage 1269 `ConstitutionalSafeguards`
(`Safeguards`, `Safeguarded`, `safeguardedMenu`,
`safeguarded_successor_preserves_floor`,
`closure_not_sustainable_under_floor`, `floor_weight_intact`,
`safeguard_amendment_needs_unanimity`,
`safeguards_stable_choice`, `safeguards_amendable`,
`safeguards_regressions`, witness objects); Stage 1289
`Entrenchment` (`Absorbing`, `NonParalysing`,
`floor_quota_lock`, `entrenchment_headline`,
`no_floor_fixed_quota_fails`, `floor_not_stability`,
`self_entrenchment_impossible`); Stage 1231
`DynamicOwnershipVoteCaps` (`cappedWeights`, `splitHolding`,
`splitting_evades_cap`, `identity_cost_deters_splitting`,
`cap_evasion_free_lunch`); Stage 1288
`InfiniteAmendmentCycles` (`cycle_is_stationary_equilibrium`,
`cyclePath`); Stage 1268 `EndogenousAccess`; Stage 1253
`GovernanceMenu`; Stage 1233 `AccessRegime`; Stage 1230
`Constitution`, `Amends`, `applyAmendment`; Stage 1081
`VotingPower.Decisive`; Stage 1080 `ControlRights.gain`.
Draft Stages 1303–1308 (lock-in channels) are not imported:
not landed, so the lock-in leg is stated from 1288/1289 only;
when 1307/1308 land, exit cost joins as a further field.

**Status: PARTIAL.** Supplied: menu, safeguards, agenda and
payoff channels, constitution, regime, share path and its
floor maintenance, floor level, vote cap, identity assignment,
per-identity cost, weight value. Derived: the five-leg join
at one package, unanimity at every date, stable-choice
non-emptiness from the hypotheses, the cap-alone Sybil
NEGATIVE at every cap level, below-threshold profitability.
Open gaps, named: identity/Sybil resistance itself (interface,
exact boundary proved, not derivable from landed primitives);
floor maintenance from policy (1285/1286); agenda power;
appeal outcomes in any real system; exit-cost lock-in
(1303–1308 drafts).

**Not claimed.** Caps alone give decentralisation (Stage
1231 `cap_not_decentralisation` stands); safeguards are
self-entrenching; the floor is legitimate, economy-maintained
or welfare-improving; stability implies viability or clearing
(Stage 1289 `stable_not_viable` retained); any identity system
exists at the supplied cost; anything about a real economy.

**Non-vacuity witness.** Four holders, equal shares `1 / 4`
maintained, floor `1 / 4`, entry floor `{2}`, appeal
threshold `1 / 4` met exactly, amendment-quota floor and
quota both `3 / 4 = 1 - f`, vote cap `1 / 8` below every
share: holder `2` splitting over two identities recovers
`1 / 4`, capped-away part `1 / 8`, deterrence threshold
`1 / 8` at weight value `1`, met by identity cost `1`.
Separated powers, evidence `{3}`, payment/audit/appeal
`0`/`1`/`2`. Agenda proposes closure; floor authorised at
every date; unanimity at every date; constant path absorbs;
stable choice exists. Every headline hypothesis discharged.
-/

namespace ConstitutionalIntegrityAndSafeguards

open Finset

open scoped Classical

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- The integrity package: every supplied object the five legs
share, each field on its own line with its own type. The menu
carries agenda and payoff channels (supplied agenda power); the
safeguards record, share path and floor (maintenance is the
Stage 1285/1286 interface), and the identity cost and weight
value pricing the Sybil margin; the identity assignment
behind `I` is supplied and nowhere derived. -/
structure IntegrityPackage (I : Type*) [Fintype I]
    [DecidableEq I] where
  menu : GovernanceFeedbackAndAmendment.GovernanceMenu I
  safeguards : ConstitutionalSafeguards.Safeguards I
  constitution : ComputeConstitutionalAmendments.Constitution
  regime : ComputeParticipationAccessGovernance.AccessRegime I
  sharePath : ℕ → I → ℝ
  floor : ℝ
  identityCost : ℝ
  weightValue : ℝ

#print axioms ConstitutionalIntegrityAndSafeguards.IntegrityPackage

/-- The integrity hypotheses at a package, each condition a
field on its own line: safeguarded at date zero, constitution
in the menu, regime in the safeguarded menu, simplex shares
with the floor maintained at every date, positive floor, and
the amendment-quota floor and constitution amendment quota in
the lock interval `[1 - floor, 1)`. None is derived here. -/
structure IntegrityHypotheses (pkg : IntegrityPackage I) where
  safeguarded :
    ConstitutionalSafeguards.Safeguarded pkg.safeguards
      (pkg.sharePath 0) pkg.constitution pkg.regime
  constitution_mem : pkg.constitution ∈ pkg.menu.constitutions
  regime_mem :
    pkg.regime ∈ (ConstitutionalSafeguards.safeguardedMenu
      pkg.menu pkg.safeguards).accessRegimes
  shares_sum : ∀ t : ℕ, ∑ i, pkg.sharePath t i = 1
  shares_floor : ∀ t : ℕ, ∀ i : I, pkg.floor ≤ pkg.sharePath t i
  floor_pos : 0 < pkg.floor
  amend_floor_interval :
    1 - pkg.floor ≤ pkg.safeguards.amendFloor
  quota_above_floor :
    pkg.safeguards.amendFloor ≤ pkg.constitution.amendQuota
  quota_below_one : pkg.constitution.amendQuota < 1
  regime_quota_nonneg : 0 ≤ pkg.regime.quota

#print axioms ConstitutionalIntegrityAndSafeguards.IntegrityHypotheses

/-- Shares on the package path are non-negative at every date:
the maintained positive floor bounds every share below. This
is the non-negativity every transport below consumes. -/
theorem integrity_shares_nonneg (pkg : IntegrityPackage I)
    (hyps : IntegrityHypotheses pkg) :
    ∀ t : ℕ, ∀ i : I, 0 ≤ pkg.sharePath t i :=
  fun t i => le_trans hyps.floor_pos.le (hyps.shares_floor t i)

#print axioms ConstitutionalIntegrityAndSafeguards.integrity_shares_nonneg

/-- **The entry floor is authorised forever.** Started in the
safeguarded menu, the Stage 1268 access path on the package's
safeguarded menu stays in the safeguarded menu and keeps every
entry-floor holder authorised at every date, for any regime
values, discount and lookahead. The mechanism is removal:
regimes violating the floor are not reachable. Agenda power
inside the menu remains supplied. -/
theorem integrity_floor_forever (pkg : IntegrityPackage I)
    (hyps : IntegrityHypotheses pkg)
    (regimeValue :
      ComputeParticipationAccessGovernance.AccessRegime I → I → ℝ)
    (β : ℝ) (k : ℕ) :
    ∀ t : ℕ,
      EndogenousAccess.accessPath
          (ConstitutionalSafeguards.safeguardedMenu pkg.menu
            pkg.safeguards)
          regimeValue (pkg.sharePath 0) β k pkg.regime t
        ∈ (ConstitutionalSafeguards.safeguardedMenu pkg.menu
            pkg.safeguards).accessRegimes ∧
      pkg.safeguards.entryFloor ⊆
        (EndogenousAccess.accessPath
          (ConstitutionalSafeguards.safeguardedMenu pkg.menu
            pkg.safeguards)
          regimeValue (pkg.sharePath 0) β k pkg.regime t).auth :=
  ConstitutionalSafeguards.safeguarded_successor_preserves_floor
    pkg.menu pkg.safeguards regimeValue (pkg.sharePath 0) β k
    pkg.regime hyps.regime_mem

#print axioms ConstitutionalIntegrityAndSafeguards.integrity_floor_forever

/-- **Closure is excluded from the package menu.** A regime
closed to an incumbent set that excludes even one entry-floor
holder is not in the safeguarded menu, so Stage 1268's
absorbing closure cannot be reached there. Holders outside
the entry floor get no protection from this theorem. -/
theorem integrity_closure_excluded (pkg : IntegrityPackage I)
    (r : ComputeParticipationAccessGovernance.AccessRegime I)
    (S : Finset I) (i : I)
    (hclosed : EndogenousAccess.ClosedRegime r S)
    (hi : i ∈ pkg.safeguards.entryFloor)
    (hiS : i ∉ S) :
    r ∉ (ConstitutionalSafeguards.safeguardedMenu pkg.menu
      pkg.safeguards).accessRegimes :=
  ConstitutionalSafeguards.closure_not_sustainable_under_floor
    pkg.menu pkg.safeguards r S i hclosed hi hiS

#print axioms ConstitutionalIntegrityAndSafeguards.integrity_closure_excluded

/-- **Floor holders keep their weight in the package regime.**
A floor holder's auth-gated weight at date-zero shares is
their full share, and singleton decisiveness at shares
transports to gated weights. Whether that weight is decisive
is the separate unanimity leg. -/
theorem integrity_floor_weight (pkg : IntegrityPackage I)
    (hyps : IntegrityHypotheses pkg)
    (i : I) (hi : i ∈ pkg.safeguards.entryFloor) :
    EndogenousAccess.gatedWeights pkg.regime (pkg.sharePath 0) i
        = pkg.sharePath 0 i ∧
      (VotingPower.Decisive (pkg.sharePath 0) pkg.regime.quota {i} →
        VotingPower.Decisive
          (EndogenousAccess.gatedWeights pkg.regime
            (pkg.sharePath 0))
          pkg.regime.quota {i}) :=
  ConstitutionalSafeguards.floor_weight_intact pkg.menu
    pkg.safeguards (pkg.sharePath 0)
    (integrity_shares_nonneg pkg hyps 0) pkg.regime hyps.regime_mem
    hyps.regime_quota_nonneg i hi

#print axioms ConstitutionalIntegrityAndSafeguards.integrity_floor_weight

/-- **Amendment needs unanimity at every date.** Floor
maintenance puts the amendment-quota floor in the stabilising
region at every date (Stage 1289 `floor_quota_lock`: no
coalition missing one holder is decisive at the floor), and any
coalition decisive at the constitution's amendment quota, at or
above the floor, is the whole electorate (Stage 1269
`safeguard_amendment_needs_unanimity`). Without the floor
this leg fails at every fixed quota (`integrity_boundaries`). -/
theorem integrity_amendment_unanimity_forever
    (pkg : IntegrityPackage I)
    (hyps : IntegrityHypotheses pkg) :
    ∀ t : ℕ, ∀ S : Finset I,
      VotingPower.Decisive (pkg.sharePath t)
          pkg.constitution.amendQuota S →
        S = Finset.univ := by
  intro t S hdec
  have hlock := Entrenchment.floor_quota_lock (I := I)
    (pkg.sharePath t) (hyps.shares_sum t) pkg.floor
    pkg.safeguards.amendFloor (hyps.shares_floor t)
    hyps.amend_floor_interval
    (lt_of_le_of_lt hyps.quota_above_floor hyps.quota_below_one)
  exact ConstitutionalSafeguards.safeguard_amendment_needs_unanimity
    pkg.safeguards (pkg.sharePath t)
    (integrity_shares_nonneg pkg hyps t) hlock.1 pkg.constitution
    hyps.quota_above_floor S hdec

#print axioms ConstitutionalIntegrityAndSafeguards.integrity_amendment_unanimity_forever

/-- **Absorption without paralysis at the package quota.**
Every constitution path staying in the package's finite
menu whose adoptions are carried by a coalition decisive at
that date's shares and the constitution's amendment quota,
strictly preferring the successor, is eventually constant;
the whole electorate is decisive at every date; no coalition
missing one holder ever is. The finite-menu hypothesis is
load-bearing: without it an infinite chain of constitutions
with strictly increasing payoff sum never absorbs, and
`Constitution` itself is not a finite type. Mechanism:
unanimity forces the adopting coalition to be everyone, so
the payoff sum is a strict potential on the finite menu
(Stage 1289 `entrenchment_headline`, whose finite-range
hypothesis the menu membership discharges); the
lock is the interval `[1 - floor, 1)`, not height. -/
theorem integrity_absorption_nonparalysis [Nonempty I]
    (pkg : IntegrityPackage I)
    (hyps : IntegrityHypotheses pkg)
    (pay :
      ComputeConstitutionalAmendments.Constitution → I → ℝ)
    (c : ℕ → ComputeConstitutionalAmendments.Constitution)
    (hstep : ∀ t : ℕ, c (t + 1) = c t ∨
      ∃ S : Finset I,
        VotingPower.Decisive (pkg.sharePath t)
            pkg.constitution.amendQuota S ∧
          ∀ i ∈ S, pay (c t) i < pay (c (t + 1)) i)
    (hcfin : ∀ t : ℕ, c t ∈ pkg.menu.constitutions) :
    Entrenchment.Absorbing c ∧
      (∀ t : ℕ, Entrenchment.NonParalysing (pkg.sharePath t)
        pkg.constitution.amendQuota) ∧
      (∀ t : ℕ, ∀ i : I,
        ¬ VotingPower.Decisive (pkg.sharePath t)
          pkg.constitution.amendQuota (Finset.univ \ {i})) := by
  have hfin : (Set.range c).Finite :=
    pkg.menu.constitutions.finite_toSet.subset
      (by rintro y ⟨t, rfl⟩; exact hcfin t)
  exact Entrenchment.entrenchment_headline (I := I) pay
    pkg.sharePath hyps.shares_sum pkg.floor
    pkg.constitution.amendQuota hyps.shares_floor
    (le_trans hyps.amend_floor_interval
      hyps.quota_above_floor)
    hyps.quota_below_one c hfin hstep

#print axioms ConstitutionalIntegrityAndSafeguards.integrity_absorption_nonparalysis

/-- **The safeguarded menu has a stable choice.** At the
package's stabilising amendment-quota floor, the safeguarded
constitution menu has an unbeaten element at the floor
supermajority rule. Non-emptiness is discharged from the
package hypotheses, not assumed a second time. The price is
status-quo bias (Stage 1267); it is part of the result. -/
theorem integrity_stable_choice [Nonempty I]
    (pkg : IntegrityPackage I)
    (hyps : IntegrityHypotheses pkg)
    (pay :
      ComputeConstitutionalAmendments.Constitution → I → ℝ) :
    ∃ c ∈ (ConstitutionalSafeguards.safeguardedMenu pkg.menu
        pkg.safeguards).constitutions,
      VotingRulesOnMenu.Unbeaten
        (VotingRulesOnMenu.supermajorityRule
          pkg.safeguards.amendFloor)
        pay (pkg.sharePath 0)
        (ConstitutionalSafeguards.safeguardedMenu pkg.menu
          pkg.safeguards).constitutions c := by
  have hlock := Entrenchment.floor_quota_lock (I := I)
    (pkg.sharePath 0) (hyps.shares_sum 0) pkg.floor
    pkg.safeguards.amendFloor (hyps.shares_floor 0)
    hyps.amend_floor_interval
    (lt_of_le_of_lt hyps.quota_above_floor hyps.quota_below_one)
  have hmem : pkg.constitution ∈
      (ConstitutionalSafeguards.safeguardedMenu pkg.menu
        pkg.safeguards).constitutions :=
    (ConstitutionalSafeguards.safeguardedMenu_mem pkg.menu
      pkg.safeguards pkg.constitution pkg.regime).1.mpr
      ⟨hyps.constitution_mem, hyps.quota_above_floor⟩
  exact ConstitutionalSafeguards.safeguards_stable_choice pkg.menu
    pkg.safeguards pay (pkg.sharePath 0)
    (integrity_shares_nonneg pkg hyps 0) hlock.1
    ⟨pkg.constitution, hmem⟩

#print axioms ConstitutionalIntegrityAndSafeguards.integrity_stable_choice

/-- **Identity splitting is deterred exactly at the supplied
cost threshold.** A holder above the constitution's vote cap,
split over `n > 1` identities recovering the full holding,
recovers exactly the capped-away weight; the splitting gain at
the package weight value and identity cost is non-positive
exactly when the identity cost reaches
`weightValue * (share - voteCap) / (n - 1)`, and exactly when
it reaches `card I` times that if the identity cost is
socialised over all holders and the splitter pays only its
share. Stage 1231 `identity_cost_deters_splitting` at the
package tuple. The identity assignment is supplied; nothing
here proves identities are unique in the world. -/
theorem integrity_identity_deterrence [Nonempty I]
    (pkg : IntegrityPackage I)
    (i : I) (n : ℕ)
    (hcap : 0 < pkg.constitution.voteCap)
    (habove : pkg.constitution.voteCap < pkg.sharePath 0 i)
    (hn : 1 < n)
    (hrec : pkg.sharePath 0 i ≤ n * pkg.constitution.voteCap) :
    ((∑ j : Fin n,
        min (DynamicOwnershipVoteCaps.splitHolding
          (pkg.sharePath 0) i n j) pkg.constitution.voteCap)
        - DynamicOwnershipVoteCaps.cappedWeights
            pkg.constitution.voteCap (pkg.sharePath 0) i
      = pkg.sharePath 0 i - pkg.constitution.voteCap) ∧
    (ControlRights.gain
        (pkg.sharePath 0 i - pkg.constitution.voteCap)
        pkg.weightValue (-(((n : ℝ) - 1) * pkg.identityCost))
        ≤ 0 ↔
      pkg.weightValue
          * (pkg.sharePath 0 i - pkg.constitution.voteCap)
          / ((n : ℝ) - 1)
        ≤ pkg.identityCost) ∧
    (ControlRights.gain
        (pkg.sharePath 0 i - pkg.constitution.voteCap)
        pkg.weightValue
        (-(((n : ℝ) - 1) * pkg.identityCost
          / (Fintype.card I : ℝ)))
        ≤ 0 ↔
      (Fintype.card I : ℝ)
          * (pkg.weightValue
            * (pkg.sharePath 0 i - pkg.constitution.voteCap))
          / ((n : ℝ) - 1)
        ≤ pkg.identityCost) := by
  have h := DynamicOwnershipVoteCaps.identity_cost_deters_splitting
    (I := I) (pkg.sharePath 0) i
    (κ := pkg.constitution.voteCap) (v := pkg.weightValue)
    (c := pkg.identityCost) hcap habove n hn hrec
  exact ⟨h.1, h.2.2.1, h.2.2.2⟩

#print axioms ConstitutionalIntegrityAndSafeguards.integrity_identity_deterrence

/-- **Headline: constitutional integrity at one package.**
At a package satisfying `IntegrityHypotheses`, with a holder
above the vote cap splitting over `n > 1` identities
recovering the full holding: (1) the entry floor is authorised
at every date of the safeguarded access path and the path
stays in the safeguarded menu; (2) amendment at the
constitution's quota needs unanimity at every date; (3)
decisive-adoption constitution paths staying in the finite
menu absorb, the whole
electorate is decisive at every date, and no coalition missing
one holder ever is; (4) the safeguarded menu has a stable
choice at the floor supermajority rule; (5) identity splitting
is unprofitable exactly at the stated identity-cost threshold,
socialised form included. One tuple for all five legs: same
menu, safeguards, constitution, regime, share path, floor,
cap, identity cost. Identity uniqueness, floor maintenance
from policy and agenda neutrality are not in it: supplied
interfaces, boundaries proved below. -/
theorem constitutional_integrity_headline [Nonempty I]
    (pkg : IntegrityPackage I)
    (hyps : IntegrityHypotheses pkg)
    (regimeValue :
      ComputeParticipationAccessGovernance.AccessRegime I → I → ℝ)
    (β : ℝ) (k : ℕ)
    (pay :
      ComputeConstitutionalAmendments.Constitution → I → ℝ)
    (c : ℕ → ComputeConstitutionalAmendments.Constitution)
    (hstep : ∀ t : ℕ, c (t + 1) = c t ∨
      ∃ S : Finset I,
        VotingPower.Decisive (pkg.sharePath t)
            pkg.constitution.amendQuota S ∧
          ∀ i ∈ S, pay (c t) i < pay (c (t + 1)) i)
    (hcfin : ∀ t : ℕ, c t ∈ pkg.menu.constitutions)
    (i : I) (n : ℕ)
    (hcap : 0 < pkg.constitution.voteCap)
    (habove : pkg.constitution.voteCap < pkg.sharePath 0 i)
    (hn : 1 < n)
    (hrec : pkg.sharePath 0 i ≤ n * pkg.constitution.voteCap) :
    (∀ t : ℕ,
      EndogenousAccess.accessPath
          (ConstitutionalSafeguards.safeguardedMenu pkg.menu
            pkg.safeguards)
          regimeValue (pkg.sharePath 0) β k pkg.regime t
        ∈ (ConstitutionalSafeguards.safeguardedMenu pkg.menu
            pkg.safeguards).accessRegimes ∧
      pkg.safeguards.entryFloor ⊆
        (EndogenousAccess.accessPath
          (ConstitutionalSafeguards.safeguardedMenu pkg.menu
            pkg.safeguards)
          regimeValue (pkg.sharePath 0) β k pkg.regime t).auth) ∧
    (∀ t : ℕ, ∀ S : Finset I,
      VotingPower.Decisive (pkg.sharePath t)
          pkg.constitution.amendQuota S →
        S = Finset.univ) ∧
    (Entrenchment.Absorbing c ∧
      (∀ t : ℕ, Entrenchment.NonParalysing (pkg.sharePath t)
        pkg.constitution.amendQuota) ∧
      (∀ t : ℕ, ∀ j : I,
        ¬ VotingPower.Decisive (pkg.sharePath t)
          pkg.constitution.amendQuota (Finset.univ \ {j}))) ∧
    (∃ c' ∈ (ConstitutionalSafeguards.safeguardedMenu pkg.menu
        pkg.safeguards).constitutions,
      VotingRulesOnMenu.Unbeaten
        (VotingRulesOnMenu.supermajorityRule
          pkg.safeguards.amendFloor)
        pay (pkg.sharePath 0)
        (ConstitutionalSafeguards.safeguardedMenu pkg.menu
          pkg.safeguards).constitutions c') ∧
    (ControlRights.gain
        (pkg.sharePath 0 i - pkg.constitution.voteCap)
        pkg.weightValue (-(((n : ℝ) - 1) * pkg.identityCost))
        ≤ 0 ↔
      pkg.weightValue
          * (pkg.sharePath 0 i - pkg.constitution.voteCap)
          / ((n : ℝ) - 1)
        ≤ pkg.identityCost) := by
  refine ⟨integrity_floor_forever pkg hyps regimeValue β k,
    integrity_amendment_unanimity_forever pkg hyps,
    integrity_absorption_nonparalysis pkg hyps pay c hstep hcfin,
    integrity_stable_choice pkg hyps pay, ?_⟩
  exact (integrity_identity_deterrence pkg i n hcap habove hn
    hrec).2.1

#print axioms ConstitutionalIntegrityAndSafeguards.constitutional_integrity_headline

/-- **NEGATIVE: integrity is not self-enforcing, and not
immutability.** At a package satisfying the hypotheses, the
whole electorate is decisive at the amendment quota at date
zero (non-paralysis) and can therefore lower the amendment
quota to any value whatsoever — including below the safeguard
floor — in one valid entrenched amendment step, version
incrementing (Stage 1289 `self_entrenchment_impossible`).
Unanimous unlocking is the non-paralysis feature; what the
safeguarded menu adds is removal of low-quota constitutions
from the reachable set, a supplied primitive. Capture of
separated powers is priced exactly: at least each leg cost,
sum exact (Stage 1269 `safeguards_amendable`). -/
theorem integrity_not_self_enforcing (pkg : IntegrityPackage I)
    (hyps : IntegrityHypotheses pkg) :
    (∀ q' : ℝ,
      ComputeConstitutionalAmendments.Amends (pkg.sharePath 0)
          pkg.constitution
          ⟨fun c' => { c' with amendQuota := q' }, 0, true⟩
          Finset.univ ∧
        (ComputeConstitutionalAmendments.applyAmendment
          pkg.constitution
          ⟨fun c' => { c' with amendQuota := q' }, 0,
            true⟩).amendQuota = q' ∧
        (ComputeConstitutionalAmendments.applyAmendment
          pkg.constitution
          ⟨fun c' => { c' with amendQuota := q' }, 0,
            true⟩).version = pkg.constitution.version + 1) ∧
    (∀ e au ap : ℝ, 0 ≤ e → 0 ≤ au → 0 ≤ ap →
      e ≤ SeparationOfComputePowers.briberyCost e au ap ∧
      au ≤ SeparationOfComputePowers.briberyCost e au ap ∧
      ap ≤ SeparationOfComputePowers.briberyCost e au ap ∧
      SeparationOfComputePowers.briberyCost e au ap
        = e + au + ap) := by
  have hlock := Entrenchment.floor_quota_lock (I := I)
    (pkg.sharePath 0) (hyps.shares_sum 0) pkg.floor
    pkg.constitution.amendQuota (hyps.shares_floor 0)
    (le_trans hyps.amend_floor_interval hyps.quota_above_floor)
    hyps.quota_below_one
  refine ⟨fun q' => Entrenchment.self_entrenchment_impossible
      (I := I) (pkg.sharePath 0) pkg.constitution Finset.univ q'
      hlock.2,
    (ConstitutionalSafeguards.safeguards_amendable (I := I)).2⟩

#print axioms ConstitutionalIntegrityAndSafeguards.integrity_not_self_enforcing

omit [Fintype I] [DecidableEq I] in
/-- **NEGATIVE (principal): a cap alone is not Sybil
resistance, at any cap level.** For every positive cap and
every holder above it, splitting over sufficiently many
identities recovers the full uncapped weight exactly, while
the honest single identity remains capped at the cap. The
number of identities needed is finite at every cap, so no
cap, quota, or safeguard filter bounds recovered weight below
the holding: per-identity instruments inherit exactly the
strength of the supplied identity assignment and cost. This
is the exact boundary of the identity interface. -/
theorem cap_alone_not_sybil_resistance (x : I → ℝ) (i : I)
    (κ : ℝ) (hκ : 0 < κ) (habove : κ < x i) :
    ∃ n : ℕ, 1 < n ∧
      (∑ j : Fin n,
        min (DynamicOwnershipVoteCaps.splitHolding x i n j) κ)
        = x i ∧
      DynamicOwnershipVoteCaps.cappedWeights κ x i = κ := by
  obtain ⟨n, hn⟩ := exists_nat_gt (max (x i / κ) 1)
  have hn1 : 1 < n := by
    have h1 : (1 : ℝ) < n := lt_of_le_of_lt (le_max_right _ _) hn
    exact_mod_cast h1
  have hrec : x i ≤ n * κ := by
    have hlt : x i / κ < n :=
      lt_of_le_of_lt (le_max_left _ _) hn
    have h := (div_lt_iff₀ hκ).mp hlt
    linarith [h]
  have hsplit := DynamicOwnershipVoteCaps.splitting_evades_cap
    (I := I) x i (κ := κ) hκ habove n (by omega)
  exact ⟨n, hn1, hsplit.2.1 hrec, hsplit.2.2.2⟩

#print axioms ConstitutionalIntegrityAndSafeguards.cap_alone_not_sybil_resistance

/-- **NEGATIVE: below the threshold, splitting pays.**
Deterrence is a price, not a slope: if the supplied identity
cost is strictly below the Stage 1231 threshold, the
splitting gain is strictly positive: underfunded identity
infrastructure subsidises the honest against the splitter. -/
theorem identity_cost_below_threshold_profitable
    [Nonempty I]
    (pkg : IntegrityPackage I)
    (i : I) (n : ℕ)
    (hcap : 0 < pkg.constitution.voteCap)
    (habove : pkg.constitution.voteCap < pkg.sharePath 0 i)
    (hn : 1 < n)
    (hrec : pkg.sharePath 0 i ≤ n * pkg.constitution.voteCap)
    (hbelow : pkg.identityCost <
      pkg.weightValue
        * (pkg.sharePath 0 i - pkg.constitution.voteCap)
        / ((n : ℝ) - 1)) :
    0 < ControlRights.gain
      (pkg.sharePath 0 i - pkg.constitution.voteCap)
      pkg.weightValue (-(((n : ℝ) - 1) * pkg.identityCost)) := by
  have hiff := (integrity_identity_deterrence pkg i n hcap
    habove hn hrec).2.1
  by_contra hle
  exact absurd (hiff.mp (le_of_not_gt hle)) (not_le_of_gt hbelow)

#print axioms ConstitutionalIntegrityAndSafeguards.identity_cost_below_threshold_profitable

/-- **NEGATIVE: the boundary atlas.** Each headline
hypothesis is load-bearing: (1) no maintained floor, every
fixed quota in `[0, 1)` has simplex shares with a singleton
already decisive (Stage 1289 `no_floor_fixed_quota_fails`);
(2) floor alone does not stop cycling inside the safeguarded
set (Stage 1289 `floor_not_stability`); (3) infinite lock-in:
at majority quota, discount `1 / 2`, the cyclic successor is
a stationary equilibrium never eventually constant (Stage
1288) — patience does not settle governance below the lock
interval; (4) zero identity cost, evasion is a free lunch
and asymmetric (Stage 1231 `cap_evasion_free_lunch`); (5)
quota one paralyses, standing threshold makes appeal theatre
(Stage 1269 `safeguards_regressions`). Integrity is the
conjunction, at the stated interval and price, or one of
these. -/
theorem integrity_boundaries :
    (∀ q : ℝ, 0 ≤ q → q < 1 →
      ∃ x : Fin 2 → ℝ, VotedOwnership.Simplex x ∧
        VotingPower.Decisive x q {0} ∧
        x 1 < (1 - q) / 2) ∧
    (∃ sg : ConstitutionalSafeguards.Safeguards (Fin 3),
      (∀ c ∈ ({AmendmentCycles.cycleA, AmendmentCycles.cycleB,
          AmendmentCycles.cycleC} :
          Set ComputeConstitutionalAmendments.Constitution),
        ConstitutionalSafeguards.Safeguarded sg
          AmendmentCycles.cycleShares c
          ⟨Finset.univ, Finset.univ, 1 / 2, 0⟩) ∧
      VotingRulesOnMenu.Beats VotingRulesOnMenu.majorityRule
        AmendmentCycles.cyclePay AmendmentCycles.cycleShares
        AmendmentCycles.cycleA AmendmentCycles.cycleB ∧
      VotingRulesOnMenu.Beats VotingRulesOnMenu.majorityRule
        AmendmentCycles.cyclePay AmendmentCycles.cycleShares
        AmendmentCycles.cycleB AmendmentCycles.cycleC ∧
      VotingRulesOnMenu.Beats VotingRulesOnMenu.majorityRule
        AmendmentCycles.cyclePay AmendmentCycles.cycleShares
        AmendmentCycles.cycleC AmendmentCycles.cycleA) ∧
    (¬ ∃ T : ℕ, ∀ t ≥ T,
      InfiniteAmendmentCycles.cyclePath t
        = InfiniteAmendmentCycles.cyclePath T) ∧
    ((∑ j : Fin 4,
        min (DynamicOwnershipVoteCaps.splitHolding
          ![3 / 5, 1 / 5, 1 / 5] 0 4 j) (3 / 20)) = 3 / 5 ∧
      (∀ i : Fin 3, ¬ VotingPower.Decisive
        (DynamicOwnershipVoteCaps.cappedWeights (3 / 20)
          ![3 / 5, 1 / 5, 1 / 5]) (1 / 2) {i}) ∧
      (1 / 2 : ℝ) * (9 / 10) < 3 / 5) ∧
    ((∀ (pay : ComputeConstitutionalAmendments.Constitution
          → I → ℝ)
        (x : I → ℝ), (∀ i, 0 ≤ x i) →
        ∀ c c' : ComputeConstitutionalAmendments.Constitution,
        ¬ VotingRulesOnMenu.Beats
          (VotingRulesOnMenu.supermajorityRule 1) pay x c' c) ∧
      ¬ ComputeGovernanceAppeals.Standing
        (![3 / 5, 2 / 5] : Fin 2 → ℝ) (1 / 2) 1) := by
  have hcycle :=
    InfiniteAmendmentCycles.cycle_is_stationary_equilibrium
      (β := 1 / 2)
    (by norm_num) (by norm_num)
  have hevasion := DynamicOwnershipVoteCaps.cap_evasion_free_lunch
  have hregressions :=
    ConstitutionalSafeguards.safeguards_regressions (I := I)
  exact ⟨Entrenchment.no_floor_fixed_quota_fails,
    Entrenchment.floor_not_stability, hcycle.2.2.2,
    ⟨hevasion.1, hevasion.2.2.1, hevasion.2.2.2.2.1⟩,
    hregressions.2, hregressions.1.1⟩

#print axioms ConstitutionalIntegrityAndSafeguards.integrity_boundaries

/-- Witness constitution: amendment quota `3 / 4`, at the
safeguard floor and at the bottom of the lock interval for
floor `1 / 4`; vote cap `1 / 8`, below every holder's share so
the identity leg is non-degenerate. -/
noncomputable def integrityWitnessConstitution :
    ComputeConstitutionalAmendments.Constitution where
  lo := 0
  quota := 1 / 2
  amendQuota := 3 / 4
  voteCap := 1 / 8
  auditBudget := 0
  attestK := 1
  attestWindow := 0
  version := 0

#print axioms ConstitutionalIntegrityAndSafeguards.integrityWitnessConstitution

/-- Witness menu: the witness constitution, the Stage 1269
open and closed regimes, agenda always proposing closure —
closure is proposed at every date and the floor still holds,
because the closed regime was filtered out of the safeguarded
menu. -/
noncomputable def integrityWitnessMenu :
    GovernanceFeedbackAndAmendment.GovernanceMenu (Fin 4) where
  constitutions := {integrityWitnessConstitution}
  accessRegimes :=
    {ConstitutionalSafeguards.witnessOpen,
      ConstitutionalSafeguards.witnessClosed}
  agenda := id
  agendaAccess := fun _ => ConstitutionalSafeguards.witnessClosed
  distribution := fun _ => 0
  auditIncidence := fun _ => 0
  accessValue := fun _ => 0

#print axioms ConstitutionalIntegrityAndSafeguards.integrityWitnessMenu

/-- Witness package: Stage 1269 safeguards (entry floor `{2}`,
appeal threshold `1 / 4`, amendment-quota floor `3 / 4`,
separated powers with nonempty evidence), equal shares `1 / 4`
maintained at every date, floor `1 / 4`, identity cost `1` at
weight value `1` — above the deterrence threshold `1 / 8` for
holder `2` splitting over two identities. -/
noncomputable def integrityWitnessPackage : IntegrityPackage (Fin 4) where
  menu := integrityWitnessMenu
  safeguards := ConstitutionalSafeguards.witnessSafeguards
  constitution := integrityWitnessConstitution
  regime := ConstitutionalSafeguards.witnessOpen
  sharePath := fun _ => ConstitutionalSafeguards.witnessShares
  floor := 1 / 4
  identityCost := 1
  weightValue := 1

#print axioms ConstitutionalIntegrityAndSafeguards.integrityWitnessPackage

/-- **Non-vacuity witness, computed in full.** Every
`IntegrityHypotheses` field discharged on the witness package
(standing met exactly, floor `1 / 4` maintained, quota
interval met at its bottom) and the headline applied: floor
authorised at every date although the agenda proposes
closure, unanimity at every date, constant path absorbs with
non-paralysis, stable choice exists, holder `2` splitting
over two identities recovers `1 / 4` with gain non-positive
at identity cost `1` (threshold `1 / 8`), closed regime
filtered out, cap-alone NEGATIVE exhibited at the witness
cap. -/
theorem constitutional_integrity_witness :
    IntegrityHypotheses integrityWitnessPackage ∧
    (∀ t : ℕ, integrityWitnessPackage.safeguards.entryFloor ⊆
      (EndogenousAccess.accessPath
        (ConstitutionalSafeguards.safeguardedMenu
          integrityWitnessPackage.menu
          integrityWitnessPackage.safeguards)
        ConstitutionalSafeguards.witnessRegimeValue
        (integrityWitnessPackage.sharePath 0) 1 2
        integrityWitnessPackage.regime t).auth) ∧
    (∀ t : ℕ, ∀ S : Finset (Fin 4),
      VotingPower.Decisive (integrityWitnessPackage.sharePath t)
          integrityWitnessPackage.constitution.amendQuota S →
        S = Finset.univ) ∧
    Entrenchment.Absorbing
      (fun _ : ℕ => integrityWitnessConstitution) ∧
    (∀ t : ℕ, Entrenchment.NonParalysing
      (integrityWitnessPackage.sharePath t)
      integrityWitnessPackage.constitution.amendQuota) ∧
    (∃ c ∈ (ConstitutionalSafeguards.safeguardedMenu
        integrityWitnessPackage.menu
        integrityWitnessPackage.safeguards).constitutions,
      VotingRulesOnMenu.Unbeaten
        (VotingRulesOnMenu.supermajorityRule
          integrityWitnessPackage.safeguards.amendFloor)
        (fun _ _ => 0) (integrityWitnessPackage.sharePath 0)
        (ConstitutionalSafeguards.safeguardedMenu
          integrityWitnessPackage.menu
          integrityWitnessPackage.safeguards).constitutions c) ∧
    ((∑ j : Fin 2,
        min (DynamicOwnershipVoteCaps.splitHolding
          (integrityWitnessPackage.sharePath 0) 2 2 j)
          integrityWitnessPackage.constitution.voteCap)
        = 1 / 4) ∧
    ControlRights.gain
        (integrityWitnessPackage.sharePath 0 2
          - integrityWitnessPackage.constitution.voteCap)
        integrityWitnessPackage.weightValue
        (-(((2 : ℝ) - 1) * integrityWitnessPackage.identityCost))
        ≤ 0 ∧
    ConstitutionalSafeguards.witnessClosed ∉
      (ConstitutionalSafeguards.safeguardedMenu
        integrityWitnessPackage.menu
        integrityWitnessPackage.safeguards).accessRegimes ∧
    (∃ n : ℕ, 1 < n ∧
      (∑ j : Fin n,
        min (DynamicOwnershipVoteCaps.splitHolding
          (integrityWitnessPackage.sharePath 0) 2 n j)
          integrityWitnessPackage.constitution.voteCap)
        = integrityWitnessPackage.sharePath 0 2 ∧
      DynamicOwnershipVoteCaps.cappedWeights
          integrityWitnessPackage.constitution.voteCap
          (integrityWitnessPackage.sharePath 0) 2 = 1 / 8) := by
  have hshares_sum :
      ∑ i, ConstitutionalSafeguards.witnessShares i = 1 := by
    norm_num [ConstitutionalSafeguards.witnessShares,
      Fin.sum_univ_four]
  have hstanding : ComputeGovernanceAppeals.Standing
      ConstitutionalSafeguards.witnessShares
      ConstitutionalSafeguards.witnessSafeguards.appealThreshold
      2 := by
    norm_num [ComputeGovernanceAppeals.Standing,
      ConstitutionalSafeguards.witnessShares,
      ConstitutionalSafeguards.witnessSafeguards]
  have hsg : ConstitutionalSafeguards.Safeguarded
      integrityWitnessPackage.safeguards
      (integrityWitnessPackage.sharePath 0)
      integrityWitnessPackage.constitution
      integrityWitnessPackage.regime := by
    refine ⟨?_, ?_, by show (3 / 4 : ℝ) ≤ 3 / 4; norm_num⟩
    · intro i _
      exact Finset.mem_univ i
    · intro i hi
      have hi2 : i = 2 := by
        simpa [integrityWitnessPackage,
          ConstitutionalSafeguards.witnessSafeguards] using hi
      rw [hi2]
      exact hstanding
  have hregime_mem : integrityWitnessPackage.regime ∈
      (ConstitutionalSafeguards.safeguardedMenu
        integrityWitnessPackage.menu
        integrityWitnessPackage.safeguards).accessRegimes := by
    rw [(ConstitutionalSafeguards.safeguardedMenu_mem
      integrityWitnessPackage.menu
      integrityWitnessPackage.safeguards
      integrityWitnessPackage.constitution
      integrityWitnessPackage.regime).2]
    refine ⟨?_, fun i _ => Finset.mem_univ i⟩
    show integrityWitnessPackage.regime ∈
      ({ConstitutionalSafeguards.witnessOpen,
        ConstitutionalSafeguards.witnessClosed} :
        Finset (ComputeParticipationAccessGovernance.AccessRegime
          (Fin 4)))
    exact Finset.mem_insert_self _ _
  have hhyps : IntegrityHypotheses integrityWitnessPackage :=
    { safeguarded := hsg
      constitution_mem := Finset.mem_singleton_self _
      regime_mem := hregime_mem
      shares_sum := fun _ => hshares_sum
      shares_floor := fun _ _ => le_refl _
      floor_pos := by show (0 : ℝ) < 1 / 4; norm_num
      amend_floor_interval := by
        show (1 : ℝ) - 1 / 4 ≤ 3 / 4; norm_num
      quota_above_floor := by
        show (3 / 4 : ℝ) ≤ 3 / 4; norm_num
      quota_below_one := by show (3 / 4 : ℝ) < 1; norm_num
      regime_quota_nonneg := by
        show (0 : ℝ) ≤ 1 / 2; norm_num }
  have hhead := constitutional_integrity_headline
    integrityWitnessPackage hhyps
    ConstitutionalSafeguards.witnessRegimeValue 1 2
    (fun _ _ => 0)
    (fun _ : ℕ => integrityWitnessConstitution)
    (fun _ => Or.inl rfl)
    (fun _ => Finset.mem_singleton_self _) 2 2
    (by show (0 : ℝ) < 1 / 8; norm_num)
    (by show (1 / 8 : ℝ) < 1 / 4; norm_num)
    (by norm_num)
    (by show (1 / 4 : ℝ) ≤ 2 * (1 / 8); norm_num)
  have hsplit : (∑ j : Fin 2,
        min (DynamicOwnershipVoteCaps.splitHolding
          (integrityWitnessPackage.sharePath 0) 2 2 j)
          integrityWitnessPackage.constitution.voteCap)
        = 1 / 4 := by
    have h := (DynamicOwnershipVoteCaps.splitting_evades_cap
      (I := Fin 4) (integrityWitnessPackage.sharePath 0) 2
      (κ := integrityWitnessPackage.constitution.voteCap)
      (by show (0 : ℝ) < 1 / 8; norm_num)
      (by show (1 / 8 : ℝ) < 1 / 4; norm_num)
      2 (by norm_num)).2.1
      (by show (1 / 4 : ℝ) ≤ 2 * (1 / 8); norm_num)
    rw [h]
    show ConstitutionalSafeguards.witnessShares 2 = 1 / 4
    rfl
  have hgain : ControlRights.gain
        (integrityWitnessPackage.sharePath 0 2
          - integrityWitnessPackage.constitution.voteCap)
        integrityWitnessPackage.weightValue
        (-(((2 : ℝ) - 1) * integrityWitnessPackage.identityCost))
        ≤ 0 := by
    have hthr := hhead.2.2.2.2.mpr (by
      norm_num [integrityWitnessPackage,
        integrityWitnessConstitution,
        ConstitutionalSafeguards.witnessShares])
    simpa using hthr
  have hclosed_out : ConstitutionalSafeguards.witnessClosed ∉
      (ConstitutionalSafeguards.safeguardedMenu
        integrityWitnessPackage.menu
        integrityWitnessPackage.safeguards).accessRegimes :=
    integrity_closure_excluded integrityWitnessPackage
      ConstitutionalSafeguards.witnessClosed {0, 1} 2
      ⟨le_refl _, le_refl _⟩
      (Finset.mem_singleton_self 2) (by decide)
  have hsybil : ∃ n : ℕ, 1 < n ∧
      (∑ j : Fin n,
        min (DynamicOwnershipVoteCaps.splitHolding
          (integrityWitnessPackage.sharePath 0) 2 n j)
          integrityWitnessPackage.constitution.voteCap)
        = integrityWitnessPackage.sharePath 0 2 ∧
      DynamicOwnershipVoteCaps.cappedWeights
          integrityWitnessPackage.constitution.voteCap
          (integrityWitnessPackage.sharePath 0) 2 = 1 / 8 := by
    obtain ⟨n, hn1, hsum, hcap⟩ := cap_alone_not_sybil_resistance
      (I := Fin 4) (integrityWitnessPackage.sharePath 0) 2
      integrityWitnessPackage.constitution.voteCap
      (by show (0 : ℝ) < 1 / 8; norm_num)
      (by show (1 / 8 : ℝ) < 1 / 4; norm_num)
    refine ⟨n, hn1, hsum, ?_⟩
    rw [hcap]
    rfl
  exact ⟨hhyps, fun t => (hhead.1 t).2, hhead.2.1,
    hhead.2.2.1.1, hhead.2.2.1.2.1, hhead.2.2.2.1, hsplit,
    hgain, hclosed_out, hsybil⟩

#print axioms ConstitutionalIntegrityAndSafeguards.constitutional_integrity_witness

end ConstitutionalIntegrityAndSafeguards
