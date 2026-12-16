/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import ExitPrimitive
import IndividualLockIn
import CoordinationLockIn
import BufferStarvation
import GovernanceExit
import EndogenousStationaryGE

/-!
# Lock-in capstone (Stage 1308)

Milestone 9 asked why people stay in a worse arrangement. The
answer assembled here is not one predicate. Persistence has four
separate channels, proved in Stages 1303–1307, and this capstone
keeps them separate: they have different conditions, different
witnesses, and different escapes, and `channels_distinct` shows
each can bind while another does not.

1. **Individual** (Stages 1303–1304). An agent is locked in iff
   the gain from the better arrangement is positive but at most
   the exit cost. Staying is then optimal net of cost; the
   inefficiency, if any, is in the source of the cost, not the
   choice. Composed with Stage 1131: the frozen ownership split
   is stationary for any division, and remains chosen against a
   gross-better split when every agent's gain is below their
   exit cost (`frozen_split_persists`).
2. **Coordination** (Stage 1305). When the alternative's value
   rises in the number who switch, all-stay and all-leave are
   both equilibria, all-leave pays strictly more, and no single
   agent can move the economy between them. This channel binds
   even at zero exit cost: coordination is not cost.
3. **Liquidity** (Stage 1306). An agent whose buffer is below
   the exit cost cannot leave even when the gain exceeds the
   cost: wanting is not leaving, and observed staying is not
   contentment. Zero-capital workers sit in this channel by
   construction; a grant floor is the escape that needs no
   buffer.
4. **Governance** (Stage 1307). A status-quo supermajority in
   the Stage 1289 lock interval plus an exit cost closes both
   escape routes from a worse constitution — amendment blocked
   by quota, exit blocked by cost. The safeguard that stops
   cycling also protects a bad incumbent.

**Results.** One channel theorem per mechanism
(`individual_channel`, `coordination_channel`,
`liquidity_channel`, `governance_channel`), the Stage 1131
composition (`frozen_split_persists`), a NEGATIVE separation
result (`channels_distinct`: no channel implies another),
acceptance legs evaluated at the stage witnesses
(`acceptance_tests_m9`), a NEGATIVE boundaries bundle
(`boundaries_m9`), and a witness panel with one computed
instance per channel (`lockin_capstone_witness`).

**Built on.** Stage 1303 `ExitPrimitive` (gain, stays, locked-in
band), Stage 1304 `IndividualLockIn` (optimality, frozen split
remains chosen), Stage 1305 `CoordinationLockIn` (two
equilibria, no individual escape), Stage 1306
`BufferStarvation` (buffer-locked, wanting is not leaving),
Stage 1307 `GovernanceExit` (both channels closed, safeguard
protects incumbent), Stage 1131 `EndogenousStationaryGE`
(frozen split, `Ks`).

**Status: PARTIAL.** Assembly of Stages 1303–1307, each PARTIAL
with supplied exit costs, arrangement values, threshold form,
buffers, and menu/quota data as stated there. The channel
theorems are proved as stated from the stage results; no new
mechanism is claimed.

**Not claimed.** No single lock-in predicate and no ranking of
the four channels by importance. Population dynamics beyond a
fixed type set with arrangement choice remain OPEN: true
migration and entry of types are not modelled. Lock-in is not
proved to be inefficiency of choice (Stage 1304), coordination
lock-in is not a cost phenomenon (Stage 1305), and stability
under the governance channel is not quality (Stage 1307). Exit
financed by borrowing is debt, with the incidence of the
ownership-versus-debt milestone, not an escape assumed away
(Stage 1306).
-/

namespace LockInCapstone

variable {I : Type*}

/-- **Channel 1, individual.** Locked in iff the gain is
positive and at most the exit cost; strictly inside the band,
staying is optimal and leaving is strictly worse net of cost.
Stage 1303 band, Stage 1304 optimality. -/
theorem individual_channel (vA vB exitCost : I → ℝ) (i : I) :
    (ExitPrimitive.LockedIn vA vB exitCost i ↔
      0 < ExitPrimitive.gain vA vB i ∧
        ExitPrimitive.gain vA vB i ≤ exitCost i) ∧
    (0 < ExitPrimitive.gain vA vB i →
      ExitPrimitive.gain vA vB i < exitCost i →
      ExitPrimitive.LockedIn vA vB exitCost i ∧
        ExitPrimitive.Stays vA vB exitCost i ∧
        ¬ ExitPrimitive.Leaves vA vB exitCost i ∧
        vB i - exitCost i < vA i) :=
  ⟨ExitPrimitive.lockedIn_iff vA vB exitCost i, fun hgain h =>
    ⟨(IndividualLockIn.lockedIn_of_cost_gt_gain vA vB exitCost i
        hgain h).1,
      (IndividualLockIn.staying_optimal vA vB exitCost i h).1,
      (IndividualLockIn.staying_optimal vA vB exitCost i h).2.1,
      (IndividualLockIn.staying_optimal vA vB exitCost i h).2.2⟩⟩

#print axioms LockInCapstone.individual_channel

/-- **Channel 2, coordination.** Under the threshold conditions
of Stage 1305, all-stay and all-leave are both equilibria,
all-leave pays every agent strictly more, and a lone deviation
from all-stay pays strictly less than all-leave: no individual
escape. -/
theorem coordination_channel [Fintype I] [DecidableEq I]
    [Nonempty I] (vA exitCost : ℝ) (vB : ℕ → ℝ)
    (hcost : 0 ≤ exitCost)
    (hlone : vB 1 - exitCost ≤ vA)
    (hfull : vA < vB (Fintype.card I) - exitCost)
    (hcard : 2 ≤ Fintype.card I) :
    CoordinationLockIn.Equilibrium vA exitCost vB
        (fun _ : I => false) ∧
      CoordinationLockIn.Equilibrium vA exitCost vB
        (fun _ : I => true) ∧
      (∀ i : I, CoordinationLockIn.payoff vA exitCost vB
          (fun _ : I => false) i <
        CoordinationLockIn.payoff vA exitCost vB
          (fun _ : I => true) i) ∧
      ∀ i : I, CoordinationLockIn.payoff vA exitCost vB
          (Function.update (fun _ : I => false) i true) i <
        CoordinationLockIn.payoff vA exitCost vB
          (fun _ : I => true) i :=
  ⟨(CoordinationLockIn.two_equilibria vA exitCost vB hcost hlone
      hfull).1,
    (CoordinationLockIn.two_equilibria vA exitCost vB hcost hlone
      hfull).2.1,
    (CoordinationLockIn.two_equilibria vA exitCost vB hcost hlone
      hfull).2.2.1,
    (CoordinationLockIn.no_individual_escape vA exitCost vB hcard
      hlone hfull).1⟩

#print axioms LockInCapstone.coordination_channel

/-- **Channel 3, liquidity.** Buffer-locked iff the gain
exceeds the exit cost and the buffer is below it. In that
region the agent prefers to leave, does not actually leave, and
is not locked in in the Stage 1303 sense: staying is not
preferred at all. -/
theorem liquidity_channel (vA vB exitCost buffer : I → ℝ)
    (i : I) :
    (BufferStarvation.BufferLocked vA vB exitCost buffer i ↔
      exitCost i < ExitPrimitive.gain vA vB i ∧
        buffer i < exitCost i) ∧
    (exitCost i < ExitPrimitive.gain vA vB i →
      buffer i < exitCost i →
      ExitPrimitive.Leaves vA vB exitCost i ∧
        ¬ BufferStarvation.ActuallyLeaves vA vB exitCost
            buffer i ∧
        ¬ ExitPrimitive.LockedIn vA vB exitCost i ∧
        BufferStarvation.BufferLocked vA vB exitCost buffer i) :=
  ⟨BufferStarvation.buffer_locked_iff vA vB exitCost buffer i,
    fun hgain hbuf =>
      BufferStarvation.wanting_not_leaving vA vB exitCost buffer i
        hgain hbuf⟩

#print axioms LockInCapstone.liquidity_channel

/-- **Channel 4, governance.** Shares with a maintained floor
`f`, quota in the lock interval `[1 - f, 1)`, a blocker who
does not strictly prefer the challenger, and every holder's
gain at most their exit cost: amendment and exit are both
closed, the lock is not paralysis, and no coalition missing
one holder is decisive. Stage 1307. -/
theorem governance_channel [Fintype I] [DecidableEq I]
    [Nonempty I]
    (pay : ComputeConstitutionalAmendments.Constitution →
      I → ℝ)
    (x : I → ℝ) (hsum : ∑ i, x i = 1) (f q : ℝ)
    (hf : ∀ i : I, f ≤ x i) (hqlo : 1 - f ≤ q) (hqhi : q < 1)
    (c c' : ComputeConstitutionalAmendments.Constitution)
    (blocker : I) (hblock : pay c' blocker ≤ pay c blocker)
    (exitCost : I → ℝ)
    (hstay : ∀ i : I,
      ExitPrimitive.gain (pay c) (pay c') i ≤ exitCost i) :
    GovernanceExit.BothChannelsClosed pay x q c c' exitCost ∧
      Entrenchment.NonParalysing x q ∧
      ∀ i : I, ¬ VotingPower.Decisive x q (Finset.univ \ {i}) :=
  GovernanceExit.both_channels_closed pay x hsum f q hf hqlo
    hqhi c c' blocker hblock exitCost hstay

#print axioms LockInCapstone.governance_channel

/-- **Stage 1131 composition.** The frozen ownership split is
stationary under any division and remains chosen against a
gross-better division when every agent's gain is below their
exit cost: aggregates are pinned by Stage 1131, who owns what
is pinned by the exit cost. Stage 1304. -/
theorem frozen_split_persists {ι : Type*} [Fintype ι]
    {A α β : ℝ} (hA : 0 < A) (hα : 0 < α) (hα1 : α < 1)
    (hβ : 0 < β)
    (h h' : JointHouseholdSaving.Households ι
      (EndogenousStationaryGE.Ks A α β))
    (exitCost : ι → ℝ)
    (hcost : ∀ i,
      ExitPrimitive.gain h.k0 h'.k0 i < exitCost i) (t : ℕ) :
    (∀ i, ExitPrimitive.Stays h.k0 h'.k0 exitCost i) ∧
      ∑ i, JointHouseholdSaving.kap A α β
          (EndogenousStationaryGE.Ks A α β) h i t =
        ∑ i, JointHouseholdSaving.kap A α β
          (EndogenousStationaryGE.Ks A α β) h' i t ∧
      (∀ i, JointHouseholdSaving.kap A α β
          (EndogenousStationaryGE.Ks A α β) h i t = h.k0 i) ∧
      ∀ i, JointHouseholdSaving.kap A α β
          (EndogenousStationaryGE.Ks A α β) h' i t = h'.k0 i :=
  IndividualLockIn.frozen_split_remains_chosen hA hα hα1 hβ h h'
    exitCost hcost t

#print axioms LockInCapstone.frozen_split_persists

/-- **NEGATIVE: the four channels are distinct.** No channel
implies another, exhibited at the stage witnesses:
coordination locks in at zero exit cost with nobody locked in
individually; the buffer binds where the individual channel
does not; the individual channel binds with an ample buffer;
and the governance channel closes both routes at a quota
where the majority's gain is positive. Merging these into one
lock-in predicate would erase exactly the conditions that
separate them. -/
theorem channels_distinct :
    (CoordinationLockIn.Equilibrium (I := Fin 3) 10 0
        (fun m => 8 + 2 * (m : ℝ)) (fun _ => false) ∧
      CoordinationLockIn.Equilibrium (I := Fin 3) 10 0
        (fun m => 8 + 2 * (m : ℝ)) (fun _ => true) ∧
      ¬ ExitPrimitive.LockedIn (fun _ : Fin 3 => (10 : ℝ))
          (fun _ => 8 + 2 * ((1 : ℕ) : ℝ)) (fun _ => 0) 0) ∧
    (BufferStarvation.BufferLocked (fun _ : Fin 1 => (10 : ℝ))
        (fun _ => 13) (fun _ => 2) (fun _ => 1 / 2) 0 ∧
      ¬ ExitPrimitive.LockedIn (fun _ : Fin 1 => (10 : ℝ))
          (fun _ => 13) (fun _ => 2) 0) ∧
    (ExitPrimitive.LockedIn (fun _ : Fin 1 => (10 : ℝ))
        (fun _ => 11) (fun _ => 2) 0 ∧
      ¬ BufferStarvation.BufferLocked (fun _ : Fin 1 => (10 : ℝ))
          (fun _ => 11) (fun _ => 2) (fun _ => 5) 0) ∧
    GovernanceExit.BothChannelsClosed GovernanceExit.govPay
        GovernanceExit.govShares (3 / 4)
        GovernanceExit.govIncumbent GovernanceExit.govChallenger
        (fun _ => 2) ∧
      ExitPrimitive.gain (GovernanceExit.govPay
          GovernanceExit.govIncumbent)
        (GovernanceExit.govPay GovernanceExit.govChallenger)
        0 = 1 := by
  have hcard : Fintype.card (Fin 3) = 3 := by simp
  have hcoord := CoordinationLockIn.coordination_not_cost
    (I := Fin 3) 10 (fun m => 8 + 2 * (m : ℝ)) (by norm_num)
    (by rw [hcard]; norm_num)
  have hbuf := BufferStarvation.wanting_not_leaving
    (fun _ : Fin 1 => (10 : ℝ)) (fun _ => 13) (fun _ => 2)
    (fun _ => 1 / 2) 0 (by norm_num [ExitPrimitive.gain])
    (by norm_num)
  refine ⟨⟨hcoord.1, hcoord.2.1, ?_⟩, ⟨hbuf.2.2.2, hbuf.2.2.1⟩,
    ⟨?_, ?_⟩, GovernanceExit.governance_exit_witness.1,
    GovernanceExit.governance_exit_witness.2.2.2.1⟩
  · norm_num [ExitPrimitive.LockedIn, ExitPrimitive.Stays,
      ExitPrimitive.gain]
  · norm_num [ExitPrimitive.LockedIn, ExitPrimitive.Stays,
      ExitPrimitive.gain]
  · norm_num [BufferStarvation.BufferLocked,
      ExitPrimitive.Leaves, BufferStarvation.CanFund]

#print axioms LockInCapstone.channels_distinct

/-- **Acceptance tests, Milestone 9.** One evaluated leg per
stage at its witness numbers: the Stage 1303 band endpoints,
the Stage 1304 ten-percent transfer tax and frozen split, the
Stage 1305 two equilibria with payoff values, the Stage 1306
buffer threshold, and the Stage 1307 closed channels with the
majority gain computed. -/
theorem acceptance_tests_m9 :
    (ExitPrimitive.LockedIn (fun _ : Fin 1 => (10 : ℝ))
        (fun _ => 11) (fun _ => 2) 0 ∧
      ExitPrimitive.Leaves (fun _ : Fin 1 => (10 : ℝ))
        (fun _ => 11) (fun _ => 1 / 2) 0) ∧
    (ExitPrimitive.LockedIn (fun _ : Fin 1 => (100 : ℝ))
        (fun _ => 106) (fun _ => 10) 0 ∧
      ExitPrimitive.Leaves (fun _ : Fin 1 => (100 : ℝ))
        (fun _ => 112) (fun _ => 10) 0) ∧
    (EndogenousStationaryGE.Ks 40 (1 / 2) (1 / 2) = 100 ∧
      ExitPrimitive.gain IndividualLockIn.incumbentDivision.k0
          IndividualLockIn.equalDivision.k0 1 = 25 ∧
      ExitPrimitive.LockedIn
          IndividualLockIn.incumbentDivision.k0
          IndividualLockIn.equalDivision.k0 (fun _ => 30) 1) ∧
    (CoordinationLockIn.Equilibrium (I := Fin 3) 10 1
        (fun m => 8 + 2 * (m : ℝ)) (fun _ => false) ∧
      CoordinationLockIn.Equilibrium (I := Fin 3) 10 1
        (fun m => 8 + 2 * (m : ℝ)) (fun _ => true) ∧
      (∀ i : Fin 3, CoordinationLockIn.payoff 10 1
          (fun m => 8 + 2 * (m : ℝ)) (fun _ => false) i = 10) ∧
      (∀ i : Fin 3, CoordinationLockIn.payoff 10 1
          (fun m => 8 + 2 * (m : ℝ)) (fun _ => true) i = 13) ∧
      ∀ i : Fin 3, CoordinationLockIn.payoff 10 1
          (fun m => 8 + 2 * (m : ℝ))
          (Function.update (fun _ => false) i true) i = 9) ∧
    (BufferStarvation.BufferLocked (fun _ : Fin 1 => (10 : ℝ))
        (fun _ => 13) (fun _ => 2) (fun _ => 1 / 2) 0 ∧
      ¬ BufferStarvation.ActuallyLeaves (fun _ : Fin 1 => (10 : ℝ))
          (fun _ => 13) (fun _ => 2) (fun _ => 1 / 2) 0 ∧
      BufferStarvation.ActuallyLeaves (fun _ : Fin 1 => (10 : ℝ))
          (fun _ => 13) (fun _ => 2) (fun _ => 2) 0) ∧
    GovernanceExit.BothChannelsClosed GovernanceExit.govPay
        GovernanceExit.govShares (3 / 4)
        GovernanceExit.govIncumbent GovernanceExit.govChallenger
        (fun _ => 2) ∧
      Entrenchment.NonParalysing GovernanceExit.govShares
        (3 / 4) := by
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩,
    ⟨IndividualLockIn.frozen_split_witness.1,
      IndividualLockIn.frozen_split_witness.2.2.1,
      IndividualLockIn.frozen_split_witness.2.2.2.1⟩,
    ⟨CoordinationLockIn.coordination_witness.1,
      CoordinationLockIn.coordination_witness.2.1,
      CoordinationLockIn.coordination_witness.2.2.1,
      CoordinationLockIn.coordination_witness.2.2.2.1,
      CoordinationLockIn.coordination_witness.2.2.2.2.1⟩,
    ⟨?_, ?_, ?_⟩,
    GovernanceExit.governance_exit_witness.1,
    GovernanceExit.governance_exit_witness.2.1⟩
  · norm_num [ExitPrimitive.LockedIn, ExitPrimitive.Stays,
      ExitPrimitive.gain]
  · norm_num [ExitPrimitive.Leaves]
  · norm_num [ExitPrimitive.LockedIn, ExitPrimitive.Stays,
      ExitPrimitive.gain]
  · norm_num [ExitPrimitive.Leaves]
  · norm_num [BufferStarvation.BufferLocked,
      ExitPrimitive.Leaves, BufferStarvation.CanFund]
  · norm_num [BufferStarvation.ActuallyLeaves,
      ExitPrimitive.Leaves, BufferStarvation.CanFund]
  · norm_num [BufferStarvation.ActuallyLeaves,
      ExitPrimitive.Leaves, BufferStarvation.CanFund]

#print axioms LockInCapstone.acceptance_tests_m9

/-- **NEGATIVE: boundaries of Milestone 9.** The costless
limit recovers free switching and nobody is locked in;
lock-in is not inefficiency of choice, since staying beats
leaving net of cost and the destroyed-versus-transferred
incidence differs by exactly the cost; coordination lock-in
survives at zero cost, so it is not a cost phenomenon; a gain
above the cost escapes the individual channel; and a buffer
at the cost escapes the liquidity channel. Population
dynamics beyond fixed types remain OPEN and are not asserted
here. -/
theorem boundaries_m9 :
    (∀ (vA vB : Fin 1 → ℝ) (i : Fin 1),
      ¬ ExitPrimitive.LockedIn vA vB (fun _ => 0) i ∧
        (ExitPrimitive.Leaves vA vB (fun _ => 0) i ↔
          0 < ExitPrimitive.gain vA vB i)) ∧
    (ExitPrimitive.LockedIn (fun _ : Fin 1 => (10 : ℝ))
        (fun _ => 11) (fun _ => 2) 0 ∧
      (11 : ℝ) - 2 < 10 ∧
      ExitPrimitive.switchTotalTransferred 11 2 -
          ExitPrimitive.switchTotalDestroyed 11 2 = 2) ∧
    (CoordinationLockIn.Equilibrium (I := Fin 3) 10 0
        (fun m => 8 + 2 * (m : ℝ)) (fun _ => false) ∧
      CoordinationLockIn.Equilibrium (I := Fin 3) 10 0
        (fun m => 8 + 2 * (m : ℝ)) (fun _ => true)) ∧
    (ExitPrimitive.Leaves (fun _ : Fin 1 => (10 : ℝ))
        (fun _ => 13) (fun _ => 2) 0 ∧
      ¬ ExitPrimitive.LockedIn (fun _ : Fin 1 => (10 : ℝ))
          (fun _ => 13) (fun _ => 2) 0) ∧
    BufferStarvation.ActuallyLeaves (fun _ : Fin 1 => (10 : ℝ))
        (fun _ => 13) (fun _ => 2) (fun _ => 2) 0 := by
  have hcard : Fintype.card (Fin 3) = 3 := by simp
  have hcoord := CoordinationLockIn.coordination_not_cost
    (I := Fin 3) 10 (fun m => 8 + 2 * (m : ℝ)) (by norm_num)
    (by rw [hcard]; norm_num)
  have hnotineff := IndividualLockIn.lockin_not_inefficiency_proof
    (fun _ : Fin 1 => (10 : ℝ)) (fun _ => 11) (fun _ => 2) 0
    (by norm_num [ExitPrimitive.gain])
    (by norm_num [ExitPrimitive.gain])
  have hsmall := IndividualLockIn.small_cost_no_lockin
    (fun _ : Fin 1 => (10 : ℝ)) (fun _ => 13) (fun _ => 2) 0
    (by norm_num [ExitPrimitive.gain])
  refine ⟨fun vA vB i =>
      ⟨(ExitPrimitive.costless_limit vA vB i).2.2,
        (ExitPrimitive.costless_limit vA vB i).2.1⟩,
    ⟨hnotineff.1, hnotineff.2.1, hnotineff.2.2.1⟩,
    ⟨hcoord.1, hcoord.2.1⟩, hsmall, ?_⟩
  norm_num [BufferStarvation.ActuallyLeaves,
    ExitPrimitive.Leaves, BufferStarvation.CanFund]

#print axioms LockInCapstone.boundaries_m9

/-- **Witness panel.** One computed instance per channel, at
the stage witness numbers, with every hypothesis discharged:
individual gain `6` against a ten-percent transfer tax of
`10`; coordination payoffs `10` staying, `9` deviating alone,
`13` leaving together; liquidity buffer `1 / 2` against cost
`2` and gain `3`; governance quota `3 / 4` with majority gain
`1` and both channels closed; and the frozen split at
`Ks = 100` with gain `25` against cost `30`. -/
theorem lockin_capstone_witness :
    (ExitPrimitive.gain (fun _ : Fin 1 => (100 : ℝ))
        (fun _ => 106) 0 = 6 ∧
      ExitPrimitive.LockedIn (fun _ : Fin 1 => (100 : ℝ))
          (fun _ => 106) (fun _ => 10) 0 ∧
      (106 : ℝ) - 10 - 100 = -4) ∧
    ((∀ i : Fin 3, CoordinationLockIn.payoff 10 1
          (fun m => 8 + 2 * (m : ℝ)) (fun _ => false) i = 10) ∧
      (∀ i : Fin 3, CoordinationLockIn.payoff 10 1
          (fun m => 8 + 2 * (m : ℝ))
          (Function.update (fun _ => false) i true) i = 9) ∧
      ∀ i : Fin 3, CoordinationLockIn.payoff 10 1
          (fun m => 8 + 2 * (m : ℝ)) (fun _ => true) i = 13) ∧
    (ExitPrimitive.gain (fun _ : Fin 1 => (10 : ℝ))
        (fun _ => 13) 0 = 3 ∧
      BufferStarvation.BufferLocked (fun _ : Fin 1 => (10 : ℝ))
          (fun _ => 13) (fun _ => 2) (fun _ => 1 / 2) 0 ∧
      ¬ BufferStarvation.ActuallyLeaves (fun _ : Fin 1 => (10 : ℝ))
          (fun _ => 13) (fun _ => 2) (fun _ => 1 / 2) 0) ∧
    (GovernanceExit.BothChannelsClosed GovernanceExit.govPay
        GovernanceExit.govShares (3 / 4)
        GovernanceExit.govIncumbent GovernanceExit.govChallenger
        (fun _ => 2) ∧
      ExitPrimitive.gain (GovernanceExit.govPay
          GovernanceExit.govIncumbent)
        (GovernanceExit.govPay GovernanceExit.govChallenger)
        0 = 1) ∧
    EndogenousStationaryGE.Ks 40 (1 / 2) (1 / 2) = 100 ∧
      ExitPrimitive.LockedIn
          IndividualLockIn.incumbentDivision.k0
          IndividualLockIn.equalDivision.k0 (fun _ => 30) 1 := by
  refine ⟨⟨by norm_num [ExitPrimitive.gain], ?_, by norm_num⟩,
    ⟨CoordinationLockIn.coordination_witness.2.2.1,
      CoordinationLockIn.coordination_witness.2.2.2.2.1,
      CoordinationLockIn.coordination_witness.2.2.2.1⟩,
    ⟨by norm_num [ExitPrimitive.gain], ?_, ?_⟩,
    ⟨GovernanceExit.governance_exit_witness.1,
      GovernanceExit.governance_exit_witness.2.2.2.1⟩,
    IndividualLockIn.frozen_split_witness.1,
    IndividualLockIn.frozen_split_witness.2.2.2.1⟩
  · norm_num [ExitPrimitive.LockedIn, ExitPrimitive.Stays,
      ExitPrimitive.gain]
  · norm_num [BufferStarvation.BufferLocked,
      ExitPrimitive.Leaves, BufferStarvation.CanFund]
  · norm_num [BufferStarvation.ActuallyLeaves,
      ExitPrimitive.Leaves, BufferStarvation.CanFund]

#print axioms LockInCapstone.lockin_capstone_witness

end LockInCapstone
