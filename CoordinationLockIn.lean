/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import ExitPrimitive
import ComputeGovernanceCoalitions
import AmendmentCycles

/-!
# Coordination lock-in (Stage 1305)

Stage 1303 priced leaving for one agent: stay iff the gain is at
most the exit cost. This stage adds the thickness externality
the base does not have: the alternative arrangement's value
depends on how many switch. A switcher when `m` agents in total
switch receives `vB m - exitCost`; a stayer receives the
incumbent value `vA`, independent of `m`. The form of `vB` is
supplied — network, market thickness, a constitution that only
works if enough adopt it — and no monotonicity is assumed
unless stated. Coalitional migration is new here; Stage 1157
disclaims coalitional entry, and Stage 1229 is cited for the
blocking form only.

Two equilibria coexist under two inequalities. All-stay is an
equilibrium iff a lone switcher does not gain,
`vB 1 - exitCost ≤ vA` (`all_stay_equilibrium_iff`), which is
Stage 1303 `Stays` at the lone-switcher value. All-leave is an
equilibrium iff staying does not beat the full-coordination
payoff, `vA ≤ vB n - exitCost` (`all_leave_equilibrium_iff`),
where `n` is the number of agents. When both hold with the
second strict, all-leave Pareto-dominates all-stay gross and
net, yet all-stay is stable (`two_equilibria`).

The principal NEGATIVE is `no_individual_escape`: in that
regime no single agent can move the economy to the better
equilibrium — a unilateral switch earns at most the incumbent
value, strictly below the all-leave payoff, and the profile
reached by one deviation is not all-leave when there are at
least two agents. Escape is coalitional or it does not happen:
a coalition of `m` switching jointly gains iff
`vA < vB m - exitCost` (`coalition_escape_iff`), so the
smallest escaping coalition is a threshold the lone agent
fails and the whole population passes.

The companion NEGATIVE is `coordination_not_cost`: even at
zero exit cost, coordination alone locks in — `vB 1 ≤ vA <
vB n` gives both equilibria with `exitCost = 0`, where Stage
1303's band is empty and nobody is locked in individually.
Positive exit cost widens the all-stay basin
(`basin_widens_in_cost`): the lone-switcher inequality, once
true, stays true at any larger cost. Cost and coordination
are two distinct mechanisms and are kept separate in the
Stage 1308 capstone. Stage 1267's governance analogue is
transported in `stable_not_better`: a constitution unbeaten
at quota `3 / 4` that a majority beats — stability is not
quality, in voting as in switching.

**Results.** `switchCount`, `payoff`, `Equilibrium`
definitions; `all_stay_equilibrium_iff`,
`all_leave_equilibrium_iff`, `two_equilibria`,
`coalition_escape_iff`, `basin_widens_in_cost`;
NEGATIVE `no_individual_escape`, NEGATIVE
`coordination_not_cost`; `stable_not_better` (Stage 1267
transport); `coordination_witness` at `Fin 3`, `vA = 10`,
`vB m = 8 + 2 * m`, `exitCost = 1`, verified agent by agent.

**Built on.** Stage 1303 (`ExitPrimitive.Stays`,
`stays_iff_gain_le`, `costless_limit`), Stage 1229
(`ComputeGovernanceCoalitions.Blocking`,
`blocking_minority_veto`), Stage 1267
(`AmendmentCycles.stability_is_status_quo_bias`).

**Status: PARTIAL, principal NEGATIVE.** The two-equilibrium
characterisation is proved as stated for the supplied
threshold form; where `vB` comes from — how thickness is
produced, whether a coordinator or agenda can select the
better equilibrium — is not modelled. Draft, not yet
compiled; CI is the first compiler. Manifest, lakefile and
axiom-log entries follow CI confirmation.

**Not claimed.** That all-leave is reached by any dynamic
process, that a coalition can organise or enforce joint
switching, that values are symmetric across agents beyond
this stage's stated form, or that the better equilibrium is
better once the exit cost's incidence (Stage 1303
destroyed-versus-transferred) is priced. Population dynamics
remain open.
-/

namespace CoordinationLockIn

open scoped Classical

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- Number of agents who switch under profile `s`. -/
def switchCount (s : I → Bool) : ℕ :=
  ∑ i, if s i then 1 else 0

#print axioms CoordinationLockIn.switchCount

/-- Payoff to agent `i` under profile `s`: a switcher receives
the alternative's value at the total number of switchers, net
of exit cost; a stayer receives the incumbent value. The
threshold form `vB` is supplied. -/
def payoff (vA exitCost : ℝ) (vB : ℕ → ℝ) (s : I → Bool)
    (i : I) : ℝ :=
  if s i then vB (switchCount s) - exitCost else vA

#print axioms CoordinationLockIn.payoff

/-- A profile is an equilibrium when no agent gains by flipping
their own choice alone, holding the others fixed. -/
def Equilibrium (vA exitCost : ℝ) (vB : ℕ → ℝ)
    (s : I → Bool) : Prop :=
  ∀ i, payoff vA exitCost vB (Function.update s i (!s i)) i
    ≤ payoff vA exitCost vB s i

#print axioms CoordinationLockIn.Equilibrium

/-- Nobody switches: count zero. -/
theorem switchCount_all_stay :
    switchCount (fun _ : I => false) = 0 := by
  unfold switchCount
  simp

#print axioms CoordinationLockIn.switchCount_all_stay

/-- Everybody switches: count is the population. -/
theorem switchCount_all_leave :
    switchCount (fun _ : I => true) = Fintype.card I := by
  unfold switchCount
  simp

#print axioms CoordinationLockIn.switchCount_all_leave

/-- One agent deviating from all-stay switches alone: count
one. This is the lone-switcher value the all-stay equilibrium
turns on. -/
theorem switchCount_lone_deviation (i : I) :
    switchCount (Function.update (fun _ : I => false) i true)
      = 1 := by
  unfold switchCount
  rw [Fintype.sum_eq_single i (fun j hji => by
    simp [Function.update_of_ne hji])]
  simp

#print axioms CoordinationLockIn.switchCount_lone_deviation

/-- **All-stay equilibrium characterisation.** All-stay is an
equilibrium iff a lone switcher does not gain:
`vB 1 - exitCost ≤ vA`. Exactly Stage 1303 `Stays` evaluated
at the lone-switcher value — individual lock-in is the
`m = 1` slice of coordination lock-in. -/
theorem all_stay_equilibrium_iff (vA exitCost : ℝ)
    (vB : ℕ → ℝ) [Nonempty I] :
    Equilibrium vA exitCost vB (fun _ : I => false) ↔
      vB 1 - exitCost ≤ vA ∧
      ∀ i : I, ExitPrimitive.Stays (fun _ => vA)
        (fun _ => vB 1) (fun _ => exitCost) i := by
  constructor
  · intro h
    obtain ⟨i₀⟩ := ‹Nonempty I›
    have hi := h i₀
    unfold payoff at hi
    simp only [Bool.not_false] at hi
    rw [switchCount_lone_deviation] at hi
    simp only [Function.update_self, Bool.not_false, if_true,
      if_false] at hi
    refine ⟨hi, fun i => ?_⟩
    unfold ExitPrimitive.Stays
    exact hi
  · rintro ⟨h, -⟩ i
    unfold payoff
    simp only [Bool.not_false]
    rw [switchCount_lone_deviation]
    simp only [Function.update_self, Bool.not_false, if_true,
      if_false]
    exact h

#print axioms CoordinationLockIn.all_stay_equilibrium_iff

/-- **All-leave equilibrium characterisation.** All-leave is
an equilibrium iff staying does not beat the
full-coordination payoff: `vA ≤ vB n - exitCost`, `n` the
population. A deviator who stays earns `vA` whatever the
others do, so only the full-coordination value matters. -/
theorem all_leave_equilibrium_iff (vA exitCost : ℝ)
    (vB : ℕ → ℝ) [Nonempty I] :
    Equilibrium vA exitCost vB (fun _ : I => true) ↔
      vA ≤ vB (Fintype.card I) - exitCost := by
  constructor
  · intro h
    obtain ⟨i₀⟩ := ‹Nonempty I›
    have hi := h i₀
    unfold payoff at hi
    rw [switchCount_all_leave] at hi
    simp only [Function.update_self, Bool.not_true, if_false,
      if_true] at hi
    exact hi
  · intro h i
    unfold payoff
    rw [switchCount_all_leave]
    simp only [Function.update_self, Bool.not_true, if_false,
      if_true]
    exact h

#print axioms CoordinationLockIn.all_leave_equilibrium_iff

/-- **Two equilibria, the better one unreachable alone.**
When a lone switcher does not gain but full coordination
strictly beats the incumbent net of cost, all-stay and
all-leave are both equilibria and every agent is strictly
better off at all-leave, gross (`vA < vB n`) and net
(`vA < vB n - exitCost`) at any non-negative exit cost. -/
theorem two_equilibria (vA exitCost : ℝ) (vB : ℕ → ℝ)
    [Nonempty I] (hcost : 0 ≤ exitCost)
    (hlone : vB 1 - exitCost ≤ vA)
    (hfull : vA < vB (Fintype.card I) - exitCost) :
    Equilibrium vA exitCost vB (fun _ : I => false) ∧
    Equilibrium vA exitCost vB (fun _ : I => true) ∧
    (∀ i : I, payoff vA exitCost vB (fun _ : I => false) i
      < payoff vA exitCost vB (fun _ : I => true) i) ∧
    vA < vB (Fintype.card I) := by
  refine ⟨(all_stay_equilibrium_iff (I := I) vA exitCost vB).mpr
      ⟨hlone, fun i => hlone⟩,
    (all_leave_equilibrium_iff (I := I) vA exitCost vB).mpr
      hfull.le,
    fun i => ?_, by linarith⟩
  unfold payoff
  rw [switchCount_all_leave]
  simp only [if_false, if_true]
  exact hfull

#print axioms CoordinationLockIn.two_equilibria

/-- **NEGATIVE: no individual escape.** In the two-equilibrium
regime with at least two agents, no single agent can move
the economy to the better equilibrium: a unilateral switch
from all-stay earns at most the incumbent value, strictly
below the all-leave payoff, and the profile one deviation
reaches is not all-leave. The better equilibrium exists and
is Pareto-superior; individual rationality at all-stay
cannot reach it. -/
theorem no_individual_escape (vA exitCost : ℝ) (vB : ℕ → ℝ)
    (hcard : 2 ≤ Fintype.card I)
    (hlone : vB 1 - exitCost ≤ vA)
    (hfull : vA < vB (Fintype.card I) - exitCost) :
    (∀ i : I, payoff vA exitCost vB
        (Function.update (fun _ : I => false) i true) i
      < payoff vA exitCost vB (fun _ : I => true) i) ∧
    (∀ i : I, Function.update (fun _ : I => false) i true
      ≠ fun _ : I => true) := by
  constructor
  · intro i
    unfold payoff
    rw [switchCount_lone_deviation, switchCount_all_leave]
    simp only [Function.update_self, if_true]
    linarith
  · intro i hEq
    have hcard' : Fintype.card I ≤ 1 := by
      have h := congrArg switchCount hEq
      rw [switchCount_lone_deviation, switchCount_all_leave]
        at h
      omega
    omega

#print axioms CoordinationLockIn.no_individual_escape

/-- **Coalitional escape threshold.** A coalition of `m`
agents switching jointly from all-stay gains iff
`vA < vB m - exitCost`. The lone agent is the case `m = 1`
and the whole population the case `m = n`; between them sits
the smallest escaping coalition, whose existence the
two-equilibrium conditions guarantee at `m = n` and deny at
`m = 1`. Organising that coalition is not modelled. -/
theorem coalition_escape_iff (vA exitCost : ℝ) (vB : ℕ → ℝ)
    (m : ℕ) :
    vA < vB m - exitCost ↔
      ExitPrimitive.Leaves (fun _ : Fin 1 => vA)
        (fun _ => vB m) (fun _ => exitCost) 0 := by
  unfold ExitPrimitive.Leaves
  constructor <;> intro h <;> linarith

#print axioms CoordinationLockIn.coalition_escape_iff

/-- **Basin widens in cost.** If all-stay is an equilibrium
at exit cost `exitCost`, it remains one at any larger cost:
positive cost widens the coordination basin. The converse
fails — see `coordination_not_cost`. -/
theorem basin_widens_in_cost (vA exitCost exitCost' : ℝ)
    (vB : ℕ → ℝ) [Nonempty I] (hle : exitCost ≤ exitCost')
    (h : Equilibrium vA exitCost vB (fun _ : I => false)) :
    Equilibrium vA exitCost' vB (fun _ : I => false) := by
  rw [all_stay_equilibrium_iff] at h
  rw [all_stay_equilibrium_iff]
  refine ⟨by linarith [h.1], fun i => by
    show vB 1 - exitCost' ≤ vA; linarith [h.1]⟩

#print axioms CoordinationLockIn.basin_widens_in_cost

/-- **NEGATIVE: coordination is not cost.** At zero exit cost
Stage 1303's lock-in band is empty — nobody is individually
locked in — yet if a lone switcher does not gain and full
coordination strictly beats the incumbent, all-stay and
all-leave are both equilibria and all-leave is strictly
better for everyone. Lock-in by coordination alone, with no
cost to blame; conflating the two mechanisms misstates what
a cost reduction would fix. -/
theorem coordination_not_cost (vA : ℝ) (vB : ℕ → ℝ)
    [Nonempty I] (hlone : vB 1 ≤ vA)
    (hfull : vA < vB (Fintype.card I)) :
    Equilibrium vA 0 vB (fun _ : I => false) ∧
    Equilibrium vA 0 vB (fun _ : I => true) ∧
    (∀ i : I, payoff vA 0 vB (fun _ : I => false) i
      < payoff vA 0 vB (fun _ : I => true) i) ∧
    ¬ ExitPrimitive.LockedIn (fun _ : I => vA)
      (fun _ => vB 1) (fun _ => 0)
      (Classical.arbitrary I) := by
  obtain ⟨h1, h2, h3, -⟩ := two_equilibria (I := I) vA 0 vB
    le_rfl (by simpa using hlone) (by simpa using hfull)
  refine ⟨h1, h2, h3, ?_⟩
  rw [ExitPrimitive.lockedIn_iff]
  rintro ⟨hpos, -⟩
  have hpos' : (0 : ℝ) < vB 1 - vA := hpos
  linarith

#print axioms CoordinationLockIn.coordination_not_cost

/-- **Stability is not quality, governance form.** Stage 1267:
on the cycle exhibit a majority beats constitution `cycleB`
in favour of `cycleA`, yet `cycleB` is unbeaten at quota
`3 / 4`; and Stage 1229's blocking minority vetoes at quota
`2 / 3` without itself being decisive. The switching
analogue is `two_equilibria`: an equilibrium can persist
while a strictly better one exists. Transported, not
re-derived. -/
theorem stable_not_better :
    VotingRulesOnMenu.Beats VotingRulesOnMenu.majorityRule
      AmendmentCycles.cyclePay AmendmentCycles.cycleShares
      AmendmentCycles.cycleA AmendmentCycles.cycleB ∧
    VotingRulesOnMenu.Unbeaten
      (VotingRulesOnMenu.supermajorityRule (3 / 4))
      AmendmentCycles.cyclePay AmendmentCycles.cycleShares
      {AmendmentCycles.cycleA, AmendmentCycles.cycleB,
        AmendmentCycles.cycleC} AmendmentCycles.cycleB ∧
    (ComputeGovernanceCoalitions.Blocking ![2, 2, 3] (2 / 3)
        {2} ∧
      ¬ VotingPower.Decisive ![2, 2, 3] (2 / 3) {2}) :=
  ⟨AmendmentCycles.stability_is_status_quo_bias.1,
    AmendmentCycles.stability_is_status_quo_bias.2.1,
    AmendmentCycles.stability_is_status_quo_bias.2.2.2.2⟩

#print axioms CoordinationLockIn.stable_not_better

/-- **Non-vacuity witness.** Three agents, incumbent value
`10`, alternative value `vB m = 8 + 2 * m`, exit cost `1`.
A lone switcher nets `8 + 2 - 1 = 9 < 10` and stays; all
switching nets `8 + 6 - 1 = 13 > 10`. Both profiles are
equilibria, verified agent by agent; all-leave pays every
agent `13` against `10`; no individual deviation reaches
it; a coalition of two already gains (`8 + 4 - 1 = 11 >
10`), so the escaping threshold is two, not three; and at
zero cost the same values still lock in by coordination
alone (`vB 1 = 10 ≤ 10 < 14 = vB 3`). Every hypothesis of
the headline theorems holds with numbers. -/
theorem coordination_witness :
    Equilibrium (I := Fin 3) 10 1 (fun m => 8 + 2 * (m : ℝ))
        (fun _ => false) ∧
    Equilibrium (I := Fin 3) 10 1 (fun m => 8 + 2 * (m : ℝ))
        (fun _ => true) ∧
    (∀ i : Fin 3, payoff 10 1 (fun m => 8 + 2 * (m : ℝ))
        (fun _ => false) i = 10) ∧
    (∀ i : Fin 3, payoff 10 1 (fun m => 8 + 2 * (m : ℝ))
        (fun _ => true) i = 13) ∧
    (∀ i : Fin 3, payoff 10 1 (fun m => 8 + 2 * (m : ℝ))
        (Function.update (fun _ => false) i true) i = 9) ∧
    (10 : ℝ) < 8 + 2 * 2 - 1 ∧
    Equilibrium (I := Fin 3) 10 0 (fun m => 8 + 2 * (m : ℝ))
        (fun _ => false) ∧
    Equilibrium (I := Fin 3) 10 0 (fun m => 8 + 2 * (m : ℝ))
        (fun _ => true) := by
  have hcard : Fintype.card (Fin 3) = 3 := by simp
  refine ⟨?_, ?_, fun i => ?_, fun i => ?_, fun i => ?_,
    by norm_num, ?_, ?_⟩
  · exact (two_equilibria (I := Fin 3) 10 1
      (fun m => 8 + 2 * (m : ℝ)) (by norm_num)
      (by norm_num) (by rw [hcard]; norm_num)).1
  · exact (two_equilibria (I := Fin 3) 10 1
      (fun m => 8 + 2 * (m : ℝ)) (by norm_num)
      (by norm_num) (by rw [hcard]; norm_num)).2.1
  · unfold payoff
    simp
  · unfold payoff
    rw [switchCount_all_leave, hcard]
    norm_num
  · unfold payoff
    rw [switchCount_lone_deviation]
    simp only [Function.update_self, if_true]
    norm_num
  · exact (coordination_not_cost (I := Fin 3) 10
      (fun m => 8 + 2 * (m : ℝ)) (by norm_num)
      (by rw [hcard]; norm_num)).1
  · exact (coordination_not_cost (I := Fin 3) 10
      (fun m => 8 + 2 * (m : ℝ)) (by norm_num)
      (by rw [hcard]; norm_num)).2.1

#print axioms CoordinationLockIn.coordination_witness

end CoordinationLockIn
