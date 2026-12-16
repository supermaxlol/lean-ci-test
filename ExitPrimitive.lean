/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import ConstitutionMenu
import ComputeOperatorEntryExit
import VoluntaryComputeRiskPool

/-!
# Exit primitive (Stage 1303)

Lock-in needs an object before it needs a theorem. The base has
arrangement values (Stage 1264: menu items with selection-dependent
equilibrium values), a participation predicate (Stage 1198: stay
iff inside is at least outside), and a hysteresis band for
operators (Stage 1157: salvage below entry cost leaves a rent
range where the inactive will not enter and the active will not
exit). It has no exit cost, no switching gain, and no statement
that an agent stays in a worse arrangement because leaving costs
more than the gain. This stage supplies that primitive and its
band characterisation; individual optimality (1304), coordination
(1305), liquidity (1306) and governance (1307) build on it.

An agent at incumbent arrangement `A` with value `vA i`, facing
alternative `B` with value `vB i` and per-agent exit cost
`exitCost i ≥ 0` (transfer tax, lost credit history, switching
cost — a supplied primitive here; endogenous sources are a 1307
leg), stays iff `vA i ≥ vB i - exitCost i`. The gain from
switching gross of cost is `g i = vB i - vA i`, and staying is
exactly `g i ≤ exitCost i` (`stays_iff_gain_le`). The lock-in
band is the gains in `(0, exitCost i]`: `B` is better gross, the
agent stays anyway (`lockedIn_iff`). The band is nonempty iff
the exit cost is positive, and at zero cost it collapses to free
switching decided by the sign of the gain (`costless_limit`).
With roles swapped the same band makes both incumbents stable:
history selects the arrangement (`hysteresis_both_stay`), the
agent form of Stage 1157's operator band, transported explicitly
in `band_of_operator_hysteresis`.

Two NEGATIVEs guard the primitive. `value_not_choice`: the value
ranking alone does not determine the arrangement — the same
values `10` against `11` stay at exit cost `2` and leave at exit
cost `1/2`, so any claim of the form "the better arrangement is
chosen" needs the cost named; Stage 1264 `menu_value_not_unique`
already makes the values themselves selection-dependent, and the
cost is a second, independent reason value is not choice.
`exit_cost_not_transfer`: a destroyed switching cost and a
transferred tax of the same size leave the switching agent
equally well off but differ in total and in who gains from
lock-in; conflating them misstates incidence, which 1304's
welfare leg depends on.

**Results.** `gain`, `Stays`, `Leaves`, `LockedIn` definitions;
`stays_iff_gain_le`, `leaves_iff_gain_gt`, `lockedIn_iff`,
`band_nonempty_iff`, `hysteresis_both_stay`, `costless_limit`,
`stays_participates_form` (Stage 1198 form),
`menu_values_stay_iff` (Stage 1264 values),
`band_of_operator_hysteresis` (Stage 1157 transport);
NEGATIVE `value_not_choice`, NEGATIVE `exit_cost_not_transfer`;
`exit_primitive_witness` with band endpoints computed.

**Built on.** Stage 1264 (`ConstitutionMenu.equilibriumValue`,
`menu_value_not_unique`), Stage 1157
(`ComputeOperatorEntryExit.hysteresis_band`), Stage 1198
(`VoluntaryComputeRiskPool.Participates`).

**Status: PARTIAL.** Definitions and band characterisation are
proved as stated; the exit cost and the arrangement values are
supplied primitives, not derived. Draft, not yet compiled; CI is
the first compiler. Manifest, lakefile and axiom-log entries
follow CI confirmation.

**Not claimed.** That staying is optimal in any dynamic sense
(1304), that a population coordinates or fails to (1305), that
agents can afford the cost (1306), that governance protects the
incumbent (1307), or that any particular exit cost is the right
one. Entry and exit of types remains open, as Stage 1260 states.
-/

namespace ExitPrimitive

variable {I : Type*}

/-- Gross gain from switching from incumbent `A` to alternative
`B`, before exit cost. -/
def gain (vA vB : I → ℝ) (i : I) : ℝ :=
  vB i - vA i

#print axioms ExitPrimitive.gain

/-- The agent stays at the incumbent iff its value covers the
alternative's value net of exit cost. Stage 1198 participation
form: inside at least outside, where outside is net of the cost
of reaching it. -/
def Stays (vA vB exitCost : I → ℝ) (i : I) : Prop :=
  vB i - exitCost i ≤ vA i

#print axioms ExitPrimitive.Stays

/-- The agent leaves iff the alternative net of exit cost is
strictly better. Ties stay: the status quo wins equality, as in
the amendment successor of Stage 1253. -/
def Leaves (vA vB exitCost : I → ℝ) (i : I) : Prop :=
  vA i < vB i - exitCost i

#print axioms ExitPrimitive.Leaves

/-- Locked in: the alternative is better gross of cost, and the
agent stays anyway. -/
def LockedIn (vA vB exitCost : I → ℝ) (i : I) : Prop :=
  0 < gain vA vB i ∧ Stays vA vB exitCost i

#print axioms ExitPrimitive.LockedIn

/-- **Band characterisation.** Staying is exactly gain at most
exit cost. No sign assumption on values; nonnegativity of the
cost is not needed for the equivalence, only for the band to
contain positive gains. -/
theorem stays_iff_gain_le (vA vB exitCost : I → ℝ) (i : I) :
    Stays vA vB exitCost i ↔ gain vA vB i ≤ exitCost i := by
  unfold Stays gain
  constructor <;> intro h <;> linarith

#print axioms ExitPrimitive.stays_iff_gain_le

/-- **Leaving characterisation.** Leaving is exactly gain
strictly above exit cost, and is the negation of staying: the
tie `gain = exitCost` stays. -/
theorem leaves_iff_gain_gt (vA vB exitCost : I → ℝ) (i : I) :
    (Leaves vA vB exitCost i ↔ exitCost i < gain vA vB i) ∧
      (Leaves vA vB exitCost i ↔ ¬ Stays vA vB exitCost i) := by
  constructor
  · unfold Leaves gain
    constructor <;> intro h <;> linarith
  · unfold Leaves Stays
    exact lt_iff_not_ge

#print axioms ExitPrimitive.leaves_iff_gain_gt

/-- **Lock-in band.** Locked in iff the gain lies in
`(0, exitCost i]`: better gross, not better net. The right
endpoint is included — gain exactly equal to the cost stays. -/
theorem lockedIn_iff (vA vB exitCost : I → ℝ) (i : I) :
    LockedIn vA vB exitCost i ↔
      0 < gain vA vB i ∧ gain vA vB i ≤ exitCost i := by
  unfold LockedIn
  rw [stays_iff_gain_le]

#print axioms ExitPrimitive.lockedIn_iff

/-- **Band nonempty iff cost positive.** Some values lock the
agent in exactly when the exit cost is positive: at positive
cost, gain half the cost is in the band; at nonpositive cost no
positive gain is at most the cost. -/
theorem band_nonempty_iff (exitCost : I → ℝ) (i : I) :
    (∃ vA vB : I → ℝ, LockedIn vA vB exitCost i) ↔
      0 < exitCost i := by
  constructor
  · rintro ⟨vA, vB, h⟩
    rw [lockedIn_iff] at h
    linarith [h.1, h.2]
  · intro h
    refine ⟨fun _ => 0, fun _ => exitCost i / 2, ?_⟩
    rw [lockedIn_iff]
    unfold gain
    show 0 < exitCost i / 2 - 0 ∧ exitCost i / 2 - 0 ≤ exitCost i
    constructor <;> linarith

#print axioms ExitPrimitive.band_nonempty_iff

/-- **Hysteresis: both incumbents stable.** With the same exit
cost in either direction, staying at `A` against `B` and staying
at `B` against `A` hold together iff the gain lies in
`[-exitCost i, exitCost i]`. Inside the band the arrangement is
selected by history, not by the value ranking: whichever is
incumbent persists. Agent form of Stage 1157's operator band. -/
theorem hysteresis_both_stay (vA vB exitCost : I → ℝ) (i : I) :
    (Stays vA vB exitCost i ∧ Stays vB vA exitCost i) ↔
      -exitCost i ≤ gain vA vB i ∧ gain vA vB i ≤ exitCost i := by
  rw [stays_iff_gain_le, stays_iff_gain_le]
  unfold gain
  constructor
  · rintro ⟨h1, h2⟩
    constructor <;> linarith
  · rintro ⟨h1, h2⟩
    constructor <;> linarith

#print axioms ExitPrimitive.hysteresis_both_stay

/-- **Costless limit.** At zero exit cost the band collapses:
staying is gain at most zero, leaving is positive gain, and
nobody is locked in. Free switching is recovered, decided by
the sign of the gain alone. -/
theorem costless_limit (vA vB : I → ℝ) (i : I) :
    (Stays vA vB (fun _ => 0) i ↔ gain vA vB i ≤ 0) ∧
    (Leaves vA vB (fun _ => 0) i ↔ 0 < gain vA vB i) ∧
    ¬ LockedIn vA vB (fun _ => 0) i := by
  refine ⟨?_, ?_, ?_⟩
  · rw [stays_iff_gain_le]
  · rw [(leaves_iff_gain_gt vA vB (fun _ => 0) i).1]
  · rw [lockedIn_iff]
    rintro ⟨h1, h2⟩
    change gain vA vB i ≤ 0 at h2
    linarith

#print axioms ExitPrimitive.costless_limit

/-- **Participation form.** Staying is Stage 1198 voluntary
participation with the outside option taken net of exit cost:
one state, unit weight, identity utility, outside value
`vB i - exitCost i`, inside value `vA i`. The predicate shape is
inherited, not reinvented. -/
theorem stays_participates_form (vA vB exitCost : I → ℝ) (i : I) :
    Stays vA vB exitCost i ↔
      VoluntaryComputeRiskPool.Participates id (fun _ : Unit => 1)
        (fun _ : Unit => vB i - exitCost i) 0
        (fun _ : Unit => vA i - (vB i - exitCost i)) := by
  unfold Stays VoluntaryComputeRiskPool.Participates
  simp

#print axioms ExitPrimitive.stays_participates_form

/-- **Menu values.** At Stage 1264 fixed-rule equilibria of two
menu constitutions, staying is gain in equilibrium value at most
exit cost. The values are selection-dependent (Stage 1264
`menu_value_not_unique`); the selection is named data here, and
the cost is a further named input, not absorbed into the value. -/
theorem menu_values_stay_iff.{uP}
    {K J : Type*} {P : Type uP} [Fintype I] [DecidableEq I] [Fintype K]
    [Fintype J] [DecidableEq J] [Nonempty I] [Nonempty J]
    (menu : GovernanceFeedbackAndAmendment.GovernanceMenu I)
    (β : ℝ) (T : ℕ)
    (cA cB : ComputeConstitutionalAmendments.Constitution)
    {par : DynamicComputeEquilibriumState.ComputeEquilibriumParams I K J}
    {b : InvariantDomainAndTruncation.DomainBounds}
    {r : ComputeParticipationAccessGovernance.AccessRegime I}
    (eqA : ConstitutionMenu.FixedRuleEquilibrium (P := P)
      par b menu cA r)
    (eqB : ConstitutionMenu.FixedRuleEquilibrium (P := P)
      par b menu cB r)
    (exitCost : I → ℝ) (i : I) :
    Stays (fun i => ConstitutionMenu.equilibriumValue menu β T cA eqA i)
        (fun i => ConstitutionMenu.equilibriumValue menu β T cB eqB i)
        exitCost i ↔
      gain (fun i => ConstitutionMenu.equilibriumValue menu β T cA eqA i)
          (fun i => ConstitutionMenu.equilibriumValue menu β T cB eqB i) i
        ≤ exitCost i :=
  stays_iff_gain_le _ _ _ i

#print axioms ExitPrimitive.menu_values_stay_iff

/-- **Operator band transport.** Stage 1157: salvage below entry
cost gives a rent strictly between amortised salvage and
amortised entry cost. Read as an exit problem — incumbent value
amortised salvage, alternative value that rent, exit cost the
amortised wedge — the operator is locked in: the alternative is
better gross by less than the wedge. The lock-in shape is the
hysteresis shape; this stage names it for agents. -/
theorem band_of_operator_hysteresis
    {J : Type*} [Fintype J] [DecidableEq J]
    {F S : J → ℝ} {T : ℕ} {j : J}
    (hSF : S j < F j) (hT : 0 < T) :
    ∃ r : ℝ, LockedIn (fun _ : J => S j / T) (fun _ : J => r)
      (fun _ : J => (F j - S j) / T) j := by
  obtain ⟨r, hr1, hr2, -, -⟩ :=
    ComputeOperatorEntryExit.hysteresis_band (F := F) (S := S)
      (T := T) (j := j) hSF hT
  refine ⟨r, ?_⟩
  rw [lockedIn_iff]
  unfold gain
  have hT' : (0 : ℝ) < T := by exact_mod_cast hT
  constructor
  · show 0 < r - S j / T
    linarith
  · show r - S j / T ≤ (F j - S j) / T
    have h : (F j - S j) / T = F j / T - S j / T := by
      rw [sub_div]
    rw [h]
    linarith

#print axioms ExitPrimitive.band_of_operator_hysteresis

/-- **NEGATIVE: value is not choice.** The same values, `10`
incumbent against `11` alternative, stay at exit cost `2` and
leave at exit cost `1/2`. The value ranking alone does not
determine the arrangement; the exit cost must be named. Stage
1264 `menu_value_not_unique` makes the values themselves
selection-dependent — this is a second, independent failure of
"value determines choice", present even with values fixed. -/
theorem value_not_choice :
    (∀ i : Fin 1, LockedIn (fun _ => 10) (fun _ => 11)
      (fun _ => 2) i) ∧
    (∀ i : Fin 1, Leaves (fun _ => 10) (fun _ => 11)
      (fun _ => 1 / 2) i) ∧
    (10 : ℝ) < 11 := by
  refine ⟨fun i => ?_, fun i => ?_, by norm_num⟩
  · rw [lockedIn_iff]
    unfold gain
    constructor <;> norm_num
  · unfold Leaves
    norm_num

#print axioms ExitPrimitive.value_not_choice

/-- Total value after switching when the exit cost is destroyed
(switching cost, lost history): the agent nets `vB - exitCost`,
nobody receives the cost. -/
def switchTotalDestroyed (vB exitCost : ℝ) : ℝ :=
  vB - exitCost

#print axioms ExitPrimitive.switchTotalDestroyed

/-- Total value after switching when the exit cost is transferred
(tax to the incumbent): the agent nets `vB - exitCost`, the
incumbent receives `exitCost`, total is `vB`. -/
def switchTotalTransferred (vB exitCost : ℝ) : ℝ :=
  (vB - exitCost) + exitCost

#print axioms ExitPrimitive.switchTotalTransferred

/-- **NEGATIVE: exit cost is not a transfer.** Destroyed and
transferred costs of the same size leave the switching agent
equally well off (`vB - exitCost` either way) but differ in
total by exactly the cost, and differ in who gains from
lock-in: under a transfer the incumbent collects from every
leaver and gains from raising the cost; under destruction
nobody does. Conflating the two misstates incidence. Exhibit:
`vB = 11`, cost `2`, totals `9` against `11`. -/
theorem exit_cost_not_transfer (vB exitCost : ℝ) :
    switchTotalTransferred vB exitCost
        - switchTotalDestroyed vB exitCost = exitCost ∧
    (switchTotalDestroyed vB exitCost
        = switchTotalTransferred vB exitCost ↔ exitCost = 0) ∧
    switchTotalDestroyed 11 2 = 9 ∧
    switchTotalTransferred 11 2 = 11 := by
  unfold switchTotalDestroyed switchTotalTransferred
  refine ⟨by ring, ⟨fun h => by linarith, fun h => by rw [h]; ring⟩,
    by norm_num, by norm_num⟩

#print axioms ExitPrimitive.exit_cost_not_transfer

/-- **Non-vacuity witness.** Incumbent value `10`, alternative
`11`, gain `1`. At exit cost `2` the agent is locked in; at exit
cost `1` — the band's right endpoint, gain equal to cost — the
agent still stays; at exit cost `1/2` the agent leaves; at zero
cost the agent leaves. Both directions of hysteresis hold at
cost `2`. Every hypothesis of the band theorems is discharged
with numbers, endpoints included. -/
theorem exit_primitive_witness :
    (∀ i : Fin 1, gain (fun _ => 10) (fun _ => 11) i = 1) ∧
    (∀ i : Fin 1, LockedIn (fun _ => 10) (fun _ => 11)
      (fun _ => 2) i) ∧
    (∀ i : Fin 1, Stays (fun _ => 10) (fun _ => 11)
      (fun _ => 1) i) ∧
    (∀ i : Fin 1, Leaves (fun _ => 10) (fun _ => 11)
      (fun _ => 1 / 2) i) ∧
    (∀ i : Fin 1, Leaves (fun _ => 10) (fun _ => 11)
      (fun _ => 0) i) ∧
    (∀ i : Fin 1, Stays (fun _ => 10) (fun _ => 11) (fun _ => 2) i ∧
      Stays (fun _ => 11) (fun _ => 10) (fun _ => 2) i) := by
  refine ⟨fun i => by unfold gain; norm_num, fun i => ?_,
    fun i => ?_, fun i => ?_, fun i => ?_,
    fun i => ⟨?_, ?_⟩⟩
  · unfold LockedIn Stays gain
    norm_num
  · unfold Stays
    norm_num
  · unfold Leaves
    norm_num
  · unfold Leaves
    norm_num
  · unfold Stays
    norm_num
  · unfold Stays
    norm_num

#print axioms ExitPrimitive.exit_primitive_witness

end ExitPrimitive
