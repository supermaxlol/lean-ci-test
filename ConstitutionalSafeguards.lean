/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import EndogenousAccess
import ComputeGovernanceAppeals
import SeparationOfComputePowers
import ComputeConstitutionalAmendments
import AmendmentCycles
import VotingRulesOnMenu

/-!
# Constitutional safeguards (Stage 1269)

Stage 1268 proved the closure trap: an incumbent majority can
close access and keep it closed, because excluded holders lose
exactly the vote that could reopen. This stage prices the
standard answer — an entry floor, an appeal right with standing,
and separation of powers — as constraints on the menu primitive,
and states plainly both what they do and what they do not do.

The safeguard works by removal, not emergence.
`safeguardedMenu` filters the Stage 1253 menu to constitutions
whose amendment quota reaches a supplied floor and access
regimes that keep every entry-floor holder authorised. On that
menu the Stage 1268 access path keeps the floor authorised at
every date (`safeguarded_successor_preserves_floor`), for the
unglamorous reason that a regime violating the floor is not in
the reachable set. Stage 1268's absorbing closed regime is
exactly such a regime whenever it excludes a floor holder
(`closure_not_sustainable_under_floor`), and floor holders keep
their full gated vote weight in every safeguarded regime
(`floor_weight_intact`) — floor membership without weight would
be theatre, so the weight leg is stated, not assumed.

Entrenchment is a quota condition, not a label. When the
amendment-quota floor satisfies Stage 1267's stabilising
condition — no proper sub-coalition decisive at the floor — any
coalition decisive at a safeguarded constitution's amendment
quota is the whole electorate
(`safeguard_amendment_needs_unanimity`), and the safeguarded
constitution menu has an unbeaten element at the floor rule
(`safeguards_stable_choice`, Stage 1267 transported). Below
that condition the safeguard is itself amendable by the
coalition it was meant to restrain (NEGATIVE
`safeguards_amendable`, transporting Stage 1230
`entrenchment_not_protection`): a decisive coalition lowers the
amendment quota first and closes access afterwards, and the
appeal/separation apparatus is priced, not free — bribery cost
is the exact sum of the leg costs, and Stage 1234
`appeal_theatre` stands where standing or bond gates fail.

The appeal leg joins Stage 1234 and Stage 1236 at the
successor: a floor holder with standing who can post the bond
and files in window can appeal (`CanAppeal` gates explicit,
none assumed), residual decision error is antitone in rounds
with the Stage 1219 geometric form, and under separation no
single actor holds evidence, payment, audit and appeal together
and no holder amends entrenched alone
(`appeal_overturns_exclusion`). What is *not* proved is that
any real arbiter overturns anything: the landed content is
error decay plus capture bounds, and the theorem says so.

**Results.**

* `Safeguards`, `Safeguarded`, `safeguardedMenu`: entry floor,
  appeal threshold, amendment-quota floor and a separated
  powers assignment, each field on its own line; the menu
  filtered to safeguard-respecting constitutions and regimes,
  agenda and payoff channels unchanged (agenda power remains
  supplied and named).
* `safeguardedMenu_mem`: membership in the safeguarded menu is
  exactly membership plus the safeguard inequality/inclusion.
* `safeguarded_successor_preserves_floor`: every date of the
  Stage 1268 access path on the safeguarded menu, started in
  the menu, stays in the menu and keeps
  `entryFloor ⊆ auth`.
* `closure_not_sustainable_under_floor`: a regime closed to an
  incumbent set that excludes a floor holder is not in the
  safeguarded menu — Stage 1268's absorbing closure cannot be
  reached there.
* `floor_weight_intact`: in every safeguarded regime a floor
  holder's auth-gated weight is their full share, and singleton
  decisiveness at shares transports to gated weights.
* `safeguard_amendment_needs_unanimity`: at a stabilising
  amendment-quota floor (Stage 1267 condition), amendment of a
  safeguarded constitution needs the whole electorate.
* `safeguards_stable_choice`: the safeguarded constitution
  menu, when nonempty, has an unbeaten element at the floor
  supermajority rule (Stage 1267 `supermajority_stable_choice`).
* `appeal_overturns_exclusion`: standing, bond and window gates
  for a floor holder, geometric residual-error form and
  antitonicity in rounds (Stage 1234
  `appeal_error_governance`), appeal holder separated from
  evidence/payment/audit, no single-actor capture and no
  unilateral entrenched amendment (Stage 1236
  `separated_assignment_consequences_and_gate_legs`).
* NEGATIVE `safeguards_amendable`. Any decisive coalition
  amends the quota itself. It can lower it to any value. The
  version increments validly. Capture costs at least each leg
  cost. The sum is exact. Safeguards are not self-entrenching.
* `safeguards_amendable_witness`. The NEGATIVE is instantiated.
  It uses the witness safeguarded menu. The whole electorate
  lowers the quota below the floor. The amended constitution
  leaves the safeguarded menu.
* `safeguards_regressions`: Stage 1234 `appeal_theatre` and
  Stage 1267 quota-one paralysis transported — a threshold or
  bond that excludes the small holder, and a quota that decides
  nothing, are the two degenerate ends of safeguard design.
* `constitutional_safeguards_witness`: non-vacuity instance
  computed in full (below).

**Built on.** Stage 1268 `accessSuccessor`, `accessPath`,
`ClosedRegime`, `gatedWeights`, `access_closure_absorbing`
(boundary); Stage 1253 `GovernanceMenu`; Stage 1233
`AccessRegime`; Stage 1234 `Standing`, `CanAppeal`,
`appeal_error_governance`, `appeal_theatre`; Stage 1236
`Powers`, `Separated`, `briberyCost`,
`separated_assignment_consequences_and_gate_legs`; Stage 1230 `Constitution`,
`Amendment`, `Amends`, `applyAmendment`,
`entrenchment_not_protection`; Stage 1267
`supermajority_stable_choice`, `quota_one_paralysis` and its
stabilising quota condition; Stage 1265 `supermajorityRule`,
`Unbeaten`, `Beats`; Stage 1081 `VotingPower.Decisive`,
`weight`, `decisive_mono`.

**Status: PARTIAL.** Safeguards, menu, agenda, shares, regime
values and discount are supplied; floor preservation, closure
exclusion, the unanimity condition and the appeal/separation
join are derived. The safeguard is a constraint on the menu
primitive, not an emergent outcome, and menu nonemptiness is a
hypothesis where used, witnessed below. No claim that a floor
is legitimate, that an arbiter is honest, or that separation
survives bribery above the stated cost sum.

**Not claimed.** That safeguards are self-entrenching below the
stabilising quota (the NEGATIVE proves the opposite), that
appeal rights overturn decisions in any real system, or
anything about a real economy.

**Non-vacuity witness.** `Fin 4` equal shares `1 / 4` (a fourth
holder is needed so the evidence set is nonempty while payment,
audit and appeal are pairwise distinct and outside it — on
`Fin 3` separation forces empty evidence, which would witness
the letter and not the intent). Entry floor `{2}`, appeal
threshold `1 / 4` met exactly at share `1 / 4`, amendment-quota
floor `3 / 4` satisfying Stage 1267's stabilising condition
(every three-holder coalition weighs exactly `3 / 4`, and strict
decisiveness fails), separated powers evidence `{3}`, payment
`0`, audit `1`, appeal `2`. The safeguarded menu is nonempty,
the closed regime `{0, 1}` is filtered out, the agenda proposes
closure and the successor keeps the open regime, and the floor
is authorised at every date of the path.
-/

namespace ConstitutionalSafeguards

open Finset
open scoped Classical

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- Constitutional safeguards as supplied primitives: the holders
who must stay authorised, the Stage 1234 standing threshold for
appeal, the floor under a constitution's amendment quota, and a
Stage 1236 separated powers assignment. Each field on its own
line with its own type; separation is carried as a field proof,
not re-derived. -/
structure Safeguards (I : Type*) [Fintype I] [DecidableEq I] where
  entryFloor : Finset I
  appealThreshold : ℝ
  amendFloor : ℝ
  powers : SeparationOfComputePowers.Powers I
  separated : SeparationOfComputePowers.Separated powers

#print axioms ConstitutionalSafeguards.Safeguards

/-- A constitution/regime pair respects the safeguards at shares
`x`: every floor holder stays authorised, every floor holder has
appeal standing at the threshold, and the amendment quota
reaches the floor. Shares are an interface here; the share path
is generated upstream (Milestone 2 / Stage 1270). -/
def Safeguarded (sg : Safeguards I) (x : I → ℝ)
    (c : ComputeConstitutionalAmendments.Constitution)
    (r : ComputeParticipationAccessGovernance.AccessRegime I) :
    Prop :=
  sg.entryFloor ⊆ r.auth ∧
    (∀ i ∈ sg.entryFloor,
      ComputeGovernanceAppeals.Standing x sg.appealThreshold i) ∧
    sg.amendFloor ≤ c.amendQuota

#print axioms ConstitutionalSafeguards.Safeguarded

/-- The safeguarded menu: constitutions filtered to amendment
quota at or above the floor, access regimes filtered to those
keeping the entry floor authorised. Agenda and payoff channels
are unchanged — agenda power is supplied, and restricting the
menu does not dissolve it. -/
noncomputable def safeguardedMenu
    (menu : GovernanceFeedbackAndAmendment.GovernanceMenu I)
    (sg : Safeguards I) :
    GovernanceFeedbackAndAmendment.GovernanceMenu I where
  constitutions := menu.constitutions.filter
    (fun c => sg.amendFloor ≤ c.amendQuota)
  accessRegimes := menu.accessRegimes.filter
    (fun r => sg.entryFloor ⊆ r.auth)
  agenda := menu.agenda
  agendaAccess := menu.agendaAccess
  distribution := menu.distribution
  auditIncidence := menu.auditIncidence
  accessValue := menu.accessValue

#print axioms ConstitutionalSafeguards.safeguardedMenu

/-- **Membership in the safeguarded menu, exactly.** A
constitution is in exactly when it was in and its amendment
quota reaches the floor; a regime is in exactly when it was in
and it keeps the entry floor authorised. -/
theorem safeguardedMenu_mem
    (menu : GovernanceFeedbackAndAmendment.GovernanceMenu I)
    (sg : Safeguards I)
    (c : ComputeConstitutionalAmendments.Constitution)
    (r : ComputeParticipationAccessGovernance.AccessRegime I) :
    (c ∈ (safeguardedMenu menu sg).constitutions ↔
      c ∈ menu.constitutions ∧ sg.amendFloor ≤ c.amendQuota) ∧
    (r ∈ (safeguardedMenu menu sg).accessRegimes ↔
      r ∈ menu.accessRegimes ∧ sg.entryFloor ⊆ r.auth) := by
  constructor <;> simp [safeguardedMenu]

#print axioms ConstitutionalSafeguards.safeguardedMenu_mem

/-- **The safeguarded successor preserves the floor.** Started
in the safeguarded menu, the Stage 1268 access path stays in
the safeguarded menu at every date and keeps every entry-floor
holder authorised. The mechanism is stated plainly: regimes
violating the floor were removed from the reachable set, so
neither adoption nor status quo can land on one. This is a
constraint on the menu primitive, not an emergent outcome. -/
theorem safeguarded_successor_preserves_floor
    (menu : GovernanceFeedbackAndAmendment.GovernanceMenu I)
    (sg : Safeguards I)
    (regimeValue :
      ComputeParticipationAccessGovernance.AccessRegime I → I → ℝ)
    (x : I → ℝ) (β : ℝ) (k : ℕ)
    (r : ComputeParticipationAccessGovernance.AccessRegime I)
    (hr : r ∈ (safeguardedMenu menu sg).accessRegimes) :
    ∀ t : ℕ,
      EndogenousAccess.accessPath (safeguardedMenu menu sg)
          regimeValue x β k r t
        ∈ (safeguardedMenu menu sg).accessRegimes ∧
      sg.entryFloor ⊆
        (EndogenousAccess.accessPath (safeguardedMenu menu sg)
          regimeValue x β k r t).auth := by
  have hmem : ∀ t : ℕ,
      EndogenousAccess.accessPath (safeguardedMenu menu sg)
          regimeValue x β k r t
        ∈ (safeguardedMenu menu sg).accessRegimes := by
    intro t
    induction t with
    | zero =>
      rw [EndogenousAccess.accessPath_zero]
      exact hr
    | succ t ih =>
      rw [EndogenousAccess.accessPath_succ]
      unfold EndogenousAccess.accessSuccessor
      split_ifs with h
      · exact h.1
      · exact ih
  intro t
  exact ⟨hmem t,
    ((safeguardedMenu_mem menu sg
      (⟨0, 0, 0, 0, 0, 0, 0, 0⟩ :
        ComputeConstitutionalAmendments.Constitution)
      (EndogenousAccess.accessPath (safeguardedMenu menu sg)
        regimeValue x β k r t)).2.mp (hmem t)).2⟩

#print axioms ConstitutionalSafeguards.safeguarded_successor_preserves_floor

/-- **Closure is not sustainable under the floor.** A regime
closed to an incumbent set `S` (Stage 1268 `ClosedRegime`) that
excludes even one entry-floor holder is not in the safeguarded
menu, so Stage 1268's absorbing closure cannot be reached, or
kept, there. The floor must name the holders it protects;
holders outside it get no protection from this theorem. -/
theorem closure_not_sustainable_under_floor
    (menu : GovernanceFeedbackAndAmendment.GovernanceMenu I)
    (sg : Safeguards I)
    (r : ComputeParticipationAccessGovernance.AccessRegime I)
    (S : Finset I) (i : I)
    (hclosed : EndogenousAccess.ClosedRegime r S)
    (hi : i ∈ sg.entryFloor)
    (hiS : i ∉ S) :
    r ∉ (safeguardedMenu menu sg).accessRegimes := by
  intro hmem
  have hfloor : sg.entryFloor ⊆ r.auth :=
    ((safeguardedMenu_mem menu sg
      (⟨0, 0, 0, 0, 0, 0, 0, 0⟩ :
        ComputeConstitutionalAmendments.Constitution) r).2.mp
      hmem).2
  exact hiS (hclosed.1 (hfloor hi))

#print axioms ConstitutionalSafeguards.closure_not_sustainable_under_floor

/-- **Floor holders keep their weight.** In every safeguarded
regime a floor holder's auth-gated weight (Stage 1268
`gatedWeights`) is their full share — the floor is not theatre
at the weight margin — and, at non-negative shares and quota,
singleton decisiveness at shares transports to gated weights.
Whether that weight is decisive is a separate, stated
condition; this theorem does not manufacture it. -/
theorem floor_weight_intact
    (menu : GovernanceFeedbackAndAmendment.GovernanceMenu I)
    (sg : Safeguards I) (x : I → ℝ)
    (hx : ∀ i, 0 ≤ x i)
    (r : ComputeParticipationAccessGovernance.AccessRegime I)
    (hr : r ∈ (safeguardedMenu menu sg).accessRegimes)
    (hq : 0 ≤ r.quota)
    (i : I) (hi : i ∈ sg.entryFloor) :
    EndogenousAccess.gatedWeights r x i = x i ∧
    (VotingPower.Decisive x r.quota {i} →
      VotingPower.Decisive (EndogenousAccess.gatedWeights r x)
        r.quota {i}) := by
  have hfloor : sg.entryFloor ⊆ r.auth :=
    ((safeguardedMenu_mem menu sg
      (⟨0, 0, 0, 0, 0, 0, 0, 0⟩ :
        ComputeConstitutionalAmendments.Constitution) r).2.mp
      hr).2
  have hweight : EndogenousAccess.gatedWeights r x i = x i := by
    unfold EndogenousAccess.gatedWeights
    rw [ite_eq_left (hfloor hi)]
  refine ⟨hweight, fun hdec => ?_⟩
  have htot : VotingPower.weight
        (EndogenousAccess.gatedWeights r x) Finset.univ
      ≤ VotingPower.weight x Finset.univ := by
    unfold VotingPower.weight
    apply Finset.sum_le_sum
    intro j _
    unfold EndogenousAccess.gatedWeights
    split
    · exact le_refl _
    · exact hx j
  unfold VotingPower.Decisive at hdec ⊢
  unfold VotingPower.weight at hdec ⊢
  rw [Finset.sum_singleton, hweight]
  rw [Finset.sum_singleton] at hdec
  exact lt_of_le_of_lt
    (mul_le_mul_of_nonneg_left htot hq) hdec

#print axioms ConstitutionalSafeguards.floor_weight_intact

/-- **Entrenchment at a stabilising floor needs unanimity.**
When the amendment-quota floor satisfies Stage 1267's
stabilising condition — no coalition missing one holder is
decisive at the floor — any coalition decisive at a safeguarded
constitution's amendment quota (at or above the floor) is the
whole electorate. This is the exact quota content of
entrenchment; the label alone proves nothing, as the NEGATIVE
below shows. -/
theorem safeguard_amendment_needs_unanimity
    (sg : Safeguards I) (x : I → ℝ)
    (hx : ∀ i, 0 ≤ x i)
    (hstab : ∀ i : I,
      ¬ VotingPower.Decisive x sg.amendFloor (Finset.univ \ {i}))
    (c : ComputeConstitutionalAmendments.Constitution)
    (hc : sg.amendFloor ≤ c.amendQuota)
    (S : Finset I)
    (hdec : VotingPower.Decisive x c.amendQuota S) :
    S = Finset.univ := by
  have htot : 0 ≤ VotingPower.weight x Finset.univ := by
    unfold VotingPower.weight
    exact Finset.sum_nonneg (fun i _ => hx i)
  have hdecfloor : VotingPower.Decisive x sg.amendFloor S :=
    lt_of_le_of_lt (mul_le_mul_of_nonneg_right hc htot) hdec
  by_contra hne
  obtain ⟨i, -, hi⟩ := Finset.exists_of_ssubset
    (Finset.ssubset_univ_iff.mpr hne)
  exact hstab i (VotingPower.decisive_mono hx
    (fun j hj => Finset.mem_sdiff.mpr
      ⟨Finset.mem_univ j, fun hji => hi (by
        rw [← Finset.mem_singleton.mp hji]; exact hj)⟩) hdecfloor)

#print axioms ConstitutionalSafeguards.safeguard_amendment_needs_unanimity

/-- **The safeguarded menu has a stable choice.** At a
stabilising amendment-quota floor, a nonempty safeguarded
constitution menu has an unbeaten element at the floor
supermajority rule — Stage 1267 `supermajority_stable_choice`
transported to the filtered menu, with nonemptiness a stated
hypothesis, witnessed below. Stability here is bought with
status-quo bias (Stage 1267 `stability_is_status_quo_bias`);
that price is part of the result, not a footnote. -/
theorem safeguards_stable_choice [Nonempty I]
    (menu : GovernanceFeedbackAndAmendment.GovernanceMenu I)
    (sg : Safeguards I)
    (pay : ComputeConstitutionalAmendments.Constitution → I → ℝ)
    (x : I → ℝ) (hx : ∀ i, 0 ≤ x i)
    (hstab : ∀ i : I,
      ¬ VotingPower.Decisive x sg.amendFloor (Finset.univ \ {i}))
    (hnonempty :
      (safeguardedMenu menu sg).constitutions.Nonempty) :
    ∃ c ∈ (safeguardedMenu menu sg).constitutions,
      VotingRulesOnMenu.Unbeaten
        (VotingRulesOnMenu.supermajorityRule sg.amendFloor)
        pay x (safeguardedMenu menu sg).constitutions c :=
  AmendmentCycles.supermajority_stable_choice (I := I) pay x hx
    sg.amendFloor hstab (safeguardedMenu menu sg).constitutions
    hnonempty

#print axioms ConstitutionalSafeguards.safeguards_stable_choice

/-- **Appeal and separation at the successor.** A floor holder
who is the appellant, has standing at the safeguard threshold,
can post the bond from liquid wealth and files inside the
window meets every Stage 1234 `CanAppeal` gate — none assumed
away. Residual decision error has the Stage 1219 geometric
form and is antitone in rounds. Under the separated powers
assignment the appeal holder sits outside evidence and differs
from payment and audit, no single actor holds evidence,
payment, audit and appeal together, and no holder amends
entrenched alone at a quota where no singleton is decisive.
What this does not prove is that an arbiter overturns the
exclusion: the landed content is error decay plus capture
bounds, and the name of the theorem is the design's, with this
scope stated. -/
theorem appeal_overturns_exclusion
    (sg : Safeguards I) (x : I → ℝ)
    (i : I) (_hi : i ∈ sg.entryFloor)
    (a : ComputeGovernanceAppeals.GovernanceAppeal I)
    (happellant : a.appellant = i)
    (liquid : I → ℝ) (filed : ℕ)
    (hcan : ComputeGovernanceAppeals.CanAppeal a x
      sg.appealThreshold liquid filed)
    (p : DynamicComputeRecognitionAppeals.AppealProcess)
    (v : ℝ) (hv : 0 ≤ v)
    (h1 : 0 ≤ p.e₁) (h0 : 0 ≤ p.e₂) (h2 : p.e₂ ≤ 1)
    (hdelay : Filter.Tendsto p.delayCost Filter.atTop
      Filter.atTop)
    (c : ComputeConstitutionalAmendments.Constitution)
    (am : ComputeConstitutionalAmendments.Amendment)
    (hent : am.entrenched = true)
    (hnodict : ∀ y : I,
      ¬ VotingPower.Decisive x c.amendQuota {y}) :
    ComputeGovernanceAppeals.Standing x sg.appealThreshold i ∧
    a.bond ≤ liquid i ∧
    filed ≤ a.window ∧
    (∀ r : ℕ,
      DynamicComputeRecognitionAppeals.residualError p r
        = (fun y => y * p.e₂)^[r] p.e₁) ∧
    Antitone (DynamicComputeRecognitionAppeals.residualError p) ∧
    sg.powers.appeal ∉ sg.powers.evidence ∧
    sg.powers.appeal ≠ sg.powers.payment ∧
    sg.powers.appeal ≠ sg.powers.audit ∧
    (∀ y : I, ¬ (y ∈ sg.powers.evidence ∧
      y = sg.powers.payment ∧ y = sg.powers.audit ∧
      y = sg.powers.appeal)) ∧
    (∀ y : I,
      ¬ ComputeConstitutionalAmendments.Amends x c am {y}) := by
  have hsep := sg.separated
  have hblock :=
    SeparationOfComputePowers.separated_assignment_consequences_and_gate_legs.{u_1, 0, 0}
      (A := I) sg.powers hsep x c am hent hnodict
  have herr := ComputeGovernanceAppeals.appeal_error_governance
    a p v hv h1 h0 h2 hdelay
  refine ⟨?_, ?_, hcan.2.2, herr.1, herr.2.1, hsep.2.2.1,
    fun h => hsep.2.2.2.2.1 h.symm,
    fun h => hsep.2.2.2.2.2 h.symm, hblock.1, hblock.2.2.2.1⟩
  · have hstand := hcan.1
    rw [happellant] at hstand
    exact hstand
  · have hbond := hcan.2.1
    rw [happellant] at hbond
    exact hbond

#print axioms ConstitutionalSafeguards.appeal_overturns_exclusion

omit [DecidableEq I] in
/-- **NEGATIVE: safeguards are amendable, and priced.** Any
coalition decisive at the current amendment quota passes an
entrenched amendment lowering that quota to any value at all,
version incrementing validly (Stage 1230
`entrenchment_not_protection` transported): below the
stabilising condition, the coalition the safeguard restrains
amends the safeguard away first and closes access afterwards.
And capture of separated powers is priced exactly: the bribery
cost is the sum of the evidence, audit and appeal leg costs, so
at non-negative leg costs it is at least each leg. Safeguards
are neither free nor self-entrenching; both halves are
theorems, not caveats. -/
theorem safeguards_amendable :
    (∀ (x : I → ℝ)
        (c : ComputeConstitutionalAmendments.Constitution)
        (S : Finset I) (q' : ℝ),
      VotingPower.Decisive x c.amendQuota S →
      ComputeConstitutionalAmendments.Amends x c
          ⟨fun c' => { c' with amendQuota := q' }, 0, true⟩ S ∧
        (ComputeConstitutionalAmendments.applyAmendment c
          ⟨fun c' => { c' with amendQuota := q' }, 0,
            true⟩).amendQuota = q' ∧
        (ComputeConstitutionalAmendments.applyAmendment c
          ⟨fun c' => { c' with amendQuota := q' }, 0,
            true⟩).version = c.version + 1) ∧
    (∀ e au ap : ℝ, 0 ≤ e → 0 ≤ au → 0 ≤ ap →
      e ≤ SeparationOfComputePowers.briberyCost e au ap ∧
      au ≤ SeparationOfComputePowers.briberyCost e au ap ∧
      ap ≤ SeparationOfComputePowers.briberyCost e au ap ∧
      SeparationOfComputePowers.briberyCost e au ap
        = e + au + ap) := by
  refine ⟨fun x c S q' hdec => ⟨?_, rfl, rfl⟩,
    fun e au ap he hau hap => by
      unfold SeparationOfComputePowers.briberyCost
      exact ⟨by linarith, by linarith, by linarith, rfl⟩⟩
  exact ((ComputeConstitutionalAmendments.entrenchment_not_protection
    (ι := I)).1 x c
    ⟨fun c' => { c' with amendQuota := q' }, 0, true⟩ S rfl).mpr
    hdec

#print axioms ConstitutionalSafeguards.safeguards_amendable

/-- **Regressions: the degenerate ends of safeguard design.**
Stage 1234 `appeal_theatre` transported: at weights
`![3 / 5, 2 / 5]` and threshold `1 / 2` the small holder has no
standing and cannot appeal at any filing date, while residual
error still decays — an appeal right priced or thresholded out
of reach protects no one. Stage 1267 quota-one paralysis: at
quota one nothing beats anything at non-negative shares, so an
amendment floor at one is stability by paralysis, not
entrenchment. -/
theorem safeguards_regressions :
    (¬ ComputeGovernanceAppeals.Standing
        (![3 / 5, 2 / 5] : Fin 2 → ℝ) (1 / 2) 1 ∧
      ComputeGovernanceAppeals.Standing
        (![3 / 5, 2 / 5] : Fin 2 → ℝ) (1 / 2) 0 ∧
      (∀ filed : ℕ,
        ¬ ComputeGovernanceAppeals.CanAppeal
          (⟨1, 0, 1, 5, 3⟩ :
            ComputeGovernanceAppeals.GovernanceAppeal (Fin 2))
          (![3 / 5, 2 / 5] : Fin 2 → ℝ) (1 / 2)
          (![10, 1 / 2] : Fin 2 → ℝ) filed) ∧
      DynamicComputeRecognitionAppeals.residualError
          ⟨1, 1 / 2, 3, fun _ => 0⟩ 3 = 1 / 8 ∧
      (∀ b : ℝ, 0 < b →
        ArbiterIncentives.honest 0
          < ArbiterIncentives.wrong 0 b 0 10) ∧
      (⟨1, 0, 1, 5, 3⟩ :
        ComputeGovernanceAppeals.GovernanceAppeal
          (Fin 2)).arbiter = 0 ∧
      (⟨1, 0, 1, 5, 3⟩ :
        ComputeGovernanceAppeals.GovernanceAppeal
          (Fin 2)).window = 5) ∧
    (∀ (pay : ComputeConstitutionalAmendments.Constitution
          → I → ℝ)
        (x : I → ℝ), (∀ i, 0 ≤ x i) →
        ∀ c c' : ComputeConstitutionalAmendments.Constitution,
        ¬ VotingRulesOnMenu.Beats
          (VotingRulesOnMenu.supermajorityRule 1) pay x c' c) := by
  exact ⟨ComputeGovernanceAppeals.appeal_theatre,
    fun pay x hx c c' =>
      (AmendmentCycles.quota_one_paralysis (I := I) pay x hx
        c c').1⟩

#print axioms ConstitutionalSafeguards.safeguards_regressions

/-- Witness constitution: amendment quota `3 / 4`, at the
safeguard floor. -/
noncomputable def witnessConstitution :
    ComputeConstitutionalAmendments.Constitution where
  lo := 0
  quota := 1 / 2
  amendQuota := 3 / 4
  voteCap := 1
  auditBudget := 0
  attestK := 1
  attestWindow := 0
  version := 0

#print axioms ConstitutionalSafeguards.witnessConstitution

/-- Witness open regime: everyone authorised and subscribed. -/
noncomputable def witnessOpen :
    ComputeParticipationAccessGovernance.AccessRegime (Fin 4) where
  auth := Finset.univ
  subscribers := Finset.univ
  quota := 1 / 2
  version := 0

#print axioms ConstitutionalSafeguards.witnessOpen

/-- Witness closed regime: incumbents `{0, 1}` only, excluding
the entry-floor holder `2`. -/
noncomputable def witnessClosed :
    ComputeParticipationAccessGovernance.AccessRegime (Fin 4) where
  auth := {0, 1}
  subscribers := {0, 1}
  quota := 1 / 2
  version := 1

#print axioms ConstitutionalSafeguards.witnessClosed

/-- Witness menu: agenda always proposes closure. -/
noncomputable def witnessMenu :
    GovernanceFeedbackAndAmendment.GovernanceMenu (Fin 4) where
  constitutions := {witnessConstitution}
  accessRegimes := {witnessOpen, witnessClosed}
  agenda := id
  agendaAccess := fun _ => witnessClosed
  distribution := fun _ => 0
  auditIncidence := fun _ => 0
  accessValue := fun _ => 0

#print axioms ConstitutionalSafeguards.witnessMenu

/-- Witness safeguards: entry floor `{2}`, appeal threshold
`1 / 4` met exactly at equal shares, amendment-quota floor
`3 / 4`, separated powers with nonempty evidence `{3}` and
payment, audit, appeal held by `0`, `1`, `2`. A fourth holder
is what makes evidence nonempty under separation. -/
noncomputable def witnessSafeguards : Safeguards (Fin 4) where
  entryFloor := {2}
  appealThreshold := 1 / 4
  amendFloor := 3 / 4
  powers :=
    { evidence := {3}
      payment := 0
      audit := 1
      appeal := 2
      amendment := {0, 1, 2} }
  separated := by
    unfold SeparationOfComputePowers.Separated
    decide

#print axioms ConstitutionalSafeguards.witnessSafeguards

/-- Witness shares: equal quarters. -/
noncomputable def witnessShares : Fin 4 → ℝ := fun _ => 1 / 4

#print axioms ConstitutionalSafeguards.witnessShares

/-- Witness regime values: incumbents gain from closure, the
floor holder loses — the Stage 1268 payoff shape, now on
`Fin 4`. -/
def witnessRegimeValue :
    ComputeParticipationAccessGovernance.AccessRegime (Fin 4) →
      Fin 4 → ℝ :=
  fun r i => if r.auth = {0, 1} then (if i = 2 then 0 else 2)
    else 1

#print axioms ConstitutionalSafeguards.witnessRegimeValue

/-- **Non-vacuity witness, computed in full.** Equal shares on
the simplex; the floor holder has appeal standing at threshold
`1 / 4` exactly; powers are separated with nonempty evidence;
the constitution and open regime are safeguarded and in the
safeguarded menu (nonempty), the closed regime is filtered out;
the amendment-quota floor `3 / 4` satisfies Stage 1267's
stabilising condition, so any coalition decisive at the witness
constitution's amendment quota is the whole electorate; the
agenda proposes closure and the successor on the safeguarded
menu keeps the open regime; the entry floor is authorised at
every date of the path. Every hypothesis of the principal
theorems is discharged on this instance. -/
theorem constitutional_safeguards_witness :
    (∀ i, 0 ≤ witnessShares i) ∧
    (∑ i, witnessShares i = 1) ∧
    ComputeGovernanceAppeals.Standing witnessShares
      witnessSafeguards.appealThreshold 2 ∧
    SeparationOfComputePowers.Separated
      witnessSafeguards.powers ∧
    Safeguarded witnessSafeguards witnessShares
      witnessConstitution witnessOpen ∧
    witnessConstitution
      ∈ (safeguardedMenu witnessMenu
        witnessSafeguards).constitutions ∧
    witnessOpen
      ∈ (safeguardedMenu witnessMenu
        witnessSafeguards).accessRegimes ∧
    (safeguardedMenu witnessMenu
      witnessSafeguards).constitutions.Nonempty ∧
    witnessClosed
      ∉ (safeguardedMenu witnessMenu
        witnessSafeguards).accessRegimes ∧
    (∀ i : Fin 4, ¬ VotingPower.Decisive witnessShares
      witnessSafeguards.amendFloor (Finset.univ \ {i})) ∧
    (∀ S : Finset (Fin 4),
      VotingPower.Decisive witnessShares
        witnessConstitution.amendQuota S → S = Finset.univ) ∧
    EndogenousAccess.accessSuccessor
        (safeguardedMenu witnessMenu witnessSafeguards)
        (EndogenousAccess.accessValue
          (safeguardedMenu witnessMenu witnessSafeguards)
          witnessRegimeValue witnessShares 1 0)
        witnessShares witnessOpen = witnessOpen ∧
    (∀ t : ℕ, witnessSafeguards.entryFloor ⊆
      (EndogenousAccess.accessPath
        (safeguardedMenu witnessMenu witnessSafeguards)
        witnessRegimeValue witnessShares 1 2 witnessOpen t).auth) := by
  have hshares : ∀ i, 0 ≤ witnessShares i :=
    fun i => by norm_num [witnessShares]
  have hsum : ∑ i, witnessShares i = 1 := by
    norm_num [witnessShares, Fin.sum_univ_four]
  have hstanding : ComputeGovernanceAppeals.Standing
      witnessShares witnessSafeguards.appealThreshold 2 := by
    norm_num [ComputeGovernanceAppeals.Standing, witnessShares,
      witnessSafeguards]
  have hsg : Safeguarded witnessSafeguards witnessShares
      witnessConstitution witnessOpen := by
    refine ⟨?_, ?_, by norm_num [witnessSafeguards,
      witnessConstitution]⟩
    · intro i _
      exact Finset.mem_univ i
    · intro i hi
      have hi2 : i = 2 := by
        simpa [witnessSafeguards] using hi
      rw [hi2]
      exact hstanding
  have hc_mem : witnessConstitution
      ∈ (safeguardedMenu witnessMenu
        witnessSafeguards).constitutions := by
    rw [(safeguardedMenu_mem witnessMenu witnessSafeguards
      witnessConstitution witnessOpen).1]
    exact ⟨by simp [witnessMenu],
      by norm_num [witnessSafeguards, witnessConstitution]⟩
  have hopen_mem : witnessOpen
      ∈ (safeguardedMenu witnessMenu
        witnessSafeguards).accessRegimes := by
    rw [(safeguardedMenu_mem witnessMenu witnessSafeguards
      witnessConstitution witnessOpen).2]
    refine ⟨by simp [witnessMenu], ?_⟩
    intro i _
    exact Finset.mem_univ i
  have hclosed_out : witnessClosed
      ∉ (safeguardedMenu witnessMenu
        witnessSafeguards).accessRegimes :=
    closure_not_sustainable_under_floor witnessMenu
      witnessSafeguards witnessClosed {0, 1} 2
      ⟨le_refl _, le_refl _⟩ (by decide) (by decide)
  have hstab : ∀ i : Fin 4,
      ¬ VotingPower.Decisive witnessShares
        witnessSafeguards.amendFloor (Finset.univ \ {i}) := by
    intro i hdec
    have hweight : VotingPower.weight witnessShares
        (Finset.univ \ {i}) = 3 / 4 := by
      have h := Finset.sum_sdiff (Finset.subset_univ {i})
        (f := witnessShares)
      unfold VotingPower.weight
      rw [Finset.sum_singleton] at h
      have htot : ∑ j, witnessShares j = 1 := hsum
      have hi : witnessShares i = 1 / 4 := rfl
      linarith
    unfold VotingPower.Decisive at hdec
    rw [hweight] at hdec
    have htot : VotingPower.weight witnessShares Finset.univ
        = 1 := hsum
    rw [htot] at hdec
    norm_num [witnessSafeguards] at hdec
  have hunanimity : ∀ S : Finset (Fin 4),
      VotingPower.Decisive witnessShares
        witnessConstitution.amendQuota S → S = Finset.univ :=
    fun S hdec => safeguard_amendment_needs_unanimity
      witnessSafeguards witnessShares hshares hstab
      witnessConstitution
      (by norm_num [witnessSafeguards, witnessConstitution])
      S hdec
  have hstep : EndogenousAccess.accessSuccessor
        (safeguardedMenu witnessMenu witnessSafeguards)
        (EndogenousAccess.accessValue
          (safeguardedMenu witnessMenu witnessSafeguards)
          witnessRegimeValue witnessShares 1 0)
        witnessShares witnessOpen = witnessOpen := by
    apply (EndogenousAccess.access_successor_preference_based
      (safeguardedMenu witnessMenu witnessSafeguards)
      (EndogenousAccess.accessValue
        (safeguardedMenu witnessMenu witnessSafeguards)
        witnessRegimeValue witnessShares 1 0)
      witnessShares witnessOpen).2.1
    rintro ⟨hmem, -⟩
    exact hclosed_out hmem
  have hpath : ∀ t : ℕ, witnessSafeguards.entryFloor ⊆
      (EndogenousAccess.accessPath
        (safeguardedMenu witnessMenu witnessSafeguards)
        witnessRegimeValue witnessShares 1 2 witnessOpen t).auth :=
    fun t => (safeguarded_successor_preserves_floor witnessMenu
      witnessSafeguards witnessRegimeValue witnessShares 1 2
      witnessOpen hopen_mem t).2
  exact ⟨hshares, hsum, hstanding, witnessSafeguards.separated,
    hsg, hc_mem, hopen_mem, ⟨witnessConstitution, hc_mem⟩,
    hclosed_out, hstab, hunanimity, hstep, hpath⟩

#print axioms ConstitutionalSafeguards.constitutional_safeguards_witness

/-- **The NEGATIVE at the witness safeguarded menu.** The witness
constitution sits in the safeguarded menu. Its quota is at the
floor. The whole electorate is decisive at that quota. It amends
the quota to zero. Zero is below the safeguard floor. The amended
constitution is outside the safeguarded menu. The version rises
to one. This is the general NEGATIVE at concrete numbers. It is
not a separate mechanism. -/
theorem safeguards_amendable_witness :
    witnessConstitution
        ∈ (safeguardedMenu witnessMenu
          witnessSafeguards).constitutions ∧
    VotingPower.Decisive witnessShares
      witnessConstitution.amendQuota Finset.univ ∧
    ComputeConstitutionalAmendments.Amends witnessShares
        witnessConstitution
        ⟨fun c' => { c' with amendQuota := (0 : ℝ) }, 0, true⟩
        Finset.univ ∧
    (ComputeConstitutionalAmendments.applyAmendment
        witnessConstitution
        ⟨fun c' => { c' with amendQuota := (0 : ℝ) }, 0,
          true⟩).amendQuota = 0 ∧
    (ComputeConstitutionalAmendments.applyAmendment
        witnessConstitution
        ⟨fun c' => { c' with amendQuota := (0 : ℝ) }, 0,
          true⟩).amendQuota < witnessSafeguards.amendFloor ∧
    (ComputeConstitutionalAmendments.applyAmendment
        witnessConstitution
        ⟨fun c' => { c' with amendQuota := (0 : ℝ) }, 0,
          true⟩).version = 1 ∧
    ComputeConstitutionalAmendments.applyAmendment
        witnessConstitution
        ⟨fun c' => { c' with amendQuota := (0 : ℝ) }, 0, true⟩
      ∉ (safeguardedMenu witnessMenu
          witnessSafeguards).constitutions := by
  have hmem : witnessConstitution
        ∈ (safeguardedMenu witnessMenu
          witnessSafeguards).constitutions :=
    constitutional_safeguards_witness.2.2.2.2.2.1
  have hdec : VotingPower.Decisive witnessShares
      witnessConstitution.amendQuota Finset.univ := by
    unfold VotingPower.Decisive VotingPower.weight
    norm_num [witnessShares, witnessConstitution, Fin.sum_univ_four]
  obtain ⟨hamends, hquota, hversion⟩ :=
    safeguards_amendable.1 witnessShares witnessConstitution
      Finset.univ 0 hdec
  refine ⟨hmem, hdec, hamends, hquota, ?_, ?_, ?_⟩
  · rw [hquota]
    norm_num [witnessSafeguards]
  · rw [hversion]
    norm_num [witnessConstitution]
  · intro hcontra
    have hfloor := ((safeguardedMenu_mem witnessMenu
      witnessSafeguards
      (ComputeConstitutionalAmendments.applyAmendment
        witnessConstitution
        ⟨fun c' => { c' with amendQuota := (0 : ℝ) }, 0, true⟩)
      witnessOpen).1.mp hcontra).2
    rw [hquota] at hfloor
    norm_num [witnessSafeguards] at hfloor

#print axioms ConstitutionalSafeguards.safeguards_amendable_witness

end ConstitutionalSafeguards
