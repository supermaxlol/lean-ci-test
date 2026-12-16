/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import MarkovGovernance
import InfiniteAmendmentCycles
import AmendmentBackwardInduction

/-!
# Stage 1337: MarkovPerfectGovernanceExistence

Milestone 5 asks for Markov-perfect governance existence. The
landed base splits that into three notions not to be conflated;
this stage binds them with their exact boundaries.

(1) **Adoption-form stationary equilibrium (Stage 1287).** Finite
state space, supplied agenda, weights, quotas and payoff, and a
time-homogeneous adoption probability `p` with value `V = T p V`,
adopted for sure when a decisive coalition strictly prefers the
proposal at `V`, rejected for sure when it strictly prefers the
status quo. Existence at quotas at least one half. The mixed `p`
is an agenda/coalition randomisation device, not holder mixed
strategies and not Nash.

(2) **Cycles (Stage 1288).** The cyclic rule is a pure stationary
equilibrium at every discount in `[0, 1)`, period three, never
settles; no constant equilibrium exists. Law ≠ stability.

(3) **Finite-horizon backward induction (Stage 1266).** The
constructed path stays in-menu, is subgame-perfect in the
agenda-bound sense, and its discounted payoff sum equals the
backward-induction value. Existence by construction; agenda
dependence is retained as a NEGATIVE.

**Ballot-game Markov-perfect equilibrium is OPEN.** The base has no
individual-ballot or aggregation primitive and no mixed-Nash
machinery. This stage states the ballot layer as supplied interface
(`BallotGame`, `PureBallotMarkovPerfect`), proves pure ballot
equilibrium fails in general (matching pennies), and proves only a
conditional realisation bridge for supplied ballots. It does not
prove such ballots exist or invent an aggregation rule.

**Results.**

* `admissible_equilibrium_exists`: admissible data has a mixed
  stationary equilibrium and an invariant law (Stage 1287/1110).
* `equilibrium_value_bound` (derived): every equilibrium value is
  at most `B / (1 - β)`. `equilibrium_value_unique_of_same_adoption`:
  same adoption rule, same value (Stage 1287 uniqueness).
* `kernel_nonneg`, `kernel_row_sum`, `adoption_dichotomy`
  (derived): the equilibrium kernel is a Markov kernel, and an
  interior adoption probability occurs only where neither side
  beats.
* `pure_of_status_quo_agenda`: a status-quo agenda has the pure
  equilibrium `p = 0` (Stage 1287). Pure existence in general is
  OPEN, named; no pure-failure exhibit is known in adoption form.
* `cycle_pure_equilibrium_all_discounts`,
  `negative_no_constant_cycle_equilibrium`,
  `negative_stationary_law_not_stability`: the Stage 1288 cycle
  package, retained at every discount.
* `finite_horizon_leg`, `combined_finite_infinite_package`: Stage
  1266 leg, alone and bound with the adoption equilibrium. The legs
  are separate supplied games; identifying them is not derived.
* NEGATIVE `negative_no_pure_ballot_equilibrium`: pure ballot
  equilibrium fails in general; mixed ballots plus aggregation
  are the missing machinery.
* NEGATIVE `negative_quota_below_half_both_beat`: below quota one
  half both sides can beat at once; the headline quota hypothesis
  is essential, not technical.
* NEGATIVEs retained: `negative_beta_one_no_value`,
  `negative_equilibrium_not_unique`,
  `negative_invariant_law_not_equilibrium`,
  `negative_agenda_dependence`.
* `markov_perfect_governance_witness` (non-vacuity): cycle data at
  discount one half, admissible with explicit numbers, pure cyclic
  equilibrium with value `18 / 7`, ballot NEGATIVE on its game.

**Built on.** Stage 1287 `MarkovGovernance` (`BeatsG`,
`StatusQuoBeats`, `kernelOf`, `valueOp`,
`MixedStationaryVotingEquilibrium`,
`mixed_stationary_equilibrium_exists`,
`stationary_value_exists_unique`, `invariant_law_of_equilibrium`,
`pure_equilibrium_of_prop_id`, `beta_one_no_value`,
`equilibrium_not_unique`, `invariant_law_not_equilibrium`,
`cyclePayG`, `cyclePropG`, `cycleValueG`,
`markov_governance_witness`); Stage 1288
`InfiniteAmendmentCycles` (`cycleValueβ`, `cyclePath`,
`cycle_is_stationary_equilibrium`,
`no_constant_successor_equilibrium`,
`stationary_law_not_stability`); Stage 1266
`AmendmentBackwardInduction` (`GovernanceGame`, `govValue`,
`govPath`, `SubgamePerfect`, `backward_induction_exists`,
`agenda_dependence`).

**Status: PARTIAL.** Supplied: state space, agenda, weights,
quotas, payoff, discount, payoff bound, finite-horizon game, ballot
game with aggregation successor. Derived: adoption equilibrium and
invariant law (cited, Stage 1287), value bound, kernel properties,
adoption dichotomy, conditional ballot bridge, NEGATIVE exhibits.
Open gap: ballot Markov-perfect existence (OPEN); pure adoption
existence in general likewise OPEN.

**Not claimed.** Ballot Markov-perfect equilibrium exists; pure
ballot equilibrium always exists (refuted below); pure adoption
equilibrium always exists; uniqueness; invariant law as equilibrium
or paths settling; finite/infinite legs as one game; generated
shares; discount one or quota below one half beyond the NEGATIVE.
-/

namespace MarkovPerfectGovernanceExistence

variable {G I : Type*} [Fintype G] [DecidableEq G] [Nonempty G]
  [Fintype I] [DecidableEq I] [Nonempty I]

/-- Supplied governance data for the adoption-form stationary
equilibrium of Stage 1287. Every field is supplied, not derived:
the agenda proposes, the weights and quotas decide, the payoff is
abstract, and the discount is a parameter. -/
structure GovernanceData (G I : Type*) where
  weights : G → I → ℝ
  quotas : G → ℝ
  proposal : G → G
  payoff : G → I → ℝ
  discount : ℝ

#print axioms MarkovPerfectGovernanceExistence.GovernanceData

/-- Admissibility of supplied governance data: exactly the headline
hypotheses of Stage 1287, recorded as fields so that the witness
below discharges them numerically in one place. The payoff bound is
supplied; the value bound derived from it is
`equilibrium_value_bound`. -/
structure AdmissibleData (d : GovernanceData G I) where
  weights_nonneg : ∀ c i, 0 ≤ d.weights c i
  quotas_ge_half : ∀ c, 1 / 2 ≤ d.quotas c
  discount_nonneg : 0 ≤ d.discount
  discount_lt_one : d.discount < 1
  payoffBound : ℝ
  payoffBound_nonneg : 0 ≤ payoffBound
  payoff_bounded : ∀ c i, |d.payoff c i| ≤ payoffBound

#print axioms MarkovPerfectGovernanceExistence.AdmissibleData

/-- An adoption equilibrium is pure when every adoption probability
is at an extreme: adopt for sure or reject for sure at every state.
Pure existence in general is OPEN in adoption form; the pure
equilibria exhibited in the base are the status-quo agenda and the
Stage 1288 cycle. -/
def PureAdoption
    {d : GovernanceData G I}
    (eq : MarkovGovernance.MixedStationaryVotingEquilibrium
      d.weights d.quotas d.proposal d.payoff d.discount) : Prop :=
  ∀ c, eq.p c = 0 ∨ eq.p c = 1

#print axioms MarkovPerfectGovernanceExistence.PureAdoption

omit [Nonempty I] in
/-- **Headline binding: admissible data has an equilibrium and an
invariant law.** The equilibrium is Stage 1287's
`mixed_stationary_equilibrium_exists`; the invariant law of its
kernel is Stage 1287's `invariant_law_of_equilibrium` (Stage 1110
cited there). The law is a consequence of the equilibrium, not the
equilibrium itself, and neither implies the path settles. -/
theorem admissible_equilibrium_exists
    (d : GovernanceData G I) (h : AdmissibleData d) :
    ∃ eq : MarkovGovernance.MixedStationaryVotingEquilibrium
        d.weights d.quotas d.proposal d.payoff d.discount,
      ∃ μ : G → ℝ, MarkovStationary.Law μ ∧
        InvariantLaws.Stationary
          (MarkovGovernance.kernelOf d.proposal eq.p) μ := by
  obtain ⟨eq⟩ := MarkovGovernance.mixed_stationary_equilibrium_exists
    (w := d.weights) (q := d.quotas) (prop := d.proposal)
    (pay := d.payoff) (β := d.discount)
    h.weights_nonneg h.quotas_ge_half h.discount_nonneg
    h.discount_lt_one h.payoffBound h.payoffBound_nonneg
    h.payoff_bounded
  exact ⟨eq, MarkovGovernance.invariant_law_of_equilibrium eq⟩

#print axioms MarkovPerfectGovernanceExistence.admissible_equilibrium_exists

omit [DecidableEq G] [DecidableEq I] in
/-- **Value bound, derived.** Every equilibrium continuation value
is at most the payoff bound over one minus the discount. The proof
takes a state-holder pair maximising the absolute value; there the
value equation bounds the maximum by the payoff bound plus the
discounted maximum. -/
theorem equilibrium_value_bound
    (d : GovernanceData G I) (h : AdmissibleData d)
    (eq : MarkovGovernance.MixedStationaryVotingEquilibrium
      d.weights d.quotas d.proposal d.payoff d.discount)
    (c : G) (i : I) :
    |eq.V c i| ≤ h.payoffBound / (1 - d.discount) := by
  obtain ⟨⟨c₀, i₀⟩, -, hmax⟩ := Finset.exists_max_image Finset.univ
    (fun x : G × I => |eq.V x.1 x.2|)
    ⟨(Classical.arbitrary G, Classical.arbitrary I),
      Finset.mem_univ _⟩
  have hle : ∀ a : G, ∀ j : I, |eq.V a j| ≤ |eq.V c₀ i₀| :=
    fun a j => hmax (a, j) (Finset.mem_univ _)
  have hpoint : eq.V c₀ i₀ = d.payoff c₀ i₀ +
      d.discount * ((1 - eq.p c₀) * eq.V c₀ i₀ +
        eq.p c₀ * eq.V (d.proposal c₀) i₀) := by
    have hEq := congrFun (congrFun eq.value_eq c₀) i₀
    unfold MarkovGovernance.valueOp at hEq
    exact hEq
  have hp0 : 0 ≤ eq.p c₀ := (eq.p_mem c₀).1
  have hp1 : eq.p c₀ ≤ 1 := (eq.p_mem c₀).2
  have hbound : |eq.V c₀ i₀| ≤
      h.payoffBound + d.discount * |eq.V c₀ i₀| := by
    calc |eq.V c₀ i₀|
        ≤ |d.payoff c₀ i₀| + d.discount *
            ((1 - eq.p c₀) * |eq.V c₀ i₀| +
              eq.p c₀ * |eq.V (d.proposal c₀) i₀|) := by
          nth_rewrite 1 [hpoint]
          refine le_trans (abs_add_le _ _) ?_
          have hdisc : |d.discount * ((1 - eq.p c₀) * eq.V c₀ i₀ +
                eq.p c₀ * eq.V (d.proposal c₀) i₀)|
              = d.discount * |(1 - eq.p c₀) * eq.V c₀ i₀ +
                eq.p c₀ * eq.V (d.proposal c₀) i₀| := by
            rw [abs_mul, abs_of_nonneg h.discount_nonneg]
          rw [hdisc]
          refine add_le_add (le_refl _) ?_
          refine mul_le_mul_of_nonneg_left ?_ h.discount_nonneg
          refine le_trans (abs_add_le _ _) ?_
          rw [abs_mul, abs_mul, abs_of_nonneg (by linarith),
            abs_of_nonneg hp0]
      _ ≤ h.payoffBound + d.discount * |eq.V c₀ i₀| := by
          refine add_le_add (h.payoff_bounded c₀ i₀) ?_
          refine mul_le_mul_of_nonneg_left ?_ h.discount_nonneg
          have hprop := hle (d.proposal c₀) i₀
          nlinarith [mul_le_mul_of_nonneg_left hprop hp0]
  have hpos : (0 : ℝ) < 1 - d.discount := by
    linarith [h.discount_lt_one]
  have hmaxbound : |eq.V c₀ i₀| ≤
      h.payoffBound / (1 - d.discount) := by
    rw [le_div_iff₀ hpos]
    nlinarith [hbound]
  exact le_trans (hle c i) hmaxbound

#print axioms MarkovPerfectGovernanceExistence.equilibrium_value_bound

omit [DecidableEq G] [Nonempty G] [DecidableEq I] [Nonempty I] in
/-- **Same adoption rule, same value.** Two equilibria sharing the
adoption probabilities share the continuation value, by the
uniqueness clause of Stage 1287
`stationary_value_exists_unique`. Non-uniqueness of equilibrium
(see `negative_equilibrium_not_unique`) is therefore entirely
non-uniqueness of the adoption rule. -/
theorem equilibrium_value_unique_of_same_adoption
    (d : GovernanceData G I) (h : AdmissibleData d)
    (eq₁ eq₂ : MarkovGovernance.MixedStationaryVotingEquilibrium
      d.weights d.quotas d.proposal d.payoff d.discount)
    (hp : eq₁.p = eq₂.p) :
    eq₁.V = eq₂.V := by
  obtain ⟨V, -, huniq, -⟩ :=
    MarkovGovernance.stationary_value_exists_unique d.proposal
      d.payoff (β := d.discount) h.discount_nonneg
      h.discount_lt_one (p := eq₁.p) eq₁.p_mem
  have h₁ : eq₁.V = V := huniq eq₁.V eq₁.value_eq
  have h₂ : eq₂.V = V := by
    apply huniq
    rw [hp]
    exact eq₂.value_eq
  rw [h₁, h₂]

#print axioms MarkovPerfectGovernanceExistence.equilibrium_value_unique_of_same_adoption

omit [Fintype G] [Nonempty G] [DecidableEq I] [Nonempty I] in
/-- **Kernel entries are non-negative, derived.** The amendment
kernel of an equilibrium adoption rule only moves to the proposal or
stays, with probabilities in the unit interval. -/
theorem kernel_nonneg
    (d : GovernanceData G I)
    (eq : MarkovGovernance.MixedStationaryVotingEquilibrium
      d.weights d.quotas d.proposal d.payoff d.discount)
    (c c' : G) :
    0 ≤ MarkovGovernance.kernelOf d.proposal eq.p c c' := by
  unfold MarkovGovernance.kernelOf
  have h1 : 0 ≤ eq.p c := (eq.p_mem c).1
  have h2 : 0 ≤ 1 - eq.p c := by
    have := (eq.p_mem c).2
    linarith
  apply add_nonneg
  · split_ifs
    · exact h1
    · exact le_refl 0
  · split_ifs
    · exact h2
    · exact le_refl 0

#print axioms MarkovPerfectGovernanceExistence.kernel_nonneg

omit [Nonempty G] [DecidableEq I] [Nonempty I] in
/-- **Kernel rows sum to one, derived.** Together with
`kernel_nonneg` this is the Markov-kernel property behind the
invariant law of `admissible_equilibrium_exists`. -/
theorem kernel_row_sum
    (d : GovernanceData G I)
    (eq : MarkovGovernance.MixedStationaryVotingEquilibrium
      d.weights d.quotas d.proposal d.payoff d.discount)
    (c : G) :
    ∑ c', MarkovGovernance.kernelOf d.proposal eq.p c c' = 1 := by
  unfold MarkovGovernance.kernelOf
  rw [Finset.sum_add_distrib]
  simp

#print axioms MarkovPerfectGovernanceExistence.kernel_row_sum

omit [Fintype G] [DecidableEq G] [Nonempty G] [DecidableEq I] [Nonempty I] in
/-- **Adoption dichotomy, derived.** At an equilibrium the proposal
is adopted for sure where it beats the status quo at the value,
rejected for sure where the status quo beats it, and an interior
adoption probability is possible only where neither side beats:
indifference, or no decisive coalition either way, is exactly where
the randomisation device is unconstrained. -/
theorem adoption_dichotomy
    (d : GovernanceData G I)
    (eq : MarkovGovernance.MixedStationaryVotingEquilibrium
      d.weights d.quotas d.proposal d.payoff d.discount)
    (c : G) :
    (MarkovGovernance.BeatsG d.weights d.quotas eq.V
        (d.proposal c) c → eq.p c = 1) ∧
    (MarkovGovernance.StatusQuoBeats d.weights d.quotas d.proposal
        eq.V c → eq.p c = 0) ∧
    (0 < eq.p c → eq.p c < 1 →
      ¬ MarkovGovernance.BeatsG d.weights d.quotas eq.V
          (d.proposal c) c ∧
      ¬ MarkovGovernance.StatusQuoBeats d.weights d.quotas
          d.proposal eq.V c) := by
  refine ⟨eq.adopt_of_beats c, eq.reject_of_beats c, ?_⟩
  intro hpos hlt
  constructor
  · intro hbeat
    have := eq.adopt_of_beats c hbeat
    linarith
  · intro hbeat
    have := eq.reject_of_beats c hbeat
    linarith

#print axioms MarkovPerfectGovernanceExistence.adoption_dichotomy

omit [DecidableEq G] [Nonempty G] [DecidableEq I] [Nonempty I] in
/-- **Pure equilibrium at a status-quo agenda** (Stage 1287
`pure_equilibrium_of_prop_id`): if the agenda only ever proposes
the status quo, rejecting for sure is a pure stationary equilibrium.
This is one of the two pure-existence islands in the base; pure
existence in general remains OPEN. -/
theorem pure_of_status_quo_agenda
    (w : G → I → ℝ) (q : G → ℝ) (pay : G → I → ℝ) (β : ℝ)
    (hw : ∀ c i, 0 ≤ w c i) (hq : ∀ c, 0 ≤ q c)
    (hβ : 0 ≤ β) (hβ1 : β < 1) :
    ∃ eq : MarkovGovernance.MixedStationaryVotingEquilibrium
        w q id pay β,
      PureAdoption (d := ⟨w, q, id, pay, β⟩) eq ∧
        ∀ c, eq.p c = 0 := by
  obtain ⟨eq, hp⟩ := MarkovGovernance.pure_equilibrium_of_prop_id
    (w := w) (q := q) (pay := pay) (β := β) hw hq hβ hβ1
  exact ⟨eq, fun c => Or.inl (hp c), hp⟩

#print axioms MarkovPerfectGovernanceExistence.pure_of_status_quo_agenda

/-- **The cycle is a pure equilibrium at every discount** (Stage
1288 `cycle_is_stationary_equilibrium`, principal NEGATIVE): the
cyclic rule adopts for sure at every constitution, the path has
period three, visits every constitution at arbitrarily late dates,
and is not eventually constant. Stationarity of the rule does not
imply stability of the constitution. -/
theorem cycle_pure_equilibrium_all_discounts
    {β : ℝ} (hβ : 0 ≤ β) (hβ1 : β < 1) :
    (∃ eq : MarkovGovernance.MixedStationaryVotingEquilibrium
        (fun _ _ => (1 : ℝ) / 3) (fun _ => 1 / 2)
        MarkovGovernance.cyclePropG MarkovGovernance.cyclePayG β,
      PureAdoption
          (d := ⟨fun _ _ => (1 : ℝ) / 3, fun _ => 1 / 2,
            MarkovGovernance.cyclePropG, MarkovGovernance.cyclePayG,
            β⟩) eq ∧
        (∀ c, eq.p c = 1) ∧
        eq.V = InfiniteAmendmentCycles.cycleValueβ β) ∧
    (∀ t, InfiniteAmendmentCycles.cyclePath (t + 3) =
      InfiniteAmendmentCycles.cyclePath t) ∧
    (∀ c : Fin 3, ∀ T : ℕ, ∃ t ≥ T,
      InfiniteAmendmentCycles.cyclePath t = c) ∧
    ¬ ∃ T : ℕ, ∀ t ≥ T,
      InfiniteAmendmentCycles.cyclePath t =
        InfiniteAmendmentCycles.cyclePath T := by
  obtain ⟨⟨eq, hp, hV⟩, hperiod, hvisit, hnever⟩ :=
    InfiniteAmendmentCycles.cycle_is_stationary_equilibrium
      (β := β) hβ hβ1
  exact ⟨⟨eq, fun c => Or.inr (hp c), hp, hV⟩,
    hperiod, hvisit, hnever⟩

#print axioms MarkovPerfectGovernanceExistence.cycle_pure_equilibrium_all_discounts

/-- **NEGATIVE: no constant-successor equilibrium on the cycle**
(Stage 1288 `no_constant_successor_equilibrium`). Refusing to move
is not an equilibrium either: at the constant rule's value the
beater still beats, at every discount. The cycle cannot be escaped
by standing still. -/
theorem negative_no_constant_cycle_equilibrium
    {β : ℝ} (hβ : 0 ≤ β) (hβ1 : β < 1) :
    ¬ ∃ eq : MarkovGovernance.MixedStationaryVotingEquilibrium
        (fun _ _ => (1 : ℝ) / 3) (fun _ => 1 / 2)
        MarkovGovernance.cyclePropG MarkovGovernance.cyclePayG β,
      ∀ c, eq.p c = 0 :=
  InfiniteAmendmentCycles.no_constant_successor_equilibrium
    (β := β) hβ hβ1

#print axioms MarkovPerfectGovernanceExistence.negative_no_constant_cycle_equilibrium

/-- **NEGATIVE: an invariant law is not stability** (Stage 1288
`stationary_law_not_stability`, first three clauses): the uniform
law is invariant for the cycle kernel and the cycle-average payoff
is one for every holder, yet the deterministic path never settles.
Averages and invariant laws both hide the cycle. -/
theorem negative_stationary_law_not_stability :
    InvariantLaws.Stationary
        (MarkovGovernance.kernelOf MarkovGovernance.cyclePropG
          (fun _ => 1))
        (fun _ => (1 : ℝ) / 3) ∧
      (∀ i : Fin 3,
        (∑ c, MarkovGovernance.cyclePayG c i) / 3 = 1) ∧
      ¬ ∃ T : ℕ, ∀ t ≥ T,
        InfiniteAmendmentCycles.cyclePath t =
          InfiniteAmendmentCycles.cyclePath T := by
  obtain ⟨hstat, havg, hnever, -⟩ :=
    InfiniteAmendmentCycles.stationary_law_not_stability
  exact ⟨hstat, havg, hnever⟩

#print axioms MarkovPerfectGovernanceExistence.negative_stationary_law_not_stability

omit [Nonempty I] in
/-- **Finite-horizon leg** (Stage 1266
`backward_induction_exists`): for every initial in-menu constitution
and access regime, the constructed path stays in-menu at every date,
is subgame-perfect in the agenda-bound sense, and its discounted
payoff sum equals the backward-induction value at the horizon.
Existence by construction: finite menu, finite horizon,
deterministic adoption test, no fixed-point theorem. -/
theorem finite_horizon_leg
    (game : AmendmentBackwardInduction.GovernanceGame I)
    (c0 : ComputeConstitutionalAmendments.Constitution)
    (r0 : ComputeParticipationAccessGovernance.AccessRegime I)
    (hc0 : c0 ∈ game.menu.constitutions)
    (hr0 : r0 ∈ game.menu.accessRegimes) :
    (∀ t, (AmendmentBackwardInduction.govPath game c0 r0 t).1 ∈
        game.menu.constitutions ∧
      (AmendmentBackwardInduction.govPath game c0 r0 t).2 ∈
        game.menu.accessRegimes) ∧
    AmendmentBackwardInduction.SubgamePerfect game
      (AmendmentBackwardInduction.govPath game c0 r0) ∧
    ∀ i, AmendmentBackwardInduction.govValue game game.horizon 0
        c0 r0 i =
      ∑ s ∈ Finset.range game.horizon, game.discount ^ s *
        GovernanceFeedbackAndAmendment.amendmentPayoff game.menu
          (game.shares s)
          (AmendmentBackwardInduction.govPath game c0 r0 (s + 1)).1
          i :=
  AmendmentBackwardInduction.backward_induction_exists game c0 r0
    hc0 hr0

#print axioms MarkovPerfectGovernanceExistence.finite_horizon_leg

omit [Nonempty I] in
/-- **Combined finite/infinite package.** Admissible infinite-horizon
data and a supplied finite-horizon governance game, bound in one
tuple: a mixed stationary equilibrium with an invariant law, and a
subgame-perfect finite path whose payoff sum is the
backward-induction value. The two legs are separate supplied games;
that their menus, agendas, shares and payoffs coincide, and that the
finite path converges to the stationary rule, is not derived here
and is part of the remaining gap. -/
theorem combined_finite_infinite_package
    (d : GovernanceData G I) (h : AdmissibleData d)
    (game : AmendmentBackwardInduction.GovernanceGame I)
    (c0 : ComputeConstitutionalAmendments.Constitution)
    (r0 : ComputeParticipationAccessGovernance.AccessRegime I)
    (hc0 : c0 ∈ game.menu.constitutions)
    (hr0 : r0 ∈ game.menu.accessRegimes) :
    (∃ eq : MarkovGovernance.MixedStationaryVotingEquilibrium
        d.weights d.quotas d.proposal d.payoff d.discount,
      ∃ μ : G → ℝ, MarkovStationary.Law μ ∧
        InvariantLaws.Stationary
          (MarkovGovernance.kernelOf d.proposal eq.p) μ) ∧
    AmendmentBackwardInduction.SubgamePerfect game
      (AmendmentBackwardInduction.govPath game c0 r0) ∧
    ∀ i, AmendmentBackwardInduction.govValue game game.horizon 0
        c0 r0 i =
      ∑ s ∈ Finset.range game.horizon, game.discount ^ s *
        GovernanceFeedbackAndAmendment.amendmentPayoff game.menu
          (game.shares s)
          (AmendmentBackwardInduction.govPath game c0 r0 (s + 1)).1
          i := by
  obtain ⟨eq, μ, hμ, hstat⟩ := admissible_equilibrium_exists d h
  obtain ⟨-, hsp, hsum⟩ := finite_horizon_leg game c0 r0 hc0 hr0
  exact ⟨⟨eq, μ, hμ, hstat⟩, hsp, hsum⟩

#print axioms MarkovPerfectGovernanceExistence.combined_finite_infinite_package

/-- A ballot game, as supplied interface: individual ballots are
aggregated by a supplied successor rule, and the ballot payoff may
depend on the whole ballot profile. Nothing in the landed base
supplies this aggregation; stating it is not deriving it, and no
existence claim is made for it. This is the exact shape of the open
ballot gap. -/
structure BallotGame (G I : Type*) where
  successor : G → (I → Bool) → G
  ballotPayoff : G → (I → Bool) → I → ℝ
  discount : ℝ

#print axioms MarkovPerfectGovernanceExistence.BallotGame

/-- Pure ballot Markov-perfect equilibrium of a supplied ballot
game: a stationary ballot profile per state and a continuation
value satisfying the value equation, with no profitable unilateral
ballot deviation at any state. Existence is OPEN in general and
false for pure ballots, by
`negative_no_pure_ballot_equilibrium`. -/
structure PureBallotMarkovPerfect (game : BallotGame G I) where
  ballot : G → I → Bool
  V : G → I → ℝ
  value_eq : ∀ c i, V c i = game.ballotPayoff c (ballot c) i +
    game.discount * V (game.successor c (ballot c)) i
  no_deviation : ∀ c i (a : Bool),
    game.ballotPayoff c (Function.update (ballot c) i a) i +
        game.discount *
          V (game.successor c (Function.update (ballot c) i a)) i ≤
      V c i

#print axioms MarkovPerfectGovernanceExistence.PureBallotMarkovPerfect

/-- Matching-pennies ballot payoff: holder zero wants the ballots to
match, holder one wants them to differ. The standard pure-strategy
failure, in ballot form. -/
def pennyPayoff (b : Fin 2 → Bool) (i : Fin 2) : ℝ :=
  if b 0 = b 1 then (if i = 0 then 1 else 0)
  else (if i = 0 then 0 else 1)

#print axioms MarkovPerfectGovernanceExistence.pennyPayoff

/-- The matching-pennies ballot game: constant successor, discount
zero, payoff `pennyPayoff` at every state. Deliberately the easiest
possible governance dynamics, so the failure below is a failure of
pure ballots, not of the dynamics. -/
def matchingPenniesGame : BallotGame (Fin 2) (Fin 2) where
  successor := fun c _ => c
  ballotPayoff := fun _ b i => pennyPayoff b i
  discount := 0

#print axioms MarkovPerfectGovernanceExistence.matchingPenniesGame

/-- **NEGATIVE (principal for the ballot gap): pure ballot
Markov-perfect equilibrium does not exist in general.** Even with a
constant successor and discount zero, the matching-pennies ballot
game has no pure ballot equilibrium: at any profile, one holder
profits by flipping. Closing the ballot gap therefore requires
mixed ballot strategies and an aggregation primitive, neither of
which is in the landed base; ballot Markov-perfect existence stays
OPEN, and no pure argument can close it. -/
theorem negative_no_pure_ballot_equilibrium :
    ¬ Nonempty (PureBallotMarkovPerfect matchingPenniesGame) := by
  rintro ⟨eq⟩
  have hv0 := eq.value_eq 0 0
  have hv1 := eq.value_eq 0 1
  have hd0 := eq.no_deviation 0 0 (!(eq.ballot 0 0))
  have hd1 := eq.no_deviation 0 1 (!(eq.ballot 0 1))
  cases hb0 : eq.ballot 0 0 <;> cases hb1 : eq.ballot 0 1 <;>
    simp [matchingPenniesGame, pennyPayoff, Function.update, hb0,
      hb1] at hv0 hv1 hd0 hd1 <;> linarith

#print axioms MarkovPerfectGovernanceExistence.negative_no_pure_ballot_equilibrium

/-- A supplied ballot realisation of an adoption equilibrium:
ballots whose aggregation adopts exactly where the adoption rule
adopts for sure and keeps the status quo where it rejects for sure.
The ballots and their aggregation are supplied; existence of such a
realisation is not claimed. -/
structure BallotRealisation
    (d : GovernanceData G I) (game : BallotGame G I)
    (eq : MarkovGovernance.MixedStationaryVotingEquilibrium
      d.weights d.quotas d.proposal d.payoff d.discount) where
  ballot : G → I → Bool
  successor_of_adopt : ∀ c, eq.p c = 1 →
    game.successor c (ballot c) = d.proposal c
  successor_of_reject : ∀ c, eq.p c = 0 →
    game.successor c (ballot c) = c

#print axioms MarkovPerfectGovernanceExistence.BallotRealisation

omit [Fintype G] [DecidableEq G] [Nonempty G] [DecidableEq I] [Nonempty I] in
/-- **Conditional ballot bridge, derived.** Given a supplied ballot
realisation of an adoption equilibrium, the aggregated successor
follows the equilibrium's forced choices: where a decisive coalition
strictly prefers the proposal at the value, the ballots aggregate
to the proposal; where it strictly prefers the status quo, they
aggregate to the status quo. The bridge is conditional on the
supplied realisation; producing ballots with this aggregation from
holder incentives is the open ballot problem, not solved here. -/
theorem ballot_realisation_follows_equilibrium
    (d : GovernanceData G I) (game : BallotGame G I)
    (eq : MarkovGovernance.MixedStationaryVotingEquilibrium
      d.weights d.quotas d.proposal d.payoff d.discount)
    (r : BallotRealisation d game eq) (c : G) :
    (MarkovGovernance.BeatsG d.weights d.quotas eq.V
        (d.proposal c) c →
      game.successor c (r.ballot c) = d.proposal c) ∧
    (MarkovGovernance.StatusQuoBeats d.weights d.quotas d.proposal
        eq.V c →
      game.successor c (r.ballot c) = c) :=
  ⟨fun hbeat => r.successor_of_adopt c (eq.adopt_of_beats c hbeat),
    fun hbeat => r.successor_of_reject c (eq.reject_of_beats c hbeat)⟩

#print axioms MarkovPerfectGovernanceExistence.ballot_realisation_follows_equilibrium

/-- **NEGATIVE: below quota one half, both sides can beat at once.**
Two holders, unit weights, quota one quarter, swapping agenda: each
singleton coalition is decisive, holder zero strictly prefers the
proposal and holder one strictly prefers the status quo, so the
proposal beats and the status quo beats simultaneously. The
best-response correspondence of Stage 1287 is then empty-valued,
which is why the headline quota hypothesis cannot be dropped. -/
theorem negative_quota_below_half_both_beat :
    MarkovGovernance.BeatsG (fun _ _ => (1 : ℝ)) (fun _ => 1 / 4)
        (fun c i : Fin 2 => if c = i then 0 else 1) 1 0 ∧
      MarkovGovernance.StatusQuoBeats (fun _ _ => (1 : ℝ))
        (fun _ => 1 / 4) (fun c : Fin 2 => 1 - c)
        (fun c i : Fin 2 => if c = i then 0 else 1) 0 := by
  have hdec : ∀ i : Fin 2,
      VotingPower.Decisive (fun _ => (1 : ℝ)) (1 / 4) {i} := by
    intro i
    unfold VotingPower.Decisive VotingPower.weight
    simp [Finset.sum_const, Finset.card_univ]
    norm_num
  constructor
  · exact ⟨{0}, hdec 0, by
      intro i hi
      fin_cases i
      · norm_num
      · simp at hi⟩
  · exact ⟨{1}, hdec 1, by
      intro i hi
      fin_cases i
      · simp at hi
      · norm_num⟩

#print axioms MarkovPerfectGovernanceExistence.negative_quota_below_half_both_beat

/-- **NEGATIVE retained: no continuation value at discount one**
(Stage 1287 `beta_one_no_value`). Constant unit payoff gives
`V = 1 + V`; the discount strengthening in the headline is
essential, not technical. -/
theorem negative_beta_one_no_value :
    ¬ ∃ V : Fin 2 → Fin 2 → ℝ,
      V = MarkovGovernance.valueOp (fun c : Fin 2 => 1 - c)
        (fun _ _ => 1) 1 (fun _ => 0) V :=
  MarkovGovernance.beta_one_no_value (fun c : Fin 2 => 1 - c)
    (fun _ => 0) (fun _ => ⟨le_refl 0, zero_le_one⟩)

#print axioms MarkovPerfectGovernanceExistence.negative_beta_one_no_value

/-- **NEGATIVE retained: equilibrium is not unique** (Stage 1287
`equilibrium_not_unique`). Constant payoff, swapping agenda: both
rejecting for sure and adopting for sure are pure equilibria, so
the agenda, not preferences, selects the path. -/
theorem negative_equilibrium_not_unique :
    ∃ eq₀ eq₁ : MarkovGovernance.MixedStationaryVotingEquilibrium
        (fun (_ : Fin 2) (_ : Fin 2) => (1 : ℝ)) (fun _ => 1 / 2)
        (fun c : Fin 2 => 1 - c) (fun (_ : Fin 2) (_ : Fin 2) => 0)
        (1 / 2),
      PureAdoption
          (d := ⟨fun (_ : Fin 2) (_ : Fin 2) => (1 : ℝ),
            fun _ => 1 / 2, fun c : Fin 2 => 1 - c,
            fun (_ : Fin 2) (_ : Fin 2) => 0, 1 / 2⟩) eq₀ ∧
        PureAdoption
          (d := ⟨fun (_ : Fin 2) (_ : Fin 2) => (1 : ℝ),
            fun _ => 1 / 2, fun c : Fin 2 => 1 - c,
            fun (_ : Fin 2) (_ : Fin 2) => 0, 1 / 2⟩) eq₁ ∧
        (∀ c, eq₀.p c = 0) ∧ (∀ c, eq₁.p c = 1) := by
  obtain ⟨eq₀, eq₁, h₀, h₁⟩ :=
    MarkovGovernance.equilibrium_not_unique
  exact ⟨eq₀, eq₁, fun c => Or.inl (h₀ c), fun c => Or.inr (h₁ c),
    h₀, h₁⟩

#print axioms MarkovPerfectGovernanceExistence.negative_equilibrium_not_unique

/-- **NEGATIVE retained: an invariant law is not an equilibrium**
(Stage 1287 `invariant_law_not_equilibrium`). The uniform law is
stationary for the identity kernel while a decisive coalition
strictly prefers state one to state zero: stationarity of a law
certifies nothing about adoption incentives. -/
theorem negative_invariant_law_not_equilibrium :
    MarkovStationary.Law (fun _ : Fin 2 => (1 : ℝ) / 2) ∧
      InvariantLaws.Stationary
        (MarkovGovernance.kernelOf (fun c : Fin 2 => 1 - c)
          (fun _ => 0))
        (fun _ => (1 : ℝ) / 2) ∧
      MarkovGovernance.BeatsG (fun (_ : Fin 2) (_ : Fin 2) => (1 : ℝ))
        (fun _ => 1 / 2)
        (fun (c : Fin 2) (_ : Fin 2) => if c = 0 then 0 else 1) 1 0 := by
  obtain ⟨hlaw, hstat, -⟩ :=
    MarkovGovernance.invariant_law_not_equilibrium
  refine ⟨hlaw, hstat, Finset.univ, ?_, ?_⟩
  · unfold VotingPower.Decisive VotingPower.weight
    simp only [Fin.sum_univ_two]
    norm_num
  · intro i _
    norm_num

#print axioms MarkovPerfectGovernanceExistence.negative_invariant_law_not_equilibrium

/-- **NEGATIVE retained: backward induction does not dissolve
agenda power** (Stage 1266 `agenda_dependence`). With the agenda
proposing the challenger the path moves and the value is two; with
the identity agenda it never proposes it, the path stays and the
value is zero; and the midpoint constitution's decisive family
differs from both endpoints, so no convex-valued existence argument
repairs the dependence. -/
theorem negative_agenda_dependence :
    (AmendmentBackwardInduction.govPath
        AmendmentBackwardInduction.witnessGameA
        AmendmentBackwardInduction.witnessC0
        AmendmentBackwardInduction.witnessR 1).1 =
      AmendmentBackwardInduction.witnessC1 ∧
    (AmendmentBackwardInduction.govPath
        AmendmentBackwardInduction.witnessGameAId
        AmendmentBackwardInduction.witnessC0
        AmendmentBackwardInduction.witnessR 1).1 =
      AmendmentBackwardInduction.witnessC0 ∧
    (∀ i, AmendmentBackwardInduction.govValue
        AmendmentBackwardInduction.witnessGameA 2 0
        AmendmentBackwardInduction.witnessC0
        AmendmentBackwardInduction.witnessR i = 2) ∧
    (∀ i, AmendmentBackwardInduction.govValue
        AmendmentBackwardInduction.witnessGameAId 2 0
        AmendmentBackwardInduction.witnessC0
        AmendmentBackwardInduction.witnessR i = 0) ∧
    AmendmentBackwardInduction.witnessC1 ≠
      AmendmentBackwardInduction.witnessC0 ∧
    (∃ (c₁ c₂ : ComputeConstitutionalAmendments.Constitution)
        (w : Fin 3 → ℝ) (S T : Finset (Fin 3)),
      VotingPower.Decisive w c₁.quota S ∧
      ¬ VotingPower.Decisive w
          (ContractGovernanceCorrespondence.midpointConstitution
            c₁ c₂).quota S ∧
      VotingPower.Decisive w
          (ContractGovernanceCorrespondence.midpointConstitution
            c₁ c₂).quota T ∧
      ¬ VotingPower.Decisive w c₂.quota T) :=
  AmendmentBackwardInduction.agenda_dependence

#print axioms MarkovPerfectGovernanceExistence.negative_agenda_dependence

/-- The Stage 1267 cycle data as governance data: equal weights one
third, quotas one half, the majority-beater agenda, the cyclic
payoff, discount one half. The explicit instance for the
non-vacuity witness. -/
noncomputable def cycleData : GovernanceData (Fin 3) (Fin 3) where
  weights := fun _ _ => 1 / 3
  quotas := fun _ => 1 / 2
  proposal := MarkovGovernance.cyclePropG
  payoff := MarkovGovernance.cyclePayG
  discount := 1 / 2

#print axioms MarkovPerfectGovernanceExistence.cycleData

/-- **Admissibility of the cycle data, discharged numerically.**
Every headline hypothesis holds on `cycleData` with payoff bound
two, so the main theorems are not vacuous. -/
def cycleData_admissible : AdmissibleData cycleData where
  weights_nonneg := fun _ _ => by norm_num [cycleData]
  quotas_ge_half := fun _ => le_refl _
  discount_nonneg := by norm_num [cycleData]
  discount_lt_one := by norm_num [cycleData]
  payoffBound := 2
  payoffBound_nonneg := by norm_num
  payoff_bounded := by
    intro c i
    fin_cases c <;> fin_cases i <;>
      norm_num [cycleData, MarkovGovernance.cyclePayG]

#print axioms MarkovPerfectGovernanceExistence.cycleData_admissible

/-- **Non-vacuity witness.** The cycle data is admissible with
explicit numbers; it carries a mixed stationary equilibrium with an
invariant law by the headline, and in fact the pure cyclic
equilibrium `p ≡ 1` with computed values (`V 0 0 = 18 / 7`, Stage
1287 `markov_governance_witness`); the status-quo rule is not an
equilibrium on the same data; and the ballot NEGATIVE holds on its
explicit matching-pennies game. Every main hypothesis is discharged
on a non-degenerate instance, and the open ballot gap is exhibited,
not hidden. -/
theorem markov_perfect_governance_witness :
    Nonempty (AdmissibleData cycleData) ∧
    (∃ eq : MarkovGovernance.MixedStationaryVotingEquilibrium
        cycleData.weights cycleData.quotas cycleData.proposal
        cycleData.payoff cycleData.discount,
      ∃ μ : Fin 3 → ℝ, MarkovStationary.Law μ ∧
        InvariantLaws.Stationary
          (MarkovGovernance.kernelOf cycleData.proposal eq.p) μ) ∧
    (∃ eq : MarkovGovernance.MixedStationaryVotingEquilibrium
        (fun _ _ => (1 : ℝ) / 3) (fun _ => 1 / 2)
        MarkovGovernance.cyclePropG MarkovGovernance.cyclePayG
        (1 / 2),
      PureAdoption (d := cycleData) eq ∧
        (∀ c, eq.p c = 1) ∧
        eq.V = MarkovGovernance.cycleValueG ∧
        eq.V 0 0 = 18 / 7) ∧
    (¬ ∃ eq : MarkovGovernance.MixedStationaryVotingEquilibrium
        (fun _ _ => (1 : ℝ) / 3) (fun _ => 1 / 2)
        MarkovGovernance.cyclePropG MarkovGovernance.cyclePayG
        (1 / 2), ∀ c, eq.p c = 0) ∧
    ¬ Nonempty (PureBallotMarkovPerfect matchingPenniesGame) := by
  obtain ⟨-, -, -, -, -, ⟨eq, hp, hV, hV00, -⟩⟩ :=
    MarkovGovernance.markov_governance_witness
  refine ⟨⟨cycleData_admissible⟩,
    admissible_equilibrium_exists cycleData cycleData_admissible,
    ⟨eq, fun c => Or.inr (hp c), hp, hV, hV00⟩,
    negative_no_constant_cycle_equilibrium (β := 1 / 2)
      (by norm_num) (by norm_num),
    negative_no_pure_ballot_equilibrium⟩

#print axioms MarkovPerfectGovernanceExistence.markov_perfect_governance_witness

end MarkovPerfectGovernanceExistence
