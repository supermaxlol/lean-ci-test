/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import EndogenousFiniteHorizonExistence
import InvariantDomainAndTruncation
import EndogenousDateConsistency
import ComputeEquilibriumViability

/-!
# Whole-domain successor closure (Stage 1324)

Milestone 2 of the closure programme (1322--1326), verdict NEW
in the closure map. Stage 1256's principal theorem takes a
named set `Good` of states, contained in the Stage 1254
invariant domain and closed under one derived step, as a
supplied hypothesis: successor adequacy (Stage 1254's flagged
clause `hadequate'`), labour consistency at successor hours,
distribution endpoints and return-regime persistence (Stages
1251, 1255) have no preservation proofs, so no landed stage
shows the whole domain is good. This stage does not force
every feasible or domain state to be viable. It characterises
exactly the states from which successor closure holds: the
viability kernel, defined as the union of all Stage 1256 good
sets, hence the maximal successor-closed subset of the domain.
Existence from a kernel state then needs no supplied good set
(Stage 1256 applied at the kernel itself), which is the input
Stage 1326 consumes. The whole domain is good if and only if
it is contained in the kernel, and at the Stage 1256
stationary witness parameters that containment is false: the
domain contains a zero-hours state at which no derived regime
exists, because the regime requires positive aggregate labour
equal to the stored-hours aggregate. Feasible is not viable,
and domain membership is not viability; the kernel is a
proper restriction, characterised here rather than assumed.

**Results.**

* `PredecessorSet`, `predecessorSet_mono`,
  `goodStates_iff_subset_predecessor`: the one-step operator
  sending a set `S` to the domain states carrying a derived
  selection in the Stage 1255 regime and a derived successor
  in `S`. A set is Stage 1256 good if and only if it is a
  post-fixed point of this operator.
* `SuccessorViabilityKernel`, `mem_kernel_iff`,
  `kernel_good`, `kernel_maximal`,
  `subset_kernel_of_postfixed`: the kernel is the union of
  all good sets; it is itself good, it contains every good
  set, and every post-fixed point is contained in it
  (coinduction). It is the maximal successor-closed subset
  of the domain, by construction and by proof, not by a
  supplied choice of `Good`.
* `kernel_eq_predecessor`, `mem_kernel_iff_successor`: the
  kernel is the greatest fixed point of the predecessor
  operator; kernel membership is one regime step to a kernel
  successor from a domain state.
* `mem_kernel_iff_path`: kernel membership is exactly the
  existence of an infinite derived path -- domain membership,
  Stage 1255 regime and `Step'` at every date -- from the
  state. Viability here means an infinite successor chain in
  the regime, nothing weaker and nothing stronger.
* `kernel_subset_domain`, `kernel_labour_pos`,
  `kernel_floors`, `kernel_viability_slack`: kernel states
  are domain states, have positive stored-hours aggregate
  labour (a necessary condition the domain alone does not
  impose), sit above the Stage 1254 capacity, cash and
  reserve floors, and carry non-negative Stage 1246 viability
  slack under the Stage 1252 budget identification, via Stage
  1254 `terminal_floor`.
* `KernelApprox`, `approx_succ_subset`, `approx_antitone`,
  `kernel_subset_approx`: finite-horizon approximants,
  iterates of the predecessor operator from the domain,
  shrink with the horizon and all contain the kernel. The
  converse -- membership in every approximant implies kernel
  membership -- is not claimed: it needs a compactness or
  finite-branching argument (Stages 1325, 1327), and the
  approximants are recorded as outer approximations only.
* `whole_domain_good_iff_subset_kernel`,
  `whole_domain_good_iff_kernel_eq_domain`: whole-domain
  successor closure holds if and only if the domain is
  contained in the kernel, if and only if kernel and domain
  coincide. This is the exact form of the Stage 1256 remnant.
* `WholeDomainClosureClauses`,
  `kernel_eq_domain_of_clauses`,
  `regime_everywhere_of_kernel_eq_domain`: the clauses whose
  proof would give whole-domain closure, named as supplied
  hypotheses, not hidden: a derived regime at every domain
  state (labour consistency, distribution endpoints and
  regime persistence bundled in the Stage 1255 fields), and a
  domain successor for every regime selection at a domain
  state (successor adequacy and the remaining Stage 1254
  persistence clauses bundled in successor domain membership;
  Stage 1254 `successor_preserves_domain` proves every clause
  of that membership except successor adequacy, at its named
  investment, solvency and governance conditions). Neither
  clause is proved here; the first is false at the witness
  parameters, by the NEGATIVE below.
* `equilibrium_from_kernel`: from a kernel state, Stage 1256
  equilibria at every finite horizon and the infinite path
  with per-date consistency and clearing, with the supplied
  good set eliminated -- the kernel is the good set. This is
  the characterised-domain input to Stage 1326.
* `kernel_nonempty_witness`: the kernel is inhabited
  somewhere: at the Stage 1256 stationary witness economy a
  state with unit goods and compute stocks lies in the
  kernel and in the domain. Non-vacuity is inherited from
  Stage 1256 `equilibrium_witness`, cited, not reproved.

**NEGATIVE.**

* `zeroHoursState`, `zeroHours_in_domain`,
  `zeroHours_no_regime`, `zeroHours_not_mem_kernel`,
  `feasible_not_viable_kernel`: feasible is not viable, and
  domain is not viable. The Stage 1255 witness state with
  hours set to zero lies in the Stage 1254 invariant domain
  at the Stage 1256 stationary parameters (adequacy holds
  with equality to spare: firm demand at zero labour is
  zero), its projection is Stage 1238 feasible at the derived
  truncation, yet no derived selection at it satisfies the
  Stage 1255 regime -- positive labour cannot equal the
  zero stored-hours aggregate -- so it is outside the kernel,
  the whole domain is not good, the kernel is a proper
  subset of the domain, and the closure clauses fail, all at
  the same explicit parameters. Whole-domain closure is
  therefore false in general, not merely unproved: any
  successor-closure theorem must restrict the domain (for
  instance by positive hours) or start from the kernel.
  `not_mem_kernel_of_zero_hours` is the general form: zero
  stored hours at every household type excludes kernel
  membership at any parameters, menu and bounds.
* `zeroHours_approx`: the zero-hours state lies in the
  zeroth approximant (the domain) and outside the first, so
  the approximants shrink strictly at the first step at the
  witness parameters; finite-horizon viability is already a
  proper restriction at horizon one.

**Built on.** Stage 1256 (`GoodStates`, `Step'`,
`EndogenousEquilibrium`, `endogenous_equilibrium_exists`,
`equilibrium_witness`, `stationaryParams`), Stage 1254
(`InvariantStates`, `Adequate`, `labourOf`, `DomainBounds`,
`truncationOf`, `terminal_floor`,
`successor_preserves_domain` cited for the clause split),
Stage 1255 (`DerivedSelection`, `DerivedRegime`,
`witnessState`, `witnessMenu`, `witnessBounds`), Stage 1246
(`viabilitySlack`), Stage 1238 (`FeasibleStates`, through
Stage 1254 `truncation_derived`). Signatures read from the
landed sources; originals imported, nothing copied except the
zero-hours variant of the witness state, constructed
explicitly so its fields are definitional.

**Status: PARTIAL.** The kernel characterisation, maximality,
fixed-point and path forms, approximants, whole-domain
criterion, named closure clauses, kernel existence and the
feasible-not-viable NEGATIVE are proved here from the landed
definitions. What remains supplied or open: the closure
clauses themselves at any parameters where they might hold
(successor adequacy, successor labour consistency and regime
persistence still have no preservation proofs, and the regime
clause is false on the unmodified Stage 1254 domain);
whether a strengthened domain -- positive hours, adequacy
with margin, regime inequalities as domain clauses -- is
successor-closed; the approximant converse (compactness,
Stages 1325/1327); the port to Stage 1317's canonical state
and Stage 1322's admissible domain, which are drafts not yet
in the landed tree, so this stage is stated on the Stage
1254/1256 endogenous state; and finite-horizon existence
from the kernel as a headline theorem (Stage 1326, fed by
`equilibrium_from_kernel`). Draft, not yet compiled; CI is
the first compiler. Manifest, lakefile and axiom-log entries
follow CI confirmation.

**Not claimed.** That every feasible or domain state is
viable or in the kernel -- disproved at the witness
parameters; that the kernel is nonempty at general
parameters, or characterised by finitely many inequalities;
uniqueness of successor, selection or path; price discovery
away from unit cost; any number about a real economy.
-/

noncomputable section

namespace WholeDomainSuccessorClosure

open Finset
open DynamicComputeEquilibriumState
open EndogenousDateConsistency

variable {I κ J P : Type*} [Fintype I] [DecidableEq I] [Fintype κ]
  [Fintype J] [DecidableEq J] [Nonempty I] [Nonempty J]

/-- The one-step predecessor operator: domain states carrying
a derived selection in the Stage 1255 regime whose derived
successor lies in `S`. Successor closure is a fixed-point
property of this operator; Stage 1256 goodness is the
post-fixed-point property, proved below. -/
def PredecessorSet (par : ComputeEquilibriumParams I κ J)
    (menu : GovernanceFeedbackAndAmendment.GovernanceMenu I)
    (b : InvariantDomainAndTruncation.DomainBounds)
    (S : Set (ESCBookBudgetDynamics.EndogenousState I P J)) :
    Set (ESCBookBudgetDynamics.EndogenousState I P J) :=
  {s | s ∈ InvariantDomainAndTruncation.InvariantStates par menu b ∧
    ∃ (sel : DerivedSelection J)
      (s' : ESCBookBudgetDynamics.EndogenousState I P J),
      DerivedRegime par b s sel ∧
      EndogenousFiniteHorizonExistence.Step' par sel s s' ∧
      s' ∈ S}

#print axioms WholeDomainSuccessorClosure.PredecessorSet

/-- The successor viability kernel: the union of all Stage
1256 good sets. No good set is supplied or chosen; the kernel
collects every state that lies in some successor-closed
subset of the domain. Maximality and goodness are theorems
below, and the NEGATIVE shows the inclusion in the domain can
be proper, so this is a characterisation, not a relabelling
of the domain. -/
def SuccessorViabilityKernel (par : ComputeEquilibriumParams I κ J)
    (menu : GovernanceFeedbackAndAmendment.GovernanceMenu I)
    (b : InvariantDomainAndTruncation.DomainBounds) :
    Set (ESCBookBudgetDynamics.EndogenousState I P J) :=
  ⋃₀ {S | EndogenousFiniteHorizonExistence.GoodStates par menu b S}

#print axioms WholeDomainSuccessorClosure.SuccessorViabilityKernel

/-- Finite-horizon approximants to the kernel: iterates of
the predecessor operator starting from the whole domain.
Membership in the `n`-th approximant is viability for `n`
derived steps inside the domain. The approximants shrink and
contain the kernel; the converse inclusion for the
intersection is not claimed without compactness. -/
def KernelApprox (par : ComputeEquilibriumParams I κ J)
    (menu : GovernanceFeedbackAndAmendment.GovernanceMenu I)
    (b : InvariantDomainAndTruncation.DomainBounds) (n : ℕ) :
    Set (ESCBookBudgetDynamics.EndogenousState I P J) :=
  (PredecessorSet par menu b)^[n]
    (InvariantDomainAndTruncation.InvariantStates par menu b)

#print axioms WholeDomainSuccessorClosure.KernelApprox

/-- The named clauses whose proof would give whole-domain
successor closure, stated as supplied hypotheses. The first
bundles labour consistency, distribution endpoints and regime
persistence at every domain state, in the Stage 1255 regime
fields; it is false on the unmodified Stage 1254 domain at
the witness parameters (zero hours). The second bundles
successor adequacy with the remaining persistence clauses in
successor domain membership; Stage 1254
`successor_preserves_domain` discharges every clause of that
membership except successor adequacy, at named investment,
solvency and governance conditions, so successor adequacy is
the irreducible supplied part. Neither field is proved in
this stage. Each field carries its own type on its own
line. -/
structure WholeDomainClosureClauses
    (par : ComputeEquilibriumParams I κ J)
    (menu : GovernanceFeedbackAndAmendment.GovernanceMenu I)
    (b : InvariantDomainAndTruncation.DomainBounds) : Prop where
  regime_at_every_domain_state :
    ∀ (s : ESCBookBudgetDynamics.EndogenousState I P J),
      s ∈ InvariantDomainAndTruncation.InvariantStates par menu b →
      ∃ sel : DerivedSelection J, DerivedRegime par b s sel
  successor_stays_in_domain :
    ∀ (s : ESCBookBudgetDynamics.EndogenousState I P J),
      s ∈ InvariantDomainAndTruncation.InvariantStates par menu b →
      ∀ sel : DerivedSelection J, DerivedRegime par b s sel →
      ∃ s' : ESCBookBudgetDynamics.EndogenousState I P J,
        EndogenousFiniteHorizonExistence.Step' par sel s s' ∧
        s' ∈ InvariantDomainAndTruncation.InvariantStates par menu b

#print axioms WholeDomainSuccessorClosure.WholeDomainClosureClauses

omit [DecidableEq J] [Nonempty I] in
/-- The predecessor operator is monotone: a larger successor
set allows at least the same predecessors. -/
theorem predecessorSet_mono (par : ComputeEquilibriumParams I κ J)
    (menu : GovernanceFeedbackAndAmendment.GovernanceMenu I)
    (b : InvariantDomainAndTruncation.DomainBounds)
    {S T : Set (ESCBookBudgetDynamics.EndogenousState I P J)}
    (hST : S ⊆ T) :
    PredecessorSet par menu b S ⊆ PredecessorSet par menu b T := by
  intro s hs
  obtain ⟨hdom, sel, s', hr, hstep, hs'⟩ := hs
  exact ⟨hdom, sel, s', hr, hstep, hST hs'⟩

#print axioms WholeDomainSuccessorClosure.predecessorSet_mono

omit [DecidableEq J] [Nonempty I] in
/-- Stage 1256 goodness is the post-fixed-point property of
the predecessor operator, clause for clause. -/
theorem goodStates_iff_subset_predecessor
    (par : ComputeEquilibriumParams I κ J)
    (menu : GovernanceFeedbackAndAmendment.GovernanceMenu I)
    (b : InvariantDomainAndTruncation.DomainBounds)
    (S : Set (ESCBookBudgetDynamics.EndogenousState I P J)) :
    EndogenousFiniteHorizonExistence.GoodStates par menu b S ↔
      S ⊆ PredecessorSet par menu b S := by
  constructor
  · intro hgood s hs
    obtain ⟨hdom, sel, s', hr, hstep, hs'⟩ := hgood s hs
    exact ⟨hdom, sel, s', hr, hstep, hs'⟩
  · intro hsub s hs
    obtain ⟨hdom, sel, s', hr, hstep, hs'⟩ := hsub hs
    exact ⟨hdom, sel, s', hr, hstep, hs'⟩

#print axioms
  WholeDomainSuccessorClosure.goodStates_iff_subset_predecessor

omit [DecidableEq J] [Nonempty I] in
/-- Kernel membership, unfolded: some good set contains the
state. The good set is existentially quantified over, never
supplied as a hypothesis of the characterisation. -/
theorem mem_kernel_iff (par : ComputeEquilibriumParams I κ J)
    (menu : GovernanceFeedbackAndAmendment.GovernanceMenu I)
    (b : InvariantDomainAndTruncation.DomainBounds)
    (s : ESCBookBudgetDynamics.EndogenousState I P J) :
    s ∈ SuccessorViabilityKernel par menu b ↔
      ∃ S : Set (ESCBookBudgetDynamics.EndogenousState I P J),
        EndogenousFiniteHorizonExistence.GoodStates par menu b S ∧
        s ∈ S := by
  constructor
  · intro hs
    obtain ⟨S, hS, hsS⟩ := hs
    exact ⟨S, hS, hsS⟩
  · intro hs
    obtain ⟨S, hS, hsS⟩ := hs
    exact ⟨S, hS, hsS⟩

#print axioms WholeDomainSuccessorClosure.mem_kernel_iff

omit [DecidableEq J] [Nonempty I] in
/-- **The kernel is good.** Every kernel state lies in some
good set, whose regime selection and successor serve it, and
the successor is again in that good set, hence in the kernel.
The supplied good set of Stage 1256 is replaced by a
constructed one. -/
theorem kernel_good (par : ComputeEquilibriumParams I κ J)
    (menu : GovernanceFeedbackAndAmendment.GovernanceMenu I)
    (b : InvariantDomainAndTruncation.DomainBounds) :
    EndogenousFiniteHorizonExistence.GoodStates (P := P) par menu b
      (SuccessorViabilityKernel (P := P) par menu b) := by
  intro s hs
  obtain ⟨S, hS, hsS⟩ := hs
  obtain ⟨hdom, sel, s', hr, hstep, hs'⟩ := hS s hsS
  exact ⟨hdom, sel, s', hr, hstep, ⟨S, hS, hs'⟩⟩

#print axioms WholeDomainSuccessorClosure.kernel_good

omit [DecidableEq J] [Nonempty I] in
/-- **Maximality.** Every good set is contained in the
kernel: the kernel is the largest successor-closed subset of
the domain, and any supplied Stage 1256 good set is a subset
of it, so nothing is lost by passing to the kernel. -/
theorem kernel_maximal (par : ComputeEquilibriumParams I κ J)
    (menu : GovernanceFeedbackAndAmendment.GovernanceMenu I)
    (b : InvariantDomainAndTruncation.DomainBounds)
    (S : Set (ESCBookBudgetDynamics.EndogenousState I P J))
    (hS : EndogenousFiniteHorizonExistence.GoodStates par menu b S) :
    S ⊆ SuccessorViabilityKernel par menu b := by
  intro s hs
  exact ⟨S, hS, hs⟩

#print axioms WholeDomainSuccessorClosure.kernel_maximal

omit [DecidableEq J] [Nonempty I] in
/-- Coinduction: every post-fixed point of the predecessor
operator is contained in the kernel. To show a set of states
viable it suffices to show each of its states steps, in the
regime, back into the set. -/
theorem subset_kernel_of_postfixed
    (par : ComputeEquilibriumParams I κ J)
    (menu : GovernanceFeedbackAndAmendment.GovernanceMenu I)
    (b : InvariantDomainAndTruncation.DomainBounds)
    (S : Set (ESCBookBudgetDynamics.EndogenousState I P J))
    (hS : S ⊆ PredecessorSet par menu b S) :
    S ⊆ SuccessorViabilityKernel par menu b :=
  kernel_maximal par menu b S
    ((goodStates_iff_subset_predecessor par menu b S).2 hS)

#print axioms WholeDomainSuccessorClosure.subset_kernel_of_postfixed

omit [DecidableEq J] [Nonempty I] in
/-- Kernel states are domain states: the kernel restricts
the Stage 1254 domain, it does not extend it. -/
theorem kernel_subset_domain (par : ComputeEquilibriumParams I κ J)
    (menu : GovernanceFeedbackAndAmendment.GovernanceMenu I)
    (b : InvariantDomainAndTruncation.DomainBounds) :
    SuccessorViabilityKernel (P := P) par menu b ⊆
      InvariantDomainAndTruncation.InvariantStates (P := P)
        par menu b := by
  intro s hs
  exact (kernel_good par menu b s hs).1

#print axioms WholeDomainSuccessorClosure.kernel_subset_domain

omit [DecidableEq J] [Nonempty I] in
/-- **The kernel is the greatest fixed point** of the
predecessor operator: it equals its own predecessor set, and
by coinduction every post-fixed point is contained in it.
Successor closure is thereby characterised without reference
to any supplied good set. -/
theorem kernel_eq_predecessor (par : ComputeEquilibriumParams I κ J)
    (menu : GovernanceFeedbackAndAmendment.GovernanceMenu I)
    (b : InvariantDomainAndTruncation.DomainBounds) :
    SuccessorViabilityKernel (P := P) par menu b =
      PredecessorSet (P := P) par menu b
        (SuccessorViabilityKernel (P := P) par menu b) := by
  apply Set.Subset.antisymm
  · exact (goodStates_iff_subset_predecessor par menu b
      (SuccessorViabilityKernel par menu b)).1
      (kernel_good par menu b)
  · apply subset_kernel_of_postfixed
    apply predecessorSet_mono
    exact (goodStates_iff_subset_predecessor par menu b
      (SuccessorViabilityKernel par menu b)).1
      (kernel_good par menu b)

#print axioms WholeDomainSuccessorClosure.kernel_eq_predecessor

omit [DecidableEq J] [Nonempty I] in
/-- One-step characterisation: a state is in the kernel if
and only if it is a domain state with a regime selection
stepping to a kernel state. The reverse direction is
coinduction at the singleton joined to the kernel. -/
theorem mem_kernel_iff_successor
    (par : ComputeEquilibriumParams I κ J)
    (menu : GovernanceFeedbackAndAmendment.GovernanceMenu I)
    (b : InvariantDomainAndTruncation.DomainBounds)
    (s : ESCBookBudgetDynamics.EndogenousState I P J) :
    s ∈ SuccessorViabilityKernel par menu b ↔
      s ∈ InvariantDomainAndTruncation.InvariantStates par menu b ∧
      ∃ (sel : DerivedSelection J)
        (s' : ESCBookBudgetDynamics.EndogenousState I P J),
        DerivedRegime par b s sel ∧
        EndogenousFiniteHorizonExistence.Step' par sel s s' ∧
        s' ∈ SuccessorViabilityKernel par menu b := by
  constructor
  · intro hs
    exact kernel_good par menu b s hs
  · intro hs
    obtain ⟨hdom, sel, s', hr, hstep, hs'⟩ := hs
    have hpost : {s} ∪ SuccessorViabilityKernel par menu b ⊆
        PredecessorSet par menu b
          ({s} ∪ SuccessorViabilityKernel par menu b) := by
      intro x hx
      rcases hx with hx | hx
      · rw [Set.mem_singleton_iff] at hx
        subst hx
        exact ⟨hdom, sel, s', hr, hstep, Or.inr hs'⟩
      · obtain ⟨hxdom, xsel, x', hxr, hxstep, hx'⟩ :=
          kernel_good par menu b x hx
        exact ⟨hxdom, xsel, x', hxr, hxstep, Or.inr hx'⟩
    exact subset_kernel_of_postfixed par menu b
      ({s} ∪ SuccessorViabilityKernel par menu b) hpost
      (Or.inl (Set.mem_singleton s))

#print axioms WholeDomainSuccessorClosure.mem_kernel_iff_successor

omit [DecidableEq J] [Nonempty I] in
/-- **Path characterisation.** Kernel membership is exactly
an infinite derived path from the state: domain membership,
the Stage 1255 regime and a derived step at every date. The
forward direction is recursion on kernel goodness, as in
Stage 1256; the reverse direction is coinduction at the
range of the path. Viability is infinite successor closure,
stated without a supplied good set. -/
theorem mem_kernel_iff_path (par : ComputeEquilibriumParams I κ J)
    (menu : GovernanceFeedbackAndAmendment.GovernanceMenu I)
    (b : InvariantDomainAndTruncation.DomainBounds)
    (s : ESCBookBudgetDynamics.EndogenousState I P J) :
    s ∈ SuccessorViabilityKernel par menu b ↔
      ∃ (state : ℕ →
          ESCBookBudgetDynamics.EndogenousState I P J)
        (sel : ℕ → DerivedSelection J),
        state 0 = s ∧
        ∀ t : ℕ,
          state t ∈
            InvariantDomainAndTruncation.InvariantStates par menu b ∧
          DerivedRegime par b (state t) (sel t) ∧
          EndogenousFiniteHorizonExistence.Step' par (sel t)
            (state t) (state (t + 1)) := by
  constructor
  · intro hs
    have hnext : ∀ x : SuccessorViabilityKernel (P := P) par menu b,
        ∃ (sel : DerivedSelection J)
          (x' : SuccessorViabilityKernel (P := P) par menu b),
          DerivedRegime par b x.1 sel ∧
          EndogenousFiniteHorizonExistence.Step' par sel x.1 x'.1 := by
      intro x
      obtain ⟨-, sel, x', hr, hstep, hx'⟩ :=
        kernel_good par menu b x.1 x.2
      exact ⟨sel, ⟨x', hx'⟩, hr, hstep⟩
    choose selOf nextOf hsel using hnext
    set σ : ℕ → SuccessorViabilityKernel (P := P) par menu b :=
      fun t => nextOf^[t] ⟨s, hs⟩ with hσ
    have hσsucc : ∀ t : ℕ, σ (t + 1) = nextOf (σ t) := by
      intro t
      show nextOf^[t + 1] ⟨s, hs⟩ = nextOf (nextOf^[t] ⟨s, hs⟩)
      rw [Function.iterate_succ_apply']
    refine ⟨fun t => (σ t).1, fun t => selOf (σ t), rfl,
      fun t => ⟨(kernel_good par menu b (σ t).1 (σ t).2).1,
        (hsel (σ t)).1, ?_⟩⟩
    show EndogenousFiniteHorizonExistence.Step' par (selOf (σ t))
      (σ t).1 (σ (t + 1)).1
    rw [hσsucc t]
    exact (hsel (σ t)).2
  · intro hs
    obtain ⟨state, sel, hstate0, hpath⟩ := hs
    have hgood : EndogenousFiniteHorizonExistence.GoodStates
        par menu b (Set.range state) := by
      intro x hx
      obtain ⟨t, rfl⟩ := hx
      exact ⟨(hpath t).1, sel t, state (t + 1), (hpath t).2.1,
        (hpath t).2.2, ⟨t + 1, rfl⟩⟩
    rw [← hstate0]
    exact kernel_maximal par menu b (Set.range state) hgood
      ⟨0, rfl⟩

#print axioms WholeDomainSuccessorClosure.mem_kernel_iff_path

omit [DecidableEq J] [Nonempty I] in
/-- A necessary condition the domain does not impose: kernel
states have positive stored-hours aggregate labour, since the
regime's positive labour equals that aggregate. Zero-hours
domain states are therefore outside the kernel, which is the
mechanism of the NEGATIVE below. -/
theorem kernel_labour_pos (par : ComputeEquilibriumParams I κ J)
    (menu : GovernanceFeedbackAndAmendment.GovernanceMenu I)
    (b : InvariantDomainAndTruncation.DomainBounds)
    (s : ESCBookBudgetDynamics.EndogenousState I P J)
    (hs : s ∈ SuccessorViabilityKernel par menu b) :
    0 < InvariantDomainAndTruncation.labourOf par s := by
  obtain ⟨-, sel, -, hr, -, -⟩ := kernel_good par menu b s hs
  unfold InvariantDomainAndTruncation.labourOf
  rw [← hr.hLeq]
  exact hr.hLpos

#print axioms WholeDomainSuccessorClosure.kernel_labour_pos

omit [DecidableEq J] [Nonempty I] in
/-- Kernel states sit above the Stage 1254 viability floor:
compute capacity, cash and reserve floors, reserve inside
cash, non-negative escrow. -/
theorem kernel_floors (par : ComputeEquilibriumParams I κ J)
    (menu : GovernanceFeedbackAndAmendment.GovernanceMenu I)
    (b : InvariantDomainAndTruncation.DomainBounds)
    (s : ESCBookBudgetDynamics.EndogenousState I P J)
    (hs : s ∈ SuccessorViabilityKernel par menu b) :
    b.Kcmin ≤ s.Kc ∧
    b.cashMin ≤ s.stocks.cash ∧
    b.reserveMin ≤ s.stocks.reserve ∧
    s.stocks.reserve ≤ s.stocks.cash ∧
    0 ≤ s.stocks.escrow := by
  obtain ⟨-, -, hKcmin, -, -, -, hcash, hres, hresle, hesc, -,
    -, -, -, -⟩ := kernel_subset_domain par menu b hs
  exact ⟨hKcmin, hcash, hres, hresle, hesc⟩

#print axioms WholeDomainSuccessorClosure.kernel_floors

omit [DecidableEq J] [Nonempty I] in
/-- Kernel states carry non-negative Stage 1246 viability
slack at any date where the budget path is identified with
the dated stocks, by Stage 1254 `terminal_floor`. Successor
viability and budget viability meet on the kernel; neither
is asserted for arbitrary domain states. -/
theorem kernel_viability_slack (par : ComputeEquilibriumParams I κ J)
    (menu : GovernanceFeedbackAndAmendment.GovernanceMenu I)
    (b : InvariantDomainAndTruncation.DomainBounds)
    (s : ESCBookBudgetDynamics.EndogenousState I P J)
    (hs : s ∈ SuccessorViabilityKernel par menu b)
    (hcashMin0 : 0 ≤ b.cashMin) (t : ℕ)
    (hcash : s.budget.cash0
        + ∑ u ∈ Finset.range t, s.budget.net u = s.stocks.cash)
    (hres : s.budget.reserve t = s.stocks.reserve) :
    0 ≤ ComputeEquilibriumViability.viabilitySlack s.budget t :=
  (InvariantDomainAndTruncation.terminal_floor par menu b s
    (kernel_subset_domain par menu b hs) hcashMin0 t hcash
    hres).2.2.2.2.1

#print axioms WholeDomainSuccessorClosure.kernel_viability_slack

omit [DecidableEq J] [Nonempty I] in
/-- The zeroth approximant is the domain itself. -/
theorem approx_zero (par : ComputeEquilibriumParams I κ J)
    (menu : GovernanceFeedbackAndAmendment.GovernanceMenu I)
    (b : InvariantDomainAndTruncation.DomainBounds) :
    KernelApprox (P := P) par menu b 0 =
      InvariantDomainAndTruncation.InvariantStates (P := P)
        par menu b :=
  rfl

#print axioms WholeDomainSuccessorClosure.approx_zero

omit [DecidableEq J] [Nonempty I] in
/-- Each approximant is the predecessor set of the previous
one. -/
theorem approx_succ (par : ComputeEquilibriumParams I κ J)
    (menu : GovernanceFeedbackAndAmendment.GovernanceMenu I)
    (b : InvariantDomainAndTruncation.DomainBounds) (n : ℕ) :
    KernelApprox (P := P) par menu b (n + 1) =
      PredecessorSet (P := P) par menu b
        (KernelApprox (P := P) par menu b n) := by
  unfold KernelApprox
  rw [Function.iterate_succ_apply']

#print axioms WholeDomainSuccessorClosure.approx_succ

omit [DecidableEq J] [Nonempty I] in
/-- Predecessors are domain states, whatever the successor
set: the operator never leaves the domain. -/
theorem predecessor_subset_domain
    (par : ComputeEquilibriumParams I κ J)
    (menu : GovernanceFeedbackAndAmendment.GovernanceMenu I)
    (b : InvariantDomainAndTruncation.DomainBounds)
    (S : Set (ESCBookBudgetDynamics.EndogenousState I P J)) :
    PredecessorSet par menu b S ⊆
      InvariantDomainAndTruncation.InvariantStates par menu b := by
  intro s hs
  exact hs.1

#print axioms WholeDomainSuccessorClosure.predecessor_subset_domain

omit [DecidableEq J] [Nonempty I] in
/-- Approximants shrink at every step: viability for one
more derived step is a stronger condition. -/
theorem approx_succ_subset (par : ComputeEquilibriumParams I κ J)
    (menu : GovernanceFeedbackAndAmendment.GovernanceMenu I)
    (b : InvariantDomainAndTruncation.DomainBounds) (n : ℕ) :
    KernelApprox (P := P) par menu b (n + 1) ⊆
      KernelApprox (P := P) par menu b n := by
  induction n with
  | zero =>
    rw [approx_succ, approx_zero]
    exact predecessor_subset_domain par menu b
      (KernelApprox par menu b 0)
  | succ n ih =>
    calc KernelApprox par menu b (n + 1 + 1)
        = PredecessorSet par menu b
            (KernelApprox par menu b (n + 1)) :=
          approx_succ par menu b (n + 1)
      _ ⊆ PredecessorSet par menu b (KernelApprox par menu b n) :=
          predecessorSet_mono par menu b ih
      _ = KernelApprox par menu b (n + 1) :=
          (approx_succ par menu b n).symm

#print axioms WholeDomainSuccessorClosure.approx_succ_subset

omit [DecidableEq J] [Nonempty I] in
/-- Approximants are antitone in the horizon. -/
theorem approx_antitone (par : ComputeEquilibriumParams I κ J)
    (menu : GovernanceFeedbackAndAmendment.GovernanceMenu I)
    (b : InvariantDomainAndTruncation.DomainBounds)
    {m n : ℕ} (hmn : m ≤ n) :
    KernelApprox (P := P) par menu b n ⊆
      KernelApprox (P := P) par menu b m := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hmn
  induction k with
  | zero => exact Set.Subset.refl _
  | succ k ih =>
    exact Set.Subset.trans
      (approx_succ_subset par menu b (m + k))
      (ih (Nat.le_add_right m k))

#print axioms WholeDomainSuccessorClosure.approx_antitone

omit [DecidableEq J] [Nonempty I] in
/-- The kernel lies inside every approximant: infinite
viability implies viability at every finite horizon. The
converse is the compactness question of Stages 1325/1327
and is not claimed. -/
theorem kernel_subset_approx (par : ComputeEquilibriumParams I κ J)
    (menu : GovernanceFeedbackAndAmendment.GovernanceMenu I)
    (b : InvariantDomainAndTruncation.DomainBounds) (n : ℕ) :
    SuccessorViabilityKernel (P := P) par menu b ⊆
      KernelApprox (P := P) par menu b n := by
  induction n with
  | zero =>
    rw [approx_zero]
    exact kernel_subset_domain par menu b
  | succ n ih =>
    rw [approx_succ, kernel_eq_predecessor]
    exact predecessorSet_mono par menu b ih

#print axioms WholeDomainSuccessorClosure.kernel_subset_approx

omit [DecidableEq J] [Nonempty I] in
/-- **Whole-domain closure, exact criterion.** The whole
Stage 1254 domain is Stage 1256 good if and only if it is
contained in the kernel. The Stage 1256 remnant is thereby
neither assumed nor hidden: it is this containment, and the
NEGATIVE shows it fails at the witness parameters. -/
theorem whole_domain_good_iff_subset_kernel
    (par : ComputeEquilibriumParams I κ J)
    (menu : GovernanceFeedbackAndAmendment.GovernanceMenu I)
    (b : InvariantDomainAndTruncation.DomainBounds) :
    EndogenousFiniteHorizonExistence.GoodStates (P := P) par menu b
        (InvariantDomainAndTruncation.InvariantStates (P := P)
          par menu b) ↔
      InvariantDomainAndTruncation.InvariantStates (P := P)
          par menu b ⊆
        SuccessorViabilityKernel (P := P) par menu b := by
  constructor
  · intro hgood
    exact kernel_maximal par menu b _ hgood
  · intro hsub
    have heq : InvariantDomainAndTruncation.InvariantStates
        (P := P) par menu b =
        SuccessorViabilityKernel (P := P) par menu b :=
      Set.Subset.antisymm hsub (kernel_subset_domain par menu b)
    rw [heq]
    exact kernel_good par menu b

#print axioms
  WholeDomainSuccessorClosure.whole_domain_good_iff_subset_kernel

omit [DecidableEq J] [Nonempty I] in
/-- Whole-domain closure holds if and only if kernel and
domain coincide: closure of the whole domain and maximality
of the kernel leave no room between them. -/
theorem whole_domain_good_iff_kernel_eq_domain
    (par : ComputeEquilibriumParams I κ J)
    (menu : GovernanceFeedbackAndAmendment.GovernanceMenu I)
    (b : InvariantDomainAndTruncation.DomainBounds) :
    EndogenousFiniteHorizonExistence.GoodStates (P := P) par menu b
        (InvariantDomainAndTruncation.InvariantStates (P := P)
          par menu b) ↔
      SuccessorViabilityKernel (P := P) par menu b =
        InvariantDomainAndTruncation.InvariantStates (P := P)
          par menu b := by
  constructor
  · intro hgood
    exact Set.Subset.antisymm (kernel_subset_domain par menu b)
      (kernel_maximal par menu b _ hgood)
  · intro heq
    rw [← heq]
    exact kernel_good par menu b

#print axioms
  WholeDomainSuccessorClosure.whole_domain_good_iff_kernel_eq_domain

omit [DecidableEq J] [Nonempty I] in
/-- The named closure clauses suffice for whole-domain
closure. The clauses are supplied hypotheses here; proving
them at strengthened domain definitions is the remaining
work, and the regime clause is false on the unmodified
domain at the witness parameters. -/
theorem kernel_eq_domain_of_clauses
    (par : ComputeEquilibriumParams I κ J)
    (menu : GovernanceFeedbackAndAmendment.GovernanceMenu I)
    (b : InvariantDomainAndTruncation.DomainBounds)
    (hclauses : WholeDomainClosureClauses (P := P) par menu b) :
    SuccessorViabilityKernel (P := P) par menu b =
      InvariantDomainAndTruncation.InvariantStates (P := P)
        par menu b := by
  apply (whole_domain_good_iff_kernel_eq_domain par menu b).1
  intro s hs
  obtain ⟨sel, hr⟩ := hclauses.regime_at_every_domain_state s hs
  obtain ⟨s', hstep, hs'⟩ :=
    hclauses.successor_stays_in_domain s hs sel hr
  exact ⟨hs, sel, s', hr, hstep, hs'⟩

#print axioms WholeDomainSuccessorClosure.kernel_eq_domain_of_clauses

omit [DecidableEq J] [Nonempty I] in
/-- Conversely, if kernel and domain coincide then a derived
regime exists at every domain state: the regime clause is
necessary for whole-domain closure, so its failure at zero
hours is a genuine obstruction, not an artefact of the
sufficient package. -/
theorem regime_everywhere_of_kernel_eq_domain
    (par : ComputeEquilibriumParams I κ J)
    (menu : GovernanceFeedbackAndAmendment.GovernanceMenu I)
    (b : InvariantDomainAndTruncation.DomainBounds)
    (heq : SuccessorViabilityKernel (P := P) par menu b =
      InvariantDomainAndTruncation.InvariantStates (P := P)
        par menu b)
    (s : ESCBookBudgetDynamics.EndogenousState I P J)
    (hs : s ∈
      InvariantDomainAndTruncation.InvariantStates par menu b) :
    ∃ sel : DerivedSelection J, DerivedRegime par b s sel := by
  have hsk : s ∈ SuccessorViabilityKernel par menu b := by
    rw [heq]
    exact hs
  obtain ⟨-, sel, -, hr, -, -⟩ := kernel_good par menu b s hsk
  exact ⟨sel, hr⟩

#print axioms
  WholeDomainSuccessorClosure.regime_everywhere_of_kernel_eq_domain

omit [DecidableEq J] [Nonempty I] in
/-- **Existence from the kernel, no supplied good set.**
Stage 1256 applied with the kernel as the good set: from a
kernel state, equilibria at every finite horizon and the
infinite path with per-date regime, literal consistency and
clearing at unit cost. This is the characterised-domain
existence Stage 1326 builds on; the hypothesis that remains
is kernel membership of the initial state, which the path
characterisation makes checkable in principle and the
witness shows inhabited somewhere. -/
theorem equilibrium_from_kernel
    (par : ComputeEquilibriumParams I κ J) (V : ParamsValid par)
    (menu : GovernanceFeedbackAndAmendment.GovernanceMenu I)
    (b : InvariantDomainAndTruncation.DomainBounds)
    (s0 : ESCBookBudgetDynamics.EndogenousState I P J)
    (hs0 : s0 ∈ SuccessorViabilityKernel par menu b)
    (hbK : 0 < b.Kmin) (hbKc : 0 ≤ b.Kcmin) :
    (∀ T : ℕ, ∃ eq :
        EndogenousFiniteHorizonExistence.EndogenousEquilibrium
          par menu b T,
      eq.state 0 = s0) ∧
    ∃ (state : ℕ →
        ESCBookBudgetDynamics.EndogenousState I P J)
      (sel : ℕ → DerivedSelection J),
      state 0 = s0 ∧
      ∀ t : ℕ,
        state t ∈
          InvariantDomainAndTruncation.InvariantStates par menu b ∧
        DerivedRegime par b (state t) (sel t) ∧
        FiniteHorizonComputeEquilibriumExistence.DateConsistency par
          (InvariantDomainAndTruncation.truncationOf par b)
          (ctxOf par (state t) (sel t))
          (state t).toDynamicState ∧
        ComputeMarketClearingMap.ClearingSelection par
          (InvariantDomainAndTruncation.truncationOf par b)
          (ctxOf par (state t) (sel t))
          (state t).toDynamicState
          (JointComputeFactorChoice.unitCost par.q par.a) ∧
        EndogenousFiniteHorizonExistence.Step' par (sel t)
          (state t) (state (t + 1)) :=
  EndogenousFiniteHorizonExistence.endogenous_equilibrium_exists
    (I := I) (κ := κ) (J := J) (P := P) par V menu b
    (SuccessorViabilityKernel (P := P) par menu b)
    (kernel_good par menu b) s0 hs0 hbK hbKc

#print axioms WholeDomainSuccessorClosure.equilibrium_from_kernel

omit [DecidableEq J] [Nonempty I] in
/-- Zero stored hours at every household type excludes kernel
membership at any parameters, menu and bounds: the regime's
positive labour would have to equal the zero aggregate. This
is the general obstruction behind the concrete NEGATIVE. -/
theorem not_mem_kernel_of_zero_hours
    (par : ComputeEquilibriumParams I κ J)
    (menu : GovernanceFeedbackAndAmendment.GovernanceMenu I)
    (b : InvariantDomainAndTruncation.DomainBounds)
    (s : ESCBookBudgetDynamics.EndogenousState I P J)
    (hℓ : ∀ i : I, s.ℓ i = 0) :
    s ∉ SuccessorViabilityKernel par menu b := by
  intro hs
  obtain ⟨-, sel, -, hr, -, -⟩ := kernel_good par menu b s hs
  have hL0 : sel.L = 0 := by
    rw [hr.hLeq]
    simp [hℓ]
  linarith [hr.hLpos]

#print axioms WholeDomainSuccessorClosure.not_mem_kernel_of_zero_hours

/-- The Stage 1255 witness state with hours set to zero:
unit goods and compute stocks, full ownership, zero
budget, book and dated stocks, at the witness constitution
and access regime. Constructed explicitly, field by field,
so every projection is definitional. -/
def zeroHoursState :
    ESCBookBudgetDynamics.EndogenousState (Fin 1) Unit (Fin 1) :=
  ⟨⟨1, 1, fun _ => 1, fun _ => 0,
      ⟨fun _ => 0, fun _ => 0, fun _ => 0, fun _ => 0, fun _ => 0,
        fun _ => 0, fun _ => 0, fun _ => 0, fun _ => 0, fun _ => 0,
        0, 0⟩,
      ⟨0, 1 / 2, 2 / 3, 1, 0, 0, 0, 0⟩,
      ⟨∅, ∅, 1 / 2, 0⟩,
      ⟨(), (), 0, 0, fun _ => [], fun _ => DisputeFinality.init⟩⟩,
    ⟨0, 0, 0, 0, fun _ => 1, [], DisputeFinality.init⟩⟩

#print axioms WholeDomainSuccessorClosure.zeroHoursState

/-- The zero-hours state lies in the Stage 1254 invariant
domain at the Stage 1256 stationary parameters. Adequacy is
the only clause needing computation: firm compute demand at
zero aggregate labour is zero, below the unit compute stock.
The domain imposes no positive-hours clause, which is
exactly the gap the kernel detects. -/
theorem zeroHours_in_domain :
    zeroHoursState ∈
      InvariantDomainAndTruncation.InvariantStates
        EndogenousFiniteHorizonExistence.stationaryParams
        witnessMenu witnessBounds := by
  have hucostVal : JointComputeFactorChoice.unitCost
      EndogenousFiniteHorizonExistence.stationaryParams.q
      EndogenousFiniteHorizonExistence.stationaryParams.a = 1 := by
    unfold JointComputeFactorChoice.unitCost
    simp [EndogenousFiniteHorizonExistence.stationaryParams]
  have hlabour : InvariantDomainAndTruncation.labourOf
      EndogenousFiniteHorizonExistence.stationaryParams
      zeroHoursState = 0 := by
    unfold InvariantDomainAndTruncation.labourOf
    simp [zeroHoursState]
  have hsimplex : VotedOwnership.Simplex zeroHoursState.x :=
    ⟨fun _ => by norm_num [zeroHoursState],
      by simp [zeroHoursState]⟩
  refine ⟨by norm_num [witnessBounds, zeroHoursState],
    by norm_num [witnessBounds, zeroHoursState],
    by norm_num [witnessBounds, zeroHoursState],
    by norm_num [witnessBounds, zeroHoursState], ?_, hsimplex,
    by norm_num [witnessBounds, zeroHoursState],
    by norm_num [witnessBounds, zeroHoursState],
    by norm_num [zeroHoursState], by norm_num [zeroHoursState],
    Finset.mem_singleton_self _, Finset.mem_singleton_self _,
    ⟨by norm_num [zeroHoursState], by norm_num [zeroHoursState],
      by norm_num [zeroHoursState], by norm_num [zeroHoursState],
      by norm_num [zeroHoursState], by norm_num [zeroHoursState],
      by norm_num [zeroHoursState], by norm_num [zeroHoursState],
      by norm_num [zeroHoursState], by norm_num [zeroHoursState]⟩,
    ?_, fun _ => by
      norm_num [EndogenousFiniteHorizonExistence.stationaryParams]⟩
  · unfold InvariantDomainAndTruncation.Adequate
    rw [hlabour, hucostVal]
    show FirmOptimalComputeDemand.Cstar 8 (1 / 4) (1 / 4) 1 0 1
      ≤ zeroHoursState.Kc
    unfold FirmOptimalComputeDemand.Cstar
      FirmOptimalComputeDemand.base
    have hzero : (0 : ℝ) ^ (1 - 1 / 4 - 1 / 4 : ℝ) = 0 :=
      Real.zero_rpow (by norm_num)
    have hbase : (1 / 4 : ℝ) * (8 * (1 : ℝ) ^ (1 / 4 : ℝ) * 0)
        / 1 = 0 := by norm_num
    rw [hzero, hbase,
      Real.zero_rpow (by norm_num : (1 / (1 - 1 / 4 : ℝ)) ≠ 0)]
    norm_num [zeroHoursState]
  · funext t
    simp [zeroHoursState, RecognisedReceipts.receipts,
      RecognisedReceipts.settledDone,
      RecognisedReceipts.settledOutage, EscPrimitives.triggered,
      RightsObligations.total]

#print axioms WholeDomainSuccessorClosure.zeroHours_in_domain

/-- No derived selection at the zero-hours state satisfies
the Stage 1255 regime, at the stationary parameters: regime
labour is positive and equal to the stored-hours aggregate,
which is zero. Labour consistency fails at this domain
state, so regime persistence over the whole domain is false,
not merely unproved. -/
theorem zeroHours_no_regime (sel : DerivedSelection (Fin 1)) :
    ¬ DerivedRegime
      EndogenousFiniteHorizonExistence.stationaryParams
      witnessBounds zeroHoursState sel := by
  intro hr
  have hL0 : sel.L = 0 := by
    rw [hr.hLeq]
    simp [zeroHoursState]
  linarith [hr.hLpos]

#print axioms WholeDomainSuccessorClosure.zeroHours_no_regime

/-- The zero-hours state is outside the kernel at the
stationary parameters, by the general zero-hours
obstruction. -/
theorem zeroHours_not_mem_kernel :
    zeroHoursState ∉
      SuccessorViabilityKernel
        EndogenousFiniteHorizonExistence.stationaryParams
        witnessMenu witnessBounds :=
  not_mem_kernel_of_zero_hours
    EndogenousFiniteHorizonExistence.stationaryParams
    witnessMenu witnessBounds zeroHoursState
    (fun _ => rfl)

#print axioms WholeDomainSuccessorClosure.zeroHours_not_mem_kernel

/-- The approximants shrink strictly at the first step at
the stationary parameters: the zero-hours state is in the
domain, the zeroth approximant, and outside the first,
since one regime step from it is already impossible.
Finite-horizon viability is a proper restriction at horizon
one. -/
theorem zeroHours_approx :
    zeroHoursState ∈
        KernelApprox
          EndogenousFiniteHorizonExistence.stationaryParams
          witnessMenu witnessBounds 0 ∧
      zeroHoursState ∉
        KernelApprox
          EndogenousFiniteHorizonExistence.stationaryParams
          witnessMenu witnessBounds 1 := by
  refine ⟨by rw [approx_zero]; exact zeroHours_in_domain, ?_⟩
  intro hmem
  have hmem' : zeroHoursState ∈
      KernelApprox
        EndogenousFiniteHorizonExistence.stationaryParams
        witnessMenu witnessBounds (0 + 1) := hmem
  rw [approx_succ] at hmem'
  obtain ⟨-, sel, -, hr, -, -⟩ := hmem'
  exact zeroHours_no_regime sel hr

#print axioms WholeDomainSuccessorClosure.zeroHours_approx

/-- **Feasible is not viable (NEGATIVE).** At the Stage 1256
stationary parameters the zero-hours state is in the
invariant domain, its projection is Stage 1238 feasible at
the derived truncation, and it is outside the kernel; hence
the whole domain is not good, the kernel is a proper subset
of the domain, and the named closure clauses fail. No
feasible or domain state is forced to be viable by these
definitions, and whole-domain successor closure over the
unmodified Stage 1254 domain is false. The viable set is
the kernel, a proper restriction characterised above. -/
theorem feasible_not_viable_kernel :
    zeroHoursState ∈
        InvariantDomainAndTruncation.InvariantStates
          EndogenousFiniteHorizonExistence.stationaryParams
          witnessMenu witnessBounds ∧
      zeroHoursState.toDynamicState ∈
        ComputeFeasibleStateInvariant.FeasibleStates
          EndogenousFiniteHorizonExistence.stationaryParams
          (InvariantDomainAndTruncation.truncationOf
            EndogenousFiniteHorizonExistence.stationaryParams
            witnessBounds) ∧
      zeroHoursState ∉
        SuccessorViabilityKernel
          EndogenousFiniteHorizonExistence.stationaryParams
          witnessMenu witnessBounds ∧
      ¬ EndogenousFiniteHorizonExistence.GoodStates (P := Unit)
          EndogenousFiniteHorizonExistence.stationaryParams
          witnessMenu witnessBounds
          (InvariantDomainAndTruncation.InvariantStates (P := Unit)
            EndogenousFiniteHorizonExistence.stationaryParams
            witnessMenu witnessBounds) ∧
      SuccessorViabilityKernel (P := Unit)
          EndogenousFiniteHorizonExistence.stationaryParams
          witnessMenu witnessBounds ⊂
        InvariantDomainAndTruncation.InvariantStates (P := Unit)
          EndogenousFiniteHorizonExistence.stationaryParams
          witnessMenu witnessBounds ∧
      ¬ WholeDomainClosureClauses (P := Unit)
          EndogenousFiniteHorizonExistence.stationaryParams
          witnessMenu witnessBounds := by
  have hfeasible : zeroHoursState.toDynamicState ∈
      ComputeFeasibleStateInvariant.FeasibleStates
        EndogenousFiniteHorizonExistence.stationaryParams
        (InvariantDomainAndTruncation.truncationOf
          EndogenousFiniteHorizonExistence.stationaryParams
          witnessBounds) :=
    (InvariantDomainAndTruncation.truncation_derived
      EndogenousFiniteHorizonExistence.stationaryParams
      witnessMenu witnessBounds zeroHoursState zeroHours_in_domain
      (by norm_num [witnessBounds])
      (by norm_num [witnessBounds])
      (fun t => by
        simp [zeroHoursState,
          ComputeFirmBudgetPath.Budget.net])).1
  refine ⟨zeroHours_in_domain, hfeasible, zeroHours_not_mem_kernel,
    ?_, ⟨kernel_subset_domain _ _ _, fun hsub =>
      zeroHours_not_mem_kernel (hsub zeroHours_in_domain)⟩, ?_⟩
  · intro hgood
    obtain ⟨-, sel, -, hr, -, -⟩ :=
      hgood zeroHoursState zeroHours_in_domain
    exact zeroHours_no_regime sel hr
  · intro hclauses
    obtain ⟨sel, hr⟩ :=
      hclauses.regime_at_every_domain_state zeroHoursState
        zeroHours_in_domain
    exact zeroHours_no_regime sel hr

#print axioms WholeDomainSuccessorClosure.feasible_not_viable_kernel

/-- **Non-vacuity witness.** The kernel is inhabited
somewhere: at the Stage 1256 stationary witness economy,
cited through `equilibrium_witness`, a state with unit goods
and compute stocks lies in the kernel and in the domain, by
maximality applied to the witness good set. Together with
the NEGATIVE, the kernel is a nonempty proper restriction of
the domain at explicit parameters -- neither empty nor the
whole domain, and not forced to be either. -/
theorem kernel_nonempty_witness :
    ∃ (par : ComputeEquilibriumParams (Fin 1) (Fin 1) (Fin 1))
      (menu : GovernanceFeedbackAndAmendment.GovernanceMenu (Fin 1))
      (b : InvariantDomainAndTruncation.DomainBounds)
      (s0 : ESCBookBudgetDynamics.EndogenousState (Fin 1) Unit
        (Fin 1)),
      s0 ∈ SuccessorViabilityKernel par menu b ∧
      s0 ∈ InvariantDomainAndTruncation.InvariantStates par menu b ∧
      s0.K = 1 ∧ s0.Kc = 1 := by
  obtain ⟨par, -, menu, b, Good, s0, -, hGood, hs0, -, -, hdom,
    -, -, -, -, -, -, hK, hKc⟩ :=
    EndogenousFiniteHorizonExistence.equilibrium_witness
  exact ⟨par, menu, b, s0,
    kernel_maximal par menu b Good hGood hs0, hdom, hK, hKc⟩

#print axioms WholeDomainSuccessorClosure.kernel_nonempty_witness

end WholeDomainSuccessorClosure

end
