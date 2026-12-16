/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import EndogenousFiniteHorizonExistence
import GovernedEconomyFinite

/-!
# Finite-horizon endogenous existence (Stage 1326)

Milestone 2, first stopping point. Stage 1256 proved conditional
existence from a *supplied* closed set `Good` of states
(`GoodStates`): the set, its closure and the initial state's
membership were hypotheses, because no landed stage characterised
which domain states can actually start an equilibrium path. This
stage removes the supplied set. The viability kernel is
*characterised* from the landed primitives alone: `KernelAt T` is
defined recursively — domain membership at horizon `0`, and at
horizon `T + 1` domain membership together with a derived
selection satisfying the Stage 1255 regime, one derived step
(Stage 1256 `Step'`), and a successor in `KernelAt T`.
`ViableForever` is the intersection over all finite horizons. No
set is supplied, and there is no free consistency field anywhere:
per-date `DateConsistency` remains a conclusion for the defined
context `ctxOf` (Stage 1255), exactly as Stage 1244's vacuity
audit (Stage 1247) requires — consistency is never re-assumed
here, at any state, in any field.

**What is proved unconditionally.** Finite-horizon existence from
the characterised kernel: `kernelAt_iff_exists_equilibrium`
identifies `KernelAt T` with exactly the initial states of Stage
1256 equilibria at horizon `T`, so every viable-forever state
starts an equilibrium at every finite horizon
(`finite_existence_from_kernel`), with the path allowed to depend
on the horizon. Every supplied Stage 1256 good set is contained
in `ViableForever` (`good_subset_viableForever`): the kernel is
the largest candidate good set, not one choice among many.

**The one remaining hypothesis, named as the Stage 1324
interface.** A single coherent infinite path needs successor
closure of the intersection: every viable-forever state has a
regime selection and a derived step to a viable-forever successor.
That is `SuccessorClosure1324`, stated here as a named hypothesis
structure — the interface Stage 1324 (whole-domain successor
closure, viability-kernel characterisation) is to discharge; this
stage does not import any draft and does not claim the closure.
Under it, `ViableForever` itself is a Stage 1256 good set, indeed
the greatest one (`viableForever_greatest_good_of_closure`), and
Stage 1256's principal theorem applied to the characterised
kernel — not to a supplied set — gives equilibria at every
horizon from one infinite path with derived consistency and
clearing (`endogenous_existence_from_kernel`). The equivalence
`successorClosure1324_iff` records that the hypothesis is exactly
"`ViableForever` is good": nothing stronger is being assumed, and
nothing weaker suffices for the Stage 1256 route.

**Results.**

* `KernelAt`, `ViableForever`: the characterised finite-horizon
  kernel and its intersection, defined from Stage 1254 domain,
  Stage 1255 regime and Stage 1256 step only.
* `SuccessorClosure1324`: the named Stage 1324 interface
  hypothesis (successor closure of the kernel). No consistency
  field, no supplied set, no supplied path.
* `kernelAt_subset_domain`, `kernelAt_succ_subset`,
  `kernelAt_mono`: the kernel shrinks with the horizon and sits
  inside the invariant domain.
* `kernelAt_iff_exists_equilibrium` (principal, finite): kernel
  membership at horizon `T` is exactly being the initial state of
  a Stage 1256 endogenous equilibrium at horizon `T`.
* `finite_existence_from_kernel`: every kernel state, and in
  particular every viable-forever state, starts an equilibrium at
  its horizon, resp. at every finite horizon. Unconditional given
  validity and positive floors.
* `good_subset_viableForever`: every Stage 1256 supplied good set
  is contained in the characterised kernel.
* `successorClosure1324_iff`,
  `viableForever_greatest_good_of_closure`: the Stage 1324
  hypothesis is equivalent to the kernel being a good set, and
  then it is the greatest good set.
* `endogenous_existence_from_kernel` (principal, coherent):
  under `SuccessorClosure1324`, equilibria at every horizon and
  one infinite path with per-date domain membership, derived
  regime, literal Stage 1244 `DateConsistency` for `ctxOf`,
  clearing at unit cost and derived steps — Stage 1256's
  conclusion with the supplied `Good` replaced by the
  characterised kernel.
* `governed_existence_from_kernel`: Stage 1270 governed existence
  at a kernel initial state, under Stage 1270's own named
  `GovernedCompatibility`; compatibility is not derived from
  kernel membership.
* `domain_not_viable` (NEGATIVE): feasible/domain membership does
  not imply viability. The Stage 1256 stationary witness economy
  with hours set to zero is in the Stage 1254 invariant domain
  (adequacy is `0 ≤ Kc` at zero labour) but is in no
  `KernelAt 1` and not viable forever: any regime selection would
  need positive labour equal to the stored-hours aggregate `0`.
  So the kernel is a proper subset of the domain in exhibited
  form, existence from arbitrary domain states is false, and the
  Stage 1270 adoption exhibit is retained: governance
  compatibility is not automatic either.
* `acceptance_tests`: the finite characterisation, kernel
  maximality, the Stage 1324 equivalence, the NEGATIVE and the
  witness, bundled.
* `kernel_witness`: non-vacuity. The Stage 1256 stationary
  witness economy (unit stocks, labour `1/4`, compute quantity
  `1`, output `4`) has its initial state in `KernelAt T` for
  every `T`, viable forever, with a regime selection stepping to
  a viable-forever successor at that state, and equilibria at
  every horizon. Every hypothesis of
  `finite_existence_from_kernel` is discharged at a concrete
  economy; the global `SuccessorClosure1324` hypothesis is *not*
  discharged there — it quantifies over all viable states of the
  witness economy and remains the Stage 1324 obligation, stated
  as such rather than hidden.

**Built on.** Stage 1256 (conditional existence from supplied
`GoodStates`, `EndogenousEquilibrium`, `Step'`, identification,
viability, stationary witness), Stage 1255 (`ctxOf`,
`DerivedRegime`, derived consistency and clearing, witness state,
menu and bounds), Stage 1254 (invariant domain, floors), Stage
1270 (governed finite-horizon existence, `GovernedCompatibility`,
adoption NEGATIVE), Stage 1244 (`DateConsistency`, as conclusion
only), Stage 1247 (vacuity audit: no free consistency field).

**Status: PARTIAL.** Finite-horizon existence from the
characterised kernel is unconditional in the Stage 1255/1256
regime (slack price at unit cost, identical operator technology,
finite governance menu). The coherent infinite path is
conditional on the named Stage 1324 successor-closure hypothesis,
whose discharge — successor adequacy, successor labour
consistency, distribution endpoints and return-regime persistence
at kernel states — is open, as is deriving Stage 1270 governance
compatibility from kernel membership. Draft, not yet compiled;
CI is the first compiler. Manifest, lakefile and axiom-log
entries follow CI confirmation.

**Not claimed.** Existence from arbitrary feasible or domain
states (refuted in `domain_not_viable`); successor closure of
the kernel; that every domain state is viable; price discovery
away from unit cost; uniqueness of path, selection or ownership
split; welfare optimality; any number about a real economy.
-/

noncomputable section

namespace FiniteHorizonEndogenousExistence

open DynamicComputeEquilibriumState
open EndogenousDateConsistency
open EndogenousFiniteHorizonExistence

variable {I κ J P : Type*} [Fintype I] [DecidableEq I] [Fintype κ]
  [Fintype J] [DecidableEq J] [Nonempty I] [Nonempty J]

/-- The characterised finite-horizon viability kernel. At horizon
`0` it is the Stage 1254 invariant domain; at horizon `T + 1` a
state is in the kernel when it is in the domain and carries a
derived selection satisfying the Stage 1255 regime and one derived
step (Stage 1256 `Step'`) to a successor in the kernel at horizon
`T`. Defined from landed primitives only: no set is supplied, no
consistency is assumed, and `domain_not_viable` shows the kernel
is properly smaller than the domain already at horizon `1`. -/
def KernelAt (par : ComputeEquilibriumParams I κ J)
    (menu : GovernanceFeedbackAndAmendment.GovernanceMenu I)
    (b : InvariantDomainAndTruncation.DomainBounds) :
    ℕ → Set (ESCBookBudgetDynamics.EndogenousState I P J)
  | 0 => InvariantDomainAndTruncation.InvariantStates par menu b
  | T + 1 => {s | s ∈ InvariantDomainAndTruncation.InvariantStates
        par menu b ∧
      ∃ (sel : DerivedSelection J)
        (s' : ESCBookBudgetDynamics.EndogenousState I P J),
        DerivedRegime par b s sel ∧ Step' par sel s s' ∧
        s' ∈ KernelAt par menu b T}

#print axioms FiniteHorizonEndogenousExistence.KernelAt

/-- Viable forever: in the characterised kernel at every finite
horizon. This is the intersection of the finite kernels, the
largest candidate for a Stage 1256 good set
(`good_subset_viableForever`); whether it is itself good is
exactly the Stage 1324 successor-closure question
(`successorClosure1324_iff`). -/
def ViableForever (par : ComputeEquilibriumParams I κ J)
    (menu : GovernanceFeedbackAndAmendment.GovernanceMenu I)
    (b : InvariantDomainAndTruncation.DomainBounds) :
    Set (ESCBookBudgetDynamics.EndogenousState I P J) :=
  {s | ∀ T : ℕ, s ∈ KernelAt par menu b T}

#print axioms FiniteHorizonEndogenousExistence.ViableForever

/-- **The named Stage 1324 interface hypothesis.** Successor
closure of the characterised kernel: every viable-forever state
carries a derived selection satisfying the Stage 1255 regime and
a derived step to a viable-forever successor. This is the
hypothesis Stage 1324 is to discharge (successor adequacy,
successor labour consistency, distribution endpoints and
return-regime persistence at kernel states); it is stated here,
not imported from any draft and not claimed. It contains no
consistency field — `DateConsistency` is derived per date by
Stage 1255 — and no supplied set or path. The field carries its
own type on its own line. -/
structure SuccessorClosure1324 (par : ComputeEquilibriumParams I κ J)
    (menu : GovernanceFeedbackAndAmendment.GovernanceMenu I)
    (b : InvariantDomainAndTruncation.DomainBounds) : Prop where
  successor : ∀ s ∈ ViableForever par menu b,
    ∃ (sel : DerivedSelection J)
      (s' : ESCBookBudgetDynamics.EndogenousState I P J),
      DerivedRegime par b s sel ∧ Step' par sel s s' ∧
      s' ∈ ViableForever par menu b

#print axioms FiniteHorizonEndogenousExistence.SuccessorClosure1324

/-- Prepending a state to a path, for the induction in
`kernelAt_iff_exists_equilibrium`. -/
def prependState (s : ESCBookBudgetDynamics.EndogenousState I P J)
    (state : ℕ → ESCBookBudgetDynamics.EndogenousState I P J) :
    ℕ → ESCBookBudgetDynamics.EndogenousState I P J
  | 0 => s
  | t + 1 => state t

#print axioms FiniteHorizonEndogenousExistence.prependState

/-- Prepending a selection to a selection path. -/
def prependSel (sel : DerivedSelection J)
    (sels : ℕ → DerivedSelection J) : ℕ → DerivedSelection J
  | 0 => sel
  | t + 1 => sels t

#print axioms FiniteHorizonEndogenousExistence.prependSel

omit [DecidableEq J] [Nonempty I] in
/-- The kernel at every horizon sits inside the invariant domain:
at horizon `0` by definition, at longer horizons by the first
kernel clause. -/
theorem kernelAt_subset_domain (par : ComputeEquilibriumParams I κ J)
    (menu : GovernanceFeedbackAndAmendment.GovernanceMenu I)
    (b : InvariantDomainAndTruncation.DomainBounds) (T : ℕ) :
    KernelAt (P := P) par menu b T ⊆
      InvariantDomainAndTruncation.InvariantStates (P := P)
        par menu b := by
  cases T with
  | zero => exact fun (s : ESCBookBudgetDynamics.EndogenousState
      I P J) (hs : s ∈ KernelAt par menu b 0) => hs
  | succ T => exact fun (s : ESCBookBudgetDynamics.EndogenousState
      I P J) (hs : s ∈ KernelAt par menu b (T + 1)) => hs.1

#print axioms FiniteHorizonEndogenousExistence.kernelAt_subset_domain

omit [DecidableEq J] [Nonempty I] in
/-- The kernel shrinks as the horizon grows: a state viable for
`T + 1` dates steps to a state viable for `T` dates, hence is
itself viable for `T` dates, by induction on `T`. -/
theorem kernelAt_succ_subset (par : ComputeEquilibriumParams I κ J)
    (menu : GovernanceFeedbackAndAmendment.GovernanceMenu I)
    (b : InvariantDomainAndTruncation.DomainBounds) (T : ℕ) :
    KernelAt (P := P) par menu b (T + 1) ⊆
      KernelAt (P := P) par menu b T := by
  induction T with
  | zero =>
    intro (s : ESCBookBudgetDynamics.EndogenousState I P J)
      (hs : s ∈ KernelAt par menu b 1)
    exact hs.1
  | succ T ih =>
    intro (s : ESCBookBudgetDynamics.EndogenousState I P J)
      (hs : s ∈ KernelAt par menu b (T + 2))
    obtain ⟨hdom, sel, s', hr, hstep, hs'⟩ := hs
    exact ⟨hdom, sel, s', hr, hstep, ih hs'⟩

#print axioms FiniteHorizonEndogenousExistence.kernelAt_succ_subset

omit [DecidableEq J] [Nonempty I] in
/-- Monotonicity of the kernel in the horizon. -/
theorem kernelAt_mono (par : ComputeEquilibriumParams I κ J)
    (menu : GovernanceFeedbackAndAmendment.GovernanceMenu I)
    (b : InvariantDomainAndTruncation.DomainBounds) {m n : ℕ}
    (h : m ≤ n) :
    KernelAt (P := P) par menu b n ⊆
      KernelAt (P := P) par menu b m := by
  induction h with
  | refl => exact Set.Subset.refl _
  | step _ ih =>
    exact Set.Subset.trans
      (kernelAt_succ_subset (P := P) (par := par) (menu := menu)
        (b := b) _)
      ih

#print axioms FiniteHorizonEndogenousExistence.kernelAt_mono

omit [DecidableEq J] [Nonempty I] in
/-- **Principal characterisation, finite horizon.** Kernel
membership at horizon `T` is exactly being the initial state of a
Stage 1256 endogenous equilibrium at horizon `T`. Forward is
induction on `T`, prepending the kernel selection and step to the
successor's equilibrium, with clearing at the first date from
Stage 1255 `derived_clearing`; backward reads the equilibrium's
regime and step fields down the path. No consistency is assumed
in either direction: the equilibrium's clearing field is Stage
1255's conclusion, and consistency itself is recovered in
`endogenous_existence_from_kernel`. -/
theorem kernelAt_iff_exists_equilibrium
    (par : ComputeEquilibriumParams I κ J) (V : ParamsValid par)
    (menu : GovernanceFeedbackAndAmendment.GovernanceMenu I)
    (b : InvariantDomainAndTruncation.DomainBounds)
    (hbK : 0 < b.Kmin) (hbKc : 0 ≤ b.Kcmin) (T : ℕ)
    (s : ESCBookBudgetDynamics.EndogenousState I P J) :
    s ∈ KernelAt par menu b T ↔
      ∃ eq : EndogenousEquilibrium par menu b T, eq.state 0 = s := by
  constructor
  · induction T generalizing s with
    | zero =>
      intro (hs : s ∈ KernelAt par menu b 0)
      refine ⟨⟨fun _ => s,
        fun _ => ⟨0, 0, 0, fun _ => 0, 0, 0, 0⟩,
        fun _ => JointComputeFactorChoice.unitCost par.q par.a,
        fun (t : ℕ) (ht : t ≤ 0) => ?_,
        fun (t : ℕ) (ht : t < 0) => absurd ht (Nat.not_lt_zero t),
        fun (t : ℕ) (ht : t < 0) => absurd ht (Nat.not_lt_zero t),
        fun (t : ℕ) (ht : t < 0) => absurd ht (Nat.not_lt_zero t),
        fun (t : ℕ) (ht : t < 0) => absurd ht (Nat.not_lt_zero t),
        hs⟩, rfl⟩
      have ht0 : t = 0 := Nat.eq_zero_of_le_zero ht
      subst ht0
      exact hs
    | succ T ih =>
      intro (hs : s ∈ KernelAt par menu b (T + 1))
      obtain ⟨hdom, sel, s', hr, hstep, hs'⟩ := hs
      obtain ⟨eq', h0⟩ := ih s' hs'
      refine ⟨⟨prependState s eq'.state, prependSel sel eq'.sel,
        fun _ => JointComputeFactorChoice.unitCost par.q par.a,
        fun (t : ℕ) (ht : t ≤ T + 1) => ?_,
        fun (t : ℕ) (ht : t < T + 1) => ?_,
        fun (t : ℕ) (ht : t < T + 1) => ?_,
        fun (t : ℕ) (ht : t < T + 1) => ?_,
        fun (t : ℕ) (ht : t < T + 1) => rfl,
        ?_⟩, rfl⟩
      · cases t with
        | zero => exact hdom
        | succ t => exact eq'.inDomain t (by omega)
      · cases t with
        | zero => exact hr
        | succ t => exact eq'.regime t (by omega)
      · cases t with
        | zero =>
          exact derived_clearing (par := par) (V := V) (menu := menu)
            (b := b) (s := s) (sel := sel) hdom hbK hbKc hr
        | succ t =>
          have hclears := eq'.clears t (by omega)
          rw [eq'.price_eq t (by omega)] at hclears
          exact hclears
      · cases t with
        | zero =>
          show Step' par sel s (eq'.state 0)
          rw [h0]
          exact hstep
        | succ t => exact eq'.steps t (by omega)
      · show eq'.state T ∈
          InvariantDomainAndTruncation.InvariantStates par menu b
        exact eq'.terminal
  · rintro ⟨eq, h0⟩
    have key : ∀ (n t : ℕ), t + n = T →
        eq.state t ∈ KernelAt par menu b n := by
      intro (n : ℕ)
      induction n with
      | zero =>
        intro (t : ℕ) (ht : t + 0 = T)
        have htT : t = T := by omega
        rw [htT]
        exact eq.inDomain T (le_refl T)
      | succ n ih =>
        intro (t : ℕ) (ht : t + (n + 1) = T)
        exact ⟨eq.inDomain t (by omega), eq.sel t, eq.state (t + 1),
          eq.regime t (by omega), eq.steps t (by omega),
          ih (t + 1) (by omega)⟩
    have hkey := key T 0 (Nat.zero_add T)
    rw [h0] at hkey
    exact hkey

#print axioms
  FiniteHorizonEndogenousExistence.kernelAt_iff_exists_equilibrium

omit [DecidableEq J] [Nonempty I] in
/-- **Finite-horizon existence from the characterised kernel.**
Every kernel state starts a Stage 1256 equilibrium at its
horizon, and every viable-forever state starts one at every
finite horizon. No supplied good set, no consistency field: the
initial condition is membership in a set defined from the domain,
regime and step primitives. The equilibrium path may depend on
the horizon; one coherent infinite path is
`endogenous_existence_from_kernel`, under the named Stage 1324
closure. -/
theorem finite_existence_from_kernel
    (par : ComputeEquilibriumParams I κ J) (V : ParamsValid par)
    (menu : GovernanceFeedbackAndAmendment.GovernanceMenu I)
    (b : InvariantDomainAndTruncation.DomainBounds)
    (hbK : 0 < b.Kmin) (hbKc : 0 ≤ b.Kcmin)
    (s0 : ESCBookBudgetDynamics.EndogenousState I P J) :
    (∀ T : ℕ, s0 ∈ KernelAt par menu b T →
      ∃ eq : EndogenousEquilibrium par menu b T, eq.state 0 = s0) ∧
    (s0 ∈ ViableForever par menu b →
      ∀ T : ℕ, ∃ eq : EndogenousEquilibrium par menu b T,
        eq.state 0 = s0) :=
  ⟨fun (T : ℕ) (hs : s0 ∈ KernelAt par menu b T) =>
      (kernelAt_iff_exists_equilibrium (par := par) (V := V)
        (menu := menu) (b := b) hbK hbKc T s0).mp hs,
    fun (hs : s0 ∈ ViableForever par menu b) (T : ℕ) =>
      (kernelAt_iff_exists_equilibrium (par := par) (V := V)
        (menu := menu) (b := b) hbK hbKc T s0).mp (hs T)⟩

#print axioms
  FiniteHorizonEndogenousExistence.finite_existence_from_kernel

omit [DecidableEq J] [Nonempty I] in
/-- **Kernel maximality.** Every Stage 1256 supplied good set is
contained in the characterised kernel: good states are in the
domain, and their good successors are in the kernel at every
shorter horizon, by induction. The supplied set of Stage 1256 was
therefore always a subset of a canonical set; what was missing
was not a choice of set but the successor closure of the largest
one. -/
theorem good_subset_viableForever
    (par : ComputeEquilibriumParams I κ J)
    (menu : GovernanceFeedbackAndAmendment.GovernanceMenu I)
    (b : InvariantDomainAndTruncation.DomainBounds)
    (Good : Set (ESCBookBudgetDynamics.EndogenousState I P J))
    (hGood : GoodStates par menu b Good) :
    Good ⊆ ViableForever par menu b := by
  intro (s : ESCBookBudgetDynamics.EndogenousState I P J)
    (hs : s ∈ Good) (T : ℕ)
  induction T generalizing s with
  | zero => exact (hGood s hs).1
  | succ T ih =>
    obtain ⟨hdom, sel, s', hr, hstep, hs'⟩ := hGood s hs
    exact ⟨hdom, sel, s', hr, hstep, ih hs'⟩

#print axioms
  FiniteHorizonEndogenousExistence.good_subset_viableForever

omit [DecidableEq J] [Nonempty I] in
/-- **The Stage 1324 hypothesis, exactly.** Successor closure of
the characterised kernel is equivalent to `ViableForever` being a
Stage 1256 good set: closure gives the good-set clauses directly
(domain membership from `kernelAt_subset_domain`), and a good
kernel gives closure by definition. Nothing stronger than the
Stage 1256 route needs is assumed, and nothing weaker suffices
for it. -/
theorem successorClosure1324_iff
    (par : ComputeEquilibriumParams I κ J)
    (menu : GovernanceFeedbackAndAmendment.GovernanceMenu I)
    (b : InvariantDomainAndTruncation.DomainBounds) :
    SuccessorClosure1324 (P := P) par menu b ↔
      GoodStates (P := P) par menu b
        (ViableForever (P := P) par menu b) := by
  constructor
  · intro (h1324 : SuccessorClosure1324 par menu b)
      (s : ESCBookBudgetDynamics.EndogenousState I P J)
      (hs : s ∈ ViableForever par menu b)
    obtain ⟨sel, s', hr, hstep, hs'⟩ := h1324.successor s hs
    exact ⟨kernelAt_subset_domain (par := par) (menu := menu)
        (b := b) 0 (hs 0), sel, s', hr, hstep, hs'⟩
  · intro (hGood : GoodStates par menu b (ViableForever par menu b))
    refine ⟨fun (s : ESCBookBudgetDynamics.EndogenousState I P J)
      (hs : s ∈ ViableForever par menu b) => ?_⟩
    obtain ⟨-, sel, s', hr, hstep, hs'⟩ := hGood s hs
    exact ⟨sel, s', hr, hstep, hs'⟩

#print axioms FiniteHorizonEndogenousExistence.successorClosure1324_iff

omit [DecidableEq J] [Nonempty I] in
/-- Under the named Stage 1324 closure, the characterised kernel
is the greatest Stage 1256 good set: it is good itself, and every
good set is contained in it. -/
theorem viableForever_greatest_good_of_closure
    (par : ComputeEquilibriumParams I κ J)
    (menu : GovernanceFeedbackAndAmendment.GovernanceMenu I)
    (b : InvariantDomainAndTruncation.DomainBounds)
    (h1324 : SuccessorClosure1324 (P := P) par menu b) :
    GoodStates (P := P) par menu b
        (ViableForever (P := P) par menu b) ∧
    ∀ Good : Set (ESCBookBudgetDynamics.EndogenousState I P J),
      GoodStates par menu b Good →
        Good ⊆ ViableForever (P := P) par menu b :=
  ⟨(successorClosure1324_iff (par := par) (menu := menu)
      (b := b)).mp h1324,
    fun (Good : Set (ESCBookBudgetDynamics.EndogenousState I P J))
      (hGood : GoodStates par menu b Good) =>
      good_subset_viableForever (par := par) (menu := menu) (b := b)
        Good hGood⟩

#print axioms
  FiniteHorizonEndogenousExistence.viableForever_greatest_good_of_closure

omit [DecidableEq J] [Nonempty I] in
/-- **Principal theorem: coherent existence from the characterised
kernel.** Under parameter validity, positive domain floors, the
named Stage 1324 successor closure and an initial viable-forever
state, an endogenous equilibrium exists at every finite horizon
from that state, and one infinite path exists with per-date
domain membership, derived regime, literal Stage 1244
`DateConsistency` for the defined context `ctxOf`, clearing at
unit cost and derived steps. This is Stage 1256's conclusion with
its supplied good set replaced by the characterised kernel
`ViableForever`, which `viableForever_greatest_good_of_closure`
shows is the greatest good set under the closure hypothesis. No
context path, consistency package, terminal predicate or good set
is supplied; consistency is a conclusion at every date. -/
theorem endogenous_existence_from_kernel
    (par : ComputeEquilibriumParams I κ J) (V : ParamsValid par)
    (menu : GovernanceFeedbackAndAmendment.GovernanceMenu I)
    (b : InvariantDomainAndTruncation.DomainBounds)
    (h1324 : SuccessorClosure1324 (P := P) par menu b)
    (s0 : ESCBookBudgetDynamics.EndogenousState I P J)
    (hs0 : s0 ∈ ViableForever par menu b)
    (hbK : 0 < b.Kmin) (hbKc : 0 ≤ b.Kcmin) :
    (∀ T : ℕ, ∃ eq : EndogenousEquilibrium par menu b T,
      eq.state 0 = s0) ∧
    ∃ (state : ℕ → ESCBookBudgetDynamics.EndogenousState I P J)
      (sel : ℕ → DerivedSelection J),
      state 0 = s0 ∧
      ∀ t : ℕ,
        state t ∈ InvariantDomainAndTruncation.InvariantStates
            par menu b ∧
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
        Step' par (sel t) (state t) (state (t + 1)) :=
  endogenous_equilibrium_exists (par := par) (V := V) (menu := menu)
    (b := b) (Good := ViableForever (P := P) par menu b)
    ((successorClosure1324_iff (par := par) (menu := menu)
      (b := b)).mp h1324)
    s0 hs0 hbK hbKc

#print axioms
  FiniteHorizonEndogenousExistence.endogenous_existence_from_kernel

omit [DecidableEq J] [Nonempty I] in
/-- **Governed existence at a kernel initial state.** Stage 1270's
governed equilibrium from an initial state in the characterised
kernel, under Stage 1270's own named `GovernedCompatibility` for
the game. Kernel membership supplies the finite-horizon economic
path (`finite_existence_from_kernel`); it does not derive
governance compatibility, whose failure in form is Stage 1270's
adoption exhibit, retained in `domain_not_viable`. -/
theorem governed_existence_from_kernel
    (par : ComputeEquilibriumParams I κ J) (V : ParamsValid par)
    (b : InvariantDomainAndTruncation.DomainBounds)
    (game : AmendmentBackwardInduction.GovernanceGame I)
    (s0 : ESCBookBudgetDynamics.EndogenousState I P J)
    (hs0 : s0 ∈ ViableForever par game.menu b)
    (hbK : 0 < b.Kmin) (hbKc : 0 ≤ b.Kcmin)
    (hcomp : GovernedEconomyFinite.GovernedCompatibility par b game
      s0) :
    ∃ ge : GovernedEconomyFinite.GovernedEquilibrium par b game,
      ge.eq.state 0 = s0 ∧
      AmendmentBackwardInduction.SubgamePerfect
        (GovernedEconomyFinite.realisedGame game ge.eq.state)
        (AmendmentBackwardInduction.govPath
          (GovernedEconomyFinite.realisedGame game ge.eq.state)
          (ge.eq.state 0).constitution (ge.eq.state 0).access) ∧
      s0 ∈ ViableForever par game.menu b := by
  obtain ⟨ge, h0, hsp, -⟩ :=
    GovernedEconomyFinite.governed_equilibrium_exists (par := par)
      (V := V) (b := b) (game := game) (s0 := s0) hbK hbKc hcomp
  exact ⟨ge, h0, hsp, hs0⟩

#print axioms
  FiniteHorizonEndogenousExistence.governed_existence_from_kernel

/-- The idle-hours variant of the Stage 1255/1256 witness state:
unit stocks and full ownership as there, stored hours zero. It is
the NEGATIVE exhibit of `domain_not_viable`. -/
def idleState :
    ESCBookBudgetDynamics.EndogenousState (Fin 1) Unit (Fin 1) :=
  { witnessState with ℓ := fun _ => 0 }

#print axioms FiniteHorizonEndogenousExistence.idleState

/-- **NEGATIVE: domain membership is not viability.** The
idle-hours state is in the Stage 1254 invariant domain at the
Stage 1256 stationary witness parameters, menu and bounds —
adequacy there is firm demand `0` at zero aggregate labour, below
the unit compute stock — but it is in no `KernelAt 1` and is not
viable forever: a regime selection would need positive labour
equal to the stored-hours aggregate, which is `0`. Hence the
kernel is a proper subset of the domain in exhibited form,
existence from arbitrary feasible or domain states is false, and
no stage may force every feasible state viable. The Stage 1270
adoption exhibit is retained alongside: at the witness menu the
backward-induction successor adopts the challenger constitution,
so governance compatibility is not automatic from economic
existence either. -/
theorem domain_not_viable :
    idleState ∈ InvariantDomainAndTruncation.InvariantStates
        stationaryParams witnessMenu witnessBounds ∧
    idleState ∉ KernelAt stationaryParams witnessMenu witnessBounds
        1 ∧
    idleState ∉ ViableForever stationaryParams witnessMenu
        witnessBounds ∧
    ¬ (∀ s ∈ InvariantDomainAndTruncation.InvariantStates (P := Unit)
        stationaryParams witnessMenu witnessBounds,
      s ∈ ViableForever (P := Unit) stationaryParams witnessMenu
        witnessBounds) ∧
    GovernedEconomyFinite.govC1 ≠ GovernedEconomyFinite.govC0 := by
  have hsimplex : VotedOwnership.Simplex idleState.x :=
    ⟨fun _ => by norm_num [idleState, witnessState],
      by simp [idleState, witnessState]⟩
  have hdom : idleState ∈
      InvariantDomainAndTruncation.InvariantStates stationaryParams
        witnessMenu witnessBounds := by
    refine ⟨by norm_num [witnessBounds, idleState, witnessState],
      by norm_num [witnessBounds, idleState, witnessState],
      by norm_num [witnessBounds, idleState, witnessState],
      by norm_num [witnessBounds, idleState, witnessState], ?_,
      hsimplex,
      by norm_num [witnessBounds, idleState, witnessState],
      by norm_num [witnessBounds, idleState, witnessState],
      by norm_num [idleState, witnessState],
      by norm_num [idleState, witnessState],
      Finset.mem_singleton_self _, Finset.mem_singleton_self _,
      ⟨by norm_num [idleState, witnessState],
        by norm_num [idleState, witnessState],
        by norm_num [idleState, witnessState],
        by norm_num [idleState, witnessState],
        by norm_num [idleState, witnessState],
        by norm_num [idleState, witnessState],
        by norm_num [idleState, witnessState],
        by norm_num [idleState, witnessState],
        by norm_num [idleState, witnessState],
        by norm_num [idleState, witnessState]⟩,
      ?_, fun _ => by norm_num [stationaryParams]⟩
    · unfold InvariantDomainAndTruncation.Adequate
      have hlabour : InvariantDomainAndTruncation.labourOf
          stationaryParams idleState = 0 := by
        unfold InvariantDomainAndTruncation.labourOf
        simp [idleState]
      rw [hlabour]
      unfold FirmOptimalComputeDemand.Cstar
        FirmOptimalComputeDemand.base
      rw [show (1 : ℝ) - stationaryParams.α - stationaryParams.γ
          = 1 / 2 by norm_num [stationaryParams],
        Real.zero_rpow (by norm_num : (1 / 2 : ℝ) ≠ 0)]
      simp [idleState, witnessState]
      rw [Real.zero_rpow (by norm_num [stationaryParams])]
      norm_num
    · funext t
      simp [idleState, witnessState, RecognisedReceipts.receipts,
        RecognisedReceipts.settledDone,
        RecognisedReceipts.settledOutage, EscPrimitives.triggered,
        RightsObligations.total]
  have hnot1 : idleState ∉
      KernelAt stationaryParams witnessMenu witnessBounds 1 := by
    rintro ⟨-, sel, -, hr, -, -⟩
    have hL0 : sel.L = 0 := by
      rw [hr.hLeq]
      simp [idleState]
    linarith [hr.hLpos]
  refine ⟨hdom, hnot1, fun (h : idleState ∈ ViableForever
      stationaryParams witnessMenu witnessBounds) => hnot1 (h 1),
    fun (h : ∀ s ∈ InvariantDomainAndTruncation.InvariantStates
        (P := Unit) stationaryParams witnessMenu witnessBounds,
        s ∈ ViableForever (P := Unit) stationaryParams witnessMenu
          witnessBounds) => hnot1 (h idleState hdom 1),
    GovernedEconomyFinite.governed_clearing_can_fail.2.1⟩

#print axioms FiniteHorizonEndogenousExistence.domain_not_viable

/-- **Non-vacuity witness.** The Stage 1256 stationary witness
economy — unit stocks, labour `1/4`, compute quantity `1`, output
`4`, full ownership — starts in the characterised kernel at every
horizon and is viable forever (its singleton good set is contained
in the kernel by `good_subset_viableForever`), carries a regime
selection stepping to a viable-forever successor at the initial
state, and starts equilibria at every finite horizon with every
hypothesis of `finite_existence_from_kernel` discharged. The
global `SuccessorClosure1324` hypothesis is not discharged at
this economy: it quantifies over all viable states there and
remains the Stage 1324 obligation. Stage 1244's vacuity, audited
in Stage 1247, is not repeated: consistency is derived, and the
finite principal theorem's hypotheses hold at a concrete economy. -/
theorem kernel_witness :
    ∃ (par : ComputeEquilibriumParams (Fin 1) (Fin 1) (Fin 1))
      (_V : ParamsValid par)
      (menu : GovernanceFeedbackAndAmendment.GovernanceMenu (Fin 1))
      (b : InvariantDomainAndTruncation.DomainBounds)
      (s0 : ESCBookBudgetDynamics.EndogenousState (Fin 1) Unit
        (Fin 1))
      (sel : DerivedSelection (Fin 1)),
      0 < b.Kmin ∧ 0 ≤ b.Kcmin ∧
      (∀ T : ℕ, s0 ∈ KernelAt par menu b T) ∧
      s0 ∈ ViableForever par menu b ∧
      DerivedRegime par b s0 sel ∧ Step' par sel s0 s0 ∧
      (∀ T : ℕ, ∃ eq : EndogenousEquilibrium par menu b T,
        eq.state 0 = s0) ∧
      sel.L = 1 / 4 ∧ computeQty par s0 sel.L = 1 ∧
      outputAt par s0 sel = 4 ∧ s0.K = 1 ∧ s0.Kc = 1 := by
  obtain ⟨par, V, menu, b, Good, s0, sel, hGood, hs0, hbK, hbKc, -,
    hr, hstep, heq, hL, hC, hY, hK, hKc⟩ := equilibrium_witness
  have hviable : s0 ∈ ViableForever par menu b :=
    good_subset_viableForever (par := par) (menu := menu) (b := b)
      Good hGood hs0
  exact ⟨par, V, menu, b, s0, sel, hbK, hbKc, hviable, hviable, hr,
    hstep, heq, hL, hC, hY, hK, hKc⟩

#print axioms FiniteHorizonEndogenousExistence.kernel_witness

omit [DecidableEq J] [Nonempty I] in
/-- **Acceptance tests.** The finite characterisation at every
horizon, kernel maximality over supplied good sets, the Stage
1324 equivalence, the NEGATIVE (domain membership is not
viability, governance adoption is not automatic) and the
non-vacuity witness, bundled in landed form. The worked example
is `kernel_witness`; the coherent-path principal theorem is
`endogenous_existence_from_kernel`. -/
theorem acceptance_tests :
    (∀ (par : ComputeEquilibriumParams I κ J) (_V : ParamsValid par)
        (menu : GovernanceFeedbackAndAmendment.GovernanceMenu I)
        (b : InvariantDomainAndTruncation.DomainBounds),
      0 < b.Kmin → 0 ≤ b.Kcmin → ∀ (T : ℕ)
        (s : ESCBookBudgetDynamics.EndogenousState I P J),
        s ∈ KernelAt par menu b T ↔
          ∃ eq : EndogenousEquilibrium par menu b T,
            eq.state 0 = s) ∧
    (∀ (par : ComputeEquilibriumParams I κ J)
        (menu : GovernanceFeedbackAndAmendment.GovernanceMenu I)
        (b : InvariantDomainAndTruncation.DomainBounds)
        (Good : Set (ESCBookBudgetDynamics.EndogenousState I P J)),
      GoodStates par menu b Good → Good ⊆ ViableForever par menu b) ∧
    (∀ (par : ComputeEquilibriumParams I κ J)
        (menu : GovernanceFeedbackAndAmendment.GovernanceMenu I)
        (b : InvariantDomainAndTruncation.DomainBounds),
      SuccessorClosure1324 (P := P) par menu b ↔
        GoodStates (P := P) par menu b
          (ViableForever (P := P) par menu b)) ∧
    (idleState ∈ InvariantDomainAndTruncation.InvariantStates
        stationaryParams witnessMenu witnessBounds ∧
      idleState ∉ ViableForever stationaryParams witnessMenu
        witnessBounds) ∧
    (∃ (par : ComputeEquilibriumParams (Fin 1) (Fin 1) (Fin 1))
        (_V : ParamsValid par)
        (menu : GovernanceFeedbackAndAmendment.GovernanceMenu
          (Fin 1))
        (b : InvariantDomainAndTruncation.DomainBounds)
        (s0 : ESCBookBudgetDynamics.EndogenousState (Fin 1) Unit
          (Fin 1)),
      s0 ∈ ViableForever par menu b ∧
      ∀ T : ℕ, ∃ eq : EndogenousEquilibrium par menu b T,
        eq.state 0 = s0) := by
  obtain ⟨par, V, menu, b, s0, -, -, -, -, hviable, -, -, heq, -,
    -, -, -, -⟩ := kernel_witness
  exact ⟨fun (par : ComputeEquilibriumParams I κ J)
      (V : ParamsValid par)
      (menu : GovernanceFeedbackAndAmendment.GovernanceMenu I)
      (b : InvariantDomainAndTruncation.DomainBounds)
      (hbK : 0 < b.Kmin) (hbKc : 0 ≤ b.Kcmin) (T : ℕ)
      (s : ESCBookBudgetDynamics.EndogenousState I P J) =>
      kernelAt_iff_exists_equilibrium (par := par) (V := V)
        (menu := menu) (b := b) hbK hbKc T s,
    fun (par : ComputeEquilibriumParams I κ J)
      (menu : GovernanceFeedbackAndAmendment.GovernanceMenu I)
      (b : InvariantDomainAndTruncation.DomainBounds)
      (Good : Set (ESCBookBudgetDynamics.EndogenousState I P J))
      (hGood : GoodStates par menu b Good) =>
      good_subset_viableForever (par := par) (menu := menu) (b := b)
        Good hGood,
    fun (par : ComputeEquilibriumParams I κ J)
      (menu : GovernanceFeedbackAndAmendment.GovernanceMenu I)
      (b : InvariantDomainAndTruncation.DomainBounds) =>
      successorClosure1324_iff (P := P) (par := par) (menu := menu)
        (b := b),
    ⟨domain_not_viable.1, domain_not_viable.2.2.1⟩,
    ⟨par, V, menu, b, s0, hviable, heq⟩⟩

#print axioms FiniteHorizonEndogenousExistence.acceptance_tests

end FiniteHorizonEndogenousExistence

end
