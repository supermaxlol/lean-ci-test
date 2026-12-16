/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import EndogenousDateConsistency
import GovernanceFeedbackAndAmendment
import InvariantDomainAndTruncation
import ComputeEquilibriumMultiplicityBoundaries
import ContractGovernanceCorrespondence

/-!
# Constitution menu (Stage 1264)

Milestone 3 puts governance choice inside the loop: a finite menu
of constitutions and access regimes (Stage 1253), backward
induction over a finite horizon, no convexification of rules
(Stage 1241 `no_fake_convexity`). This first stage collects the
object later stages choose over: for each constitution in the
menu, held fixed, a Wave A equilibrium and its discounted payoff
value — set-valued, because equilibrium multiplicity (Stage 1245
fibres) is not suppressed by a definite article.

**Deviation recorded: Stage 1256 is not landed.** The design
sketch applied a finite-horizon existence theorem
(`EndogenousEquilibrium`, `endogenous_equilibrium_exists`) that
does not exist in `formal/` at drafting time. This stage
therefore builds on what is landed: Stage 1255's per-date derived
selection, literal `DateConsistency` discharge and clearing at a
domain state, with the constitution and access regime held fixed
at the menu item. `FixedRuleEquilibrium` is that per-date object;
the value is the discounted sum of the Stage 1253 payoff channel
over `T` dates at the fixed rule, which is exactly the quantity
backward induction will later compare across menu items. When
Stage 1256 lands, its path equilibrium restricts to this object
date by date and the value definition is unchanged; the
existence theorem here is conditional on a domain state and the
Stage 1255 regime conditions, named, not on a supplied context
path. No Stage 1256 name is cited.

**Supplied:** the menu and its payoff channels (Stage 1253:
distribution, audit incidence, access value as functions of the
constitution), parameters and domain bounds, a domain state at
the menu item, the Stage 1255 regime conditions, the discount
factor and horizon, and — after existence — the selection among
equilibria. **Derived:** the singleton menu and its fixed
successor, per-constitution equilibrium with clearing and
consistency, nonemptiness of the value correspondence, existence
of a selection over the finite menu, and the value formula.

* `singleton_successor_fixed`: at a singleton menu the Stage 1253
  rule successor is constantly the menu item, whatever the
  agenda proposes — Stage 1244's `rule_fixed` recovered as a
  derived special case of menu selection, not an assumption.
* `menu_constitution_equilibrium_exists`: a domain state at
  constitution `c` and access regime `r`, satisfying the Stage
  1255 regime, is a fixed-rule equilibrium at the singleton menu,
  with literal `DateConsistency` and clearing at unit cost
  (Stage 1255). The values collected here are *fixed-rule*
  values: voting is switched off inside each menu item.
* `menu_values_nonempty`: the value correspondence governance
  will choose over is inhabited at every menu item where the
  existence hypotheses hold.
* `value_selection_exists`: a selection of one equilibrium and
  one value per menu item exists (choice over the finite menu).
  The selection is data thereafter: different selections are
  different governance games (Stage 1245).
* `equilibrium_value_formula`: at the fixed rule the discounted
  value is the annuity factor times the per-date payoff; at
  discount one it is `T` times the payoff. Finite horizon needs
  no contraction, so discount one is allowed and stated.
* `menu_value_not_unique` (NEGATIVE): equilibrium selection at
  one constitution is not unique — the issuance rate in the
  derived selection can be raised freely, giving a distinct
  equilibrium at the same menu item — yet the landed payoff
  channels do not see that fibre, so those two equilibria have
  equal value: multiplicity in the selection need not move the
  value, and value multiplicity needs payoff-relevant variation,
  stated conditionally (distinct per-date payoffs give distinct
  values at discount one). Transported: Stage 1253
  `median_blocks_clearing` — a constitution can have a
  fixed-rule equilibrium while its required distribution is
  refused once voting is switched on, so fixed-rule values are
  not governed-equilibrium values.
* `menu_regressions`: constant payoff channels make every menu
  item payoff-equal at the same shares (the null case: governance
  is payoff-irrelevant when channels are); the value set is the
  fibre of the value map in the Stage 1245 sense; Stage 1241
  `no_fake_convexity` restated — the menu is finite selection,
  never a convex combination of constitutions.
* `constitution_menu_witness`: non-vacuity. Extending the Stage
  1255 witness instance to a two-constitution menu whose
  distribution channel reads the constitution version, both menu
  items have fixed-rule equilibria with clearing, both value
  sets are nonempty, and the values at horizon two and discount
  one are distinct and computed. Every hypothesis of the
  existence theorem is discharged at a concrete economy; the
  Stage 1244 vacuity audited in Stage 1247 is not repeated.

**Built on.** Stage 1253 (menu, payoff channels, rule successor,
`median_blocks_clearing`), Stage 1254 (invariant domain), Stage
1255 (derived selection, regime, consistency, clearing,
witness), Stage 1245 (fibres, multiplicity boundaries), Stage
1241 (`no_fake_convexity`), Stage 1244 (`DateConsistency` form),
Stage 1238 (governance ranges inside the domain).

**Status: PARTIAL.** Fixed-rule, per-date equilibrium object
pending Stage 1256's path existence; selection-dependent
values; payoff channels supplied. Draft, not yet compiled; CI is
the first compiler. Manifest, lakefile and axiom-log entries
follow CI confirmation.

**Not claimed.** That fixed-rule values survive switching voting
on (`median_blocks_clearing` is the failure); uniqueness of
equilibrium or of value at a constitution; that any menu,
channel or discount factor is right; infinite-horizon anything.
-/

noncomputable section

namespace ConstitutionMenu

open Finset
open DynamicComputeEquilibriumState

variable {I κ J P : Type*} [Fintype I] [DecidableEq I] [Fintype κ]
  [Fintype J] [DecidableEq J] [Nonempty I] [Nonempty J]

/-- The singleton menu at one constitution and access regime:
channels inherited from the ambient menu, identity agendas. The
fixed-rule economy at a menu item is equilibrium at this menu. -/
def singletonMenu
    (menu : GovernanceFeedbackAndAmendment.GovernanceMenu I)
    (c : ComputeConstitutionalAmendments.Constitution)
    (r : ComputeParticipationAccessGovernance.AccessRegime I) :
    GovernanceFeedbackAndAmendment.GovernanceMenu I where
  constitutions := {c}
  accessRegimes := {r}
  agenda := id
  agendaAccess := id
  distribution := menu.distribution
  auditIncidence := menu.auditIncidence
  accessValue := menu.accessValue

#print axioms ConstitutionMenu.singletonMenu

/-- A fixed-rule equilibrium at menu item `(c, r)`: a domain
state whose constitution and access regime are that item, in the
Stage 1254 invariant domain at the singleton menu, with a Stage
1255 derived selection satisfying the regime conditions.
Clearing and literal `DateConsistency` are theorems about this
object (`menu_constitution_equilibrium_exists`), not fields.
Each field carries its own type on its own line. -/
structure FixedRuleEquilibrium
    (par : ComputeEquilibriumParams I κ J)
    (b : InvariantDomainAndTruncation.DomainBounds)
    (menu : GovernanceFeedbackAndAmendment.GovernanceMenu I)
    (c : ComputeConstitutionalAmendments.Constitution)
    (r : ComputeParticipationAccessGovernance.AccessRegime I) where
  s : ESCBookBudgetDynamics.EndogenousState I P J
  sel : EndogenousDateConsistency.DerivedSelection J
  hs : s ∈ InvariantDomainAndTruncation.InvariantStates par
    (singletonMenu menu c r) b
  hconst : s.constitution = c
  haccess : s.access = r
  hr : EndogenousDateConsistency.DerivedRegime par b s sel

#print axioms ConstitutionMenu.FixedRuleEquilibrium

/-- Discounted payoff value of a fixed-rule equilibrium over `T`
dates at discount `β`: the Stage 1253 payoff channel at the
equilibrium shares and the fixed constitution, summed with
discount weights. The constitution does not move inside the
sum; that is what "fixed-rule value" means. -/
def equilibriumValue
    (menu : GovernanceFeedbackAndAmendment.GovernanceMenu I)
    (β : ℝ) (T : ℕ)
    (c : ComputeConstitutionalAmendments.Constitution)
    {par : ComputeEquilibriumParams I κ J}
    {b : InvariantDomainAndTruncation.DomainBounds}
    {r : ComputeParticipationAccessGovernance.AccessRegime I}
    (eq : FixedRuleEquilibrium (P := P) par b menu c r) (i : I) : ℝ :=
  ∑ t ∈ Finset.range T, β ^ t
    * GovernanceFeedbackAndAmendment.amendmentPayoff menu eq.s.x c i

#print axioms ConstitutionMenu.equilibriumValue

/-- The value correspondence at a menu item: every discounted
value of every fixed-rule equilibrium there. Set-valued because
equilibrium multiplicity (Stage 1245) persists; governance
choice later maximises over selections from this correspondence,
and the selection is named data, not hidden. -/
def menuEquilibriumValues
    (par : ComputeEquilibriumParams I κ J)
    (b : InvariantDomainAndTruncation.DomainBounds)
    (menu : GovernanceFeedbackAndAmendment.GovernanceMenu I)
    (β : ℝ) (T : ℕ)
    (c : ComputeConstitutionalAmendments.Constitution)
    (r : ComputeParticipationAccessGovernance.AccessRegime I)
    (i : I) : Set ℝ :=
  {v | ∃ eq : FixedRuleEquilibrium (P := P) par b menu c r,
    equilibriumValue menu β T c eq i = v}

#print axioms ConstitutionMenu.menuEquilibriumValues

/-- A selection over the menu: one fixed-rule equilibrium and
one value per menu item, with the value derived to lie in the
value correspondence. Existence is proved in
`value_selection_exists`; thereafter the selection is supplied
data, and different selections are different governance games.
Each field carries its own type on its own line. -/
structure MenuEquilibrium
    (par : ComputeEquilibriumParams I κ J)
    (b : InvariantDomainAndTruncation.DomainBounds)
    (menu : GovernanceFeedbackAndAmendment.GovernanceMenu I)
    (β : ℝ) (T : ℕ) where
  eqOf : ∀ (c : ComputeConstitutionalAmendments.Constitution),
    c ∈ menu.constitutions →
    ∀ (r : ComputeParticipationAccessGovernance.AccessRegime I),
      r ∈ menu.accessRegimes →
      FixedRuleEquilibrium (P := P) par b menu c r
  valueOf : ComputeConstitutionalAmendments.Constitution →
    ComputeParticipationAccessGovernance.AccessRegime I → I → ℝ
  value_mem : ∀ (c : ComputeConstitutionalAmendments.Constitution)
    (_hc : c ∈ menu.constitutions)
    (r : ComputeParticipationAccessGovernance.AccessRegime I)
    (_hr : r ∈ menu.accessRegimes) (i : I),
    valueOf c r i ∈ menuEquilibriumValues (P := P) par b menu β T c r i

#print axioms ConstitutionMenu.MenuEquilibrium

omit [Nonempty I] in
/-- **The singleton successor is fixed.** At a singleton menu the
Stage 1253 rule successor returns the menu item itself, whatever
coalitions prefer: the agenda is the identity and the only
adoptable proposal is the status quo. Stage 1244's `rule_fixed`
is thereby a derived special case of menu selection. -/
theorem singleton_successor_fixed
    (menu : GovernanceFeedbackAndAmendment.GovernanceMenu I)
    (c : ComputeConstitutionalAmendments.Constitution)
    (r : ComputeParticipationAccessGovernance.AccessRegime I)
    (x : I → ℝ) :
    GovernanceFeedbackAndAmendment.ruleSuccessor
        (singletonMenu menu c r) x c r = (c, r) := by
  unfold GovernanceFeedbackAndAmendment.ruleSuccessor singletonMenu
  split_ifs <;> rfl

#print axioms ConstitutionMenu.singleton_successor_fixed

omit [Nonempty I] [DecidableEq J] in
/-- **Per-constitution equilibrium exists (fixed rule).** A state
in the Stage 1254 invariant domain at the ambient menu, sitting
at constitution `c` and access regime `r`, with a derived
selection satisfying the Stage 1255 regime, is a fixed-rule
equilibrium at the singleton menu; literal Stage 1244
`DateConsistency` and clearing at unit cost hold there by Stage
1255. Domain membership transports from the ambient menu to the
singleton menu clause by clause: only the two membership clauses
change, and they are exactly `s.constitution = c` and
`s.access = r`. The hypotheses are the named Stage 1255
conditions; no context path is supplied. -/
theorem menu_constitution_equilibrium_exists
    (par : ComputeEquilibriumParams I κ J) (V : ParamsValid par)
    (menu : GovernanceFeedbackAndAmendment.GovernanceMenu I)
    (b : InvariantDomainAndTruncation.DomainBounds)
    (c : ComputeConstitutionalAmendments.Constitution)
    (r : ComputeParticipationAccessGovernance.AccessRegime I)
    (s : ESCBookBudgetDynamics.EndogenousState I P J)
    (sel : EndogenousDateConsistency.DerivedSelection J)
    (hs : s ∈ InvariantDomainAndTruncation.InvariantStates par
      menu b)
    (hbK : 0 < b.Kmin) (hbKc : 0 ≤ b.Kcmin)
    (hconst : s.constitution = c) (haccess : s.access = r)
    (hr : EndogenousDateConsistency.DerivedRegime par b s sel) :
    ∃ eq : FixedRuleEquilibrium (P := P) par b menu c r,
      FiniteHorizonComputeEquilibriumExistence.DateConsistency par
        (InvariantDomainAndTruncation.truncationOf par b)
        (EndogenousDateConsistency.ctxOf par s sel)
        s.toDynamicState ∧
      ComputeMarketClearingMap.ClearingSelection par
        (InvariantDomainAndTruncation.truncationOf par b)
        (EndogenousDateConsistency.ctxOf par s sel)
        s.toDynamicState
        (JointComputeFactorChoice.unitCost par.q par.a) ∧
      eq.s = s ∧ eq.sel = sel := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, -, -, h13, h14,
    h15⟩ := hs
  have hs' : s ∈ InvariantDomainAndTruncation.InvariantStates par
      (singletonMenu menu c r) b :=
    ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10,
      Finset.mem_singleton.mpr hconst,
      Finset.mem_singleton.mpr haccess, h13, h14, h15⟩
  exact ⟨⟨s, sel, hs', hconst, haccess, hr⟩,
    EndogenousDateConsistency.ctxOf_consistency par V
      (singletonMenu menu c r) b s sel hs' hbK hbKc hr,
    EndogenousDateConsistency.derived_clearing par V
      (singletonMenu menu c r) b s sel hs' hbK hbKc hr,
    rfl, rfl⟩

#print axioms ConstitutionMenu.menu_constitution_equilibrium_exists

omit [Nonempty I] [DecidableEq J] in
/-- **The value correspondence is inhabited.** At every menu
item where the existence hypotheses hold, the set of discounted
fixed-rule values is nonempty: governance choice over the menu
is choice over inhabited correspondences, and emptiness cannot
be smuggled in as a silent veto. -/
theorem menu_values_nonempty
    (par : ComputeEquilibriumParams I κ J) (V : ParamsValid par)
    (menu : GovernanceFeedbackAndAmendment.GovernanceMenu I)
    (b : InvariantDomainAndTruncation.DomainBounds)
    (β : ℝ) (T : ℕ)
    (c : ComputeConstitutionalAmendments.Constitution)
    (r : ComputeParticipationAccessGovernance.AccessRegime I)
    (s : ESCBookBudgetDynamics.EndogenousState I P J)
    (sel : EndogenousDateConsistency.DerivedSelection J)
    (hs : s ∈ InvariantDomainAndTruncation.InvariantStates par
      menu b)
    (hbK : 0 < b.Kmin) (hbKc : 0 ≤ b.Kcmin)
    (hconst : s.constitution = c) (haccess : s.access = r)
    (hr : EndogenousDateConsistency.DerivedRegime par b s sel)
    (i : I) :
    (menuEquilibriumValues (P := P) par b menu β T c r i).Nonempty := by
  obtain ⟨eq, -, -, -, -⟩ :=
    menu_constitution_equilibrium_exists par V menu b c r s sel hs
      hbK hbKc hconst haccess hr
  exact ⟨equilibriumValue menu β T c eq i, eq, rfl⟩

#print axioms ConstitutionMenu.menu_values_nonempty

-- Classical decidability for the menu finset membership tests
-- in the selection below; statement unchanged.
open Classical in
omit [DecidableEq J] [Nonempty I] in
/-- **A selection over the finite menu exists.** Given a
fixed-rule equilibrium at every menu item, choice over the
finite menu gives one equilibrium and one value per item, the
value lying in the value correspondence by construction. The
selection is thereafter supplied data: Stage 1245 multiplicity
means different selections are different governance games, and
later stages must name which selection they maximise over. -/
theorem value_selection_exists
    (par : ComputeEquilibriumParams I κ J)
    (b : InvariantDomainAndTruncation.DomainBounds)
    (menu : GovernanceFeedbackAndAmendment.GovernanceMenu I)
    (β : ℝ) (T : ℕ)
    (h : ∀ (c : ComputeConstitutionalAmendments.Constitution),
      c ∈ menu.constitutions →
      ∀ (r : ComputeParticipationAccessGovernance.AccessRegime I),
        r ∈ menu.accessRegimes →
        ∃ _eq : FixedRuleEquilibrium (P := P) par b menu c r, True) :
    ∃ _sel : MenuEquilibrium (P := P) par b menu β T, True := by
  choose eqOf _heq using h
  refine ⟨⟨eqOf,
    fun (c : ComputeConstitutionalAmendments.Constitution)
        (r : ComputeParticipationAccessGovernance.AccessRegime I)
        (i : I) =>
      if hc : c ∈ menu.constitutions then
        if hr : r ∈ menu.accessRegimes then
          equilibriumValue menu β T c (eqOf c hc r hr) i
        else 0
      else 0,
    fun (c : ComputeConstitutionalAmendments.Constitution)
        (hc : c ∈ menu.constitutions)
        (r : ComputeParticipationAccessGovernance.AccessRegime I)
        (hr : r ∈ menu.accessRegimes) (i : I) => ?_⟩, trivial⟩
  simp only [dite_eq_left hc, dite_eq_left hr]
  exact ⟨eqOf c hc r hr, rfl⟩

#print axioms ConstitutionMenu.value_selection_exists

omit [DecidableEq J] [Nonempty I] in
/-- **Value formula at the fixed rule.** The discounted value is
the annuity factor times the per-date payoff, because neither
the constitution nor the shares move inside the sum; at discount
one — allowed, finite horizon needs no contraction — it is `T`
times the payoff. Backward induction later replaces the constant
per-date payoff with continuation values; this is the base case
it must recover when the menu is a singleton. -/
theorem equilibrium_value_formula
    (menu : GovernanceFeedbackAndAmendment.GovernanceMenu I)
    (β : ℝ) (T : ℕ)
    (c : ComputeConstitutionalAmendments.Constitution)
    {par : ComputeEquilibriumParams I κ J}
    {b : InvariantDomainAndTruncation.DomainBounds}
    {r : ComputeParticipationAccessGovernance.AccessRegime I}
    (eq : FixedRuleEquilibrium (P := P) par b menu c r) (i : I) :
    equilibriumValue menu β T c eq i
      = (∑ t ∈ Finset.range T, β ^ t)
        * GovernanceFeedbackAndAmendment.amendmentPayoff menu
          eq.s.x c i ∧
    equilibriumValue menu 1 T c eq i
      = T * GovernanceFeedbackAndAmendment.amendmentPayoff menu
          eq.s.x c i := by
  constructor
  · unfold equilibriumValue
    rw [Finset.sum_mul]
  · unfold equilibriumValue
    simp [Finset.sum_const, Finset.card_range, nsmul_eq_mul]

#print axioms ConstitutionMenu.equilibrium_value_formula

omit [DecidableEq J] [Nonempty I] in
/-- **NEGATIVE: selection is not unique, and fixed-rule value is
not governed value.** Four legs. (1) At any fixed-rule
equilibrium, raising the derived selection's issuance rate by
one gives a distinct fixed-rule equilibrium at the same menu
item: the regime conditions bound the issuance rate below only,
so equilibrium selection at a constitution is not unique.
(2) Those two equilibria have equal value at every discount and
horizon: the landed payoff channels read shares and the
constitution only, so this fibre of the equilibrium set is
payoff-irrelevant — multiplicity in the selection need not move
the value, and transporting a Stage 1245 dispatch fibre through
these channels likewise changes nothing. (3) Value multiplicity
is therefore conditional on payoff-relevant variation: two
equilibria at one constitution with distinct per-date payoffs
have distinct values at discount one and positive horizon.
(4) Transported Stage 1253 `median_blocks_clearing`: a decisive
coalition can refuse every distribution in the required
interval, so a constitution's fixed-rule value — voting switched
off — is not its value once governance choice is switched on.
"The value of constitution `c`" is defined only relative to a
selection and a voting rule; both must be named. -/
theorem menu_value_not_unique
    (par : ComputeEquilibriumParams I κ J)
    (b : InvariantDomainAndTruncation.DomainBounds)
    (menu : GovernanceFeedbackAndAmendment.GovernanceMenu I)
    (c : ComputeConstitutionalAmendments.Constitution)
    (r : ComputeParticipationAccessGovernance.AccessRegime I)
    (eq : FixedRuleEquilibrium (P := P) par b menu c r) :
    (∃ eq' : FixedRuleEquilibrium (P := P) par b menu c r,
      eq'.sel ≠ eq.sel ∧
      ∀ (β : ℝ) (T : ℕ) (i : I),
        equilibriumValue menu β T c eq' i
          = equilibriumValue menu β T c eq i) ∧
    (∀ (eq₁ eq₂ : FixedRuleEquilibrium (P := P) par b menu c r) (T : ℕ)
        (i : I), 0 < T →
      GovernanceFeedbackAndAmendment.amendmentPayoff menu
          eq₁.s.x c i
        ≠ GovernanceFeedbackAndAmendment.amendmentPayoff menu
          eq₂.s.x c i →
      equilibriumValue menu 1 T c eq₁ i
        ≠ equilibriumValue menu 1 T c eq₂ i) ∧
    (VotingPower.Decisive (fun _ : Fin 3 => (1 : ℝ)) (1 / 2)
        {0, 1} ∧
      ∀ p : ℝ, 3 / 4 ≤ p → p ≤ 1 →
        ∀ i ∈ ({0, 1} : Finset (Fin 3)),
          -|p - ![0, 0, 1] i| < -|(0 : ℝ) - ![0, 0, 1] i|) := by
  refine ⟨⟨⟨eq.s,
      ⟨eq.sel.L, eq.sel.D, eq.sel.alloc, eq.sel.x, eq.sel.γi + 1,
        eq.sel.lamUsed, eq.sel.retained⟩,
      eq.hs, eq.hconst, eq.haccess,
      ⟨eq.hr.hμ, eq.hr.hμsum, eq.hr.hθ0, eq.hr.hθ1, eq.hr.hucost,
        eq.hr.hLpos, eq.hr.hLeq, eq.hr.hfix, eq.hr.hD, eq.hr.hspend,
        eq.hr.hallocReq, eq.hr.hallocBR, eq.hr.hallocLe, eq.hr.hret,
        eq.hr.hinvCLe, by linarith [eq.hr.hγi], eq.hr.hlam,
        eq.hr.hxsum, eq.hr.hxBR⟩⟩, ?_, fun β T i => rfl⟩,
    fun eq₁ eq₂ T i hT hpay hval => ?_,
    GovernanceFeedbackAndAmendment.median_blocks_clearing⟩
  · intro hsel
    have hγi : eq.sel.γi + 1 = eq.sel.γi :=
      congrArg EndogenousDateConsistency.DerivedSelection.γi hsel
    linarith
  · rw [(equilibrium_value_formula menu 1 T c eq₁ i).2,
      (equilibrium_value_formula menu 1 T c eq₂ i).2] at hval
    exact hpay (mul_left_cancel₀
      (by exact_mod_cast hT.ne' : (T : ℝ) ≠ 0) hval)

#print axioms ConstitutionMenu.menu_value_not_unique

omit [DecidableEq J] [Nonempty I] in
/-- **Regressions.** (1) Null case: constant payoff channels
make every constitution payoff-equal at the same shares, so menu
choice is payoff-irrelevant exactly when the channels are — the
value differences later stages maximise over come from the
channels, not from the menu formalism. (2) The value set at a
menu item is the fibre of the equilibrium-value map in the Stage
1245 sense: membership is sharing the value, and every
equilibrium lies in its own value's identified set. (3) Stage
1241 `no_fake_convexity` transported: the midpoint constitution
has a different decisive family from both endpoints, so the
menu is finite selection and never a convex combination of
constitutions — there is no Kakutani over rules, and backward
induction over the finite menu is the method. -/
theorem menu_regressions
    (menu : GovernanceFeedbackAndAmendment.GovernanceMenu I) :
    (∀ (c₁ c₂ : ComputeConstitutionalAmendments.Constitution)
        (x : I → ℝ) (i : I),
      menu.distribution c₁ = menu.distribution c₂ →
      menu.auditIncidence c₁ = menu.auditIncidence c₂ →
      menu.accessValue c₁ = menu.accessValue c₂ →
      GovernanceFeedbackAndAmendment.amendmentPayoff menu x c₁ i
        = GovernanceFeedbackAndAmendment.amendmentPayoff menu
          x c₂ i) ∧
    (∀ (par : ComputeEquilibriumParams I κ J)
        (b : InvariantDomainAndTruncation.DomainBounds)
        (β : ℝ) (T : ℕ)
        (c : ComputeConstitutionalAmendments.Constitution)
        (r : ComputeParticipationAccessGovernance.AccessRegime I)
        (i : I) (eq : FixedRuleEquilibrium (P := P) par b menu c r),
      eq ∈ ComputeEquilibriumMultiplicityBoundaries.IdentifiedSet
        (fun eq' : FixedRuleEquilibrium (P := P) par b menu c r =>
          equilibriumValue menu β T c eq' i)
        (equilibriumValue menu β T c eq i) ∧
      ∀ v : ℝ, v ∈ menuEquilibriumValues (P := P) par b menu β T c r i ↔
        ∃ eq' : FixedRuleEquilibrium (P := P) par b menu c r,
          eq' ∈ ComputeEquilibriumMultiplicityBoundaries.IdentifiedSet
            (fun eq'' : FixedRuleEquilibrium (P := P) par b menu c r =>
              equilibriumValue menu β T c eq'' i) v) ∧
    (∃ (c₁ c₂ : ComputeConstitutionalAmendments.Constitution)
        (w : Fin 3 → ℝ) (S T : Finset (Fin 3)),
      VotingPower.Decisive w c₁.quota S ∧
      ¬ VotingPower.Decisive w
          (ContractGovernanceCorrespondence.midpointConstitution
            c₁ c₂).quota S ∧
      VotingPower.Decisive w
        (ContractGovernanceCorrespondence.midpointConstitution
          c₁ c₂).quota T ∧
      ¬ VotingPower.Decisive w c₂.quota T) := by
  refine ⟨fun c₁ c₂ x i hd ha hv => by
      unfold GovernanceFeedbackAndAmendment.amendmentPayoff
      rw [hd, ha, hv],
    fun par b β T c r i eq => ⟨rfl, fun v => ⟨fun hv => ?_,
      fun ⟨eq', heq'⟩ => ⟨eq', heq'⟩⟩⟩, ?_⟩
  · obtain ⟨eq', heq'⟩ := hv
    exact ⟨eq', heq'⟩
  · obtain ⟨c₁, c₂, w, S, T, h1, h2, h3, h4, -⟩ :=
      ContractGovernanceCorrespondence.no_fake_convexity
    exact ⟨c₁, c₂, w, S, T, h1, h2, h3, h4⟩

#print axioms ConstitutionMenu.menu_regressions

open Classical in
/-- **Non-vacuity witness.** The Stage 1255 witness economy,
extended to a two-constitution menu whose distribution channel
reads the constitution version (audit incidence and access value
zero): the witness constitution and the same constitution with
version raised by one. Both menu items have fixed-rule
equilibria — the second at the witness state with its
constitution field replaced, every other field unchanged, so
domain membership and the regime conditions transport field by
field — both value sets at horizon two and discount one are
inhabited, and the values are computed and distinct:
`2 * version` against `2 * (version + 1)` at full ownership.
Every hypothesis of `menu_constitution_equilibrium_exists` is
discharged at a concrete economy, and menu choice between the
two items is payoff-relevant through the channel. The Stage
1244 vacuity audited in Stage 1247 is not repeated. -/
theorem constitution_menu_witness :
    ∃ (par : ComputeEquilibriumParams (Fin 1) (Fin 1) (Fin 1))
      (_V : ParamsValid par)
      (menu : GovernanceFeedbackAndAmendment.GovernanceMenu (Fin 1))
      (b : InvariantDomainAndTruncation.DomainBounds)
      (c c' : ComputeConstitutionalAmendments.Constitution)
      (r : ComputeParticipationAccessGovernance.AccessRegime
        (Fin 1))
      (v v' : ℝ),
      c ∈ menu.constitutions ∧ c' ∈ menu.constitutions ∧
      r ∈ menu.accessRegimes ∧ c'.version = c.version + 1 ∧
      v ∈ menuEquilibriumValues (P := Unit) par b menu 1 2 c r 0 ∧
      v' ∈ menuEquilibriumValues (P := Unit) par b menu 1 2 c' r 0 ∧
      v = 2 * c.version ∧ v' = 2 * (c.version + 1) ∧ v ≠ v' ∧
      (∃ eq : FixedRuleEquilibrium (P := Unit) par b menu c r,
        eq.s.constitution = c) ∧
      (∃ eq : FixedRuleEquilibrium (P := Unit) par b menu c' r,
        eq.s.constitution = c') := by
  obtain ⟨par, V, menu₀, b, s, sel, hs, hbK, hbKc, hr, -, -, -, -,
    -⟩ := EndogenousDateConsistency.consistency_witness
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, -, h12, h13,
    h14, h15⟩ := hs
  set c' : ComputeConstitutionalAmendments.Constitution :=
    {s.constitution with version := s.constitution.version + 1}
    with hc'
  set menu : GovernanceFeedbackAndAmendment.GovernanceMenu (Fin 1) :=
    ⟨{s.constitution, c'}, menu₀.accessRegimes, id, id,
      fun k => (k.version : ℝ), fun _ => 0, fun _ => 0⟩ with hmenu
  have hx0 : s.x 0 = 1 := by
    have hsum := h6.2
    rwa [Fin.sum_univ_one] at hsum
  have hs2 : s ∈ InvariantDomainAndTruncation.InvariantStates par
      menu b :=
    ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10,
      Finset.mem_insert_self _ _, h12, h13, h14, h15⟩
  obtain ⟨eq, -, -, heqs, -⟩ :=
    menu_constitution_equilibrium_exists par V menu b
      s.constitution s.access s sel hs2 hbK hbKc rfl rfl hr
  set s' : ESCBookBudgetDynamics.EndogenousState (Fin 1) Unit
      (Fin 1) :=
    ⟨⟨s.K, s.Kc, s.x, s.ℓ, s.budget, c', s.access, s.book⟩,
      s.stocks⟩ with hs'def
  have hs' : s' ∈ InvariantDomainAndTruncation.InvariantStates
      par menu b :=
    ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10,
      Finset.mem_insert_of_mem (Finset.mem_singleton_self _),
      h12, h13, h14, h15⟩
  have hr' : EndogenousDateConsistency.DerivedRegime par b s'
      sel :=
    ⟨hr.hμ, hr.hμsum, hr.hθ0, hr.hθ1, hr.hucost, hr.hLpos,
      hr.hLeq, hr.hfix, hr.hD, hr.hspend, hr.hallocReq,
      hr.hallocBR, hr.hallocLe, hr.hret, hr.hinvCLe, hr.hγi,
      hr.hlam, hr.hxsum, hr.hxBR⟩
  obtain ⟨eq', -, -, heq's, -⟩ :=
    menu_constitution_equilibrium_exists par V menu b c' s.access
      s' sel hs' hbK hbKc rfl rfl hr'
  have hv : equilibriumValue menu 1 2 s.constitution eq 0
      = 2 * s.constitution.version := by
    rw [(equilibrium_value_formula menu 1 2 s.constitution eq
      0).2, heqs]
    unfold GovernanceFeedbackAndAmendment.amendmentPayoff
    show 2 * (s.x 0 * (s.constitution.version : ℝ) - 0 + 0)
      = 2 * s.constitution.version
    rw [hx0]
    ring
  have hv' : equilibriumValue menu 1 2 c' eq' 0
      = 2 * (s.constitution.version + 1) := by
    rw [(equilibrium_value_formula menu 1 2 c' eq' 0).2, heq's]
    unfold GovernanceFeedbackAndAmendment.amendmentPayoff
    show 2 * (s.x 0 * (c'.version : ℝ) - 0 + 0)
      = 2 * (s.constitution.version + 1)
    rw [hx0, hc']
    simp
  refine ⟨par, V, menu, b, s.constitution, c', s.access,
    equilibriumValue menu 1 2 s.constitution eq 0,
    equilibriumValue menu 1 2 c' eq' 0,
    Finset.mem_insert_self _ _,
    Finset.mem_insert_of_mem (Finset.mem_singleton_self _), h12,
    rfl, ⟨eq, rfl⟩, ⟨eq', rfl⟩, hv, hv', ?_,
    ⟨eq, eq.hconst⟩, ⟨eq', eq'.hconst⟩⟩
  rw [hv, hv']
  intro hcontra
  have hcast : ((s.constitution.version : ℝ))
      = s.constitution.version + 1 := by linarith [hcontra]
  have hnat : s.constitution.version
      = s.constitution.version + 1 := by exact_mod_cast hcast
  omega

#print axioms ConstitutionMenu.constitution_menu_witness

end ConstitutionMenu

end
