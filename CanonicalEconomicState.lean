/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import DynamicComputeEquilibriumState
import ESCBookBudgetDynamics
import InvariantDomainAndTruncation
import ComputeAssetRegister

/-!
# Canonical economic state (Stage 1317)

Milestone 1 of the closure programme opens here. The base already
has the pieces as separate states: Stage 1237
`DynamicComputeEquilibriumState.DynamicState` (goods capital,
compute capital, ownership shares, hours, dated budget,
constitution, access regime, dated book), Stage 1252
`ESCBookBudgetDynamics.EndogenousState` extending it by dated
stocks (cash, reserve, receivables, escrow, serviceable slice,
event history, dispute record), Stage 1148
`ComputeAssetRegister.Register` (the operator-level physical
register), and Stage 1254 `InvariantDomainAndTruncation.InvariantStates`
(the invariant domain over the endogenous state). No one type was
shared by all subsystems: the register lived outside the state,
claims lived outside the state, and coherence between register,
budget, book and stocks was a relation between separate objects
(Stage 1237 `Coherent`), not a property of one state.

This stage defines that one type. `State` extends Stage 1252's
`EndogenousState` — hence, by inheritance, Stage 1237's
`DynamicState` — and adds exactly the three fields the base kept
outside: the Stage 1148 register, the per-household claims, and
the date at which the register and stocks are read. Capital,
compute capacity, cash, reserves, ownership, claims, escrow and
institutional state (constitution, access regime, dispute record)
are then fields of one object, with named accessors below.
Nothing is restated: every inherited field is the original field
of the original structure, imported, and every cited result is
the original theorem.

**Canonical core definitions note.** The accessors `capital`,
`computeCapacity`, `cash`, `reserve`, `escrow`, `ownership` and
`institutional` are the canonical names for these quantities from
this stage on; later closure stages should read them through
`State`, not through subsystem-local copies. Two limits are named
honestly. First, the consolidation item merged into this stage —
canonical definitions for the copies in Stages 250–355, with
copy-equality lemmas — is not discharged here: those copies are
not re-routed, and no equality between a copy and a definition
here is claimed; that re-routing remains for Stage 1362. Second,
Stage 409's `CanonicalState.State` is an earlier, separate
canonical state (household resources, ownership matrix, reserves,
protection pool); it is not imported, not restated, and no
identification between it and this `State` is claimed.

**Results.**

* `State`: the shared state type, extending Stage 1252
  `EndogenousState` by register, claims and date.
* `capital`, `computeCapacity`, `cash`, `reserve`, `escrow`,
  `ownership`, `institutional`: the canonical accessors, proved
  equal to the fields they name (`accessors_eq_fields`).
* `Coherent`: coherence as a property of one state — shares on
  the simplex, register valid with aggregate serviceable stock
  equal to the compute stock, dated serviceable slice equal to
  the register slice at the state's date, budget receipts equal
  to book receipts with opening cash and reserve equal to the
  dated stocks, non-negative stocks, reserve inside cash,
  non-negative escrow, non-negative claims.
* `projectDynamic`, `projectEndogenous`, `ofEndogenous`:
  projections to the Stage 1237 and Stage 1252 states and the
  lift back, with round-trip identities
  (`projections_roundtrip`): projecting a lift returns the
  original endogenous state, and lifting a projection at the
  state's own register, claims and date returns the state.
* `coherent_implies_dynamic_coherent`: coherence of the canonical
  state gives Stage 1237 `Coherent` of its dynamic projection at
  its register and date, so Stage 1237
  `register_budget_book_coherence` applies to the canonical state
  unchanged (`coherent_register_book`).
* `claims_total`: at a coherent state, ownership-weighted claims
  on any total conserve the total, by Stage 1148's claims
  conservation route (`ComputeClaims.claims_conserve` at the
  simplex leg).
* `InDomain`: the Stage 1254 invariant domain read on the
  canonical state — endogenous projection in `InvariantStates`,
  plus coherence — with the projection and lift characterisations
  (`inDomain_projection`, `inDomain_ofEndogenous`).
* `CanonicalStep`: one transition of the shared state — Stage
  1237 `StepWith` on the dynamic projections, Stage 1252
  `stepStocks` on the dated stocks, date advancing by one — with
  its projection to Stage 1237 `Step` (`canonicalStep_projects`).
  Register and claims successors are not pinned by any landed
  stage and are not pinned here; see the NEGATIVE below.
* `witnessState`, `witness_coherent_and_values`: an explicit
  non-vacuity witness — two household types, one operator type,
  goods capital `2`, compute capital `3` matched by a valid
  register with serviceable stock `3` at date `2`, cash `5`,
  reserve `2`, escrow `3 / 2`, shares `1 / 2` each, claims
  `3 / 2` and `5 / 2` — coherent, every value non-degenerate.

**NEGATIVE.**

* `projection_not_injective`: the endogenous (hence dynamic)
  projection does not determine the canonical state. Two states
  over one endogenous state, differing only in claims, and two
  differing only in register, project identically. Register and
  claims are genuine extra data, not recoverable from the
  projection.
* `coherence_not_from_projection`: coherence is not a property
  of the projection. One projection carries a coherent state and
  an incoherent one (zero register against compute stock `3`), so
  no subsystem reading only the endogenous state can decide
  coherence.
* `claims_not_determined_by_ownership`: ownership shares do not
  determine claim levels. The witness and its claims-swapped
  twin are both coherent, share every projection and every share,
  and differ in claims.
* `canonicalStep_claims_not_pinned`: the canonical step does not
  pin the claims successor. From any canonical step there is
  another canonical step to a different successor differing only
  in claims. Claims dynamics remain supplied until a later stage
  derives them; the step relation here does not invent them.

**Built on.** Stage 1237 (`DynamicState`, `StepWith`, `Step`,
`Coherent`, `register_budget_book_coherence`), Stage 1252
(`EndogenousState`, `DatedStocks`, `stepStocks`,
`ClearingQuantities`), Stage 1254 (`DomainBounds`,
`InvariantStates`), Stage 1148 (`Register`, `Register.Valid`,
`Register.Kreg`), and through them the budget, book, constitution
and access types those stages already carry. Claims conservation
is `ComputeClaims.claims_conserve`, cited, not re-derived.

**Status: PARTIAL.** The shared type, its projections, coherence
and domain reading are defined and the round trips proved. What
remains supplied: the register and claims successors in any
transition (no landed stage derives them jointly with the
economic step); the identification of the dated budget and book
path objects with derived objects along a path (Stage 1252
`budgetOf` is the route, not joined here); the re-routing of the
Stages 250–355 definition copies to the canonical names above,
with copy-equality lemmas (Stage 1362); any identification with
Stage 409's earlier canonical state; and household, firm and
price binding to this state, which are Stages 1318–1320. Draft,
not yet compiled; CI is the first compiler. Manifest, lakefile
and axiom-log entries follow CI confirmation.

**Not claimed.** That coherence is preserved by `CanonicalStep`
(successor register and claims are unpinned, so no such claim is
available yet); that every endogenous state lifts coherently
(the NEGATIVE shows it does not); that the domain is nonempty at
general parameters; any equilibrium existence; any number about
a real economy.
-/

noncomputable section

namespace CanonicalEconomicState

variable {I κ J P : Type*} [Fintype I] [DecidableEq I] [Fintype κ]
  [Fintype J] [DecidableEq J] [Nonempty I]

/-- The one state type all subsystems share. It extends Stage
1252's `EndogenousState` — goods capital `K`, compute capital
`Kc`, ownership shares `x`, hours, dated budget, constitution,
access regime and dated book from Stage 1237, plus dated stocks
(cash, reserve, receivables, escrow, serviceable slice, event
history, dispute record) from Stage 1252 — by the three fields
the base kept outside the state: the Stage 1148 operator
register, the per-household claims, and the date at which the
register and stocks are read. Each added field carries its own
type on its own line. -/
structure State (I P J : Type*)
    extends ESCBookBudgetDynamics.EndogenousState I P J where
  register : ComputeAssetRegister.Register J
  claims : I → ℝ
  date : ℕ

#print axioms CanonicalEconomicState.State

/-- Canonical accessor: goods capital. -/
def capital (s : State I P J) : ℝ := s.K

#print axioms CanonicalEconomicState.capital

/-- Canonical accessor: compute capacity, the compute capital
stock the register must reconcile to under `Coherent`. -/
def computeCapacity (s : State I P J) : ℝ := s.Kc

#print axioms CanonicalEconomicState.computeCapacity

/-- Canonical accessor: dated cash. -/
def cash (s : State I P J) : ℝ := s.stocks.cash

#print axioms CanonicalEconomicState.cash

/-- Canonical accessor: reserve earmarking inside cash. -/
def reserve (s : State I P J) : ℝ := s.stocks.reserve

#print axioms CanonicalEconomicState.reserve

/-- Canonical accessor: escrow held outside cash. -/
def escrow (s : State I P J) : ℝ := s.stocks.escrow

#print axioms CanonicalEconomicState.escrow

/-- Canonical accessor: ownership shares by household type. -/
def ownership (s : State I P J) : I → ℝ := s.x

#print axioms CanonicalEconomicState.ownership

/-- Canonical accessor: institutional state — constitution,
access regime and dispute record, the Stage 1230, Stage 1233 and
dispute-finality objects themselves, not copies. -/
def institutional (s : State I P J) :
    ComputeConstitutionalAmendments.Constitution ×
      ComputeParticipationAccessGovernance.AccessRegime I ×
      DisputeFinality.St :=
  (s.constitution, s.access, s.stocks.dispute)

#print axioms CanonicalEconomicState.institutional

omit [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] [Nonempty I] in
/-- The canonical accessors are the fields they name; no accessor
redefines its quantity. -/
theorem accessors_eq_fields (s : State I P J) :
    capital s = s.K ∧ computeCapacity s = s.Kc ∧
      cash s = s.stocks.cash ∧ reserve s = s.stocks.reserve ∧
      escrow s = s.stocks.escrow ∧ ownership s = s.x ∧
      institutional s =
        (s.constitution, s.access, s.stocks.dispute) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

#print axioms CanonicalEconomicState.accessors_eq_fields

/-- Coherence of one canonical state: shares on the simplex;
register valid, its aggregate serviceable stock at the state's
date equal to the compute stock, and the dated serviceable slice
equal to the register slice at that date; budget receipts equal
to book receipts, opening cash and reserve equal to the dated
stocks; non-negative capital stocks; reserve inside cash;
non-negative escrow; non-negative claims. This is Stage 1237
`Coherent` plus the register-slice, opening-stock, escrow and
claims clauses the joined state makes statable. -/
def Coherent (s : State I P J) : Prop :=
  VotedOwnership.Simplex s.x ∧
  s.register.Valid ∧
  s.register.Kreg s.date = s.Kc ∧
  (∀ j : J, s.stocks.serviceable j =
    s.register.serviceable j s.date) ∧
  s.budget.receipts = RecognisedReceipts.receipts s.book ∧
  s.budget.cash0 = s.stocks.cash ∧
  s.budget.reserve0 = s.stocks.reserve ∧
  0 ≤ s.K ∧
  0 ≤ s.Kc ∧
  s.stocks.reserve ≤ s.stocks.cash ∧
  0 ≤ s.stocks.escrow ∧
  ∀ i : I, 0 ≤ s.claims i

#print axioms CanonicalEconomicState.Coherent

/-- Projection to Stage 1237's dynamic state: forget dated
stocks, register, claims and date. -/
def projectDynamic (s : State I P J) :
    DynamicComputeEquilibriumState.DynamicState I P where
  K := s.K
  Kc := s.Kc
  x := s.x
  ℓ := s.ℓ
  budget := s.budget
  constitution := s.constitution
  access := s.access
  book := s.book

#print axioms CanonicalEconomicState.projectDynamic

/-- Projection to Stage 1252's endogenous state: forget register,
claims and date, keep the dated stocks. -/
def projectEndogenous (s : State I P J) :
    ESCBookBudgetDynamics.EndogenousState I P J :=
  ⟨projectDynamic s, s.stocks⟩

#print axioms CanonicalEconomicState.projectEndogenous

/-- Lift of an endogenous state to the canonical state at a
supplied register, claims vector and date. The three supplied
objects are exactly the data the projection forgets. -/
def ofEndogenous (e : ESCBookBudgetDynamics.EndogenousState I P J)
    (r : ComputeAssetRegister.Register J) (c : I → ℝ) (t : ℕ) :
    State I P J :=
  ⟨e, r, c, t⟩

#print axioms CanonicalEconomicState.ofEndogenous

omit [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] [Nonempty I] in
/-- **Projection round trips.** Projecting a lift returns the
original endogenous state and its dynamic projection; lifting a
projection at the state's own register, claims and date returns
the state; and the projections preserve every shared field. The
canonical state is the endogenous state plus exactly register,
claims and date — no field is altered, duplicated or lost. -/
theorem projections_roundtrip
    (e : ESCBookBudgetDynamics.EndogenousState I P J)
    (r : ComputeAssetRegister.Register J) (c : I → ℝ) (t : ℕ)
    (s : State I P J) :
    projectEndogenous (ofEndogenous e r c t) = e ∧
      projectDynamic (ofEndogenous e r c t) = e.toDynamicState ∧
      ofEndogenous (projectEndogenous s) s.register s.claims
          s.date = s ∧
      (projectEndogenous s).K = s.K ∧
      (projectEndogenous s).Kc = s.Kc ∧
      (projectEndogenous s).x = s.x ∧
      (projectEndogenous s).stocks = s.stocks ∧
      (projectDynamic s).constitution = s.constitution ∧
      (projectDynamic s).access = s.access ∧
      (projectDynamic s).book = s.book :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

#print axioms CanonicalEconomicState.projections_roundtrip

omit [DecidableEq I] [Fintype κ] [DecidableEq J] [Nonempty I] in
/-- Coherence of the canonical state gives Stage 1237 `Coherent`
of its dynamic projection at its register and date, at any
parameters: the Stage 1237 clauses are a subset of the canonical
clauses. -/
theorem coherent_implies_dynamic_coherent
    (par : DynamicComputeEquilibriumState.ComputeEquilibriumParams
      I κ J)
    (s : State I P J) (hs : Coherent s) :
    DynamicComputeEquilibriumState.Coherent par
      (projectDynamic s) s.register s.date := by
  obtain ⟨hsimplex, -, hKreg, -, hreceipts, -, -, hK, hKc, -, -,
    -⟩ := hs
  exact ⟨hsimplex, hKreg, hreceipts, hK, hKc⟩

#print axioms CanonicalEconomicState.coherent_implies_dynamic_coherent

omit [DecidableEq I] [Fintype κ] [DecidableEq J] [Nonempty I] in
/-- **Register, budget and book coherence on the canonical
state.** Stage 1237 `register_budget_book_coherence`, cited at
the dynamic projection: shares on the simplex, owner claims
reconcile to the compute stock with the cash-flow split by
outflow cause, and the dated cash identity runs on settled book
receipts. No identity is re-derived here. -/
theorem coherent_register_book
    (par : DynamicComputeEquilibriumState.ComputeEquilibriumParams
      I κ J)
    (s : State I P J) (hs : Coherent s) :
    VotedOwnership.Simplex s.x ∧
      (∀ (α : I → ℝ), ∑ i, α i = 1 → ∀ (p q c δct : ℝ),
        δct * s.Kc = (∑ j, s.register.wear j s.date) +
            (∑ j, s.register.retired j s.date) +
            (∑ j, s.register.resold j s.date) →
          (∑ i, α i * (q * s.Kc)) = q * s.Kc ∧
            ComputeClaims.cashFlow p q δct c s.Kc =
              p * s.Kc - q * ((∑ j, s.register.wear j s.date) +
                (∑ j, s.register.retired j s.date) +
                (∑ j, s.register.resold j s.date)) - c) ∧
      (projectDynamic s).budget.cash (s.date + 1) =
        (projectDynamic s).budget.cash s.date +
          RecognisedReceipts.receipts s.book s.date +
          s.budget.resaleProceeds s.date +
          s.budget.financeIn s.date - s.budget.inputCost s.date -
          s.budget.wages s.date - s.budget.maintenance s.date -
          s.budget.capex s.date - s.budget.distributions s.date := by
  classical
  have h : VotedOwnership.Simplex s.x ∧
        (∀ (α : I → ℝ), ∑ i, α i = 1 → ∀ (p q c δct : ℝ),
          δct * s.Kc = (∑ j, s.register.wear j s.date) +
              (∑ j, s.register.retired j s.date) +
              (∑ j, s.register.resold j s.date) →
            (∑ i, α i * (q * s.Kc)) = q * s.Kc ∧
              ComputeClaims.cashFlow p q δct c s.Kc =
                p * s.Kc - q * ((∑ j, s.register.wear j s.date) +
                  (∑ j, s.register.retired j s.date) +
                  (∑ j, s.register.resold j s.date)) - c) ∧
        (projectDynamic s).budget.cash (s.date + 1) =
          (projectDynamic s).budget.cash s.date +
            RecognisedReceipts.receipts s.book s.date +
            s.budget.resaleProceeds s.date +
            s.budget.financeIn s.date - s.budget.inputCost s.date -
            s.budget.wages s.date - s.budget.maintenance s.date -
            s.budget.capex s.date - s.budget.distributions s.date :=
    let hfull :=
      DynamicComputeEquilibriumState.register_budget_book_coherence.{_, _, _, _, 0}
        (I := I) (κ := κ) (J := J) (P := P) par (projectDynamic s)
        s.register s.date
        (coherent_implies_dynamic_coherent par s hs)
    ⟨hfull.1, hfull.2.1, hfull.2.2.1⟩
  exact h

#print axioms CanonicalEconomicState.coherent_register_book

omit [DecidableEq I] [DecidableEq J] [Nonempty I] in
/-- **Ownership-weighted claims conserve.** At a coherent state,
shares weight any total to itself, by
`ComputeClaims.claims_conserve` at the simplex leg of coherence.
The claims field's own total is not pinned by this; see
`claims_not_determined_by_ownership`. -/
theorem claims_total (s : State I P J) (hs : Coherent s)
    (z : ℝ) : ∑ i, s.x i * z = z :=
  ComputeClaims.claims_conserve (H := I) s.x hs.1.2 z

#print axioms CanonicalEconomicState.claims_total

/-- The Stage 1254 invariant domain read on the canonical state:
the endogenous projection lies in `InvariantStates` and the state
is coherent. Domain membership is thereby a property of the one
shared state, with register and claims clauses added to the
Stage 1254 clauses, none removed. -/
def InDomain
    (par : DynamicComputeEquilibriumState.ComputeEquilibriumParams
      I κ J)
    (menu : GovernanceFeedbackAndAmendment.GovernanceMenu I)
    (b : InvariantDomainAndTruncation.DomainBounds)
    (s : State I P J) : Prop :=
  projectEndogenous s ∈
      InvariantDomainAndTruncation.InvariantStates par menu b ∧
    Coherent s

#print axioms CanonicalEconomicState.InDomain

omit [DecidableEq J] [Nonempty I] in
/-- Domain membership projects: a canonical state in the domain
has its endogenous projection in Stage 1254 `InvariantStates` and
is coherent, by definition of `InDomain`. -/
theorem inDomain_projection
    (par : DynamicComputeEquilibriumState.ComputeEquilibriumParams
      I κ J)
    (menu : GovernanceFeedbackAndAmendment.GovernanceMenu I)
    (b : InvariantDomainAndTruncation.DomainBounds)
    (s : State I P J) (hs : InDomain par menu b s) :
    projectEndogenous s ∈
        InvariantDomainAndTruncation.InvariantStates par menu b ∧
      Coherent s :=
  hs

#print axioms CanonicalEconomicState.inDomain_projection

omit [DecidableEq J] [Nonempty I] in
/-- Domain membership lifts: an endogenous state in Stage 1254
`InvariantStates`, lifted at a register, claims vector and date
making the lift coherent, is a canonical state in the domain.
Coherence of the lift is a hypothesis, not automatic; see
`coherence_not_from_projection`. -/
theorem inDomain_ofEndogenous
    (par : DynamicComputeEquilibriumState.ComputeEquilibriumParams
      I κ J)
    (menu : GovernanceFeedbackAndAmendment.GovernanceMenu I)
    (b : InvariantDomainAndTruncation.DomainBounds)
    (e : ESCBookBudgetDynamics.EndogenousState I P J)
    (r : ComputeAssetRegister.Register J) (c : I → ℝ) (t : ℕ)
    (he : e ∈
      InvariantDomainAndTruncation.InvariantStates par menu b)
    (hcoh : Coherent (ofEndogenous e r c t)) :
    InDomain par menu b (ofEndogenous e r c t) :=
  ⟨he, hcoh⟩

#print axioms CanonicalEconomicState.inDomain_ofEndogenous

/-- One transition of the shared state: Stage 1237 `StepWith` at
some selection on the dynamic projections, Stage 1252
`stepStocks` at some recognition fraction and clearing quantities
on the dated stocks, and the date advancing by one. The register
and claims successors are deliberately unpinned: no landed stage
derives them jointly with the economic step, and pinning them
here would invent dynamics. `canonicalStep_claims_not_pinned`
records the consequence. -/
def CanonicalStep
    (par : DynamicComputeEquilibriumState.ComputeEquilibriumParams
      I κ J)
    (s s' : State I P J) : Prop :=
  ∃ (sel : DynamicComputeEquilibriumState.Selection) (ψ : ℝ)
      (q : ESCBookBudgetDynamics.ClearingQuantities J),
    DynamicComputeEquilibriumState.StepWith par sel
        (projectDynamic s) (projectDynamic s') ∧
      s'.stocks = ESCBookBudgetDynamics.stepStocks ψ q s.stocks ∧
      s'.date = s.date + 1

#print axioms CanonicalEconomicState.CanonicalStep

omit [DecidableEq I] [Fintype κ] [Fintype J] [DecidableEq J] [Nonempty I] in
/-- A canonical step projects to a Stage 1237 `Step` of the
dynamic projections and to the Stage 1252 dated-stock update:
every subsystem reading its own projection sees its own landed
transition, unchanged. -/
theorem canonicalStep_projects
    (par : DynamicComputeEquilibriumState.ComputeEquilibriumParams
      I κ J)
    (s s' : State I P J) (hstep : CanonicalStep par s s') :
    DynamicComputeEquilibriumState.Step par (projectDynamic s)
        (projectDynamic s') ∧
      ∃ (ψ : ℝ) (q : ESCBookBudgetDynamics.ClearingQuantities J),
        s'.stocks = ESCBookBudgetDynamics.stepStocks ψ q s.stocks ∧
          s'.date = s.date + 1 := by
  obtain ⟨sel, ψ, q, hwith, hstocks, hdate⟩ := hstep
  exact ⟨⟨sel, hwith⟩, ψ, q, hstocks, hdate⟩

#print axioms CanonicalEconomicState.canonicalStep_projects

omit [DecidableEq I] [DecidableEq J] [Nonempty I] in
/-- Replacing the claims vector of a coherent state by any
non-negative claims vector keeps coherence: no coherence clause
reads claim levels beyond non-negativity. This is the mechanism
behind `claims_not_determined_by_ownership`. -/
theorem coherent_of_claims_nonneg (s : State I P J)
    (hs : Coherent s) (c : I → ℝ) (hc : ∀ i : I, 0 ≤ c i) :
    Coherent (ofEndogenous (projectEndogenous s) s.register c
      s.date) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, -⟩ := hs
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, hc⟩

#print axioms CanonicalEconomicState.coherent_of_claims_nonneg

/-- The witness register: one operator type, installed stock `4`,
serviceable stock `3`, dispatched `2`, all flows zero, constant
in date. Valid, with aggregate serviceable stock `3` at every
date. -/
def witnessRegister : ComputeAssetRegister.Register (Fin 1) where
  installed := fun _ _ => 4
  serviceable := fun _ _ => 3
  dispatched := fun _ _ => 2
  additions := fun _ _ => 0
  retired := fun _ _ => 0
  resold := fun _ _ => 0
  wear := fun _ _ => 0
  retiredUnits := fun _ _ => 0
  resoldUnits := fun _ _ => 0

#print axioms CanonicalEconomicState.witnessRegister

/-- The witness state: two household types, one operator type,
goods capital `2`, compute capital `3`, shares and hours `1 / 2`
each, zero budget lines with opening cash `5` and reserve `2`,
the Stage 1254 witness constitution and access regime, empty
book, dated stocks cash `5`, reserve `2`, receivables `1`,
escrow `3 / 2`, serviceable slice `3`, empty history and dispute
record, the witness register, claims `3 / 2` and `5 / 2`, date
`2`. Every subsystem field is non-degenerate. -/
def witnessState : State Bool Unit (Fin 1) :=
  ⟨⟨⟨2, 3, fun _ => 1 / 2, fun _ => 1 / 2,
      ⟨fun _ => 0, fun _ => 0, fun _ => 0, fun _ => 0,
        fun _ => 0, fun _ => 0, fun _ => 0, fun _ => 0,
        fun _ => 0, fun _ => 0, 5, 2⟩,
      ⟨0, 1 / 2, 2 / 3, 1, 0, 0, 0, 0⟩,
      ⟨∅, ∅, 1 / 2, 0⟩,
      ⟨(), (), 0, 0, fun _ => [], fun _ => DisputeFinality.init⟩⟩,
    ⟨5, 2, 1, 3 / 2, fun _ => 3, [], DisputeFinality.init⟩⟩,
    witnessRegister, fun b : Bool => if b then 3 / 2 else 5 / 2,
    2⟩

#print axioms CanonicalEconomicState.witnessState

/-- The witness register is valid: non-negativity, dispatched
below serviceable below installed, and both dated stock
identities at zero flows. -/
theorem witnessRegister_valid : witnessRegister.Valid := by
  refine ⟨fun j t => ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩,
    fun j t => ⟨?_, ?_⟩, fun j t => ⟨?_, ?_⟩, fun j t => ?_,
    fun j t => ?_⟩ <;> norm_num [witnessRegister]

#print axioms CanonicalEconomicState.witnessRegister_valid

/-- The witness state is coherent, clause by clause. -/
theorem witness_coherent : Coherent witnessState := by
  refine ⟨⟨fun _ => by norm_num [witnessState], ?_⟩,
    witnessRegister_valid, ?_, fun _ => rfl, ?_, rfl, rfl,
    by norm_num [witnessState], by norm_num [witnessState],
    by norm_num [witnessState], by norm_num [witnessState],
    fun b : Bool => by cases b <;> norm_num [witnessState]⟩
  · norm_num [witnessState, Fintype.sum_bool]
  · norm_num [witnessState, witnessRegister,
      ComputeAssetRegister.Register.Kreg, Fintype.sum_unique]
  · funext t
    simp [witnessState, RecognisedReceipts.receipts,
      RecognisedReceipts.settledDone,
      RecognisedReceipts.settledOutage, EscPrimitives.triggered,
      RightsObligations.total]

#print axioms CanonicalEconomicState.witness_coherent

/-- **Non-vacuity witness.** The witness state is coherent with
non-degenerate values in every subsystem: capital `2`, compute
capacity `3` reconciled by the register at date `2`, cash `5`,
reserve `2`, escrow `3 / 2`, shares `1 / 2`, distinct positive
claims `3 / 2` and `5 / 2`. The shared type and its coherence
are inhabited away from every boundary. -/
theorem witness_coherent_and_values :
    Coherent witnessState ∧ capital witnessState = 2 ∧
      computeCapacity witnessState = 3 ∧
      witnessState.register.Kreg witnessState.date = 3 ∧
      cash witnessState = 5 ∧ reserve witnessState = 2 ∧
      escrow witnessState = 3 / 2 ∧
      ownership witnessState true = 1 / 2 ∧
      witnessState.claims true = 3 / 2 ∧
      witnessState.claims false = 5 / 2 ∧
      witnessState.date = 2 := by
  refine ⟨witness_coherent, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_⟩ <;>
    norm_num [witnessState, witnessRegister, capital,
      computeCapacity, cash, reserve, escrow, ownership,
      ComputeAssetRegister.Register.Kreg, Fintype.sum_unique]

#print axioms CanonicalEconomicState.witness_coherent_and_values

omit [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] in
/-- **NEGATIVE: the projection does not determine the state.**
Over one endogenous state there are canonical states differing
only in claims, and canonical states differing only in register,
with identical endogenous projections. Register and claims are
genuine extra data: no subsystem reading only the Stage 1252 (or
Stage 1237) projection can recover them. -/
theorem projection_not_injective
    (e : ESCBookBudgetDynamics.EndogenousState I P J)
    (r : ComputeAssetRegister.Register J) (c : I → ℝ) (t : ℕ)
    (j0 : J) :
    ∃ s s' : State I P J,
      projectEndogenous s = projectEndogenous s' ∧ s ≠ s' ∧
        s.claims ≠ s'.claims ∧
      ∃ s'' : State I P J,
        projectEndogenous s = projectEndogenous s'' ∧
          s.register ≠ s''.register := by
  obtain ⟨i0⟩ := ‹Nonempty I›
  refine ⟨ofEndogenous e r c t,
    ofEndogenous e r (fun i : I => c i + 1) t, rfl, ?_, ?_,
    ofEndogenous e
      { r with installed :=
          fun (j : J) (u : ℕ) => r.installed j u + 1 } c t,
    rfl, ?_⟩
  · intro h
    have hi := congrFun (congrArg State.claims h) i0
    dsimp only [ofEndogenous] at hi
    linarith
  · intro h
    have hi := congrFun h i0
    dsimp only [ofEndogenous] at hi
    linarith
  · intro h
    have hj := congrFun (congrFun
      (congrArg ComputeAssetRegister.Register.installed h) j0) t
    dsimp only [ofEndogenous] at hj
    linarith

#print axioms CanonicalEconomicState.projection_not_injective

/-- **NEGATIVE: coherence is not a property of the projection.**
One endogenous projection carries the coherent witness state and
an incoherent state over it — zero register against compute
stock `3` — so coherence cannot be decided from the Stage 1252
state alone; the register clause is real content. -/
theorem coherence_not_from_projection :
    ∃ s s' : State Bool Unit (Fin 1),
      projectEndogenous s = projectEndogenous s' ∧
        Coherent s ∧ ¬ Coherent s' := by
  refine ⟨witnessState,
    ofEndogenous (projectEndogenous witnessState)
      ⟨fun _ _ => 0, fun _ _ => 0, fun _ _ => 0, fun _ _ => 0,
        fun _ _ => 0, fun _ _ => 0, fun _ _ => 0, fun _ _ => 0,
        fun _ _ => 0⟩
      witnessState.claims witnessState.date,
    rfl, witness_coherent, ?_⟩
  intro hcoh
  obtain ⟨-, -, hKreg, -⟩ := hcoh
  norm_num [witnessState, ofEndogenous, projectEndogenous,
    projectDynamic, ComputeAssetRegister.Register.Kreg,
    Fintype.sum_unique] at hKreg

#print axioms CanonicalEconomicState.coherence_not_from_projection

/-- **NEGATIVE: ownership does not determine claims.** The
witness state and its claims-swapped twin are both coherent,
have identical endogenous projections and identical ownership
shares, and differ in claims at every household type. Claim
levels are supplied data at this stage, not derived from shares;
binding them is later work, not a definition. -/
theorem claims_not_determined_by_ownership :
    ∃ s s' : State Bool Unit (Fin 1),
      Coherent s ∧ Coherent s' ∧
        projectEndogenous s = projectEndogenous s' ∧
        ownership s = ownership s' ∧
        s.claims true ≠ s'.claims true ∧
        s.claims false ≠ s'.claims false := by
  refine ⟨witnessState,
    ofEndogenous (projectEndogenous witnessState)
      witnessState.register
      (fun b : Bool => if b then 5 / 2 else 3 / 2)
      witnessState.date,
    witness_coherent,
    coherent_of_claims_nonneg witnessState witness_coherent _
      (fun b : Bool => by cases b <;> norm_num),
    rfl, rfl, ?_, ?_⟩ <;> norm_num [witnessState, ofEndogenous]

#print axioms CanonicalEconomicState.claims_not_determined_by_ownership

omit [DecidableEq I] [Fintype κ] [Fintype J] [DecidableEq J] in
/-- **NEGATIVE: the canonical step does not pin claims.** From
any canonical step there is a canonical step from the same state
to a different successor, identical in every projection, stock
and date, differing only by claims raised by one. Until a later
stage derives claims dynamics, the successor claims vector is
supplied, and no preservation claim for coherence across a step
is available. -/
theorem canonicalStep_claims_not_pinned
    (par : DynamicComputeEquilibriumState.ComputeEquilibriumParams
      I κ J)
    (s s' : State I P J) (hstep : CanonicalStep par s s') :
    ∃ s'' : State I P J,
      CanonicalStep par s s'' ∧ s'' ≠ s' ∧
        projectEndogenous s'' = projectEndogenous s' ∧
        s''.stocks = s'.stocks ∧ s''.date = s'.date := by
  obtain ⟨i0⟩ := ‹Nonempty I›
  obtain ⟨sel, ψ, q, hwith, hstocks, hdate⟩ := hstep
  refine ⟨ofEndogenous (projectEndogenous s') s'.register
      (fun i : I => s'.claims i + 1) s'.date,
    ⟨sel, ψ, q, ?_, ?_, ?_⟩, ?_, rfl, rfl, rfl⟩
  · exact hwith
  · exact hstocks
  · exact hdate
  · intro h
    have hi := congrFun (congrArg State.claims h) i0
    dsimp only [ofEndogenous] at hi
    linarith

#print axioms CanonicalEconomicState.canonicalStep_claims_not_pinned

end CanonicalEconomicState

end
