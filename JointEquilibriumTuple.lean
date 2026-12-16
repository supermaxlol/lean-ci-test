/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Shehzad Ahmed
-/
import CanonicalEconomicState
import EndogenousFiniteHorizonExistence

/-!
# Joint equilibrium tuple (Stage 1617)

Roadmap Joint Endogenous Equilibrium 1617--1666, Milestone 41,
Stage 1617: `JointEquilibriumTuple`. Separate draft; not integrated
into the formal library and not published. Classification: BRIDGE.

This stage names one canonical `(S, a, p)` tuple and nothing more.
The state coordinate `S` is Stage 1317's
`CanonicalEconomicState.State` itself -- capital, compute capacity,
ownership, household hours and budget, dated finance stocks
(cash, reserve, escrow), claims, register, constitution, access
regime and dispute record are its fields, read through its own
accessors. No rival state type is defined. The action coordinate
`a` is Stage 1255's `EndogenousDateConsistency.DerivedSelection`
itself: aggregate labour `L`, the absorbing distribution `D`, the
goods-investment allocation `alloc`, the operator supply fill `x`,
the issuance rate `γi`, the issuance rule used `lamUsed`, and
retained cash `retained`. The price coordinate `p` is the single
compute price carried by Stage 1256's equilibrium object; wage and
rent are not stored coordinates here, because in the base they are
derived factor prices, and storing supplied copies of them would
prejudge the clearing stages 1622/1643. Naming which fields are
state, which are actions and which is price, in the Stage 1024
economy extended by the compute/ESC/governance fields, is the whole
new content.

**Headline.** `joint_tuple_of_endogenous_equilibrium` composes
Stage 1256 `EndogenousFiniteHorizonExistence.endogenous_equilibrium_exists`
inside its proof: at every finite horizon the equilibrium it
produces reads off as a path of tuples whose state coordinate
projects back to the equilibrium state, whose capital, ownership,
cash and institutional coordinates are the equilibrium state's own
fields by Stage 1317 `CanonicalEconomicState.accessors_eq_fields`,
whose action coordinate is the equilibrium selection, and whose
price coordinate is pinned at unit cost before the horizon, exactly
as Stage 1256 states. The lift of the equilibrium state to the
canonical state takes a register path and a claims path as supplied
data, because Stage 1317's projection forgets exactly those fields
(and the date, here the tuple's own date); no register or claims
dynamics are invented.

**NEGATIVE.** `tuple_state_not_equilibrium_NEGATIVE` transports
Stage 1237 `DynamicComputeEquilibriumState.state_not_equilibrium`
to tuple form: a tuple can be coherent and step-admissible in its
state coordinate while its price coordinate allows no joint
clearing at all. A tuple is a naming device, not an equilibrium;
clearing is a further condition (Stages 1622--1626).

**Supplied-vs-derived table.**

| Object | Status in this stage | Where settled |
| --- | --- | --- |
| State fields (capital, ownership, hours, budget, book, stocks, constitution, access) | imported, Stage 1317/1252/1237 fields | derived along a path only from Stage 1256 under its named hypotheses |
| Register, claims, date | supplied lift data, named in the headline | dynamics open; Stage 1317 NEGATIVEs |
| Action fields (`L`, `D`, `alloc`, fill, `γi`, `lamUsed`, retained) | imported selection type, Stage 1255 | derived selection existence is Stage 1255's, under its regime conditions |
| Price `p` | coordinate only; unit-cost pin read off Stage 1256 | genuine price formation is Stage 1643, not claimed here |
| Wage, rent | not coordinates; derived factor prices in the base | joint clearing Stage 1643 |
| `s`, `κ_i`, `m_i` of Stage 1024 | parameters inside `par`, untouched | audited at Stage 1618; derived at Stages 1628--1631 |
| Closed good set, menu, domain bounds | supplied hypotheses of Stage 1256, carried verbatim | whole-domain closure open in the base |

**Status: PARTIAL.** The bridge is proved as stated. No joint
equilibrium existence in the Stage 1024 economy, no price formation
beyond the unit-cost pin, and no derivation of `s`, `κ_i` or `m_i`
is claimed; those are Stages 1628--1656. The differentiation from
Stages 1256/1321 is explicit: this file only names the tuple at
which the later stages must prove the common fixed point with
derived household, issuance and price objects.
-/

namespace JointEquilibriumTuple

variable {I κ J P : Type*} [Fintype κ]

/-- The one joint tuple `(S, a, p)`: Stage 1317's canonical state,
Stage 1255's derived selection as the action coordinate, and the
Stage 1256 price coordinate. A packaging of imported objects only;
no field of any of them is redefined. Each field carries its own
type on its own line. -/
structure Tuple (I P J : Type*) where
  state : CanonicalEconomicState.State I P J
  action : EndogenousDateConsistency.DerivedSelection J
  price : ℝ

/-- Capital coordinate, read through Stage 1317's accessor. -/
def capitalCoord (t : Tuple I P J) : ℝ :=
  CanonicalEconomicState.capital t.state

/-- Ownership coordinate, read through Stage 1317's accessor. -/
def ownershipCoord (t : Tuple I P J) : I → ℝ :=
  CanonicalEconomicState.ownership t.state

/-- Cash coordinate, read through Stage 1317's accessor. -/
def cashCoord (t : Tuple I P J) : ℝ :=
  CanonicalEconomicState.cash t.state

/-- Institutional coordinate: constitution, access regime and
dispute record, read through Stage 1317's accessor. -/
def institutionalCoord (t : Tuple I P J) :
    ComputeConstitutionalAmendments.Constitution ×
      ComputeParticipationAccessGovernance.AccessRegime I ×
      DisputeFinality.St :=
  CanonicalEconomicState.institutional t.state

/-- Labour action coordinate: the selection's aggregate labour. -/
def labourAction (t : Tuple I P J) : ℝ := t.action.L

/-- Issuance action coordinates: the selection's issuance rate and
the issuance rule it uses, named as a pair so neither is hidden. -/
def issuanceAction (t : Tuple I P J) : ℝ × ℝ :=
  (t.action.γi, t.action.lamUsed)

/-- The tuple's coordinates are the fields they name: state
coordinates by Stage 1317 `accessors_eq_fields`, action and price
coordinates by construction. -/
theorem tuple_coords_eq_fields (t : Tuple I P J) :
    capitalCoord t = t.state.K ∧
      ownershipCoord t = t.state.x ∧
      cashCoord t = t.state.stocks.cash ∧
      institutionalCoord t =
        (t.state.constitution, t.state.access,
          t.state.stocks.dispute) ∧
      labourAction t = t.action.L ∧
      issuanceAction t = (t.action.γi, t.action.lamUsed) := by
  have h := CanonicalEconomicState.accessors_eq_fields t.state
  exact ⟨h.1, h.2.2.2.2.2.1, h.2.2.1, h.2.2.2.2.2.2, rfl, rfl⟩

/-- **Headline bridge.** Stage 1256's finite-horizon endogenous
equilibrium, read off as a path of joint tuples. The register and
claims paths are supplied lift data (Stage 1317's projection
forgets exactly them and the date); everything else -- state
fields, selection, unit-cost price pin, initial state -- is the
equilibrium object's own, composed from
`endogenous_equilibrium_exists` and identified by
`accessors_eq_fields`. -/
theorem joint_tuple_of_endogenous_equilibrium
    [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    [Nonempty I] [Nonempty J]
    (par : DynamicComputeEquilibriumState.ComputeEquilibriumParams
      I κ J)
    (V : DynamicComputeEquilibriumState.ParamsValid par)
    (menu : GovernanceFeedbackAndAmendment.GovernanceMenu I)
    (b : InvariantDomainAndTruncation.DomainBounds)
    (Good : Set (ESCBookBudgetDynamics.EndogenousState I P J))
    (hGood : EndogenousFiniteHorizonExistence.GoodStates par menu b
      Good)
    (s0 : ESCBookBudgetDynamics.EndogenousState I P J)
    (hs0 : s0 ∈ Good) (hbK : 0 < b.Kmin) (hbKc : 0 ≤ b.Kcmin)
    (registerPath : ℕ → ComputeAssetRegister.Register J)
    (claimsPath : ℕ → I → ℝ) (T : ℕ) :
    ∃ (eq : EndogenousFiniteHorizonExistence.EndogenousEquilibrium
          (P := P) par menu b T)
      (τ : ℕ → Tuple I P J),
      eq.state 0 = s0 ∧
      (∀ t : ℕ, τ t =
        ⟨CanonicalEconomicState.ofEndogenous (eq.state t)
            (registerPath t) (claimsPath t) t,
          eq.sel t, eq.price t⟩) ∧
      (∀ t : ℕ,
        CanonicalEconomicState.projectEndogenous (τ t).state =
          eq.state t ∧
        capitalCoord (τ t) = (eq.state t).K ∧
        ownershipCoord (τ t) = (eq.state t).x ∧
        cashCoord (τ t) = (eq.state t).stocks.cash ∧
        institutionalCoord (τ t) =
          ((eq.state t).constitution, (eq.state t).access,
            (eq.state t).stocks.dispute) ∧
        labourAction (τ t) = (eq.sel t).L ∧
        issuanceAction (τ t) =
          ((eq.sel t).γi, (eq.sel t).lamUsed)) ∧
      ∀ t : ℕ, t < T →
        (τ t).price =
          JointComputeFactorChoice.unitCost par.q par.a := by
  obtain ⟨hfin, -⟩ :=
    EndogenousFiniteHorizonExistence.endogenous_equilibrium_exists
      par V menu b Good hGood s0 hs0 hbK hbKc
  obtain ⟨eq, heq0⟩ := hfin T
  refine ⟨eq,
    fun t => ⟨CanonicalEconomicState.ofEndogenous (eq.state t)
        (registerPath t) (claimsPath t) t, eq.sel t, eq.price t⟩,
    heq0, fun t => rfl, fun t => ?_, fun t ht => eq.price_eq t ht⟩
  have h := CanonicalEconomicState.accessors_eq_fields
    (CanonicalEconomicState.ofEndogenous (eq.state t)
      (registerPath t) (claimsPath t) t)
  exact ⟨rfl, h.1, h.2.2.2.2.2.1, h.2.2.1, h.2.2.2.2.2.2, rfl, rfl⟩

/-- **NEGATIVE: a tuple is not an equilibrium.** Stage 1237's
exhibit in tuple form: parameters, a tuple and a register whose
state coordinate is coherent and step-admissible, whose price
coordinate differs from unit cost, and at whose price no joint
clearing selection exists. Naming the tuple does not clear any
market. -/
theorem tuple_state_not_equilibrium_NEGATIVE :
    ∃ (par : DynamicComputeEquilibriumState.ComputeEquilibriumParams
          (Fin 1) (Fin 1) (Fin 1))
      (t : Tuple (Fin 1) Unit (Fin 1))
      (r : ComputeAssetRegister.Register (Fin 1)),
      DynamicComputeEquilibriumState.Coherent par
          (CanonicalEconomicState.projectDynamic t.state) r 0 ∧
        DynamicComputeEquilibriumState.Step par
          (CanonicalEconomicState.projectDynamic t.state)
          (CanonicalEconomicState.projectDynamic t.state) ∧
        t.price ≠ JointComputeFactorChoice.unitCost par.q par.a ∧
        ∀ C w rr cons invG Mh : ℝ,
          ¬ JointGoodsLabourComputeClearing.JointClearing par.A
            par.α par.γ
            (CanonicalEconomicState.projectDynamic t.state).K 1
            C w rr t.price cons invG Mh par.q par.a := by
  obtain ⟨par, s, r, p, hcoh, hstep, hp, hclear⟩ :=
    DynamicComputeEquilibriumState.state_not_equilibrium
  exact ⟨par,
    ⟨CanonicalEconomicState.ofEndogenous
        ⟨s, ⟨0, 0, 0, 0, fun _ => 0, [], DisputeFinality.init⟩⟩
        r (fun _ => 0) 0,
      ⟨0, 0, 0, fun _ => 0, 0, 0, 0⟩, p⟩,
    r, hcoh, hstep, hp, hclear⟩

/-- Non-vacuity witness tuple: Stage 1317's coherent witness state,
a stated selection and price `1`. -/
noncomputable def witnessTuple : Tuple Bool Unit (Fin 1) :=
  ⟨CanonicalEconomicState.witnessState,
    ⟨1 / 2, 0, 1, fun _ => 1, 1 / 2, 1 / 2, 0⟩, 1⟩

/-- **Non-vacuity witness.** The witness tuple's state coordinate
is coherent with capital `2`, cash `5` and shares `1 / 2`, and its
action and price coordinates take the stated non-degenerate
values. -/
theorem witness_concrete :
    CanonicalEconomicState.Coherent witnessTuple.state ∧
      capitalCoord witnessTuple = 2 ∧
      cashCoord witnessTuple = 5 ∧
      ownershipCoord witnessTuple true = 1 / 2 ∧
      labourAction witnessTuple = 1 / 2 ∧
      issuanceAction witnessTuple = (1 / 2, 1 / 2) ∧
      witnessTuple.price = 1 := by
  have h := CanonicalEconomicState.witness_coherent_and_values
  exact ⟨h.1, h.2.1, h.2.2.2.2.1, h.2.2.2.2.2.2.2.1, rfl, rfl, rfl⟩

end JointEquilibriumTuple

#print axioms JointEquilibriumTuple.Tuple
#print axioms JointEquilibriumTuple.capitalCoord
#print axioms JointEquilibriumTuple.ownershipCoord
#print axioms JointEquilibriumTuple.cashCoord
#print axioms JointEquilibriumTuple.institutionalCoord
#print axioms JointEquilibriumTuple.labourAction
#print axioms JointEquilibriumTuple.issuanceAction
#print axioms JointEquilibriumTuple.tuple_coords_eq_fields
#print axioms JointEquilibriumTuple.joint_tuple_of_endogenous_equilibrium
#print axioms JointEquilibriumTuple.tuple_state_not_equilibrium_NEGATIVE
#print axioms JointEquilibriumTuple.witnessTuple
#print axioms JointEquilibriumTuple.witness_concrete
