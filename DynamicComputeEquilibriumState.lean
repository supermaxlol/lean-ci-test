/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import ProductiveOwnershipEconomy
import EndogenousReproducingEconomy
import ProductiveComputeEquilibrium
import ComputeCapitalTransition
import ComputeAssetRegister
import ComputeFirmBudgetPath
import RepeatedComputeIssuanceVoting
import ComputeConstitutionalAmendments
import ComputeParticipationAccessGovernance
import RecognisedReceipts
import EscFinancedProject
import ComputeEventRevenueLedger
import CostBasedComputeDispatch
import ComputeTransitionStability
import VotedOwnership
import ConstrainedShares
import JointGoodsLabourComputeClearing
import JointComputeFactorChoice
import FactorPrices
import HouseholdPlan
import EnterpriseInvest
import IntegratedFinite
import DisputeFinality
import EscPrimitives
import RightsObligations
import ComputeClaims
import VotingPower
import JointHouseholdSaving
import ComputeEventStateContracts

/-!
# Dynamic compute equilibrium state (Stage 1237)

Wave 10 builds the existence join the programme has deferred at every
capstone: correspondences for the compute primitives, a clearing map,
Walras from the dated budgets, and finite-horizon existence in
restricted form. That join needs one economy to talk about. Until now
the compute parameters (`γ`, `δc`, `θ`, `σ`, patience by type, input
prices, the grant ballot) lived only as theorem binders, the
stationary bundles of Stages 1176/1184/1186 each re-assembled the
economy in their own form, and Stage 1024's
`ProductiveOwnershipEconomy` carried the goods-only primitives with
path predicates but no compute stock, no dated budget or book, and no
institutional tuple. This stage fixes the wave's single
state/transition object, extending Stage 1024 rather than competing
with it, so Stages 1238–1246 state their results about one state
instead of re-bundling the economy per stage.

`ComputeEquilibriumParams` extends `ProductiveOwnershipEconomy` with
the compute, ESC and governance primitives; `ParamsValid` extends
Stage 1024's `Valid` with the compute ranges. `DynamicState` carries
the two stocks, ownership shares, hours, the Stage 1149 dated budget,
the Stage 1230 constitution, the Stage 1233 access regime and the
Stage B1 dated book. Prices are not state fields: they are per-date
correspondence variables (Stages 1239–1242), and a state that stored
prices would prejudge clearing. The transition `Step` is a relation,
not a function: a successor is admissible when some selection of
labour, goods and compute investment, issuance rate and issuance rule
satisfies the accumulation, compute-transition and share-step
equations, with the budget and book path objects persisting and the
constitution and access regime either fixed or changed by a decisive
coalition in the Stage 1230/1233 forms. Best responses are set-valued
from Stage 1239 on; a functional transition would prejudge the
uniqueness the programme has repeatedly refuted (ties, splits,
boundary continua), and `step_determinacy_boundary` proves the
relation form is necessary, not chosen for convenience.

The issuance rule in `Step` is a named disjunction: the supplied
parameter `par.lam` (Stage 1024's fixed rule) or the retaken vote
`votedRule par.lo s.x s.x` (Stage 1227's form at share weights). The
two must not be conflated: `supplied_lam_not_voted_lam` (NEGATIVE)
exhibits the Stage 1127 flip path on which the voted rule is `0` at
date `0` and `1` from date `1`, so no single supplied `lam` is the
voted rule at both dates, and a state built on `par.lam` inherits
retaken-vote results only under a frozen-vote hypothesis.

**Supplied:** parameters, the identity identification of households
with access-decision holders (the access regime is over `I`, the form
Stage 1233's `AdmitsVote` consumes; ESC parties `P` stay distinct),
history and book sequences inside the budget/book path objects, the
ballot `{lo, 1}`, and every selection inside `Step`. **Derived:**
the projection to and lift from Stage 1024, the stationary embedding,
the determinacy boundary, the coherence identities, and the
governance-field characterisation.

**Results.**

* `state_projection_1024`: forgetting the compute, ESC and governance
  fields, a `Step` path whose selections are the goods-only ones
  (investment the saving share of output, issuance at the supplied
  rule) and which satisfies the within-period legs projects to Stage
  1024's `Finite T` predicate, by exact abbrev unfolding to Stage
  1014's `FiniteEq`; conversely Stage 1024's constructed path lifts
  to a `Step` path at zero compute stock, with budget, constitution,
  access and book fixed. This is the no-competing-definition
  theorem: the state extends Stage 1024, it does not restate it.
* `stationary_state_embedding`: a Stage 1184 `Wave4Eq` tuple embeds
  as a constant state with `Step s s`, aggregates `eq.K`/`eq.Kc`,
  simplex shares and unit labour aggregation, under the named
  share-stationarity hypothesis `saveStep par.κ x = x` (Stage 1184
  supplies the distribution; it does not prove it stationary under
  the saving step, and the hypothesis is stated, not hidden). The
  Stage 1186 `ReproducingEconomy` and one-date Stage 1176
  `ProductiveComputeEq` forms embed the same way, and the Stage 1186
  worked example (`K = 8`, `Kc = 4`) is the concrete instance.
* `step_determinacy_boundary`: the scalar outflow rate is Stage
  1147's `δc` at constant component paths; given a selection, `Step`
  determines the next stocks, shares, budget and book (Stage 1185
  `transition_unique` carried in quantified form for the path
  recursions); without a dispatch selection it does not determine
  dispatch — at a cost tie two distinct feasible dispatches of
  identical cost are both optimal (Stage 1154 `ties_not_pinned`)
  alongside the same state transition. Dispatch is a selection, not
  state.
* `register_budget_book_coherence`: in a coherent state the three
  accounting systems agree — owner claims reconcile to the compute
  stock (Stage 1148 `claims_reconcile` at `Kreg t = Kc`), the budget
  cash identity runs on settled book receipts with owed-but-unsettled
  amounts absent from the inflows (Stage B2 `escBudget` form), the
  Stage 1217 ledger join recovers Stage B1 receipts as the
  operator's net fibre, and shares are on the simplex. Each identity
  is cited, none re-derived.
* `governance_fields_live`: the constitution and access fields are
  the Stage 1230/1233 objects themselves — an amendment step is
  exactly `Amends` plus `applyAmendment` with version incrementing
  by one, an access step is exactly `AdmitsVote` plus `applyAccess`,
  fixed-rule paths keep both fields at their date-`0` values (the
  hypothesis Stage 1244 will use), and every `Step` successor's
  governance fields are characterised by the two disjunctions.
* `state_not_equilibrium` (NEGATIVE): a feasible, coherent,
  `Step`-admissible state need not clear — exhibited at unit stocks
  with price `2` against unit input cost `1`, where no joint-clearing
  selection exists at that price (Stage 1174's price-cost leg).
  State, feasibility and admissibility are not equilibrium.
* `supplied_lam_not_voted_lam` (NEGATIVE): the voted rule flips on
  the Stage 1127/1227 path, so the supplied parameter and the voted
  rule differ; conflating them silently imports frozen-vote results
  into a retaken-vote economy.

**Built on.** Stage 1024 (`ProductiveOwnershipEconomy`, `Valid`,
`Finite`, the constructed path), Stage 1014 (`FiniteEq`), Stages
1176/1184/1186 (stationary bundles and the worked example), Stage
1147 (compute outflow decomposition), Stage 1148 (register and
claims reconciliation), Stage 1149 (dated budget), Stage 1154
(dispatch ties), Stage 1185 (transition uniqueness), Stage 1227
(retaken vote), Stage 1230 (constitution and amendment), Stage 1233
(access regime), Stage B1 (dated book and receipts), Stage B2
(`escBudget`), Stage 1217 (revenue ledger join).

**Status: PARTIAL.** This is a definition-and-joins stage: one state,
one transition relation, and the projection, embedding, coherence
and governance characterisations. Equilibrium itself is Stage 1244;
feasibility, invariance and truncation are Stage 1238; the
correspondences are Stages 1239–1241. The share-stationarity
hypothesis in the stationary embedding and the within-period legs in
the projection are supplied, named, and not derived here. The access
regime is over households `I` (the form `AdmitsVote` consumes);
identifying ESC parties `P` with households is a further supplied
hypothesis wherever a later stage needs it.

**Not claimed.** Existence, uniqueness, identification or viability
of equilibrium (Stages 1244–1246); that separated or fixed governance
arises or persists; metering truth; identity uniqueness in the
world; any number about a real economy.
-/

namespace DynamicComputeEquilibriumState

open Finset

variable {I κ J P : Type*} [Fintype I] [DecidableEq I] [Fintype κ]
  [Fintype J] [DecidableEq J]

/-- The joined economy's parameters: Stage 1024's
`ProductiveOwnershipEconomy` extended with the compute exponent `γ`
(CRRA curvature is `σ`, never `γ`), the three compute outflow rates
kept distinct as in Stage 1147, the compute taste share `θ`, CRRA
curvature `σ`, the compute service price `uc` and hardware price
`ph`, patience by type `βi`, input prices `q` and requirements `a`
(the Stage 1184 form), and the grant ballot low rule `lo`. The
operator index `J` is carried for the register and dispatch stages;
no field is decorative. The input index is named `κinp`, not `κ`:
the parent field `κ : I → ℝ` shadows a same-named structure
parameter inside the field types. -/
structure ComputeEquilibriumParams (I κinp J : Type*) [Fintype I]
    extends ProductiveOwnershipEconomy I where
  γ : ℝ
  δw : ℝ
  δr : ℝ
  δo : ℝ
  θ : ℝ
  σ : ℝ
  uc : ℝ
  ph : ℝ
  βi : I → ℝ
  q : κinp → ℝ
  a : κinp → ℝ
  lo : ℝ

/-- Total compute outflow rate: wear plus retirement plus
obsolescence, Stage 1147's decomposition at constant component
paths. -/
def outflowRate (par : ComputeEquilibriumParams I κ J) : ℝ :=
  par.δw + par.δr + par.δo

/-- Parameter validity: Stage 1024's `Valid` extended with the
compute ranges — exponent in `(0, 1)` with `α + γ < 1` where Stage
1167 needs it, non-negative outflow components with total in
`(0, 1)`, taste share in `[0, 1]`, positive curvature and compute
prices, patience in `(0, 1)` by type, non-negative input prices and
requirements, and the ballot low rule in `[0, 1]`. The condition
`par.lam < 1` stays a separate hypothesis wherever used, as in
Stage 1024. -/
structure ParamsValid (par : ComputeEquilibriumParams I κ J) : Prop
    extends par.toProductiveOwnershipEconomy.Valid where
  hγ : 0 < par.γ
  hγ1 : par.γ < 1
  hαγ : par.α + par.γ < 1
  hδw : 0 ≤ par.δw
  hδr : 0 ≤ par.δr
  hδo : 0 ≤ par.δo
  hδc_pos : 0 < outflowRate par
  hδc_lt : outflowRate par < 1
  hθ0 : 0 ≤ par.θ
  hθ1 : par.θ ≤ 1
  hσ : 0 < par.σ
  huc : 0 < par.uc
  hph : 0 < par.ph
  hβi : ∀ i, 0 < par.βi i
  hβi1 : ∀ i, par.βi i < 1
  hq : ∀ k, 0 ≤ par.q k
  ha : ∀ k, 0 ≤ par.a k
  hlo0 : 0 ≤ par.lo
  hlo1 : par.lo ≤ 1

/-- One dated position of the joined economy: goods capital `K`,
compute capital `Kc`, ownership shares `x`, hours `ℓ`, the Stage
1149 dated budget, the Stage 1230 constitution, the Stage 1233
access regime over households, and the Stage B1 dated book over ESC
parties. The budget and book are path objects, as landed; prices are
not fields, since they are per-date correspondence variables and
storing them would prejudge clearing. -/
structure DynamicState (I P : Type*) where
  K : ℝ
  Kc : ℝ
  x : I → ℝ
  ℓ : I → ℝ
  budget : ComputeFirmBudgetPath.Budget
  constitution : ComputeConstitutionalAmendments.Constitution
  access : ComputeParticipationAccessGovernance.AccessRegime I
  book : RecognisedReceipts.DatedBook P

/-- One date's selection: aggregate labour, goods investment, compute
investment in units, the issuance rate, and the issuance rule used.
Selections are what best-response correspondences will supply from
Stage 1239 on; the state does not store them. -/
structure Selection where
  L : ℝ
  invG : ℝ
  invC : ℝ
  γi : ℝ
  lamUsed : ℝ

/-- Admissible transition at a given selection: hours aggregate to
the selected labour; goods capital accumulates net of depreciation
plus selected investment (Stage 1024's form with investment selected
rather than tied to the saving share); compute capital follows
Stage 1147's stock-flow form at the total outflow rate plus selected
hardware investment; shares take the saving-then-issuance step
(Stages 1024/1227) at the selected issuance rate and rule; the rule
is the supplied parameter or the retaken vote at share weights, named
as a disjunction and never conflated; the budget and book path
objects persist; the constitution and access regime are fixed or
changed by a decisive coalition in the Stage 1230/1233 forms. Next
hours are not pinned here: they are a best response, Stage 1240. -/
def StepWith (par : ComputeEquilibriumParams I κ J) (sel : Selection)
    (s s' : DynamicState I P) : Prop :=
  (∑ i, par.μ i * s.ℓ i = sel.L) ∧
  s'.K = (1 - par.δ) * s.K + sel.invG ∧
  s'.Kc = (1 - outflowRate par) * s.Kc + sel.invC ∧
  s'.x = ConstrainedShares.stepK sel.γi sel.lamUsed par.κ s.x ∧
  (sel.lamUsed = par.lam ∨
    sel.lamUsed = VotedOwnership.votedRule par.lo s.x s.x) ∧
  s'.budget = s.budget ∧
  s'.book = s.book ∧
  (s'.constitution = s.constitution ∨
    ∃ (a : ComputeConstitutionalAmendments.Amendment) (S : Finset I),
      ComputeConstitutionalAmendments.Amends s.x s.constitution a S ∧
      s'.constitution =
        ComputeConstitutionalAmendments.applyAmendment s.constitution a) ∧
  (s'.access = s.access ∨
    ∃ (S : Finset I) (auth' subscribers' : Finset I),
      ComputeParticipationAccessGovernance.AdmitsVote s.x s.access S ∧
      s'.access =
        ComputeParticipationAccessGovernance.applyAccess s.access
          auth' subscribers')

/-- The transition relation: some selection makes the successor
admissible. A relation, not a function — ties, splits and boundary
continua make successors non-unique, proved in
`step_determinacy_boundary`. -/
def Step (par : ComputeEquilibriumParams I κ J)
    (s s' : DynamicState I P) : Prop :=
  ∃ sel : Selection, StepWith par sel s s'

/-- Coherence of a state with a register at a date: shares on the
simplex, register serviceable stock equal to the compute stock,
budget receipts exactly the book's settled receipts, and
non-negative stocks. The three accounting systems — register,
budget, book — are required to agree; `register_budget_book_coherence`
derives what that agreement implies. -/
def Coherent (_par : ComputeEquilibriumParams I κ J)
    (s : DynamicState I P) (r : ComputeAssetRegister.Register J)
    (t : ℕ) : Prop :=
  VotedOwnership.Simplex s.x ∧
  r.Kreg t = s.Kc ∧
  s.budget.receipts = RecognisedReceipts.receipts s.book ∧
  0 ≤ s.K ∧ 0 ≤ s.Kc

omit [DecidableEq I] [Fintype κ] [Fintype J] [DecidableEq J] in
/-- **Projection to and lift from Stage 1024.** Forgetting the
compute, ESC and governance fields, a `Step` path whose selections
are the goods-only ones — investment the saving share of output,
issuance at the supplied rule — and which satisfies the
within-period positivity, hours, factor-price, issuance-rate and
simplex legs, projects to Stage 1024's `Finite T` predicate, by
exact abbrev unfolding to Stage 1014's `FiniteEq`: the accumulation,
share-step and labour-aggregation legs are the `Step` legs, the rest
are the named hypotheses. Conversely, Stage 1024's constructed path
lifts to a `Step` path at zero compute stock with budget,
constitution, access and book fixed: the goods-only economy is the
zero-compute special case of the state, not a competing definition. -/
theorem state_projection_1024 (par : ComputeEquilibriumParams I κ J)
    (V : ParamsValid par) (σ : ℕ → DynamicState I P) (T : ℕ)
    (L w r γi : ℕ → ℝ)
    (hsel : ∀ t, ∃ sel : Selection, StepWith par sel (σ t) (σ (t + 1)) ∧
      sel.L = L t ∧ sel.γi = γi t ∧ sel.lamUsed = par.lam ∧
      sel.invG = par.s * FactorPrices.output par.A par.α (σ t).K (L t))
    (hK : ∀ t ≤ T, 0 < (σ t).K) (hL : ∀ t ≤ T, 0 < L t)
    (hℓnn : ∀ t ≤ T, ∀ i, 0 ≤ (σ t).ℓ i)
    (hhours : ∀ t ≤ T, ∀ i, HouseholdPlan.Intra (w t) (par.φ i)
      (par.m i + w t * (σ t).ℓ i) ((σ t).ℓ i))
    (hwage : ∀ t ≤ T,
      w t = FactorPrices.wage par.A par.α ((σ t).K) (L t))
    (hrent : ∀ t ≤ T,
      r t = FactorPrices.rent par.A par.α ((σ t).K) (L t))
    (hissue : ∀ t < T, γi t = EnterpriseInvest.issueRate par.δ ((σ t).K)
      (EnterpriseInvest.invest par.δ ((σ t).K) ((σ (t + 1)).K)))
    (hsimplex : ∀ t ≤ T, VotedOwnership.Simplex (σ t).x) :
    par.toProductiveOwnershipEconomy.Finite T
        (fun t => (σ t).K) L w r γi (fun t => (σ t).ℓ)
        (fun t => (σ t).x) ∧
      ∀ (budget : ComputeFirmBudgetPath.Budget)
        (constitution : ComputeConstitutionalAmendments.Constitution)
        (access : ComputeParticipationAccessGovernance.AccessRegime I)
        (book : RecognisedReceipts.DatedBook P) (t : ℕ),
        Step par
          ⟨par.toProductiveOwnershipEconomy.capital t, 0,
            par.toProductiveOwnershipEconomy.sharesPath t,
            par.toProductiveOwnershipEconomy.hoursPath t,
            budget, constitution, access, book⟩
          ⟨par.toProductiveOwnershipEconomy.capital (t + 1), 0,
            par.toProductiveOwnershipEconomy.sharesPath (t + 1),
            par.toProductiveOwnershipEconomy.hoursPath (t + 1),
            budget, constitution, access, book⟩ := by
  constructor
  · show IntegratedFinite.FiniteEq par.μ par.m par.φ par.κ par.A par.α
      par.s par.δ par.lam T (fun t => (σ t).K) L w r γi
      (fun t => (σ t).ℓ) (fun t => (σ t).x)
    exact
      { K_pos := hK
        L_pos := hL
        hours_nonneg := hℓnn
        hours := hhours
        clear := fun t _ => by
          obtain ⟨sel, hsw, hselL, -, -, -⟩ := hsel t
          show L t = ∑ i, par.μ i * (σ t).ℓ i
          rw [← hselL]
          exact hsw.1.symm
        wage_eq := hwage
        rent_eq := hrent
        accum := fun t _ => by
          obtain ⟨sel, hsw, -, -, -, hinv⟩ := hsel t
          show (σ (t + 1)).K =
            par.s * FactorPrices.output par.A par.α (σ t).K (L t) +
              (1 - par.δ) * (σ t).K
          rw [hsw.2.1, hinv]
          ring
        issue := fun t ht =>
          (EnterpriseInvest.eq_issueRate_iff par.δ ((σ t).K)
            (EnterpriseInvest.invest par.δ ((σ t).K) ((σ (t + 1)).K)) (γi t)
            V.hδ1 (hK t ht.le)).1 (hissue t ht)
        shares := fun t _ => by
          obtain ⟨sel, hsw, -, hγi, hlam, -⟩ := hsel t
          show (σ (t + 1)).x =
            ConstrainedShares.stepK (γi t) par.lam par.κ (σ t).x
          rw [hsw.2.2.2.1, hγi, hlam]
        simplex := hsimplex }
  · intro budget constitution access book t
    have hfin := V.toValid.finite (t + 1)
    refine ⟨⟨par.toProductiveOwnershipEconomy.labour t,
      par.s * FactorPrices.output par.A par.α
        (par.toProductiveOwnershipEconomy.capital t)
        (par.toProductiveOwnershipEconomy.labour t),
      0, par.toProductiveOwnershipEconomy.issuePath t, par.lam⟩,
      ?_, ?_, ?_, ?_, Or.inl rfl, rfl, rfl, Or.inl rfl, Or.inl rfl⟩
    · show (∑ i, par.μ i *
          par.toProductiveOwnershipEconomy.hoursPath t i) =
        par.toProductiveOwnershipEconomy.labour t
      exact (hfin.clear t (Nat.le_succ t)).symm
    · show par.toProductiveOwnershipEconomy.capital (t + 1) =
        (1 - par.δ) * par.toProductiveOwnershipEconomy.capital t +
          par.s * FactorPrices.output par.A par.α
            (par.toProductiveOwnershipEconomy.capital t)
            (par.toProductiveOwnershipEconomy.labour t)
      rw [hfin.accum t (Nat.lt_succ_self t)]
      ring
    · show (0 : ℝ) = (1 - outflowRate par) * 0 + 0
      ring
    · show par.toProductiveOwnershipEconomy.sharesPath (t + 1) =
        ConstrainedShares.stepK
          (par.toProductiveOwnershipEconomy.issuePath t) par.lam par.κ
          (par.toProductiveOwnershipEconomy.sharesPath t)
      exact hfin.shares t (Nat.lt_succ_self t)

omit [DecidableEq I] [Fintype J] [DecidableEq J] in
/-- **Stationary embedding.** A Stage 1184 `Wave4Eq` tuple embeds as
a constant state with `Step s s`: goods replacement `δ * K` and
compute replacement `outflowRate par * Kc` are the selected
investments, issuance is zero at the supplied rule, and shares are
stationary under the named hypothesis `saveStep par.κ x = x` —
Stage 1184 supplies the distribution and does not prove it
stationary under the saving step, so the hypothesis is stated, not
hidden. Aggregates, simplex shares and unit labour aggregation are
carried. The Stage 1186 `ReproducingEconomy` form and the one-date
Stage 1176 `ProductiveComputeEq` form embed the same way, and the
Stage 1186 worked example, `K = 8` and `Kc = 4`, is the concrete
instance. -/
theorem stationary_state_embedding (par : ComputeEquilibriumParams I κ J)
    {β p : ℝ} {x ℓ : I → ℝ}
    (budget : ComputeFirmBudgetPath.Budget)
    (constitution : ComputeConstitutionalAmendments.Constitution)
    (access : ComputeParticipationAccessGovernance.AccessRegime I)
    (book : RecognisedReceipts.DatedBook P)
    (hshare : ConstrainedShares.saveStep par.κ x = x) :
    (∀ eq : StationaryPartialDepreciationComputeGE.Wave4Eq
        par.A par.α par.γ par.uc β par.δ (outflowRate par) par.lam par.ph p
        par.σ par.θ par.μ par.φ par.βi x ℓ par.m par.q par.a,
      ∃ s : DynamicState I P, Step par s s ∧ s.K = eq.K ∧ s.Kc = eq.Kc ∧
        s.x = x ∧ s.ℓ = ℓ ∧ VotedOwnership.Simplex s.x ∧
        ∑ i, par.μ i * s.ℓ i = 1) ∧
    (∀ econ : EndogenousReproducingEconomy.ReproducingEconomy
        par.A par.α par.γ par.uc β par.δ (outflowRate par) par.lam par.ph p
        par.σ par.θ par.μ par.φ par.βi x ℓ par.m par.q par.a,
      ∃ s : DynamicState I P, Step par s s ∧ s.K = econ.eq.K ∧
        s.Kc = econ.eq.Kc) ∧
    (∀ eq : ProductiveComputeEquilibrium.ProductiveComputeEq
        par.A par.α β par.γ par.uc par.lam par.ph par.δw par.δr par.δo
        par.q par.a,
      (∑ i, par.μ i * ℓ i = 1) →
      ∃ s : DynamicState I P, Step par s s ∧ s.K = eq.K ∧ s.Kc = eq.Kc) ∧
    ∃ (par' : ComputeEquilibriumParams Bool (Fin 1) (Fin 1))
      (s : DynamicState Bool Unit)
      (econ : EndogenousReproducingEconomy.ReproducingEconomy
        4 (1 / 2) (1 / 4) 1 (2 / 3) (1 / 2) (1 / 2) (1 / 2) 1 1 2 (1 / 4)
        (fun _ => 1) (fun _ => 1)
        (fun b : Bool => if b then 5 / 6 else 1 / 2) (fun _ => 1 / 2)
        (fun _ => 1 / 2) (fun _ => 0)
        (fun _ : Fin 1 => 1) (fun _ : Fin 1 => 1)),
      Step par' s s ∧ s.K = econ.eq.K ∧ s.Kc = econ.eq.Kc ∧
        econ.eq.K = 8 ∧ econ.eq.Kc = 4 := by
  have key : ∀ (K Kc : ℝ), (∑ i, par.μ i * ℓ i = 1) →
      ∃ s : DynamicState I P, Step par s s ∧ s.K = K ∧ s.Kc = Kc ∧
        s.x = x ∧ s.ℓ = ℓ ∧ ∑ i, par.μ i * s.ℓ i = 1 := by
    intro K Kc hagg
    refine ⟨⟨K, Kc, x, ℓ, budget, constitution, access, book⟩, ?_,
      rfl, rfl, rfl, rfl, hagg⟩
    refine ⟨⟨1, par.δ * K, outflowRate par * Kc, 0, par.lam⟩, ?_, ?_, ?_,
      ?_, Or.inl rfl, rfl, rfl, Or.inl rfl, Or.inl rfl⟩
    · show (∑ i, par.μ i * ℓ i) = 1
      exact hagg
    · show K = (1 - par.δ) * K + par.δ * K
      ring
    · show Kc = (1 - outflowRate par) * Kc + outflowRate par * Kc
      ring
    · show x = ConstrainedShares.stepK 0 par.lam par.κ x
      unfold ConstrainedShares.stepK
      rw [hshare]
      funext i
      unfold VotedOwnership.issue
      simp only [mul_zero, add_zero, zero_div, one_mul, div_one]
  refine ⟨fun eq => ?_, fun econ => ?_, fun eq hagg => ?_, ?_⟩
  · obtain ⟨s, hs, hK, hKc, hx, hℓ, hagg⟩ :=
      key eq.K eq.Kc eq.labour_agg
    exact ⟨s, hs, hK, hKc, hx, hℓ, by rw [hx]; exact eq.simplex, hagg⟩
  · obtain ⟨s, hs, hK, hKc, -, -, -⟩ :=
      key econ.eq.K econ.eq.Kc econ.eq.labour_agg
    exact ⟨s, hs, hK, hKc⟩
  · obtain ⟨s, hs, hK, hKc, -, -, -⟩ := key eq.K eq.Kc hagg
    exact ⟨s, hs, hK, hKc⟩
  · obtain ⟨-, -, -, -, -, -, econ, hK8, -, hKc4, -⟩ :=
      EndogenousReproducingEconomy.worked_example_wave4
    refine ⟨⟨⟨fun _ => 1, fun _ => 1, fun _ => 0, fun _ => 1 / 2, false,
        4, 1 / 2, 1 / 2, 1 / 2, 1 / 2, 0, 8, fun _ => 1 / 2⟩,
        1 / 4, 1 / 2, 0, 0, 1 / 4, 2, 1, 1,
        fun b : Bool => if b then 5 / 6 else 1 / 2,
        fun _ => 1, fun _ => 1, 0⟩,
      ⟨8, 4, fun _ => 1 / 2, fun _ => 1 / 2,
        ⟨fun _ => 0, fun _ => 0, fun _ => 0, fun _ => 0, fun _ => 0,
          fun _ => 0, fun _ => 0, fun _ => 0, fun _ => 0, fun _ => 0,
          0, 0⟩,
        ⟨0, 1 / 2, 2 / 3, 1, 0, 0, 0, 0⟩,
        ⟨∅, ∅, 1 / 2, 0⟩,
        ⟨(), (), 0, 0, fun _ => [], fun _ => DisputeFinality.init⟩⟩,
      econ, ?_, ?_, ?_, hK8, hKc4⟩
    · refine ⟨⟨1, 4, 2, 0, 1 / 2⟩, ?_, ?_, ?_, ?_, Or.inl rfl, rfl, rfl,
        Or.inl rfl, Or.inl rfl⟩
      · show (∑ b : Bool, (1 : ℝ) * (1 / 2)) = 1
        norm_num [Fintype.sum_bool]
      · show (8 : ℝ) = (1 - 1 / 2) * 8 + 4
        norm_num
      · show (4 : ℝ) = (1 - (1 / 2 + 0 + 0)) * 4 + 2
        norm_num
      · show (fun _ : Bool => (1 / 2 : ℝ)) =
          ConstrainedShares.stepK 0 (1 / 2) (fun _ => 1 / 2)
            (fun _ => 1 / 2)
        funext b
        norm_num [ConstrainedShares.stepK, ConstrainedShares.saveStep,
          VotedOwnership.issue, Fintype.sum_bool]
    · show (8 : ℝ) = econ.eq.K
      rw [hK8]
    · show (4 : ℝ) = econ.eq.Kc
      rw [hKc4]

omit [DecidableEq I] [Fintype κ] in
/-- **Determinacy boundary.** The scalar outflow rate is Stage
1147's `δc` at constant component paths. Given a selection, `Step`
determines the next stocks, shares, budget and book — two admissible
successors at the same selection agree on every field except hours
and the governance fields, whose choices are separate selections.
Stage 1185's `transition_unique` is carried in quantified form: the
path recursions themselves have unique solutions from given initial
stocks. Without a dispatch selection, dispatch is not determined: at
a cost tie, two distinct feasible dispatches of identical cost are
both optimal (Stage 1154 `ties_not_pinned`) alongside one and the
same state transition. The relation form of `Step` is necessary. -/
theorem step_determinacy_boundary (par : ComputeEquilibriumParams I κ J) :
    (∀ t, outflowRate par =
      ComputeCapitalTransition.δc (fun _ => par.δw) (fun _ => par.δr)
        (fun _ => par.δo) t) ∧
    (∀ (sel : Selection) (s s' s'' : DynamicState I P),
      StepWith par sel s s' → StepWith par sel s s'' →
      s'.K = s''.K ∧ s'.Kc = s''.Kc ∧ s'.x = s''.x ∧
        s'.budget = s''.budget ∧ s'.book = s''.book) ∧
    (∀ (ι : Type*) [Fintype ι] (A α β K0 θ lam q Kc0 : ℝ)
        (δw δr δo : ℕ → ℝ) (h : JointHouseholdSaving.Households ι K0)
        {K' Kc' : ℕ → ℝ}, K' 0 = K0 → Kc' 0 = Kc0 →
        (∀ t, K' (t + 1) = α * β * FactorPrices.output A α (K' t) 1) →
        (∀ t, Kc' (t + 1) =
          (1 - ComputeCapitalTransition.δc δw δr δo t) * Kc' t +
            ComputeCapitalTransition.inv A α β K0 θ lam q h t) →
        ∀ t, K' t = JointHouseholdSaving.Kp A α β K0 t ∧
          Kc' t = ComputeCapitalTransition.Kc A α β K0 θ lam q Kc0
            δw δr δo h t) ∧
    (∀ (c cap : J → ℝ) (a : J → κ → ℝ) (X : κ → ℝ) (D : ℝ)
        (x : J → ℝ) {i j : J} {ε lamM : ℝ},
      i ≠ j → c i = c j → a i = a j →
      CostBasedComputeDispatch.FeasibleDispatch cap a X D x →
      CostBasedComputeDispatch.MeritOrder c cap x lamM →
      x i + ε ≤ cap i → ε ≤ x j → 0 < ε →
      ∀ (s s' : DynamicState I P), Step par s s' →
      ∃ x' : J → ℝ, x' ≠ x ∧
        CostBasedComputeDispatch.FeasibleDispatch cap a X D x' ∧
        CostBasedComputeDispatch.dispatchCost c x' =
          CostBasedComputeDispatch.dispatchCost c x ∧
        (∀ y, (∀ l, 0 ≤ y l ∧ y l ≤ cap l) → ∑ l, y l = D →
          CostBasedComputeDispatch.dispatchCost c x' ≤
            CostBasedComputeDispatch.dispatchCost c y) ∧
        Step par s s') := by
  refine ⟨fun t => rfl, ?_, ?_, ?_⟩
  · intro sel s s' s'' h' h''
    exact ⟨by rw [h'.2.1, h''.2.1], by rw [h'.2.2.1, h''.2.2.1],
      by rw [h'.2.2.2.1, h''.2.2.2.1],
      by rw [h'.2.2.2.2.2.1, h''.2.2.2.2.2.1],
      by rw [h'.2.2.2.2.2.2.1, h''.2.2.2.2.2.2.1]⟩
  · intro ι instι A α β K0 θ lam q Kc0 δw δr δo h K' Kc' hK0 hKc0
      hKstep hKcstep t
    exact ComputeTransitionStability.transition_unique
      (ι := ι) (A := A) (α := α) (β := β) (K0 := K0)
      θ lam q Kc0 δw δr δo h hK0 hKc0 hKstep hKcstep t
  · intro c cap a X D x i j ε lamM hij hcost ha hfeas hx hi hj hε
      s s' hstep
    obtain ⟨hne, hfeas', hcost', hopt⟩ :=
      CostBasedComputeDispatch.ties_not_pinned
        (c := c) (cap := cap) (a := a) (X := X) (D := D) (x := x)
        (i := i) (j := j) (ε := ε) (lam := lamM)
        hij hcost ha hfeas hx hi hj hε
    exact ⟨Function.update (Function.update x i (x i + ε)) j (x j - ε),
      hne, hfeas', hcost', hopt, hstep⟩

omit [DecidableEq I] [Fintype κ] [DecidableEq J] in
/-- **Register, budget and book coherence.** In a coherent state the
three accounting systems agree on one position: shares are on the
simplex; owner claims reconcile to the compute stock, the claims
summing to book value and the Stage 1126 cash flow splitting by
outflow cause (Stage 1148 `claims_reconcile` at `Kreg t = Kc`); the
dated cash identity runs on settled book receipts, owed-but-unsettled
amounts absent from the inflows, and the budget is exactly Stage
B2's `escBudget` of its own lines; and the Stage 1217 ledger join
holds at the state's book, ledger receipts on the budget line and
Stage B1 receipts recovered as the operator's net fibre when buyer
and operator are distinct. Each identity is cited, none re-derived. -/
theorem register_budget_book_coherence
    (par : ComputeEquilibriumParams I κ J)
    (s : DynamicState I P) (r : ComputeAssetRegister.Register J) (t : ℕ)
    (hcoh : Coherent par s r t) :
    VotedOwnership.Simplex s.x ∧
    (∀ (α : I → ℝ), ∑ i, α i = 1 → ∀ (p q c δct : ℝ),
      δct * s.Kc = (∑ j, r.wear j t) + (∑ j, r.retired j t) +
          (∑ j, r.resold j t) →
      (∑ i, α i * (q * s.Kc)) = q * s.Kc ∧
        ComputeClaims.cashFlow p q δct c s.Kc =
          p * s.Kc - q * ((∑ j, r.wear j t) + (∑ j, r.retired j t) +
            (∑ j, r.resold j t)) - c) ∧
    s.budget.cash (t + 1) = s.budget.cash t +
        RecognisedReceipts.receipts s.book t + s.budget.resaleProceeds t +
        s.budget.financeIn t - s.budget.inputCost t - s.budget.wages t -
        s.budget.maintenance t - s.budget.capex t -
        s.budget.distributions t ∧
    EscFinancedProject.escBudget s.book s.budget = s.budget ∧
    (∀ (K' : Type*) [DecidableEq K'] [DecidableEq P]
        (L : ComputeEventRevenueLedger.RevenueLedger P K')
        (lines : ComputeFirmBudgetPath.Budget),
      s.book.buyer ≠ s.book.op →
      ({ lines with receipts :=
          ComputeEventRevenueLedger.ledgerReceipts L } :
        ComputeFirmBudgetPath.Budget).cash (t + 1) =
        ({ lines with receipts :=
            ComputeEventRevenueLedger.ledgerReceipts L } :
          ComputeFirmBudgetPath.Budget).cash t +
          ComputeEventRevenueLedger.ledgerReceipts L t +
          lines.resaleProceeds t + lines.financeIn t - lines.inputCost t -
          lines.wages t - lines.maintenance t - lines.capex t -
          lines.distributions t ∧
      ComputeEventRevenueLedger.netReceipts
          ⟨[ComputeEventStateContracts.useContract s.book.buyer s.book.op
              s.book.price,
            ComputeEventStateContracts.serviceContract s.book.op
              s.book.buyer s.book.penalty],
            s.book.hist, s.book.state⟩ s.book.op t =
        RecognisedReceipts.receipts s.book t) := by
  obtain ⟨hsx, hKreg, hreceipts, -, -⟩ := hcoh
  refine ⟨hsx, ?_, ?_, ?_, ?_⟩
  · intro α hα p q c δct hdec
    have h := ComputeAssetRegister.claims_reconcile
      (J := J) (H := I) (r := r) (Kc := fun _ => s.Kc)
      (δc := fun _ => δct)
      α hα p q c t hdec
    rw [hKreg] at h
    exact h
  · have h := ComputeFirmBudgetPath.budget_identity (b := s.budget) t
    rw [hreceipts] at h
    exact h
  · unfold EscFinancedProject.escBudget
    rw [← hreceipts]
  · intro K' instK' instP L lines hne
    have h := ComputeEventRevenueLedger.ledger_budget_join
      (P := P) (K := K') L lines t s.book hne
    exact ⟨h.1, h.2.1⟩

omit [Fintype κ] [Fintype J] [DecidableEq J] [DecidableEq I] in
/-- **Governance fields are live.** The constitution field is Stage
1230's object: an amendment step is exactly decisiveness at the
applicable quota (`Amends`) plus `applyAmendment`, version
incrementing by exactly one. The access field is Stage 1233's
object: an access step is exactly decisiveness at the regime quota
(`AdmitsVote`) plus `applyAccess`, version incrementing by one with
quota preserved and the new authorised and subscriber sets installed.
Fixed-rule paths — both governance legs absent at every date, the
hypothesis Stage 1244 will use — keep constitution and access at
their date-`0` values forever. And every `Step` successor's
governance fields satisfy the two disjunctions: fixed, or changed by
a decisive coalition. There is no third channel. -/
theorem governance_fields_live (par : ComputeEquilibriumParams I κ J) :
    (∀ (s s' : DynamicState I P)
        (a : ComputeConstitutionalAmendments.Amendment) (S : Finset I),
      ComputeConstitutionalAmendments.Amends s.x s.constitution a S →
      s'.constitution =
        ComputeConstitutionalAmendments.applyAmendment s.constitution a →
      s'.constitution.version = s.constitution.version + 1 ∧
        VotingPower.Decisive s.x
          (if a.entrenched then s.constitution.amendQuota
            else s.constitution.quota) S) ∧
    (∀ (s s' : DynamicState I P) (S : Finset I)
        (auth' subscribers' : Finset I),
      ComputeParticipationAccessGovernance.AdmitsVote s.x s.access S →
      s'.access = ComputeParticipationAccessGovernance.applyAccess
        s.access auth' subscribers' →
      s'.access.version = s.access.version + 1 ∧
        s'.access.quota = s.access.quota ∧
        s'.access.auth = auth' ∧ s'.access.subscribers = subscribers' ∧
        VotingPower.Decisive s.x s.access.quota S) ∧
    (∀ (sel : ℕ → Selection) (σ : ℕ → DynamicState I P),
      (∀ t, StepWith par (sel t) (σ t) (σ (t + 1)) ∧
        (σ (t + 1)).constitution = (σ t).constitution ∧
        (σ (t + 1)).access = (σ t).access) →
      ∀ t, (σ t).constitution = (σ 0).constitution ∧
        (σ t).access = (σ 0).access) ∧
    (∀ (s s' : DynamicState I P), Step par s s' →
      (s'.constitution = s.constitution ∨
        ∃ (a : ComputeConstitutionalAmendments.Amendment) (S : Finset I),
          ComputeConstitutionalAmendments.Amends s.x s.constitution a S ∧
          s'.constitution =
            ComputeConstitutionalAmendments.applyAmendment
              s.constitution a) ∧
      (s'.access = s.access ∨
        ∃ (S : Finset I) (auth' subscribers' : Finset I),
          ComputeParticipationAccessGovernance.AdmitsVote s.x s.access S ∧
          s'.access =
            ComputeParticipationAccessGovernance.applyAccess s.access
              auth' subscribers')) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro s s' a S ham hcons
    have hv := (ComputeConstitutionalAmendments.amendment_validity.{_, 0, 0}
      (ι := I)).1 s.constitution a
    exact ⟨by rw [hcons]; exact hv.1, ham⟩
  · intro s s' S auth' subscribers' hadm hacc
    exact ⟨by simp [hacc, ComputeParticipationAccessGovernance.applyAccess],
      by simp [hacc, ComputeParticipationAccessGovernance.applyAccess],
      by simp [hacc, ComputeParticipationAccessGovernance.applyAccess],
      by simp [hacc, ComputeParticipationAccessGovernance.applyAccess],
      hadm⟩
  · intro sel σ h t
    induction t with
    | zero => exact ⟨rfl, rfl⟩
    | succ n ih =>
      exact ⟨by rw [(h n).2.1, ih.1], by rw [(h n).2.2, ih.2]⟩
  · intro s s' h
    obtain ⟨sel, hsw⟩ := h
    exact ⟨hsw.2.2.2.2.2.2.2.1, hsw.2.2.2.2.2.2.2.2⟩

/-- **NEGATIVE: a state is not an equilibrium.** Exhibited: unit
stocks, simplex shares, a register reconciling to the compute stock,
zero settled receipts on an empty book — coherent, and admissible
under `Step` with replacement selections — at price `2` against unit
input cost `1`, where no joint-clearing selection exists at that
price, Stage 1174's price-cost leg failing. Feasibility, coherence
and transition admissibility do not clear markets; clearing is a
further condition, Stages 1242–1244. -/
theorem state_not_equilibrium :
    ∃ (par : ComputeEquilibriumParams (Fin 1) (Fin 1) (Fin 1))
      (s : DynamicState (Fin 1) Unit)
      (r : ComputeAssetRegister.Register (Fin 1)) (p : ℝ),
      Coherent par s r 0 ∧ Step par s s ∧
      p ≠ JointComputeFactorChoice.unitCost par.q par.a ∧
      ∀ C w rr cons invG Mh : ℝ,
        ¬ JointGoodsLabourComputeClearing.JointClearing par.A par.α par.γ
          s.K 1 C w rr p cons invG Mh par.q par.a := by
  refine ⟨⟨⟨fun _ => 1, fun _ => 1, fun _ => 0, fun _ => 1, 0,
        1, 1 / 2, 1 / 2, 1 / 2, 1 / 2, 0, 1, fun _ => 1⟩,
        1 / 4, 1 / 2, 0, 0, 0, 1, 1, 1, fun _ => 1 / 2,
        fun _ => 1, fun _ => 1, 0⟩,
    ⟨1, 1, fun _ => 1, fun _ => 1,
      ⟨fun _ => 0, fun _ => 0, fun _ => 0, fun _ => 0, fun _ => 0,
        fun _ => 0, fun _ => 0, fun _ => 0, fun _ => 0, fun _ => 0,
        0, 0⟩,
      ⟨0, 1 / 2, 2 / 3, 1, 0, 0, 0, 0⟩,
      ⟨∅, ∅, 1 / 2, 0⟩,
      ⟨(), (), 0, 0, fun _ => [], fun _ => DisputeFinality.init⟩⟩,
    ⟨fun _ _ => 1, fun _ _ => 1, fun _ _ => 0, fun _ _ => 0,
      fun _ _ => 0, fun _ _ => 0, fun _ _ => 0, fun _ _ => 0,
      fun _ _ => 0⟩,
    2, ?_, ?_, ?_, ?_⟩
  · refine ⟨⟨fun i => ?_, ?_⟩, ?_, ?_,
      by show (0 : ℝ) ≤ 1; norm_num, by show (0 : ℝ) ≤ 1; norm_num⟩
    · show (0 : ℝ) ≤ 1
      norm_num
    · show (∑ i : Fin 1, (1 : ℝ)) = 1
      simp
    · show (∑ j : Fin 1, (1 : ℝ)) = 1
      simp
    · show (fun _ => (0 : ℝ)) = RecognisedReceipts.receipts
        ⟨(), (), 0, 0, fun _ => [], fun _ => DisputeFinality.init⟩
      funext t
      show (0 : ℝ) = RecognisedReceipts.receipts
        ⟨(), (), 0, 0, fun _ => [], fun _ => DisputeFinality.init⟩ t
      unfold RecognisedReceipts.receipts RecognisedReceipts.settledDone
        RecognisedReceipts.settledOutage
      simp [EscPrimitives.triggered_nil, RightsObligations.total]
  · refine ⟨⟨1, 1 / 2, 1 / 2, 0, 1 / 2⟩, ?_, ?_, ?_, ?_, Or.inl rfl,
      rfl, rfl, Or.inl rfl, Or.inl rfl⟩
    · show (∑ i : Fin 1, (1 : ℝ) * 1) = 1
      simp
    · show (1 : ℝ) = (1 - 1 / 2) * 1 + 1 / 2
      norm_num
    · show (1 : ℝ) = (1 - (1 / 2 + 0 + 0)) * 1 + 1 / 2
      norm_num
    · show (fun _ : Fin 1 => (1 : ℝ)) =
        ConstrainedShares.stepK 0 (1 / 2) (fun _ => 1) (fun _ => 1)
      funext i
      simp [ConstrainedShares.stepK, ConstrainedShares.saveStep,
        VotedOwnership.issue]
  · show (2 : ℝ) ≠ JointComputeFactorChoice.unitCost (fun _ => 1)
      (fun _ => 1)
    unfold JointComputeFactorChoice.unitCost
    norm_num [Fin.sum_univ_one]
  · intro C w rr cons invG Mh hclear
    have hp := hclear.price_cost
    have huc : JointComputeFactorChoice.unitCost (fun _ : Fin 1 => (1 : ℝ))
        (fun _ => 1) = 1 := by
      unfold JointComputeFactorChoice.unitCost
      simp
    have hp2 : (2 : ℝ) = 1 := hp.trans huc
    norm_num at hp2

/-- **NEGATIVE: the supplied rule is not the voted rule.** On the
Stage 1127 flip path, carried as a retaken-vote path in Stage 1227,
the voted rule is the grant rule `0` at date `0` and pro rata `1`
from date `1` on: no single supplied `lam` equals the voted rule at
both dates. A state transition read at `par.lam` therefore does not
inherit retaken-vote results, and a retaken-vote path does not
satisfy fixed-rule results, without the frozen-vote hypothesis named
in `Step`'s rule disjunction. -/
theorem supplied_lam_not_voted_lam :
    ∃ v : RepeatedComputeIssuanceVoting.RepeatedVote (Fin 3),
      RepeatedComputeIssuanceVoting.lamAt v 0 = 0 ∧
      RepeatedComputeIssuanceVoting.lamAt v 1 = 1 ∧
      (∀ lam : ℝ, ¬ (lam = RepeatedComputeIssuanceVoting.lamAt v 0 ∧
        lam = RepeatedComputeIssuanceVoting.lamAt v 1)) ∧
      ∀ t, 1 ≤ t → RepeatedComputeIssuanceVoting.lamAt v t = 1 := by
  obtain ⟨v, -, -, -, -, -, h0, h1, htail⟩ :=
    RepeatedComputeIssuanceVoting.flip_dynamics
  exact ⟨v, h0, h1, fun lam h => by
    rw [h0, h1] at h
    linarith [h.1, h.2], htail⟩

/-- Concrete witness parameters. One household type. One input.
One operator type. Unit cost is one at the stated numbers. -/
noncomputable def witnessParamsFin1 : ComputeEquilibriumParams (Fin 1) (Fin 1)
    (Fin 1) :=
  ⟨⟨fun _ => 1, fun _ => 2, fun _ => 0, fun _ => 1 / 2, 0, 8,
      1 / 4, 1 / 2, 1 / 2, 0, 0, 1, fun _ => 1⟩,
    1 / 4, 1 / 2, 0, 0, 1 / 4, 2, 1, 1, fun _ => 1 / 2, fun _ => 1,
    fun _ => 1, 0⟩

#print axioms DynamicComputeEquilibriumState.witnessParamsFin1

/-- Concrete witness state. Unit stocks. Full ownership.
Hours are one quarter. Budget and book are zero. -/
noncomputable def witnessStateFin1 : DynamicState (Fin 1) Unit :=
  ⟨1, 1, fun _ => 1, fun _ => 1 / 4,
    ⟨fun _ => 0, fun _ => 0, fun _ => 0, fun _ => 0, fun _ => 0,
      fun _ => 0, fun _ => 0, fun _ => 0, fun _ => 0, fun _ => 0,
      0, 0⟩,
    ⟨0, 1 / 2, 2 / 3, 1, 0, 0, 0, 0⟩,
    ⟨∅, ∅, 1 / 2, 0⟩,
    ⟨(), (), 0, 0, fun _ => [], fun _ => DisputeFinality.init⟩⟩

#print axioms DynamicComputeEquilibriumState.witnessStateFin1

/-- The concrete witness parameters are valid. -/
theorem witnessParamsFin1_valid : ParamsValid witnessParamsFin1 :=
  ⟨⟨fun _ => by norm_num [witnessParamsFin1],
      fun _ => by norm_num [witnessParamsFin1],
      fun _ => by norm_num [witnessParamsFin1],
      fun _ => by norm_num [witnessParamsFin1],
      by norm_num [witnessParamsFin1],
      by norm_num [witnessParamsFin1],
      by norm_num [witnessParamsFin1],
      by norm_num [witnessParamsFin1],
      by norm_num [witnessParamsFin1],
      by norm_num [witnessParamsFin1],
      by norm_num [witnessParamsFin1],
      by norm_num [witnessParamsFin1],
      by norm_num [witnessParamsFin1],
      by norm_num [witnessParamsFin1],
      by norm_num [witnessParamsFin1],
      by norm_num [witnessParamsFin1],
      by norm_num [witnessParamsFin1],
      by norm_num [witnessParamsFin1],
      ⟨fun _ => by norm_num [witnessParamsFin1],
        by simp [witnessParamsFin1]⟩⟩,
    by norm_num [witnessParamsFin1],
    by norm_num [witnessParamsFin1],
    by norm_num [witnessParamsFin1],
    by norm_num [witnessParamsFin1],
    by norm_num [witnessParamsFin1],
    by norm_num [witnessParamsFin1],
    by unfold outflowRate; norm_num [witnessParamsFin1],
    by unfold outflowRate; norm_num [witnessParamsFin1],
    by norm_num [witnessParamsFin1],
    by norm_num [witnessParamsFin1],
    by norm_num [witnessParamsFin1],
    by norm_num [witnessParamsFin1],
    by norm_num [witnessParamsFin1],
    fun _ => by norm_num [witnessParamsFin1],
    fun _ => by norm_num [witnessParamsFin1],
    fun _ => by norm_num [witnessParamsFin1],
    fun _ => by norm_num [witnessParamsFin1],
    by norm_num [witnessParamsFin1],
    by norm_num [witnessParamsFin1]⟩

#print axioms DynamicComputeEquilibriumState.witnessParamsFin1_valid

end DynamicComputeEquilibriumState

#print axioms DynamicComputeEquilibriumState.ComputeEquilibriumParams
#print axioms DynamicComputeEquilibriumState.outflowRate
#print axioms DynamicComputeEquilibriumState.ParamsValid
#print axioms DynamicComputeEquilibriumState.DynamicState
#print axioms DynamicComputeEquilibriumState.Selection
#print axioms DynamicComputeEquilibriumState.StepWith
#print axioms DynamicComputeEquilibriumState.Step
#print axioms DynamicComputeEquilibriumState.Coherent
#print axioms DynamicComputeEquilibriumState.state_projection_1024
#print axioms DynamicComputeEquilibriumState.stationary_state_embedding
#print axioms DynamicComputeEquilibriumState.step_determinacy_boundary
#print axioms DynamicComputeEquilibriumState.register_budget_book_coherence
#print axioms DynamicComputeEquilibriumState.governance_fields_live
#print axioms DynamicComputeEquilibriumState.state_not_equilibrium
#print axioms DynamicComputeEquilibriumState.supplied_lam_not_voted_lam
