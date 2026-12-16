/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import ContingentComputePaymentRights
import ComputeEventRevenueLedger
import ESCBookBudgetDynamics
import EscFinancedProject
import EscReplacementAndDistribution

/-!
# Stage 1344: StateContingentContractFormation

Closure target 1344 is **partial**: Stage 1197 prices abstract state-contingent claims and
characterises their span, Stage 1222 forms contingent payment rights on a *supplied*
settled-receipts payoff process, and the B1--B3 bridge derives dated receipts from
recognised-and-settled activity, puts them in the ESC budget (B2) and pays replacement and
owners only from what is free (B3). The named gap is that no landed stage derives the right
itself from recognised states in a transition: in Stage 1222 the payoff process is an input,
so formation from recognition is asserted by the design, not proved.

This stage closes that leg at one package. A `FormationPackage` carries the dated book
(history and dispute record by date, so the recognised, final and paid sets at every date),
a holder, a share, a supplied map `dateOf` from claim states to transition dates, state
prices, recognition gates, one date's clearing quantities and dated stocks, budget lines,
escrow and a haircut. The payoff is then *derived*, not a field: `payoffOf pkg s` is Stage
B1 `receipts` of the book at `dateOf s`, the settled increment of that transition. `rightOf`
is the Stage 1222 `PaymentRight` on that derived payoff, `claimOf` its Stage 1197 claim, and
`ledgerOf` the Stage 1217 two-contract ledger over the same book, so obligations, ledger,
right and claim are statements about one recognised-state path. Pricing, default-freedom,
span and waterfall legs are Stage 1222's theorems at the derived right; nothing from
Stages 1197 or 1222 is reproved.

**Results.** `payoff_eq_receipts_and_split`: payoff is that transition's settled receipts,
and the recognised owed increment splits into payoff plus receivables change, no other
term (B1 `owed_increment_eq`) -- the right is formed on the settled part only.
`ledger_owed_eq`, `ledger_settled_eq`, `ledger_receivables_eq`,
`net_receipts_eq_receipts` (glue, as in the Stage 1342 draft): ledger legs are the book
legs and operator net ledger receipts are the payoff at states dated at that transition.
`obligations_form_claims`: triggered obligations at the recognised set convert to
assignable claims totalling `owedDone` and `owedOutage`; assignment and sale move holders
only (1222). `priced_from_recognised`: value is the share of the state-price value of
derived receipts, with covariance form and share exhaustion (1222/1197).
`never_defaults_from_recognised`: share in `[0, 1]`, non-negative derived receipts, claim
below payoff, default-free, zero shortfall (1222). `span_and_residual_at_package`,
`waterfall_formation`: span replication, unspanned residual, priority payment, cited.
`budget_from_recognised` (B2) and `reserve_first_formation` (B3): ESC budget identity,
exact receivables overstatement, escrow top-up bounds, distributions only from free cash.
`psi_bounds_and_receipts`, `successor_coherence`, `haircut_escrow_bounds`: gate bounds,
clearing receipts split, successor stocks, haircut value between zero and value. Headline
`formation_from_recognised_states` joins these at one package, date and hypothesis record.

**NEGATIVE.** `negative_right_not_cash_at_package` and
`negative_fixed_amount_reintroduces_default` (1222, at the derived right): positive value
with zero current receipts; fixing the amount above realised receipts manufactures
default. `negative_unrecognised_forms_no_right` and
`negative_unsettled_recognition_forms_no_payoff` (derived): nothing recognised, or
recognition unsettled at a state's transition, forms exactly zero payoff and claim; the
owed increment is all receivables growth. `negative_recognition_does_not_pin_share_or_price`
(derived): same book, dates, gates and transition, different share, different claim
wherever payoff is nonzero -- share, holder and state prices are formation inputs, not
consequences of recognition. `negative_unspanned_price_not_unique` (1197): outside the
span the price is `1 / 2` versus `1 / 4`, unpinned. `negative_duplicate_event_double_counts`
(1217) and `negative_payout_before_reserve` (B3): duplicated events are owed twice;
distributing the whole surplus unfunds replacement.

**Built on.** Stage 1197 `StateContingentComputeClaims` (`Claim`, `priceOf`, `Span`,
`wageClaim`, `claim_covariance_discount`, `default_free_claims`, `unspanned_wage_risk`,
`state_prices_not_unique_incomplete`), Stage 1222 `ContingentComputePaymentRights`
(`PaymentRight`, `rightClaim`, `rightPrice`, `rights_from_obligations`,
`contingent_right_priced`, `contingent_never_defaults`, `span_and_residual`,
`waterfall_rights_form`, `contingent_right_not_cash`,
`fixed_right_reintroduces_default`), Stage B1 `RecognisedReceipts` (`DatedBook`, `owedDone`,
`owedOutage`, `settledDone`, `settledOutage`, `receipts`, `receivables`,
`owed_increment_eq`, `unrecognised_unpaid`, `recognised_unsettled_not_cash`,
`settled_le_recognised`), Stage B2 `EscFinancedProject` (`escBudget`, `owedReceipts`,
`esc_budget_identity`, `receivables_overstate`), Stage B3 `EscReplacementAndDistribution`
(`topUp`, `topUp_bounds`, `distributions_only_free`, `payout_before_reserve_unfunds`), Stage
1217 `ComputeEventRevenueLedger` (`RevenueLedger`, `owedAt`, `settledAt`,
`ledgerReceivables`, `netReceipts`, `ledger_decomposition`, `ledger_budget_join`,
`settled_le_owed_ledger`, `duplicate_event_double_counts`), and Stage 1252
`ESCBookBudgetDynamics` (`GateParams`, `GateValid`, `recognitionFraction`,
`ClearingQuantities`, `DatedStocks`, `budgetLinesOf`, `stepStocks`,
`recognitionFraction_bounds`, `receipts_from_clearing`). The Stage 1317 draft
`CanonicalEconomicState` (`State`, `Coherent`, `CanonicalStep`) and the Stage 1342 draft
`EconomicEventRecognition` (`RecognitionPackage`, `ledgerOf`, `economic_event_recognition`)
are integrated stages, not imported here; this package is stated over the landed book, stocks
and quantities those drafts carry, and `ledgerOf` here is the same two-contract construction
as the 1342 draft's, to be replaced by it at integration. Binding the package as a
projection of the 1317 canonical state, with the right formed inside `CanonicalStep`,
remains open; the NEGATIVE above shows the step alone cannot pin the share or the price.

**Status: PARTIAL.** Derived here: the payoff, right, claim, value and ledger from the
recognised-state path, the owed split at each state's transition, the ledger glue, the
haircut bounds, the unrecognised and unsettled NEGATIVEs at the derived right, the
share-indeterminacy NEGATIVE, the headline composition and the witness. Supplied, not
derived: the metering history and dispute-record path (admission, dispute and settlement
outcomes), contract price and penalty, holder, share, the state-to-date map, state prices,
gate parameters and validity, clearing quantities, dated stocks and their coherence with the
book at the chosen date, budget lines, escrow, haircut, non-negativity of derived receipts
in every state (receipts can be negative when penalties settle faster; the hypothesis is
real), dispute-record reachability, and buyer solvency (settlement is read from the paid
set). Named remainders: the canonical-state port to Stage 1317 and formation inside its
transition; endogenous formation of the share, holder and state prices (who is offered what
share, at what price, is Stage 1200/1216 market territory, and the NEGATIVE shows
recognition alone does not decide it); identification of gate-fraction clearing receipts
with same-date book receipts, a supplied interface for integrated settlement (1346);
dispute, appeal and escrow-waterfall resolution of a formed right (1345).

**Not claimed.** That a contingent right is cash, that recognised events occurred, that the
derived payoff equals true receipts, that state prices are unique outside the span, that any
market in these rights clears at the derived value, or any number about a real economy. -/

namespace StateContingentContractFormation

open EscPrimitives ComputeEventStateContracts RecognisedReceipts
  ComputeEventRevenueLedger ESCBookBudgetDynamics
  ContingentComputePaymentRights

variable {P : Type*}
variable {S : Type*}
variable {J : Type*}
variable [Fintype P]
variable [DecidableEq P]
variable [Fintype S]
variable [Fintype J]

/-- One contract-formation package: the dated book carrying the recognised-state path, holder
and share, the state-to-date map, state prices, recognition gates, one date's clearing
quantities and dated stocks, budget lines, escrow and haircut. The payoff, right, claim,
value and ledger are derived from the book below, not fields. Every field here is supplied. -/
structure FormationPackage (P : Type*) (S : Type*) (J : Type*) where
  book : DatedBook P
  holder : P
  share : ℝ
  dateOf : S → ℕ
  statePrice : S → ℝ
  gates : GateParams
  quantities : ClearingQuantities J
  stocks : DatedStocks J
  lines : ComputeFirmBudgetPath.Budget
  escrow : ℝ
  haircut : ℝ

#print axioms StateContingentContractFormation.FormationPackage

/-- **The derived payoff.** In state `s` the right pays Stage B1 settled receipts at the
transition date `dateOf s`: the settled increment of the recognised-state path there, not
the recognised amount and not a supplied process. -/
def payoffOf (pkg : FormationPackage P S J) : S → ℝ :=
  fun s : S => receipts pkg.book (pkg.dateOf s)

#print axioms StateContingentContractFormation.payoffOf

/-- **The derived right**: the Stage 1222 `PaymentRight` with the package holder and share on
the derived payoff. Formation is this definition; its properties are the theorems below. -/
def rightOf (pkg : FormationPackage P S J) : PaymentRight P S where
  holder := pkg.holder
  share := pkg.share
  payoff := payoffOf pkg

#print axioms StateContingentContractFormation.rightOf

/-- The derived right as a
Stage 1197 state-contingent claim. -/
def claimOf (pkg : FormationPackage P S J) :
    StateContingentComputeClaims.Claim S :=
  rightClaim (rightOf pkg)

#print axioms StateContingentContractFormation.claimOf

/-- The value of the derived right at the package state prices. A price, not cash in hand. -/
def rightValueOf (pkg : FormationPackage P S J) : ℝ :=
  rightPrice pkg.statePrice (rightOf pkg)

#print axioms StateContingentContractFormation.rightValueOf

/-- The haircut value of the derived right: the share of its value surviving a haircut fraction. -/
def haircutValueOf (pkg : FormationPackage P S J) : ℝ :=
  (1 - pkg.haircut) * rightValueOf pkg

#print axioms StateContingentContractFormation.haircutValueOf

/-- The Stage 1217 ledger of a package: the use contract and the service contract over the
book's history and dispute records, the same construction as the Stage 1342 draft's
`ledgerOf`. Ledger-book coherence holds by construction. -/
def ledgerOf (pkg : FormationPackage P S J) :
    RevenueLedger P JobKind where
  contracts := [useContract pkg.book.buyer pkg.book.op pkg.book.price,
    serviceContract pkg.book.op pkg.book.buyer pkg.book.penalty]
  hist := pkg.book.hist
  state := pkg.book.state

#print axioms StateContingentContractFormation.ledgerOf

/-- The recognition fraction
of a package's gates (Stage 1252). -/
def psiOf (pkg : FormationPackage P S J) : ℝ :=
  recognitionFraction pkg.gates

#print axioms StateContingentContractFormation.psiOf

/-- The sales line of a package's
clearing quantities. -/
def salesOf (pkg : FormationPackage P S J) : ℝ :=
  pkg.quantities.p * pkg.quantities.C

#print axioms StateContingentContractFormation.salesOf

/-- The zero budget lines, used only to invoke Stage 1217's budget join at a concrete budget; no
economic content is claimed for it. -/
def zeroLines : ComputeFirmBudgetPath.Budget where
  receipts := fun _t : ℕ => 0
  resaleProceeds := fun _t : ℕ => 0
  financeIn := fun _t : ℕ => 0
  inputCost := fun _t : ℕ => 0
  wages := fun _t : ℕ => 0
  maintenance := fun _t : ℕ => 0
  capex := fun _t : ℕ => 0
  distributions := fun _t : ℕ => 0
  reserveIn := fun _t : ℕ => 0
  reserveDraw := fun _t : ℕ => 0
  cash0 := 0
  reserve0 := 0

#print axioms StateContingentContractFormation.zeroLines

/-- Hypotheses joining the formation legs at one date; every field is supplied, none derived
here. Non-negativity of the derived payoff is a real hypothesis: B1 receipts are not clamped
and can be negative. -/
structure FormationHypotheses (pkg : FormationPackage P S J)
    (t : ℕ) (adm : ℕ → Prop) (upholds : ℕ → Prop)
    (closed : ℕ → Prop) where
  share_nonneg : 0 ≤ pkg.share
  share_le_one : pkg.share ≤ 1
  payoff_nonneg : ∀ s : S, 0 ≤ payoffOf pkg s
  price_pos : ∀ s : S, 0 < pkg.statePrice s
  gate_valid : GateValid pkg.gates
  reach : DisputeFinality.Reach adm upholds closed (pkg.book.state t)
  distinct : pkg.book.buyer ≠ pkg.book.op
  hist_coherent : pkg.stocks.hist = pkg.book.hist t
  dispute_coherent : pkg.stocks.dispute = pkg.book.state t
  escrow_nonneg : 0 ≤ pkg.escrow
  haircut_nonneg : 0 ≤ pkg.haircut
  haircut_le_one : pkg.haircut ≤ 1

#print axioms StateContingentContractFormation.FormationHypotheses

omit [Fintype P] [DecidableEq P] [Fintype S] [Fintype J] in
/-- **Formation reads settlement, not recognition.** -/
theorem payoff_eq_receipts_and_split (pkg : FormationPackage P S J) (s : S) : payoffOf pkg s
    = receipts pkg.book (pkg.dateOf s) ∧ (((owedDone pkg.book (pkg.dateOf s + 1) : ℤ) -
    owedDone pkg.book (pkg.dateOf s)) - ((owedOutage pkg.book (pkg.dateOf s + 1) : ℤ) -
    owedOutage pkg.book (pkg.dateOf s)) : ℝ) = payoffOf pkg s + (receivables pkg.book
    (pkg.dateOf s + 1) - receivables pkg.book (pkg.dateOf s)) :=
  ⟨rfl, owed_increment_eq (P := P) pkg.book (pkg.dateOf s)⟩

#print axioms StateContingentContractFormation.payoff_eq_receipts_and_split

omit [Fintype P] [DecidableEq P] [Fintype S] [Fintype J] in
/-- The derived right's projections and claim, state by state: holder and share are the
package's, the claim is the share of derived settled receipts. -/
theorem claim_eq_share_payoff (pkg : FormationPackage P S J) : (rightOf pkg).holder =
    pkg.holder ∧ (rightOf pkg).share = pkg.share ∧ (rightOf pkg).payoff = payoffOf pkg ∧ ∀ s
    : S, claimOf pkg s = pkg.share * payoffOf pkg s :=
  ⟨rfl, rfl, rfl, fun _s : S => rfl⟩

#print axioms StateContingentContractFormation.claim_eq_share_payoff

omit [Fintype S] [Fintype J] in
/-- **Glue: ledger owed is the two book legs** at the derived ledger (Stage 1217
`ledger_decomposition`). -/
theorem ledger_owed_eq (pkg : FormationPackage P S J) (t : ℕ) : owedAt (ledgerOf pkg) t =
    owedDone pkg.book t + owedOutage pkg.book t := by
  have h := (ledger_decomposition (P := P) (K := JobKind)
    (ledgerOf pkg) t).1
  simpa [ledgerOf, owedDone, owedOutage] using h

#print axioms StateContingentContractFormation.ledger_owed_eq

omit [Fintype S] [Fintype J] in
/-- **Glue: ledger settled is the two settled book legs.** -/
theorem ledger_settled_eq (pkg : FormationPackage P S J) (t : ℕ) : settledAt (ledgerOf pkg)
    t = settledDone pkg.book t + settledOutage pkg.book t := by
  have h := (ledger_decomposition (P := P) (K := JobKind)
    (ledgerOf pkg) t).2.1
  simpa [ledgerOf, settledDone, settledOutage] using h

#print axioms StateContingentContractFormation.ledger_settled_eq

omit [Fintype S] [Fintype J] in
/-- **Glue: ledger receivables are the two legs' gap**, recognised minus settled, cast once to
the reals. -/
theorem ledger_receivables_eq (pkg : FormationPackage P S J) (t : ℕ) : ledgerReceivables
    (ledgerOf pkg) t = ((owedDone pkg.book t + owedOutage pkg.book t : ℕ) : ℝ) -
    ((settledDone pkg.book t + settledOutage pkg.book t : ℕ) : ℝ) := by
  simp only [ledgerReceivables, ledger_owed_eq, ledger_settled_eq]

#print axioms StateContingentContractFormation.ledger_receivables_eq

omit [Fintype P] [Fintype S] [Fintype J] in
/-- **Glue: the operator's net ledger receipts are B1 receipts** at distinct buyer and operator
(Stage 1217 `ledger_budget_join`), hence the derived payoff at any state dated at that
transition. -/
theorem net_receipts_eq_receipts (pkg : FormationPackage P S J) (t : ℕ) (hne :
    pkg.book.buyer ≠ pkg.book.op) : netReceipts (ledgerOf pkg) pkg.book.op t = receipts
    pkg.book t ∧ ∀ s : S, pkg.dateOf s = t → netReceipts (ledgerOf pkg) pkg.book.op t =
    payoffOf pkg s := by
  have h := (ledger_budget_join (P := P) (K := JobKind)
    (ledgerOf pkg) zeroLines t pkg.book hne).2.1
  refine ⟨h, fun s : S => fun hs : pkg.dateOf s = t => ?_⟩
  have h2 : receipts pkg.book t = payoffOf pkg s := by
    show receipts pkg.book t = receipts pkg.book (pkg.dateOf s)
    rw [hs]
  exact h.trans h2

#print axioms StateContingentContractFormation.net_receipts_eq_receipts

omit [Fintype P] [DecidableEq P] [Fintype S] [Fintype J] in
/-- **Obligations form the claims the right is a share of.** -/
theorem obligations_form_claims (pkg : FormationPackage P S J) (t : ℕ) (sold :
    FinancingClaims.Claim P → Prop) [DecidablePred sold] (funder : P) :
    FinancingClaims.total ((triggered (useContract pkg.book.buyer pkg.book.op
    pkg.book.price) (pkg.book.hist t) (pkg.book.state t).recog).map FinancingClaims.ofOblig)
    = owedDone pkg.book t ∧ FinancingClaims.total ((triggered (serviceContract pkg.book.op
    pkg.book.buyer pkg.book.penalty) (pkg.book.hist t) (pkg.book.state t).recog).map
    FinancingClaims.ofOblig) = owedOutage pkg.book t ∧ FinancingClaims.total (((triggered
    (useContract pkg.book.buyer pkg.book.op pkg.book.price) (pkg.book.hist t)
    (pkg.book.state t).recog).map FinancingClaims.ofOblig).map fun cl :
    FinancingClaims.Claim P => if sold cl then FinancingClaims.assign cl funder else cl) =
    owedDone pkg.book t ∧ (∀ cl : FinancingClaims.Claim P, (FinancingClaims.assign cl
    funder).ob = cl.ob ∧ (FinancingClaims.assign cl funder).holder = funder) ∧ (∀ o :
    Obligation P, (settle o).amount = o.amount ∧ (settle o).payee = o.payee) := by
  have huse := rights_from_obligations (P := P) (K := JobKind)
    (useContract pkg.book.buyer pkg.book.op pkg.book.price)
    (pkg.book.hist t) (pkg.book.state t).recog sold funder
  have hservice := rights_from_obligations (P := P) (K := JobKind)
    (serviceContract pkg.book.op pkg.book.buyer pkg.book.penalty)
    (pkg.book.hist t) (pkg.book.state t).recog sold funder
  exact ⟨huse.1, hservice.1, huse.2.1, huse.2.2.2.1, huse.2.2.2.2⟩

#print axioms StateContingentContractFormation.obligations_form_claims

omit [Fintype P] [DecidableEq P] [Fintype J] in
/-- **The derived right is priced at its share of receipt value** -/
theorem priced_from_recognised (pkg : FormationPackage P S J) (μ : S → ℝ) (g : S → ℝ) (hμ :
    MarkovStationary.Law μ) (hg : ∑ s : S, μ s * g s = 1) {H : Type*} [Fintype H] (α : H →
    ℝ) (hα : ∑ i : H, α i = 1) : rightValueOf pkg = pkg.share *
    StateContingentComputeClaims.priceOf pkg.statePrice (payoffOf pkg) ∧ rightPrice (fun s :
    S => μ s * g s) (rightOf pkg) = pkg.share * ((∑ s : S, μ s * payoffOf pkg s) +
    CorrelatedComputeShockLaw.cov μ (payoffOf pkg) g) ∧ (0 ≤ CorrelatedComputeShockLaw.cov μ
    (payoffOf pkg) g → 0 ≤ pkg.share → pkg.share * (∑ s : S, μ s * payoffOf pkg s) ≤
    rightPrice (fun s : S => μ s * g s) (rightOf pkg)) ∧ (∑ i : H, α i *
    StateContingentComputeClaims.priceOf pkg.statePrice (payoffOf pkg)) =
    StateContingentComputeClaims.priceOf pkg.statePrice (payoffOf pkg) ∧ rightValueOf pkg =
    RiskAdjustedComputeEquityValuation.equityValue pkg.statePrice (claimOf pkg) :=
  by
  obtain ⟨h1, h2, h3, h4, h5, -⟩ :=
    contingent_right_priced (P := P) (S := S) pkg.statePrice
      (rightOf pkg) μ g hμ hg α hα
  exact ⟨h1, h2, h3, h4, h5⟩

#print axioms StateContingentContractFormation.priced_from_recognised

omit [Fintype P] [DecidableEq P] [Fintype J] in
/-- **The derived right never defaults** -/
theorem never_defaults_from_recognised (pkg : FormationPackage P S J) (hshare0 : 0 ≤
    pkg.share) (hshare1 : pkg.share ≤ 1) (hpay : ∀ s : S, 0 ≤ payoffOf pkg s) : (∀ s : S,
    claimOf pkg s ≤ payoffOf pkg s) ∧ RiskSharingContracts.IsDefaultFree Finset.univ
    (payoffOf pkg) (claimOf pkg) ∧ (∀ s : S, ShockIncidence.shortfall (claimOf pkg s)
    (payoffOf pkg s) = 0) ∧ (∀ F : ℝ, 0 ≤ F → (∀ s : S, F ≤ payoffOf pkg s) → (∀ s : S, min
    F (payoffOf pkg s) = F) ∧ RiskSharingContracts.IsDefaultFree Finset.univ (payoffOf pkg)
    (fun s : S => min F (payoffOf pkg s))) :=
  contingent_never_defaults (P := P) (S := S) (rightOf pkg)
    hshare0 hshare1 hpay

#print axioms StateContingentContractFormation.never_defaults_from_recognised

omit [Fintype P] [DecidableEq P] in
/-- **Span, and the recognition residual outside it** -/
theorem span_and_residual_at_package (pkg : FormationPackage P S J) (d : J →
    StateContingentComputeClaims.Claim S) (hr : claimOf pkg ∈
    StateContingentComputeClaims.Span d) : (∃ θ : J → ℝ, ∀ s : S, claimOf pkg s =
    IncompleteNegishi.pay d θ s) ∧ (∀ ψ : S → ℝ, ∀ θ : J → ℝ,
    StateContingentComputeClaims.priceOf ψ (fun s : S => IncompleteNegishi.pay d θ s) = ∑ j
    : J, StateContingentComputeClaims.priceOf ψ (d j) * θ j) ∧ (∀ ψ : S → ℝ, ∀ η : S → ℝ, (∀
    j : J, StateContingentComputeClaims.priceOf η (d j) = 0) → ∀ j : J,
    StateContingentComputeClaims.priceOf (fun s : S => ψ s + η s) (d j) =
    StateContingentComputeClaims.priceOf ψ (d j)) ∧ (∀ β : J → ℝ, ∀ Y : S → ℝ, ∀ w : S → ℝ,
    ∀ F : ℝ, ∀ s₁ : S, ∀ s₂ : S, Y s₁ = Y s₂ → w s₁ < F → F ≤ w s₂ →
    StateContingentComputeClaims.wageClaim w F ∉ StateContingentComputeClaims.Span (fun j :
    J => fun s : S => β j * Y s)) ∧ ((fun s : Fin 2 => if s = (0 : Fin 2) then (1 : ℝ) else
    0) ∉ StateContingentComputeClaims.Span (fun _j : Fin 1 => fun _s : Fin 2 => (1 : ℝ)) ∧
    StateContingentComputeClaims.priceOf (fun _s : Fin 2 => (1 / 2 : ℝ)) (fun s : Fin 2 =>
    if s = (0 : Fin 2) then (1 : ℝ) else 0) = 1 / 2 ∧ StateContingentComputeClaims.priceOf
    (fun s : Fin 2 => if s = (0 : Fin 2) then (1 / 4 : ℝ) else 3 / 4) (fun s : Fin 2 => if s
    = (0 : Fin 2) then (1 : ℝ) else 0) = 1 / 4) :=
  span_and_residual (P := P) (S := S) (J := J) d (rightOf pkg) hr

#print axioms StateContingentContractFormation.span_and_residual_at_package

/-- **Formed rights paid by priority from a settlement pool** -/
theorem waterfall_formation (pool : ℕ) (cs : List ℕ) : (FinancingClaims.waterfall pool
    cs).sum = min pool cs.sum ∧ ((FinancingClaims.waterfall pool cs).sum = cs.sum ∨
    (FinancingClaims.waterfall pool cs).sum = pool) ∧ (∀ i : ℕ, ∀ h1 : i <
    (FinancingClaims.waterfall pool cs).length, ∀ h2 : i < cs.length,
    (FinancingClaims.waterfall pool cs)[i] ≤ cs[i]) ∧ (∀ c : ℕ, min pool c < c →
    FinancingClaims.waterfall (pool - min pool c) cs = List.replicate cs.length 0) ∧ (∀ {ι :
    Type*}, ∀ s : Finset ι, ∀ D : ι → ℝ, ∀ pay : ι → ℝ, ∀ A : ℝ, (∑ i ∈ s, pay i) ≤ A → A <
    ∑ i ∈ s, D i → ∃ i ∈ s, pay i < D i) ∧ (∀ {ι : Type*}, ∀ s : Finset ι, ∀ D : ι → ℝ, ∀ R
    : ℝ, (∑ i ∈ s, D i) ≤ R → ∃ pay : ι → ℝ, (∀ i ∈ s, pay i = D i) ∧ (∑ i ∈ s, pay i) ≤ R)
    ∧ (∀ {ι : Type*}, ∀ s : Finset ι, ∀ D : ι → ℝ, ∀ A : ℝ, 0 < ∑ i ∈ s, D i → (∑ i ∈ s, A *
    D i / ∑ j ∈ s, D j) = A) :=
  waterfall_rights_form pool cs

#print axioms StateContingentContractFormation.waterfall_formation

omit [Fintype P] [DecidableEq P] [Fintype S] [Fintype J] in
/-- **The formed right sits in the ESC budget** -/
theorem budget_from_recognised (pkg : FormationPackage P S J) (t : ℕ) (T : ℕ) :
    (EscFinancedProject.escBudget pkg.book pkg.lines).cash (t + 1) =
    (EscFinancedProject.escBudget pkg.book pkg.lines).cash t + receipts pkg.book t +
    pkg.lines.resaleProceeds t + pkg.lines.financeIn t - pkg.lines.inputCost t -
    pkg.lines.wages t - pkg.lines.maintenance t - pkg.lines.capex t -
    pkg.lines.distributions t ∧ (({ pkg.lines with receipts := EscFinancedProject.owedReceipts pkg.book } : ComputeFirmBudgetPath.Budget).cash T -
    (EscFinancedProject.escBudget pkg.book pkg.lines).cash T = receivables pkg.book T -
    receivables pkg.book 0) ∧ (({ pkg.lines with receipts := EscFinancedProject.owedReceipts pkg.book } : ComputeFirmBudgetPath.Budget).cash T < receivables pkg.book T - receivables
    pkg.book 0 → ¬ (EscFinancedProject.escBudget pkg.book pkg.lines).Solvent T) :=
  ⟨EscFinancedProject.esc_budget_identity (P := P)
      (b := pkg.book) (lines := pkg.lines) t,
    (EscFinancedProject.receivables_overstate (P := P)
      (b := pkg.book) (lines := pkg.lines) T).1,
    (EscFinancedProject.receivables_overstate (P := P)
      (b := pkg.book) (lines := pkg.lines) T).2⟩

#print axioms StateContingentContractFormation.budget_from_recognised

omit [Fintype P] [DecidableEq P] [Fintype J] in
/-- **Reserve first, owners last, at formation** -/
theorem reserve_first_formation (pkg : FormationPackage P S J) {H : Type*} [Fintype H] (α :
    H → ℝ) (hα : ∀ i : H, 0 ≤ α i) (hsum : ∑ i : H, α i = 1) (t : ℕ) (xs : List ℝ) (hd0 : 0
    ≤ pkg.lines.distributions t) (hd : pkg.lines.distributions t ≤
    (EscFinancedProject.escBudget pkg.book pkg.lines).freeCash t -
    FormationLedgerCore.bufferNeeded xs) : 0 ≤ EscReplacementAndDistribution.topUp
    pkg.escrow (rightValueOf pkg) pkg.stocks.reserve ∧ EscReplacementAndDistribution.topUp
    pkg.escrow (rightValueOf pkg) pkg.stocks.reserve ≤ max pkg.escrow 0 ∧
    EscReplacementAndDistribution.topUp pkg.escrow (rightValueOf pkg) pkg.stocks.reserve ≤
    max (rightValueOf pkg - pkg.stocks.reserve) 0 ∧ pkg.lines.distributions t ≤
    (EscFinancedProject.escBudget pkg.book pkg.lines).freeCash t ∧ (∑ i : H, α i *
    pkg.lines.distributions t) = pkg.lines.distributions t ∧ ∀ i : H, 0 ≤ α i *
    pkg.lines.distributions t := by
  have htop := EscReplacementAndDistribution.topUp_bounds
    pkg.escrow (rightValueOf pkg) pkg.stocks.reserve
  have hdist := EscReplacementAndDistribution.distributions_only_free
    (P := P) (b := pkg.book) (lines := pkg.lines) (H := H)
    α hα hsum t xs hd0 hd
  exact ⟨htop.1, htop.2.1, htop.2.2.1, hdist.1, hdist.2.2.1,
    hdist.2.2.2⟩

#print axioms StateContingentContractFormation.reserve_first_formation

omit [Fintype P] [DecidableEq P] [Fintype S] [Fintype J] in
/-- **Gate fraction and clearing receipts at the package** -/
theorem psi_bounds_and_receipts (pkg : FormationPackage P S J) (hg : GateValid pkg.gates) :
    0 ≤ psiOf pkg ∧ psiOf pkg ≤ 1 ∧ (psiOf pkg = 1 ↔ pkg.gates.quality = 1 ∧ pkg.gates.audit
    = 1 ∧ pkg.gates.attest = 1) ∧ (pkg.gates.quality < 1 ∨ pkg.gates.audit < 1 ∨
    pkg.gates.attest < 1 → psiOf pkg < 1) ∧ (budgetLinesOf (psiOf pkg)
    pkg.quantities).receipts = psiOf pkg * pkg.quantities.p * pkg.quantities.C +
    pkg.quantities.falseSettled ∧ (stepStocks (psiOf pkg) pkg.quantities
    pkg.stocks).receivables - pkg.stocks.receivables = (1 - psiOf pkg) * pkg.quantities.p *
    pkg.quantities.C ∧ ((budgetLinesOf (psiOf pkg) pkg.quantities).receipts -
    pkg.quantities.falseSettled) + ((stepStocks (psiOf pkg) pkg.quantities
    pkg.stocks).receivables - pkg.stocks.receivables) = pkg.quantities.p * pkg.quantities.C := by
  have hpsi := recognitionFraction_bounds (g := pkg.gates) hg
  have hrec := receipts_from_clearing (J := J) (psiOf pkg)
    pkg.quantities pkg.stocks
  exact ⟨hpsi.1, hpsi.2.1, hpsi.2.2.1, hpsi.2.2.2, hrec.1,
    hrec.2.1, hrec.2.2.1⟩

#print axioms StateContingentContractFormation.psi_bounds_and_receipts

omit [Fintype P] [DecidableEq P] [Fintype S] [Fintype J] in
/-- **Successor coherence of the transition** -/
theorem successor_coherence (pkg : FormationPackage P S J) {adm : ℕ → Prop} {upholds : ℕ →
    Prop} {closed : ℕ → Prop} (t : ℕ) (h : FormationHypotheses pkg t adm upholds closed) :
    (stepStocks (psiOf pkg) pkg.quantities pkg.stocks).hist = pkg.book.hist t ++
    pkg.quantities.newEvents ∧ (stepStocks (psiOf pkg) pkg.quantities pkg.stocks).dispute =
    pkg.quantities.nextDispute ∧ (stepStocks (psiOf pkg) pkg.quantities pkg.stocks).escrow =
    pkg.stocks.escrow + pkg.quantities.escrowIn - pkg.quantities.escrowOut := by
  refine ⟨?_, rfl, rfl⟩
  show pkg.stocks.hist ++ pkg.quantities.newEvents
    = pkg.book.hist t ++ pkg.quantities.newEvents
  rw [h.hist_coherent]

#print axioms StateContingentContractFormation.successor_coherence

omit [Fintype P] [DecidableEq P] [Fintype S] [Fintype J] in
/-- **Settled never exceeds recognised at the package** -/
theorem settled_le_owed_at_package (pkg : FormationPackage P S J) {adm : ℕ → Prop} {upholds
    : ℕ → Prop} {closed : ℕ → Prop} (t : ℕ) (ht : DisputeFinality.Reach adm upholds closed
    (pkg.book.state t)) : settledDone pkg.book t ≤ owedDone pkg.book t ∧ settledOutage
    pkg.book t ≤ owedOutage pkg.book t ∧ settledAt (ledgerOf pkg) t ≤ EventEconomy.payable
    (ledgerOf pkg).contracts ((ledgerOf pkg).hist t) ((ledgerOf pkg).state t).fin ∧
    EventEconomy.payable (ledgerOf pkg).contracts ((ledgerOf pkg).hist t) ((ledgerOf
    pkg).state t).fin ≤ owedAt (ledgerOf pkg) t ∧ 0 ≤ ledgerReceivables (ledgerOf pkg) t := by
  have hbook := settled_le_recognised (P := P) (adm := adm)
    (upholds := upholds) (closed := closed) pkg.book t ht
  have hledger := settled_le_owed_ledger (P := P) (K := JobKind)
    (adm := adm) (upholds := upholds) (closed := closed)
    (ledgerOf pkg) t ht
  exact ⟨hbook.1, hbook.2, hledger.1, hledger.2.1, hledger.2.2.2⟩

#print axioms StateContingentContractFormation.settled_le_owed_at_package

omit [Fintype P] [DecidableEq P] [Fintype J] in
/-- **Value and haircut bounds** -/
theorem haircut_escrow_bounds (pkg : FormationPackage P S J) (hshare : 0 ≤ pkg.share) (hpay
    : ∀ s : S, 0 ≤ payoffOf pkg s) (hprice : ∀ s : S, 0 < pkg.statePrice s) (hh0 : 0 ≤
    pkg.haircut) (hh1 : pkg.haircut ≤ 1) : 0 ≤ rightValueOf pkg ∧ 0 ≤ haircutValueOf pkg ∧
    haircutValueOf pkg ≤ rightValueOf pkg ∧ rightValueOf pkg - haircutValueOf pkg =
    pkg.haircut * rightValueOf pkg := by
  have hsum : 0 ≤ StateContingentComputeClaims.priceOf
      pkg.statePrice (payoffOf pkg) := by
    show 0 ≤ ∑ s : S, pkg.statePrice s * payoffOf pkg s
    exact Finset.sum_nonneg fun s : S => fun _hs : s ∈ Finset.univ =>
      mul_nonneg (hprice s).le (hpay s)
  have hvalue_eq : rightValueOf pkg
      = pkg.share * StateContingentComputeClaims.priceOf
          pkg.statePrice (payoffOf pkg) := by
    show (∑ s : S, pkg.statePrice s * (pkg.share * payoffOf pkg s))
      = pkg.share * ∑ s : S, pkg.statePrice s * payoffOf pkg s
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun s : S =>
      fun _hs : s ∈ Finset.univ => by ring
  have hvalue : 0 ≤ rightValueOf pkg := by
    rw [hvalue_eq]
    exact mul_nonneg hshare hsum
  refine ⟨hvalue, ?_, ?_, by unfold haircutValueOf; ring⟩
  · unfold haircutValueOf
    exact mul_nonneg (by linarith) hvalue
  · unfold haircutValueOf
    have hle : (1 - pkg.haircut) * rightValueOf pkg
        ≤ 1 * rightValueOf pkg :=
      mul_le_mul_of_nonneg_right (by linarith) hvalue
    simpa using hle

#print axioms StateContingentContractFormation.haircut_escrow_bounds

omit [Fintype J] in
/-- **Headline: state-contingent contract formation from recognised states.** -/
theorem formation_from_recognised_states (pkg : FormationPackage P S J) {adm : ℕ → Prop}
    {upholds : ℕ → Prop} {closed : ℕ → Prop} (t : ℕ) (h : FormationHypotheses pkg t adm
    upholds closed) : (∀ s : S, payoffOf pkg s = receipts pkg.book (pkg.dateOf s)) ∧ (∀ s :
    S, (((owedDone pkg.book (pkg.dateOf s + 1) : ℤ) - owedDone pkg.book (pkg.dateOf s)) -
    ((owedOutage pkg.book (pkg.dateOf s + 1) : ℤ) - owedOutage pkg.book (pkg.dateOf s)) : ℝ)
    = payoffOf pkg s + (receivables pkg.book (pkg.dateOf s + 1) - receivables pkg.book
    (pkg.dateOf s))) ∧ owedAt (ledgerOf pkg) t = owedDone pkg.book t + owedOutage pkg.book t
    ∧ settledAt (ledgerOf pkg) t = settledDone pkg.book t + settledOutage pkg.book t ∧
    ledgerReceivables (ledgerOf pkg) t = ((owedDone pkg.book t + owedOutage pkg.book t : ℕ)
    : ℝ) - ((settledDone pkg.book t + settledOutage pkg.book t : ℕ) : ℝ) ∧ (∀ s : S,
    pkg.dateOf s = t → netReceipts (ledgerOf pkg) pkg.book.op t = payoffOf pkg s) ∧
    rightValueOf pkg = pkg.share * StateContingentComputeClaims.priceOf pkg.statePrice
    (payoffOf pkg) ∧ (∀ s : S, claimOf pkg s ≤ payoffOf pkg s) ∧
    RiskSharingContracts.IsDefaultFree Finset.univ (payoffOf pkg) (claimOf pkg) ∧ (∀ s : S,
    ShockIncidence.shortfall (claimOf pkg s) (payoffOf pkg s) = 0) ∧ settledDone pkg.book t
    ≤ owedDone pkg.book t ∧ 0 ≤ ledgerReceivables (ledgerOf pkg) t ∧ 0 ≤ psiOf pkg ∧ psiOf
    pkg ≤ 1 ∧ (stepStocks (psiOf pkg) pkg.quantities pkg.stocks).hist = pkg.book.hist t ++
    pkg.quantities.newEvents ∧ (EscFinancedProject.escBudget pkg.book pkg.lines).cash (t +
    1) = (EscFinancedProject.escBudget pkg.book pkg.lines).cash t + receipts pkg.book t +
    pkg.lines.resaleProceeds t + pkg.lines.financeIn t - pkg.lines.inputCost t -
    pkg.lines.wages t - pkg.lines.maintenance t - pkg.lines.capex t -
    pkg.lines.distributions t ∧ 0 ≤ haircutValueOf pkg ∧ haircutValueOf pkg ≤ rightValueOf
    pkg := by
  have hsplit := fun s : S => payoff_eq_receipts_and_split pkg s
  have hnet := net_receipts_eq_receipts pkg t h.distinct
  have hnever := never_defaults_from_recognised pkg h.share_nonneg
    h.share_le_one h.payoff_nonneg
  have hsettled := settled_le_owed_at_package pkg t h.reach
  have hpsi := psi_bounds_and_receipts pkg h.gate_valid
  have hsucc := successor_coherence pkg t h
  have hbudget := budget_from_recognised pkg t t
  have hhair := haircut_escrow_bounds pkg h.share_nonneg
    h.payoff_nonneg h.price_pos h.haircut_nonneg h.haircut_le_one
  have hvalue : rightValueOf pkg
      = pkg.share * StateContingentComputeClaims.priceOf
          pkg.statePrice (payoffOf pkg) := by
    show (∑ s : S, pkg.statePrice s * (pkg.share * payoffOf pkg s))
      = pkg.share * ∑ s : S, pkg.statePrice s * payoffOf pkg s
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun s : S =>
      fun _hs : s ∈ Finset.univ => by ring
  exact ⟨fun s : S => (hsplit s).1, fun s : S => (hsplit s).2,
    ledger_owed_eq pkg t, ledger_settled_eq pkg t,
    ledger_receivables_eq pkg t, hnet.2, hvalue, hnever.1,
    hnever.2.1, hnever.2.2.1, hsettled.1, hsettled.2.2.2.2,
    hpsi.1, hpsi.2.1, hsucc.1, hbudget.1, hhair.2.1, hhair.2.2.1⟩

#print axioms StateContingentContractFormation.formation_from_recognised_states

omit [Fintype P] [DecidableEq P] [Fintype J] in
/-- **NEGATIVE: a formed contingent right is not cash.** -/
theorem negative_right_not_cash_at_package (pkg : FormationPackage P S J) (hprice : ∀ s : S,
    0 < pkg.statePrice s) (hshare : 0 < pkg.share) (hpay : ∀ s : S, 0 ≤ payoffOf pkg s) (s₀
    : S) (hs₀ : 0 < payoffOf pkg s₀) (t : ℕ) (hdone : settledDone pkg.book (t + 1) =
    settledDone pkg.book t) (hout : settledOutage pkg.book (t + 1) = settledOutage pkg.book
    t) : 0 < rightValueOf pkg ∧ receipts pkg.book t = 0 ∧ (∀ spend : ℝ, spend ≤ (0 : ℝ) → ¬
    0 < spend) ∧ (∀ m : ℤ, ∀ p : ℤ, (-m) + p + (m - p) = 0) :=
  let h := contingent_right_not_cash.{_, _, 0} (P := P) (S := S)
    pkg.statePrice hprice (rightOf pkg) hshare hpay s₀ hs₀
    pkg.book t hdone hout
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩

#print axioms StateContingentContractFormation.negative_right_not_cash_at_package

omit [Fintype P] [DecidableEq P] [Fintype J] in
/-- **NEGATIVE: fixing the amount reintroduces default.** -/
theorem negative_fixed_amount_reintroduces_default (pkg : FormationPackage P S J) (hshare0 :
    0 ≤ pkg.share) (hshare1 : pkg.share ≤ 1) (hpay : ∀ s : S, 0 ≤ payoffOf pkg s) (D : ℝ) (s
    : S) (hD : payoffOf pkg s < D) {ι : Type*} [Fintype ι] (b : ι → ℝ) (hB : payoffOf pkg s
    < ∑ i : ι, b i) (pay : ι → ℝ) (hfeas : (∑ i : ι, pay i) ≤ payoffOf pkg s) : 0 <
    ShockIncidence.shortfall D (payoffOf pkg s) ∧ s ∈ ShockIncidence.defaults D (payoffOf
    pkg) ∧ (∃ i : ι, pay i < b i) ∧ ShockIncidence.shortfall (claimOf pkg s) (payoffOf pkg
    s) = 0 ∧ ¬ RiskSharingContracts.IsDefaultFree Finset.univ (payoffOf pkg) (fun _s : S =>
    D) :=
  fixed_right_reintroduces_default (P := P) (S := S) (ι := ι)
    (rightOf pkg) hshare0 hshare1 hpay D s hD b hB pay hfeas

#print axioms StateContingentContractFormation.negative_fixed_amount_reintroduces_default

omit [Fintype P] [DecidableEq P] [Fintype J] in
/-- **NEGATIVE (derived): unrecognised work forms no right.** -/
theorem negative_unrecognised_forms_no_right (pkg : FormationPackage P S J) {adm : ℕ → Prop}
    {upholds : ℕ → Prop} {closed : ℕ → Prop} (hreach : ∀ t : ℕ, DisputeFinality.Reach adm
    upholds closed (pkg.book.state t)) (hrecog : ∀ t : ℕ, (pkg.book.state t).recog = ∅) : (∀
    s : S, payoffOf pkg s = 0) ∧ (∀ s : S, claimOf pkg s = 0) ∧ rightValueOf pkg = 0 := by
  have hpay : ∀ s : S, payoffOf pkg s = 0 := fun s : S =>
    unrecognised_unpaid (P := P) (adm := adm) (upholds := upholds)
      (closed := closed) pkg.book hreach hrecog (pkg.dateOf s)
  refine ⟨hpay, fun s : S => by
    show pkg.share * payoffOf pkg s = 0
    rw [hpay s, mul_zero], ?_⟩
  show (∑ s : S, pkg.statePrice s * (pkg.share * payoffOf pkg s))
    = 0
  exact Finset.sum_eq_zero fun s : S =>
    fun _hs : s ∈ Finset.univ => by rw [hpay s, mul_zero, mul_zero]

#print axioms StateContingentContractFormation.negative_unrecognised_forms_no_right

omit [Fintype P] [DecidableEq P] [Fintype S] [Fintype J] in
/-- **NEGATIVE (derived): unsettled recognition forms no payoff.** -/
theorem negative_unsettled_recognition_forms_no_payoff (pkg : FormationPackage P S J) (s :
    S) (hdone : settledDone pkg.book (pkg.dateOf s + 1) = settledDone pkg.book (pkg.dateOf
    s)) (hout : settledOutage pkg.book (pkg.dateOf s + 1) = settledOutage pkg.book
    (pkg.dateOf s)) : payoffOf pkg s = 0 ∧ claimOf pkg s = 0 ∧ (((owedDone pkg.book
    (pkg.dateOf s + 1) : ℤ) - owedDone pkg.book (pkg.dateOf s)) - ((owedOutage pkg.book
    (pkg.dateOf s + 1) : ℤ) - owedOutage pkg.book (pkg.dateOf s)) : ℝ) = receivables
    pkg.book (pkg.dateOf s + 1) - receivables pkg.book (pkg.dateOf s) := by
  have hpay : payoffOf pkg s = 0 :=
    recognised_unsettled_not_cash (P := P) pkg.book
      (pkg.dateOf s) hdone hout
  have hsplit := (payoff_eq_receipts_and_split pkg s).2
  refine ⟨hpay, by
    show pkg.share * payoffOf pkg s = 0
    rw [hpay, mul_zero], ?_⟩
  rw [hsplit, hpay, zero_add]

#print axioms StateContingentContractFormation.negative_unsettled_recognition_forms_no_payoff

omit [Fintype P] [DecidableEq P] [Fintype S] [Fintype J] in
/-- **NEGATIVE (derived): recognition does not pin the share, hence not the right or its value.** -/
theorem negative_recognition_does_not_pin_share_or_price (pkg : FormationPackage P S J) (a :
    ℝ) (b : ℝ) (hab : a ≠ b) (s : S) (hs : payoffOf pkg s ≠ 0) : payoffOf { pkg with share
    := a } s = payoffOf pkg s ∧ payoffOf { pkg with share := b } s = payoffOf pkg s ∧
    claimOf { pkg with share := a } s ≠ claimOf { pkg with share := b } s ∧ ({ pkg with
    share := a } : FormationPackage P S J).book = pkg.book ∧ ({ pkg with share := b } :
    FormationPackage P S J).dateOf = pkg.dateOf := by
  have hclaim_a : claimOf { pkg with share := a } s
      = a * payoffOf pkg s := rfl
  have hclaim_b : claimOf { pkg with share := b } s
      = b * payoffOf pkg s := rfl
  refine ⟨rfl, rfl, ?_, rfl, rfl⟩
  rw [hclaim_a, hclaim_b]
  intro hEq
  exact hab (mul_right_cancel₀ hs hEq)

#print axioms StateContingentContractFormation.negative_recognition_does_not_pin_share_or_price

/-- **NEGATIVE: outside the span, formation does not pin the price** -/
theorem negative_unspanned_price_not_unique : (fun s : Fin 2 => if s = (0 : Fin 2) then (1 :
    ℝ) else 0) ∉ StateContingentComputeClaims.Span (fun _j : Fin 1 => fun _s : Fin 2 => (1 :
    ℝ)) ∧ (∀ s : Fin 2, 0 < (fun _s : Fin 2 => (1 / 2 : ℝ)) s) ∧ (∀ s : Fin 2, 0 < (fun s :
    Fin 2 => if s = (0 : Fin 2) then (1 / 4 : ℝ) else 3 / 4) s) ∧
    StateContingentComputeClaims.priceOf (fun _s : Fin 2 => (1 / 2 : ℝ)) (fun _s : Fin 2 =>
    (1 : ℝ)) = 1 ∧ StateContingentComputeClaims.priceOf (fun s : Fin 2 => if s = (0 : Fin 2)
    then (1 / 4 : ℝ) else 3 / 4) (fun _s : Fin 2 => (1 : ℝ)) = 1 ∧
    StateContingentComputeClaims.priceOf (fun _s : Fin 2 => (1 / 2 : ℝ)) (fun s : Fin 2 =>
    if s = (0 : Fin 2) then (1 : ℝ) else 0) = 1 / 2 ∧ StateContingentComputeClaims.priceOf
    (fun s : Fin 2 => if s = (0 : Fin 2) then (1 / 4 : ℝ) else 3 / 4) (fun s : Fin 2 => if s
    = (0 : Fin 2) then (1 : ℝ) else 0) = 1 / 4 :=
  let h := StateContingentComputeClaims.state_prices_not_unique_incomplete
    (S := Fin 2) (J := Fin 1)
  ⟨h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1,
    h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2⟩

#print axioms StateContingentContractFormation.negative_unspanned_price_not_unique

omit [Fintype P] [DecidableEq P] [Fintype S] [Fintype J] in
/-- **NEGATIVE: a duplicated recognised event is owed twice** without identifier uniqueness, and
the duplicated history is not well-formed (Stage 1217 `duplicate_event_double_counts` at the
package use contract). -/
theorem negative_duplicate_event_double_counts (pkg : FormationPackage P S J) (e : Event
    JobKind) (hkind : e.kind = JobKind.done) : RightsObligations.total (triggered
    (useContract pkg.book.buyer pkg.book.op pkg.book.price) [e, e] {e.id}) = 2 *
    pkg.book.price ∧ RightsObligations.total (triggered (useContract pkg.book.buyer
    pkg.book.op pkg.book.price) [e] {e.id}) = pkg.book.price ∧ EventEconomy.payable
    [useContract pkg.book.buyer pkg.book.op pkg.book.price] [e, e] {e.id} = 2 *
    pkg.book.price ∧ ¬ EventHistory.WF [e, e] := by
  have h := duplicate_event_double_counts (P := P) (K := JobKind)
    (useContract pkg.book.buyer pkg.book.op pkg.book.price) e hkind
  simpa [useContract] using h

#print axioms StateContingentContractFormation.negative_duplicate_event_double_counts

omit [Fintype P] [DecidableEq P] [Fintype S] [Fintype J] in
/-- **NEGATIVE: paying owners before the reserve unfunds replacement** -/
theorem negative_payout_before_reserve (pkg : FormationPackage P S J) (c : ℝ) (Q : ℝ) (hc :
    0 < c) (hQ : 0 ≤ Q) (k : ℕ) (n : ℕ) (hdist : ∀ t : ℕ, pkg.lines.distributions t =
    EscReplacementAndDistribution.operatingSurplus pkg.book pkg.lines t) (hcapex : ∀ t : ℕ,
    c ≤ pkg.lines.capex t) (hfin : ∀ t : ℕ, pkg.lines.financeIn t = 0) (hresale : ∀ t : ℕ,
    pkg.lines.resaleProceeds t = 0) : (∀ T : ℕ, (EscFinancedProject.escBudget pkg.book
    pkg.lines).cash T ≤ pkg.lines.cash0 - T * c) ∧ (∃ T : ℕ, ¬ (EscFinancedProject.escBudget
    pkg.book pkg.lines).Solvent T) ∧ FormationLedgerCore.bufferNeeded
    (ComputeLifecycleFinance.life k 0 Q n) = n * Q :=
  EscReplacementAndDistribution.payout_before_reserve_unfunds
    (P := P) (b := pkg.book) (lines := pkg.lines) (c := c)
    (Q := Q) hc hQ k n hdist hcapex hfin hresale

#print axioms StateContingentContractFormation.negative_payout_before_reserve

/-- The witness dispute-record path: both jobs recognised from the start; job `0` final at date
`0`, paid during date `0`; job `1` final by date `1`, paid during date `1`. Settled receipts
are `5` at each of the two transitions. -/
def witnessStateAt : ℕ → DisputeFinality.St :=
  fun t : ℕ =>
    if t = 0 then ⟨{0, 1}, {0}, ∅, ∅⟩
    else if t = 1 then ⟨{0, 1}, {0, 1}, ∅, {0}⟩
    else ⟨{0, 1}, {0, 1}, ∅, {0, 1}⟩

#print axioms StateContingentContractFormation.witnessStateAt

/-- The witness history: two finished jobs at date `0`, with distinct identifiers. -/
def witnessHist : List (Event JobKind) :=
  [⟨0, 0, JobKind.done⟩, ⟨1, 0, JobKind.done⟩]

#print axioms StateContingentContractFormation.witnessHist

/-- The witness package: buyer `0`, operator and holder `1`, price `5`, penalty `2`, share `1 /
2`, states dated at transitions `0` and `1`, state prices `3 / 5` and `2 / 5`, one-half
quality gates, clearing price `8` and quantity `2` with no false leg, coherent stocks,
escrow `3`, haircut `1 / 5`. -/
noncomputable def witnessPackage : FormationPackage (Fin 2) (Fin 2) (Fin 1) where
  book :=
    { buyer := 0
      op := 1
      price := 5
      penalty := 2
      hist := fun _t : ℕ => witnessHist
      state := witnessStateAt }
  holder := 1
  share := 1 / 2
  dateOf := fun s : Fin 2 => s.val
  statePrice := fun s : Fin 2 => if s = 0 then 3 / 5 else 2 / 5
  gates :=
    { quality := 1 / 2
      audit := 1
      attest := 1 }
  quantities :=
    { p := 8
      C := 2
      labour := 1
      wage := 3
      inputBill := 2
      maintenance := 1
      capex := 1
      financeIn := 0
      distributions := 0
      resale := 0
      reserveIn := 0
      reserveDraw := 0
      escrowIn := 0
      escrowOut := 0
      falseSettled := 0
      nextServiceable := fun _j : Fin 1 => 4
      newEvents := []
      nextDispute := witnessStateAt 1 }
  stocks :=
    { cash := 10
      reserve := 2
      receivables := 10
      escrow := 1
      serviceable := fun _j : Fin 1 => 4
      hist := witnessHist
      dispute := witnessStateAt 0 }
  lines := zeroLines
  escrow := 3
  haircut := 1 / 5

#print axioms StateContingentContractFormation.witnessPackage

/-- The witness dispute record at date `0` is reachable: recognise `0`, recognise `1`, finalise
`0`, under universal admission and closure. -/
theorem witness_reach : DisputeFinality.Reach (fun _i : ℕ => True) (fun _i : ℕ => False)
    (fun _i : ℕ => True) (witnessPackage.book.state 0) := by
  have h1 : DisputeFinality.Reach (fun _i : ℕ => True)
      (fun _i : ℕ => False) (fun _i : ℕ => True)
      (⟨{0}, ∅, ∅, ∅⟩ : DisputeFinality.St) :=
    DisputeFinality.Reach.step DisputeFinality.Reach.init
      (DisputeFinality.Step.recognise DisputeFinality.init 0 trivial
        (by simp [DisputeFinality.init])
        (by simp [DisputeFinality.init]))
  have h2 : DisputeFinality.Reach (fun _i : ℕ => True)
      (fun _i : ℕ => False) (fun _i : ℕ => True)
      (⟨insert 1 {0}, ∅, ∅, ∅⟩ : DisputeFinality.St) :=
    DisputeFinality.Reach.step h1
      (DisputeFinality.Step.recognise ⟨{0}, ∅, ∅, ∅⟩ 1 trivial
        (by simp) (by simp))
  have h3 : DisputeFinality.Reach (fun _i : ℕ => True)
      (fun _i : ℕ => False) (fun _i : ℕ => True)
      (⟨insert 1 {0}, {0}, ∅, ∅⟩ : DisputeFinality.St) :=
    DisputeFinality.Reach.step h2
      (DisputeFinality.Step.finalise ⟨insert 1 {0}, ∅, ∅, ∅⟩ 0
        (by simp) trivial)
  have hrec : insert 1 ({0} : Finset ℕ) = {0, 1} := by
    ext x
    simp [or_comm]
  show DisputeFinality.Reach (fun _i : ℕ => True)
    (fun _i : ℕ => False) (fun _i : ℕ => True)
    (⟨{0, 1}, {0}, ∅, ∅⟩ : DisputeFinality.St)
  rw [← hrec]
  exact h3

#print axioms StateContingentContractFormation.witness_reach

/-- Witness settled and owed amounts: nothing settled at date `0`, `5` settled by date `1`, `10`
by date `2`, `10` owed and no outage amount at date `0`. -/
theorem witness_amounts : settledDone witnessPackage.book 0 = 0 ∧ settledDone
    witnessPackage.book 1 = 5 ∧ settledDone witnessPackage.book 2 = 10 ∧ settledOutage
    witnessPackage.book 0 = 0 ∧ settledOutage witnessPackage.book 1 = 0 ∧ settledOutage
    witnessPackage.book 2 = 0 ∧ owedDone witnessPackage.book 0 = 10 ∧ owedOutage
    witnessPackage.book 0 = 0 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [settledDone_eq (P := Fin 2)]
    simp [witnessPackage, witnessHist, witnessStateAt]
  · rw [settledDone_eq (P := Fin 2)]
    simp [witnessPackage, witnessHist, witnessStateAt]
  · rw [settledDone_eq (P := Fin 2)]
    simp [witnessPackage, witnessHist, witnessStateAt]
  · rw [settledOutage_eq (P := Fin 2)]
    simp [witnessPackage, witnessHist, witnessStateAt]
  · rw [settledOutage_eq (P := Fin 2)]
    simp [witnessPackage, witnessHist, witnessStateAt]
  · rw [settledOutage_eq (P := Fin 2)]
    simp [witnessPackage, witnessHist, witnessStateAt]
  · unfold owedDone
    rw [buyer_owes]
    simp [witnessPackage, witnessHist, witnessStateAt]
  · unfold owedOutage
    rw [operator_owes]
    simp [witnessPackage, witnessHist, witnessStateAt]

#print axioms StateContingentContractFormation.witness_amounts

/-- Witness derived payoff: settled receipts `5` at each state's transition. -/
theorem witness_payoff : payoffOf witnessPackage 0 = 5 ∧ payoffOf witnessPackage 1 = 5 := by
  obtain ⟨h0, h1, h2, ho0, ho1, ho2, -, -⟩ := witness_amounts
  constructor
  · show receipts witnessPackage.book 0 = 5
    simp only [receipts, h0, h1, ho0, ho1]
    norm_num
  · show receipts witnessPackage.book 1 = 5
    simp only [receipts, h1, h2, ho1, ho2]
    norm_num

#print axioms StateContingentContractFormation.witness_payoff

/-- **Non-vacuity witness.** -/
theorem witness : FormationHypotheses witnessPackage 0 (fun _i : ℕ => True) (fun _i : ℕ =>
    False) (fun _i : ℕ => True) ∧ payoffOf witnessPackage 0 = 5 ∧ payoffOf witnessPackage 1
    = 5 ∧ claimOf witnessPackage 0 = 5 / 2 ∧ claimOf witnessPackage 1 = 5 / 2 ∧ rightValueOf
    witnessPackage = 5 / 2 ∧ haircutValueOf witnessPackage = 2 ∧ owedAt (ledgerOf
    witnessPackage) 0 = 10 ∧ settledAt (ledgerOf witnessPackage) 0 = 0 ∧ ledgerReceivables
    (ledgerOf witnessPackage) 0 = 10 ∧ psiOf witnessPackage = 1 / 2 ∧ salesOf witnessPackage
    = 16 ∧ (budgetLinesOf (psiOf witnessPackage) witnessPackage.quantities).receipts = 8 ∧
    (budgetLinesOf (psiOf witnessPackage) witnessPackage.quantities).receipts < salesOf
    witnessPackage := by
  have hhyp : FormationHypotheses witnessPackage 0
      (fun _i : ℕ => True) (fun _i : ℕ => False)
      (fun _i : ℕ => True) := {
    share_nonneg := by norm_num [witnessPackage]
    share_le_one := by norm_num [witnessPackage]
    payoff_nonneg := by
      rw [Fin.forall_fin_two]
      constructor
      · rw [witness_payoff.1]
        norm_num
      · rw [witness_payoff.2]
        norm_num
    price_pos := by
      rw [Fin.forall_fin_two]
      constructor
      · show 0 < (if (0 : Fin 2) = 0 then (3 / 5 : ℝ) else 2 / 5)
        rw [ite_eq_left rfl]
        norm_num
      · show 0 < (if (1 : Fin 2) = 0 then (3 / 5 : ℝ) else 2 / 5)
        rw [ite_eq_right (by decide)]
        norm_num
    gate_valid := by
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
        norm_num [witnessPackage]
    reach := witness_reach
    distinct := by decide
    hist_coherent := rfl
    dispute_coherent := rfl
    escrow_nonneg := by norm_num [witnessPackage]
    haircut_nonneg := by norm_num [witnessPackage]
    haircut_le_one := by norm_num [witnessPackage] }
  have hclaim0 : claimOf witnessPackage 0 = 5 / 2 := by
    show witnessPackage.share * payoffOf witnessPackage 0 = 5 / 2
    rw [witness_payoff.1]
    norm_num [witnessPackage]
  have hclaim1 : claimOf witnessPackage 1 = 5 / 2 := by
    show witnessPackage.share * payoffOf witnessPackage 1 = 5 / 2
    rw [witness_payoff.2]
    norm_num [witnessPackage]
  have hvalue : rightValueOf witnessPackage = 5 / 2 := by
    show (∑ s : Fin 2, witnessPackage.statePrice s
        * (witnessPackage.share * payoffOf witnessPackage s))
      = 5 / 2
    rw [Fin.sum_univ_two, witness_payoff.1, witness_payoff.2]
    show (if (0 : Fin 2) = 0 then (3 / 5 : ℝ) else 2 / 5)
          * ((1 / 2) * 5)
        + (if (1 : Fin 2) = 0 then (3 / 5 : ℝ) else 2 / 5)
          * ((1 / 2) * 5) = 5 / 2
    rw [ite_eq_left rfl, ite_eq_right (by decide)]
    norm_num
  have hhair : haircutValueOf witnessPackage = 2 := by
    show (1 - witnessPackage.haircut)
        * rightValueOf witnessPackage = 2
    rw [hvalue]
    norm_num [witnessPackage]
  have howed : owedAt (ledgerOf witnessPackage) 0 = 10 := by
    rw [ledger_owed_eq, witness_amounts.2.2.2.2.2.2.1,
      witness_amounts.2.2.2.2.2.2.2]
  have hsettled : settledAt (ledgerOf witnessPackage) 0 = 0 := by
    rw [ledger_settled_eq, witness_amounts.1,
      witness_amounts.2.2.2.1]
  have hpsi : psiOf witnessPackage = 1 / 2 := by
    norm_num [psiOf, recognitionFraction, witnessPackage]
  have hsales : salesOf witnessPackage = 16 := by
    norm_num [salesOf, witnessPackage]
  have hreceipts : (budgetLinesOf (psiOf witnessPackage)
      witnessPackage.quantities).receipts = 8 := by
    have h := (psi_bounds_and_receipts witnessPackage
      hhyp.gate_valid).2.2.2.2.1
    rw [h, hpsi]
    norm_num [witnessPackage]
  refine ⟨hhyp, witness_payoff.1, witness_payoff.2, hclaim0,
    hclaim1, hvalue, hhair, howed, hsettled, ?_, hpsi, hsales,
    hreceipts, ?_⟩
  · simp only [ledgerReceivables, howed, hsettled]
    norm_num
  · rw [hreceipts, hsales]
    norm_num

#print axioms StateContingentContractFormation.witness

/-- **Headline witness.** Applying
`formation_from_recognised_states` at the concrete package
gives payoff equal to receipts at each state date. Both state
payoffs are `5`. -/
theorem formation_from_recognised_states_witness :
    (∀ s : Fin 2, payoffOf witnessPackage s
        = receipts witnessPackage.book
          (witnessPackage.dateOf s)) ∧
      payoffOf witnessPackage 0 = 5 ∧
      payoffOf witnessPackage 1 = 5 :=
  ⟨(formation_from_recognised_states witnessPackage 0
      witness.1).1,
    witness.2.1, witness.2.2.1⟩

#print axioms
  StateContingentContractFormation.formation_from_recognised_states_witness

end StateContingentContractFormation
