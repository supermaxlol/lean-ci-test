/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import CanonicalEconomicState
import InvariantDomainAndTruncation
import EndogenousFiniteHorizonExistence

/-!
# Economically admissible domain (Stage 1322)

Milestone 2 of the closure programme (1322--1326) opens here.
Stage 1238 defined feasible states at a supplied truncation:
stock caps `Kmax`, `Kcmax` and a price box, supplied as a
modelling power and named as such. Stage 1254 then defined the
invariant domain from stock bounds, capacity adequacy, cash and
reserve floors, governance inside a finite menu and budget/book
coherence, and read the truncation caps back off the domain
bounds (`truncation_derived`), with the price box degenerate at
unit cost. What neither stage did is separate, in one definition
on the shared state of Stage 1317, the clauses that are genuine
economic and institutional constraints from the clauses that are
truncation artefacts. That separation is this stage.

`Admissible` is defined on Stage 1317's canonical `State` from
constraints with economic or institutional content only:
coherence of the joined state (Stage 1317 `Coherent`: simplex
shares, register reconciled to the compute stock, budget
receipts equal to book receipts, opening stocks equal to dated
stocks, reserve inside cash, non-negative escrow and claims);
capacity adequacy (Stage 1254 `Adequate`: firm compute demand
at unit cost does not exceed the compute stock); floors on the
goods stock, the compute stock, cash and reserve; governance
inside the Stage 1253 menu with Stage 1238 `GovRanges`;
cumulative budget solvency at every date in Stage 1149's form;
positive saving fractions; and hours inside the time endowment.
There is no upper cap on either stock, no price box, and no
bound on claims, cash or escrow in the definition. The floors
are supplied institutional parameters, stated as a structure
with each field on its own line; they are not derived here, and
no claim is made that any particular floor values are the
economy's.

**Results.**

* `Admissible`, `AdmissibleStates`, `admissible_iff`: the domain
  and its clause-by-clause characterisation.
* `admissible_mono_floors`: weakening every floor enlarges the
  domain; admissibility is monotone in the institutional floors.
* `admissible_implies_feasible`: an admissible state is Stage
  1238 feasible at every truncation whose caps its stocks
  already meet. The truncation enters only as a comparison
  object; admissibility itself imposes no cap.
* `inDomain_iff_admissible_and_caps`: the exact separation.
  Stage 1317 `InDomain` (Stage 1254 `InvariantStates` on the
  endogenous projection, plus coherence), together with
  cumulative solvency and the hours endowment, is equivalent to
  admissibility at the floors read off the Stage 1254 bounds
  plus the two cap clauses `K ≤ Kmax` and `Kc ≤ Kcmax`. The
  caps are thereby isolated as precisely the truncation
  artefacts in the invariant domain: every other clause is an
  economic or institutional constraint already in `Admissible`.
* `KernelViable`, `admissible_kernel_of_cover`,
  `admissible_kernel_monotone`: viability read on the canonical
  state through Stage 1204's `ViabilityKernel` at the state's
  own budget net flow, with the dated reserve as the kernel
  reserve. An admissible state at or above a capacity floor
  whose reserve covers every cumulative prefix deficit to the
  horizon is kernel-viable, and kernel viability shrinks in the
  horizon by Stage 1238 `kernel_inside_feasible`, cited.
* `good_admissible`: every Stage 1256 good state, lifted to the
  canonical state at a register, claims vector and date making
  the lift coherent, with cumulative solvency and hours in the
  endowment, is admissible at the floors of the Stage 1254
  bounds. The good set sits inside the admissible domain. The
  converse -- every admissible state is good, i.e. carries a
  derived selection and an admissible successor -- is successor
  closure, Stage 1324, and is not claimed here.
* `admissible_of_claims_nonneg`: replacing the claims vector of
  an admissible state by any non-negative claims vector keeps
  admissibility, by Stage 1317 `coherent_of_claims_nonneg`; no
  admissibility clause reads claim levels beyond
  non-negativity.
* `witnessState`, `witness_admissible_and_values`: an explicit
  non-vacuity witness -- two household types, one operator type,
  goods and compute stocks `1`, shares and hours `1 / 2` each,
  adequacy `Cstar = 1 / 4 ≤ 1` at unit cost (the Stage 1254
  witness parameters), cash `5`, reserve `2`, escrow `3 / 2`,
  claims `3 / 2` and `5 / 2`, singleton governance menu, floors
  `1 / 2`, `1 / 2`, `1`, `1` -- admissible, every value
  non-degenerate, and strictly inside its floors on cash and
  reserve.

**NEGATIVE.**

* `admissible_not_viable_decay`: feasibility and admissibility
  are not viability. From any admissible state with positive
  compute stock and stationary shares, the
  zero-compute-investment path of Stage 1238
  `feasible_not_viable` stays feasible at every date, steps at
  every date, and decays below any stated positive floor
  eventually. Admissibility at a date therefore implies no
  viability floor along the path; the viable subset is a
  proper restriction, characterised at Stage 1323 and closed
  under successors, if at all, at Stage 1324. No feasible state
  is forced to be viable by this definition.
* `admissible_not_kernel_above_stock` and
  `witness_not_kernel_viable`: an admissible state is not
  kernel-viable at any floor above its compute stock, at any
  horizon; the witness, admissible with compute stock `1`, is
  not kernel-viable at floor `2`. The capacity floor in
  `Admissible` and the viability floor are different objects,
  and admissibility does not bridge them.
* `admissible_claims_uncapped`: the admissible domain is not
  contained in any claims cap. Over one admissible state there
  are admissible states with identical endogenous projection
  and claims above any stated cap. Any compactness argument
  for this domain must therefore truncate claims (and, by the
  same clause inspection, cash and escrow) from outside;
  compactness is not a property the economic constraints
  themselves supply, and no compactness is claimed.

**Built on.** Stage 1317 (`State`, `Coherent`, `InDomain`,
`projectDynamic`, `projectEndogenous`, `ofEndogenous`,
`coherent_of_claims_nonneg`), Stage 1254 (`DomainBounds`,
`Adequate`, `InvariantStates`), Stage 1238 (`FeasibleStates`,
`Truncation`, `GovRanges`, `feasible_not_viable`,
`kernel_inside_feasible`), Stage 1256 (`GoodStates`), Stage
1204 (`ViabilityKernel`, `SystemState`), and through them the
budget, book, constitution, access and register types those
stages already carry. Nothing is restated: every clause is the
original predicate, imported.

**Status: PARTIAL.** Supplied: the floors, the governance menu,
the parameters, and -- in `good_admissible` -- coherence of the
lift, cumulative solvency and the hours endowment, none of
which Stage 1256's good set carries on its own. Derived: the
separation of the invariant domain into economic clauses plus
exactly two caps, feasibility at every met truncation, the
kernel-viability reading and its horizon monotonicity, and the
three NEGATIVEs. Not derived: successor closure of the
admissible domain (Stage 1324, the core gap of the programme:
successor adequacy, labour consistency and regime persistence
remain unproved, exactly as Stages 1254--1256 recorded);
bounds derived from the transition rules on the canonical
state (Stage 1323); regularity of the equilibrium
correspondence on this domain (Stage 1325); existence from the
characterised domain rather than a supplied good set (Stage
1326). Draft, not yet compiled; CI is the first compiler.
Manifest, lakefile and axiom-log entries follow CI
confirmation.

**Not claimed.** That every admissible state is viable, good,
or has an admissible successor; that the domain is compact,
convex, or nonempty at general parameters and floors; that
the floors are derived from primitives; any equilibrium
existence; any number about a real economy.
-/

noncomputable section

namespace EconomicallyAdmissibleDomain

variable {I κ J P : Type*} [Fintype I] [DecidableEq I] [Fintype κ]
  [Fintype J] [DecidableEq J] [Nonempty I] [Nonempty J]

/-- Institutional floors for the admissible domain: lower bounds
on the goods stock, the compute stock, dated cash and the
reserve earmarking. Supplied parameters with economic content
-- capacity and solvency floors -- not truncation caps: there
is deliberately no upper bound field. Each field carries its
own type on its own line. -/
structure Floors where
  goodsFloor : ℝ
  capacityFloor : ℝ
  cashFloor : ℝ
  reserveFloor : ℝ

#print axioms EconomicallyAdmissibleDomain.Floors

/-- The floors read off Stage 1254's domain bounds: the lower
bounds of `DomainBounds`, with the upper bounds dropped. The
dropped bounds are exactly the caps isolated in
`inDomain_iff_admissible_and_caps`. -/
def floorsOf (b : InvariantDomainAndTruncation.DomainBounds) :
    Floors where
  goodsFloor := b.Kmin
  capacityFloor := b.Kcmin
  cashFloor := b.cashMin
  reserveFloor := b.reserveMin

#print axioms EconomicallyAdmissibleDomain.floorsOf

/-- Economic admissibility of a canonical state: Stage 1317
coherence; Stage 1254 capacity adequacy of the endogenous
projection; the four institutional floors; governance inside
the menu with Stage 1238 ranges; cumulative budget solvency at
every date; positive saving fractions; hours inside the time
endowment. No stock cap, no price box, no claims bound: those
are truncation artefacts, isolated in
`inDomain_iff_admissible_and_caps` and
`admissible_claims_uncapped`. -/
def Admissible
    (par : DynamicComputeEquilibriumState.ComputeEquilibriumParams
      I κ J)
    (menu : GovernanceFeedbackAndAmendment.GovernanceMenu I)
    (fl : Floors) (s : CanonicalEconomicState.State I P J) :
    Prop :=
  CanonicalEconomicState.Coherent s ∧
  InvariantDomainAndTruncation.Adequate (I := I) (κ := κ)
      (J := J) (P := P) par
      (CanonicalEconomicState.projectEndogenous s) ∧
  fl.goodsFloor ≤ s.K ∧
  fl.capacityFloor ≤ s.Kc ∧
  fl.cashFloor ≤ s.stocks.cash ∧
  fl.reserveFloor ≤ s.stocks.reserve ∧
  s.constitution ∈ menu.constitutions ∧
  s.access ∈ menu.accessRegimes ∧
  ComputeFeasibleStateInvariant.GovRanges (I := I)
      s.constitution s.access ∧
  (∀ t : ℕ, 0 ≤ s.budget.cash0
      + ∑ u ∈ Finset.range t, s.budget.net u) ∧
  (∀ i : I, 0 < par.κ i) ∧
  ∀ i : I, 0 ≤ s.ℓ i ∧ s.ℓ i ≤ 1

#print axioms EconomicallyAdmissibleDomain.Admissible

/-- The admissible domain as a set of canonical states, at
supplied parameters, menu and floors. -/
def AdmissibleStates
    (par : DynamicComputeEquilibriumState.ComputeEquilibriumParams
      I κ J)
    (menu : GovernanceFeedbackAndAmendment.GovernanceMenu I)
    (fl : Floors) :
    Set (CanonicalEconomicState.State I P J) :=
  {s | Admissible par menu fl s}

#print axioms EconomicallyAdmissibleDomain.AdmissibleStates

omit [DecidableEq J] [Nonempty I] [Nonempty J] in
/-- **Characterisation.** Admissibility is exactly its twelve
clauses, stated once here so later stages cite the
characterisation rather than unfolding the definition: coherence,
adequacy, four floors, menu membership, governance ranges,
cumulative solvency, positive saving fractions, hours in the
endowment. No clause is a cap. -/
theorem admissible_iff
    (par : DynamicComputeEquilibriumState.ComputeEquilibriumParams
      I κ J)
    (menu : GovernanceFeedbackAndAmendment.GovernanceMenu I)
    (fl : Floors) (s : CanonicalEconomicState.State I P J) :
    s ∈ AdmissibleStates par menu fl ↔
      CanonicalEconomicState.Coherent s ∧
      InvariantDomainAndTruncation.Adequate (I := I) (κ := κ)
          (J := J) (P := P) par
          (CanonicalEconomicState.projectEndogenous s) ∧
      fl.goodsFloor ≤ s.K ∧
      fl.capacityFloor ≤ s.Kc ∧
      fl.cashFloor ≤ s.stocks.cash ∧
      fl.reserveFloor ≤ s.stocks.reserve ∧
      s.constitution ∈ menu.constitutions ∧
      s.access ∈ menu.accessRegimes ∧
      ComputeFeasibleStateInvariant.GovRanges (I := I)
          s.constitution s.access ∧
      (∀ t : ℕ, 0 ≤ s.budget.cash0
          + ∑ u ∈ Finset.range t, s.budget.net u) ∧
      (∀ i : I, 0 < par.κ i) ∧
      ∀ i : I, 0 ≤ s.ℓ i ∧ s.ℓ i ≤ 1 :=
  Iff.rfl

#print axioms EconomicallyAdmissibleDomain.admissible_iff

omit [DecidableEq J] [Nonempty I] [Nonempty J] in
/-- **Monotonicity in the floors.** Weakening every institutional
floor enlarges the admissible domain: admissibility at higher
floors implies admissibility at lower floors, clause by clause.
The floors are the only supplied quantities the domain is
monotone in; there is no cap to tighten. -/
theorem admissible_mono_floors
    (par : DynamicComputeEquilibriumState.ComputeEquilibriumParams
      I κ J)
    (menu : GovernanceFeedbackAndAmendment.GovernanceMenu I)
    (fl fl' : Floors) (s : CanonicalEconomicState.State I P J)
    (hgoods : fl'.goodsFloor ≤ fl.goodsFloor)
    (hcap : fl'.capacityFloor ≤ fl.capacityFloor)
    (hcash : fl'.cashFloor ≤ fl.cashFloor)
    (hres : fl'.reserveFloor ≤ fl.reserveFloor)
    (hs : Admissible par menu fl s) :
    Admissible par menu fl' s := by
  obtain ⟨hcoh, hadeq, hg, hc, hca, hr, hconst, hacc, hgov,
    hsolv, hκ, hhours⟩ := hs
  exact ⟨hcoh, hadeq, le_trans hgoods hg, le_trans hcap hc,
    le_trans hcash hca, le_trans hres hr, hconst, hacc, hgov,
    hsolv, hκ, hhours⟩

#print axioms EconomicallyAdmissibleDomain.admissible_mono_floors

omit [DecidableEq J] [Nonempty I] [Nonempty J] in
/-- **Admissible implies feasible at every met truncation.** An
admissible state's dynamic projection is Stage 1238 feasible at
any truncation whose caps its stocks already meet: simplex,
receipts and non-negative stocks from coherence, solvency,
governance ranges and saving fractions from admissibility. The
truncation is a comparison object supplied from outside;
admissibility imposes no cap of its own, so the caps in the
hypothesis cannot be removed -- see
`admissible_claims_uncapped` for the claims direction of the
same point. -/
theorem admissible_implies_feasible
    (par : DynamicComputeEquilibriumState.ComputeEquilibriumParams
      I κ J)
    (menu : GovernanceFeedbackAndAmendment.GovernanceMenu I)
    (fl : Floors) (s : CanonicalEconomicState.State I P J)
    (hs : Admissible par menu fl s)
    (tr : ComputeFeasibleStateInvariant.Truncation)
    (hK : s.K ≤ tr.Kmax) (hKc : s.Kc ≤ tr.Kcmax) :
    CanonicalEconomicState.projectDynamic s ∈
      ComputeFeasibleStateInvariant.FeasibleStates (I := I)
        (κ := κ) (J := J) (P := P) par tr := by
  obtain ⟨hcoh, -, -, -, -, -, -, -, hgov, hsolv, hκ, -⟩ := hs
  obtain ⟨hsimplex, -, -, -, hreceipts, -, -, hK0, hKc0, -, -,
    -⟩ := hcoh
  exact ⟨hsimplex, hK0, hK, hKc0, hKc, hreceipts, hsolv, hgov,
    hκ⟩

#print axioms EconomicallyAdmissibleDomain.admissible_implies_feasible

omit [DecidableEq J] [Nonempty I] [Nonempty J] in
/-- **The separation: invariant domain equals admissible plus
caps.** Stage 1317 `InDomain` at Stage 1254 bounds `b`, together
with cumulative solvency and hours in the endowment (the two
economic clauses the invariant domain does not carry), is
equivalent to admissibility at `floorsOf b` plus the two cap
clauses `s.K ≤ b.Kmax` and `s.Kc ≤ b.Kcmax`. Every other clause
of `InvariantStates` is already an admissibility clause. The
caps are therefore exactly the truncation artefacts in the
Stage 1254 domain, and the admissible domain is what remains
when they are removed. -/
theorem inDomain_iff_admissible_and_caps
    (par : DynamicComputeEquilibriumState.ComputeEquilibriumParams
      I κ J)
    (menu : GovernanceFeedbackAndAmendment.GovernanceMenu I)
    (b : InvariantDomainAndTruncation.DomainBounds)
    (s : CanonicalEconomicState.State I P J) :
    (CanonicalEconomicState.InDomain (I := I) (κ := κ) (J := J)
        (P := P) par menu b s ∧
      (∀ t : ℕ, 0 ≤ s.budget.cash0
          + ∑ u ∈ Finset.range t, s.budget.net u) ∧
      ∀ i : I, 0 ≤ s.ℓ i ∧ s.ℓ i ≤ 1) ↔
    Admissible par menu (floorsOf b) s ∧
      s.K ≤ b.Kmax ∧ s.Kc ≤ b.Kcmax := by
  constructor
  · rintro ⟨⟨hinv, hcoh⟩, hsolv, hhours⟩
    obtain ⟨hKmin, hKmax, hKcmin, hKcmax, hadeq, -, hcash, hres,
      -, -, hconst, hacc, hgov, -, hκ⟩ := hinv
    exact ⟨⟨hcoh, hadeq, hKmin, hKcmin, hcash, hres, hconst,
      hacc, hgov, hsolv, hκ, hhours⟩, hKmax, hKcmax⟩
  · rintro ⟨⟨hcoh, hadeq, hKmin, hKcmin, hcash, hres, hconst,
      hacc, hgov, hsolv, hκ, hhours⟩, hKmax, hKcmax⟩
    have hcoh' := hcoh
    obtain ⟨hsimplex, -, -, -, hreceipts, -, -, -, -, hresle,
      hesc, -⟩ := hcoh'
    exact ⟨⟨⟨hKmin, hKmax, hKcmin, hKcmax, hadeq, hsimplex,
      hcash, hres, hresle, hesc, hconst, hacc, hgov, hreceipts,
      hκ⟩, hcoh⟩, hsolv, hhours⟩

#print axioms EconomicallyAdmissibleDomain.inDomain_iff_admissible_and_caps

/-- Viability of a canonical state at capacity floor `B` and
horizon `T`, read through Stage 1204's `ViabilityKernel` at the
state's own budget net flow, with the dated reserve as the
kernel reserve and the state's stocks as the kernel stocks.
This is a reading of the landed kernel on the canonical state,
not a new viability definition; feasible and admissible are
defined without it, and the NEGATIVEs below show neither
implies it. -/
def KernelViable (B : ℝ) (T : ℕ)
    (s : CanonicalEconomicState.State I P J) : Prop :=
  (⟨s.Kc, s.K, s.stocks.reserve, ()⟩ :
      ComputeSystemViability.SystemState Unit) ∈
    ComputeSystemViability.ViabilityKernel (S := Unit)
      s.budget.net B T

#print axioms EconomicallyAdmissibleDomain.KernelViable

omit [DecidableEq J] [Nonempty I] [Nonempty J] in
/-- **Kernel viability from a reserve cover.** An admissible
state at or above the viability floor whose reserve covers
every cumulative prefix deficit of its budget net flow to the
horizon is kernel-viable. Both hypotheses are genuine extra
content beyond admissibility: the cover is not implied by
cumulative solvency, which bounds the deficit by opening cash,
not by the reserve earmarking inside it. -/
theorem admissible_kernel_of_cover
    (par : DynamicComputeEquilibriumState.ComputeEquilibriumParams
      I κ J)
    (menu : GovernanceFeedbackAndAmendment.GovernanceMenu I)
    (fl : Floors) (s : CanonicalEconomicState.State I P J)
    (hs : Admissible par menu fl s) (B : ℝ) (T : ℕ)
    (hB : B ≤ s.Kc)
    (hcover : ∀ t ≤ T, 0 ≤ s.stocks.reserve
      + ∑ u ∈ Finset.range t, s.budget.net u) :
    KernelViable B T s := by
  obtain ⟨hcoh, -⟩ := hs
  obtain ⟨-, -, -, -, -, -, -, hK0, -, -, -, -⟩ := hcoh
  exact ⟨hB, hK0, hcover⟩

#print axioms EconomicallyAdmissibleDomain.admissible_kernel_of_cover

omit [DecidableEq J] [Nonempty I] [Nonempty J] in
/-- **Kernel viability shrinks in the horizon.** By Stage 1238
`kernel_inside_feasible`, cited at the admissible state's
feasible projection: kernel viability to a longer horizon
implies kernel viability to every shorter horizon, at the same
floor, by restricting the cover clause of the kernel. -/
theorem admissible_kernel_monotone
    (_par : DynamicComputeEquilibriumState.ComputeEquilibriumParams
      I κ J)
    (_menu : GovernanceFeedbackAndAmendment.GovernanceMenu I)
    (_fl : Floors) (s : CanonicalEconomicState.State I P J)
    (_hs : Admissible _par _menu _fl s)
    (_tr : ComputeFeasibleStateInvariant.Truncation)
    (_hK : s.K ≤ _tr.Kmax) (_hKc : s.Kc ≤ _tr.Kcmax)
    (B : ℝ) {T T' : ℕ} (hT : T' ≤ T)
    (hviable : KernelViable B T s) :
    KernelViable B T' s := by
  obtain ⟨hB, hK0, hcover⟩ := hviable
  exact ⟨hB, hK0, fun t ht => hcover t (le_trans ht hT)⟩

#print axioms EconomicallyAdmissibleDomain.admissible_kernel_monotone

omit [DecidableEq J] [Nonempty I] in
/-- **Good states are admissible.** Every Stage 1256 good state,
lifted to the canonical state at a register, claims vector and
date making the lift coherent, with cumulative solvency and
hours in the endowment, is admissible at the floors of the
Stage 1254 bounds. The supplied good set therefore sits inside
the admissible domain, modulo the three clauses the good set
does not carry. The converse is successor closure, Stage 1324,
and is not claimed: admissibility alone carries no derived
selection and no successor. -/
theorem good_admissible
    (par : DynamicComputeEquilibriumState.ComputeEquilibriumParams
      I κ J)
    (menu : GovernanceFeedbackAndAmendment.GovernanceMenu I)
    (b : InvariantDomainAndTruncation.DomainBounds)
    (Good : Set (ESCBookBudgetDynamics.EndogenousState I P J))
    (hGood : EndogenousFiniteHorizonExistence.GoodStates
      (I := I) (κ := κ) (J := J) (P := P) par menu b Good)
    (e : ESCBookBudgetDynamics.EndogenousState I P J)
    (he : e ∈ Good)
    (r : ComputeAssetRegister.Register J) (c : I → ℝ) (t : ℕ)
    (hcoh : CanonicalEconomicState.Coherent
      (CanonicalEconomicState.ofEndogenous e r c t))
    (hsolv : ∀ u : ℕ, 0 ≤ e.budget.cash0
      + ∑ v ∈ Finset.range u, e.budget.net v)
    (hhours : ∀ i : I, 0 ≤ e.ℓ i ∧ e.ℓ i ≤ 1) :
    Admissible par menu (floorsOf b)
      (CanonicalEconomicState.ofEndogenous e r c t) := by
  obtain ⟨hinv, -⟩ := hGood e he
  obtain ⟨hKmin, -, hKcmin, -, hadeq, -, hcash, hres, -, -,
    hconst, hacc, hgov, -, hκ⟩ := hinv
  exact ⟨hcoh, hadeq, hKmin, hKcmin, hcash, hres, hconst, hacc,
    hgov, hsolv, hκ, hhours⟩

#print axioms EconomicallyAdmissibleDomain.good_admissible

omit [DecidableEq J] [Nonempty I] [Nonempty J] in
/-- Replacing the claims vector of an admissible state by any
non-negative claims vector keeps admissibility: coherence by
Stage 1317 `coherent_of_claims_nonneg`, every other clause
unchanged because no clause reads claim levels. The mechanism
behind `admissible_claims_uncapped`. -/
theorem admissible_of_claims_nonneg
    (par : DynamicComputeEquilibriumState.ComputeEquilibriumParams
      I κ J)
    (menu : GovernanceFeedbackAndAmendment.GovernanceMenu I)
    (fl : Floors) (s : CanonicalEconomicState.State I P J)
    (hs : Admissible par menu fl s) (c : I → ℝ)
    (hc : ∀ i : I, 0 ≤ c i) :
    Admissible par menu fl
      (CanonicalEconomicState.ofEndogenous
        (CanonicalEconomicState.projectEndogenous s) s.register
        c s.date) := by
  obtain ⟨hcoh, hadeq, hg, hcap, hcash, hres, hconst, hacc,
    hgov, hsolv, hκ, hhours⟩ := hs
  exact ⟨CanonicalEconomicState.coherent_of_claims_nonneg
      (I := I) (P := P) (J := J) s hcoh c hc,
    hadeq, hg, hcap, hcash, hres, hconst, hacc, hgov, hsolv,
    hκ, hhours⟩

#print axioms EconomicallyAdmissibleDomain.admissible_of_claims_nonneg

/-- The witness parameters: the Stage 1254 domain-witness
parameters, at which adequacy is `Cstar = 1 / 4 ≤ 1`. -/
def witnessPar :
    DynamicComputeEquilibriumState.ComputeEquilibriumParams
      Bool (Fin 1) (Fin 1) :=
  ⟨⟨fun _ => 1, fun _ => 1, fun _ => 0, fun _ => 1 / 2, false,
      1, 1 / 4, 1 / 2, 1 / 2, 1 / 2, 0, 1, fun _ => 1 / 2⟩,
    1 / 2, 1 / 2, 0, 0, 1 / 4, 2, 1, 1,
    fun _ => 1 / 2, fun _ => 1, fun _ => 1, 0⟩

#print axioms EconomicallyAdmissibleDomain.witnessPar

/-- The witness menu: the singleton menu of the Stage 1254
domain witness, at the witness state's constitution and access
regime. -/
def witnessMenu :
    GovernanceFeedbackAndAmendment.GovernanceMenu Bool :=
  ⟨{⟨0, 1 / 2, 2 / 3, 1, 0, 0, 0, 0⟩}, {⟨∅, ∅, 1 / 2, 0⟩},
    id, id, fun _ => 0, fun _ => 0, fun _ => 0⟩

#print axioms EconomicallyAdmissibleDomain.witnessMenu

/-- The witness floors: goods and capacity floors `1 / 2`, cash
and reserve floors `1`, all strictly below the witness values
on cash and reserve. -/
def witnessFloors : Floors :=
  ⟨1 / 2, 1 / 2, 1, 1⟩

#print axioms EconomicallyAdmissibleDomain.witnessFloors

/-- The witness register: one operator type, installed stock
`2`, serviceable stock `1`, dispatched `1 / 2`, all flows zero,
constant in date. Valid, with aggregate serviceable stock `1`
at every date. -/
def witnessRegister : ComputeAssetRegister.Register (Fin 1) where
  installed := fun _ _ => 2
  serviceable := fun _ _ => 1
  dispatched := fun _ _ => 1 / 2
  additions := fun _ _ => 0
  retired := fun _ _ => 0
  resold := fun _ _ => 0
  wear := fun _ _ => 0
  retiredUnits := fun _ _ => 0
  resoldUnits := fun _ _ => 0

#print axioms EconomicallyAdmissibleDomain.witnessRegister

/-- The witness state: two household types, one operator type,
goods and compute stocks `1`, shares and hours `1 / 2` each,
zero budget lines with opening cash `5` and reserve `2`, the
witness constitution and access regime, empty book, dated
stocks cash `5`, reserve `2`, receivables `1`, escrow `3 / 2`,
serviceable slice `1`, empty history and dispute record, the
witness register, claims `3 / 2` and `5 / 2`, date `2`. -/
def witnessState : CanonicalEconomicState.State Bool Unit (Fin 1) :=
  ⟨⟨⟨1, 1, fun _ => 1 / 2, fun _ => 1 / 2,
      ⟨fun _ => 0, fun _ => 0, fun _ => 0, fun _ => 0,
        fun _ => 0, fun _ => 0, fun _ => 0, fun _ => 0,
        fun _ => 0, fun _ => 0, 5, 2⟩,
      ⟨0, 1 / 2, 2 / 3, 1, 0, 0, 0, 0⟩,
      ⟨∅, ∅, 1 / 2, 0⟩,
      ⟨(), (), 0, 0, fun _ => [], fun _ => DisputeFinality.init⟩⟩,
    ⟨5, 2, 1, 3 / 2, fun _ => 1, [], DisputeFinality.init⟩⟩,
    witnessRegister, fun b : Bool => if b then 3 / 2 else 5 / 2,
    2⟩

#print axioms EconomicallyAdmissibleDomain.witnessState

/-- The witness register is valid: non-negativity, dispatched
below serviceable below installed, and both dated stock
identities at zero flows. -/
theorem witnessRegister_valid : witnessRegister.Valid := by
  refine ⟨fun j t => ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩,
    fun j t => ⟨?_, ?_⟩, fun j t => ⟨?_, ?_⟩, fun j t => ?_,
    fun j t => ?_⟩ <;> norm_num [witnessRegister]

#print axioms EconomicallyAdmissibleDomain.witnessRegister_valid

/-- The witness state is coherent, clause by clause. -/
theorem witness_coherent :
    CanonicalEconomicState.Coherent witnessState := by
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

#print axioms EconomicallyAdmissibleDomain.witness_coherent

/-- **Non-vacuity witness.** The witness state is admissible at
the witness parameters, menu and floors, with non-degenerate
values: stocks `1` and `1` against floors `1 / 2`, adequacy
`Cstar = 1 / 4 ≤ 1` at unit cost, cash `5` and reserve `2`
strictly above floors `1`, escrow `3 / 2`, shares and hours
`1 / 2`, distinct positive claims `3 / 2` and `5 / 2`. The
admissible domain is inhabited away from its floors. -/
theorem witness_admissible_and_values :
    Admissible witnessPar witnessMenu witnessFloors witnessState ∧
      witnessState.K = 1 ∧ witnessState.Kc = 1 ∧
      witnessState.stocks.cash = 5 ∧
      witnessState.stocks.reserve = 2 ∧
      witnessState.stocks.escrow = 3 / 2 ∧
      witnessState.claims true = 3 / 2 ∧
      witnessState.claims false = 5 / 2 ∧
      witnessState.date = 2 := by
  refine ⟨⟨witness_coherent, ?_, by norm_num [witnessState,
      witnessFloors], by norm_num [witnessState, witnessFloors],
      by norm_num [witnessState, witnessFloors],
      by norm_num [witnessState, witnessFloors],
      Finset.mem_singleton_self _, Finset.mem_singleton_self _,
      ⟨by norm_num [witnessState], by norm_num [witnessState],
        by norm_num [witnessState], by norm_num [witnessState],
        by norm_num [witnessState], by norm_num [witnessState],
        by norm_num [witnessState], by norm_num [witnessState],
        by norm_num [witnessState], by norm_num [witnessState]⟩,
      ?_, fun _ => by norm_num [witnessPar],
      fun _ => ⟨by norm_num [witnessState],
        by norm_num [witnessState]⟩⟩,
    by norm_num [witnessState], by norm_num [witnessState],
    by norm_num [witnessState], by norm_num [witnessState],
    by norm_num [witnessState], by norm_num [witnessState],
    by norm_num [witnessState], by norm_num [witnessState]⟩
  · show FirmOptimalComputeDemand.Cstar 1 (1 / 4) (1 / 2) 1
        (∑ _b : Bool, (1 : ℝ) * (1 / 2))
        (JointComputeFactorChoice.unitCost (fun _ => 1)
          (fun _ => 1)) ≤ 1
    rw [Fintype.sum_bool]
    norm_num [FirmOptimalComputeDemand.Cstar,
      FirmOptimalComputeDemand.base,
      JointComputeFactorChoice.unitCost]
  · intro t
    have hnet : ∀ u : ℕ, witnessState.budget.net u = 0 :=
      fun u => by
        norm_num [witnessState,
          ComputeFirmBudgetPath.Budget.net]
    show (0 : ℝ) ≤ 5
      + ∑ u ∈ Finset.range t, witnessState.budget.net u
    rw [Finset.sum_eq_zero (fun u _ => hnet u)]
    norm_num

#print axioms EconomicallyAdmissibleDomain.witness_admissible_and_values

omit [DecidableEq J] [Nonempty I] [Nonempty J] in
/-- **NEGATIVE: admissible is not viable.** From any admissible
state with positive compute stock and stationary shares, there
is a path of Stage 1238 feasible states, stepping at every
date, whose compute stock decays below any stated positive
floor eventually: Stage 1238 `feasible_not_viable` at the
admissible state's feasible projection, cited. Admissibility
at a date implies no viability floor along the path, and no
feasible state is forced to be viable by this definition. The
viable subset is a proper restriction; its bounds are Stage
1323 and its successor closure Stage 1324. -/
theorem admissible_not_viable_decay [DecidableEq J]
    (par : DynamicComputeEquilibriumState.ComputeEquilibriumParams
      I κ J)
    (V : DynamicComputeEquilibriumState.ParamsValid par)
    (menu : GovernanceFeedbackAndAmendment.GovernanceMenu I)
    (fl : Floors) (s : CanonicalEconomicState.State I P J)
    (hs : Admissible par menu fl s)
    (tr : ComputeFeasibleStateInvariant.Truncation)
    (hK : s.K ≤ tr.Kmax) (hKc : s.Kc ≤ tr.Kcmax)
    (hx : ConstrainedShares.saveStep par.κ s.x = s.x)
    (hKc0 : 0 < s.Kc) :
    ∃ σ : ℕ → DynamicComputeEquilibriumState.DynamicState I P,
      σ 0 = CanonicalEconomicState.projectDynamic s ∧
      (∀ t : ℕ, σ t ∈
        ComputeFeasibleStateInvariant.FeasibleStates (I := I)
          (κ := κ) (J := J) (P := P) par tr) ∧
      (∀ t : ℕ, DynamicComputeEquilibriumState.Step par (σ t)
          (σ (t + 1))) ∧
      ∀ B : ℝ, 0 < B → ∃ T : ℕ, (σ T).Kc < B := by
  obtain ⟨σ, hσ0, hσfeas, hσstep, hdecay, -⟩ :=
    ComputeFeasibleStateInvariant.feasible_not_viable (I := I)
      (κ := κ) (J := J) (P := P) par V tr
      (CanonicalEconomicState.projectDynamic s)
      (admissible_implies_feasible par menu fl s hs tr hK hKc)
      hx hKc0
  exact ⟨σ, hσ0, hσfeas, hσstep, hdecay⟩

#print axioms EconomicallyAdmissibleDomain.admissible_not_viable_decay

omit [DecidableEq J] [Nonempty I] [Nonempty J] in
/-- **NEGATIVE: admissible is not kernel-viable above its
stock.** An admissible state is not kernel-viable at any floor
above its compute stock, at any horizon: the admissibility
capacity floor and the viability floor are different objects,
and admissibility does not bridge them. -/
theorem admissible_not_kernel_above_stock
    (par : DynamicComputeEquilibriumState.ComputeEquilibriumParams
      I κ J)
    (menu : GovernanceFeedbackAndAmendment.GovernanceMenu I)
    (fl : Floors) (s : CanonicalEconomicState.State I P J)
    (_hs : Admissible par menu fl s) (B : ℝ) (T : ℕ)
    (hB : s.Kc < B) :
    ¬ KernelViable B T s := by
  intro hviable
  obtain ⟨hle, -, -⟩ := hviable
  linarith

#print axioms EconomicallyAdmissibleDomain.admissible_not_kernel_above_stock

/-- **NEGATIVE: the witness is admissible and not viable at
floor `2`.** The witness state, admissible with compute stock
`1`, is not kernel-viable at floor `2` at any horizon. Feasible
and admissible do not imply viable, at a concrete state with
every hypothesis discharged. -/
theorem witness_not_kernel_viable (T : ℕ) :
    Admissible witnessPar witnessMenu witnessFloors witnessState ∧
      ¬ KernelViable 2 T witnessState :=
  ⟨witness_admissible_and_values.1,
    admissible_not_kernel_above_stock witnessPar witnessMenu
      witnessFloors witnessState
      witness_admissible_and_values.1 2 T (by
        norm_num [witnessState])⟩

#print axioms EconomicallyAdmissibleDomain.witness_not_kernel_viable

omit [DecidableEq J] [Nonempty J] in
/-- **NEGATIVE: the admissible domain has no claims cap.** Over
any admissible state, and above any stated cap, there is an
admissible state with identical endogenous projection whose
claims at a fixed household type exceed the cap. Compactness
of this domain is therefore not supplied by the economic
constraints: any compact subdomain truncates claims from
outside, which is a truncation artefact of exactly the kind
this stage separates out. No compactness is claimed. -/
theorem admissible_claims_uncapped
    (par : DynamicComputeEquilibriumState.ComputeEquilibriumParams
      I κ J)
    (menu : GovernanceFeedbackAndAmendment.GovernanceMenu I)
    (fl : Floors) (s : CanonicalEconomicState.State I P J)
    (hs : Admissible par menu fl s) (cap : ℝ) :
    ∃ s' : CanonicalEconomicState.State I P J,
      Admissible par menu fl s' ∧
      CanonicalEconomicState.projectEndogenous s' =
        CanonicalEconomicState.projectEndogenous s ∧
      ∃ i : I, cap < s'.claims i := by
  obtain ⟨i0⟩ := ‹Nonempty I›
  refine ⟨CanonicalEconomicState.ofEndogenous
      (CanonicalEconomicState.projectEndogenous s) s.register
      (fun _ : I => |cap| + 1) s.date,
    admissible_of_claims_nonneg par menu fl s hs _
      (fun _ : I => by positivity),
    rfl, i0, ?_⟩
  show cap < |cap| + 1
  linarith [le_abs_self cap]

#print axioms EconomicallyAdmissibleDomain.admissible_claims_uncapped

end EconomicallyAdmissibleDomain

end
