/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import FiniteToInfinite
import InfiniteCapstone
import StochasticCRRAInfinite

/-!
# Uniform finite-horizon bounds (Stage 1327)

Milestone 3, target 1327. Stage 1271 proved that the canonical
finite-horizon family of the deterministic derived economy is
coherent under a named selection rule and converges, at each
fixed date, to an infinite equilibrium whose finite restrictions
agree with it on the named projection. Stage 1280 proved the
stochastic analogue, where uniformity in date is a supplied
hypothesis spent on the excess bound and on diagonal extraction.
The gap named for this stage is the deterministic counterpart:
bounds for the canonical family that are uniform in horizon and
date, with consistent finite restrictions, and an exact account
of which bounds are derived and which must still be supplied.

**Route.** Uniformity here is not a compactness gift; it is read
off the two packages every canonical date already inhabits. The
Stage 1254 invariant domain bounds goods and compute capital
between the domain floors and ceilings, puts ownership shares
on the simplex, floors cash and reserve with reserve inside
cash, and keeps escrow non-negative. The Stage 1255 derived
regime bounds the allocation by depreciated ceiling capital and
residual compute investment by outflow at the compute ceiling,
and keeps distribution, retained cash and issuance
non-negative. The price is the constant unit-cost pin. None of
these constants mentions the horizon, so one constant
`uniformConstant par b`, built from the domain bounds and unit
cost alone, bounds capital, shares and price at every date of
every finite member and of the infinite limit. What the domain
does not give is a ceiling: cash, reserve, escrow, retained
cash and labour carry floors or positivity only. Ceilings for
those components are supplied data (`SuppliedCaps`), never
derived below, and `floor_not_ceiling_negative` records why no
derivation from the domain clauses alone is possible. That
split is the reason the label stays PARTIAL: a uniform bound
for the whole state, cash included, is not proved, because the
base contains no cash ceiling to derive it from.

**Results.**

* `state_uniform_bounds`: every domain state satisfies the
  capital, share, cash-floor, reserve and escrow bounds, with
  constants from `b` alone. Derived from Stage 1254 domain
  membership; nothing supplied beyond membership.
* `selection_uniform_bounds`: every derived-regime selection
  satisfies the allocation and compute-investment ceilings and
  the non-negativity legs. Derived from the Stage 1255 regime.
* `uniform_bounds_of_coherent_family`: a finite family and an
  infinite equilibrium whose projections agree up to each
  horizon (supplied, as Stage 1271 constructs them) carry the
  same bounds at every horizon and date, agree with each other
  on the projection at every common date, and are bounded by
  the single constant `uniformConstant par b`. Consistency of
  restrictions and uniformity are conclusions; coherence of
  the family itself is the supplied input, exactly as in
  Stage 1271.
* `canonical_uniform_bounds` (headline): from a closed good
  set, a selection rule and an initial good state, the
  canonical family and its infinite limit exist with all of
  the above, price identically unit cost, and initial state
  fixed. Supplied: parameters and validity, menu, domain
  bounds with positive floors, closed good set, selection
  rule, initial good state. Derived: the family, the limit,
  restriction consistency, and every bound.
* `truncated_diagonal_limit`: the horizon-truncated goods
  capital family is uniformly bounded, so Stage 1280 diagonal
  extraction applies to the deterministic economy; every
  diagonal subsequence limit at a fixed date is the infinite
  equilibrium's capital at that date, identified, not merely
  some subsequential limit. Truncation is named: beyond its
  horizon a finite member is filled with the domain floor,
  and the identification is what makes the filling harmless
  at fixed dates.
* `supplied_caps_extend`: supplied ceilings for cash, escrow,
  retained cash and labour extend the derived bounds, with
  the reserve ceiling derived from reserve inside cash.
  The ceilings themselves are hypotheses, scored as supplied.
* `per_horizon_bounds_not_uniform` (NEGATIVE): a family
  bounded at each horizon separately, by a constant growing
  with the horizon, need have no uniform bound. Per-horizon
  existence estimates therefore do not yield this stage's
  conclusion; uniformity must come from horizon-free
  constants, as it does above.
* `floor_not_ceiling_negative` (NEGATIVE): a floor clause
  alone implies no ceiling, so the cash, reserve and escrow
  ceilings cannot be derived from the Stage 1254 clauses that
  floor them. Stage 1271 `zero_filling_not_uniform` is
  retained by citation in `boundaries_negative`: pointwise
  convergence is not uniform convergence, and nothing here
  strengthens it.
* `uniform_bounds_witness`: non-vacuity at the Stage 1256
  stationary witness economy, every headline hypothesis
  proved there, bounds and diagonal identification evaluated
  at unit stocks. The supplied ceilings are evaluated only
  in abstract form (`abstract_supplied_cap_witness`): the
  witness economy's cash path is not exposed by Stage 1256,
  so no numerical cash ceiling is asserted for it.

**Built on.** Stage 1271 (coherent canonical family, infinite
limit, projection, restriction agreement, zero-filling
NEGATIVE), Stage 1256 (finite existence, good set, witness),
Stage 1255 (derived regime), Stage 1254 (invariant domain and
its bounds), Stage 1280 (diagonal extraction under a uniform
bound), Stage 1276 (retained Milestone 5 boundaries, cited as
a regression). Stages 1322--1326 are not imported; the domain
is Stage 1254's, and deriving it from economic constraints
remains their gap, not closed here.

**Status: PARTIAL.** Uniform bounds are derived for capital,
shares, price, allocation and compute investment; ceilings
for cash, escrow, retained cash and labour are supplied, not
derived; the good set is named and closed by hypothesis
(whole-domain closure is Stage 1324); coherence is quantified
over a named selection rule (Stage 1271). Draft, not yet
compiled; CI is the first compiler.

**Not claimed.** A uniform bound on the whole state including
cash from domain membership alone; uniform-in-date convergence
of the finite family to the limit; coherence of arbitrary
finite equilibria or across selection rules; bounds for the
excluded projection components (budget, book, history,
receivables, dispute record) or for serviceable quantities;
price formation beyond the unit-cost pin; welfare optimality;
any number about a real economy.
-/

noncomputable section

namespace UniformFiniteHorizonBounds

open scoped BigOperators
open DynamicComputeEquilibriumState
open EndogenousDateConsistency
open EndogenousFiniteHorizonExistence

variable {I κ J P : Type*} [Fintype I] [DecidableEq I] [Fintype κ]
  [Fintype J] [DecidableEq J] [Nonempty I] [Nonempty J]

/-- The single uniform constant of this stage: built from the
Stage 1254 domain floors and ceilings and the unit-cost price
pin alone. It mentions neither horizon nor date, which is the
whole content of uniformity below. -/
def uniformConstant (par : ComputeEquilibriumParams I κ J)
    (b : InvariantDomainAndTruncation.DomainBounds) : ℝ :=
  |b.Kmin| + |b.Kmax| + |b.Kcmin| + |b.Kcmax|
    + |JointComputeFactorChoice.unitCost par.q par.a| + 1

#print axioms UniformFiniteHorizonBounds.uniformConstant

/-- Supplied ceilings for the components the invariant domain
and derived regime floor but do not cap: cash, escrow, retained
cash and labour. These are data a caller must provide; no
theorem below derives them, and the reserve ceiling is the one
ceiling derived from them, through reserve inside cash. Each
field carries its own type on its own line. -/
structure SuppliedCaps where
  cashCap : ℝ
  escrowCap : ℝ
  retainedCap : ℝ
  labourCap : ℝ
  cashCap_nonneg : 0 ≤ cashCap
  escrowCap_nonneg : 0 ≤ escrowCap
  retainedCap_nonneg : 0 ≤ retainedCap
  labourCap_nonneg : 0 ≤ labourCap

#print axioms UniformFiniteHorizonBounds.SuppliedCaps

omit [Fintype J] [DecidableEq J] [Nonempty I] [Nonempty J] in
/-- **Domain bounds, uniform by construction.** Every state in
the Stage 1254 invariant domain satisfies capital bounds from
`b`, share bounds from the simplex, cash and reserve floors
with reserve inside cash, and non-negative escrow. The
constants depend on `b` only: no horizon, no date, no path.
Derived from domain membership alone. -/
theorem state_uniform_bounds
    (par : ComputeEquilibriumParams I κ J)
    (menu : GovernanceFeedbackAndAmendment.GovernanceMenu I)
    (b : InvariantDomainAndTruncation.DomainBounds)
    (s : ESCBookBudgetDynamics.EndogenousState I P J)
    (hs : s ∈ InvariantDomainAndTruncation.InvariantStates
      par menu b) :
    b.Kmin ≤ s.K ∧ s.K ≤ b.Kmax ∧
    b.Kcmin ≤ s.Kc ∧ s.Kc ≤ b.Kcmax ∧
    (∀ i : I, 0 ≤ s.x i ∧ s.x i ≤ 1) ∧
    b.cashMin ≤ s.stocks.cash ∧
    b.reserveMin ≤ s.stocks.reserve ∧
    s.stocks.reserve ≤ s.stocks.cash ∧
    0 ≤ s.stocks.escrow := by
  obtain ⟨hKmin, hKmax, hKcmin, hKcmax, -, hsimplex, hcash,
    hreserve, hreserve_le, hescrow, -, -, -, -, -⟩ := hs
  refine ⟨hKmin, hKmax, hKcmin, hKcmax, fun (i : I) => ⟨hsimplex.1 i,
    ?_⟩, hcash, hreserve, hreserve_le, hescrow⟩
  have hle : s.x i ≤ ∑ j : I, s.x j :=
    Finset.single_le_sum (f := s.x)
      (fun (j : I) (_ : j ∈ Finset.univ) => hsimplex.1 j)
      (Finset.mem_univ i)
  rw [hsimplex.2] at hle
  exact hle

#print axioms UniformFiniteHorizonBounds.state_uniform_bounds

omit [DecidableEq I] [DecidableEq J] [Nonempty I] in
/-- **Regime bounds, uniform by construction.** Every
Stage 1255 derived-regime selection has positive labour,
non-negative distribution, retained cash and issuance, an
allocation at most depreciated ceiling capital, and residual
compute investment at most outflow at the compute ceiling.
Derived from the regime; ceilings for labour and retained
cash are not among them and remain supplied. -/
theorem selection_uniform_bounds
    (par : ComputeEquilibriumParams I κ J)
    (b : InvariantDomainAndTruncation.DomainBounds)
    (s : ESCBookBudgetDynamics.EndogenousState I P J)
    (sel : DerivedSelection J)
    (hr : DerivedRegime par b s sel) :
    0 < sel.L ∧ 0 ≤ sel.D ∧
    sel.alloc ≤ par.δ * b.Kmax ∧
    0 ≤ sel.retained ∧
    FundingPortfolioAndGoodsClosure.invCOf par.ph
        (FundingPortfolioAndGoodsClosure.fundsOf
          (savingsAt par s sel) sel.retained) sel.alloc
      ≤ DynamicComputeEquilibriumState.outflowRate par
        * b.Kcmax ∧
    0 ≤ sel.γi := by
  exact ⟨hr.hLpos, hr.hD, hr.hallocLe, hr.hret, hr.hinvCLe,
    hr.hγi⟩

#print axioms UniformFiniteHorizonBounds.selection_uniform_bounds

omit [DecidableEq J] [Nonempty I] in
/-- **Uniform bounds for a coherent family, with consistent
restrictions.** Supplied: a finite family, an infinite
equilibrium, and projection agreement of each finite member
with the limit up to its horizon, in the form Stage 1271
constructs. Derived: the same domain and regime bounds at
every horizon and date before it and at every date of the
limit, projection agreement between any two finite members at
every common date, price identically unit cost, and the
single-constant bounds `|K|`, `|Kc|`, shares and price all at
most `uniformConstant par b`, independent of horizon and
date. -/
theorem uniform_bounds_of_coherent_family
    (par : ComputeEquilibriumParams I κ J)
    (menu : GovernanceFeedbackAndAmendment.GovernanceMenu I)
    (b : InvariantDomainAndTruncation.DomainBounds)
    (eq : ∀ T : ℕ, EndogenousEquilibrium (P := P) par menu b T)
    (inf : FiniteToInfinite.InfiniteEndogenousEquilibrium (P := P)
      par menu b)
    (hagree : ∀ (T t : ℕ), t ≤ T →
      FiniteToInfinite.projState ((eq T).state t)
        = FiniteToInfinite.projState (inf.state t)) :
    (∀ (T t : ℕ), t ≤ T →
      b.Kmin ≤ ((eq T).state t).K ∧
      ((eq T).state t).K ≤ b.Kmax ∧
      b.Kcmin ≤ ((eq T).state t).Kc ∧
      ((eq T).state t).Kc ≤ b.Kcmax ∧
      (∀ i : I, 0 ≤ ((eq T).state t).x i ∧
        ((eq T).state t).x i ≤ 1) ∧
      |((eq T).state t).K| ≤ uniformConstant par b ∧
      |((eq T).state t).Kc| ≤ uniformConstant par b ∧
      ((eq T).price t
        = JointComputeFactorChoice.unitCost par.q par.a ∨
        t = T)) ∧
    (∀ t : ℕ,
      b.Kmin ≤ (inf.state t).K ∧ (inf.state t).K ≤ b.Kmax ∧
      b.Kcmin ≤ (inf.state t).Kc ∧
      (inf.state t).Kc ≤ b.Kcmax ∧
      (∀ i : I, 0 ≤ (inf.state t).x i ∧
        (inf.state t).x i ≤ 1) ∧
      |(inf.state t).K| ≤ uniformConstant par b ∧
      |(inf.state t).Kc| ≤ uniformConstant par b ∧
      inf.price t
        = JointComputeFactorChoice.unitCost par.q par.a) ∧
    ∀ (T T' t : ℕ), t ≤ min T T' →
      FiniteToInfinite.projState ((eq T).state t)
        = FiniteToInfinite.projState ((eq T').state t) := by
  have hKB : ∀ (y : ℝ), b.Kmin ≤ y → y ≤ b.Kmax →
      |y| ≤ uniformConstant par b := by
    intro y hlo hhi
    unfold uniformConstant
    have habs : |y| ≤ |b.Kmin| + |b.Kmax| := by
      rw [abs_le]
      constructor <;> linarith [neg_abs_le b.Kmin,
        le_abs_self b.Kmax, abs_nonneg b.Kmin,
        abs_nonneg b.Kmax]
    have hnonneg : (0 : ℝ) ≤ |b.Kcmin| + |b.Kcmax|
        + |JointComputeFactorChoice.unitCost par.q par.a| + 1 := by
      positivity
    linarith [habs, hnonneg]
  have hKcB : ∀ (y : ℝ), b.Kcmin ≤ y → y ≤ b.Kcmax →
      |y| ≤ uniformConstant par b := by
    intro y hlo hhi
    unfold uniformConstant
    have habs : |y| ≤ |b.Kcmin| + |b.Kcmax| := by
      rw [abs_le]
      constructor <;> linarith [neg_abs_le b.Kcmin,
        le_abs_self b.Kcmax, abs_nonneg b.Kcmin,
        abs_nonneg b.Kcmax]
    have hnonneg : (0 : ℝ) ≤ |b.Kmin| + |b.Kmax|
        + |JointComputeFactorChoice.unitCost par.q par.a| + 1 := by
      positivity
    linarith [habs, hnonneg]
  refine ⟨fun (T t : ℕ) (ht : t ≤ T) => ?_, fun (t : ℕ) => ?_,
    fun (T T' t : ℕ) (ht : t ≤ min T T') => ?_⟩
  · have hdom := (eq T).inDomain t ht
    obtain ⟨h1, h2, h3, h4, h5, -, -, -, -⟩ :=
      state_uniform_bounds (I := I) (κ := κ) (J := J) (P := P)
        par menu b ((eq T).state t) hdom
    refine ⟨h1, h2, h3, h4, h5, hKB _ h1 h2, hKcB _ h3 h4, ?_⟩
    rcases lt_or_eq_of_le ht with hlt | heq
    · exact Or.inl ((eq T).price_eq t hlt)
    · exact Or.inr heq
  · have hdom := inf.inDomain t
    obtain ⟨h1, h2, h3, h4, h5, -, -, -, -⟩ :=
      state_uniform_bounds (I := I) (κ := κ) (J := J) (P := P)
        par menu b (inf.state t) hdom
    exact ⟨h1, h2, h3, h4, h5, hKB _ h1 h2, hKcB _ h3 h4,
      inf.price_eq t⟩
  · have htT : t ≤ T := le_trans ht (min_le_left T T')
    have htT' : t ≤ T' := le_trans ht (min_le_right T T')
    rw [hagree T t htT, hagree T' t htT']

#print axioms UniformFiniteHorizonBounds.uniform_bounds_of_coherent_family

omit [DecidableEq J] [Nonempty I] in
/-- **Headline: canonical uniform bounds with consistent
finite restrictions.** Supplied: parameters and validity,
menu, domain bounds with positive floors, a closed good set,
a named selection rule on it, and an initial good state.
Derived: the canonical finite family and infinite limit of
Stage 1271, projection agreement of restrictions, agreement
between finite members at common dates, and bounds uniform
in horizon and date with the single constant
`uniformConstant par b`. The selection rule is supplied, not
derived from the economy; coherence across rules is false in
general (Stage 1271 `selection_dependence`). -/
theorem canonical_uniform_bounds
    (par : ComputeEquilibriumParams I κ J) (V : ParamsValid par)
    (menu : GovernanceFeedbackAndAmendment.GovernanceMenu I)
    (b : InvariantDomainAndTruncation.DomainBounds)
    (Good : Set (ESCBookBudgetDynamics.EndogenousState I P J))
    (hGood : GoodStates par menu b Good)
    (rule : FiniteToInfinite.SelectionRule par b Good)
    (s0 : ESCBookBudgetDynamics.EndogenousState I P J)
    (hs0 : s0 ∈ Good) (hbK : 0 < b.Kmin) (hbKc : 0 ≤ b.Kcmin) :
    ∃ (eq : ∀ T : ℕ, EndogenousEquilibrium (P := P) par menu b T)
      (inf : FiniteToInfinite.InfiniteEndogenousEquilibrium (P := P)
        par menu b),
      inf.state 0 = s0 ∧
      (∀ (T t : ℕ), t ≤ T →
        FiniteToInfinite.projState ((eq T).state t)
          = FiniteToInfinite.projState (inf.state t)) ∧
      (∀ (T T' t : ℕ), t ≤ min T T' →
        FiniteToInfinite.projState ((eq T).state t)
          = FiniteToInfinite.projState ((eq T').state t)) ∧
      (∀ (T t : ℕ), t ≤ T →
        |((eq T).state t).K| ≤ uniformConstant par b ∧
        |((eq T).state t).Kc| ≤ uniformConstant par b ∧
        ∀ i : I, 0 ≤ ((eq T).state t).x i ∧
          ((eq T).state t).x i ≤ 1) ∧
      ∀ t : ℕ,
        |(inf.state t).K| ≤ uniformConstant par b ∧
        |(inf.state t).Kc| ≤ uniformConstant par b ∧
        inf.price t
          = JointComputeFactorChoice.unitCost par.q par.a := by
  obtain ⟨eq, inf, hinf0, hagree, -⟩ :=
    FiniteToInfinite.finite_to_infinite_limit (I := I) (κ := κ)
      (J := J) (P := P) par V menu b Good hGood rule s0 hs0 hbK
      hbKc
  obtain ⟨hfin, hinf, hcons⟩ :=
    uniform_bounds_of_coherent_family (I := I) (κ := κ) (J := J)
      (P := P) par menu b eq inf hagree
  refine ⟨eq, inf, hinf0, hagree, hcons,
    fun (T t : ℕ) (ht : t ≤ T) => ?_, fun (t : ℕ) => ?_⟩
  · obtain ⟨-, -, -, -, hshares, hK, hKc, -⟩ := hfin T t ht
    exact ⟨hK, hKc, hshares⟩
  · obtain ⟨-, -, -, -, -, hK, hKc, hprice⟩ := hinf t
    exact ⟨hK, hKc, hprice⟩

#print axioms UniformFiniteHorizonBounds.canonical_uniform_bounds

omit [DecidableEq J] [Nonempty I] in
/-- **Diagonal extraction for the deterministic family, with
the limit identified.** The horizon-truncated goods-capital
family — capital up to the horizon, domain floor beyond it —
is bounded by `uniformConstant par b` at every horizon and
date, so Stage 1280 diagonal extraction yields a subsequence
converging at every date. Supplied: the coherent family and
its projection agreement, as Stage 1271 constructs them.
Derived: the subsequence, and identification of its limit at
each fixed date with the infinite equilibrium's capital
there, since truncation and restriction disagreement both
vanish once the horizon passes the date. -/
theorem truncated_diagonal_limit
    (par : ComputeEquilibriumParams I κ J)
    (menu : GovernanceFeedbackAndAmendment.GovernanceMenu I)
    (b : InvariantDomainAndTruncation.DomainBounds)
    (eq : ∀ T : ℕ, EndogenousEquilibrium (P := P) par menu b T)
    (inf : FiniteToInfinite.InfiniteEndogenousEquilibrium (P := P)
      par menu b)
    (hagree : ∀ (T t : ℕ), t ≤ T →
      FiniteToInfinite.projState ((eq T).state t)
        = FiniteToInfinite.projState (inf.state t)) :
    ∃ (φ : ℕ → ℕ) (L : ℕ → ℝ), StrictMono φ ∧
      ∀ t : ℕ,
        Filter.Tendsto
          (fun n : ℕ =>
            if t ≤ φ n then ((eq (φ n)).state t).K else b.Kmin)
          Filter.atTop (nhds (L t)) ∧
        L t = (inf.state t).K := by
  obtain ⟨hfin, -, -⟩ :=
    uniform_bounds_of_coherent_family (I := I) (κ := κ) (J := J)
      (P := P) par menu b eq inf hagree
  have hbound : ∀ (T t : ℕ),
      |(if t ≤ T then ((eq T).state t).K else b.Kmin)|
        ≤ uniformConstant par b := by
    intro T t
    by_cases ht : t ≤ T
    · rw [ite_eq_left ht]
      exact (hfin T t ht).2.2.2.2.2.1
    · rw [ite_eq_right ht]
      unfold uniformConstant
      have hnonneg : (0 : ℝ) ≤ |b.Kmax| + |b.Kcmin| + |b.Kcmax|
          + |JointComputeFactorChoice.unitCost par.q par.a|
          + 1 := by positivity
      linarith [hnonneg]
  obtain ⟨φ, L, hφ, hlim⟩ :=
    StochasticCRRAInfinite.diagonal_subsequence
      (a := fun (T t : ℕ) =>
        if t ≤ T then ((eq T).state t).K else b.Kmin)
      (B := uniformConstant par b) hbound
  refine ⟨φ, L, hφ, fun (t : ℕ) => ⟨hlim t, ?_⟩⟩
  have hev : ∀ᶠ n : ℕ in Filter.atTop,
      (if t ≤ φ n then ((eq (φ n)).state t).K else b.Kmin)
        = (inf.state t).K := by
    have htop : Filter.Tendsto φ Filter.atTop Filter.atTop :=
      hφ.tendsto_atTop
    rw [Filter.tendsto_atTop] at htop
    filter_upwards [htop t] with n hn
    rw [ite_eq_left hn]
    have hproj := hagree (φ n) t hn
    have hK := congrArg FiniteToInfinite.StateProjection.K hproj
    simpa [FiniteToInfinite.projState] using hK
  have hlim' : Filter.Tendsto
      (fun n : ℕ =>
        if t ≤ φ n then ((eq (φ n)).state t).K else b.Kmin)
      Filter.atTop (nhds ((inf.state t).K)) :=
    Filter.Tendsto.congr' (Filter.EventuallyEq.symm hev)
      tendsto_const_nhds
  exact (tendsto_nhds_unique hlim' (hlim t)).symm

#print axioms UniformFiniteHorizonBounds.truncated_diagonal_limit

omit [DecidableEq J] [Nonempty I] in
/-- **Supplied ceilings extend the derived bounds.** Given
supplied ceilings for cash, escrow, retained cash and labour
along a finite family, every date before the horizon carries
those ceilings, and the reserve ceiling is derived: reserve
sits inside cash, so the cash ceiling caps reserve too. The
ceilings are hypotheses of this theorem, not conclusions of
any earlier one; that is the supplied/derived boundary of
this stage stated in theorem form. -/
theorem supplied_caps_extend
    (par : ComputeEquilibriumParams I κ J)
    (menu : GovernanceFeedbackAndAmendment.GovernanceMenu I)
    (b : InvariantDomainAndTruncation.DomainBounds)
    (eq : ∀ T : ℕ, EndogenousEquilibrium (P := P) par menu b T)
    (caps : SuppliedCaps)
    (hcash : ∀ (T t : ℕ), t ≤ T →
      ((eq T).state t).stocks.cash ≤ caps.cashCap)
    (hescrow : ∀ (T t : ℕ), t ≤ T →
      ((eq T).state t).stocks.escrow ≤ caps.escrowCap)
    (hretained : ∀ (T t : ℕ), t ≤ T →
      ((eq T).sel t).retained ≤ caps.retainedCap)
    (hlabour : ∀ (T t : ℕ), t ≤ T →
      ((eq T).sel t).L ≤ caps.labourCap) :
    ∀ (T t : ℕ), t ≤ T →
      ((eq T).state t).stocks.cash ≤ caps.cashCap ∧
      ((eq T).state t).stocks.reserve ≤ caps.cashCap ∧
      ((eq T).state t).stocks.escrow ≤ caps.escrowCap ∧
      ((eq T).sel t).retained ≤ caps.retainedCap ∧
      ((eq T).sel t).L ≤ caps.labourCap := by
  intro T t ht
  obtain ⟨-, -, -, -, -, -, -, hreserve_le, -⟩ :=
    state_uniform_bounds (I := I) (κ := κ) (J := J) (P := P)
      par menu b ((eq T).state t) ((eq T).inDomain t ht)
  exact ⟨hcash T t ht,
    le_trans hreserve_le (hcash T t ht),
    hescrow T t ht, hretained T t ht, hlabour T t ht⟩

#print axioms UniformFiniteHorizonBounds.supplied_caps_extend

/-- **NEGATIVE: per-horizon bounds are not uniform bounds.**
The constant-in-date family `a T t = T` is bounded at each
horizon separately and by no single constant across horizons.
Finite-horizon estimates whose constants grow with the
horizon therefore cannot be promoted to uniform bounds; the
uniformity in `canonical_uniform_bounds` comes from
horizon-free domain constants, and this exhibit is why that
source matters. -/
theorem per_horizon_bounds_not_uniform :
    (∀ T : ℕ, ∃ B : ℝ, ∀ _t : ℕ, |(T : ℝ)| ≤ B) ∧
    ¬ ∃ B : ℝ, ∀ T : ℕ, |(T : ℝ)| ≤ B := by
  constructor
  · intro T
    exact ⟨(T : ℝ), fun (_ : ℕ) => by
      rw [abs_of_nonneg (Nat.cast_nonneg T)]⟩
  · rintro ⟨B, hB⟩
    obtain ⟨T, hT⟩ := exists_nat_gt B
    have hle := hB T
    rw [abs_of_nonneg (Nat.cast_nonneg T)] at hle
    linarith [hT, hle]

#print axioms UniformFiniteHorizonBounds.per_horizon_bounds_not_uniform

/-- **NEGATIVE: a floor is not a ceiling.** No constant caps
every quantity above a given floor. The Stage 1254 domain
floors cash, reserve and escrow and caps none of them, so
uniform ceilings for those components cannot be derived from
the domain clauses; they enter this stage only as supplied
data (`SuppliedCaps`). Any future derivation must come from
dynamics the base does not yet join to the domain, for
instance a budget-to-stock linkage of the kind Stage 1276
names as open. -/
theorem floor_not_ceiling_negative :
    ∀ floor : ℝ, ¬ ∃ B : ℝ, ∀ c : ℝ, floor ≤ c → c ≤ B := by
  intro floor h
  obtain ⟨B, hB⟩ := h
  have hle := hB (max floor B + 1) (by
    have h1 : floor ≤ max floor B := le_max_left floor B
    linarith [h1])
  have h2 : B ≤ max floor B := le_max_right floor B
  linarith [hle, h2]

#print axioms UniformFiniteHorizonBounds.floor_not_ceiling_negative

/-- **NEGATIVE boundaries retained.** Pointwise convergence
is not uniform convergence (Stage 1271 zero-filling);
per-horizon bounds are not uniform bounds; floors are not
ceilings. The three failure modes a uniform-bounds claim
must avoid, bundled. -/
theorem boundaries_negative :
    ((∀ t : ℕ, Filter.Tendsto
        (fun T : ℕ => if t ≤ T then (1 : ℝ) else 0)
        Filter.atTop (nhds 1)) ∧
      ∀ T : ℕ, |(if T + 1 ≤ T then (1 : ℝ) else 0) - 1| = 1) ∧
    (¬ ∃ B : ℝ, ∀ T : ℕ, |(T : ℝ)| ≤ B) ∧
    ∀ floor : ℝ, ¬ ∃ B : ℝ, ∀ c : ℝ, floor ≤ c → c ≤ B := by
  exact ⟨FiniteToInfinite.zero_filling_not_uniform,
    per_horizon_bounds_not_uniform.2,
    floor_not_ceiling_negative⟩

#print axioms UniformFiniteHorizonBounds.boundaries_negative

/-- **Supplied-cap witness, abstract form.** A constant
family satisfies a supplied uniform cap and diagonal
extraction applies to it. This evaluates the supplied side
of the stage at explicit numbers; it is not a cash ceiling
for the canonical economy, whose cash path Stage 1256 does
not expose. -/
theorem abstract_supplied_cap_witness :
    (∀ (_n _t : ℕ), |(1 : ℝ)| ≤ 1) ∧
    ∃ (φ : ℕ → ℕ) (L : ℕ → ℝ), StrictMono φ ∧
      ∀ t : ℕ, Filter.Tendsto (fun _n : ℕ => (1 : ℝ))
        Filter.atTop (nhds (L t)) := by
  refine ⟨fun (_ _ : ℕ) => by norm_num, ?_⟩
  obtain ⟨φ, L, hφ, hlim⟩ :=
    StochasticCRRAInfinite.diagonal_subsequence
      (a := fun (_ _ : ℕ) => (1 : ℝ)) (B := 1)
      (fun (_ _ : ℕ) => by norm_num)
  exact ⟨φ, L, hφ, hlim⟩

#print axioms UniformFiniteHorizonBounds.abstract_supplied_cap_witness

/-- **Non-vacuity witness.** The Stage 1256 stationary
economy — one type, one input, one operator, unit stocks,
labour `1 / 4`, compute quantity `1`, output `4` — satisfies
every hypothesis of `canonical_uniform_bounds`: validity,
closed good set, initial good state, positive floors, and a
selection rule from Stage 1271. The headline therefore
applies there: a coherent family and infinite limit exist,
restrictions agree, capital is bounded by the single uniform
constant at every horizon and date, and the diagonal limit
at date zero is the initial unit stock. -/
theorem uniform_bounds_witness :
    ∃ (par : ComputeEquilibriumParams (Fin 1) (Fin 1) (Fin 1))
      (_V : ParamsValid par)
      (menu : GovernanceFeedbackAndAmendment.GovernanceMenu
        (Fin 1))
      (b : InvariantDomainAndTruncation.DomainBounds)
      (Good : Set (ESCBookBudgetDynamics.EndogenousState (Fin 1)
        Unit (Fin 1)))
      (s0 : ESCBookBudgetDynamics.EndogenousState (Fin 1) Unit
        (Fin 1)),
      GoodStates par menu b Good ∧ s0 ∈ Good ∧
      0 < b.Kmin ∧ 0 ≤ b.Kcmin ∧
      s0.K = 1 ∧ s0.Kc = 1 ∧
      (∃ (eq : ∀ T : ℕ, EndogenousEquilibrium (P := Unit)
          par menu b T)
        (inf : FiniteToInfinite.InfiniteEndogenousEquilibrium
          (P := Unit) par menu b),
        inf.state 0 = s0 ∧
        (∀ (T t : ℕ), t ≤ T →
          FiniteToInfinite.projState ((eq T).state t)
            = FiniteToInfinite.projState (inf.state t)) ∧
        (∀ (T t : ℕ), t ≤ T →
          |((eq T).state t).K| ≤ uniformConstant par b) ∧
        ∀ t : ℕ,
          |(inf.state t).K| ≤ uniformConstant par b ∧
          inf.price t
            = JointComputeFactorChoice.unitCost par.q par.a) := by
  obtain ⟨par, V, menu, b, Good, s0, sel, hGood, hs0, hbK, hbKc,
    -, -, -, -, -, -, -, hK, hKc⟩ :=
    EndogenousFiniteHorizonExistence.equilibrium_witness
  obtain ⟨rule, -⟩ :=
    FiniteToInfinite.selection_rule_exists (I := Fin 1)
      (κ := Fin 1) (J := Fin 1) (P := Unit) par menu b Good hGood
  obtain ⟨eq, inf, hinf0, hagree, -, hfin, hinf⟩ :=
    canonical_uniform_bounds (I := Fin 1) (κ := Fin 1)
      (J := Fin 1) (P := Unit) par V menu b Good hGood rule s0
      hs0 hbK hbKc
  refine ⟨par, V, menu, b, Good, s0, hGood, hs0, hbK, hbKc,
    hK, hKc, ⟨eq, inf, hinf0, hagree, ?_, ?_⟩⟩
  · intro T t ht
    exact (hfin T t ht).1
  · intro t
    exact ⟨(hinf t).1, (hinf t).2.2⟩

#print axioms UniformFiniteHorizonBounds.uniform_bounds_witness

/-- Regression by citation: Stage 1276 retained Milestone 5
boundaries, in force unchanged; uniform bounds here do not
repair pointwise-not-uniform, bubble, or concentration
legs. -/
theorem regression1276Boundaries :
    ((∀ t : ℕ, Filter.Tendsto
        (fun T : ℕ => if t ≤ T then (1 : ℝ) else 0)
        Filter.atTop (nhds 1)) ∧
      ∀ T : ℕ, |(if T + 1 ≤ T then (1 : ℝ) else 0) - 1| = 1) ∧
    (FiatNoBubble.Prices (fun t => (1 / 2 : ℝ) ^ t)
        (fun t => 1 * (1 / 2 : ℝ)⁻¹ ^ t) (fun _ => 0) ∧
      ¬ FiatNoBubble.TVC (fun t => (1 / 2 : ℝ) ^ t)
        (fun t => 1 * (1 / 2 : ℝ)⁻¹ ^ t)) ∧
    ¬ Filter.Tendsto
        (fun t => ComputeCapacityCycles.cycleK (1 / 2)
          (2 - 1 / 2) 1 2 t) Filter.atTop (nhds 1) ∧
    (∃ T : ℕ, ¬ ComputeProjectViabilityPath.Viable
        ViabilityForever.witnessBudgetShocked (fun _ => 4)
        (fun _ => 1) (fun _ => 1 / 4) (fun _ => 0) (fun _ => 0)
        (fun _ => True) 4 (2 + T)) ∧
    Filter.Tendsto (fun t =>
        UnequalPatienceComputeGE.sharePath (1 / 4) 1
          (OwnershipShareMap.weightsOf
            (OwnershipShareMap.witnessParamsOf 1))
          (![1 / 2, 1 / 2] : Fin 2 → ℝ) t 1) Filter.atTop (nhds 1) ∧
    (∃ (bud : Unit → ComputeFirmBudgetPath.Budget)
      (cons : ℕ → ℝ),
      (∀ T, ComputeSystemViability.SystemViable bud
          (fun _ => 0) (fun _ => 0) (fun _ => 0) (fun _ => 0)
          (fun _ => 0) (fun _ => True) 0 0 T) ∧
      ∀ t, cons t < 1) ∧
    (1 / 2 : ℝ) < ![3 / 5, 1 / 5, 1 / 5] 0 ∧
      CaptureConcentration.herf ![3 / 5, 1 / 5, 1 / 5]
        = 11 / 25 ∧
      ∀ i, ¬ VotingPower.Decisive
        (DynamicOwnershipVoteCaps.cappedWeights (2 / 5)
          ![3 / 5, 1 / 5, 1 / 5]) (1 / 2) {i} :=
  InfiniteCapstone.boundaries_m5

#print axioms UniformFiniteHorizonBounds.regression1276Boundaries

end UniformFiniteHorizonBounds

end
