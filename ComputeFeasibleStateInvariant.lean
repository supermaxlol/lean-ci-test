/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import DynamicComputeEquilibriumState
import ManySaverInvariant
import UnequalPatienceComputeGE
import RepeatedComputeIssuanceVoting
import StochasticComputeCapitalPolicy
import ComputeFirmBudgetPath
import ComputeSystemViability
import GEOverlap
import ComputeTransitionStability
import ComputeProjectViabilityPath
import GoodsComputeResourceConstraint
import StationaryPartialDepreciationComputeGE
import VotedOwnership
import ConstrainedShares

/-!
# Feasible state invariant (Stage 1238)

Stage 1237 fixed the joined economy's state and transition relation.
This stage carves the feasible set out of that state, proves it
invariant under `Step` at stated selection bounds, and proves the
topological facts Stage 1244 will consume — nonempty, compact,
convex — for the **truncated** stock/share/price projection, with
the truncation stated and its boundary regime named. Feasibility is
not viability (Stage 1246) and not attractivity: the Stage 1185
two-cycle lives inside the feasible set.

The truncation is supplied, and who supplies it is a modelling
power: caps `Kmax`, `Kcmax` on the two stocks and a price box
`[pmin, pmax]` with `0 < pmin`, since explicit demands blow up at
price zero (Stages 1169/1172) and no stage extends a demand map to
`p = 0` by silent convention. Invariance of the caps needs the
investment bounds stated — goods investment at most `δ * Kmax`,
compute investment at most `outflowRate par * Kcmax` — and they are
named hypotheses of `feasible_invariant`, not silently absorbed.
Whether the truncation binds at a solution is Stage 1244's
non-binding argument, not claimed here.

**Results.**

* `shareSet_eq_priceSimplex`: the share simplex as a set is Stage
  242's `priceSimplex` — one simplex object for the wave, stated
  once here; the `Simplex` predicate and the set form do not
  circulate as two objects.
* `feasible_nonempty_compact_convex`: under `ParamsValid` and
  truncation bounds, the stock/share/price projection
  `Icc 0 Kmax ×ˢ Icc 0 Kcmax ×ˢ shareSet I ×ˢ PriceBox tr` is
  nonempty, compact and convex, and every feasible state's
  projection at every boxed price lies in it. The Stage 1186 worked
  example (`K = 8`, `Kc = 4`) is a feasible state at the explicit
  truncation `⟨8, 4, 1 / 2, 2⟩` with `Step s s`, not an abstract
  appeal. Budget, book and constitution components are **not**
  claimed convex or compact: the theorem states exactly which
  projection carries the topology, and Stage 1244's fixed point
  lives on that projection.
* `feasible_invariant`: a feasible state steps to a feasible state
  at stated selection bounds, leg by leg — shares by the many-saver
  `step_simplex` at either the supplied rule or the retaken vote
  (the two are not conflated; both lie in `[0, 1]`), stocks in
  their caps at the named investment bounds, budget receipts still
  the book's settled receipts and cumulative solvency preserved
  because the budget and book path objects persist, governance
  ranges at the successor as a named hypothesis (an amendment
  target is arbitrary, so ranges are not automatic). The path
  forms are carried alongside: Stage 1181 `share_dynamics`, Stage
  1227 `vote_path_simplex`, and Stage 1190
  `band_invariant_compute` for the compute stock in its band.
* `feasible_projection_regressions`: a stationary tuple's aggregates
  are positive with simplex shares and unit labour aggregation
  (Stage 1184 form, with the Stage 1175 closed-form aggregates);
  a one-date feasible split is Stage 1171 `ResourceFeasible`, with
  existence of a split exactly net-output non-negativity; a
  zero-compute feasible state sits in Stage 1024's `Valid` region.
* `kernel_inside_feasible`: Stage 1204's `ViabilityKernel`
  intersected with feasibility is characterised — a feasible state
  at or above the floor maps into the kernel at its own budget net
  flow, the kernel shrinks in the horizon (Stage 1204
  `kernel_monotone`), and neither inclusion reverses: feasibility
  alone implies no floor, and the kernel alone implies no cap, no
  simplex and no coherence. Kernel clauses are strictly stronger
  where they apply and silent where feasibility speaks.
* `feasible_not_viable` (NEGATIVE): a feasible invariant path with
  zero compute investment decays below any stated floor eventually,
  so invariance does not imply viability; and Stage 1156
  `finite_reserve_negative_upkeep` is carried in quantified form —
  permanently positive net upkeep defeats every finite reserve at
  some horizon, however large the opening cash.
* `invariant_not_attracting` (NEGATIVE): the Stage 1185 boundary
  two-cycle at `γ = 2 - δc` lies in the truncated projection at
  every date, satisfies its dated stock-flow recursion at every
  date, and does not converge. The feasible set contains
  non-stationary paths, which Stage 1245 must count and Stage 1244
  must not exclude by construction.

**Built on.** Stage 1237 (state, `Step`, `ParamsValid`), many-saver simplex
invariance, Stage 1181 (share dynamics), Stage 1227
(retaken vote), Stage 1190 (invariant band), Stage 1149 (dated
budget solvency), Stage 1204 (viability kernel), Stage 242
(`priceSimplex` topology), Stage 1185 (clearing is not stability),
Stage 1156 (finite reserve, negative upkeep), Stage 1171 (resource
feasibility), Stages 1175/1184 (stationary aggregates), Stage 1186
(worked example numbers).

**Status: PARTIAL.** The truncation and the selection bounds are
supplied; compactness and convexity are proved for the truncated
projection only, and the non-binding argument at a solution is
Stage 1244's. Governance ranges at a successor are a named
hypothesis, since amendment targets are supplied. Stage 1195's
band-tightness mean form is not restated; the pathwise band is
Stage 1190's.

**Not claimed.** Existence, uniqueness, identification or viability
of equilibrium (Stages 1244–1246); that the truncation is
non-binding; attractivity of the feasible set; convexity or
compactness of budget, book or constitution components; metering
truth; any number about a real economy.
-/

namespace ComputeFeasibleStateInvariant

open Finset DynamicComputeEquilibriumState

variable {I κ J P : Type*} [Fintype I] [DecidableEq I] [Fintype κ]
  [Fintype J] [DecidableEq J]

/-- The supplied truncation: caps on the goods and compute stocks
and the price box for the Stage 1239/1240 correspondence domains.
The price floor is positive wherever used, since explicit demands
blow up at price zero. -/
structure Truncation where
  Kmax : ℝ
  Kcmax : ℝ
  pmin : ℝ
  pmax : ℝ

/-- The share simplex as a set: the set form of the `Simplex` predicate, for the topological arguments. -/
def shareSet (I : Type*) [Fintype I] : Set (I → ℝ) :=
  {x | VotedOwnership.Simplex x}

omit [DecidableEq I] in
/-- **One simplex object.** The share set is Stage 242's price
simplex: non-negative weights summing to one. Stated once here and
reused through the wave. -/
theorem shareSet_eq_priceSimplex :
    shareSet I = GEOverlap.priceSimplex I :=
  rfl

/-- The truncated price domain: a compact interval bounded away
from zero wherever the floor hypothesis is carried. -/
def PriceBox (tr : Truncation) : Set ℝ :=
  Set.Icc tr.pmin tr.pmax

/-- Governance ranges: the constitution's ballot low rule in
`[0, 1]`, ordinary and amendment quotas in `(0, 1]`, non-negative
vote cap and audit budget, and the access quota in `(0, 1]`. An
amendment target is arbitrary, so these ranges at a successor are a
hypothesis, not a consequence of the transition. -/
def GovRanges
    (c : ComputeConstitutionalAmendments.Constitution)
    (r : ComputeParticipationAccessGovernance.AccessRegime I) :
    Prop :=
  0 ≤ c.lo ∧ c.lo ≤ 1 ∧
  0 < c.quota ∧ c.quota ≤ 1 ∧
  0 < c.amendQuota ∧ c.amendQuota ≤ 1 ∧
  0 ≤ c.voteCap ∧ 0 ≤ c.auditBudget ∧
  0 < r.quota ∧ r.quota ≤ 1

/-- The feasible states at supplied parameters and truncation:
shares on the simplex, both stocks in their caps, budget receipts
exactly the book's settled receipts (the register-free part of
Stage 1237 coherence; the register itself is a dated object, not
state), cumulative budget solvency at every date in Stage 1149's
cumulative form, governance ranges, and positive saving weights so
the share step is defined. Every clause is either invariant-proved
in `feasible_invariant` or a truncation whose boundary Stage 1244
names. -/
def FeasibleStates (par : ComputeEquilibriumParams I κ J)
    (tr : Truncation) : Set (DynamicState I P) :=
  {s | VotedOwnership.Simplex s.x ∧
    0 ≤ s.K ∧ s.K ≤ tr.Kmax ∧
    0 ≤ s.Kc ∧ s.Kc ≤ tr.Kcmax ∧
    s.budget.receipts = RecognisedReceipts.receipts s.book ∧
    (∀ t, 0 ≤ s.budget.cash0
      + ∑ u ∈ Finset.range t, s.budget.net u) ∧
    GovRanges s.constitution s.access ∧
    ∀ i, 0 < par.κ i}

omit [DecidableEq I] [Fintype κ] [Fintype J] [DecidableEq J] in
/-- **Topology of the truncated projection.** Under `ParamsValid`
and truncation bounds, the stock/share/price projection is
nonempty, compact and convex; every feasible state's projection at
every boxed price lies in it; and the Stage 1186 worked example is
a feasible state at the explicit truncation `⟨8, 4, 1 / 2, 2⟩`
stepping to itself. Budget, book and constitution components carry
no topology claim. -/
theorem feasible_nonempty_compact_convex [Nonempty I]
    (par : ComputeEquilibriumParams I κ J) (V : ParamsValid par)
    (tr : Truncation) (hKmax : 0 ≤ tr.Kmax) (hKcmax : 0 ≤ tr.Kcmax)
    (_hpmin : 0 < tr.pmin) (hp : tr.pmin ≤ tr.pmax) :
    (Set.Icc 0 tr.Kmax ×ˢ Set.Icc 0 tr.Kcmax ×ˢ shareSet I
        ×ˢ PriceBox tr).Nonempty ∧
    IsCompact (Set.Icc 0 tr.Kmax ×ˢ Set.Icc 0 tr.Kcmax
      ×ˢ shareSet I ×ˢ PriceBox tr) ∧
    Convex ℝ (Set.Icc 0 tr.Kmax ×ˢ Set.Icc 0 tr.Kcmax
      ×ˢ shareSet I ×ˢ PriceBox tr) ∧
    (∀ s ∈ FeasibleStates (P := P) par tr, ∀ p ∈ PriceBox tr,
      (s.K, s.Kc, s.x, p) ∈ Set.Icc 0 tr.Kmax ×ˢ Set.Icc 0 tr.Kcmax
        ×ˢ shareSet I ×ˢ PriceBox tr) ∧
    (∃ (par' : ComputeEquilibriumParams Bool (Fin 1) (Fin 1))
        (s : DynamicState Bool Unit),
      s ∈ FeasibleStates par' ⟨8, 4, 1 / 2, 2⟩ ∧ Step par' s s ∧
        s.K = 8 ∧ s.Kc = 4) ∧
    0 < outflowRate par ∧ outflowRate par < 1 := by
  have hshareC : IsCompact (shareSet I) := by
    rw [shareSet_eq_priceSimplex]
    exact GEOverlap.priceSimplex_compact
  have hshareV : Convex ℝ (shareSet I) := by
    rw [shareSet_eq_priceSimplex]
    exact GEOverlap.priceSimplex_convex
  obtain ⟨x, hx⟩ := GEOverlap.priceSimplex_nonempty (S := I)
  refine ⟨⟨(0, 0, x, tr.pmin), ⟨⟨le_refl 0, hKmax⟩, ⟨le_refl 0, hKcmax⟩,
      hx, ⟨le_refl tr.pmin, hp⟩⟩⟩,
    isCompact_Icc.prod (isCompact_Icc.prod (hshareC.prod
      (isCompact_Icc : IsCompact (Set.Icc tr.pmin tr.pmax)))),
    (convex_Icc 0 tr.Kmax).prod ((convex_Icc 0 tr.Kcmax).prod
      (hshareV.prod (convex_Icc tr.pmin tr.pmax))),
    fun s hs p hpbox =>
      ⟨⟨hs.2.1, hs.2.2.1⟩, ⟨hs.2.2.2.1, hs.2.2.2.2.1⟩, hs.1, hpbox⟩,
    ?_, V.hδc_pos, V.hδc_lt⟩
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
      ⟨⟨fun _ => by norm_num, by norm_num [Fintype.sum_bool]⟩,
        by norm_num, by norm_num, by norm_num, by norm_num, ?_, ?_,
        ⟨by norm_num, by norm_num, by norm_num, by norm_num,
          by norm_num, by norm_num, by norm_num, by norm_num,
          by norm_num, by norm_num⟩,
        fun _ => by norm_num⟩,
      ?_, rfl, rfl⟩
  · funext t
    simp [RecognisedReceipts.receipts, RecognisedReceipts.settledDone,
      RecognisedReceipts.settledOutage, EscPrimitives.triggered,
      RightsObligations.total]
  · intro t
    simp [ComputeFirmBudgetPath.Budget.net]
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

omit [DecidableEq I] [Fintype κ] [Fintype J] [DecidableEq J] in
/-- **Invariance.** A feasible state steps to a feasible state at
stated selection bounds: non-negative issuance rate, goods
investment in `[0, δ * Kmax]`, compute investment in
`[0, outflowRate par * Kcmax]`, and governance ranges at the
successor. Shares stay on the simplex at either rule in the
`Step` disjunction. The path forms — Stage 1181 share dynamics,
Stage 1227 retaken vote, Stage 1190 invariant band — are carried
alongside in quantified form. -/
theorem feasible_invariant [Nonempty I]
    (par : ComputeEquilibriumParams I κ J) (V : ParamsValid par)
    (tr : Truncation) (s s' : DynamicState I P)
    (hs : s ∈ FeasibleStates par tr) (sel : Selection)
    (hstep : StepWith par sel s s')
    (hγi : 0 ≤ sel.γi) (hinvG0 : 0 ≤ sel.invG)
    (hinvG : sel.invG ≤ par.δ * tr.Kmax)
    (hinvC0 : 0 ≤ sel.invC)
    (hinvC : sel.invC ≤ outflowRate par * tr.Kcmax)
    (hgov : GovRanges s'.constitution s'.access) :
    s' ∈ FeasibleStates par tr ∧
    (∀ [Nonempty I] (γ lam : ℝ) (β x0 : I → ℝ), 0 ≤ γ → 0 ≤ lam →
      lam ≤ 1 → (∀ i, 0 < β i) → VotedOwnership.Simplex x0 →
      ∀ t, VotedOwnership.Simplex
        (UnequalPatienceComputeGE.sharePath γ lam β x0 t)) ∧
    (∀ [Nonempty I] (v : RepeatedComputeIssuanceVoting.RepeatedVote I)
        (i0 : I), 0 ≤ v.γ → 0 ≤ v.lo → v.lo ≤ 1 →
        (∀ t i, 0 ≤ v.saveW t i) → (∀ t, 0 < v.saveW t i0) →
        VotedOwnership.Simplex v.x0 → 0 < v.x0 i0 → ∀ t,
        VotedOwnership.Simplex
          (RepeatedComputeIssuanceVoting.votePath v t)) ∧
    (∀ {S : Type*} [Fintype S]
        (tech : ComputeTechnologyMarkovShocks.TechShock S)
        (π : StochasticComputeCapitalPolicy.Policy S) (h : ℕ → S)
        (Kc0 Ilo Ihi δlo δhi : ℝ), 0 < δlo → δlo ≤ δhi → δhi < 1 →
        (∀ s, δlo ≤ ComputeTechnologyMarkovShocks.δcS tech s ∧
          ComputeTechnologyMarkovShocks.δcS tech s ≤ δhi) →
        0 ≤ Ilo → Ilo ≤ Ihi →
        (∀ s Kc, Ilo ≤ π s Kc ∧ π s Kc ≤ Ihi) →
        Ilo / δhi ≤ Kc0 → Kc0 ≤ Ihi / δlo → ∀ t,
        Ilo / δhi
          ≤ StochasticComputeCapitalPolicy.pathKc tech π h Kc0 t ∧
        StochasticComputeCapitalPolicy.pathKc tech π h Kc0 t
          ≤ Ihi / δlo) := by
  obtain ⟨hsx, hsK0, hsKmax, hsKc0, hsKcmax, hsrec, hssolv, -, hsκ⟩ := hs
  obtain ⟨-, hK, hKc, hx, hlam, hbud, hbook, -, -⟩ := hstep
  have hlam0 : 0 ≤ sel.lamUsed := by
    rcases hlam with h | h
    · rw [h]; exact V.toValid.hl0
    · rw [h]
      unfold VotedOwnership.votedRule
      split_ifs
      · exact V.hlo0
      · norm_num
  have hlam1 : sel.lamUsed ≤ 1 := by
    rcases hlam with h | h
    · rw [h]; exact V.toValid.hl1
    · rw [h]
      unfold VotedOwnership.votedRule
      split_ifs
      · exact V.hlo1
      · norm_num
  have hδ0 : 0 ≤ par.δ := V.toValid.hδ.le
  have hδ1 : par.δ ≤ 1 := V.toValid.hδ1.le
  have hr0 : 0 ≤ outflowRate par := V.hδc_pos.le
  have hr1 : outflowRate par ≤ 1 := V.hδc_lt.le
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, hgov, hsκ⟩,
    fun γ lam β x0 hγ hl0 hl1 hβ hx0 =>
      (UnequalPatienceComputeGE.share_dynamics (γ := γ) (lam := lam)
        (β := β) (x0 := x0) hγ hl0 hl1 hβ hx0).1,
    fun v i0 hγ hlo0 hlo1 hκ hsave hx0 hi0 t =>
      (RepeatedComputeIssuanceVoting.vote_path_simplex v i0 hγ hlo0
        hlo1 hκ hsave hx0 hi0 t).1,
    fun tech π h Kc0 Ilo Ihi δlo δhi hδlo hδle hδhi hδ hIlo hIhi hI
        hK0lo hK0hi t =>
      ⟨(StochasticComputeCapitalPolicy.band_invariant_compute tech π h
          Kc0 Ilo Ihi δlo δhi hδlo hδle hδhi hδ hIlo hIhi hI
          ⟨hK0lo, hK0hi⟩ t).1,
        (StochasticComputeCapitalPolicy.band_invariant_compute tech π h
          Kc0 Ilo Ihi δlo δhi hδlo hδle hδhi hδ hIlo hIhi hI
          ⟨hK0lo, hK0hi⟩ t).2.1⟩⟩
  · rw [hx]
    exact ManySaverInvariant.step_simplex sel.γi sel.lamUsed par.κ s.x
      hγi hlam0 hlam1 hsκ hsx
  · rw [hK]
    exact add_nonneg (mul_nonneg (by linarith) hsK0) hinvG0
  · rw [hK]
    have h1 : (1 - par.δ) * s.K ≤ (1 - par.δ) * tr.Kmax :=
      mul_le_mul_of_nonneg_left hsKmax (by linarith)
    have h2 : (1 - par.δ) * tr.Kmax + par.δ * tr.Kmax = tr.Kmax := by
      ring
    linarith
  · rw [hKc]
    exact add_nonneg (mul_nonneg (by linarith) hsKc0) hinvC0
  · rw [hKc]
    have h1 : (1 - outflowRate par) * s.Kc
        ≤ (1 - outflowRate par) * tr.Kcmax :=
      mul_le_mul_of_nonneg_left hsKcmax (by linarith)
    have h2 : (1 - outflowRate par) * tr.Kcmax
        + outflowRate par * tr.Kcmax = tr.Kcmax := by ring
    linarith
  · rw [hbud, hbook]; exact hsrec
  · rw [hbud]; exact hssolv

omit [DecidableEq I] [Fintype J] [DecidableEq J] in
/-- **Regressions.** Stationary aggregates are positive with simplex
shares and unit labour aggregation, in both the Stage 1184 tuple
form and the Stage 1175 closed form; a one-date feasible split is
Stage 1171 `ResourceFeasible`, existing exactly when net output is
non-negative; a zero-compute feasible state sits in Stage 1024's
`Valid` region with its goods stock in the cap. -/
theorem feasible_projection_regressions
    (par : ComputeEquilibriumParams I κ J) (V : ParamsValid par)
    (tr : Truncation) (s : DynamicState I P)
    (hs : s ∈ FeasibleStates par tr) :
    (∀ (β p : ℝ) (x ℓ : I → ℝ)
        (eq : StationaryPartialDepreciationComputeGE.Wave4Eq
          par.A par.α par.γ par.uc β par.δ (outflowRate par) par.lam
          par.ph p par.σ par.θ par.μ par.φ par.βi x ℓ par.m par.q
          par.a),
      0 < eq.K ∧ 0 < eq.Kc ∧ VotedOwnership.Simplex x ∧
        ∑ i, par.μ i * ℓ i = 1) ∧
    (∀ β : ℝ, 0 < β → β < 1 →
      0 < StationaryPartialDepreciationComputeGE.Kstar
          par.A par.α par.γ par.uc β par.δ ∧
      par.uc * StationaryPartialDepreciationComputeGE.Cstar
          par.A par.α par.γ par.uc β par.δ
        = par.γ * StationaryPartialDepreciationComputeGE.Ystar
          par.A par.α par.γ par.uc β par.δ ∧
      StationaryPartialDepreciationComputeGE.Kstar
          par.A par.α par.γ par.uc β par.δ
        = StationaryPartialDepreciationComputeGE.kappa par.α β par.δ
          * StationaryPartialDepreciationComputeGE.Ystar
            par.A par.α par.γ par.uc β par.δ) ∧
    (∀ L C cons invG : ℝ, 0 ≤ cons → 0 ≤ invG →
      cons + invG
          + GoodsComputeResourceConstraint.resourceCostOf par.q par.a C
        = ComputeAugmentedProduction.Y par.A par.α par.γ s.K L C →
      GoodsComputeResourceConstraint.ResourceFeasible
        par.A par.α par.γ s.K L C par.q par.a cons invG) ∧
    (∀ L C : ℝ,
      (∃ cons invG, GoodsComputeResourceConstraint.ResourceFeasible
          par.A par.α par.γ s.K L C par.q par.a cons invG) ↔
        0 ≤ GoodsComputeResourceConstraint.netOutput
          par.A par.α par.γ s.K L C par.q par.a) ∧
    (s.Kc = 0 → par.toProductiveOwnershipEconomy.Valid ∧
      0 ≤ s.K ∧ s.K ≤ tr.Kmax ∧ VotedOwnership.Simplex s.x) := by
  refine ⟨fun β p x ℓ eq =>
      ⟨eq.K_pos, eq.Kc_pos, eq.simplex, eq.labour_agg⟩,
    fun β hβ hβ1 => ?_,
    fun L C cons invG hcons hinvG hexh => ⟨hcons, hinvG, hexh⟩,
    fun L C => GoodsComputeResourceConstraint.feasible_iff_net_nonneg
      par.A par.α par.γ s.K L C par.q par.a,
    fun _ => ⟨V.toValid, hs.2.1, hs.2.2.1, hs.1⟩⟩
  obtain ⟨-, hK, -, hbill, hKeq, -⟩ :=
    StationaryPartialDepreciationComputeGE.stationary_aggregates
      par.A par.α par.γ par.uc β par.δ V.toValid.hA V.toValid.hα
      V.hγ V.hγ1 V.hαγ hβ hβ1 V.toValid.hδ V.toValid.hδ1 V.huc
  exact ⟨hK, hbill, hKeq⟩

omit [DecidableEq I] [Fintype κ] [Fintype J] [DecidableEq J] in
/-- **Kernel inside feasibility, characterised.** A feasible state
at or above the floor maps into Stage 1204's viability kernel at
its own budget net flow with opening cash as the reserve; the
kernel shrinks in the horizon; and neither inclusion reverses —
feasibility alone implies no positive floor, and the kernel alone
implies no cap. -/
theorem kernel_inside_feasible
    (par : ComputeEquilibriumParams I κ J) (tr : Truncation)
    (s : DynamicState I P) (hs : s ∈ FeasibleStates par tr) :
    (∀ (B : ℝ) (T : ℕ), B ≤ s.Kc →
      (⟨s.Kc, s.K, s.budget.cash0, PUnit.unit⟩ :
        ComputeSystemViability.SystemState PUnit)
        ∈ ComputeSystemViability.ViabilityKernel (S := PUnit)
          s.budget.net B T) ∧
    (∀ (f : ℕ → ℝ) (B : ℝ) {T T' : ℕ}, T' ≤ T →
      ComputeSystemViability.ViabilityKernel (S := PUnit) f B T
        ⊆ ComputeSystemViability.ViabilityKernel (S := PUnit) f B T') ∧
    (∃ s' ∈ FeasibleStates (P := P) par tr, ∀ (B : ℝ), 0 < B → ∀ T : ℕ,
      (⟨s'.Kc, s'.K, s'.budget.cash0, PUnit.unit⟩ :
        ComputeSystemViability.SystemState PUnit)
        ∉ ComputeSystemViability.ViabilityKernel (S := PUnit)
          s'.budget.net B T) ∧
    (∃ x : ComputeSystemViability.SystemState PUnit,
      x ∈ ComputeSystemViability.ViabilityKernel (S := PUnit)
          (fun _ : ℕ => (0 : ℝ)) 0 0 ∧ tr.Kcmax < x.Kc) := by
  obtain ⟨hsx, hsK0, hsKmax, hsKc0, hsKcmax, hsrec, hssolv, hsgov,
    hsκ⟩ := hs
  refine ⟨fun B T hB => ⟨hB, hsK0, fun t _ => hssolv t⟩,
    fun f B {T T'} hT =>
      (ComputeSystemViability.kernel_monotone (S := PUnit) f B hT).1,
    ⟨{s with Kc := 0}, ⟨hsx, hsK0, hsKmax, le_refl 0,
        le_trans hsKc0 hsKcmax, hsrec, hssolv, hsgov, hsκ⟩,
      fun B hB T hmem => by
        have h1 : B ≤ 0 := hmem.1
        linarith⟩,
    ⟨⟨max 0 (tr.Kcmax + 1), 0, 0, PUnit.unit⟩,
      ⟨le_max_left 0 (tr.Kcmax + 1), le_refl 0,
        fun t _ => by simp⟩,
      lt_of_lt_of_le (by linarith : tr.Kcmax < tr.Kcmax + 1)
        (le_max_right 0 (tr.Kcmax + 1))⟩⟩

omit [DecidableEq I] [Fintype κ] [Fintype J] [DecidableEq J] in
/-- **Feasibility is not viability (NEGATIVE).** From any feasible
state with positive compute stock and stationary shares, the
zero-compute-investment path stays feasible and admissible at every
date and decays below any stated floor eventually. Stage 1156's
finite-reserve result is carried alongside: permanently positive
net upkeep defeats every finite reserve at some horizon. -/
theorem feasible_not_viable
    (par : ComputeEquilibriumParams I κ J) (V : ParamsValid par)
    (tr : Truncation) (s0 : DynamicState I P)
    (hs0 : s0 ∈ FeasibleStates par tr)
    (hx : ConstrainedShares.saveStep par.κ s0.x = s0.x)
    (_hKc0 : 0 < s0.Kc) :
    ∃ σ : ℕ → DynamicState I P, σ 0 = s0 ∧
      (∀ t, σ t ∈ FeasibleStates par tr) ∧
      (∀ t, Step par (σ t) (σ (t + 1))) ∧
      (∀ B : ℝ, 0 < B → ∃ T, (σ T).Kc < B) ∧
      (∀ {Kc I : ℕ → ℝ} {δw δr δo : ℕ → ℝ}
          {b : ComputeFirmBudgetPath.Budget} {Clearing : ℕ → Prop}
          {q B s : ℝ},
        (∀ t, Kc (t + 1) = (1 - (δw t + δr t + δo t)) * Kc t + I t) →
        (∀ t, b.capex t = q * I t) → 0 ≤ q →
        (∀ t, b.financeIn t = 0 ∧ b.distributions t = 0) → 0 < s →
        (∀ t, s ≤ ComputeProjectViabilityPath.netUpkeep
          b Kc δw δr δo q t) →
        ∃ T, ¬ ComputeProjectViabilityPath.Viable
            b Kc I δw δr δo Clearing B T ∧
          b.cash0 + q * (Kc 0 - B) < T * s) := by
  obtain ⟨hsx, hsK0, hsKmax, hsKc0', hsKcmax, hsrec, hssolv, hsgov,
    hsκ⟩ := hs0
  have hr0 : (0 : ℝ) ≤ 1 - outflowRate par := by
    have := V.hδc_lt; linarith
  have hr1 : 1 - outflowRate par < 1 := by
    have := V.hδc_pos; linarith
  refine ⟨fun t => {s0 with Kc := (1 - outflowRate par) ^ t * s0.Kc},
    by simp, fun t => ?_, fun t => ?_, fun B hB => ?_,
    fun hKc hcapex hq hfin hs hupkeep =>
      ComputeProjectViabilityPath.finite_reserve_negative_upkeep
        hKc hcapex hq hfin hs hupkeep⟩
  · refine ⟨hsx, hsK0, hsKmax, ?_, ?_, hsrec, hssolv, hsgov, hsκ⟩
    · exact mul_nonneg (pow_nonneg hr0 t) hsKc0'
    · calc (1 - outflowRate par) ^ t * s0.Kc
          ≤ 1 * s0.Kc :=
            mul_le_mul_of_nonneg_right
              (pow_le_one₀ hr0 hr1.le) hsKc0'
        _ = s0.Kc := one_mul _
        _ ≤ tr.Kcmax := hsKcmax
  · refine ⟨⟨∑ i, par.μ i * s0.ℓ i, par.δ * s0.K, 0, 0, par.lam⟩,
      rfl, by show s0.K = (1 - par.δ) * s0.K + par.δ * s0.K; ring,
      ?_, ?_, Or.inl rfl, rfl, rfl, Or.inl rfl, Or.inl rfl⟩
    · show (1 - outflowRate par) ^ (t + 1) * s0.Kc
        = (1 - outflowRate par)
            * ((1 - outflowRate par) ^ t * s0.Kc) + 0
      rw [pow_succ]; ring
    · show s0.x = ConstrainedShares.stepK 0 par.lam par.κ s0.x
      unfold ConstrainedShares.stepK
      rw [hx]
      funext i
      unfold VotedOwnership.issue
      simp only [mul_zero, add_zero, zero_div, one_mul, div_one]
  · have hlim : Filter.Tendsto
        (fun t => (1 - outflowRate par) ^ t * s0.Kc) Filter.atTop
        (nhds 0) := by
      have h := (tendsto_pow_atTop_nhds_zero_of_lt_one hr0
        hr1).mul_const s0.Kc
      simpa using h
    obtain ⟨T, hT⟩ := Filter.eventually_atTop.mp
      (hlim.eventually (gt_mem_nhds hB))
    exact ⟨T, hT T le_rfl⟩

omit [DecidableEq I] in
/-- **Invariance is not attractivity (NEGATIVE).** The Stage 1185
boundary two-cycle at `γ = 2 - δc`, exhibited at `δc = 1 / 2`,
rest point `4`, initial stock `2`, lies in the truncated
projection at every date, satisfies its dated stock-flow recursion
at every date, and does not converge to the rest point. -/
theorem invariant_not_attracting :
    (∀ t, ComputeCapacityCycles.cycleK (1 / 2) (2 - 1 / 2) 4 2 t
        ∈ Set.Icc 0 6) ∧
    (∀ (x : I → ℝ), VotedOwnership.Simplex x → ∀ t,
      ((0 : ℝ), ComputeCapacityCycles.cycleK (1 / 2) (2 - 1 / 2) 4 2 t,
        x, (1 : ℝ))
        ∈ Set.Icc 0 6 ×ˢ Set.Icc 0 6 ×ˢ shareSet I
          ×ˢ PriceBox ⟨6, 6, 1 / 2, 2⟩) ∧
    (∀ t, ComputeCapacityCycles.cycleK (1 / 2) (2 - 1 / 2) 4 2 (t + 1)
        = (1 - 1 / 2)
            * ComputeCapacityCycles.cycleK (1 / 2) (2 - 1 / 2) 4 2 t
          + ComputeCapacityCycles.cycleI (1 / 2) (2 - 1 / 2) 4 2 t) ∧
    ¬ Filter.Tendsto
      (fun t => ComputeCapacityCycles.cycleK (1 / 2) (2 - 1 / 2) 4 2 t)
      Filter.atTop (nhds 4) := by
  have hd : (2 : ℝ) ≠ 4 := by norm_num
  have hmem : ∀ t, ComputeCapacityCycles.cycleK (1 / 2) (2 - 1 / 2) 4 2 t
      ∈ Set.Icc 0 6 := by
    intro t
    have hform := (ComputeCapacityCycles.persistent_cycle
      (δ := (1 / 2 : ℝ)) (Kstar := (4 : ℝ)) (K0 := (2 : ℝ))
      (M := (0 : ℝ)) hd t).1
    have habs : |(-1 : ℝ) ^ t| = 1 := by
      rw [abs_pow]; norm_num
    rw [hform]
    constructor <;> linarith [neg_abs_le ((-1 : ℝ) ^ t),
      le_abs_self ((-1 : ℝ) ^ t)]
  obtain ⟨hrec, hnot⟩ := ComputeTransitionStability.clearing_not_stability
    (δc := (1 / 2 : ℝ)) (Kcstar := (4 : ℝ)) (Kc0 := (2 : ℝ))
    (M := (0 : ℝ)) hd
  exact ⟨hmem,
    fun x hx t => ⟨⟨le_refl 0, by norm_num⟩, hmem t, hx,
      ⟨by norm_num, by norm_num⟩⟩,
    hrec, hnot⟩

end ComputeFeasibleStateInvariant

#print axioms ComputeFeasibleStateInvariant.Truncation
#print axioms ComputeFeasibleStateInvariant.shareSet
#print axioms ComputeFeasibleStateInvariant.shareSet_eq_priceSimplex
#print axioms ComputeFeasibleStateInvariant.PriceBox
#print axioms ComputeFeasibleStateInvariant.GovRanges
#print axioms ComputeFeasibleStateInvariant.FeasibleStates
#print axioms ComputeFeasibleStateInvariant.feasible_nonempty_compact_convex
#print axioms ComputeFeasibleStateInvariant.feasible_invariant
#print axioms ComputeFeasibleStateInvariant.feasible_projection_regressions
#print axioms ComputeFeasibleStateInvariant.kernel_inside_feasible
#print axioms ComputeFeasibleStateInvariant.feasible_not_viable
#print axioms ComputeFeasibleStateInvariant.invariant_not_attracting
