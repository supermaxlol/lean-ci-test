/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import FixedPointTheorems.kakutani
import StochasticEconomy
import MaximumTheorem
import HouseholdBestResponseCorrespondence
import CRRAScalar
import GEOverlap

/-!
# Stochastic finite-horizon CRRA equilibrium existence (Stage 1278)

Milestone 6 core stage: finite states, finite household types, general
CRRA curvature, existence of a clearing state-price vector from choices.
The finite horizon is folded into the finite state type `S` (read `S` as
date–state pairs); the Markov kernel is carried as data in the
`StochasticEconomy.Stochastic` language of Stage 1040, the sole
probability language of the repository.

**Walras sign check (done on paper before drafting, Wave 10 lesson).**
Each type's demand is the argmax of its utility over the capped budget
`MaximumTheorem.budget M (ω i) q`, so every demand selection `c i`
satisfies `val q (c i) ≤ val q (ω i)`. Aggregate excess demand is
`x = ∑ i, c i - ∑ i, ω i`, hence
`∑ s, q s * x s = ∑ i, (val q (c i) - val q (ω i)) ≤ 0`
at simplex prices: exactly the Walras form the Gale–Nikaido–Debreu
argument consumes, with no `(1, p, p, -1)`-style weight mismatch.
Route: correspondence plus Kakutani, via the auctioneer correspondence
on `priceSimplex ×ˢ excessBox`, because the aggregate correspondence
lives on the simplex subtype — extending it to all prices breaks closed
graph at `q = 0` (nearby budgets cut the box by a fixed halfspace, so
lower hemicontinuity fails there), which is why
`SetValuedGND.setValued_gnd` is not applied directly. The auctioneer
leg is `SetValuedGND.priceAdjust` with its landed nonempty/convex
lemmas; the fixed point is `kakutani_fixed_point` (Stage 1277 interface form).

**Results.**

* `StatePriceDomain` with `statePriceDomain_geometry`: the truncated
  simplex `q s ≥ qmin`, `∑ s, q s = 1` is convex and compact, and
  nonempty when `qmin ≤ 1 / card S`.
* `aggregateExcessDemand` with `excessDemand_values` (nonempty, convex,
  contained in the compact convex `excessBox`),
  `excessDemand_closedGraph` (product-box compactness across types;
  per-type closed graph from the `MaximumTheorem` argmax lemmas
  discharging Stage 1113-style continuity field by field) and
  `walras_inequality` (the sign check above, proved).
* `stochastic_crra_equilibrium_exists` (main): clearing state prices
  in the simplex and a selection with `x s ≤ 0` in every state, with
  the floor regime split honestly: either every price exceeds `qmin`
  or some price is at most `qmin`. Truncation is load-bearing
  (NEGATIVE below), so the second leg is not decoration.
* `floor_not_binding_of_adequacy`: under the named boundary adequacy
  condition (at any price at most `qmin` in some state, every excess
  selection is positive there), the clearing price exceeds `qmin` in
  every state and truncation is inessential. Adequacy is supplied,
  not derived; without it the theorem is about the truncated economy.
* `complementary_slackness`: if the Walras value is exactly zero at a
  clearing selection, `q s * x s = 0` in every state.
* `crraUtility` with continuity and quasiconcavity on capped budgets:
  expected shifted CRRA utility
  `∑ s, w s * utility σ (max (c s + 1) (1/2))`, built from
  `OwnershipCRRA.utility` (Stage 111 lineage via `CRRAScalar`). The
  shift and clip make it continuous on the whole space and concave on
  the budget box, which is exactly what the existence proof consumes;
  curvature `σ` is supplied by name, never `γ` (the compute exponent).
* NEGATIVE `zero_price_no_extension`: transport of Stage 1240
  `household_demand_no_zero_price_extension` and
  `demandBR_empty_full_taste` — demand blows up as price tends to
  zero and the interior best response is empty at full taste `θ = 1`,
  so the price floor and taste interiority are essential hypotheses.
* NEGATIVE `existence_not_uniqueness`: two identical types, aggregate
  excess demand zero at uniform prices under two distinct type splits;
  aggregates pinned, splits free (forward reference to Stage 1283).
* `degenerate_kernel_regression`: the identity kernel is stochastic
  and its expectation is evaluation, so the single-reachable-state
  case is the deterministic shape; the log case is Stage 1196's,
  cited in the note, not re-proved.
* `crra_witness`: non-vacuity. Two states, kernel constantly `1/2`,
  one type, `σ = 2`, `θ = 1/4`, endowment `2` in both states, cap
  `M = 5`, floor `qmin = 1/4`, utility `crraUtility 2 (fun _ => 1/2)`.
  Every hypothesis of the main theorem is discharged field by field,
  the main theorem is applied, and an explicit clearing selection at
  uniform prices with excess demand exactly zero is exhibited.

**Built on.** `kakutani_fixed_point` and the `MaximumTheorem`
argmax lemmas (Stage 1277 interface forms, cited directly here because
the Stage 1240 import chain already carries the `SetValuedGND` copy);
`MaximumTheorem.demand / budget / val` with
`budget_closedGraph`, `budget_lhc`, `budget_compact`,
`budget_nonempty`, `demand_subset`; `SetValuedGND.priceAdjust` with
`priceAdjust_nonempty`, `priceAdjust_convex`; `GEOverlap.priceSimplex`
geometry; Stage 1040 `StochasticEconomy.Stochastic / expect`;
Stage 1240 NEGATIVEs; `OwnershipCRRA.utility` with
`utility_strictConcaveOn`, `utility_clipped_continuous`.

**Status: PARTIAL.** Truncated domain with the floor regime named;
utility is supplied subject to continuity and quasiconcavity on capped
budgets (the CRRA instance is proved to satisfy both, but existence
consumes only those two properties); adequacy for
floor-inessentiality is a supplied boundary condition; the kernel is
carried as data and does not enter the clearing argument beyond the
state weights inside utility. This differs from
`StochasticExistence` (Negishi weights, supplied allocation) and from
Stage 1196 (restricted log core): here existence is from choices at
general curvature, and neither existence theorem is cited as a leg.

**Not claimed.** Uniqueness (NEGATIVE above; Stage 1283); existence
without the consumption cap `M` or price floor `qmin` (NEGATIVE
above); infinite horizon (Stage 1280); that the kernel's stationary
law prices anything; welfare optimality; that adequacy holds in any
particular economy beyond the exhibited witness prices.
-/

noncomputable section

open Filter Topology
open scoped BigOperators

namespace StochasticFiniteCRRA

variable {S I : Type*} [Fintype S] [Nonempty S] [Fintype I]

/-- A finite stochastic CRRA economy: Markov kernel, per-type curvature
`σ` and taste `θ`, per-type state endowments, per-type utility over
state-contingent consumption, a consumption cap `M` and a state-price
floor `qmin`. Every field is supplied data; validity conditions are
separate (`Valid`). -/
structure Economy (S I : Type*) [Fintype S] [Fintype I] where
  P : S → S → ℝ
  hP : StochasticEconomy.Stochastic P
  σ : I → ℝ
  θ : I → ℝ
  ω : I → S → ℝ
  U : I → (S → ℝ) → ℝ
  M : ℝ
  qmin : ℝ

#print axioms StochasticFiniteCRRA.Economy

/-- Validity of an economy: positive curvature, interior taste
(essential by Stage 1240's full-taste NEGATIVE), positive endowments,
nonnegative cap, positive price floor, and utility continuous and
quasiconcave on every capped budget. The last two are the only utility
properties existence consumes; `crraUtility` below is proved to
satisfy them at general curvature. -/
structure Valid (E : Economy S I) : Prop where
  hσ : ∀ i, 0 < E.σ i
  hθ0 : ∀ i, 0 < E.θ i
  hθ1 : ∀ i, E.θ i < 1
  hω : ∀ i s, 0 < E.ω i s
  hM : 0 ≤ E.M
  hqmin : 0 < E.qmin
  hUcont : ∀ i, Continuous (E.U i)
  hUq : ∀ i q, QuasiconcaveOn ℝ (MaximumTheorem.budget E.M (E.ω i) q) (E.U i)

#print axioms StochasticFiniteCRRA.Valid

/-- The truncated state-price domain: simplex prices bounded below by
the floor `qmin` in every state. -/
def StatePriceDomain (qmin : ℝ) : Set (S → ℝ) :=
  {q | q ∈ GEOverlap.priceSimplex S ∧ ∀ s, qmin ≤ q s}

#print axioms StochasticFiniteCRRA.StatePriceDomain

/-- **Truncated domain geometry.** The state-price domain is convex
and compact, and nonempty as soon as the floor does not exceed the
uniform price. -/
theorem statePriceDomain_geometry {qmin : ℝ}
    (hqmin : qmin ≤ 1 / (Fintype.card S : ℝ)) :
    Convex ℝ (StatePriceDomain (S := S) qmin)
      ∧ IsCompact (StatePriceDomain (S := S) qmin)
      ∧ (StatePriceDomain (S := S) qmin).Nonempty := by
  have hcard : (0 : ℝ) < Fintype.card S := by
    exact_mod_cast Fintype.card_pos
  have hset : StatePriceDomain (S := S) qmin
      = GEOverlap.priceSimplex S ∩ {q : S → ℝ | ∀ s, qmin ≤ q s} := rfl
  have hfloorcvx : Convex ℝ {q : S → ℝ | ∀ s, qmin ≤ q s} := by
    intro x hx y hy a b ha hb hab s
    simp only [Set.mem_ofPred_eq] at hx hy ⊢
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have h1 := mul_le_mul_of_nonneg_left (hx s) ha
    have h2 := mul_le_mul_of_nonneg_left (hy s) hb
    have h3 : a * qmin + b * qmin = qmin := by
      rw [← add_mul, hab, one_mul]
    linarith
  have hfloorcl : IsClosed {q : S → ℝ | ∀ s, qmin ≤ q s} := by
    rw [Set.ofPred_forall]
    exact isClosed_iInter fun s =>
      isClosed_le continuous_const (continuous_apply s)
  refine ⟨?_, ?_, ?_⟩
  · rw [hset]
    exact GEOverlap.priceSimplex_convex.inter hfloorcvx
  · rw [hset]
    exact GEOverlap.priceSimplex_compact.of_isClosed_subset
      (GEOverlap.priceSimplex_compact.isClosed.inter hfloorcl)
      Set.inter_subset_left
  · refine ⟨fun _ => 1 / (Fintype.card S : ℝ), ⟨⟨fun s => ?_, ?_⟩, fun s => hqmin⟩⟩
    · positivity
    · rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      field_simp

#print axioms StochasticFiniteCRRA.statePriceDomain_geometry

/-- Per-type demand at simplex state prices: utility argmax over the
capped budget, `MaximumTheorem.demand` at the type's utility,
endowment and the economy cap. -/
def demandOf (E : Economy S I) (i : I)
    (q : ↥(MaximumTheorem.simplex S)) : Set (S → ℝ) :=
  MaximumTheorem.demand (E.U i) E.M (E.ω i) q

#print axioms StochasticFiniteCRRA.demandOf

omit [Nonempty S] in
/-- **Per-type demand package.** Closed graph, nonempty values and
convex values for each type's demand, from
the `MaximumTheorem` argmax lemmas with the budget legs discharged by
`MaximumTheorem.budget_closedGraph`, `budget_lhc`, `budget_compact`
and `budget_nonempty`. -/
theorem demand_package {E : Economy S I} (hV : Valid E) (i : I) :
    IsClosed {pr : ↥(MaximumTheorem.simplex S) × (S → ℝ) |
        pr.2 ∈ demandOf E i pr.1}
      ∧ (∀ q, (demandOf E i q).Nonempty)
      ∧ (∀ q, Convex ℝ (demandOf E i q)) :=
  ⟨MaximumTheorem.argmax_closedGraph
      (fun pr : ↥(MaximumTheorem.simplex S) × (S → ℝ) => E.U i pr.2)
      ((hV.hUcont i).comp continuous_snd)
      (fun a => MaximumTheorem.budget E.M (E.ω i) a.1)
      (MaximumTheorem.budget_closedGraph E.M (E.ω i))
      (MaximumTheorem.budget_lhc E.M (E.ω i) (fun s => hV.hω i s)),
    fun q => MaximumTheorem.argmax_nonempty
      (fun pr : ↥(MaximumTheorem.simplex S) × (S → ℝ) => E.U i pr.2)
      (fun a => MaximumTheorem.budget E.M (E.ω i) a.1) q
      (MaximumTheorem.budget_compact E.M (E.ω i) q.1)
      (MaximumTheorem.budget_nonempty E.M hV.hM (E.ω i) q.1 q.2
        (fun s => (hV.hω i s).le))
      (((hV.hUcont i).comp continuous_snd).comp
        (continuous_const.prodMk continuous_id)),
    fun q => MaximumTheorem.argmax_convex
      (fun pr : ↥(MaximumTheorem.simplex S) × (S → ℝ) => E.U i pr.2)
      (fun a => MaximumTheorem.budget E.M (E.ω i) a.1) q
      (hV.hUq i q.1)⟩

#print axioms StochasticFiniteCRRA.demand_package

/-- Aggregate excess demand at simplex state prices: total demand
selections across types minus total endowment. Definition only; no
properties are smuggled in. -/
def aggregateExcessDemand (E : Economy S I)
    (q : ↥(MaximumTheorem.simplex S)) : Set (S → ℝ) :=
  {x | ∃ c : I → S → ℝ, (∀ i, c i ∈ demandOf E i q)
    ∧ x = (∑ i, c i) - ∑ i, E.ω i}

#print axioms StochasticFiniteCRRA.aggregateExcessDemand

/-- The compact convex box containing every aggregate excess demand
selection: statewise between minus total endowment and total cap. -/
def excessBox (E : Economy S I) : Set (S → ℝ) :=
  Set.pi Set.univ (fun s => Set.Icc (-(∑ i, E.ω i s))
    ((Fintype.card I : ℝ) * E.M))

#print axioms StochasticFiniteCRRA.excessBox

omit [Nonempty S] in
/-- **Excess demand values.** Nonempty and convex values, contained in
the compact convex `excessBox`. Convexity is componentwise: a convex
combination of selections is a selection, by per-type convexity. -/
theorem excessDemand_values {E : Economy S I} (hV : Valid E) :
    (∀ q, (aggregateExcessDemand E q).Nonempty)
      ∧ (∀ q, Convex ℝ (aggregateExcessDemand E q))
      ∧ (∀ q, aggregateExcessDemand E q ⊆ excessBox E)
      ∧ Convex ℝ (excessBox E)
      ∧ IsCompact (excessBox E)
      ∧ (excessBox E).Nonempty := by
  have hΩnn : ∀ s, 0 ≤ ∑ i, E.ω i s :=
    fun s => Finset.sum_nonneg fun i _ => (hV.hω i s).le
  refine ⟨fun q => ?_, fun q => ?_, fun q => ?_, ?_, ?_, ?_⟩
  · have hchoice : ∀ i, ∃ c, c ∈ demandOf E i q :=
      fun i => (demand_package hV i).2.1 q
    choose c hc using hchoice
    exact ⟨(∑ i, c i) - ∑ i, E.ω i, c, hc, rfl⟩
  · intro x hx y hy a b ha hb hab
    obtain ⟨c, hc, rfl⟩ := hx
    obtain ⟨d, hd, rfl⟩ := hy
    refine ⟨fun i => a • c i + b • d i,
      fun i => (demand_package hV i).2.2 q (hc i) (hd i) ha hb hab, ?_⟩
    have hΩ : a • (∑ i, E.ω i) + b • (∑ i, E.ω i) = ∑ i, E.ω i := by
      rw [← add_smul, hab, one_smul]
    calc a • ((∑ i, c i) - ∑ i, E.ω i)
          + b • ((∑ i, d i) - ∑ i, E.ω i)
        = (∑ i, (a • c i + b • d i))
            - (a • (∑ i, E.ω i) + b • (∑ i, E.ω i)) := by
          simp only [smul_sub, Finset.smul_sum, Finset.sum_add_distrib]
          abel
      _ = (∑ i, (a • c i + b • d i)) - ∑ i, E.ω i := by rw [hΩ]
  · intro x hx
    obtain ⟨c, hc, rfl⟩ := hx
    rw [excessBox, Set.mem_univ_pi]
    intro s
    have hbox : ∀ i, 0 ≤ c i s ∧ c i s ≤ E.M := by
      intro i
      have hmem := MaximumTheorem.demand_subset (E.U i) E.M (E.ω i) q (hc i)
      exact hmem.1 s
    have hsum0 : 0 ≤ ∑ i, c i s :=
      Finset.sum_nonneg fun i _ => (hbox i).1
    have hsumM : ∑ i, c i s ≤ (Fintype.card I : ℝ) * E.M := by
      have h := Finset.sum_le_card_nsmul Finset.univ (fun i => c i s) E.M
        (fun i _ => (hbox i).2)
      rwa [Finset.card_univ, nsmul_eq_mul] at h
    simp only [Set.mem_Icc, Pi.sub_apply, Finset.sum_apply]
    constructor <;> linarith [hΩnn s]
  · exact convex_pi fun s _ => convex_Icc _ _
  · exact isCompact_univ_pi fun s => isCompact_Icc
  · refine ⟨0, ?_⟩
    rw [excessBox, Set.mem_univ_pi]
    intro s
    simp only [Set.mem_Icc, Pi.zero_apply]
    exact ⟨by linarith [hΩnn s],
      mul_nonneg (by positivity) hV.hM⟩

#print axioms StochasticFiniteCRRA.excessDemand_values

omit [Nonempty S] in
/-- **Excess demand closed graph.** Selections live in the compact
product box across types, so a subsequence of selections converges;
per-type closed graph identifies the limit selection, and the
aggregate is a finite sum. This is the closed-graph assembly across
types and states that the fixed point consumes. -/
theorem excessDemand_closedGraph {E : Economy S I} (hV : Valid E) :
    IsClosed {pr : ↥(MaximumTheorem.simplex S) × (S → ℝ) |
      pr.2 ∈ aggregateExcessDemand E pr.1} := by
  apply IsSeqClosed.isClosed
  intro u l hu hl
  have hchoice : ∀ n, ∃ c : I → S → ℝ,
      (∀ i, c i ∈ demandOf E i (u n).1)
        ∧ (u n).2 = (∑ i, c i) - ∑ i, E.ω i := fun n => hu n
  choose c hc hx using hchoice
  have hcbox : ∀ n, c n ∈ Set.pi Set.univ
      (fun _ : I => Set.pi Set.univ (fun _ : S => Set.Icc (0 : ℝ) E.M)) := by
    intro n
    rw [Set.mem_univ_pi]
    intro i
    rw [Set.mem_univ_pi]
    intro s
    have hmem := MaximumTheorem.demand_subset (E.U i) E.M (E.ω i)
      (u n).1 (hc n i)
    exact hmem.1 s
  obtain ⟨c0, _hc0box, φ, hφmono, hφlim⟩ :=
    (isCompact_univ_pi fun _ : I =>
      isCompact_univ_pi fun _ : S => isCompact_Icc).tendsto_subseq hcbox
  have hqlim : Tendsto (fun n => (u (φ n)).1) atTop (𝓝 l.1) :=
    (continuous_fst.tendsto l).comp (hl.comp hφmono.tendsto_atTop)
  have hxlim : Tendsto (fun n => (u (φ n)).2) atTop (𝓝 l.2) :=
    (continuous_snd.tendsto l).comp (hl.comp hφmono.tendsto_atTop)
  have hc0 : ∀ i, c0 i ∈ demandOf E i l.1 := by
    intro i
    have hci : Tendsto (fun n => c (φ n) i) atTop (𝓝 (c0 i)) :=
      tendsto_pi_nhds.mp hφlim i
    have hmem : (l.1, c0 i) ∈
        {pr : ↥(MaximumTheorem.simplex S) × (S → ℝ) |
          pr.2 ∈ demandOf E i pr.1} :=
      (demand_package hV i).1.mem_of_tendsto (hqlim.prodMk_nhds hci)
        (Filter.Eventually.of_forall fun n => hc (φ n) i)
    exact hmem
  have hsumlim : Tendsto (fun n => (∑ i, c (φ n) i) - ∑ i, E.ω i)
      atTop (𝓝 ((∑ i, c0 i) - ∑ i, E.ω i)) :=
    (tendsto_finsetSum Finset.univ
      (fun i _ => tendsto_pi_nhds.mp hφlim i)).sub tendsto_const_nhds
  have heq : l.2 = (∑ i, c0 i) - ∑ i, E.ω i := by
    apply tendsto_nhds_unique hxlim
    exact hsumlim.congr (fun n => (hx (φ n)).symm)
  exact ⟨c0, hc0, heq⟩

#print axioms StochasticFiniteCRRA.excessDemand_closedGraph

omit [Nonempty S] in
/-- **Walras inequality.** At simplex state prices every aggregate
excess demand selection has nonpositive value: the sum over types of
budget inequalities `val q (c i) ≤ val q (ω i)`. This is the
design-time sign check, in the exact form the auctioneer argument
consumes. -/
theorem walras_inequality {E : Economy S I} (_hV : Valid E)
    (q : ↥(MaximumTheorem.simplex S)) (x : S → ℝ)
    (hx : x ∈ aggregateExcessDemand E q) :
    (∑ s, q.1 s * x s) ≤ 0 := by
  obtain ⟨c, hc, rfl⟩ := hx
  have hcalc : (∑ s, q.1 s * ((∑ i, c i) - ∑ i, E.ω i) s)
      = ∑ i, (MaximumTheorem.val q.1 (c i)
          - MaximumTheorem.val q.1 (E.ω i)) := by
    calc (∑ s, q.1 s * ((∑ i, c i) - ∑ i, E.ω i) s)
        = ∑ s, ∑ i, q.1 s * (c i s - E.ω i s) := by
          apply Finset.sum_congr rfl
          intro s _
          simp only [Pi.sub_apply, Finset.sum_apply, Finset.sum_sub_distrib,
            Finset.mul_sum, mul_sub]
      _ = ∑ i, ∑ s, q.1 s * (c i s - E.ω i s) := Finset.sum_comm
      _ = ∑ i, (MaximumTheorem.val q.1 (c i)
            - MaximumTheorem.val q.1 (E.ω i)) := by
          apply Finset.sum_congr rfl
          intro i _
          simp only [MaximumTheorem.val, mul_sub, Finset.sum_sub_distrib]
  rw [hcalc]
  apply Finset.sum_nonpos
  intro i _
  have hmem := MaximumTheorem.demand_subset (E.U i) E.M (E.ω i) q (hc i)
  linarith [hmem.2]

#print axioms StochasticFiniteCRRA.walras_inequality

/-- **Main theorem: stochastic finite-horizon CRRA equilibrium
exists.** Clearing state prices in the simplex and an aggregate excess
demand selection nonpositive in every state, from choices at general
curvature. The floor regime is split honestly in the conclusion:
either every clearing price exceeds the floor `qmin`, or some price
is at most `qmin` and the truncation is binding. Proof: Kakutani on
`priceSimplex ×ˢ excessBox` for the auctioneer correspondence
`priceAdjust x ×ˢ aggregateExcessDemand q`; at a fixed point the
auctioneer maximises value at the clearing selection, and Walras
forces every component nonpositive. -/
theorem stochastic_crra_equilibrium_exists {E : Economy S I}
    (hV : Valid E) :
    ∃ q : ↥(MaximumTheorem.simplex S), ∃ x ∈ aggregateExcessDemand E q,
      (∀ s, x s ≤ 0)
        ∧ ((∀ s, E.qmin < q.1 s) ∨ (∃ s, q.1 s ≤ E.qmin)) := by
  classical
  set D : Set ((S → ℝ) × (S → ℝ)) :=
    GEOverlap.priceSimplex S ×ˢ excessBox E with hD
  have hvals := excessDemand_values hV
  have hDcvx : Convex ℝ D := by
    rw [hD]
    exact GEOverlap.priceSimplex_convex.prod hvals.2.2.2.1
  have hDcmp : IsCompact D := by
    rw [hD]
    exact GEOverlap.priceSimplex_compact.prod hvals.2.2.2.2.1
  have hDne : D.Nonempty := by
    rw [hD]
    exact GEOverlap.priceSimplex_nonempty.prod hvals.2.2.2.2.2
  set Φ : ↥D → Set ((S → ℝ) × (S → ℝ)) :=
    fun z => SetValuedGND.priceAdjust z.1.2
      ×ˢ aggregateExcessDemand E ⟨z.1.1, z.2.1⟩ with hΦ
  have hΦval : ∀ z : ↥D, Φ z ⊆ D ∧ Convex ℝ (Φ z) ∧ (Φ z).Nonempty := by
    intro z
    refine ⟨?_, (SetValuedGND.priceAdjust_convex z.1.2).prod
      (hvals.2.1 ⟨z.1.1, z.2.1⟩),
      (SetValuedGND.priceAdjust_nonempty z.1.2).prod
        (hvals.1 ⟨z.1.1, z.2.1⟩)⟩
    rw [hD, hΦ]
    exact Set.prod_mono (fun q hq => hq.1) (hvals.2.2.1 ⟨z.1.1, z.2.1⟩)
  have hq21 : Continuous (fun w : ↥D × ((S → ℝ) × (S → ℝ)) => w.2.1) :=
    continuous_fst.comp continuous_snd
  have hq22 : Continuous (fun w : ↥D × ((S → ℝ) × (S → ℝ)) => w.2.2) :=
    continuous_snd.comp continuous_snd
  have hp111 : Continuous (fun w : ↥D × ((S → ℝ) × (S → ℝ)) => w.1.1.1) :=
    continuous_fst.comp (continuous_subtype_val.comp continuous_fst)
  have hx112 : Continuous (fun w : ↥D × ((S → ℝ) × (S → ℝ)) => w.1.1.2) :=
    continuous_snd.comp (continuous_subtype_val.comp continuous_fst)
  have hΦcg : closedGraph Φ := by
    have hSet2 : IsClosed {w : ↥D × ((S → ℝ) × (S → ℝ)) |
        w.2.2 ∈ aggregateExcessDemand E ⟨w.1.1.1, w.1.2.1⟩} :=
      (excessDemand_closedGraph hV).preimage
        ((hp111.subtype_mk (fun w => w.1.2.1)).prodMk hq22)
    have hSet1a : IsClosed {w : ↥D × ((S → ℝ) × (S → ℝ)) |
        w.2.1 ∈ GEOverlap.priceSimplex S} :=
      GEOverlap.priceSimplex_compact.isClosed.preimage hq21
    have hSet1b : IsClosed {w : ↥D × ((S → ℝ) × (S → ℝ)) |
        ∀ q' ∈ GEOverlap.priceSimplex S,
          (∑ s, q' s * w.1.1.2 s) ≤ (∑ s, w.2.1 s * w.1.1.2 s)} := by
      have hrw : {w : ↥D × ((S → ℝ) × (S → ℝ)) |
            ∀ q' ∈ GEOverlap.priceSimplex S,
              (∑ s, q' s * w.1.1.2 s) ≤ (∑ s, w.2.1 s * w.1.1.2 s)}
          = ⋂ q', ⋂ (_ : q' ∈ GEOverlap.priceSimplex S),
              {w : ↥D × ((S → ℝ) × (S → ℝ)) |
                (∑ s, q' s * w.1.1.2 s)
                  ≤ (∑ s, w.2.1 s * w.1.1.2 s)} := by
        ext w
        simp only [Set.mem_iInter, Set.mem_ofPred_eq]
      rw [hrw]
      refine isClosed_iInter (fun q' => isClosed_iInter (fun _ =>
        isClosed_le ?_ ?_))
      · exact continuous_finsetSum _ (fun s _ =>
          continuous_const.mul ((continuous_apply s).comp hx112))
      · exact continuous_finsetSum _ (fun s _ =>
          ((continuous_apply s).comp hq21).mul
            ((continuous_apply s).comp hx112))
    have heq : {w : ↥D × ((S → ℝ) × (S → ℝ)) | w.2 ∈ Φ w.1}
        = ({w : ↥D × ((S → ℝ) × (S → ℝ)) |
              w.2.1 ∈ GEOverlap.priceSimplex S}
            ∩ {w : ↥D × ((S → ℝ) × (S → ℝ)) |
                ∀ q' ∈ GEOverlap.priceSimplex S,
                  (∑ s, q' s * w.1.1.2 s)
                    ≤ (∑ s, w.2.1 s * w.1.1.2 s)})
          ∩ {w : ↥D × ((S → ℝ) × (S → ℝ)) |
              w.2.2 ∈ aggregateExcessDemand E ⟨w.1.1.1, w.1.2.1⟩} := by
      ext w
      simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, hΦ]
      rw [Set.mem_prod]
      simp only [SetValuedGND.priceAdjust, Set.mem_ofPred_eq]
    show IsClosed {w : ↥D × ((S → ℝ) × (S → ℝ)) | w.2 ∈ Φ w.1}
    rw [heq]
    exact (hSet1a.inter hSet1b).inter hSet2
  obtain ⟨z, hz⟩ := kakutani_fixed_point D hDcvx hDcmp
    hDne Φ hΦcg hΦval
  rw [hΦ] at hz
  rw [Set.mem_prod] at hz
  obtain ⟨hp_adj, hx_Z⟩ := hz
  obtain ⟨_hp_simplex, hp_max⟩ := hp_adj
  refine ⟨⟨z.1.1, z.2.1⟩, z.1.2, hx_Z, fun t => ?_, ?_⟩
  · have hwx : (∑ s, z.1.1 s * z.1.2 s) ≤ 0 :=
      walras_inequality hV ⟨z.1.1, z.2.1⟩ z.1.2 hx_Z
    set et : S → ℝ := fun s => if s = t then 1 else 0 with het_def
    have het : et ∈ GEOverlap.priceSimplex S := by
      refine ⟨fun s => ?_, ?_⟩
      · by_cases h : s = t <;> simp [het_def, h]
      · simp [het_def, Finset.sum_ite_eq']
    have hb := hp_max et het
    have hetval : (∑ s, et s * z.1.2 s) = z.1.2 t := by
      simp only [het_def, ite_mul, one_mul, zero_mul]
      rw [Finset.sum_ite_eq']
      simp
    rw [hetval] at hb
    linarith [hwx, hb]
  · by_cases hfloor : ∀ s, E.qmin < z.1.1 s
    · exact Or.inl hfloor
    · push Not at hfloor
      exact Or.inr hfloor

#print axioms StochasticFiniteCRRA.stochastic_crra_equilibrium_exists

/-- **Floor inessential under adequacy.** If the named boundary
adequacy condition holds — at any simplex price at most `qmin` in
some state, every aggregate excess selection is positive there —
then the clearing price of the main theorem exceeds `qmin` in every
state. Adequacy is supplied, not derived; it is the analogue of
Stage 1250 capacity adequacy, and without it the main theorem is
about the truncated economy only. -/
theorem floor_not_binding_of_adequacy {E : Economy S I} (hV : Valid E)
    (hAdeq : ∀ q : ↥(MaximumTheorem.simplex S),
      ∀ x ∈ aggregateExcessDemand E q, ∀ s, q.1 s ≤ E.qmin → 0 < x s) :
    ∃ q : ↥(MaximumTheorem.simplex S), ∃ x ∈ aggregateExcessDemand E q,
      (∀ s, x s ≤ 0) ∧ ∀ s, E.qmin < q.1 s := by
  obtain ⟨q, x, hx, hclear, hfloor⟩ :=
    stochastic_crra_equilibrium_exists hV
  refine ⟨q, x, hx, hclear, fun s => ?_⟩
  by_contra hs
  push Not at hs
  exact absurd (hAdeq q x hx s hs) (not_lt.mpr (hclear s))

#print axioms StochasticFiniteCRRA.floor_not_binding_of_adequacy

omit [Nonempty S] in
/-- **Complementary slackness at exact Walras value.** If a clearing
selection has Walras value exactly zero, then `q s * x s = 0` in
every state: a sum of nonpositive terms vanishing term by term.
Budget exhaustion, which would give the exact value, is not claimed
in general. -/
theorem complementary_slackness {_E : Economy S I}
    (q : ↥(MaximumTheorem.simplex S)) (x : S → ℝ)
    (hclear : ∀ s, x s ≤ 0) (hwal : (∑ s, q.1 s * x s) = 0) :
    ∀ s, q.1 s * x s = 0 := by
  have hterm : ∀ s ∈ Finset.univ, q.1 s * x s ≤ 0 :=
    fun s _ => mul_nonpos_of_nonneg_of_nonpos (q.2.1 s) (hclear s)
  have hsum := (Finset.sum_eq_zero_iff_of_nonpos hterm).mp hwal
  exact fun s => hsum s (Finset.mem_univ s)

#print axioms StochasticFiniteCRRA.complementary_slackness

/-- Expected shifted CRRA utility at curvature `σ` and state weights
`w`: `∑ s, w s * utility σ (max (c s + 1) (1/2))` with
`OwnershipCRRA.utility` the Stage 111 CRRA form. The shift by one and
clip at `1/2` make it continuous on the whole space and concave on
the budget box, the two properties existence consumes. -/
def crraUtility (σ : ℝ) (w : S → ℝ) (c : S → ℝ) : ℝ :=
  ∑ s, w s * OwnershipCRRA.utility σ (max (c s + 1) (1 / 2))

#print axioms StochasticFiniteCRRA.crraUtility

omit [Nonempty S] in
/-- Shifted CRRA utility is continuous at every curvature, by
`OwnershipCRRA.utility_clipped_continuous` state by state. -/
theorem crraUtility_continuous (σ : ℝ) (w : S → ℝ) :
    Continuous (crraUtility (S := S) σ w) := by
  unfold crraUtility
  apply continuous_finsetSum
  intro s _
  exact continuous_const.mul
    (OwnershipCRRA.utility_clipped_continuous σ (1 / 2) (by norm_num)
      (fun c : S → ℝ => c s + 1)
      ((continuous_apply s).add continuous_const))

#print axioms StochasticFiniteCRRA.crraUtility_continuous

omit [Fintype S] [Nonempty S] in
/-- Finite sums of concave functions are concave, by induction on the
index set. -/
theorem concaveOn_sum {ι : Type*} {B : Set (S → ℝ)} (hB : Convex ℝ B)
    (t : Finset ι) (f : ι → (S → ℝ) → ℝ)
    (hf : ∀ i ∈ t, ConcaveOn ℝ B (f i)) :
    ConcaveOn ℝ B (fun c => ∑ i ∈ t, f i c) := by
  classical
  induction t using Finset.induction with
  | empty =>
    simp only [Finset.sum_empty]
    exact concaveOn_const 0 hB
  | insert a t hat ih =>
    have hsum : (fun c => ∑ i ∈ insert a t, f i c)
        = (fun c => f a c + ∑ i ∈ t, f i c) := by
      funext c
      rw [Finset.sum_insert hat]
    rw [hsum]
    have hadd := (hf a (Finset.mem_insert_self a t)).add
      (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi)))
    simpa only [Pi.add_def] using hadd

#print axioms StochasticFiniteCRRA.concaveOn_sum

omit [Nonempty S] in
/-- **Shifted CRRA utility is quasiconcave on capped budgets.** On the
budget box consumption is nonnegative, the clip is inactive, and each
state term is a nonnegative multiple of the concave CRRA utility of
`c s + 1`; finite sums of concave functions are concave. Together
with `crraUtility_continuous` this discharges the utility fields of
`Valid` at general curvature `σ > 0`, log included. -/
theorem crraUtility_quasiconcaveOn_budget {σ : ℝ} (hσ : 0 < σ)
    {w : S → ℝ} (hw : ∀ s, 0 ≤ w s) (M : ℝ) (ω q : S → ℝ) :
    QuasiconcaveOn ℝ (MaximumTheorem.budget M ω q)
      (crraUtility (S := S) σ w) := by
  apply ConcaveOn.quasiconcaveOn
  have hB : Convex ℝ (MaximumTheorem.budget M ω q) :=
    MaximumTheorem.budget_convex M ω q
  have hterm : ∀ s ∈ Finset.univ,
      ConcaveOn ℝ (MaximumTheorem.budget M ω q)
        (fun c => w s * OwnershipCRRA.utility σ (max (c s + 1) (1 / 2))) := by
    intro s _
    refine ConcaveOn.congr
      (f := fun c => w s * OwnershipCRRA.utility σ (c s + 1)) ?_ ?_
    · -- the unclipped term, concave by CRRA concavity on `Ioi 0`
      refine ⟨hB, ?_⟩
      intro x hx y hy a b ha hb hab
      have hx0 : (0 : ℝ) < x s + 1 := by
        have := (hx.1 s).1
        linarith
      have hy0 : (0 : ℝ) < y s + 1 := by
        have := (hy.1 s).1
        linarith
      have hconc := (OwnershipCRRA.utility_strictConcaveOn hσ).concaveOn.2
        (Set.mem_Ioi.mpr hx0) (Set.mem_Ioi.mpr hy0) ha hb hab
      simp only [smul_eq_mul] at hconc ⊢
      have harg : (a • x + b • y) s + 1
          = a * (x s + 1) + b * (y s + 1) := by
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        linarith [hab]
      rw [harg]
      have hfactor : a * (w s * OwnershipCRRA.utility σ (x s + 1))
            + b * (w s * OwnershipCRRA.utility σ (y s + 1))
          = w s * (a * OwnershipCRRA.utility σ (x s + 1)
            + b * OwnershipCRRA.utility σ (y s + 1)) := by ring
      rw [hfactor]
      exact mul_le_mul_of_nonneg_left hconc (hw s)
    · intro c hc
      have hc0 : 0 ≤ c s := (hc.1 s).1
      show w s * OwnershipCRRA.utility σ (c s + 1)
        = w s * OwnershipCRRA.utility σ (max (c s + 1) (1 / 2))
      rw [max_eq_left (by linarith : (1 : ℝ) / 2 ≤ c s + 1)]
  unfold crraUtility
  exact concaveOn_sum hB Finset.univ _ hterm

#print axioms StochasticFiniteCRRA.crraUtility_quasiconcaveOn_budget

/-- **NEGATIVE: no zero-price extension, no full-taste response.**
Transport of Stage 1240: household compute demand exceeds any bound
at some positive price, so it has no continuous extension to price
zero, and at full taste `θ = 1` the interior best response is empty.
The price floor `qmin` and taste interiority in `Valid` are
load-bearing, not cosmetic. -/
theorem zero_price_no_extension {θ e : ℝ} (hθ : 0 < θ) (he : 0 < e)
    {p : ℝ} (hp : 0 < p) :
    (∀ B, ∃ p', 0 < p' ∧
      B < HouseholdComputeDemand.computeDemand θ p' e)
      ∧ HouseholdBestResponseCorrespondence.householdDemandBR 1 p e
        = ∅ :=
  ⟨(HouseholdBestResponseCorrespondence.household_demand_no_zero_price_extension
      hθ he).1,
    HouseholdBestResponseCorrespondence.demandBR_empty_full_taste hp⟩

#print axioms StochasticFiniteCRRA.zero_price_no_extension

/-- **NEGATIVE: existence is not uniqueness.** Two identical types
with linear utility and endowment `2` in both states: at uniform
prices aggregate excess demand is exactly zero under two distinct
type splits, `(4,0)/(0,4)` and `(0,4)/(4,0)`. Aggregates are pinned,
splits are free; genuine multiplicity at curvature above one is
Stage 1283's question. -/
theorem existence_not_uniqueness :
    ∃ E : Economy (Fin 2) (Fin 2), Valid E
      ∧ ∃ q : ↥(MaximumTheorem.simplex (Fin 2)),
        ∃ c d : Fin 2 → Fin 2 → ℝ, c ≠ d
          ∧ (∀ i, c i ∈ demandOf E i q)
          ∧ (∀ i, d i ∈ demandOf E i q)
          ∧ (∑ i, c i) - ∑ i, E.ω i = 0
          ∧ (∑ i, d i) - ∑ i, E.ω i = 0 := by
  classical
  let E : Economy (Fin 2) (Fin 2) :=
    { P := fun _ _ => 1 / 2
      hP := ⟨fun _ _ => by norm_num, fun s => by
        rw [Fin.sum_univ_two]; norm_num⟩
      σ := fun _ => 2
      θ := fun _ => 1 / 4
      ω := fun _ _ => 2
      U := fun _ c => ∑ s, c s
      M := 5
      qmin := 1 / 4 }
  have hV : Valid E :=
    { hσ := fun _ => by show (0 : ℝ) < 2; norm_num
      hθ0 := fun _ => by show (0 : ℝ) < 1 / 4; norm_num
      hθ1 := fun _ => by show (1 : ℝ) / 4 < 1; norm_num
      hω := fun _ _ => by show (0 : ℝ) < 2; norm_num
      hM := by show (0 : ℝ) ≤ 5; norm_num
      hqmin := by show (0 : ℝ) < 1 / 4; norm_num
      hUcont := fun _ => by
        show Continuous (fun c : Fin 2 → ℝ => ∑ s, c s)
        exact continuous_finsetSum _ fun s _ => continuous_apply s
      hUq := by
        intro i q
        show QuasiconcaveOn ℝ (MaximumTheorem.budget E.M (E.ω i) q)
          (fun c => ∑ s, c s)
        apply ConcaveOn.quasiconcaveOn
        refine ⟨MaximumTheorem.budget_convex _ _ _, ?_⟩
        intro x _ y _ a b _ _ _hab
        show a • (∑ s, x s) + b • (∑ s, y s)
          ≤ ∑ s, (a • x + b • y) s
        simp only [smul_eq_mul, Pi.add_apply, Pi.smul_apply,
          Finset.sum_add_distrib, ← Finset.mul_sum]
        exact le_rfl }
  refine ⟨E, hV, ⟨fun _ => 1 / 2, ⟨fun _ => by norm_num, by
      rw [Fin.sum_univ_two]; norm_num⟩⟩,
    fun i s => if s = i then 4 else 0,
    fun i s => if s = i then 0 else 4, ?_, ?_, ?_, ?_, ?_⟩
  · intro h
    have h00 := congrFun (congrFun h 0) 0
    norm_num at h00
  · intro i
    refine ⟨⟨fun s => ?_, ?_⟩, ?_⟩
    · show (0 : ℝ) ≤ (if s = i then (4 : ℝ) else 0)
        ∧ (if s = i then (4 : ℝ) else 0) ≤ 5
      split <;> norm_num
    · show MaximumTheorem.val (fun _ => 1 / 2)
          (fun s => if s = i then (4 : ℝ) else 0)
        ≤ MaximumTheorem.val (fun _ => 1 / 2) (fun _ => 2)
      unfold MaximumTheorem.val
      rw [Fin.sum_univ_two, Fin.sum_univ_two]
      fin_cases i <;> norm_num
    · intro y hy
      have hbudget : (1 / 2 : ℝ) * y 0 + (1 / 2 : ℝ) * y 1 ≤ 2 := by
        have h := hy.2
        have hω : E.ω i = fun _ => (2 : ℝ) := rfl
        rw [hω] at h
        unfold MaximumTheorem.val at h
        simp only [Fin.sum_univ_two] at h
        norm_num at h
        linarith
      have hU : (∑ s, y s) ≤ 4 := by
        rw [Fin.sum_univ_two]
        linarith
      have hUc : (∑ s, (if s = i then (4 : ℝ) else 0)) = 4 := by
        rw [Finset.sum_ite_eq']
        simp
      show (∑ s, y s) ≤ ∑ s, (if s = i then (4 : ℝ) else 0)
      rw [hUc]
      exact hU
  · intro i
    refine ⟨⟨fun s => ?_, ?_⟩, ?_⟩
    · show (0 : ℝ) ≤ (if s = i then (0 : ℝ) else 4)
        ∧ (if s = i then (0 : ℝ) else 4) ≤ 5
      split <;> norm_num
    · show MaximumTheorem.val (fun _ => 1 / 2)
          (fun s => if s = i then (0 : ℝ) else 4)
        ≤ MaximumTheorem.val (fun _ => 1 / 2) (fun _ => 2)
      unfold MaximumTheorem.val
      rw [Fin.sum_univ_two, Fin.sum_univ_two]
      fin_cases i <;> norm_num
    · intro y hy
      have hbudget : (1 / 2 : ℝ) * y 0 + (1 / 2 : ℝ) * y 1 ≤ 2 := by
        have h := hy.2
        have hω : E.ω i = fun _ => (2 : ℝ) := rfl
        rw [hω] at h
        unfold MaximumTheorem.val at h
        simp only [Fin.sum_univ_two] at h
        norm_num at h
        linarith
      have hU : (∑ s, y s) ≤ 4 := by
        rw [Fin.sum_univ_two]
        linarith
      have hUc : (∑ s, (if s = i then (0 : ℝ) else 4)) = 4 := by
        rw [Fin.sum_univ_two]
        fin_cases i <;> norm_num
      show (∑ s, y s) ≤ ∑ s, (if s = i then (0 : ℝ) else 4)
      rw [hUc]
      exact hU
  · have hc : (∑ i : Fin 2, (fun i s => if s = i then (4 : ℝ) else 0) i)
        = fun _ : Fin 2 => (4 : ℝ) := by
      funext s
      fin_cases s <;> simp [Finset.sum_apply]
    have hω : (∑ i, E.ω i) = fun _ => (4 : ℝ) := by
      funext s
      simp only [Finset.sum_apply, Fin.sum_univ_two]
      show (2 : ℝ) + 2 = 4
      norm_num
    rw [hc, hω]
    funext s
    simp
  · have hd : (∑ i : Fin 2, (fun i s => if s = i then (0 : ℝ) else 4) i)
        = fun _ : Fin 2 => (4 : ℝ) := by
      funext s
      fin_cases s <;> simp [Finset.sum_apply]
    have hω : (∑ i, E.ω i) = fun _ => (4 : ℝ) := by
      funext s
      simp only [Finset.sum_apply, Fin.sum_univ_two]
      show (2 : ℝ) + 2 = 4
      norm_num
    rw [hd, hω]
    funext s
    simp

#print axioms StochasticFiniteCRRA.existence_not_uniqueness

omit [Nonempty S] in
/-- **Degenerate-kernel regression.** The identity kernel is
stochastic and its one-step expectation is evaluation at the current
state: with a single reachable state the stochastic economy is the
deterministic shape, and the main theorem applies unchanged. The log
case `σ = 1` is Stage 1196's restricted capstone, not re-proved. -/
theorem degenerate_kernel_regression [DecidableEq S] :
    StochasticEconomy.Stochastic (fun s s' : S => if s = s' then (1 : ℝ) else 0)
      ∧ ∀ (f : S → ℝ) (s : S),
        StochasticEconomy.expect (fun s s' : S => if s = s' then (1 : ℝ) else 0)
          f s = f s := by
  refine ⟨⟨fun s s' => by by_cases h : s = s' <;> simp [h],
    fun s => by simp⟩, fun f s => ?_⟩
  unfold StochasticEconomy.expect
  rw [Finset.sum_eq_single s]
  · simp
  · intro s' _ hs'
    simp [Ne.symm hs']
  · simp

#print axioms StochasticFiniteCRRA.degenerate_kernel_regression

/-- The witness economy: two states, kernel constantly `1/2`, one
household type, curvature `σ = 2`, taste `θ = 1/4`, endowment `2` in
both states, cap `M = 5`, floor `qmin = 1/4`, shifted CRRA utility
with equal state weights. Numbers frozen at design time. -/
def witnessEconomy : Economy (Fin 2) (Fin 1) where
  P := fun _ _ => 1 / 2
  hP := ⟨fun _ _ => by norm_num, fun s => by
    rw [Fin.sum_univ_two]; norm_num⟩
  σ := fun _ => 2
  θ := fun _ => 1 / 4
  ω := fun _ _ => 2
  U := fun _ => crraUtility 2 (fun _ => 1 / 2)
  M := 5
  qmin := 1 / 4

#print axioms StochasticFiniteCRRA.witnessEconomy

/-- **Non-vacuity witness.** Every hypothesis of the main theorem
holds for `witnessEconomy`, discharged field by field; the main
theorem applies; and explicitly, at uniform prices `q = (1/2, 1/2)`
— inside the truncated domain, floor `1/4` not binding — the
endowment bundle itself is demanded and aggregate excess demand is
exactly zero. Nothing in the main theorem is vacuous. -/
theorem crra_witness :
    Valid witnessEconomy
      ∧ (∃ q : ↥(MaximumTheorem.simplex (Fin 2)),
          ∃ x ∈ aggregateExcessDemand witnessEconomy q,
            (∀ s, x s ≤ 0)
              ∧ ((∀ s, witnessEconomy.qmin < q.1 s)
                ∨ (∃ s, q.1 s ≤ witnessEconomy.qmin)))
      ∧ (fun _ => (1 / 2 : ℝ)) ∈ StatePriceDomain (S := Fin 2) (1 / 4)
      ∧ (0 : Fin 2 → ℝ) ∈ aggregateExcessDemand witnessEconomy
          ⟨fun _ => 1 / 2, ⟨fun _ => by norm_num, by
            rw [Fin.sum_univ_two]; norm_num⟩⟩ := by
  have hV : Valid witnessEconomy :=
    { hσ := fun _ => by show (0 : ℝ) < 2; norm_num
      hθ0 := fun _ => by show (0 : ℝ) < 1 / 4; norm_num
      hθ1 := fun _ => by show (1 : ℝ) / 4 < 1; norm_num
      hω := fun _ _ => by show (0 : ℝ) < 2; norm_num
      hM := by show (0 : ℝ) ≤ 5; norm_num
      hqmin := by show (0 : ℝ) < 1 / 4; norm_num
      hUcont := fun _ => crraUtility_continuous 2 (fun _ => 1 / 2)
      hUq := fun _ q => crraUtility_quasiconcaveOn_budget (σ := 2)
        (w := fun _ => 1 / 2) (by norm_num)
        (fun _ => by norm_num) 5 (fun _ => 2) q }
  refine ⟨hV, stochastic_crra_equilibrium_exists hV, ?_, ?_⟩
  · refine ⟨⟨fun _ => by norm_num, by
      rw [Fin.sum_univ_two]; norm_num⟩, fun s => by norm_num⟩
  · -- the endowment bundle is demanded at uniform prices
    have hutil : ∀ c : Fin 2 → ℝ, (∀ s, 0 ≤ c s) →
        crraUtility 2 (fun _ => (1 / 2 : ℝ)) c
          = -(1 / 2) * (1 / (c 0 + 1) + 1 / (c 1 + 1)) := by
      intro c hc
      have hterm : ∀ s : Fin 2,
          (1 / 2 : ℝ) * OwnershipCRRA.utility 2 (max (c s + 1) (1 / 2))
            = -(1 / 2) * (1 / (c s + 1)) := by
        intro s
        rw [max_eq_left (by linarith [hc s] : (1 : ℝ) / 2 ≤ c s + 1)]
        unfold OwnershipCRRA.utility
        rw [ite_eq_right (by norm_num : (2 : ℝ) ≠ 1),
          show (1 : ℝ) - 2 = -1 by norm_num, Real.rpow_neg_one]
        field_simp [show c s + 1 ≠ 0 by linarith [hc s]]
      unfold crraUtility
      rw [Fin.sum_univ_two, hterm 0, hterm 1]
      ring
    refine ⟨fun _ _ => 2, fun i => ?_, ?_⟩
    · refine ⟨⟨fun s => ⟨by norm_num, by show (2 : ℝ) ≤ 5; norm_num⟩, ?_⟩, ?_⟩
      · show MaximumTheorem.val (fun _ => 1 / 2) (fun _ => (2 : ℝ))
          ≤ MaximumTheorem.val (fun _ => 1 / 2) (fun _ => 2)
        exact le_rfl
      · intro y hy
        have hy0 : 0 ≤ y 0 := (hy.1 0).1
        have hy1 : 0 ≤ y 1 := (hy.1 1).1
        have hbudget : y 0 + y 1 ≤ 4 := by
          have h := hy.2
          unfold MaximumTheorem.val at h
          rw [Fin.sum_univ_two] at h
          have hω : witnessEconomy.ω i = fun _ => (2 : ℝ) := rfl
          rw [hω] at h
          norm_num at h
          linarith
        have hfrac : (2 : ℝ) / 3 ≤ 1 / (y 0 + 1) + 1 / (y 1 + 1) := by
          have hpos0 : (0 : ℝ) < y 0 + 1 := by linarith
          have hpos1 : (0 : ℝ) < y 1 + 1 := by linarith
          rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 3)]
          have hkey : (2 : ℝ) ≤
              3 * (1 / (y 0 + 1) + 1 / (y 1 + 1)) := by
            have hsumfrac : (1 : ℝ) / (y 0 + 1) + 1 / (y 1 + 1)
                = (y 0 + y 1 + 2) / ((y 0 + 1) * (y 1 + 1)) := by
              field_simp
              ring
            rw [hsumfrac, ← mul_div_assoc, le_div_iff₀ (mul_pos hpos0 hpos1)]
            nlinarith [sq_nonneg (y 0 - y 1), mul_nonneg hy0 hy1,
              mul_nonneg (sub_nonneg.mpr hbudget) (add_nonneg hy0 hy1),
              hbudget, hy0, hy1]
          linarith [hkey]
        have hUy := hutil y (fun s => (hy.1 s).1)
        have hUc := hutil (fun _ => (2 : ℝ)) (fun _ => by norm_num)
        have hUeq : witnessEconomy.U i
            = crraUtility 2 (fun _ => (1 / 2 : ℝ)) := rfl
        show witnessEconomy.U i y
          ≤ witnessEconomy.U i (fun _ => (2 : ℝ))
        rw [hUeq, hUy, hUc]
        have hrhs : -(1 / 2 : ℝ) * (1 / ((2 : ℝ) + 1) + 1 / ((2 : ℝ) + 1))
            = -(1 / 2) * (2 / 3) := by norm_num
        rw [hrhs]
        linarith [hfrac]
    · funext s
      have hωs : ∀ j t, witnessEconomy.ω j t = 2 := fun j t => rfl
      simp only [Pi.sub_apply, Fin.sum_univ_one,
        Pi.zero_apply, hωs]
      norm_num

#print axioms StochasticFiniteCRRA.crra_witness

end StochasticFiniteCRRA

end
