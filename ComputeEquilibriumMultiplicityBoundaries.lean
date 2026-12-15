/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import ComputeAugmentedProduction
import StationaryProductiveComputePath
import StationaryPartialDepreciationComputeGE
import LongRunComputeIndustryEquilibrium
import TiedBottleneckRentAllocation
import CostBasedComputeDispatch
import ComputeOperatorEntryExit
import StateContingentComputeClaims
import IncompleteMarketsComputeGE
import HouseholdComputeDemand
import CRRAOverlapSaving
import DomainAtlas
import ForwardValuation
import StationaryDistributionComputeGE
import ManySaverUnique
import ManySaverBoundary

open scoped BoundedContinuousFunction

/-!
# Equilibrium multiplicity and identification boundaries (Stage 1245)

**Results.** Three questions the programme has so far run together
are separated: what is unique, what is multiple, and what is
identified from named observables. Identification here is exact
fibre computation inside the model — the identified set at an
observable value is the fibre of the observables map — not
econometric sampling theory, which is not claimed.

* `fibre_characterisation`: the generic formalism. An element lies
  in its own identified set, every element of an identified set
  shares the observable, and a parameter is identified at a point
  exactly when its identified set there is a subsingleton. The
  observable list is a supplied modelling choice: aggregates only
  versus aggregates plus splits changes every conclusion, which is
  itself proved below (`multiplicity_not_identification_failure`).
* `aggregates_unique_splits_free`: stationary aggregates are unique
  in both the full-depreciation form (Stage 1175
  `stationary_unique`) and the partial-depreciation form (Stage
  1184 `stationary_unique_aggregates`); long-run price and total
  capacity are pinned (Stage 1163 `long_run_aggregate_unique`).
  Against that, the tied-rent split ranges over a whole segment
  inside one identified set at aggregate rent observables (Stage
  1160 `tied_split_not_pinned`, with the total pinned by
  `tied_equilibria_characterised`), a tied dispatch swap stays in
  one identified set at cost observables (Stage 1154
  `ties_not_pinned`), the active set is not pinned (Stage 1157
  `active_set_not_pinned`), and the ownership split is not pinned
  on the boundary regime (Stage 964 form `ManySaverBoundary.not_unique`).
  The fibre is computed, not merely shown nonempty.
* `state_price_identified_set`: state prices consistent with given
  traded-claim prices form exactly the affine fibre
  `ψ + {η | ∀ j, priceOf η (d j) = 0}` (Stage 1197
  `state_prices_not_unique_incomplete`, promoted from inclusion to
  fibre equality), with the positive part described by intersecting
  with positivity. A spanned claim's price is nevertheless
  determined by traded prices alone (Stage 1197
  `span_characterisation`). In the two-state exhibit the untraded
  claim's price ranges over exactly the open interval `(0, 1)`
  over positive state prices pricing the constant claim at one;
  the exhibited values `1/2` and `1/4` are interior points of that
  range, so the identification failure is priced, not just
  exhibited. Stage 1200 `price_indeterminacy_real` is cited in its
  statement form for the unspanned leg. (The two `Mset`
  definitions in the incomplete-markets modules are distinct
  objects in distinct namespaces; neither is used here, so no
  identification is smuggled in through a name collision.)
* `parameter_identification_boundary`: parameter by parameter.
  The expenditure share identifies the taste share `θ` exactly
  (Stage 1172 `theta_endogenous_share`): every interior share is
  rationalised by setting taste equal to it, which is
  rationalisation, not non-identification — the correction is
  flagged in the stage note. What the demand level alone does not
  identify is the joint triple `(θ, p, e)`, exhibited by a scaling
  fibre. Stationary intensity identifies the saving share,
  productivity and depreciation separately, each under its strict
  monotonicity (Stage 1018 form `DomainAtlas.ks_strictMono_s`,
  `ks_strictMono_A`, `ks_strictAnti_delta`), but joint
  identification from the one aggregate observable fails: the
  level set contains a scaling curve. The saving rate identifies
  the return where Stage 1108 form
  `CRRAOverlapSaving.srate_injective` applies.
* `multiplicity_regressions`: on the boundary regime
  (`γ = 0 ∨ lam = 1`) with equal saving weights every simplex
  share vector is a fixed ownership distribution, so the fixed set
  is the whole simplex; in the interior (`0 < γ`, `lam < 1`,
  positive weights) the fixed distribution is unique
  (`ManySaverUnique.unique`). Forward value is unique for
  `β < 1` (`ForwardValuation.value_unique`) and not unique for
  `β ≥ 1` (`ForwardValuation.beta_ge_one_not_unique`, in the
  pointwise `Solves` form — the bounded-fixed-point and pointwise
  forms are kept distinct). Stationary laws form a mixture segment
  with affine means (Stage 1195 `mixture_stationary`), and two
  stationary laws of one kernel can carry different aggregate
  means with no ergodic regime (Stage 1195
  `stationary_not_unique_not_convergent`): ergodicity is supplied,
  never derived, so stationary-law identification is conditional
  on the supplied regime.
* `multiplicity_not_identification_failure` (NEGATIVE): exhibited
  multiple equilibria — the tied-rent endpoints — are
  distinguished by split-level observables. Multiplicity with rich
  observables is not an identification problem; identification
  failure is a property of the chosen observable list.
* `identification_not_existence` (NEGATIVE): identified parameters
  carry no equilibrium conclusion, and existence carries no
  identification conclusion. Identification is a property of the
  observables map; existence is a fixed-point property. Neither
  implies the other, exhibited in both directions.

**Built on.** Stage 1175 (`stationary_unique`), Stage 1184
(`stationary_unique_aggregates`, `distribution_leg` in prose),
Stage 1163 (`long_run_aggregate_unique`,
`long_run_exists_symmetric` in prose), Stage 1160
(`tied_equilibria_characterised`, `tied_split_not_pinned`,
`TieSet` in prose), Stage 1154 (`ties_not_pinned`,
`dispatch_unique_of_distinct_costs` in prose), Stage 1157
(`active_set_not_pinned`), Stage 1197
(`state_prices_not_unique_incomplete`, `span_characterisation`),
Stage 1200 (`price_indeterminacy_real`), Stage 1172
(`theta_endogenous_share`), the saving-rate and stationary
intensity monotonicity results, Stage 1195 (`mixture_stationary`,
`stationary_not_unique_not_convergent`), and the many-saver
boundary/interior ownership results. Stage 1244
`FiniteHorizonComputeEquilibriumExistence` is not yet landed, so
the formalism is stated over an abstract equilibrium type with a
supplied observables map and instantiated at the landed aggregate
and split results; it slots onto the Stage 1244 equilibrium type
without restatement once that stage lands.

**Status: PARTIAL.** Exact in-model fibres and identification
boundaries at the landed results. No sampling or statistical
identification, no estimator, no claim that the aggregate
observable list is the empirically available one, and no new
multiplicity example in the CES/log/overlap families, whose
catalogue already exists.

**Not claimed.** Any number about a real economy.
-/

namespace ComputeEquilibriumMultiplicityBoundaries

open scoped BigOperators
open Finset

variable {ι J S I : Type*} [Fintype ι] [Fintype J] [Fintype S]
  [Fintype I]

/-- Aggregate observables of an equilibrium: the goods-capital,
compute-capital and price paths. The list is a supplied modelling
choice; split-level observables are a different, richer list. -/
def observables {α : Type*}
    (agg : α → (ℕ → ℝ) × (ℕ → ℝ) × (ℕ → ℝ)) (eq : α) :
    (ℕ → ℝ) × (ℕ → ℝ) × (ℕ → ℝ) :=
  agg eq

/-- The identified set at an observable value: the fibre of the
observables map over that value. -/
def IdentifiedSet {α β : Type*} (obs : α → β) (o : β) : Set α :=
  {a | obs a = o}

/-- A parameter value is identified from the observables map `f`
when no other parameter value produces the same observables. -/
def ParameterIdentified {P O : Type*} (f : P → O) (p₀ : P) : Prop :=
  ∀ p, f p = f p₀ → p = p₀

/-- **The fibre formalism.** Every element lies in its own
identified set, identified-set membership is exactly sharing the
observable, and parameter identification at a point is exactly the
identified set there being a subsingleton. -/
theorem fibre_characterisation {α β P O : Type*} (obs : α → β)
    (f : P → O) (a : α) (p₀ : P) :
    a ∈ IdentifiedSet obs (obs a) ∧
    (∀ b, b ∈ IdentifiedSet obs (obs a) ↔ obs b = obs a) ∧
    (ParameterIdentified f p₀ ↔
      ∀ p ∈ IdentifiedSet f (f p₀), p = p₀) := by
  refine ⟨rfl, fun b => Iff.rfl, ?_⟩
  constructor
  · intro h p hp
    exact h p hp
  · intro h p hp
    exact h p hp

/-- **Aggregates unique, splits free.** Stationary aggregates are
unique in the full- and partial-depreciation forms and long-run
price and total capacity are pinned, while the tied-rent split
ranges over a segment inside one identified set, a tied dispatch
swap stays inside one cost fibre, the active set is not pinned,
and the boundary ownership split is not pinned. -/
theorem aggregates_unique_splits_free :
    (∀ (A α β γ uc K C K' C' : ℝ), 0 < A → 0 < α → 0 < β →
      0 < γ → γ < 1 → α + γ < 1 → 0 < uc → 0 < K → 0 < C →
      0 < K' → 0 < C' →
      uc * C = γ * ComputeAugmentedProduction.Y A α γ K 1 C →
      K = α * β * (1 - γ) * ComputeAugmentedProduction.Y A α γ K 1 C →
      uc * C' = γ * ComputeAugmentedProduction.Y A α γ K' 1 C' →
      K' = α * β * (1 - γ)
        * ComputeAugmentedProduction.Y A α γ K' 1 C' →
      K = K' ∧ C = C') ∧
    (∀ (A α γ uc β δ K C K' C' : ℝ), 0 < A → 0 < α → 0 < γ →
      γ < 1 → α + γ < 1 → 0 < β → β < 1 → 0 < δ → δ < 1 →
      0 < uc → 0 < K → 0 < C → 0 < K' → 0 < C' →
      uc * C = γ * ComputeAugmentedProduction.Y A α γ K 1 C →
      K = StationaryPartialDepreciationComputeGE.kappa α β δ
        * ComputeAugmentedProduction.Y A α γ K 1 C →
      uc * C' = γ * ComputeAugmentedProduction.Y A α γ K' 1 C' →
      K' = StationaryPartialDepreciationComputeGE.kappa α β δ
        * ComputeAugmentedProduction.Y A α γ K' 1 C' →
      K = K' ∧ C = C') ∧
    (∀ {c₀ u₀ M δc : ℝ} {a : J → ι → ℝ} {X : ι → ℝ}
      (E E' : LongRunComputeIndustryEquilibrium.LongRunEq
        (fun _ => c₀) (fun _ => u₀) a X M δc),
      (∃ j, E.cap j ≠ 0) → (∃ j, E'.cap j ≠ 0) →
      E.p = E'.p ∧ ∑ j, E.cap j = ∑ j, E'.cap j) ∧
    (∀ [DecidableEq ι] {X : ι → ℝ} {M Q₀ : ℝ} {k₁ k₂ : ι},
      0 < M → 0 < Q₀ → (∀ k, Q₀ ≤ X k) → X k₁ = Q₀ → X k₂ = Q₀ →
      k₁ ≠ k₂ →
      ∃ w₁ w₂ : ι → ℝ, w₁ ≠ w₂ ∧
        (∀ t : ℝ, 0 ≤ t → t ≤ 1 →
          (fun k => t * w₁ k + (1 - t) * w₂ k) ∈
            IdentifiedSet (fun w : ι → ℝ => ∑ k, w k) (M / Q₀)) ∧
        ∀ t : ℝ, 0 ≤ t → t ≤ 1 →
          GridCapacityInvestment.ShortRun X M (M / Q₀) Q₀
            (fun k => t * w₁ k + (1 - t) * w₂ k)) ∧
    (∀ {c cap : J → ℝ} {a : J → ι → ℝ} {X : ι → ℝ} {D : ℝ}
      {x : J → ℝ} {i j : J} {ε lam : ℝ},
      i ≠ j → c i = c j → a i = a j →
      CostBasedComputeDispatch.FeasibleDispatch cap a X D x →
      CostBasedComputeDispatch.MeritOrder c cap x lam →
      x i + ε ≤ cap i → ε ≤ x j → 0 < ε →
      ∃ x' : J → ℝ, x' ≠ x ∧
        CostBasedComputeDispatch.FeasibleDispatch cap a X D x' ∧
        x' ∈ IdentifiedSet (CostBasedComputeDispatch.dispatchCost c)
          (CostBasedComputeDispatch.dispatchCost c x)) ∧
    (∃ A A' : Finset (Fin 2), A ≠ A' ∧
      (∃ x : Fin 2 → ℝ,
        ComputeOperatorEntryExit.EntryEq (fun _ => 1) (fun _ => 1)
          (fun _ => 0) (fun _ => 0)
          (fun (_ : Fin 2) (_ : Fin 1) => (0 : ℝ))
          (fun _ : Fin 1 => (0 : ℝ)) 1 1 A 1 1 x) ∧
      (∃ x : Fin 2 → ℝ,
        ComputeOperatorEntryExit.EntryEq (fun _ => 1) (fun _ => 1)
          (fun _ => 0) (fun _ => 0)
          (fun (_ : Fin 2) (_ : Fin 1) => (0 : ℝ))
          (fun _ : Fin 1 => (0 : ℝ)) 1 1 A' 1 1 x)) ∧
    (∀ [DecidableEq I] (γ lam : ℝ) (κ : I → ℝ),
      (∀ i, 0 < κ i) → 1 + γ ≠ 0 → (γ = 0 ∨ lam = 1) →
      ∀ k l : I, k ≠ l →
      ∃ s s' : I → ℝ, VotedOwnership.Simplex s ∧
        VotedOwnership.Simplex s' ∧
        ConstrainedShares.stepK γ lam κ s = s ∧
        ConstrainedShares.stepK γ lam κ s' = s' ∧ s ≠ s') := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro A α β γ uc K C K' C' hA hα hβ hγ hγ1 hαγ huc hK hC hK'
      hC' hbill hKeq hbill' hKeq'
    obtain ⟨h1, h2⟩ := StationaryProductiveComputePath.stationary_unique
      A α β γ uc K C hA hα hβ hγ hγ1 hαγ huc hK hC hbill hKeq
    obtain ⟨h3, h4⟩ := StationaryProductiveComputePath.stationary_unique
      A α β γ uc K' C' hA hα hβ hγ hγ1 hαγ huc hK' hC' hbill' hKeq'
    exact ⟨h1.trans h3.symm, h2.trans h4.symm⟩
  · intro A α γ uc β δ K C K' C' hA hα hγ hγ1 hαγ hβ hβ1 hδ hδ1
      huc hK hC hK' hC' hbill hKeq hbill' hKeq'
    obtain ⟨h1, h2⟩ :=
      StationaryPartialDepreciationComputeGE.stationary_unique_aggregates
        A α γ uc β δ K C hA hα hγ hγ1 hαγ hβ hβ1 hδ hδ1 huc hK hC
        hbill hKeq
    obtain ⟨h3, h4⟩ :=
      StationaryPartialDepreciationComputeGE.stationary_unique_aggregates
        A α γ uc β δ K' C' hA hα hγ hγ1 hαγ hβ hβ1 hδ hδ1 huc hK'
        hC' hbill' hKeq'
    exact ⟨h1.trans h3.symm, h2.trans h4.symm⟩
  · intro c₀ u₀ M δc a X E E' hact hact'
    classical
    obtain ⟨hp, hsum⟩ :=
      LongRunComputeIndustryEquilibrium.long_run_aggregate_unique
        (a := a) (X := X) (M := M) (δc := δc) E hact
    obtain ⟨hp', hsum'⟩ :=
      LongRunComputeIndustryEquilibrium.long_run_aggregate_unique
        (a := a) (X := X) (M := M) (δc := δc) E' hact'
    exact ⟨hp.trans hp'.symm, hsum.trans hsum'.symm⟩
  · intro inst X M Q₀ k₁ k₂ hM hQ hmin hk₁ hk₂ hne
    obtain ⟨hSR₁, hSR₂, hne', hseg⟩ :=
      TiedBottleneckRentAllocation.tied_split_not_pinned
        (X := X) hM hQ hmin hk₁ hk₂ hne
    refine ⟨Function.update 0 k₁ (M / Q₀),
      Function.update 0 k₂ (M / Q₀), hne', ?_, hseg⟩
    intro t ht0 ht1
    have hSR := hseg t ht0 ht1
    have hchar :=
      (TiedBottleneckRentAllocation.tied_equilibria_characterised
        (X := X) hM hQ hmin ⟨k₁, hk₁⟩).mp hSR
    exact hchar.2.2.2.2
  · intro c cap a X D x i j ε lam hij hcost ha hfeas hx hi hj hε
    classical
    have htie := CostBasedComputeDispatch.ties_not_pinned
      (c := c) (cap := cap) (a := a) (X := X) (D := D) (x := x)
      (i := i) (j := j) (ε := ε) (lam := lam)
      hij hcost ha hfeas hx hi hj hε
    dsimp only at htie
    obtain ⟨hne', hfeas', hcost', -⟩ := htie
    exact ⟨Function.update (Function.update x i (x i + ε)) j
      (x j - ε), hne', hfeas', hcost'⟩
  · exact ComputeOperatorEntryExit.active_set_not_pinned
  · intro inst γ lam κ hκ hb h k l hkl
    exact ManySaverBoundary.not_unique γ lam κ hκ hb h k l hkl

/-- **The state-price identified set is exactly the affine fibre.**
Consistency with traded-claim prices determines state prices only
up to perturbations pricing every traded claim at zero; spanned
claims are nevertheless priced by traded prices alone; and in the
two-state exhibit the untraded claim's price ranges over exactly
`(0, 1)`. -/
theorem state_price_identified_set :
    (∀ (d : J → StateContingentComputeClaims.Claim S) (ψ : S → ℝ),
      IdentifiedSet
          (fun φ : S → ℝ => fun j =>
            StateContingentComputeClaims.priceOf φ (d j))
          (fun j => StateContingentComputeClaims.priceOf ψ (d j))
        = {φ | ∃ η : S → ℝ,
            (∀ j, StateContingentComputeClaims.priceOf η (d j) = 0) ∧
            φ = fun s => ψ s + η s}) ∧
    (∀ (d : J → StateContingentComputeClaims.Claim S) (ψ : S → ℝ),
      {φ ∈ IdentifiedSet
          (fun φ : S → ℝ => fun j =>
            StateContingentComputeClaims.priceOf φ (d j))
          (fun j => StateContingentComputeClaims.priceOf ψ (d j)) |
        ∀ s, 0 < φ s}
        = {φ | (∃ η : S → ℝ,
            (∀ j, StateContingentComputeClaims.priceOf η (d j) = 0) ∧
            φ = fun s => ψ s + η s) ∧ ∀ s, 0 < φ s}) ∧
    (∀ (d : J → StateContingentComputeClaims.Claim S)
      (ψ φ : S → ℝ) (θ : J → ℝ),
      (∀ j, StateContingentComputeClaims.priceOf ψ (d j)
        = StateContingentComputeClaims.priceOf φ (d j)) →
      StateContingentComputeClaims.priceOf ψ
          (fun s => IncompleteNegishi.pay d θ s)
        = StateContingentComputeClaims.priceOf φ
          (fun s => IncompleteNegishi.pay d θ s)) ∧
    ((fun s => if s = (0 : Fin 2) then (1 : ℝ) else 0)
        ∉ StateContingentComputeClaims.Span
          (fun _ _ => (1 : ℝ) : Fin 1 →
            StateContingentComputeClaims.Claim (Fin 2))) ∧
    {y : ℝ | ∃ φ : Fin 2 → ℝ, (∀ s, 0 < φ s) ∧
        StateContingentComputeClaims.priceOf φ
          (fun _ => (1 : ℝ) : StateContingentComputeClaims.Claim
            (Fin 2)) = 1 ∧
        y = StateContingentComputeClaims.priceOf φ
          (fun s => if s = (0 : Fin 2) then (1 : ℝ) else 0 :
            StateContingentComputeClaims.Claim (Fin 2))}
      = Set.Ioo 0 1 := by
  obtain ⟨hpert, -, -, -, -, -, -, -⟩ :=
    StateContingentComputeClaims.state_prices_not_unique_incomplete
      (S := S) (J := J)
  have hfibre : ∀ (d : J → StateContingentComputeClaims.Claim S)
      (ψ : S → ℝ),
      IdentifiedSet
          (fun φ : S → ℝ => fun j =>
            StateContingentComputeClaims.priceOf φ (d j))
          (fun j => StateContingentComputeClaims.priceOf ψ (d j))
        = {φ | ∃ η : S → ℝ,
            (∀ j, StateContingentComputeClaims.priceOf η (d j) = 0) ∧
            φ = fun s => ψ s + η s} := by
    intro d ψ
    ext φ
    constructor
    · intro hφ
      refine ⟨fun s => φ s - ψ s, ?_, ?_⟩
      · intro j
        have hj := congrFun hφ j
        unfold StateContingentComputeClaims.priceOf at hj ⊢
        have : (∑ s, (φ s - ψ s) * d j s)
            = ∑ s, (φ s * d j s - ψ s * d j s) :=
          Finset.sum_congr rfl fun s _ => by ring
        rw [this, Finset.sum_sub_distrib]
        linarith [hj]
      · funext s
        simp
    · rintro ⟨η, hη, rfl⟩
      funext j
      exact hpert d ψ η hη j
  refine ⟨hfibre, ?_, ?_, ?_, ?_⟩
  · intro d ψ
    rw [hfibre d ψ]
    rfl
  · intro d ψ φ θ htraded
    obtain ⟨-, -, hprice, -⟩ :=
      StateContingentComputeClaims.span_characterisation
        (S := S) (J := J) d
        (fun s => IncompleteNegishi.pay d θ s)
    rw [hprice ψ θ, hprice φ θ]
    exact Finset.sum_congr rfl fun j _ => by rw [htraded j]
  · exact (IncompleteMarketsComputeGE.price_indeterminacy_real
      (S := Fin 2) (J := Fin 1)).2
  · ext y
    constructor
    · rintro ⟨φ, hpos, hone, rfl⟩
      have hsum : φ 0 + φ 1 = 1 := by
        have h := hone
        unfold StateContingentComputeClaims.priceOf at h
        rw [Fin.sum_univ_two] at h
        simpa using h
      have hy : StateContingentComputeClaims.priceOf φ
          (fun s => if s = (0 : Fin 2) then (1 : ℝ) else 0 :
            StateContingentComputeClaims.Claim (Fin 2)) = φ 0 := by
        unfold StateContingentComputeClaims.priceOf
        rw [Fin.sum_univ_two]
        norm_num
      rw [hy]
      constructor
      · exact hpos 0
      · have h1 := hpos 1
        linarith
    · intro hy
      refine ⟨![y, 1 - y], ?_, ?_, ?_⟩
      · intro s
        fin_cases s
        · show (0 : ℝ) < y
          exact hy.1
        · show (0 : ℝ) < 1 - y
          linarith [hy.2]
      · unfold StateContingentComputeClaims.priceOf
        rw [Fin.sum_univ_two]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.head_cons, mul_one]
        ring
      · unfold StateContingentComputeClaims.priceOf
        rw [Fin.sum_univ_two]
        norm_num

/-- **The parameter identification boundary.** The expenditure
share identifies taste exactly; the demand level does not identify
the joint triple; stationary intensity identifies each parameter
separately under strict monotonicity but not jointly; the saving
rate identifies the return where it is injective. -/
theorem parameter_identification_boundary :
    (∀ {p e θ : ℝ}, 0 < p → 0 < e →
      ParameterIdentified
        (fun t : ℝ => p * HouseholdComputeDemand.computeDemand t p e
          / e) θ ∧
      ∀ s : ℝ, 0 < s → s < 1 →
        p * HouseholdComputeDemand.computeDemand s p e / e = s) ∧
    (¬ ParameterIdentified
      (fun q : ℝ × ℝ × ℝ =>
        HouseholdComputeDemand.computeDemand q.1 q.2.1 q.2.2)
      (1, 1, 1)) ∧
    (∀ {A α δ s₁ s₂ : ℝ}, α < 1 → 0 < A → 0 < δ → 0 < s₁ →
      0 < s₂ → LabourTransition.ks A α s₁ δ
        = LabourTransition.ks A α s₂ δ → s₁ = s₂) ∧
    (∀ {α δ s A₁ A₂ : ℝ}, α < 1 → 0 < s → 0 < δ → 0 < A₁ →
      0 < A₂ → LabourTransition.ks A₁ α s δ
        = LabourTransition.ks A₂ α s δ → A₁ = A₂) ∧
    (∀ {A α s δ₁ δ₂ : ℝ}, α < 1 → 0 < A → 0 < s → 0 < δ₁ →
      0 < δ₂ → LabourTransition.ks A α s δ₁
        = LabourTransition.ks A α s δ₂ → δ₁ = δ₂) ∧
    (∀ {A α s δ : ℝ}, LabourTransition.ks (2 * A) α (s / 2) δ
      = LabourTransition.ks A α s δ) ∧
    (∀ {ρ β m₁ m₂ : ℝ}, ρ < 1 → ρ ≠ 0 → 0 < β → 0 < m₁ →
      0 < m₂ → CRRAOverlapSaving.srate ρ β m₁
        = CRRAOverlapSaving.srate ρ β m₂ → m₁ = m₂) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro p e θ hp he
    obtain ⟨hshare, hrationalise⟩ :=
      HouseholdComputeDemand.theta_endogenous_share
        (θ := θ) (p := p) (e := e) hp he
    refine ⟨?_, hrationalise⟩
    intro t ht
    have ht' := (HouseholdComputeDemand.theta_endogenous_share
      (θ := t) (p := p) (e := e) hp he).1
    change p * HouseholdComputeDemand.computeDemand t p e / e
        = p * HouseholdComputeDemand.computeDemand θ p e / e at ht
    rw [ht', hshare] at ht
    exact ht
  · intro h
    have hEq := h (2, 2, 1) (by
      unfold HouseholdComputeDemand.computeDemand
      norm_num)
    exact absurd (congrArg Prod.fst hEq) (by norm_num)
  · intro A α δ s₁ s₂ hα hA hδ hs₁ hs₂ hEq
    rcases lt_trichotomy s₁ s₂ with h | h | h
    · exact absurd hEq (ne_of_lt
        (DomainAtlas.ks_strictMono_s hα hA hδ hs₁ h))
    · exact h
    · exact absurd hEq.symm (ne_of_lt
        (DomainAtlas.ks_strictMono_s hα hA hδ hs₂ h))
  · intro α δ s A₁ A₂ hα hs hδ hA₁ hA₂ hEq
    rcases lt_trichotomy A₁ A₂ with h | h | h
    · exact absurd hEq (ne_of_lt
        (DomainAtlas.ks_strictMono_A hα hs hδ hA₁ h))
    · exact h
    · exact absurd hEq.symm (ne_of_lt
        (DomainAtlas.ks_strictMono_A hα hs hδ hA₂ h))
  · intro A α s δ₁ δ₂ hα hA hs hδ₁ hδ₂ hEq
    rcases lt_trichotomy δ₁ δ₂ with h | h | h
    · exact absurd hEq.symm (ne_of_lt
        (DomainAtlas.ks_strictAnti_delta hα hA hs hδ₁ h))
    · exact h
    · exact absurd hEq (ne_of_lt
        (DomainAtlas.ks_strictAnti_delta hα hA hs hδ₂ h))
  · intro A α s δ
    unfold LabourTransition.ks
    rw [show s / 2 * (2 * A) / δ = s * A / δ by ring]
  · intro ρ β m₁ m₂ hρ1 hρ0 hβ hm₁ hm₂ hEq
    by_contra hne
    exact CRRAOverlapSaving.srate_injective hρ1 hρ0 hβ hm₁ hm₂ hne hEq

/-- **Multiplicity regressions.** Boundary ownership fixed set is
the whole simplex, interior fixed distribution is unique, forward
value is unique exactly in the discounting regime, and stationary
laws form a mixture segment whose means move affinely, with
ergodicity supplied rather than derived. -/
theorem multiplicity_regressions :
    (∀ [DecidableEq I] (γ lam c : ℝ), 0 < c → 1 + γ ≠ 0 →
      (γ = 0 ∨ lam = 1) →
      {s : I → ℝ | VotedOwnership.Simplex s ∧
          ConstrainedShares.stepK γ lam (fun _ => c) s = s}
        = {s : I → ℝ | VotedOwnership.Simplex s}) ∧
    (∀ [Nonempty I] (γ lam : ℝ) (κ : I → ℝ), 0 < γ → 0 ≤ lam →
      lam < 1 → (∀ i, 0 < κ i) →
      ∀ s s' : I → ℝ, VotedOwnership.Simplex s →
        VotedOwnership.Simplex s' →
        ConstrainedShares.stepK γ lam κ s = s →
        ConstrainedShares.stepK γ lam κ s' = s' → s = s') ∧
    (∀ {β : ℝ}, 0 ≤ β → β < 1 → ∀ (d v v' : ℕ →ᵇ ℝ),
      ForwardValuation.T β d v = v →
      ForwardValuation.T β d v' = v' → v = v') ∧
    (∀ {β : ℝ}, 1 ≤ β →
      ForwardValuation.Solves β (fun _ => 0) (fun _ => 0) ∧
      ForwardValuation.Solves β (fun _ => 0) (fun t => β⁻¹ ^ t) ∧
      (fun t : ℕ => β⁻¹ ^ t) ≠ fun _ => 0) ∧
    (∀ (P : S → S → ℝ) (μ ν : S → ℝ),
      MarkovStationary.Law μ → MarkovStationary.Law ν →
      InvariantLaws.Stationary P μ → InvariantLaws.Stationary P ν →
      ∀ (a : ℝ), 0 ≤ a → a ≤ 1 → ∀ f : S → ℝ,
      MarkovStationary.Law (fun s => a * μ s + (1 - a) * ν s) ∧
      InvariantLaws.Stationary P (fun s => a * μ s + (1 - a) * ν s) ∧
      StationaryDistributionComputeGE.StationaryAggregates
          (fun s => a * μ s + (1 - a) * ν s) f
        = a * StationaryDistributionComputeGE.StationaryAggregates μ f
          + (1 - a)
            * StationaryDistributionComputeGE.StationaryAggregates
              ν f) ∧
    (∃ (P : Fin 2 → Fin 2 → ℝ) (μ ν f : Fin 2 → ℝ),
      MarkovStationary.Law μ ∧ InvariantLaws.Stationary P μ ∧
      MarkovStationary.Law ν ∧ InvariantLaws.Stationary P ν ∧
      StationaryDistributionComputeGE.StationaryAggregates μ f = 0 ∧
      StationaryDistributionComputeGE.StationaryAggregates ν f = 1 ∧
      ¬ StationaryDistributionComputeGE.ErgodicRegime P) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro inst γ lam c hc hb h
    ext s
    constructor
    · rintro ⟨hs, -⟩
      exact hs
    · intro hs
      exact ⟨hs, ManySaverBoundary.equal_all_fixed γ lam c hc s hs hb h⟩
  · intro _ γ lam κ hγ hl0 hl1 hκ s s' hs hs' hf hf'
    exact ManySaverUnique.unique γ lam κ s s' hγ hl0 hl1 hκ hs hs'
      hf hf'
  · intro β hβ0 hβ1 d v v' hv hv'
    rw [ForwardValuation.value_unique hβ0 hβ1 d hv,
      ForwardValuation.value_unique hβ0 hβ1 d hv']
  · intro β hβ
    obtain ⟨h1, h2, -, h4⟩ :=
      ForwardValuation.beta_ge_one_not_unique hβ
    exact ⟨h1, h2, h4⟩
  · intro P μ ν hμ hν hμs hνs a ha0 ha1 f
    exact StationaryDistributionComputeGE.mixture_stationary
      P μ ν hμ hν hμs hνs a ha0 ha1 f
  · exact
      StationaryDistributionComputeGE.stationary_not_unique_not_convergent.2

/-- **NEGATIVE: multiplicity is not identification failure.** The
tied-rent endpoints are distinct equilibria with the same
aggregate observable, yet split-level observables distinguish
them: at the identity observables map each identified set is a
singleton. Identification failure is a property of the chosen
observable list, not of multiplicity itself. -/
theorem multiplicity_not_identification_failure :
    ∀ [DecidableEq ι] {X : ι → ℝ} {M Q₀ : ℝ} {k₁ k₂ : ι},
      0 < M → 0 < Q₀ → (∀ k, Q₀ ≤ X k) → X k₁ = Q₀ → X k₂ = Q₀ →
      k₁ ≠ k₂ →
      ∃ w₁ w₂ : ι → ℝ, w₁ ≠ w₂ ∧
        GridCapacityInvestment.ShortRun X M (M / Q₀) Q₀ w₁ ∧
        GridCapacityInvestment.ShortRun X M (M / Q₀) Q₀ w₂ ∧
        (∑ k, w₁ k) = ∑ k, w₂ k ∧
        IdentifiedSet (fun w : ι → ℝ => w) w₁ = {w₁} ∧
        w₂ ∉ IdentifiedSet (fun w : ι → ℝ => w) w₁ ∧
        IdentifiedSet
            (fun w : ι → ℝ => (∑ k, w k, w)) (∑ k, w₁ k, w₁)
          = {w₁} := by
  intro inst X M Q₀ k₁ k₂ hM hQ hmin hk₁ hk₂ hne
  obtain ⟨hSR₁, hSR₂, hne', -⟩ :=
    TiedBottleneckRentAllocation.tied_split_not_pinned
      (X := X) hM hQ hmin hk₁ hk₂ hne
  have hsum₁ :=
    ((TiedBottleneckRentAllocation.tied_equilibria_characterised
      (X := X) hM hQ hmin ⟨k₁, hk₁⟩).mp hSR₁).2.2.2.2
  have hsum₂ :=
    ((TiedBottleneckRentAllocation.tied_equilibria_characterised
      (X := X) hM hQ hmin ⟨k₂, hk₂⟩).mp hSR₂).2.2.2.2
  refine ⟨Function.update 0 k₁ (M / Q₀),
    Function.update 0 k₂ (M / Q₀), hne', hSR₁, hSR₂,
    hsum₁.trans hsum₂.symm, ?_, ?_, ?_⟩
  · ext w
    simp [IdentifiedSet]
  · exact fun h => hne' h.symm
  · ext w
    simp only [IdentifiedSet, Set.mem_setOf_eq, Set.mem_singleton_iff,
      Prod.mk.injEq]
    constructor
    · rintro ⟨-, h⟩
      exact h
    · intro h
      exact ⟨by rw [h], h⟩

/-- **NEGATIVE: identification is not existence.** An observables
map can identify every parameter value while no equilibrium
exists, and an equilibrium can exist at every parameter value
while nothing is identified. The two properties live on different
objects and neither implies the other. -/
theorem identification_not_existence :
    (∃ (f : ℝ → ℝ) (p₀ : ℝ) (Eq : ℝ → Prop),
      ParameterIdentified f p₀ ∧ ¬ ∃ p, Eq p) ∧
    (∃ (f : ℝ → ℝ) (p₀ : ℝ) (Eq : ℝ → Prop),
      (∀ p, Eq p) ∧ ¬ ParameterIdentified f p₀) := by
  constructor
  · exact ⟨fun p => p, 0, fun _ => False,
      fun p hp => hp, fun ⟨p, hp⟩ => hp⟩
  · refine ⟨fun _ => 0, 0, fun _ => True, fun _ => trivial, ?_⟩
    intro h
    have := h 1 rfl
    norm_num at this

end ComputeEquilibriumMultiplicityBoundaries

#print axioms ComputeEquilibriumMultiplicityBoundaries.observables
#print axioms ComputeEquilibriumMultiplicityBoundaries.IdentifiedSet
#print axioms ComputeEquilibriumMultiplicityBoundaries.ParameterIdentified
#print axioms ComputeEquilibriumMultiplicityBoundaries.fibre_characterisation
#print axioms ComputeEquilibriumMultiplicityBoundaries.aggregates_unique_splits_free
#print axioms ComputeEquilibriumMultiplicityBoundaries.state_price_identified_set
#print axioms ComputeEquilibriumMultiplicityBoundaries.parameter_identification_boundary
#print axioms ComputeEquilibriumMultiplicityBoundaries.multiplicity_regressions
#print axioms ComputeEquilibriumMultiplicityBoundaries.multiplicity_not_identification_failure
#print axioms ComputeEquilibriumMultiplicityBoundaries.identification_not_existence
