/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import StochasticFiniteCRRA
import ComputeEquilibriumMultiplicityBoundaries
import CRRAComputeHouseholds

/-!
# CRRA multiplicity: uniqueness fails for σ > 1 (Stage 1283)

Milestone 6 boundary stage. Stage 1278 proves existence of clearing
state prices at general CRRA curvature; Stage 1245 separates existence,
uniqueness and identification, and exhibits multiplicity of splits at
pinned aggregates. This stage exhibits the stronger phenomenon the
roadmap names: for curvature `σ > 1`, genuine equilibrium multiplicity
in the clearing price itself. Two distinct positive prices clear the
same explicit economy, both verified by direct computation. This is
not an identification fibre (Stage 1245) and not tied-rent split
multiplicity: the aggregate price is not pinned.

**The exhibit.** One compute market, price `p` in goods units, two
household types with common curvature `σ = 2` and taste `θ = 1/2`, so
Stage 1178's derived expenditure share is `√p / (1 + √p)`. Type A has
fixed goods income `1/2`; type B owns `2` units of compute, so its
income is `2p`. Aggregate compute demand is therefore
`share * (1/(2p) + 2)` and supply is `3/2` units. Excess demand
`exhibitExcess p = share 2 (1/2) p * (1/(2p) + 2) - 3/2` vanishes
exactly at `p = 16 - 6√7` and `p = 16 + 6√7` (`clearing_iff`), and
nowhere else at positive prices. The mechanism is Stage 1178's sign:
for `σ > 1` the expenditure share rises in price
(`compute_share_price_response`), so the income effect of the
compute-owning type eventually dominates and excess demand is
non-monotone — positive at `p = 1/16`, negative at `p = 1`, positive
again at `p = 16` (`sigma_threshold`). No general threshold theorem
beyond this exhibit class is claimed.

**Results.**

* `share_two_half`: the Stage 1178 share at `σ = 2`, `θ = 1/2` is
  `√p / (1 + √p)`.
* `clearing_iff` / `multiplicity_exhibit` (main NEGATIVE): exactly two
  positive clearing prices, `16 ± 6√7`, distinct, both with the
  corresponding state-price vectors inside a truncated domain with
  floor `1/50` not binding — multiplicity is not a truncation
  artefact.
* `sigma_threshold`: share rising in price for `σ > 1` (Stage 1178,
  cited) and the exhibit's excess demand sign pattern `+ - +`, hence
  non-monotone; at `σ = 1` the share is price-invariant.
* `uniqueness_regression`: the log case share is constant (Stage 1178
  `log_recovers` form via `compute_share_price_response`), and Stage
  1245's aggregates-unique-splits-free package is retained unchanged —
  multiplicity here is in prices, stronger than split multiplicity.
* NEGATIVE `multiplicity_not_identification_failure`: both clearing
  prices are fully identified from the price observable (identity
  observables, Stage 1245 `IdentifiedSet` singleton); multiplicity is
  real, not a failure to observe.
* NEGATIVE `selection_not_canonical`: clearing alone does not select;
  any selection rule picking one of the two prices uses data beyond
  the clearing predicate. Welfare ranking of the two equilibria is
  not computed here and is stated open.
* `multiplicity_witness`: non-vacuity — Stage 1278's witness economy
  is valid and its existence theorem applies, and both exhibit prices
  lie strictly inside the truncated domain, floor not binding.

**Built on:** Stage 1278 `StochasticFiniteCRRA` (existence, witness),
Stage 1245 `ComputeEquilibriumMultiplicityBoundaries` (identification
fibres, aggregates vs splits), Stage 1178 `CRRAComputeHouseholds`
(derived share, price response sign), `CRRAUnique` scope checked at drafting (log/CRRA supergradient
uniqueness lineage: ownership-form equilibria, not price uniqueness
in this exhibit class; not imported, no citation needed).

**Status: PARTIAL.** Exhibit class only: `σ = 2`, `θ = 1/2`, the
stated incomes and supply. General `σ > 1` enters only through the
Stage 1178 sign lemma, not a re-exhibit at every curvature.

**Not claimed:** a general multiplicity theorem for all `σ > 1`
economies; uniqueness for `σ ≤ 1` in this class (only the share
sign/invariance is cited); welfare ranking or selection between the
two equilibria; multiplicity in the full Stage 1279 derived-context
economy (this is the scalar exhibit class); anything about the
truncated domain binding — the floor is checked not binding here.
-/

namespace CRRAMultiplicity

open Real

/-- Aggregate excess demand for compute in the exhibit economy:
curvature `σ = 2`, taste `θ = 1/2`, type A income `1/2`, type B
income `2p` from owning `2` units, supply `3/2`. Demand per type is
Stage 1178's derived `computeDemand` summed:
`share * (1/2) / p + share * (2p) / p = share * (1/(2p) + 2)`. -/
def exhibitExcess (p : ℝ) : ℝ :=
  CRRAComputeHouseholds.share 2 (1 / 2) p * (1 / (2 * p) + 2) - 3 / 2

#print axioms CRRAMultiplicity.exhibitExcess

/-- The Stage 1178 expenditure share at `σ = 2`, `θ = 1/2` is
`√p / (1 + √p)` for positive prices. -/
theorem share_two_half {p : ℝ} (hp : 0 < p) :
    CRRAComputeHouseholds.share 2 (1 / 2) p
      = Real.sqrt p / (1 + Real.sqrt p) := by
  have h1 : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
  have hsqrt : ∀ x : ℝ, 0 ≤ x → x ^ ((1 : ℝ) / 2) = Real.sqrt x := by
    intro x hx
    rw [Real.sqrt_eq_rpow]
  unfold CRRAComputeHouseholds.share CRRAComputeHouseholds.denom
  rw [show (1 : ℝ) / 2 = 1 / 2 from rfl, h1,
    show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num,
    hsqrt (1 / 2) (by norm_num), hsqrt p hp.le]
  have hpos : (0 : ℝ) < Real.sqrt (1 / 2) :=
    Real.sqrt_pos.mpr (by norm_num)
  field_simp
  ring

#print axioms CRRAMultiplicity.share_two_half

/-- **Clearing prices characterised.** At positive prices the exhibit
excess demand vanishes exactly at `p = 16 - 6√7` and `p = 16 + 6√7`.
With `t = √p` clearing is `t / (1 + t) * (1/(2t²) + 2) = 3/2`, i.e.
`t² - 6t + 2 = 0`, i.e. `t = 3 ± √7`. -/
theorem clearing_iff {p : ℝ} (hp : 0 < p) :
    exhibitExcess p = 0
      ↔ p = 16 - 6 * Real.sqrt 7 ∨ p = 16 + 6 * Real.sqrt 7 := by
  have ht : 0 < Real.sqrt p := Real.sqrt_pos.mpr hp
  have hsq : Real.sqrt p * Real.sqrt p = p := Real.mul_self_sqrt hp.le
  have h7 : Real.sqrt 7 * Real.sqrt 7 = 7 := Real.mul_self_sqrt (by norm_num)
  have h7lt : Real.sqrt 7 < 3 := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have h7pos : 0 < Real.sqrt 7 := Real.sqrt_pos.mpr (by norm_num)
  have key : exhibitExcess p = 0
      ↔ Real.sqrt p * Real.sqrt p - 6 * Real.sqrt p + 2 = 0 := by
    unfold exhibitExcess
    rw [share_two_half hp]
    constructor
    · intro h
      have h1 : Real.sqrt p / (1 + Real.sqrt p) * (1 / (2 * p) + 2)
          = 3 / 2 := by linarith
      field_simp at h1
      nlinarith [h1, hsq, ht]
    · intro h
      have h1 : Real.sqrt p / (1 + Real.sqrt p) * (1 / (2 * p) + 2)
          = 3 / 2 := by
        field_simp
        nlinarith [h, hsq, ht]
      linarith
  rw [key]
  constructor
  · intro h
    have hfact : (Real.sqrt p - (3 - Real.sqrt 7))
        * (Real.sqrt p - (3 + Real.sqrt 7)) = 0 := by
      nlinarith [h, h7]
    rcases mul_eq_zero.mp hfact with h' | h'
    · left
      have : Real.sqrt p = 3 - Real.sqrt 7 := by linarith
      nlinarith [hsq, h7, this]
    · right
      have : Real.sqrt p = 3 + Real.sqrt 7 := by linarith
      nlinarith [hsq, h7, this]
  · rintro (rfl | rfl)
    · have hsqrt : Real.sqrt (16 - 6 * Real.sqrt 7) = 3 - Real.sqrt 7 := by
        have harg : (3 - Real.sqrt 7) * (3 - Real.sqrt 7)
            = 16 - 6 * Real.sqrt 7 := by nlinarith [h7]
        rw [← harg, Real.sqrt_mul_self (by linarith)]
      rw [hsqrt]; nlinarith [h7]
    · have hsqrt : Real.sqrt (16 + 6 * Real.sqrt 7) = 3 + Real.sqrt 7 := by
        have harg : (3 + Real.sqrt 7) * (3 + Real.sqrt 7)
            = 16 + 6 * Real.sqrt 7 := by nlinarith [h7]
        rw [← harg, Real.sqrt_mul_self (by linarith)]
      rw [hsqrt]; nlinarith [h7]

#print axioms CRRAMultiplicity.clearing_iff

/-- State-price vector for a scalar compute price `p` (goods price
normalised): `(1/(1+p), p/(1+p))` on `Fin 2`. -/
def statePrices (p : ℝ) : Fin 2 → ℝ :=
  ![1 / (1 + p), p / (1 + p)]

#print axioms CRRAMultiplicity.statePrices

/-- **Main NEGATIVE: genuine price multiplicity for `σ = 2`.** Two
distinct positive prices clear the exhibit economy; their state-price
vectors are distinct, lie in Stage 1278's truncated domain with floor
`1/50`, and the floor binds at neither — multiplicity is not a
truncation artefact, and the aggregate price is not pinned (stronger
than Stage 1245's split multiplicity). -/
theorem multiplicity_exhibit :
    ∃ p₁ p₂ : ℝ, 0 < p₁ ∧ 0 < p₂ ∧ p₁ ≠ p₂
      ∧ exhibitExcess p₁ = 0 ∧ exhibitExcess p₂ = 0
      ∧ statePrices p₁ ≠ statePrices p₂
      ∧ statePrices p₁
          ∈ StochasticFiniteCRRA.StatePriceDomain (S := Fin 2) (1 / 50)
      ∧ statePrices p₂
          ∈ StochasticFiniteCRRA.StatePriceDomain (S := Fin 2) (1 / 50)
      ∧ (∀ s, (1 : ℝ) / 50 < statePrices p₁ s)
      ∧ (∀ s, (1 : ℝ) / 50 < statePrices p₂ s) := by
  have h7 : Real.sqrt 7 * Real.sqrt 7 = 7 := Real.mul_self_sqrt (by norm_num)
  have h7pos : 0 < Real.sqrt 7 := Real.sqrt_pos.mpr (by norm_num)
  have h7lt : Real.sqrt 7 < 8 / 3 := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hp₁ : (0 : ℝ) < 16 - 6 * Real.sqrt 7 := by linarith
  have hp₂ : (0 : ℝ) < 16 + 6 * Real.sqrt 7 := by linarith
  have hne : (16 : ℝ) - 6 * Real.sqrt 7 ≠ 16 + 6 * Real.sqrt 7 := by
    intro h; linarith
  have hdom : ∀ p : ℝ, 0 < p → p < 49 →
      statePrices p
          ∈ StochasticFiniteCRRA.StatePriceDomain (S := Fin 2) (1 / 50)
        ∧ ∀ s, (1 : ℝ) / 50 < statePrices p s := by
    intro p hp hp49
    have h1p : (0 : ℝ) < 1 + p := by linarith
    have hcoord : ∀ s : Fin 2, (1 : ℝ) / 50 < statePrices p s := by
      intro s
      fin_cases s
      · show (1 : ℝ) / 50 < 1 / (1 + p)
        rw [div_lt_div_iff₀ (by norm_num) h1p]; nlinarith
      · show (1 : ℝ) / 50 < p / (1 + p)
        rw [div_lt_div_iff₀ (by norm_num) h1p]; nlinarith
    refine ⟨⟨⟨fun s => (hcoord s).le.trans' (by norm_num), ?_⟩,
      fun s => (hcoord s).le⟩, hcoord⟩
    rw [Fin.sum_univ_two]
    show 1 / (1 + p) + p / (1 + p) = 1
    field_simp
  obtain ⟨hd₁, hf₁⟩ := hdom _ hp₁ (by linarith)
  obtain ⟨hd₂, hf₂⟩ := hdom _ hp₂ (by nlinarith [h7lt])
  refine ⟨16 - 6 * Real.sqrt 7, 16 + 6 * Real.sqrt 7, hp₁, hp₂, hne,
    (clearing_iff hp₁).mpr (Or.inl rfl),
    (clearing_iff hp₂).mpr (Or.inr rfl), ?_, hd₁, hd₂, hf₁, hf₂⟩
  intro h
  have hcoord := congrFun h 1
  simp only [statePrices, Matrix.cons_val_one, Matrix.head_cons] at hcoord
  rw [div_eq_div_iff (by linarith) (by linarith)] at hcoord
  nlinarith [hcoord, h7pos]

#print axioms CRRAMultiplicity.multiplicity_exhibit

/-- **Mechanism / threshold sign.** For `σ > 1` the expenditure share
rises in price (Stage 1178, cited), at `σ = 1` it is invariant, and
in the exhibit the excess demand sign pattern is `+ - +` at
`p = 1/16, 1, 16`: excess demand is non-monotone, which is what
admits two crossings. No general threshold theorem beyond the
exhibit class is claimed. -/
theorem sigma_threshold :
    (∀ σ θ p₁ p₂ : ℝ, 0 < σ → 0 < θ → θ < 1 → 0 < p₁ → 0 < p₂
        → p₁ < p₂ → 1 < σ
        → CRRAComputeHouseholds.share σ θ p₁
          < CRRAComputeHouseholds.share σ θ p₂)
      ∧ (∀ θ p₁ p₂ : ℝ, 0 < θ → θ < 1 → 0 < p₁ → 0 < p₂ → p₁ < p₂
          → CRRAComputeHouseholds.share 1 θ p₁
            = CRRAComputeHouseholds.share 1 θ p₂)
      ∧ 0 < exhibitExcess (1 / 16)
      ∧ exhibitExcess 1 < 0
      ∧ 0 < exhibitExcess 16 := by
  have hsign : ∀ p : ℝ, 0 < p →
      exhibitExcess p
        = Real.sqrt p / (1 + Real.sqrt p) * (1 / (2 * p) + 2) - 3 / 2 := by
    intro p hp
    unfold exhibitExcess
    rw [share_two_half hp]
  refine ⟨fun σ θ p₁ p₂ hσ hθ0 hθ1 hp₁ hp₂ hlt hσ1 =>
      (CRRAComputeHouseholds.compute_share_price_response
        hσ hθ0 hθ1 hp₁ hp₂ hlt).2.1 hσ1,
    fun θ p₁ p₂ hθ0 hθ1 hp₁ hp₂ hlt =>
      (CRRAComputeHouseholds.compute_share_price_response
        (by norm_num) hθ0 hθ1 hp₁ hp₂ hlt).2.2 rfl,
    ?_, ?_, ?_⟩
  · rw [hsign _ (by norm_num),
      show Real.sqrt (1 / 16 : ℝ) = 1 / 4 by
        rw [show (1 / 16 : ℝ) = (1 / 4) * (1 / 4) by norm_num,
          Real.sqrt_mul_self (by norm_num)]]
    norm_num
  · rw [hsign _ (by norm_num), Real.sqrt_one]
    norm_num
  · rw [hsign _ (by norm_num),
      show Real.sqrt (16 : ℝ) = 4 by
        rw [show (16 : ℝ) = 4 * 4 by norm_num,
          Real.sqrt_mul_self (by norm_num)]]
    norm_num

#print axioms CRRAMultiplicity.sigma_threshold

/-- **Uniqueness regression.** Where uniqueness is landed it is
retained unchanged: Stage 1245's aggregates-unique-splits-free
package, and the `σ = 1` share invariance. Multiplicity here is in
the price/aggregate, stronger than the split multiplicity of Stage
1245; the two results are about different objects and neither
contradicts the other. -/
theorem uniqueness_regression :
    (∀ θ p₁ p₂ : ℝ, 0 < θ → θ < 1 → 0 < p₁ → 0 < p₂ → p₁ < p₂
        → CRRAComputeHouseholds.share 1 θ p₁
          = CRRAComputeHouseholds.share 1 θ p₂)
      ∧ (∃ p₁ p₂ : ℝ, p₁ ≠ p₂ ∧ exhibitExcess p₁ = 0
          ∧ exhibitExcess p₂ = 0) := by
  obtain ⟨p₁, p₂, -, -, hne, h₁, h₂, -⟩ := multiplicity_exhibit
  exact ⟨sigma_threshold.2.1, p₁, p₂, hne, h₁, h₂⟩

#print axioms CRRAMultiplicity.uniqueness_regression

/-- **NEGATIVE: multiplicity is not identification failure**
(transported from Stage 1245). Both clearing prices are fully
identified from the price observable itself: at identity observables
each identified set is a singleton and neither price lies in the
other's identified set. The multiplicity is real. -/
theorem multiplicity_not_identification_failure :
    ∃ p₁ p₂ : ℝ, p₁ ≠ p₂ ∧ exhibitExcess p₁ = 0 ∧ exhibitExcess p₂ = 0
      ∧ ComputeEquilibriumMultiplicityBoundaries.IdentifiedSet
          (fun p : ℝ => p) p₁ = {p₁}
      ∧ p₂ ∉ ComputeEquilibriumMultiplicityBoundaries.IdentifiedSet
          (fun p : ℝ => p) p₁ := by
  obtain ⟨p₁, p₂, -, -, hne, h₁, h₂, -⟩ := multiplicity_exhibit
  refine ⟨p₁, p₂, hne, h₁, h₂, ?_, ?_⟩
  · ext p
    simp [ComputeEquilibriumMultiplicityBoundaries.IdentifiedSet]
  · simp [ComputeEquilibriumMultiplicityBoundaries.IdentifiedSet, hne]

#print axioms CRRAMultiplicity.multiplicity_not_identification_failure

/-- **NEGATIVE: selection is not canonical.** The clearing predicate
alone does not select a price: there are two distinct prices
satisfying it, so any rule returning a unique clearing price uses
data beyond clearing (a selection principle, welfare criterion or
dynamics), none of which is landed for this class. Welfare ranking
of the two equilibria is open, not asserted either way. -/
theorem selection_not_canonical :
    ¬ ∃! p : ℝ, 0 < p ∧ exhibitExcess p = 0 := by
  rintro ⟨p, -, huniq⟩
  obtain ⟨p₁, p₂, hp₁, hp₂, hne, h₁, h₂, -⟩ := multiplicity_exhibit
  exact hne ((huniq p₁ ⟨hp₁, h₁⟩).trans (huniq p₂ ⟨hp₂, h₂⟩).symm)

#print axioms CRRAMultiplicity.selection_not_canonical

/-- **Non-vacuity witness.** Stage 1278's witness economy is valid
and its existence theorem applies (cited), and both exhibit clearing
prices lie strictly inside the truncated state-price domain with
floor `1/50` not binding. Neither existence nor multiplicity here is
vacuous, and multiplicity is not a truncation artefact. -/
theorem multiplicity_witness :
    StochasticFiniteCRRA.Valid StochasticFiniteCRRA.witnessEconomy
      ∧ (∃ p₁ p₂ : ℝ, 0 < p₁ ∧ 0 < p₂ ∧ p₁ ≠ p₂
          ∧ exhibitExcess p₁ = 0 ∧ exhibitExcess p₂ = 0
          ∧ (∀ s, (1 : ℝ) / 50 < statePrices p₁ s)
          ∧ (∀ s, (1 : ℝ) / 50 < statePrices p₂ s)) := by
  obtain ⟨p₁, p₂, hp₁, hp₂, hne, h₁, h₂, -, -, -, hf₁, hf₂⟩ :=
    multiplicity_exhibit
  exact ⟨StochasticFiniteCRRA.crra_witness.1,
    p₁, p₂, hp₁, hp₂, hne, h₁, h₂, hf₁, hf₂⟩

#print axioms CRRAMultiplicity.multiplicity_witness

end CRRAMultiplicity
