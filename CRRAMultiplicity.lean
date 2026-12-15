/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import StochasticFiniteCRRA
import ComputeEquilibriumMultiplicityBoundaries
import CRRAComputeHouseholds

/-!
# CRRA scalar excess demand: two zeros for σ > 1; GE multiplicity OPEN (Stage 1283)

Milestone 6 boundary stage, repaired after audit. Stage 1278 proves
existence of clearing state prices at general CRRA curvature; Stage
1245 separates existence, uniqueness and identification. This stage
does **not** exhibit general-equilibrium price multiplicity. An
earlier version claimed two clearing prices `16 ± 6√7`; that was
wrong twice over: those numbers are not roots of the defined
function, and the exhibit's fixed supply `3/2` is not the endowment
of the stated households, so the goods market does not clear at the
zeros (Walras gap `p/2`, proved below as `walras_gap`). The claim is
downgraded to what the corrected exhibit proves.

**The exhibit.** A scalar excess-demand function built from Stage
1178's derived share at curvature `σ = 2`, taste `θ = 1/2`, so the
share is `√p / (1 + √p)`. With type A goods income `1/2` and type B
compute income `2p` (owning `2` units), aggregate compute demand is
`share * (1/(2p) + 2)`. Against a fixed supply of `3/2` — supplied,
not derived from endowments — excess demand
`exhibitExcess p = share 2 (1/2) p * (1/(2p) + 2) - 3/2` vanishes
exactly at `p = (7 - 3√5)/2` and `p = (7 + 3√5)/2`
(`clearing_iff`, name retained for downstream citations; read
"zero of the scalar function", not "equilibrium price"). The
mechanism is Stage 1178's sign: for `σ > 1` the expenditure share
rises in price (`compute_share_price_response`), so excess demand is
non-monotone — positive at `p = 1/16`, negative at `p = 1`, positive
again at `p = 16` (`sigma_threshold`).

**Why this is not GE multiplicity.** Read as an endowment economy
(A: goods `1/2`; B: compute `2`), aggregate compute endowment is
`2`, not `3/2`. At either zero, goods demand exceeds goods supply
`1/2` by exactly `p/2 > 0` (`walras_gap`): the unaccounted half
unit of compute is counted in B's income and supplied by nobody.
Setting supply equal to endowment destroys the two zeros in this
class (clearing reduces to a unique price), so a Walras-consistent
multiplicity exhibit needs a larger economy (three goods, or
state-contingent goods in Stage 1278's setting). **Equilibrium
price multiplicity for `σ > 1` in the restricted economy is OPEN**
until such an exhibit exists with endowments, budgets and Walras
checked in the statement.

**Results.**

* `share_two_half`: the Stage 1178 share at `σ = 2`, `θ = 1/2` is
  `√p / (1 + √p)`.
* `clearing_iff` / `multiplicity_exhibit` (main NEGATIVE, downgraded):
  exactly two positive zeros of the scalar excess-demand function,
  `(7 ± 3√5)/2`, distinct; their normalised state-price vectors lie
  inside a truncated domain with floor `1/50` not binding. The
  domain check is a normalisation check only; this exhibit is not
  an instance of Stage 1278's state-contingent economy.
* `walras_gap` (NEGATIVE): at either zero the goods-market excess
  demand against the stated endowments is `p/2 > 0`; the zeros are
  not equilibria of the stated economy.
* `sigma_threshold`: share rising in price for `σ > 1` (Stage 1178,
  cited), invariance at `σ = 1`, and the sign pattern `+ - +`,
  hence non-monotone scalar excess demand.
* `uniqueness_regression`: `σ = 1` share invariance retained; the
  scalar function still has two zeros at `σ = 2`. No uniqueness or
  multiplicity claim about equilibria is made either way.
* NEGATIVE `multiplicity_not_identification_failure`: the two zeros
  are fully identified from the price observable (identity
  observables, Stage 1245 `IdentifiedSet` singleton). This is about
  zeros of a function, not equilibria.
* NEGATIVE `selection_not_canonical`: the zero predicate alone does
  not select a price. No welfare ranking is asserted.
* `multiplicity_witness`: non-vacuity — Stage 1278's witness economy
  is valid, and both zeros lie strictly inside the truncated domain,
  floor not binding.

**Built on:** Stage 1278 `StochasticFiniteCRRA` (existence, witness,
domain), Stage 1245 `ComputeEquilibriumMultiplicityBoundaries`
(identification fibres), Stage 1178 `CRRAComputeHouseholds`
(derived share, price response sign). `CRRAUnique` scope checked:
ownership-form equilibria, not price uniqueness here; not imported.

**Status: PARTIAL** for the scalar exhibit; **OPEN** for general-
equilibrium price multiplicity at `σ > 1`.

**Not claimed:** equilibrium multiplicity; a general theorem for all
`σ > 1` economies; uniqueness for `σ ≤ 1`; welfare ranking or
selection; multiplicity in the Stage 1279 derived-context economy.
-/

namespace CRRAMultiplicity

open Real

/-- Scalar excess demand for compute against a fixed supply of `3/2`
(supplied, not the endowment of the stated households — see
`walras_gap`): curvature `σ = 2`, taste `θ = 1/2`, type A income
`1/2`, type B income `2p` from owning `2` units. Demand per type is
Stage 1178's derived `computeDemand` summed:
`share * (1/2) / p + share * (2p) / p = share * (1/(2p) + 2)`. -/
noncomputable def exhibitExcess (p : ℝ) : ℝ :=
  CRRAComputeHouseholds.share 2 (1 / 2) p * (1 / (2 * p) + 2) - 3 / 2

#print axioms CRRAMultiplicity.exhibitExcess

/-- The Stage 1178 expenditure share at `σ = 2`, `θ = 1/2` is
`√p / (1 + √p)` for positive prices. -/
theorem share_two_half {p : ℝ} (hp : 0 < p) :
    CRRAComputeHouseholds.share 2 (1 / 2) p
      = Real.sqrt p / (1 + Real.sqrt p) := by
  have hsqrt : ∀ x : ℝ, 0 ≤ x → x ^ ((1 : ℝ) / 2) = Real.sqrt x := by
    intro x hx
    rw [Real.sqrt_eq_rpow]
  unfold CRRAComputeHouseholds.share CRRAComputeHouseholds.denom
  have hexp : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
  rw [hexp, hsqrt (1 / 2) (by norm_num), hsqrt p hp.le]
  have hpos : (0 : ℝ) < Real.sqrt (1 / 2) :=
    Real.sqrt_pos.mpr (by norm_num)
  have h1p : (1 : ℝ) + Real.sqrt p ≠ 0 := by
    have hnn := Real.sqrt_nonneg p
    positivity
  have hden : Real.sqrt (1 / 2) + Real.sqrt (1 / 2) * Real.sqrt p ≠ 0 := by
    apply ne_of_gt
    have hnn := mul_nonneg hpos.le (Real.sqrt_nonneg p)
    linarith
  rw [div_eq_div_iff hden h1p]
  ring

#print axioms CRRAMultiplicity.share_two_half

/-- **Zeros characterised** (name retained for downstream citations;
these are zeros of the scalar function, not equilibrium prices — see
`walras_gap`). At positive prices `exhibitExcess` vanishes exactly
at `p = (7 - 3√5)/2` and `p = (7 + 3√5)/2`. With `t = √p` the zero
condition is `t / (1 + t) * (1/(2t²) + 2) = 3/2`, i.e.
`t² - 3t + 1 = 0`, i.e. `t = (3 ± √5)/2`. -/
theorem clearing_iff {p : ℝ} (hp : 0 < p) :
    exhibitExcess p = 0
      ↔ p = (7 - 3 * Real.sqrt 5) / 2 ∨ p = (7 + 3 * Real.sqrt 5) / 2 := by
  have ht : 0 < Real.sqrt p := Real.sqrt_pos.mpr hp
  have hsq : Real.sqrt p * Real.sqrt p = p := Real.mul_self_sqrt hp.le
  have h5 : Real.sqrt 5 * Real.sqrt 5 = 5 := Real.mul_self_sqrt (by norm_num)
  have h5lt : Real.sqrt 5 < 3 := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have h5pos : 0 < Real.sqrt 5 := Real.sqrt_pos.mpr (by norm_num)
  have key : exhibitExcess p = 0
      ↔ Real.sqrt p * Real.sqrt p - 3 * Real.sqrt p + 1 = 0 := by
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
    have hfact : (Real.sqrt p - (3 - Real.sqrt 5) / 2)
        * (Real.sqrt p - (3 + Real.sqrt 5) / 2) = 0 := by
      nlinarith [h, h5]
    rcases mul_eq_zero.mp hfact with h' | h'
    · left
      have ht' : Real.sqrt p = (3 - Real.sqrt 5) / 2 := by linarith
      nlinarith [hsq, h5, ht']
    · right
      have ht' : Real.sqrt p = (3 + Real.sqrt 5) / 2 := by linarith
      nlinarith [hsq, h5, ht']
  · rintro (rfl | rfl)
    · have hsqrt : Real.sqrt ((7 - 3 * Real.sqrt 5) / 2)
          = (3 - Real.sqrt 5) / 2 := by
        have harg : ((3 - Real.sqrt 5) / 2) * ((3 - Real.sqrt 5) / 2)
            = (7 - 3 * Real.sqrt 5) / 2 := by nlinarith [h5]
        rw [← harg, Real.sqrt_mul_self (by linarith)]
      rw [hsqrt]; nlinarith [h5]
    · have hsqrt : Real.sqrt ((7 + 3 * Real.sqrt 5) / 2)
          = (3 + Real.sqrt 5) / 2 := by
        have harg : ((3 + Real.sqrt 5) / 2) * ((3 + Real.sqrt 5) / 2)
            = (7 + 3 * Real.sqrt 5) / 2 := by nlinarith [h5]
        rw [← harg, Real.sqrt_mul_self (by linarith)]
      rw [hsqrt]; nlinarith [h5]

#print axioms CRRAMultiplicity.clearing_iff

/-- Goods-market excess demand against the stated endowments
(A: goods `1/2`; B: compute `2`, goods `0`): goods demand
`(1 - share) * (1/2 + 2p)` minus goods supply `1/2`. -/
noncomputable def goodsExcess (p : ℝ) : ℝ :=
  (1 - CRRAComputeHouseholds.share 2 (1 / 2) p) * (1 / 2 + 2 * p) - 1 / 2

#print axioms CRRAMultiplicity.goodsExcess

/-- **NEGATIVE: the zeros break Walras' law for the stated economy.**
At any positive zero of `exhibitExcess`, goods excess demand against
the stated endowments is exactly `p / 2 > 0`: the fixed supply `3/2`
is half a unit below B's compute endowment `2`, and the value of
the unaccounted half unit is the goods-market gap. The zeros are
therefore not equilibria of the stated economy, and no
general-equilibrium multiplicity is exhibited here. -/
theorem walras_gap {p : ℝ} (hp : 0 < p) (h : exhibitExcess p = 0) :
    goodsExcess p = p / 2 ∧ 0 < goodsExcess p := by
  have hshare : CRRAComputeHouseholds.share 2 (1 / 2) p
      * (1 / (2 * p) + 2) = 3 / 2 := by
    unfold exhibitExcess at h; linarith
  have hscaled : CRRAComputeHouseholds.share 2 (1 / 2) p
      * (1 / 2 + 2 * p) = 3 * p / 2 := by
    have hfactor : CRRAComputeHouseholds.share 2 (1 / 2) p
        * (1 / 2 + 2 * p)
        = p * (CRRAComputeHouseholds.share 2 (1 / 2) p
          * (1 / (2 * p) + 2)) := by
      field_simp
    rw [hfactor, hshare]
    ring
  unfold goodsExcess
  refine ⟨?_, ?_⟩
  · linarith [hscaled]
  · linarith [hscaled, hp]

#print axioms CRRAMultiplicity.walras_gap

/-- State-price vector for a scalar compute price `p` (goods price
normalised): `(1/(1+p), p/(1+p))` on `Fin 2`. -/
noncomputable def statePrices (p : ℝ) : Fin 2 → ℝ :=
  ![1 / (1 + p), p / (1 + p)]

#print axioms CRRAMultiplicity.statePrices

/-- **Main NEGATIVE, downgraded: two zeros of the scalar excess
demand at `σ = 2`.** Two distinct positive prices zero
`exhibitExcess`; their normalised state-price vectors are distinct,
lie in Stage 1278's truncated domain with floor `1/50`, and the
floor binds at neither. By `walras_gap` neither zero is an
equilibrium of the stated endowment economy; general-equilibrium
price multiplicity is OPEN, not exhibited. -/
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
  have h5 : Real.sqrt 5 * Real.sqrt 5 = 5 := Real.mul_self_sqrt (by norm_num)
  have h5pos : 0 < Real.sqrt 5 := Real.sqrt_pos.mpr (by norm_num)
  have h5lt : Real.sqrt 5 < 7 / 3 := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hp₁ : (0 : ℝ) < (7 - 3 * Real.sqrt 5) / 2 := by linarith
  have hp₂ : (0 : ℝ) < (7 + 3 * Real.sqrt 5) / 2 := by linarith
  have hne : (7 - 3 * Real.sqrt 5) / 2 ≠ (7 + 3 * Real.sqrt 5) / 2 := by
    intro h; linarith
  have h5lt' : Real.sqrt 5 < 23 / 10 := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hdom : ∀ p : ℝ, 0 < p → 1 < 49 * p → p < 49 →
      statePrices p
          ∈ StochasticFiniteCRRA.StatePriceDomain (S := Fin 2) (1 / 50)
        ∧ ∀ s, (1 : ℝ) / 50 < statePrices p s := by
    intro p hp hlow hp49
    have h1p : (0 : ℝ) < 1 + p := by linarith
    have hcoord : ∀ s : Fin 2, (1 : ℝ) / 50 < statePrices p s := by
      intro s
      fin_cases s
      · show (1 : ℝ) / 50 < 1 / (1 + p)
        rw [div_lt_div_iff₀ (by norm_num) h1p]; nlinarith
      · show (1 : ℝ) / 50 < p / (1 + p)
        rw [div_lt_div_iff₀ (by norm_num) h1p]; linarith
    refine ⟨⟨⟨fun s => (hcoord s).le.trans' (by norm_num), ?_⟩,
      fun s => (hcoord s).le⟩, hcoord⟩
    rw [Fin.sum_univ_two]
    show 1 / (1 + p) + p / (1 + p) = 1
    field_simp
  obtain ⟨hd₁, hf₁⟩ := hdom _ hp₁ (by linarith) (by linarith)
  obtain ⟨hd₂, hf₂⟩ := hdom _ hp₂ (by linarith) (by nlinarith [h5lt])
  refine ⟨(7 - 3 * Real.sqrt 5) / 2, (7 + 3 * Real.sqrt 5) / 2, hp₁, hp₂, hne,
    (clearing_iff hp₁).mpr (Or.inl rfl),
    (clearing_iff hp₂).mpr (Or.inr rfl), ?_, hd₁, hd₂, hf₁, hf₂⟩
  intro h
  have hcoord := congrFun h 1
  simp only [statePrices, Matrix.cons_val_one,
    Matrix.cons_val_zero] at hcoord
  rw [div_eq_div_iff (by linarith) (by linarith)] at hcoord
  nlinarith [hcoord, h5pos]

#print axioms CRRAMultiplicity.multiplicity_exhibit

/-- **Mechanism / threshold sign.** For `σ > 1` the expenditure share
rises in price (Stage 1178, cited), at `σ = 1` it is invariant, and
in the exhibit the excess demand sign pattern is `+ - +` at
`p = 1/16, 1, 16`: excess demand is non-monotone, which is what
admits two zeros. No general threshold theorem beyond the
exhibit class is claimed, and no equilibrium claim is made. -/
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

/-- **Uniqueness regression.** The `σ = 1` share invariance is
retained unchanged, and the scalar function at `σ = 2` still has two
zeros. Neither leg is a uniqueness or multiplicity claim about
equilibria; Stage 1245's split multiplicity is a different object. -/
theorem uniqueness_regression :
    (∀ θ p₁ p₂ : ℝ, 0 < θ → θ < 1 → 0 < p₁ → 0 < p₂ → p₁ < p₂
        → CRRAComputeHouseholds.share 1 θ p₁
          = CRRAComputeHouseholds.share 1 θ p₂)
      ∧ (∃ p₁ p₂ : ℝ, p₁ ≠ p₂ ∧ exhibitExcess p₁ = 0
          ∧ exhibitExcess p₂ = 0) := by
  obtain ⟨p₁, p₂, -, -, hne, h₁, h₂, -⟩ := multiplicity_exhibit
  exact ⟨sigma_threshold.2.1, p₁, p₂, hne, h₁, h₂⟩

#print axioms CRRAMultiplicity.uniqueness_regression

/-- **NEGATIVE: two zeros are not identification failure**
(transported from Stage 1245). Both zeros are fully identified from
the price observable itself: at identity observables each identified
set is a singleton and neither zero lies in the other's identified
set. This is about zeros of a function, not equilibria. -/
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
  · simp only [ComputeEquilibriumMultiplicityBoundaries.IdentifiedSet,
      Set.mem_ofPred_eq]
    exact fun h => hne h.symm

#print axioms CRRAMultiplicity.multiplicity_not_identification_failure

/-- **NEGATIVE: selection is not canonical.** The zero predicate
alone does not select a price: there are two distinct prices
satisfying it, so any rule returning a unique zero uses data beyond
the predicate. No equilibrium selection or welfare ranking is
asserted; equilibrium multiplicity itself is OPEN (`walras_gap`). -/
theorem selection_not_canonical :
    ¬ ∃! p : ℝ, 0 < p ∧ exhibitExcess p = 0 := by
  rintro ⟨p, -, huniq⟩
  obtain ⟨p₁, p₂, hp₁, hp₂, hne, h₁, h₂, -⟩ := multiplicity_exhibit
  exact hne ((huniq p₁ ⟨hp₁, h₁⟩).trans (huniq p₂ ⟨hp₂, h₂⟩).symm)

#print axioms CRRAMultiplicity.selection_not_canonical

/-- **Non-vacuity witness.** Stage 1278's witness economy is valid
and its existence theorem applies (cited), and both scalar zeros lie
strictly inside the truncated state-price domain with floor `1/50`
not binding. The domain check is a normalisation check only. -/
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
