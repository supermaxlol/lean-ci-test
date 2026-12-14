/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import StochasticEconomy
import MarkovStationary
import InvariantLaws
import CorrelatedCRRA
import CommonSavingShock
import ShockIncidence
import ComputeDemandMarkovProcess
import ComputeTechnologyMarkovShocks

/-!
# Correlated compute shock law (Stage 1189)

Stages 1187 and 1188 put compute demand and compute technology under
separate finite-state Markov processes. This stage joins them: a supplied
joint kernel on the product state space `S × T`, so demand can be high
exactly when capacity is impaired. Correlation is an assumption about the
world, listed as supplied; nothing about the joint law is derived except
stationary laws and means from Stages 1047/1110. Three quantifiers are
kept separate throughout, per wave discipline: pathwise, in expectation,
stationary-law. No almost-sure claim anywhere. No new kernel, expectation
or admissibility definition (Stage 1040 language only).

One correction to the design is recorded here and in the stage note: a
marginal *kernel* is not determined by a joint kernel alone — it needs
conditional weights for the other coordinate. `marginalL ν P` therefore
takes a supplied weighting law `ν`, and the stationary marginal statement
is proved in flow form: the marginal law of a stationary joint law is
reproduced by the joint flow summed over the other coordinate.

**Supplied:** the joint kernel `P` (the correlation), marginal weighting
laws, state-contingent price/quantity/revenue/shortfall functions, the
adverse-correlation weight `κ`. **Derived:** stationary joint law and its
marginal laws, the covariance decomposition of expected revenue, the
two-state adverse-correlation comparison at equal marginals, independence
recovery, the common-shock variance identity, the claim-price covariance
decomposition.

* `joint_stationary_exists` (stationary-law): a joint kernel on `S × T`
  has a stationary law (Stage 1110 `exists_stationary`); its marginal
  laws are laws, and the left marginal is reproduced by the summed joint
  flow.
* `marginalL_stochastic`: the `ν`-weighted marginal kernel is stochastic
  (Stage 1040 `Stochastic`) when `ν` is a law and `P` is stochastic.
* `cov_decomposition` (in expectation): expected revenue splits as
  `E[p] * E[Q] + cov`; the sign of the covariance term is the whole
  correlation effect on expected operator revenue.
* `adverse_correlation` (in expectation, two-state): shifting mass `κ ≥ 0`
  onto the diagonal (high demand with high impairment, both comonotone)
  at unchanged marginals weakly raises expected shortfall
  `max (f s + g t - D) 0`. Two-state rearrangement only; no general FKG
  claim.
* `independence_recovers` (stationary-law): under `Independent`, the
  covariance of a demand-side and a technology-side quantity is zero and
  stationary means multiply — in particular mean `spend * δcS` is the
  product of the Stage 1187 and Stage 1188 means. The separate-process
  analysis is exactly the independent special case.
* `common_shock_no_diversification` (in expectation): perfectly
  correlated operator shocks make aggregate capacity variance the
  single-operator variance scaled by `(card J) ^ 2`, not divided; the
  pricing form is Stage 598 `aggregate_discount` and the ownership form
  is Stage 972 `path_scale` (common proportional shocks do not move
  shares — and do not insure anyone either).
* `price_cov_bridge` (in expectation): a claim on compute revenue is
  priced at expected payoff plus marginal-utility covariance over mean
  marginal utility (Stage 598 `price_cov`); nonpositive covariance with
  marginal utility prices the claim at or below expected payoff.
* `expected_shortfall_mono` (in expectation): expected shortfall is
  antitone in revenue (Stage `ShockIncidence.shock_cost_mono`), and an
  obligation set at a share `α ≤ 1` of own revenue never falls short
  (`own_shortfall_zero`).
* `degenerate_recovers` (regression): covariance against a constant is
  zero under any law — the constant-shock recovery of the deterministic
  stages.
* `correlation_not_hedge_by_default` (NEGATIVE): equal marginals, equal
  means, adverse correlation strictly raises expected shortfall (from
  `1 / 4` to `1 / 2`) and strictly lowers solvent mass (from `3 / 4` to
  `1 / 2`). "Shocks average out" is false without an independence or
  negative-correlation hypothesis, which must be supplied, never assumed.

**Built on.** Stage 1040 (`Stochastic`, `expect`), Stage 1110
(`exists_stationary`, `Law`), Stage 1047 (`Stationary`), Stage 1187
(`DemandShock`, `spend`), Stage 1188 (`TechShock`, `δcS`), Stage 598
(`price_cov`, `aggregate_discount`, `g`, `priceC`), Stage 972
(`path_scale`), `ShockIncidence` (`E`, `shortfall`, `shock_cost_mono`,
`own_shortfall_zero`), Stage 1150 shortfall concept (state-contingent
form here).

**Status: PARTIAL.** The joint law, covariance algebra and two-state
comparison are proved, but the joint kernel and correlation are supplied,
not derived from operator or household behaviour; the adverse-correlation
result is two-state, not general FKG; uniqueness/convergence of the
stationary joint law are not claimed; no equilibrium price formation
under correlated shocks yet (that is Stage 1191).

**Not claimed.** Any number about a real economy; that dividends insure
anyone (the wage-risk NEGATIVE line is retained, not repaired).
-/

namespace CorrelatedComputeShockLaw

open Finset

variable {S T : Type*} [Fintype S] [Fintype T]

/-- Marginal law on the demand coordinate, by summation. -/
def margLawL (μ : S × T → ℝ) : S → ℝ := fun s => ∑ t, μ (s, t)

/-- Marginal law on the technology coordinate, by summation. -/
def margLawR (μ : S × T → ℝ) : T → ℝ := fun t => ∑ s, μ (s, t)

/-- Marginal kernel on the demand coordinate, weighted by a supplied law
`ν` on the technology coordinate. A joint kernel alone does not determine
a marginal kernel; the weights are part of the supplied structure. -/
def marginalL (ν : T → ℝ) (P : S × T → S × T → ℝ) : S → S → ℝ :=
  fun s s' => ∑ t, ν t * ∑ t', P (s, t) (s', t')

/-- Marginal kernel on the technology coordinate, weighted by a supplied
law `ν` on the demand coordinate. -/
def marginalR (ν : S → ℝ) (P : S × T → S × T → ℝ) : T → T → ℝ :=
  fun t t' => ∑ s, ν s * ∑ s', P (s, t) (s', t')

/-- Finite covariance under a law `μ`: `E[f * g] - E[f] * E[g]`. -/
def cov (μ : S → ℝ) (f g : S → ℝ) : ℝ :=
  ∑ s, μ s * f s * g s - (∑ s, μ s * f s) * (∑ s, μ s * g s)

/-- Independence of the two coordinates under `μ`, with marginals
`μS, μT`. -/
def Independent (μ : S × T → ℝ) (μS : S → ℝ) (μT : T → ℝ) : Prop :=
  ∀ x, μ x = μS x.1 * μT x.2

/-- **Stationary joint law (stationary-law).** A joint kernel on `S × T`
has a stationary law (Stage 1110 `exists_stationary`, kernel supplied by
name); both marginal laws are laws, and the left marginal is reproduced
by the joint flow summed over the technology coordinate. Uniqueness and
convergence are not claimed. -/
theorem joint_stationary_exists [Nonempty S] [Nonempty T]
    {P : S × T → S × T → ℝ} (hP : StochasticEconomy.Stochastic P) :
    ∃ μ : S × T → ℝ, MarkovStationary.Law μ ∧ InvariantLaws.Stationary P μ ∧
      MarkovStationary.Law (margLawL μ) ∧ MarkovStationary.Law (margLawR μ) ∧
      ∀ s', (∑ s, ∑ t, ∑ t', μ (s, t) * P (s, t) (s', t')) = margLawL μ s' := by
  obtain ⟨μ, hμ, hstat⟩ := MarkovStationary.exists_stationary
    (P := P) hP.1 hP.2
  have htot : (∑ s, ∑ t, μ (s, t)) = 1 := by
    rw [← Fintype.sum_prod_type]
    exact hμ.2
  have htot' : (∑ t, ∑ s, μ (s, t)) = 1 := by
    rw [Finset.sum_comm]; exact htot
  refine ⟨μ, hμ, hstat, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩
  · intro s
    exact Finset.sum_nonneg fun t _ => hμ.1 (s, t)
  · exact htot
  · intro t
    exact Finset.sum_nonneg fun s _ => hμ.1 (s, t)
  · exact htot'
  · intro s'
    have h1 : (∑ s, ∑ t, ∑ t', μ (s, t) * P (s, t) (s', t'))
        = ∑ t', ∑ x : S × T, μ x * P x (s', t') := by
      calc (∑ s, ∑ t, ∑ t', μ (s, t) * P (s, t) (s', t'))
          = ∑ s, ∑ t', ∑ t, μ (s, t) * P (s, t) (s', t') :=
            Finset.sum_congr rfl fun s _ => Finset.sum_comm
        _ = ∑ t', ∑ s, ∑ t, μ (s, t) * P (s, t) (s', t') := Finset.sum_comm
        _ = ∑ t', ∑ x : S × T, μ x * P x (s', t') :=
            Finset.sum_congr rfl fun t' _ =>
              (Fintype.sum_prod_type (f := fun x : S × T => μ x * P x (s', t'))).symm
    rw [h1]
    exact Finset.sum_congr rfl fun t' _ => hstat (s', t')

/-- **Marginal kernel is stochastic.** With supplied weighting law `ν`,
the marginal kernel `marginalL ν P` is a Stage 1040 stochastic kernel. -/
theorem marginalL_stochastic {ν : T → ℝ} {P : S × T → S × T → ℝ}
    (hν : MarkovStationary.Law ν) (hP : StochasticEconomy.Stochastic P) :
    StochasticEconomy.Stochastic (marginalL ν P) := by
  refine ⟨fun s s' => Finset.sum_nonneg fun t _ =>
    mul_nonneg (hν.1 t) (Finset.sum_nonneg fun t' _ => hP.1 (s, t) (s', t')), ?_⟩
  intro s
  have hrow : ∀ t : T, (∑ s', ∑ t', P (s, t) (s', t')) = 1 := by
    intro t
    rw [← Fintype.sum_prod_type (f := fun x : S × T => P (s, t) x)]
    exact hP.2 (s, t)
  calc (∑ s', marginalL ν P s s')
      = ∑ t, ν t * (∑ s', ∑ t', P (s, t) (s', t')) := by
        show (∑ s', ∑ t, ν t * ∑ t', P (s, t) (s', t')) = _
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun t _ => by
          rw [Finset.mul_sum]
    _ = ∑ t, ν t := Finset.sum_congr rfl fun t _ => by rw [hrow t, mul_one]
    _ = 1 := hν.2

/-- **Covariance decomposition of expected revenue (in expectation).**
`E[p * Q] = E[p] * E[Q] + cov`; the sign of the covariance term is the
whole correlation effect on expected operator revenue. -/
theorem cov_decomposition (μ p Q : S → ℝ) :
    (∑ s, μ s * (p s * Q s))
      = (∑ s, μ s * p s) * (∑ s, μ s * Q s) + cov μ p Q := by
  have h : (∑ s, μ s * (p s * Q s)) = ∑ s, μ s * p s * Q s :=
    Finset.sum_congr rfl fun s _ => by ring
  rw [h]
  unfold cov
  ring

/-- **Adverse correlation raises expected shortfall (in expectation,
two-state).** Shifting mass `κ ≥ 0` onto the diagonal of the two-state
demand × technology law — high demand spending `f 1` with high impairment
`g 1`, both comonotone — leaves both marginals unchanged and weakly
raises expected shortfall `max (f s + g t - D) 0` above the independent
law at the same marginals. Two-state rearrangement only. -/
theorem adverse_correlation {μS μT f g : Fin 2 → ℝ} {κ D : ℝ}
    (hμS : MarkovStationary.Law μS) (hμT : MarkovStationary.Law μT)
    (hκ : 0 ≤ κ) (hf : f 0 ≤ f 1) (hg : g 0 ≤ g 1) :
    (∀ s, (∑ t, (μS s * μT t + if s = t then κ else -κ)) = μS s) ∧
    (∀ t, (∑ s, (μS s * μT t + if s = t then κ else -κ)) = μT t) ∧
    (∑ x : Fin 2 × Fin 2, (μS x.1 * μT x.2) * max (f x.1 + g x.2 - D) 0)
      ≤ ∑ x : Fin 2 × Fin 2,
          (μS x.1 * μT x.2 + if x.1 = x.2 then κ else -κ)
            * max (f x.1 + g x.2 - D) 0 := by
  have hS : μS 0 + μS 1 = 1 := by
    have := hμS.2; rwa [Fin.sum_univ_two] at this
  have hT : μT 0 + μT 1 = 1 := by
    have := hμT.2; rwa [Fin.sum_univ_two] at this
  have key : max (f 0 + g 1 - D) 0 + max (f 1 + g 0 - D) 0
      ≤ max (f 0 + g 0 - D) 0 + max (f 1 + g 1 - D) 0 := by
    have b1 : f 0 + g 0 - D ≤ max (f 0 + g 0 - D) 0 := le_max_left _ _
    have b2 : (0 : ℝ) ≤ max (f 0 + g 0 - D) 0 := le_max_right _ _
    have b3 : f 1 + g 1 - D ≤ max (f 1 + g 1 - D) 0 := le_max_left _ _
    have b4 : (0 : ℝ) ≤ max (f 1 + g 1 - D) 0 := le_max_right _ _
    rcases max_choice (f 0 + g 1 - D) 0 with h1 | h1 <;>
      rcases max_choice (f 1 + g 0 - D) 0 with h2 | h2 <;>
      rw [h1, h2] <;> linarith
  refine ⟨fun s => ?_, fun t => ?_, ?_⟩
  · fin_cases s
    · simp [Fin.sum_univ_two]
      linear_combination (μS 0) * hT
    · simp [Fin.sum_univ_two]
      linear_combination (μS 1) * hT
  · fin_cases t
    · simp [Fin.sum_univ_two]
      linear_combination (μT 0) * hS
    · simp [Fin.sum_univ_two]
      linear_combination (μT 1) * hS
  · have hexp : (∑ x : Fin 2 × Fin 2,
          (μS x.1 * μT x.2 + if x.1 = x.2 then κ else -κ)
            * max (f x.1 + g x.2 - D) 0)
        = (∑ x : Fin 2 × Fin 2, (μS x.1 * μT x.2) * max (f x.1 + g x.2 - D) 0)
          + κ * (max (f 0 + g 0 - D) 0 + max (f 1 + g 1 - D) 0
              - max (f 0 + g 1 - D) 0 - max (f 1 + g 0 - D) 0) := by
      simp [Fintype.sum_prod_type, Fin.sum_univ_two] <;> ring
    rw [hexp]
    have : 0 ≤ κ * (max (f 0 + g 0 - D) 0 + max (f 1 + g 1 - D) 0
        - max (f 0 + g 1 - D) 0 - max (f 1 + g 0 - D) 0) :=
      mul_nonneg hκ (by linarith)
    linarith

/-- **Independence recovers the separate processes (stationary-law).**
Under `Independent`, covariance between a demand-side and a
technology-side quantity is zero and means multiply; in particular mean
`spend * δcS` is the product of the Stage 1187 mean spending and the
Stage 1188 mean outflow rate. -/
theorem independence_recovers {μ : S × T → ℝ} {μS : S → ℝ} {μT : T → ℝ}
    (hμ : Independent μ μS μT) (hμS : MarkovStationary.Law μS)
    (hμT : MarkovStationary.Law μT) :
    (∀ (f : S → ℝ) (g : T → ℝ),
      cov μ (fun x => f x.1) (fun x => g x.2) = 0 ∧
      (∑ x, μ x * (f x.1 * g x.2))
        = (∑ s, μS s * f s) * (∑ t, μT t * g t)) ∧
    ∀ (θ : ℝ) (d : ComputeDemandMarkovProcess.DemandShock S)
      (tech : ComputeTechnologyMarkovShocks.TechShock T),
      (∑ x, μ x * (ComputeDemandMarkovProcess.spend θ d x.1
          * ComputeTechnologyMarkovShocks.δcS tech x.2))
        = (∑ s, μS s * ComputeDemandMarkovProcess.spend θ d s)
          * (∑ t, μT t * ComputeTechnologyMarkovShocks.δcS tech t) := by
  have factor : ∀ (f : S → ℝ) (g : T → ℝ),
      (∑ x, μ x * (f x.1 * g x.2))
        = (∑ s, μS s * f s) * (∑ t, μT t * g t) := by
    intro f g
    rw [Finset.sum_mul_sum]
    rw [Fintype.sum_prod_type]
    exact Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun t _ => by
      rw [hμ (s, t)]; ring
  refine ⟨fun f g => ⟨?_, factor f g⟩, fun θ d tech => factor _ _⟩
  have hmeanL : (∑ x, μ x * f x.1) = ∑ s, μS s * f s := by
    have := factor f (fun _ => 1)
    simpa [hμT.2] using this
  have hmeanR : (∑ x, μ x * g x.2) = ∑ t, μT t * g t := by
    have := factor (fun _ => 1) g
    simpa [hμS.2] using this
  have hprod : (∑ x, μ x * f x.1 * g x.2)
      = (∑ s, μS s * f s) * (∑ t, μT t * g t) := by
    have h : (∑ x, μ x * f x.1 * g x.2) = ∑ x, μ x * (f x.1 * g x.2) :=
      Finset.sum_congr rfl fun x _ => by ring
    rw [h]; exact factor f g
  unfold cov
  rw [hprod, hmeanL, hmeanR, sub_self]

/-- **Common shocks do not diversify (in expectation).** If every
operator's capacity is the same state-contingent `X s`, aggregate
capacity variance is the single-operator variance scaled by
`(card J) ^ 2`, not divided. Pricing form: Stage 598
`aggregate_discount` (projects together sell strictly below total
expected payoff). Ownership form: Stage 972 `path_scale` (common
proportional saving shocks do not move the ownership path — and do not
insure anyone either). -/
theorem common_shock_no_diversification {J J' : Type*} [Fintype J] [Fintype J']
    (μ X : S → ℝ)
    {pr : S → ℝ} {W : ℝ} {Y : J' → S → ℝ} {e m : ℝ}
    (hp : ∀ s, 0 ≤ pr s) (hp1 : ∑ s, pr s = 1) (hY : ∀ j s, 0 ≤ Y j s)
    (he1 : e < 1) (hm : 0 < m) {s0 s1 : S}
    (h0p : 0 < pr s0) (h0 : CorrelatedFailure.D Y s0 = 0)
    (h1p : 0 < pr s1) (h1 : 0 < CorrelatedFailure.D Y s1)
    (hr : CorrelatedCRRA.psi pr W Y e m = 0)
    (gam lam : ℝ) (θp : ℕ → ℝ) (hθp : ∀ t, θp t ≠ 0) (κ s0' : J → ℝ) :
    cov μ (fun s => ∑ _j : J, X s) (fun s => ∑ _j : J, X s)
        = (Fintype.card J : ℝ) ^ 2 * cov μ X X ∧
    (∑ j, CorrelatedCRRA.priceC pr Y e m j) < ∑ s, pr s * CorrelatedFailure.D Y s ∧
    ConstrainedShares.pathK gam lam (fun t i => θp t * κ i) s0'
      = ConstrainedShares.pathK gam lam (fun _ => κ) s0' := by
  refine ⟨?_, CorrelatedCRRA.aggregate_discount (pr := pr) (W := W) (X := Y)
    (e := e) (m := m) hp hp1 hY he1 hm h0p h0 h1p h1 hr,
    CommonSavingShock.path_scale (I := J) gam lam θp hθp κ s0'⟩
  have hagg : ∀ s : S, (∑ _j : J, X s) = (Fintype.card J : ℝ) * X s := by
    intro s
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have h1 : (∑ s, μ s * ((Fintype.card J : ℝ) * X s)
        * ((Fintype.card J : ℝ) * X s))
      = (Fintype.card J : ℝ) ^ 2 * ∑ s, μ s * X s * X s := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun s _ => by ring
  have h2 : (∑ s, μ s * ((Fintype.card J : ℝ) * X s))
      = (Fintype.card J : ℝ) * ∑ s, μ s * X s := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun s _ => by ring
  unfold cov
  simp only [hagg]
  rw [h1, h2]
  ring

/-- **Claim price covariance bridge (in expectation).** A claim on
compute revenue `X 0` over joint states is priced at expected payoff
plus covariance with marginal utility over mean marginal utility
(Stage 598 `price_cov`, all parameters supplied by name); claims paying
in high-demand states are discounted exactly when households are already
flush — nonpositive covariance prices at or below expected payoff. -/
theorem price_cov_bridge {μ : S × T → ℝ} {X : Fin 1 → S × T → ℝ} {e m : ℝ}
    (hp : ∀ x, 0 ≤ μ x) (hp1 : ∑ x, μ x = 1)
    (hc : ∀ x, 0 < m + CorrelatedFailure.D X x)
    {x0 : S × T} (h0p : 0 < μ x0) :
    CorrelatedCRRA.priceC μ X e m 0
        = (∑ x, μ x * X 0 x)
          + cov μ (X 0) (CorrelatedCRRA.g X e m)
            / (∑ x, μ x * CorrelatedCRRA.g X e m x) ∧
    (cov μ (X 0) (CorrelatedCRRA.g X e m) ≤ 0 →
      CorrelatedCRRA.priceC μ X e m 0 ≤ ∑ x, μ x * X 0 x) := by
  have hprice := CorrelatedCRRA.price_cov (pr := μ) (X := X) (e := e) (m := m)
    hp hp1 hc h0p 0
  have hEg : 0 < ∑ x, μ x * CorrelatedCRRA.g X e m x :=
    CorrelatedCRRA.Eg_pos (pr := μ) (X := X) (e := e) (m := m) hp hc h0p
  have hcov : cov μ (X 0) (CorrelatedCRRA.g X e m)
      = (∑ x, μ x * (X 0 x * CorrelatedCRRA.g X e m x))
        - (∑ x, μ x * X 0 x) * (∑ x, μ x * CorrelatedCRRA.g X e m x) := by
    unfold cov
    congr 1
    exact Finset.sum_congr rfl fun x _ => by ring
  refine ⟨by rw [hprice, hcov], fun hle => ?_⟩
  rw [hprice, ← hcov]
  have : cov μ (X 0) (CorrelatedCRRA.g X e m)
      / (∑ x, μ x * CorrelatedCRRA.g X e m x) ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg hle hEg.le
  linarith

/-- **Expected shortfall is antitone in revenue (in expectation).**
Raising revenue state by state weakly lowers expected shortfall
(`ShockIncidence.shock_cost_mono`), and an obligation set at a share
`α ≤ 1` of own revenue never falls short (`own_shortfall_zero`):
ownership of the revenue stream, not a fixed claim against it, is what
removes the shortfall. -/
theorem expected_shortfall_mono {π R R' : S → ℝ} {D α : ℝ}
    (hπ : ∀ s, 0 ≤ π s) (h : ∀ s, R' s ≤ R s)
    (hα1 : α ≤ 1) (hR : ∀ s, 0 ≤ R s) :
    ShockIncidence.E π (fun s => ShockIncidence.shortfall D (R s))
        ≤ ShockIncidence.E π (fun s => ShockIncidence.shortfall D (R' s)) ∧
    ∀ s, ShockIncidence.shortfall (α * R s) (R s) = 0 :=
  ⟨ShockIncidence.shock_cost_mono (π := π) (R := R) (R' := R') (D := D) hπ h,
   fun s => ShockIncidence.own_shortfall_zero (α := α) (r := R s) hα1 (hR s)⟩

/-- **Degenerate recovery (regression).** Covariance against a constant
is zero under any law: constant demand or constant technology recovers
the deterministic stages, where there is no correlation effect to price. -/
theorem degenerate_recovers {μ : S → ℝ} (hμ : MarkovStationary.Law μ)
    (c : ℝ) (f : S → ℝ) :
    cov μ (fun _ => c) f = 0 ∧ cov μ f (fun _ => c) = 0 := by
  have hmean : (∑ s, μ s * c) = c := by
    rw [← Finset.sum_mul, hμ.2, one_mul]
  have h1 : (∑ s, μ s * c * f s) = c * ∑ s, μ s * f s := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun s _ => by ring
  have h2 : (∑ s, μ s * f s * c) = c * ∑ s, μ s * f s := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun s _ => by ring
  refine ⟨?_, ?_⟩ <;> unfold cov
  · rw [h1, hmean]; ring
  · rw [h2, hmean]; ring

/-- **Correlation is not a hedge by default (NEGATIVE).** Two laws on
`Fin 2 × Fin 2` with identical marginals and identical means: the
independent law has expected shortfall `1 / 4` and solvent mass `3 / 4`;
the adversely correlated diagonal law has expected shortfall `1 / 2` and
solvent mass `1 / 2`. "Shocks average out" is false without an
independence or negative-correlation hypothesis, which must be
supplied, never assumed. Feeds Stage 1192. -/
theorem correlation_not_hedge_by_default :
    let μind : Fin 2 × Fin 2 → ℝ := fun _ => 1 / 4
    let μadv : Fin 2 × Fin 2 → ℝ := fun x => if x.1 = x.2 then 1 / 2 else 0
    let h : Fin 2 × Fin 2 → ℝ :=
      fun x => max ((x.1 : ℝ) + (x.2 : ℝ) - 1) 0
    (∀ s, margLawL μind s = margLawL μadv s) ∧
    (∀ t, margLawR μind t = margLawR μadv t) ∧
    (∑ x, μind x * (x.1 : ℝ)) = (∑ x, μadv x * (x.1 : ℝ)) ∧
    (∑ x, μind x * h x) = 1 / 4 ∧ (∑ x, μadv x * h x) = 1 / 2 ∧
    (∑ x, μind x * (if h x = 0 then 1 else 0)) = 3 / 4 ∧
    (∑ x, μadv x * (if h x = 0 then 1 else 0)) = 1 / 2 := by
  dsimp only
  refine ⟨fun s => ?_, fun t => ?_, ?_, ?_, ?_, ?_, ?_⟩
  · fin_cases s <;> simp [margLawL, Fin.sum_univ_two] <;> norm_num
  · fin_cases t <;> simp [margLawR, Fin.sum_univ_two] <;> norm_num
  all_goals
    simp [Fintype.sum_prod_type, Fin.sum_univ_two] <;> norm_num

end CorrelatedComputeShockLaw

#print axioms CorrelatedComputeShockLaw.joint_stationary_exists
#print axioms CorrelatedComputeShockLaw.marginalL_stochastic
#print axioms CorrelatedComputeShockLaw.cov_decomposition
#print axioms CorrelatedComputeShockLaw.adverse_correlation
#print axioms CorrelatedComputeShockLaw.independence_recovers
#print axioms CorrelatedComputeShockLaw.common_shock_no_diversification
#print axioms CorrelatedComputeShockLaw.price_cov_bridge
#print axioms CorrelatedComputeShockLaw.expected_shortfall_mono
#print axioms CorrelatedComputeShockLaw.degenerate_recovers
#print axioms CorrelatedComputeShockLaw.correlation_not_hedge_by_default
