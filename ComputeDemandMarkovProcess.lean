/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import StochasticEconomy
import MarkovShocks
import MarkovStationary
import HouseholdComputeDemand
import FirmOptimalComputeDemand
import ComputeWorkloadScheduling

/-!
# Compute demand as a Markov process (Stage 1187)

Stages 1169 and 1172 derived compute demand at a single date: households spend the
share `θ` of expenditure `e` on compute, quantity `θ * e / p` at price `p`
(Stage 1172 `demand_derived`), and firms spend the share `γ` of output value,
`p * Cstar = γ * Y` at the optimal quantity (Stage 1169 `demand_derived`; here `γ`
is the compute exponent of Stage 1167, supplied by name at every citation, and no
curvature parameter appears in this stage). This stage puts the household leg under
finite-state Markov shocks in the probability language of Stage 1040: a supplied
kernel `P` with `StochasticEconomy.Stochastic P` and supplied state-contingent
expenditure `e s > 0`. Spending, quantity and price become state-contingent objects,
and the stage separates three quantifiers that are never conflated: *pathwise*
(every history, every state), *in expectation* (Stage 1040 one-step `expect`), and
*stationary-law* (under a law from Stage 1110 `exists_stationary`, or the two-state
law of Stage 1041). No almost-sure claim is made anywhere in this stage.

**Supplied:** the kernel `P`, the expenditure states `e s`, the taste share `θ`, the
price `p`, and (for the firm leg) technology `A α γ` with state-contingent stocks
`K s, L s`. Nothing about the shock law is derived. **Derived:** admissibility of
the demand process, statewise clearing, the stationary mean and its two-state form,
the persistence rate, and the overload mass statement.

* `demand_admissible` (pathwise): the demand policy `fun t h => spend θ d (h t)` is
  `StochasticEconomy.Admissible` (Stage 1040 `markov_admissible`): demand at date
  `t` uses only the state at `t`, no future information. This is the formal content
  of demand being a process rather than a supplied path.
* `clearing_statewise` (pathwise): at price `p > 0` and interior `θ`, in every
  state the quantity `qty θ p d s` is the derived household optimum at expenditure
  `e s` and exhausts spending, `p * qty θ p d s = spend θ d s` (Stage 1172
  `demand_derived` applied state by state). Markets clear state by state, not on
  average.
* `firm_leg_statewise` (pathwise): in every state the firm's optimal quantity
  spends exactly the compute share of output value,
  `p * Cstar A α γ (K s) (L s) p = γ * Y A α γ (K s) (L s) (Cstar …)`
  (Stage 1169 `demand_derived` applied state by state, `γ` supplied by name).
* `stationary_mean_demand` (stationary-law): some law `μ` is stationary for `P`
  (Stage 1110 `exists_stationary`) and under any such law the stationary mean
  spending is `θ` times mean expenditure, `meanSpend μ θ d = θ * ∑ s, μ s * e s`.
  Existence only: uniqueness and convergence of the law are not claimed in general.
* `two_state_mean_demand` (stationary-law): for a two-state demand shock the
  stationary mean spending is Stage 1041's `mean` of the two spending levels, with
  weights `q / (p + q)` and `p / (p + q)` (Stage 1041 `stationary_mean`).
* `persistence_gap` (in expectation): the expected spending level, as a function of
  the good-state probability, approaches its stationary mean with gap multiplied by
  `(1 - p - q) ^ n` after `n` steps (Stage 1041 `iterate_gap`), and converges to
  the stationary mean when `0 < p + q < 2` (Stage 1041 `converges`). Persistence is
  a property of the kernel, not of demand preferences.
* `spending_not_quantity_stochastic` (in expectation): two prices give the same
  expected spending `p * E[qty]` but different expected quantities, and different
  quantities in every state (Stage 1172 `spending_not_quantity` statewise).
  Budgeting compute in spending units misstates physical load, in expectation as
  well as state by state.
* `overload_probability_mass` (stationary-law, then pathwise): if stationary mean
  arrivals exceed capacity `C`, some state with positive stationary mass has
  arrivals above `C` (mean argument); and on any history whose arrivals exceed
  capacity by `ε` at every date, backlog grows at least linearly (Stage 1152
  `persistent_overload_diverges`). The divergence is pathwise on such histories
  only; no almost-sure overload claim is made.
* `degenerate_recovers` (regression): with constant expenditure `e s = e₀` in every
  state, mean spending under any law is the deterministic `θ * e₀` and the quantity
  is Stage 1172's `computeDemand θ p e₀` in every state. The stochastic layer
  contains the deterministic demand of Stage 1172, it does not merely resemble it.
* `mean_demand_not_demand` (NEGATIVE, stationary-law vs pathwise): stationary-mean
  demand can clear, `meanSpend μ θ d = p * Q`, while spending clears in no state at
  all — a two-state example where both states miss in opposite directions. Mean
  clearing is not clearing.
* `flip_demand` (NEGATIVE, in expectation): with `p = q = 1` expected spending
  alternates forever and has no limit from a non-stationary start (Stage 1041
  `no_convergence_flip`). There is no limiting demand law to plan against.

**Built on.** Stage 1040 (`Stochastic`, `expect`, `Admissible`, `markov_admissible`
— the probability language of the whole wave; no new kernel, expectation or
admissibility definition is introduced), Stage 1041 (`kernel`, `two_state_stochastic`,
`pstar`, `mean`, `stationary_mean`, `iterate_gap`, `converges`,
`no_convergence_flip`), Stage 1110 (`Law`, `exists_stationary`), Stage 1172
(`computeDemand`, `goodsDemand`, `HouseholdDemand`, `demand_derived`,
`spending_not_quantity`), Stage 1169 (`Cstar`, `demand_derived`), Stage 1152
(`Schedule`, `persistent_overload_diverges`).

**Status: PARTIAL.** This is infrastructure for the stochastic stages that follow
(dispatch under shocks, stochastic solvency, the restricted stochastic
owner–worker economy), not a closed economy: the kernel, expenditure states, taste
share and price are supplied, not formed inside the economy; price does not respond
to the state here; household demand is the log-utility demand of Stage 1172 (the
CRRA share of Stage 1178 enters later stages through saving, not through a general
CRRA stochastic demand claim); stationary laws exist but need not be unique, and
convergence is proved only in the two-state case.

**Not claimed.** Any number about a real economy; almost-sure statements of any
kind; uniqueness of stationary demand; endogenous price formation under shocks.
-/

namespace ComputeDemandMarkovProcess

open Finset

variable {S : Type*} [Fintype S]

/-- A finite-state demand shock: a supplied Markov kernel (Stage 1040) and supplied
positive state-contingent household expenditure. -/
structure DemandShock (S : Type*) [Fintype S] where
  P : S → S → ℝ
  hP : StochasticEconomy.Stochastic P
  e : S → ℝ
  he : ∀ s, 0 < e s

/-- State-contingent household compute spending: the derived share `θ` of expenditure
in state `s` (Stage 1172). -/
def spend (θ : ℝ) (d : DemandShock S) (s : S) : ℝ := θ * d.e s

/-- State-contingent quantity demanded at price `p`: Stage 1172's `computeDemand`
at expenditure `e s`. -/
noncomputable def qty (θ p : ℝ) (d : DemandShock S) (s : S) : ℝ := θ * d.e s / p

/-- Mean spending under a law `μ` on states (stationary-law quantifier when `μ` is
stationary for `d.P`). -/
def meanSpend (μ : S → ℝ) (θ : ℝ) (d : DemandShock S) : ℝ :=
  ∑ s, μ s * spend θ d s

/-- **Demand is an admissible process (pathwise).** Demand at date `t` depends only
on the state at `t` (Stage 1040 `markov_admissible`): no future information is used. -/
theorem demand_admissible (θ : ℝ) (d : DemandShock S) :
    StochasticEconomy.Admissible (fun t (h : ℕ → S) => spend θ d (h t)) :=
  StochasticEconomy.markov_admissible (S := S) (A := ℝ) (fun _ s => spend θ d s)

/-- **Clearing is statewise (pathwise).** In every state the quantity demanded is
the derived household optimum at that state's expenditure and exhausts spending
(Stage 1172 `demand_derived` per state). -/
theorem clearing_statewise {θ p : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) (hp : 0 < p)
    (d : DemandShock S) :
    ∀ s, HouseholdComputeDemand.HouseholdDemand θ p (d.e s)
        (HouseholdComputeDemand.goodsDemand θ (d.e s)) (qty θ p d s) ∧
      p * qty θ p d s = spend θ d s := by
  intro s
  obtain ⟨hH, -, hspend, -⟩ := HouseholdComputeDemand.demand_derived
    (θ := θ) (p := p) (e := d.e s) hθ0 hθ1 hp (d.he s)
  exact ⟨hH, hspend⟩

omit [Fintype S] in
/-- **The firm leg is statewise (pathwise).** In every state, optimal firm compute
spending is exactly the compute share `γ` of output value (Stage 1169
`demand_derived` per state; `γ` is the compute exponent, supplied by name). -/
theorem firm_leg_statewise {A α γ p : ℝ} (hA : 0 < A) (hγ : 0 < γ) (hγ1 : γ < 1)
    (hp : 0 < p) (K L : S → ℝ) (hK : ∀ s, 0 < K s) (hL : ∀ s, 0 < L s) :
    ∀ s, p * FirmOptimalComputeDemand.Cstar A α γ (K s) (L s) p
      = γ * ComputeAugmentedProduction.Y A α γ (K s) (L s)
          (FirmOptimalComputeDemand.Cstar A α γ (K s) (L s) p) := by
  intro s
  exact FirmOptimalComputeDemand.demand_derived
    (A := A) (α := α) (γ := γ) (K := K s) (L := L s) (p := p)
    hA (hK s) (hL s) hγ hγ1 hp

/-- **Stationary mean demand (stationary-law).** A stationary law for the kernel
exists (Stage 1110 `exists_stationary`), and under any law the mean spending is the
share `θ` of mean expenditure. Uniqueness of the law is not claimed. -/
theorem stationary_mean_demand [Nonempty S] (θ : ℝ) (d : DemandShock S) :
    ∃ μ : S → ℝ, MarkovStationary.Law μ ∧ InvariantLaws.Stationary d.P μ ∧
      meanSpend μ θ d = θ * ∑ s, μ s * d.e s := by
  obtain ⟨μ, hμ, hstat⟩ := MarkovStationary.exists_stationary
    (P := d.P) d.hP.1 d.hP.2
  refine ⟨μ, hμ, hstat, ?_⟩
  unfold meanSpend spend
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun s _ => by ring

/-- **Two-state stationary mean (stationary-law).** Mean spending under the
two-state stationary law is Stage 1041's `mean` of the spending levels, with
weights `q / (p + q)`, `p / (p + q)` (Stage 1041 `stationary_mean`). -/
theorem two_state_mean_demand {p q θ : ℝ} (h : 0 < p + q)
    (d : DemandShock (Fin 2)) :
    meanSpend ![MarkovShocks.pstar p q, 1 - MarkovShocks.pstar p q] θ d
        = MarkovShocks.mean p q (spend θ d 0) (spend θ d 1) ∧
      meanSpend ![MarkovShocks.pstar p q, 1 - MarkovShocks.pstar p q] θ d
        = (q * spend θ d 0 + p * spend θ d 1) / (p + q) := by
  have h1 : meanSpend ![MarkovShocks.pstar p q, 1 - MarkovShocks.pstar p q] θ d
      = MarkovShocks.mean p q (spend θ d 0) (spend θ d 1) := by
    simp [meanSpend, Fin.sum_univ_two, MarkovShocks.mean]
  refine ⟨h1, ?_⟩
  rw [h1]
  exact MarkovShocks.stationary_mean
    (p := p) (q := q) (a := spend θ d 0) (b := spend θ d 1) h

/-- **Persistence of expected demand (in expectation).** The gap between expected
spending (at good-state probability `x`, spending levels `a, b`) and its stationary
mean is multiplied by `(1 - p - q) ^ n` after `n` steps (Stage 1041
`iterate_gap`), and expected spending converges to the stationary mean when
`0 < p + q < 2` (Stage 1041 `converges`). -/
theorem persistence_gap {p q a b x : ℝ} (h : 0 < p + q) (n : ℕ) :
    ((MarkovShocks.step p q)^[n] x) * a + (1 - (MarkovShocks.step p q)^[n] x) * b
        - MarkovShocks.mean p q a b
      = (1 - p - q) ^ n * (x * a + (1 - x) * b - MarkovShocks.mean p q a b) ∧
    (p + q < 2 →
      Filter.Tendsto
        (fun m => ((MarkovShocks.step p q)^[m] x) * a
          + (1 - (MarkovShocks.step p q)^[m] x) * b)
        Filter.atTop (nhds (MarkovShocks.mean p q a b))) := by
  constructor
  · have hg := MarkovShocks.iterate_gap (p := p) (q := q) h x n
    have hform : ((MarkovShocks.step p q)^[n] x) * a
          + (1 - (MarkovShocks.step p q)^[n] x) * b - MarkovShocks.mean p q a b
        = ((MarkovShocks.step p q)^[n] x - MarkovShocks.pstar p q) * (a - b) := by
      unfold MarkovShocks.mean
      ring
    rw [hform, hg]
    unfold MarkovShocks.mean
    ring
  · intro h2
    have hc := MarkovShocks.converges (p := p) (q := q) h h2 x
    have hlim : Filter.Tendsto
        (fun m => ((MarkovShocks.step p q)^[m] x) * a
          + (1 - (MarkovShocks.step p q)^[m] x) * b)
        Filter.atTop
        (nhds (MarkovShocks.pstar p q * a
          + (1 - MarkovShocks.pstar p q) * b)) :=
      (hc.mul_const a).add ((hc.const_sub 1).mul_const b)
    simpa [MarkovShocks.mean] using hlim

/-- **Spending is not quantity, in expectation.** Two distinct prices give equal
expected spending `p * E[qty]` but different expected quantities, and different
quantities in every state (Stage 1172 `spending_not_quantity` statewise; the
expectation statement factors through Stage 1040 `expect`). Budgeting in spending
units misstates physical load. -/
theorem spending_not_quantity_stochastic {θ p₁ p₂ : ℝ} (hθ : 0 < θ)
    (hp₁ : 0 < p₁) (hp₂ : 0 < p₂) (hne : p₁ ≠ p₂) (d : DemandShock S) (s₀ : S) :
    p₁ * StochasticEconomy.expect d.P (fun s => qty θ p₁ d s) s₀
        = p₂ * StochasticEconomy.expect d.P (fun s => qty θ p₂ d s) s₀ ∧
      StochasticEconomy.expect d.P (fun s => qty θ p₁ d s) s₀
        ≠ StochasticEconomy.expect d.P (fun s => qty θ p₂ d s) s₀ ∧
      ∀ s, qty θ p₁ d s ≠ qty θ p₂ d s := by
  have hE : 0 < StochasticEconomy.expect d.P d.e s₀ := by
    obtain ⟨s₁, hs₁⟩ : ∃ s, 0 < d.P s₀ s := by
      by_contra hcon
      push Not at hcon
      have hzero : ∀ s, d.P s₀ s = 0 :=
        fun s => le_antisymm (hcon s) (d.hP.1 s₀ s)
      have hrow := d.hP.2 s₀
      simp [hzero] at hrow
    unfold StochasticEconomy.expect
    apply Finset.sum_pos'
    · intro s _
      exact mul_nonneg (d.hP.1 s₀ s) (d.he s).le
    · exact ⟨s₁, Finset.mem_univ s₁, mul_pos hs₁ (d.he s₁)⟩
  have hqty : ∀ r : ℝ, r ≠ 0 →
      StochasticEconomy.expect d.P (fun s => qty θ r d s) s₀
        = (θ / r) * StochasticEconomy.expect d.P d.e s₀ := by
    intro r hr
    simp only [StochasticEconomy.expect, qty]
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun s _ => by field_simp
  refine ⟨?_, ?_, ?_⟩
  · rw [hqty p₁ hp₁.ne', hqty p₂ hp₂.ne']
    field_simp
  · intro heq
    rw [hqty p₁ hp₁.ne', hqty p₂ hp₂.ne'] at heq
    have hθE : 0 < θ * StochasticEconomy.expect d.P d.e s₀ := mul_pos hθ hE
    have hdiv : θ * StochasticEconomy.expect d.P d.e s₀ / p₁
        = θ * StochasticEconomy.expect d.P d.e s₀ / p₂ := by
      convert heq using 1 <;> ring
    rw [div_eq_div_iff hp₁.ne' hp₂.ne'] at hdiv
    exact hne (mul_left_cancel₀ hθE.ne' hdiv).symm
  · intro s
    exact (HouseholdComputeDemand.spending_not_quantity
      (θ := θ) (e := d.e s) (p₁ := p₁) (p₂ := p₂)
      hθ (d.he s) hp₁ hp₂ hne).2.1

/-- **Overload has positive stationary mass (stationary-law), and diverges
pathwise on persistently overloaded histories.** If mean arrivals under a law
exceed capacity `C`, some positive-mass state has arrivals above `C`. On any
history where arrivals exceed capacity by `ε` at every date, backlog grows at
least linearly (Stage 1152 `persistent_overload_diverges`); instantiate arrivals
by `fun s => qty θ p d s` for the demand leg into the backlog. No almost-sure
claim is made. -/
theorem overload_probability_mass {μ a : S → ℝ} (hμ : MarkovStationary.Law μ)
    {C : ℝ} (hmean : C < ∑ s, μ s * a s) :
    (∃ s, 0 < μ s ∧ C < a s) ∧
    ∀ (W Cap Serv B : ℕ → ℝ), ComputeWorkloadScheduling.Schedule W Cap Serv B →
      ∀ {ε : ℝ}, 0 < ε → (∀ t, Cap t + ε ≤ W t) → ∀ t, B 0 + ε * t ≤ B t := by
  constructor
  · by_contra hcon
    push Not at hcon
    have hle : ∑ s, μ s * a s ≤ C := by
      calc ∑ s, μ s * a s ≤ ∑ s, μ s * C :=
            Finset.sum_le_sum fun s _ => by
              by_cases hs : 0 < μ s
              · exact mul_le_mul_of_nonneg_left (hcon s hs) (hμ.1 s)
              · have hμs : μ s = 0 := le_antisymm (le_of_not_gt hs) (hμ.1 s)
                simp [hμs]
        _ = C := by rw [← Finset.sum_mul, hμ.2, one_mul]
    linarith
  · intro W Cap Serv B hS ε hε hover t
    exact ComputeWorkloadScheduling.persistent_overload_diverges
      (W := W) (C := Cap) (S := Serv) (B := B) (ε := ε) hS hε hover t

/-- **Degenerate-kernel regression.** Constant expenditure in every state recovers
deterministic Stage 1172 demand: mean spending under any law is `θ * e₀`, and the
quantity is `computeDemand θ p e₀` in every state. -/
theorem degenerate_recovers {θ p e₀ : ℝ} (d : DemandShock S)
    (hconst : ∀ s, d.e s = e₀) {μ : S → ℝ} (hμ : MarkovStationary.Law μ) :
    meanSpend μ θ d = θ * e₀ ∧
      ∀ s, qty θ p d s = HouseholdComputeDemand.computeDemand θ p e₀ := by
  constructor
  · unfold meanSpend spend
    simp only [hconst]
    rw [← Finset.sum_mul, hμ.2, one_mul]
  · intro s
    unfold qty HouseholdComputeDemand.computeDemand
    rw [hconst s]

/-- **NEGATIVE: mean demand is not demand (stationary-law vs pathwise).**
Stationary-mean spending can clear against `p * Q` while spending clears in no
state: two states miss in opposite directions and the mean hides both. -/
theorem mean_demand_not_demand :
    ∃ (d : DemandShock (Fin 2)) (μ : Fin 2 → ℝ),
      MarkovStationary.Law μ ∧ meanSpend μ 1 d = 1 * 2 ∧
        ∀ s, spend 1 d s ≠ 1 * 2 := by
  refine ⟨⟨MarkovShocks.kernel (1 / 2) (1 / 2),
      MarkovShocks.two_state_stochastic (by norm_num) (by norm_num)
        (by norm_num) (by norm_num),
      ![1, 3], fun s => by fin_cases s <;> norm_num⟩,
    ![1 / 2, 1 / 2],
    ⟨fun s => by fin_cases s <;> norm_num,
      by norm_num [Fin.sum_univ_two]⟩, ?_, ?_⟩
  · simp [meanSpend, spend, Fin.sum_univ_two]
    norm_num
  · intro s
    fin_cases s <;> simp [spend]

/-- **NEGATIVE: flip demand has no limit (in expectation).** With `p = q = 1`
expected spending alternates forever; from a non-stationary start there is no
limiting demand level to plan against (Stage 1041 `no_convergence_flip`). -/
theorem flip_demand {a b x : ℝ} (hab : a ≠ b) (hx : x ≠ 1 / 2) :
    ¬ ∃ L, Filter.Tendsto
      (fun n => ((MarkovShocks.step 1 1)^[n] x) * a
        + (1 - (MarkovShocks.step 1 1)^[n] x) * b)
      Filter.atTop (nhds L) := by
  rintro ⟨L, hL⟩
  apply MarkovShocks.no_convergence_flip (x := x) hx
  refine ⟨(L - b) / (a - b), ?_⟩
  have hab' : a - b ≠ 0 := sub_ne_zero.mpr hab
  have h2 := (hL.sub_const b).div_const (a - b)
  have hfun : (fun n => (((MarkovShocks.step 1 1)^[n] x) * a
        + (1 - (MarkovShocks.step 1 1)^[n] x) * b - b) / (a - b))
      = fun n => (MarkovShocks.step 1 1)^[n] x :=
    funext fun n => by field_simp; ring
  rw [hfun] at h2
  exact h2

end ComputeDemandMarkovProcess

#print axioms ComputeDemandMarkovProcess.demand_admissible
#print axioms ComputeDemandMarkovProcess.clearing_statewise
#print axioms ComputeDemandMarkovProcess.firm_leg_statewise
#print axioms ComputeDemandMarkovProcess.stationary_mean_demand
#print axioms ComputeDemandMarkovProcess.two_state_mean_demand
#print axioms ComputeDemandMarkovProcess.persistence_gap
#print axioms ComputeDemandMarkovProcess.spending_not_quantity_stochastic
#print axioms ComputeDemandMarkovProcess.overload_probability_mass
#print axioms ComputeDemandMarkovProcess.degenerate_recovers
#print axioms ComputeDemandMarkovProcess.mean_demand_not_demand
#print axioms ComputeDemandMarkovProcess.flip_demand
