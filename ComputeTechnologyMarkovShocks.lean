/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import StochasticEconomy
import MarkovShocks
import MarkovStationary
import ComputeCapitalTransition
import ComputeReplacementPolicy
import HardwareObsolescenceShocks
import HeterogeneousComputeOperators
import ComputeAugmentedProduction

/-!
# Compute technology Markov shocks (Stage 1188)

Wave 5 puts the Stage 1186 reproducing economy under finite-state Markov
shocks. Stage 1187 made compute demand a Markov process; this stage is the
supply leg. Technology is state-contingent: productivity `A s`, and the
Stage 1147 depreciation split — wear `δw s`, retirement `δr s`,
obsolescence `δo s` — read off the shock state instead of the date. The
total outflow rate `δcS tech s = δw s + δr s + δo s` and the replacement
requirement `requiredS tech Kc s = δcS tech s * Kc` therefore move with
the state, capital value takes the Stage 1138 obsolescence loss state by
state, and the cheapest operator of Stage 1153 can change identity across
states.

Quantifier discipline (Wave 5): every claim is tagged *pathwise* (every
history `h : ℕ → S`), *in expectation* (one-step
`StochasticEconomy.expect`), or *stationary-law* (under a law from Stage
1110). No almost-sure claim is made anywhere in this stage; stationary
mass on a set of states is law mass, not a frequency.

**Supplied:** the kernel `P` with `Stochastic P`, productivity `A s > 0`,
the depreciation split by state with total rate below one, unit costs
`c s` and operator input prices by state where used, shares, prices.
Nothing about the shock law is derived except stationary laws and means.
**Derived:** the pathwise transition and its positivity, state-contingent
replacement, obsolescence loss incidence and its expectation, scrap
region and its stationary mass, stationary means of depreciation and
productivity, frontier cost order flips, output shares by state, and the
two NEGATIVE boundaries below.

* `transition_statewise` (pathwise): along any history,
  `Kc (n+1) = (1 - δcS tech (h n)) * Kc n + I n`, the outflow splits into
  worn, retired and obsoleted units as in Stage 1147 `stock_flow`, and
  the stock stays nonnegative. `δcS` at a fixed state is Stage 1147's
  `δc` at constant rate paths.
* `replacement_state_contingent` (pathwise): holding the stock constant
  at date `n` requires investment exactly `requiredS` at the realised
  state (Stage 1150 `required` at the dated rates); one constant
  investment number maintains a nonzero stock in at most one depreciation
  state; an obsolescence step-up raises the requirement (Stage 1150
  `obsolescence_raises_required`).
* `obsolescence_loss_statewise` (statewise, then in expectation): in a
  state whose new unit cost `c s` is at or below the pre-shock price
  `u + q * (δh + ρ)`, a unit is worth Stage 1138's `V u δh ρ (c s)`, the
  loss per unit is the cost gap capitalised,
  `((u + q * (δh + ρ)) - c s) / (δh + ρ)` (Stage 1138 `capital_loss`),
  owners bear it in proportion to shares (Stage 1138 `loss_shared`), it
  is strict when the gap is strict (Stage 1138 `loss_pos`), and the
  one-step expected loss is nonnegative.
* `scrap_region` (statewise and stationary-law): states with `c s < u`
  are Stage 1138 `negative_running_value_at_zero_scrap` states, running loses money, value is
  negative, scrap value zero loses the whole cost `q`; the complement is
  Stage 1138 `keep_running_iff`. Stationary mass on the scrap region is
  between zero and one, and positive when a scrap state carries positive
  mass: the long-run fraction of stranded capacity, stated as law mass.
* `stationary_mean_depreciation` (stationary-law): some stationary law
  exists (Stage 1110 `exists_stationary`); under it the mean total
  outflow rate lies in `[0, 1)` and mean productivity is positive. The
  two-state closed form is Stage 1041 `stationary_mean`, weights
  `q / (p + q)` and `p / (p + q)`.
* `frontier_shifts` (statewise): if the unit-cost order of two operators
  flips across two states, neither is cheapest in both states, so a fixed
  dispatch priority is optimal in at most the states where the order
  agrees; in every state feasible output costs at least frontier unit
  cost times quantity (Stage 1153 `frontier_cost`), and the cheapest
  operator still cannot serve everyone when its capacity binds (Stage
  1153 `cheapest_cannot_serve_all`).
* `output_shares_statewise` (statewise): output `Y (A s) α γ K L C` is
  positive in every state and factor payments exhaust it with shares
  `α`, `1 - α - γ`, `γ` (Stage 1167 `output_pos`, `factor_shares`).
  Here `γ` is the compute exponent throughout; no curvature parameter
  appears in this stage.
* `mean_depreciation_insufficient` (NEGATIVE, pathwise): planning
  replacement at the stationary mean outflow rate underfunds exactly in
  above-mean states. On a history staying in a state with
  `δcS tech s > mean`, investment at the mean rate leaves a positive
  shortfall `(δcS tech s - mean) * Kc n` every date, the stock strictly
  declines every date, and cumulative shortfall accounting (Stage 1150
  `shortfall_accounting`) charges the whole decline to those shortfalls.
  Mean depreciation is not sufficient for the path; persistence is what
  makes the gap cumulate.
* `reserve_not_insurance_statewise` (NEGATIVE, statewise): Stage 1138
  `reserve_not_insurance` at each state — a physical reserve maintains
  the quantity of units, not their value, in obsolescence states.
* `degenerate_regression` (regression): a constant history recovers the
  deterministic Stage 1147/1150 transition and requirement at constant
  rates, and a constant outflow rate has that constant as its stationary
  mean under every law. The stochastic layer contains the deterministic
  one.

**Built on.** Stage 1040 (`Stochastic`, `expect`), Stage 1041
(`stationary_mean`), Stage 1110 (`Law`, `exists_stationary`), Stage 1147
(`δc` and the stock-flow form), Stage 1150
(`required`, `shortfall`, `obsolescence_raises_required`,
`shortfall_accounting`), Stage
1138 (`V`, `capital_loss`, `loss_pos`, `loss_shared`, `negative_running_value_at_zero_scrap`,
`keep_running_iff`, `reserve_not_insurance`), Stage 1153 (`unitCostOp`,
`FeasibleOp`, `frontier_cost`, `cheapest_cannot_serve_all`), Stage 1167
(`Y`, `rentC`, `wageC`, `rC`, `output_pos`, `factor_shares`).

**Status: PARTIAL.** Technology shocks are supplied objects: the kernel,
`A s`, the depreciation split by state and costs are not derived from
household or firm choices, and no equilibrium price process is solved
here (dispatch under shocks is Stage 1191, the stochastic economy Stage
1193). Obsolescence incidence is the one-date Stage 1138 valuation read
state by state, not a priced risk premium before arrival. Stationary
means are under some stationary law whose existence Stage 1110 gives;
uniqueness and convergence need ergodicity hypotheses that are supplied,
never derived, and no almost-sure frequency or ruin statement is made.

**Not claimed.** Any number about real hardware, real depreciation rates
or a real economy. Dividends or reserves as insurance against value loss.
-/

namespace ComputeTechnologyMarkovShocks

open scoped BigOperators
open Finset

variable {S : Type*} [Fintype S]

/-- Technology shocks: a finite-state Markov kernel, state-contingent
productivity, and the Stage 1147 wear / retirement / obsolescence split
by state, total outflow rate below one in every state. All supplied. -/
structure TechShock (S : Type*) [Fintype S] where
  P : S → S → ℝ
  hP : StochasticEconomy.Stochastic P
  A : S → ℝ
  hA : ∀ s, 0 < A s
  δw : S → ℝ
  δr : S → ℝ
  δo : S → ℝ
  hδ : ∀ s, 0 ≤ δw s ∧ 0 ≤ δr s ∧ 0 ≤ δo s ∧ δw s + δr s + δo s < 1

/-- Total outflow rate in state `s`: wear plus retirement plus
obsolescence, the state-contingent form of Stage 1147's `δc`. -/
def δcS (tech : TechShock S) (s : S) : ℝ := tech.δw s + tech.δr s + tech.δo s

/-- Replacement requirement at stock `Kc` in state `s`: units that must
be bought that date to hold the stock where it is. -/
def requiredS (tech : TechShock S) (Kc : ℝ) (s : S) : ℝ := δcS tech s * Kc

/-- Compute capital along a history: leaves through wear, retirement and
obsolescence at the realised state's total rate, receives investment
`I n`. Pathwise object; no law on histories is used. -/
def kcPath (tech : TechShock S) (h : ℕ → S) (I : ℕ → ℝ) (Kc0 : ℝ) : ℕ → ℝ
  | 0 => Kc0
  | n + 1 => (1 - δcS tech (h n)) * kcPath tech h I Kc0 n + I n

/-- Mean of a state-contingent quantity under a law `μ` on states. -/
def meanUnder (μ : S → ℝ) (f : S → ℝ) : ℝ := ∑ s, μ s * f s

/-- Stationary mass on the scrap region `{s | c s < u}`: law mass, not
an almost-sure frequency. -/
noncomputable def scrapMass (μ : S → ℝ) (c : S → ℝ) (u : ℝ) : ℝ :=
  ∑ s, if c s < u then μ s else 0

/-- **Pathwise transition.** Along any history the stock obeys the Stage
1147 stock-flow identity with dated rates read off the realised state,
the outflow splits into worn, retired and obsoleted units, `δcS` at a
fixed state is Stage 1147's `δc` at constant paths, and positivity is
preserved on every history. -/
theorem transition_statewise (tech : TechShock S) (h : ℕ → S) (I : ℕ → ℝ)
    (Kc0 : ℝ) :
    (∀ n, kcPath tech h I Kc0 (n + 1)
      = (1 - δcS tech (h n)) * kcPath tech h I Kc0 n + I n) ∧
    (∀ n, δcS tech (h n) * kcPath tech h I Kc0 n
      = tech.δw (h n) * kcPath tech h I Kc0 n
        + tech.δr (h n) * kcPath tech h I Kc0 n
        + tech.δo (h n) * kcPath tech h I Kc0 n) ∧
    (∀ s, δcS tech s
      = ComputeCapitalTransition.δc (fun _ => tech.δw s) (fun _ => tech.δr s)
          (fun _ => tech.δo s) 0) ∧
    (0 ≤ Kc0 → (∀ n, 0 ≤ I n) → ∀ n, 0 ≤ kcPath tech h I Kc0 n) := by
  refine ⟨fun n => by rw [kcPath], fun n => by unfold δcS; ring,
    fun s => by simp [δcS, ComputeCapitalTransition.δc], ?_⟩
  intro hKc0 hI n
  induction n with
  | zero => exact hKc0
  | succ n ih =>
    rw [kcPath]
    have hδ := tech.hδ (h n)
    have hlt : δcS tech (h n) < 1 := by unfold δcS; linarith [hδ.2.2.2]
    exact add_nonneg (mul_nonneg (by linarith) ih) (hI n)

/-- **Replacement is state-contingent (pathwise).** Holding the stock
constant at date `n` requires investment exactly `requiredS` at the
realised state, which is Stage 1150's `required` at the dated rates; a
single constant investment number maintains a nonzero stock in at most
one depreciation state; an obsolescence step-up raises the requirement
that date by the step times the stock. -/
theorem replacement_state_contingent (tech : TechShock S) (h : ℕ → S)
    (I : ℕ → ℝ) (Kc0 : ℝ) (n : ℕ) :
    (kcPath tech h I Kc0 (n + 1) = kcPath tech h I Kc0 n
      ↔ I n = requiredS tech (kcPath tech h I Kc0 n) (h n)) ∧
    (requiredS tech (kcPath tech h I Kc0 n) (h n)
      = ComputeReplacementPolicy.required (kcPath tech h I Kc0)
          (fun k => tech.δw (h k)) (fun k => tech.δr (h k))
          (fun k => tech.δo (h k)) n) ∧
    (∀ (Ibar Kc : ℝ) (s₁ s₂ : S), Kc ≠ 0 → Ibar = requiredS tech Kc s₁ →
      Ibar = requiredS tech Kc s₂ → δcS tech s₁ = δcS tech s₂) ∧
    (∀ Δ : ℝ, ComputeReplacementPolicy.required (kcPath tech h I Kc0)
          (fun k => tech.δw (h k)) (fun k => tech.δr (h k))
          (fun k => tech.δo (h k) + Δ) n
        = ComputeReplacementPolicy.required (kcPath tech h I Kc0)
            (fun k => tech.δw (h k)) (fun k => tech.δr (h k))
            (fun k => tech.δo (h k)) n
          + Δ * kcPath tech h I Kc0 n) := by
  refine ⟨?_, ?_, ?_, fun Δ =>
    ComputeReplacementPolicy.obsolescence_raises_required
      (Kc := kcPath tech h I Kc0) (δw := fun k => tech.δw (h k))
      (δr := fun k => tech.δr (h k)) (δo := fun k => tech.δo (h k)) Δ n⟩
  · rw [kcPath]
    unfold requiredS
    have heq : (1 - δcS tech (h n)) * kcPath tech h I Kc0 n
        = kcPath tech h I Kc0 n - δcS tech (h n) * kcPath tech h I Kc0 n := by
      ring
    rw [heq]
    constructor <;> intro h' <;> linarith
  · unfold requiredS δcS ComputeReplacementPolicy.required
    dsimp only
  · intro Ibar Kc s₁ s₂ hKc h₁ h₂
    unfold requiredS at h₁ h₂
    exact mul_right_cancel₀ hKc (by linarith)

/-- **Obsolescence loss incidence, statewise and in expectation.** In a
state whose new unit cost `c s` is at or below the pre-shock price
`u + q * (δh + ρ)`, the per-unit loss is the cost gap capitalised
(Stage 1138 `capital_loss`), owners bear it in proportion to shares
(Stage 1138 `loss_shared`), it is strict when the gap is strict (Stage
1138 `loss_pos`), and the one-step expected loss from any state is
nonnegative when every reachable state's cost is at or below the
pre-shock price. -/
theorem obsolescence_loss_statewise {H : Type*} [Fintype H]
    (tech : TechShock S) (c : S → ℝ) (q u δh ρ : ℝ) (hr : 0 < δh + ρ)
    (α : H → ℝ) (hα : ∀ i, 0 ≤ α i) (hsum : ∑ i, α i = 1) (s : S)
    (hc : c s ≤ u + q * (δh + ρ)) :
    HardwareObsolescenceShocks.V u δh ρ (c s)
        = q - ((u + q * (δh + ρ)) - c s) / (δh + ρ) ∧
      (∑ i, α i * (q - HardwareObsolescenceShocks.V u δh ρ (c s)))
        = q - HardwareObsolescenceShocks.V u δh ρ (c s) ∧
      (∀ i, 0 ≤ α i * (q - HardwareObsolescenceShocks.V u δh ρ (c s))) ∧
      (c s < u + q * (δh + ρ) →
        0 < q - HardwareObsolescenceShocks.V u δh ρ (c s)) ∧
      (∀ s₀ : S, (∀ s', c s' ≤ u + q * (δh + ρ)) →
        0 ≤ StochasticEconomy.expect tech.P
          (fun s' => q - HardwareObsolescenceShocks.V u δh ρ (c s')) s₀) := by
  have hloss := HardwareObsolescenceShocks.capital_loss (q := q) (u := u)
    (δh := δh) (ρ := ρ) hr (c s)
  have hshared := HardwareObsolescenceShocks.loss_shared (q := q) (u := u)
    (δh := δh) (ρ := ρ) α hα hsum hr hc
  refine ⟨hloss, hshared.1, hshared.2, fun hlt => ?_, fun s₀ hall => ?_⟩
  · have := HardwareObsolescenceShocks.loss_pos (q := q) (u := u)
      (δh := δh) (ρ := ρ) hr hlt
    linarith
  · unfold StochasticEconomy.expect
    refine Finset.sum_nonneg fun s' _ => mul_nonneg (tech.hP.1 s₀ s') ?_
    have h' := HardwareObsolescenceShocks.capital_loss (q := q) (u := u)
      (δh := δh) (ρ := ρ) hr (c s')
    have hnn : 0 ≤ ((u + q * (δh + ρ)) - c s') / (δh + ρ) :=
      div_nonneg (by linarith [hall s']) hr.le
    linarith

/-- **The scrap region and its stationary mass.** States with `c s < u`
are Stage 1138 `negative_running_value_at_zero_scrap` states; the complement keeps running exactly
when cash flow is nonnegative (Stage 1138 `keep_running_iff`); under any
law the scrap mass lies in `[0, 1]` and is positive when a scrap state
carries positive mass. Law mass only: no frequency claim. -/
theorem scrap_region (_tech : TechShock S) (c : S → ℝ) (q u δh ρ : ℝ)
    (hr : 0 < δh + ρ) (μ : S → ℝ) (hμ : MarkovStationary.Law μ) :
    (∀ s, c s < u → c s - u < 0 ∧ HardwareObsolescenceShocks.V u δh ρ (c s) < 0
      ∧ max (HardwareObsolescenceShocks.V u δh ρ (c s)) 0 = 0
      ∧ q - max (HardwareObsolescenceShocks.V u δh ρ (c s)) 0 = q) ∧
    (∀ s, u ≤ c s ↔ 0 ≤ c s - u) ∧
    0 ≤ scrapMass μ c u ∧ scrapMass μ c u ≤ 1 ∧
    (∀ s, c s < u → 0 < μ s → 0 < scrapMass μ c u) := by
  have hterm : ∀ s, 0 ≤ (if c s < u then μ s else 0) := by
    intro s
    split_ifs
    · exact hμ.1 s
    · exact le_rfl
  refine ⟨fun s hs => HardwareObsolescenceShocks.negative_running_value_at_zero_scrap (q := q) (u := u)
      (δh := δh) (ρ := ρ) hr hs,
    fun s => (HardwareObsolescenceShocks.keep_running_iff (u := u) (c s)).symm,
    Finset.sum_nonneg fun s _ => hterm s, ?_, fun s hs hμs => ?_⟩
  · calc scrapMass μ c u ≤ ∑ s, μ s := by
          unfold scrapMass
          refine Finset.sum_le_sum fun s _ => ?_
          split_ifs
          · exact le_rfl
          · exact hμ.1 s
      _ = 1 := hμ.2
  · have hle := Finset.single_le_sum (f := fun s => if c s < u then μ s else 0)
      (fun s _ => hterm s) (Finset.mem_univ s)
    simp only [hs, ↓reduceIte] at hle
    unfold scrapMass
    linarith

/-- **Stationary means of depreciation and productivity
(stationary-law).** Some stationary law exists (Stage 1110
`exists_stationary`); under it mean total outflow lies in `[0, 1)` and
mean productivity is positive. The two-state closed form is Stage 1041
`stationary_mean`. Mean depreciation being below one does not make it
sufficient for the path: see `mean_depreciation_insufficient`. -/
theorem stationary_mean_depreciation [Nonempty S] (tech : TechShock S) :
    ∃ μ : S → ℝ, MarkovStationary.Law μ ∧ InvariantLaws.Stationary tech.P μ ∧
      0 ≤ meanUnder μ (δcS tech) ∧ meanUnder μ (δcS tech) < 1 ∧
      0 < meanUnder μ tech.A ∧
      ∀ (p q : ℝ) (s₁ s₂ : S), 0 < p + q →
        MarkovShocks.mean p q (δcS tech s₁) (δcS tech s₂)
          = (q * δcS tech s₁ + p * δcS tech s₂) / (p + q) ∧
        MarkovShocks.mean p q (tech.A s₁) (tech.A s₂)
          = (q * tech.A s₁ + p * tech.A s₂) / (p + q) := by
  obtain ⟨μ, hμ, hstat⟩ := MarkovStationary.exists_stationary (P := tech.P)
    tech.hP.1 tech.hP.2
  have hex : ∃ s, 0 < μ s := by
    by_contra hcon
    push Not at hcon
    have hzero : ∑ s, μ s = 0 :=
      Finset.sum_eq_zero fun s _ => le_antisymm (hcon s) (hμ.1 s)
    rw [hμ.2] at hzero
    norm_num at hzero
  obtain ⟨s₀, hs₀⟩ := hex
  have hδnn : ∀ s, 0 ≤ δcS tech s := by
    intro s
    have hδ := tech.hδ s
    unfold δcS
    linarith [hδ.1, hδ.2.1, hδ.2.2.1]
  have hδlt : ∀ s, δcS tech s < 1 := by
    intro s
    have hδ := tech.hδ s
    unfold δcS
    linarith [hδ.2.2.2]
  refine ⟨μ, hμ, hstat,
    Finset.sum_nonneg fun s _ => mul_nonneg (hμ.1 s) (hδnn s), ?_, ?_,
    fun p q s₁ s₂ h => ⟨MarkovShocks.stationary_mean (p := p) (q := q)
        (a := δcS tech s₁) (b := δcS tech s₂) h,
      MarkovShocks.stationary_mean (p := p) (q := q)
        (a := tech.A s₁) (b := tech.A s₂) h⟩⟩
  · calc meanUnder μ (δcS tech) < ∑ s, μ s * 1 := by
          unfold meanUnder
          refine Finset.sum_lt_sum
            (fun s _ => mul_le_mul_of_nonneg_left (hδlt s).le (hμ.1 s))
            ⟨s₀, Finset.mem_univ s₀,
              mul_lt_mul_of_pos_left (hδlt s₀) hs₀⟩
      _ = 1 := by simp [hμ.2]
  · unfold meanUnder
    refine Finset.sum_pos'
      (fun s _ => mul_nonneg (hμ.1 s) (tech.hA s).le)
      ⟨s₀, Finset.mem_univ s₀, mul_pos hs₀ (tech.hA s₀)⟩

omit [Fintype S] in
/-- **The frontier shifts across states (statewise).** If the unit-cost
order of two operators flips across two states, neither operator is
cheapest in both, so a fixed dispatch priority is optimal in at most the
states where the order agrees. In every state, feasible output costs at
least frontier unit cost times quantity (Stage 1153 `frontier_cost`),
and a capacity-bound cheapest operator cannot serve everyone (Stage 1153
`cheapest_cannot_serve_all`). -/
theorem frontier_shifts {J ι : Type*} [Fintype J] [Fintype ι]
    (a : J → ι → ℝ) (cap : J → ℕ → ℝ) (qS : S → ι → ℝ)
    (j₁ j₂ : J) (s₁ s₂ : S)
    (hflip₁ : HeterogeneousComputeOperators.unitCostOp (qS s₁) a j₁
      < HeterogeneousComputeOperators.unitCostOp (qS s₁) a j₂)
    (hflip₂ : HeterogeneousComputeOperators.unitCostOp (qS s₂) a j₂
      < HeterogeneousComputeOperators.unitCostOp (qS s₂) a j₁) :
    (¬ ∀ k, HeterogeneousComputeOperators.unitCostOp (qS s₂) a j₁
      ≤ HeterogeneousComputeOperators.unitCostOp (qS s₂) a k) ∧
    (¬ ∀ k, HeterogeneousComputeOperators.unitCostOp (qS s₁) a j₂
      ≤ HeterogeneousComputeOperators.unitCostOp (qS s₁) a k) ∧
    (∀ (s : S) (j : J) (n : ℕ) (Q : ℝ) (X : ι → ℝ), (∀ k, 0 ≤ qS s k) →
      HeterogeneousComputeOperators.FeasibleOp a cap j n Q X →
      HeterogeneousComputeOperators.unitCostOp (qS s) a j * Q
        ≤ ∑ k, qS s k * X k) ∧
    (∀ (s : S) (j₀ : J) (n : ℕ) (Q : J → ℝ), (∀ j, 0 ≤ Q j) →
      (∀ j, Q j ≤ cap j n) →
      (∀ j, j ≠ j₀ → HeterogeneousComputeOperators.unitCostOp (qS s) a j₀
        < HeterogeneousComputeOperators.unitCostOp (qS s) a j) →
      cap j₀ n < ∑ j, Q j →
      (∃ j, j ≠ j₀ ∧ 0 < Q j) ∧
        HeterogeneousComputeOperators.unitCostOp (qS s) a j₀ * (∑ j, Q j)
          < ∑ j, HeterogeneousComputeOperators.unitCostOp (qS s) a j * Q j) := by
  refine ⟨fun hcheap => by have := hcheap j₂; linarith,
    fun hcheap => by have := hcheap j₁; linarith,
    fun s j n Q X hq hF =>
      HeterogeneousComputeOperators.frontier_cost (a := a) (q := qS s)
        (cap := cap) hq hF,
    fun s j₀ n Q hQ hcapQ hcheap hshort =>
      HeterogeneousComputeOperators.cheapest_cannot_serve_all (a := a)
        (q := qS s) (cap := cap) hQ hcapQ hcheap hshort⟩

/-- **Output and factor shares by state (statewise).** With productivity
read off the state, output is positive and factor payments exhaust it
with shares `α`, `1 - α - γ`, `γ` in every state (Stage 1167
`output_pos`, `factor_shares`). `γ` is the compute exponent. -/
theorem output_shares_statewise (tech : TechShock S) (α γ K L C : ℝ)
    (hK : 0 < K) (hL : 0 < L) (hC : 0 < C) :
    ∀ s, 0 < ComputeAugmentedProduction.Y (tech.A s) α γ K L C ∧
      ComputeAugmentedProduction.rentC (tech.A s) α γ K L C * K
        = α * ComputeAugmentedProduction.Y (tech.A s) α γ K L C ∧
      ComputeAugmentedProduction.wageC (tech.A s) α γ K L C * L
        = (1 - α - γ) * ComputeAugmentedProduction.Y (tech.A s) α γ K L C ∧
      ComputeAugmentedProduction.rC (tech.A s) α γ K L C * C
        = γ * ComputeAugmentedProduction.Y (tech.A s) α γ K L C := by
  intro s
  obtain ⟨h₁, h₂, h₃⟩ := ComputeAugmentedProduction.factor_shares
    (tech.A s) α γ K L C hK hL hC
  exact ⟨ComputeAugmentedProduction.output_pos (tech.A s) α γ K L C
    (tech.hA s) hK hL hC, h₁, h₂, h₃⟩

/-- **NEGATIVE: mean depreciation is insufficient (pathwise).** Planning
replacement at the stationary mean outflow rate underfunds exactly in
above-mean states. On a history staying in a state whose total rate
exceeds the mean, investment at the mean rate leaves the positive
shortfall `(δcS tech s - mean) * Kc n` every date (Stage 1150
`shortfall`), the stock stays positive and strictly declines every
date, and cumulative shortfall accounting (Stage 1150
`shortfall_accounting`) charges the whole decline to those shortfalls.
Persistence in the bad state is what makes the mean-rate rule fail
cumulatively; no mean, however computed, repairs a persistent run. -/
theorem mean_depreciation_insufficient (tech : TechShock S) (μ : S → ℝ)
    (hμ : MarkovStationary.Law μ) (s : S)
    (hbad : meanUnder μ (δcS tech) < δcS tech s)
    (h : ℕ → S) (hconst : ∀ n, h n = s) (I : ℕ → ℝ) (Kc0 : ℝ)
    (hKc0 : 0 < Kc0)
    (hI : ∀ n, I n = meanUnder μ (δcS tech) * kcPath tech h I Kc0 n) :
    (∀ n, 0 < kcPath tech h I Kc0 n) ∧
    (∀ n, kcPath tech h I Kc0 (n + 1) < kcPath tech h I Kc0 n) ∧
    (∀ n, ComputeReplacementPolicy.shortfall (kcPath tech h I Kc0) I
          (fun k => tech.δw (h k)) (fun k => tech.δr (h k))
          (fun k => tech.δo (h k)) n
        = (δcS tech s - meanUnder μ (δcS tech)) * kcPath tech h I Kc0 n) ∧
    (∀ T : ℕ, kcPath tech h I Kc0 T
      = Kc0 - ∑ n ∈ Finset.range T,
          ComputeReplacementPolicy.shortfall (kcPath tech h I Kc0) I
            (fun k => tech.δw (h k)) (fun k => tech.δr (h k))
            (fun k => tech.δo (h k)) n) := by
  have hmean_nn : 0 ≤ meanUnder μ (δcS tech) := by
    unfold meanUnder
    refine Finset.sum_nonneg fun s' _ => mul_nonneg (hμ.1 s') ?_
    have hδ := tech.hδ s'
    unfold δcS
    linarith [hδ.1, hδ.2.1, hδ.2.2.1]
  have hδlt : δcS tech s < 1 := by
    have hδ := tech.hδ s
    unfold δcS
    linarith [hδ.2.2.2]
  have hstep : ∀ n, kcPath tech h I Kc0 (n + 1)
      = (1 - δcS tech s + meanUnder μ (δcS tech)) * kcPath tech h I Kc0 n := by
    intro n
    rw [kcPath, hI n, hconst n]
    ring
  have hpos : ∀ n, 0 < kcPath tech h I Kc0 n := by
    intro n
    induction n with
    | zero => exact hKc0
    | succ n ih =>
      rw [hstep n]
      exact mul_pos (by linarith) ih
  refine ⟨hpos, fun n => ?_, fun n => ?_, fun T => ?_⟩
  · rw [hstep n]
    have hfactor : 1 - δcS tech s + meanUnder μ (δcS tech) < 1 := by
      linarith
    have := mul_lt_mul_of_pos_right hfactor (hpos n)
    simpa using this
  · unfold ComputeReplacementPolicy.shortfall
      ComputeReplacementPolicy.required
    dsimp only
    rw [hI n, hconst n]
    unfold δcS
    ring
  · have hKc : ∀ n, kcPath tech h I Kc0 (n + 1)
        = (1 - (tech.δw (h n) + tech.δr (h n) + tech.δo (h n)))
            * kcPath tech h I Kc0 n + I n := by
      intro n
      rw [kcPath]
      unfold δcS
      ring
    have hacc := ComputeReplacementPolicy.shortfall_accounting
      (Kc := kcPath tech h I Kc0) (I := I) (δw := fun k => tech.δw (h k))
      (δr := fun k => tech.δr (h k)) (δo := fun k => tech.δo (h k)) hKc T
    have h0 : kcPath tech h I Kc0 0 = Kc0 := by simp [kcPath]
    rw [h0] at hacc
    exact hacc

/-- **NEGATIVE: a reserve is not insurance, statewise.** Stage 1138
`reserve_not_insurance` read at each state: a physical reserve of `B`
units maintained at the wear rate keeps the quantity at `B` on every
date, while the value loss in an obsolescence state is the capitalised
cost gap times `B`, strictly positive when the new cost is below the
pre-shock price. Quantity is maintained; value is not. -/
theorem reserve_not_insurance_statewise (_tech : TechShock S) (c : S → ℝ)
    (q u δh ρ : ℝ) (hr : 0 < δh + ρ) (B : ℝ) (hB : 0 < B) (s : S)
    (hc : c s < u + q * (δh + ρ)) :
    (∀ n, CapacityReplacement.K δh (δh * B) B n = B) ∧
      B * q - B * HardwareObsolescenceShocks.V u δh ρ (c s)
        = B * ((u + q * (δh + ρ)) - c s) / (δh + ρ) ∧
      0 < B * q - B * HardwareObsolescenceShocks.V u δh ρ (c s) := by
  have hres := HardwareObsolescenceShocks.reserve_not_insurance (q := q)
    (u := u) (δh := δh) (ρ := ρ) hr B (c s) 0
  refine ⟨fun n => (HardwareObsolescenceShocks.reserve_not_insurance
      (q := q) (u := u) (δh := δh) (ρ := ρ) hr B (c s) n).1, hres.2, ?_⟩
  rw [hres.2]
  exact div_pos (mul_pos hB (by linarith)) hr

/-- **Degenerate-kernel regression.** A constant history recovers the
deterministic transition at the constant total rate, which is Stage
1147's `δc` at constant paths; the requirement is Stage 1150's
`required` at constant paths; a constant outflow rate is its own
stationary mean under every law, and if every state has the same total
rate the mean is that rate. The stochastic layer contains the
deterministic Stage 1147/1150 layer, not merely resembles it. -/
theorem degenerate_regression (tech : TechShock S) (s₀ : S) (μ : S → ℝ)
    (hμ : MarkovStationary.Law μ) (I : ℕ → ℝ) (Kc0 : ℝ) :
    (∀ n, kcPath tech (fun _ => s₀) I Kc0 (n + 1)
      = (1 - δcS tech s₀) * kcPath tech (fun _ => s₀) I Kc0 n + I n) ∧
    (δcS tech s₀
      = ComputeCapitalTransition.δc (fun _ => tech.δw s₀)
          (fun _ => tech.δr s₀) (fun _ => tech.δo s₀) 0) ∧
    (meanUnder μ (fun _ => δcS tech s₀) = δcS tech s₀) ∧
    (∀ Kc : ℝ, requiredS tech Kc s₀
      = ComputeReplacementPolicy.required (fun _ => Kc)
          (fun _ => tech.δw s₀) (fun _ => tech.δr s₀)
          (fun _ => tech.δo s₀) 0) ∧
    ((∀ s, δcS tech s = δcS tech s₀) → meanUnder μ (δcS tech) = δcS tech s₀) := by
  have hmean_const : meanUnder μ (fun _ => δcS tech s₀) = δcS tech s₀ := by
    unfold meanUnder
    dsimp only
    rw [← Finset.sum_mul, hμ.2, one_mul]
  refine ⟨fun n => by rw [kcPath],
    by simp [δcS, ComputeCapitalTransition.δc], hmean_const,
    fun Kc => by
      unfold requiredS δcS ComputeReplacementPolicy.required
      dsimp only,
    fun hall => ?_⟩
  have heq : meanUnder μ (δcS tech) = meanUnder μ (fun _ => δcS tech s₀) := by
    unfold meanUnder
    exact Finset.sum_congr rfl fun s _ => by rw [hall s]
  rw [heq, hmean_const]

end ComputeTechnologyMarkovShocks

#print axioms ComputeTechnologyMarkovShocks.transition_statewise
#print axioms ComputeTechnologyMarkovShocks.replacement_state_contingent
#print axioms ComputeTechnologyMarkovShocks.obsolescence_loss_statewise
#print axioms ComputeTechnologyMarkovShocks.scrap_region
#print axioms ComputeTechnologyMarkovShocks.stationary_mean_depreciation
#print axioms ComputeTechnologyMarkovShocks.frontier_shifts
#print axioms ComputeTechnologyMarkovShocks.output_shares_statewise
#print axioms ComputeTechnologyMarkovShocks.mean_depreciation_insufficient
#print axioms ComputeTechnologyMarkovShocks.reserve_not_insurance_statewise
#print axioms ComputeTechnologyMarkovShocks.degenerate_regression
