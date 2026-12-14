/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import ComputeInvestment

/-!
# Operator capacity investment (Stage 1161)

Every stage so far supplies capacity: Stage 1153/1154 take `cap j` as given,
Stage 1155 takes the additions allocation as a supplied policy, and
Stage 1135/1160 price capacity nobody chose. Stage 1125 chose hardware for
one operator against a supplied price (`hardware_optimal`, `threshold_iff`);
Stage 1136 chose the input mix for one operator. Nobody has chosen capacity
**against other operators choosing capacity**, where each operator's
investment depresses the price all of them receive. This stage is that game:
operators simultaneously choose next-period serviceable capacity, spending
`M` clears at price `M / ∑ K` (Stage 1155's full regime), and payoff is the
revenue share of spending net of unit capacity cost `c + u`, where `c` is
operating cost and `u` is the holding/replacement charge (instantiated as
`q * δc + holding`, so only capacity rent, not shared-input rent, is operator
income — compare Stage 1160's rent decomposition). Equilibrium investment
is characterised exactly in the symmetric case, including the markup
`(c + u) / (n - 1)` sustained by strategic restraint and the fraction
`(n - 1) / n` of long-run competitive capacity that finite-operator
equilibrium installs.

Scope discipline: one investment round against stated spending `M`, in the
full regime, capacities then dispatched by Stage 1154. Stage 1158 chose
dispatched quantity given capacity under linear demand; here capacity itself
is chosen under spending demand — a different margin, and the payoff algebra
below is proved directly rather than cited from Stage 1158. Entry is
Stage 1157, dynamic adjustment Stage 1162, the long-run equilibrium
Stage 1163.

**Supplied:** spending `M`, costs `c, u`, the operator set, the full-regime
price form, the irreversibility convention in the instantiation lemma.
**Derived:** the best-response characterisation, symmetric Nash existence
with exact price/capacity/profit, the markup and underinvestment fraction,
the cartel and competitive comparisons, the entry boundary, and the
bottleneck blockage.

* `payoff_difference_factorisation`: the engine. Own payoff as a function of
  own capacity `k` against rivals' total `R` satisfies the exact identity
  `π(k) - π(k') = (k - k') * (M * R / ((k + R) * (k' + R)) - (c + u))`.
  No calculus: best response is read off the sign of the bracket. The term
  `M * R / (k + R)^2` at the current capacity is the marginal revenue of
  capacity, of which the business-stealing part — revenue taken from rivals'
  shares rather than created — is privately valuable and socially a transfer.
* `best_response_iff`: `K j` is a best response iff either the corner
  `K j = 0 ∧ M ≤ (c + u) * ∑ i, K i` or the interior condition
  `M * (∑ i ≠ j, K i) = (c + u) * (∑ i, K i)^2`. Necessity is by explicit
  deviations, not limits.
* `symmetric_nash_exists`: with `n ≥ 2` operators, `K j = M (n-1) / (n^2 (c+u))`
  for all `j` is Nash, total capacity `M (n-1) / (n (c+u))`, price
  `n (c+u) / (n-1)`, per-operator profit `M / n^2`. Existence by explicit
  construction; no fixed-point theorem is claimed and asymmetric-cost
  existence is not claimed.
* `nash_markup_and_underinvestment`: markup `(c+u)/(n-1) > 0` and capacity
  the fraction `(n-1)/n` of the competitive `M / (c+u)` at which price equals
  full unit cost including replacement (Stage 1163's aggregate; Stage 1137
  `zero_profits` is that benchmark). With `u = q * δc + holding`, Nash rent
  per unit exceeds replacement-plus-holding by the markup, so replacement is
  funded at Nash: strategic restraint, not scarcity of funds, holds capacity
  below competitive.
* `nash_not_planner` (NEGATIVE): equilibrium investment is neither
  joint-profit-maximising nor output-maximising, in opposite directions.
  Joint profit is `M - (c+u) * ∑ K`, decreasing in total capacity, so a
  cartel restricts below Nash toward the degenerate monopoly corner; Nash
  total capacity is below competitive, so buyers get less than Stage 1163.
  No welfare theorem is claimed (Stage 1166).
* `entry_deterrence_boundary`: an inactive operator stays out iff
  `M ≤ (c+u) * ∑ K`; above that boundary a strictly positive deviation
  strictly improves. The inequality Stages 1157/1163 consume; entry itself
  is not modelled here.
* `investment_instantiation`: additions `K j - (1 - δc) * cap j` aggregate
  and price at `q` exactly, are non-negative under irreversibility
  (`K j ≥ (1 - δc) * cap j`: capacity cannot be uninstalled below surviving
  stock; resale, Stage 1148, is the exit margin, cited not modelled), and
  with `u = q * δc + holding` payoff is revenue net of operating,
  replacement and holding charges. The additions enter Stage 1147
  `stock_flow` and Stage 1149 capex; dispatch of `K` at price `M / ∑ K` is
  Stage 1155 full-regime clearing.
* `tied_input_blocks_investment` (NEGATIVE): if a shared input caps
  dispatched output at `B` below chosen capacity, capacity above `B` earns
  no revenue (Stage 1151 bottleneck idle) and payoff is strictly decreasing
  there: no best response sits above the input bound, so hardware investment
  alone cannot relax a grid bottleneck, and with tied grid/cooling
  (Stage 1160) unilateral input investment is stranded.
* `monopoly_degenerate` (NEGATIVE): with no rivals there is no best
  response at all under fixed spending — positive capacity is improved by
  halving, zero capacity by investing a little. The single-operator problem
  is bang-bang at a supplied price, which is Stage 1125's threshold
  (`price_given_threshold`); this stage does not pretend the game
  generalises it smoothly.

**Built on.** Stage 1125 (`threshold_iff`, `hardware_optimal` — one operator,
price given; the game content here, share-stealing and the markup
`(c+u)/(n-1)`, has no predecessor), Stage 1154/1155 (dispatch and the
full-regime price `M / ∑ cap`), Stage 1150 (required replacement `δc * Kc`;
investment here is gross additions), Stage 1160 (only capacity rent funds
replacement), Stage 1133 `long_run_iff` and Stage 1137 `zero_profits` (the
competitive benchmark).

**Status: PARTIAL.** The symmetric equilibrium is exact and best response is
characterised in general, but costs are symmetric in the headline result,
asymmetric existence, repeated-game equilibria, entry dynamics, welfare
ranking and demand feedback are not derived, and spending `M` and costs are
supplied, not priced inside the economy.

**Not claimed.** Any number about a real economy.
-/

namespace OperatorCapacityInvestment

open scoped BigOperators
open Finset

variable {J : Type*} [Fintype J] [DecidableEq J]

/-- Operator payoff from chosen capacities `K`, full regime: revenue share
of spending at clearing price `M / ∑ K`, net of unit capacity cost `c + u`
(operating cost plus holding/replacement charge). -/
noncomputable def investPayoff (M c u : ℝ) (K : J → ℝ) (j : J) : ℝ :=
  M * K j / ∑ i, K i - (c + u) * K j

/-- Nash equilibrium of the capacity game: capacities non-negative, total
positive, and no operator gains by unilaterally changing its capacity. -/
def InvestNash (M c u : ℝ) (K : J → ℝ) : Prop :=
  (∀ j, 0 ≤ K j) ∧ 0 < ∑ i, K i ∧
  ∀ j, ∀ K' : ℝ, 0 ≤ K' →
    investPayoff M c u (Function.update K j K') j ≤ investPayoff M c u K j

/-- Own payoff as a function of own capacity `k` against rivals' total `R`,
at unit capacity cost `w = c + u`. -/
noncomputable def ownPayoff (M w R k : ℝ) : ℝ := M * k / (k + R) - w * k

/-- Payoff under a unilateral deviation, in terms of rivals' total. -/
theorem investPayoff_update {M c u : ℝ} {K : J → ℝ} {j : J} {y : ℝ} :
    investPayoff M c u (Function.update K j y) j
      = ownPayoff M (c + u) (∑ i ∈ Finset.univ.erase j, K i) y := by
  have hsum : ∑ i, Function.update K j y i
      = y + ∑ i ∈ Finset.univ.erase j, K i := by
    have h := Finset.add_sum_erase Finset.univ (Function.update K j y)
      (Finset.mem_univ j)
    rw [Function.update_self] at h
    have herase : ∑ i ∈ Finset.univ.erase j, Function.update K j y i
        = ∑ i ∈ Finset.univ.erase j, K i := by
      apply Finset.sum_congr rfl
      intro i hi
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]
    rw [herase] at h
    linarith
  unfold investPayoff ownPayoff
  rw [Function.update_self, hsum]

/-- **The engine: exact payoff-difference factorisation.** Against rivals'
total `R`, own payoff differences factor as the capacity difference times
marginal revenue at the geometric-mean-like point minus unit cost. Best
response is read off the sign of the bracket; no calculus is used. -/
theorem payoff_difference_factorisation {M w R k k' : ℝ}
    (hk : k + R ≠ 0) (hk' : k' + R ≠ 0) :
    ownPayoff M w R k - ownPayoff M w R k'
      = (k - k') * (M * R / ((k + R) * (k' + R)) - w) := by
  unfold ownPayoff
  field_simp
  ring

/-- **Best-response characterisation.** With positive spending and unit
cost, `K j` is a best response to rivals iff it is the corner
`K j = 0` with spending covered by unit cost times total capacity, or it is
positive and marginal revenue equals unit cost,
`M * (∑ i ≠ j, K i) = (c + u) * (∑ i, K i)^2`. -/
theorem best_response_iff {M c u : ℝ} (_hM : 0 < M) (hw : 0 < c + u)
    {K : J → ℝ} (hK : ∀ i, 0 ≤ K i) (j : J) :
    (∀ y : ℝ, 0 ≤ y →
      investPayoff M c u (Function.update K j y) j
        ≤ investPayoff M c u K j) ↔
    (K j = 0 ∧ M ≤ (c + u) * ∑ i, K i) ∨
    (0 < K j ∧ M * (∑ i ∈ Finset.univ.erase j, K i)
      = (c + u) * (∑ i, K i) ^ 2) := by
  set R := ∑ i ∈ Finset.univ.erase j, K i with hRdef
  have hR : 0 ≤ R := Finset.sum_nonneg fun i _ => hK i
  have hsum : ∑ i, K i = K j + R := by
    have h := Finset.add_sum_erase Finset.univ K (Finset.mem_univ j)
    linarith
  have hown : ∀ y : ℝ, investPayoff M c u (Function.update K j y) j
      = ownPayoff M (c + u) R y := fun y => investPayoff_update
  have hcur : investPayoff M c u K j = ownPayoff M (c + u) R (K j) := by
    unfold investPayoff ownPayoff
    rw [hsum]
  constructor
  · intro hBR
    by_cases hKj : K j = 0
    · left
      refine ⟨hKj, ?_⟩
      by_contra hgt
      have hgt : (c + u) * ∑ i, K i < M := lt_of_not_ge hgt
      -- deviation δ = (M - wR) / 2w strictly improves on zero
      set δ := (M - (c + u) * R) / (2 * (c + u)) with hδdef
      have hδeq : 2 * (c + u) * δ = M - (c + u) * R := by
        rw [hδdef]; field_simp
      have hδ : 0 < δ := by
        rw [hδdef]
        apply div_pos _ (by positivity)
        rw [hsum, hKj] at hgt
        simp at hgt
        linarith
      have hdev := hBR δ hδ.le
      rw [hown, hcur, hKj] at hdev
      have hpos : 0 < ownPayoff M (c + u) R δ := by
        unfold ownPayoff
        rw [sub_pos, lt_div_iff₀ (by linarith : (0:ℝ) < δ + R)]
        have h1 := congrArg (· * δ) hδeq
        have h2 : (c + u) * R < M := by
          rw [hsum, hKj] at hgt; simpa using hgt
        nlinarith [mul_pos hδ (sub_pos.mpr h2), mul_pos hw hδ,
          sq_nonneg δ]
      have hzero : ownPayoff M (c + u) R 0 = 0 := by simp [ownPayoff]
      rw [hzero] at hdev
      linarith
    · right
      have hKjpos : 0 < K j := lt_of_le_of_ne (hK j) (Ne.symm hKj)
      refine ⟨hKjpos, ?_⟩
      by_contra hne
      rw [hsum] at hne
      -- explicit deviation toward the first-order point
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · -- M * R < w * S^2 : shrink capacity
        set S := K j + R with hSdef
        have hS : 0 < S := by positivity
        set δ := min (K j / 2) (((c + u) * S ^ 2 - M * R) / (2 * (c + u) * S))
          with hδdef
        have hδpos : 0 < δ := by
          rw [hδdef]
          apply lt_min (by linarith)
          apply div_pos (by linarith) (by positivity)
        have hδle : δ ≤ ((c + u) * S ^ 2 - M * R) / (2 * (c + u) * S) :=
          min_le_right _ _
        have hδK : δ ≤ K j / 2 := min_le_left _ _
        have hy : 0 ≤ K j - δ := by linarith
        have hdev := hBR (K j - δ) hy
        rw [hown, hcur] at hdev
        have hfact := payoff_difference_factorisation
          (M := M) (w := c + u) (R := R) (k := K j - δ) (k' := K j)
          (ne_of_gt (by linarith)) (ne_of_gt (by linarith))
        have hbracket : M * R / ((K j - δ + R) * (K j + R)) - (c + u) < 0 := by
          rw [sub_neg, div_lt_iff₀ (mul_pos (by linarith) (by linarith))]
          have hδ' : 2 * (c + u) * S * δ ≤ (c + u) * S ^ 2 - M * R := by
            rw [le_div_iff₀ (by positivity : (0:ℝ) < 2 * (c + u) * S)] at hδle
            have hcomm : δ * (2 * (c + u) * S) = 2 * (c + u) * S * δ := by ring
            linarith [hδle, hcomm]
          nlinarith [hδ', hlt, hw, hS, hKjpos, hR]
        have : (0:ℝ) < ownPayoff M (c + u) R (K j - δ)
            - ownPayoff M (c + u) R (K j) := by
          rw [hfact]
          have : K j - δ - K j = -δ := by ring
          rw [this]
          exact mul_pos_of_neg_of_neg (by linarith) hbracket
        linarith
      · -- M * R > w * S^2 : expand capacity
        set S := K j + R with hSdef
        have hS : 0 < S := by positivity
        set δ := (M * R - (c + u) * S ^ 2) / (2 * (c + u) * S) with hδdef
        have hδpos : 0 < δ := by
          rw [hδdef]
          apply div_pos (by linarith) (by positivity)
        have hδeq : 2 * (c + u) * S * δ = M * R - (c + u) * S ^ 2 := by
          rw [hδdef]; field_simp
        have hdev := hBR (K j + δ) (by linarith)
        rw [hown, hcur] at hdev
        have hfact := payoff_difference_factorisation
          (M := M) (w := c + u) (R := R) (k := K j + δ) (k' := K j)
          (by linarith) (by linarith)
        have hbracket : 0 < M * R / ((K j + δ + R) * (K j + R)) - (c + u) := by
          rw [sub_pos, lt_div_iff₀ (by positivity : (0:ℝ) < (K j + δ + R) * (K j + R))]
          nlinarith [hδeq, hgt, hw, hS, hKjpos, hR, hδpos]
        have : (0:ℝ) < ownPayoff M (c + u) R (K j + δ)
            - ownPayoff M (c + u) R (K j) := by
          rw [hfact]
          have : K j + δ - K j = δ := by ring
          rw [this]
          exact mul_pos hδpos hbracket
        linarith
  · intro h y hy
    rw [hown, hcur]
    rcases h with ⟨hKj, hMle⟩ | ⟨hKjpos, heq⟩
    · -- corner: no deviation beats zero
      rw [hKj]
      simp only [ownPayoff, zero_add, mul_zero, zero_div, sub_zero]
      rcases eq_or_lt_of_le hy with rfl | hypos
      · simp
      · rw [sub_nonpos, div_le_iff₀ (by linarith : (0:ℝ) < y + R)]
        have hMR : M ≤ (c + u) * R := by
          rw [hsum, hKj] at hMle; simpa using hMle
        nlinarith [mul_le_mul_of_nonneg_right hMR hy,
          mul_nonneg hw.le hy, mul_nonneg hR hy]
    · -- interior: factorisation sign
      rw [hsum] at heq
      have hRpos : 0 < R := by
        rcases eq_or_lt_of_le hR with hR0 | hRpos
        · rw [← hR0] at heq
          simp only [mul_zero] at heq
          have : (0:ℝ) < (c + u) * (K j + 0) ^ 2 := by positivity
          linarith
        · exact hRpos
      have hfact := payoff_difference_factorisation
        (M := M) (w := c + u) (R := R) (k := y) (k' := K j)
        (by linarith) (by linarith)
      have hle : ownPayoff M (c + u) R y - ownPayoff M (c + u) R (K j) ≤ 0 := by
        rw [hfact]
        rcases le_total y (K j) with hyK | hyK
        · apply mul_nonpos_of_nonpos_of_nonneg (by linarith)
          rw [sub_nonneg, le_div_iff₀ (by positivity : (0:ℝ) < (y + R) * (K j + R))]
          nlinarith [heq, hw, hKjpos, hRpos, hy, hyK,
            mul_le_mul_of_nonneg_left hyK (le_of_lt (mul_pos hw (by linarith : (0:ℝ) < K j + R)))]
        · apply mul_nonpos_of_nonneg_of_nonpos (by linarith)
          rw [sub_nonpos, div_le_iff₀ (by positivity : (0:ℝ) < (y + R) * (K j + R))]
          nlinarith [heq, hw, hKjpos, hRpos, hy, hyK,
            mul_le_mul_of_nonneg_left hyK (le_of_lt (mul_pos hw (by linarith : (0:ℝ) < K j + R)))]
      linarith

/-- **Symmetric Nash equilibrium, explicit.** With `n ≥ 2` operators,
positive spending and unit cost, equal capacities
`M (n-1) / (n^2 (c+u))` are Nash, with total capacity
`M (n-1) / (n (c+u))`, clearing price `n (c+u) / (n-1)` and per-operator
profit `M / n^2`. Existence by construction; asymmetric existence is not
claimed. -/
theorem symmetric_nash_exists {M c u : ℝ} (hM : 0 < M) (hw : 0 < c + u)
    (hn : 2 ≤ Fintype.card J) :
    InvestNash M c u (fun _ : J => M * ((Fintype.card J : ℝ) - 1)
        / ((Fintype.card J : ℝ) ^ 2 * (c + u))) ∧
    ∑ _i : J, M * ((Fintype.card J : ℝ) - 1)
        / ((Fintype.card J : ℝ) ^ 2 * (c + u))
      = M * ((Fintype.card J : ℝ) - 1) / ((Fintype.card J : ℝ) * (c + u)) ∧
    M / (M * ((Fintype.card J : ℝ) - 1) / ((Fintype.card J : ℝ) * (c + u)))
      = (Fintype.card J : ℝ) * (c + u) / ((Fintype.card J : ℝ) - 1) ∧
    ∀ j : J, investPayoff M c u (fun _ : J => M * ((Fintype.card J : ℝ) - 1)
        / ((Fintype.card J : ℝ) ^ 2 * (c + u))) j
      = M / (Fintype.card J : ℝ) ^ 2 := by
  set n := Fintype.card J with hndef
  have hnR : (2:ℝ) ≤ n := by exact_mod_cast hn
  have hn1 : (0:ℝ) < n - 1 := by linarith
  have hnpos : (0:ℝ) < n := by linarith
  set k0 := M * (n - 1) / (n ^ 2 * (c + u)) with hk0def
  have hk0 : 0 < k0 := by
    rw [hk0def]; positivity
  have hsum : ∑ _i : J, k0 = n * k0 := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have htotal : n * k0 = M * (n - 1) / (n * (c + u)) := by
    rw [hk0def]; field_simp
  refine ⟨⟨fun _ => hk0.le, ?_, ?_⟩, ?_, ?_, ?_⟩
  · rw [hsum]; positivity
  · intro j y hy
    refine (best_response_iff hM hw (K := fun _ => k0)
      (fun _ => hk0.le) j).mpr (Or.inr ⟨hk0, ?_⟩) y hy
    have herase : ∑ i ∈ Finset.univ.erase j, (fun _ => k0) i
          = (n - 1) * k0 := by
        rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ j),
          Finset.card_univ, nsmul_eq_mul]
        have : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
          rw [Nat.cast_sub (by omega : 1 ≤ n)]; simp
        rw [this]
    rw [herase, hsum, hk0def]
    field_simp
  · rw [hsum]; exact htotal
  · rw [← htotal, hk0def]
    field_simp
  · intro j
    unfold investPayoff
    simp only []
    rw [hsum, hk0def]
    field_simp
    ring

omit [DecidableEq J] in
/-- **Markup and underinvestment.** At symmetric Nash the price exceeds
full unit cost by exactly `(c+u)/(n-1)`, and total capacity is the fraction
`(n-1)/n` of competitive capacity `M/(c+u)`, strictly below it. The exact
rational dependence on `n` is stated; no limit claim is made. -/
theorem nash_markup_and_underinvestment {M c u : ℝ} (hM : 0 < M)
    (hw : 0 < c + u) (hn : 2 ≤ Fintype.card J) :
    (Fintype.card J : ℝ) * (c + u) / ((Fintype.card J : ℝ) - 1) - (c + u)
      = (c + u) / ((Fintype.card J : ℝ) - 1) ∧
    0 < (c + u) / ((Fintype.card J : ℝ) - 1) ∧
    M * ((Fintype.card J : ℝ) - 1) / ((Fintype.card J : ℝ) * (c + u))
      = ((Fintype.card J : ℝ) - 1) / (Fintype.card J : ℝ) * (M / (c + u)) ∧
    M * ((Fintype.card J : ℝ) - 1) / ((Fintype.card J : ℝ) * (c + u))
      < M / (c + u) := by
  have hnR : (2:ℝ) ≤ Fintype.card J := by exact_mod_cast hn
  have hn1 : (0:ℝ) < (Fintype.card J : ℝ) - 1 := by linarith
  have hnpos : (0:ℝ) < Fintype.card J := by linarith
  refine ⟨?_, by positivity, ?_, ?_⟩
  · field_simp; ring
  · field_simp
  · rw [div_lt_div_iff₀ (by positivity) hw]
    nlinarith [hM, hw, hn1, hnpos]

omit [DecidableEq J] in
/-- **NEGATIVE: Nash is not the planner's allocation, in either
direction.** Joint profit at any positive total capacity is exactly
`M - (c+u) * ∑ K`, decreasing in total capacity: any allocation with total
below Nash total earns joint profit above the Nash joint profit `M / n`
(a cartel restricts further), while Nash total is below competitive
capacity (buyers get less than Stage 1163). -/
theorem nash_not_planner {M c u : ℝ} (hM : 0 < M) (hw : 0 < c + u)
    (hn : 2 ≤ Fintype.card J) {K : J → ℝ} (_hK : ∀ i, 0 ≤ K i)
    (hsumpos : 0 < ∑ i, K i) :
    ∑ j, investPayoff M c u K j = M - (c + u) * ∑ i, K i ∧
    (∑ i, K i < M * ((Fintype.card J : ℝ) - 1)
        / ((Fintype.card J : ℝ) * (c + u)) →
      M / (Fintype.card J : ℝ) < ∑ j, investPayoff M c u K j) ∧
    M * ((Fintype.card J : ℝ) - 1) / ((Fintype.card J : ℝ) * (c + u))
      < M / (c + u) := by
  have hjoint : ∑ j, investPayoff M c u K j = M - (c + u) * ∑ i, K i := by
    unfold investPayoff
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
    have hrev : ∑ j, M * K j / ∑ i, K i = M := by
      rw [← Finset.sum_div, ← Finset.mul_sum]
      field_simp
    rw [hrev]
  refine ⟨hjoint, ?_, (nash_markup_and_underinvestment hM hw hn).2.2.2⟩
  intro hlt
  rw [hjoint]
  have hnR : (2:ℝ) ≤ Fintype.card J := by exact_mod_cast hn
  have hnpos : (0:ℝ) < Fintype.card J := by linarith
  have hbound : (c + u) * ∑ i, K i
      < (c + u) * (M * ((Fintype.card J : ℝ) - 1)
        / ((Fintype.card J : ℝ) * (c + u))) :=
    mul_lt_mul_of_pos_left hlt hw
  have heq : (c + u) * (M * ((Fintype.card J : ℝ) - 1)
        / ((Fintype.card J : ℝ) * (c + u)))
      = M - M / (Fintype.card J : ℝ) := by
    field_simp
  linarith

/-- **Entry-deterrence boundary.** An inactive operator's zero capacity is
a best response iff `M ≤ (c+u) * ∑ K`; above the boundary some strictly
positive capacity strictly improves on staying out. -/
theorem entry_deterrence_boundary {M c u : ℝ} (hM : 0 < M) (hw : 0 < c + u)
    {K : J → ℝ} (hK : ∀ i, 0 ≤ K i) {j : J} (hj : K j = 0) :
    (∀ y : ℝ, 0 ≤ y →
      investPayoff M c u (Function.update K j y) j
        ≤ investPayoff M c u K j) ↔ M ≤ (c + u) * ∑ i, K i := by
  rw [best_response_iff hM hw hK j]
  constructor
  · rintro (⟨-, h⟩ | ⟨hpos, -⟩)
    · exact h
    · rw [hj] at hpos; exact absurd hpos (lt_irrefl 0)
  · intro h
    exact Or.inl ⟨hj, h⟩

omit [DecidableEq J] in
/-- **Instantiation: additions, capex, irreversibility.** If additions are
chosen capacity minus surviving stock, they aggregate exactly, price at
hardware price `q` exactly, and are non-negative under irreversibility.
With `u = q * δc + holding`, payoff is revenue net of operating,
replacement and holding charges. -/
theorem investment_instantiation {M c q δc holding : ℝ} {K cap add : J → ℝ}
    (hadd : ∀ j, add j = K j - (1 - δc) * cap j)
    (hirrev : ∀ j, (1 - δc) * cap j ≤ K j) :
    ∑ j, add j = ∑ j, K j - (1 - δc) * ∑ j, cap j ∧
    q * ∑ j, add j = q * (∑ j, K j - (1 - δc) * ∑ j, cap j) ∧
    (∀ j, 0 ≤ add j) ∧
    ∀ j, investPayoff M c (q * δc + holding) K j
      = M * K j / ∑ i, K i - (c + q * δc + holding) * K j := by
  refine ⟨?_, ?_, fun j => by rw [hadd j]; linarith [hirrev j], fun j => ?_⟩
  · rw [Finset.sum_congr rfl (fun j _ => hadd j), Finset.sum_sub_distrib,
      ← Finset.mul_sum]
  · rw [Finset.sum_congr rfl (fun j _ => hadd j), Finset.sum_sub_distrib,
      ← Finset.mul_sum]
  · unfold investPayoff; ring_nf

/-- Payoff when a shared input caps dispatched output at `B`: revenue is
earned only on `min k B`, cost is paid on all installed capacity `k`. -/
noncomputable def cappedPayoff (M w R B k : ℝ) : ℝ := M * min k B / (min k B + R) - w * k

/-- **NEGATIVE: a tied input blocks hardware investment.** Above the input
bound `B`, capped payoff is strictly decreasing in own capacity, so no
best response sits above `B`: equilibrium investment in hardware alone
cannot relax a grid bottleneck. -/
theorem tied_input_blocks_investment {M w R B : ℝ} (hw : 0 < w)
    {k : ℝ} (hk : B < k) :
    cappedPayoff M w R B k < cappedPayoff M w R B B := by
  unfold cappedPayoff
  rw [min_eq_right hk.le, min_self]
  have : w * B < w * k := mul_lt_mul_of_pos_left hk hw
  linarith

/-- **NEGATIVE: monopoly capacity choice under fixed spending is
degenerate.** With no rivals, zero capacity is improved by investing a
little and any positive capacity by halving: there is no best response.
The single-operator problem is bang-bang at a supplied price
(Stage 1125), not a smooth special case of the game. -/
theorem monopoly_degenerate {M c u : ℝ} (hM : 0 < M) (hw : 0 < c + u)
    {K : J → ℝ} {j : J}
    (hR : ∑ i ∈ Finset.univ.erase j, K i = 0) (hKj : 0 ≤ K j) :
    ¬ ∀ y : ℝ, 0 ≤ y →
      investPayoff M c u (Function.update K j y) j
        ≤ investPayoff M c u K j := by
  intro hBR
  rcases eq_or_lt_of_le hKj with h0 | hpos
  · -- invest a little: y = M / (2 (c+u)) earns M / 2 > 0
    have hdev := hBR (M / (2 * (c + u))) (by positivity)
    rw [investPayoff_update, hR] at hdev
    have hcur : investPayoff M c u K j = 0 := by
      unfold investPayoff
      rw [← h0]
      simp
    rw [hcur] at hdev
    unfold ownPayoff at hdev
    rw [add_zero] at hdev
    have hy : (0:ℝ) < M / (2 * (c + u)) := by positivity
    rw [mul_div_cancel_right₀ _ hy.ne'] at hdev
    have : (c + u) * (M / (2 * (c + u))) = M / 2 := by
      field_simp
    rw [this] at hdev
    linarith
  · -- halve: revenue is still all of M, cost halves
    have hdev := hBR (K j / 2) (by linarith)
    rw [investPayoff_update, hR] at hdev
    have hcur : investPayoff M c u K j = ownPayoff M (c + u) 0 (K j) := by
      unfold investPayoff ownPayoff
      have hsum : ∑ i, K i = K j := by
        have h := Finset.add_sum_erase Finset.univ K (Finset.mem_univ j)
        rw [hR, add_zero] at h
        exact h.symm
      rw [hsum, add_zero]
    rw [hcur] at hdev
    unfold ownPayoff at hdev
    rw [add_zero, add_zero] at hdev
    have hhalf : (0:ℝ) < K j / 2 := by linarith
    rw [mul_div_cancel_right₀ _ hhalf.ne', mul_div_cancel_right₀ _ hpos.ne']
      at hdev
    nlinarith [mul_pos hw hpos]

/-- The price-given single-operator threshold of Stage 1125, cited as the
benchmark the game does not smoothly generalise: investment pays iff
wear is below price over hardware cost net of the required return. -/
theorem price_given_threshold {p q δh ρ : ℝ} (hq : 0 < q) :
    q * (δh + ρ) < p ↔ δh < p / q - ρ :=
  ComputeInvestment.threshold_iff hq

end OperatorCapacityInvestment

#print axioms OperatorCapacityInvestment.investPayoff_update
#print axioms OperatorCapacityInvestment.payoff_difference_factorisation
#print axioms OperatorCapacityInvestment.best_response_iff
#print axioms OperatorCapacityInvestment.symmetric_nash_exists
#print axioms OperatorCapacityInvestment.nash_markup_and_underinvestment
#print axioms OperatorCapacityInvestment.nash_not_planner
#print axioms OperatorCapacityInvestment.entry_deterrence_boundary
#print axioms OperatorCapacityInvestment.investment_instantiation
#print axioms OperatorCapacityInvestment.tied_input_blocks_investment
#print axioms OperatorCapacityInvestment.monopoly_degenerate
#print axioms OperatorCapacityInvestment.price_given_threshold
