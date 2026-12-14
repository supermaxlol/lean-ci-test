/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import CostBasedComputeDispatch
import ComputeDemandClearing

/-!
# Strategic compute competition (Stage 1158)

Every clearing so far is competitive: Stage 1133/1137 price equals cost,
Stage 1154 dispatch minimises cost, Stage 1155 price is marginal cost or
spending over capacity, Stage 1157 entrants evaluate rent at clearing
prices. Nobody chooses quantity knowing their choice moves price. This
stage introduces strategic quantity-setting (Cournot form): each operator
chooses dispatched quantity `x j ≤ cap j`, price is set by demand at total
quantity, and profit is `(p(Q) - c j) * x j` with `Q = ∑ j, x j`.

**Demand form, stated plainly.** The headline results use linear inverse
demand `p(Q) = A - B * Q`. This is not Stage 1133's spending demand
`p = M / Q`, and the difference is a theorem, not a silent change of
model: under pure spending demand a single strategic operator has no
profit-maximising quantity at all (`spending_demand_monopoly_degenerate`),
so strategic analysis needs demand elasticity or a reservation price.
Which demand form the programme adopts generally is a later question;
this stage does not settle it. The bridge back to 1133's form is
`spending_demand_markup`: where an interior best response under spending
demand exists, margin equals price times market share.

**Supplied:** operator costs and capacities (Stage 1153), the demand
curve (linear `A, B` headline; spending `M` for the share identity and
the degeneracy), the active operator set (Stage 1157 — strategic entry
deterrence is not claimed), shared-input constraints only through `cap`.
**Derived:** the Nash definition on programme primitives, the markup
equations, withholding against the competitive benchmark, the symmetric
closed form and interior uniqueness, the competitive limit as finite
bounds, binding-cap recovery of the competitive outcome, and the
spending-demand degeneracy.

* `markup_equation`: Nash equilibrium iff per-operator first-order
  conditions — interior margin `A - B * Q - c j = B * x j` (margin equals
  slope times own quantity; Lerner form: margin share equals slope term
  times market share), priced-out boundary `x j = 0` only if margin is
  non-positive, capacity boundary only if margin is at least `B * cap j`
  (would expand if it could). Best response is a concave quadratic in own
  quantity; necessity and sufficiency are both algebraic.
* `spending_demand_markup`: under `p = M / Q`, an interior best response
  with positive rival quantity satisfies `p - c j = p * (x j / Q)`.
* `symmetric_equilibrium`, `interior_aggregate`: symmetric closed form
  `x j = (A - c₀) / (B * (n + 1))` is Nash and the unique interior Nash;
  asymmetric interior Nash has total `(n * A - ∑ j, c j) / (B * (n + 1))`
  and shares pinned by costs — contrast Stage 1137 `split_free`, where
  shares were supplied. Existence is by explicit construction in these
  cases only.
* `withholding`: strategic total quantity is strictly below the
  competitive quantity `(A - c₀) / B`, price strictly above cost, and
  capacity above the strategic total is idle capacity coexisting with
  above-cost price — distinct from Stage 1151 bottleneck idle and
  Stage 1155 full-regime scarcity: here capacity could serve more at
  above-cost price and strategically does not.
* `competitive_limit`: share at most `ε` bounds margin by `ε * p`;
  symmetric margin `(A - c₀) / (n + 1) ≤ (A - c₀) / n` as a finite bound;
  zero margin recovers Stage 1133 `long_run_iff` clearing.
* `binding_caps_competitive`: operators all at capacity would each expand
  if they could, and under the stated merit-order hypothesis the dispatch
  is cost-minimal at its total (Stage 1154 `merit_order_optimal`). Tight
  capacity removes the withholding margin; slack capacity is where
  market power lives.
* `spending_demand_monopoly_degenerate` (NEGATIVE): under `p = M / Q` a
  single operator's profit `M - c₀ * Q` is strictly decreasing in `Q`;
  every positive quantity is beaten by a smaller one, supremum `M` is
  never attained. Strategic competition cannot be bolted onto 1133
  demand unchanged.
* `strategic_not_cost_efficient` (NEGATIVE): an interior strategic
  outcome with a cheaper operator below capacity while a dearer operator
  produces is not merit-order dispatch, and a same-total dispatch with
  strictly lower cost exists (Stage 1154 exchange). Strategic dispatch
  is generally not cost-minimising; merit order is the benchmark, not
  the outcome.

**Built on:** Stage 1154 (merit order, exchange, dispatch cost),
Stage 1133 (competitive clearing, spending demand), Stage 1153 costs and
capacities, Stage 1155 competitive benchmark, Stage 1157 active set.
Stage 1136's price-taking best response gains the `B * x j` term here:
the operator moves price.

**Status: PARTIAL.** Markup, withholding, symmetric equilibrium and the
competitive limit are exact for linear demand and interior
spending-demand cases, but the demand form is supplied and partly
inconsistent with Stage 1133 (the degeneracy NEGATIVE says so), the
active set is given, and general existence is open.

**Not claimed:** price-setting (Bertrand) competition, differentiated
products, repeated-game collusion, strategic entry deterrence,
auction/bidding mechanisms, general Nash existence under arbitrary
costs/capacities/demand (best-response correspondences are a later
stage), welfare ranking beyond the quantity/price comparison, demand
foundations from households, strategic investment.
-/

namespace StrategicComputeCompetition

open scoped BigOperators
open Finset

variable {J : Type*} [Fintype J] [DecidableEq J]
variable {c cap : J → ℝ} {A B : ℝ}

/-- Strategic profit under linear inverse demand: price depends on total
quantity, so an operator's own quantity moves the price it receives. -/
def stratProfit (c : J → ℝ) (A B : ℝ) (x : J → ℝ) (j : J) : ℝ :=
  (A - B * ∑ i, x i - c j) * x j

/-- Nash equilibrium in quantities with capacity bounds: no operator
gains by unilaterally changing its quantity. The active set is the whole
index type; entry and exit are Stage 1157's object, held fixed here. -/
def NashEq (c cap : J → ℝ) (A B : ℝ) (x : J → ℝ) : Prop :=
  (∀ j, 0 ≤ x j ∧ x j ≤ cap j) ∧
  ∀ j, ∀ y : ℝ, 0 ≤ y → y ≤ cap j →
    stratProfit c A B (Function.update x j y) j
      ≤ stratProfit c A B x j

/-- Profit from deviating to `y`, in terms of rival quantity. With
`m = A - B * (Q - x j) - c j` the deviation profit is `(m - B * y) * y`,
a concave quadratic in `y` when `B > 0`; current profit is
`(m - B * x j) * x j`. -/
theorem stratProfit_update {x : J → ℝ} {j : J} {y : ℝ} :
    stratProfit c A B (Function.update x j y) j
      = (A - B * (∑ i, x i - x j) - c j - B * y) * y := by
  have hsum : ∑ i, Function.update x j y i = ∑ i, x i - x j + y := by
    rw [Finset.sum_update_of_mem (Finset.mem_univ j),
      ← Finset.add_sum_erase _ _ (Finset.mem_univ j),
      Finset.sdiff_singleton_eq_erase]
    ring
  unfold stratProfit
  rw [hsum, Function.update_self]
  ring

/-- **The markup equation (first-order characterisation).** For `B > 0`,
Nash equilibrium is exactly the per-operator conditions: interior
operators have margin equal to slope times own quantity, an operator at
zero with positive capacity is priced out (non-positive margin), and an
operator at positive capacity would expand if it could (margin at least
`B * cap j`). Necessity perturbs own quantity by an explicit small
amount; sufficiency completes the square. -/
theorem markup_equation {x : J → ℝ} (hB : 0 < B) :
    NashEq c cap A B x ↔
      (∀ j, 0 ≤ x j ∧ x j ≤ cap j) ∧
      ∀ j, (0 < x j → x j < cap j →
              A - B * ∑ i, x i - c j = B * x j) ∧
            (x j = 0 → 0 < cap j → A - B * ∑ i, x i - c j ≤ 0) ∧
            (x j = cap j → 0 < cap j → B * cap j ≤ A - B * ∑ i, x i - c j) := by
  -- Deviation profit difference, the engine for both directions.
  have hdiff : ∀ (j : J) (y : ℝ),
      stratProfit c A B (Function.update x j y) j - stratProfit c A B x j
        = (A - B * (∑ i, x i - x j) - c j - B * (y + x j)) * (y - x j) := by
    intro j y
    rw [stratProfit_update]
    unfold stratProfit
    ring
  constructor
  · rintro ⟨hb, hbest⟩
    refine ⟨hb, fun j => ⟨?_, ?_, ?_⟩⟩
    · intro hx0 hxcap
      -- Interior: margin must equal `B * x j`, else a small move gains.
      by_contra hne
      set d := A - B * (∑ i, x i - x j) - c j - 2 * B * x j with hd
      have hdne : d ≠ 0 := by
        intro hd0
        apply hne
        have : A - B * ∑ i, x i - c j = d + B * x j := by rw [hd]; ring
        rw [this, hd0, zero_add]
      rcases lt_or_gt_of_ne hdne with hdneg | hdpos
      · -- `d < 0`: contract slightly.
        set ε := min (x j) ((-d) / (2 * B)) with hε
        have hεpos : 0 < ε := lt_min hx0 (div_pos (by linarith) (by linarith))
        have hεx : ε ≤ x j := min_le_left _ _
        have hεB : B * ε ≤ -d / 2 := by
          have h := min_le_right (x j) ((-d) / (2 * B))
          have h2 : B * ε ≤ B * ((-d) / (2 * B)) :=
            mul_le_mul_of_nonneg_left h hB.le
          have h3 : B * ((-d) / (2 * B)) = (-d) / 2 := by field_simp
          rwa [h3] at h2
        have hgain := hbest j (x j - ε) (by linarith) (by linarith [hb j])
        have hdd := hdiff j (x j - ε)
        rw [show x j - ε - x j = -ε by ring,
          show x j - ε + x j = 2 * x j - ε by ring] at hdd
        have hpos : 0 < stratProfit c A B (Function.update x j (x j - ε)) j
            - stratProfit c A B x j := by
          rw [hdd]
          have h1 : A - B * (∑ i, x i - x j) - c j - B * (2 * x j - ε)
              = d + B * ε := by rw [hd]; ring
          rw [h1]
          nlinarith [mul_pos hεpos (show (0:ℝ) < -(d + B * ε) by linarith)]
        linarith
      · -- `d > 0`: expand slightly.
        set ε := min (cap j - x j) (d / (2 * B)) with hε
        have hεpos : 0 < ε := lt_min (by linarith) (div_pos (by linarith) (by linarith))
        have hεcap : ε ≤ cap j - x j := min_le_left _ _
        have hεB : B * ε ≤ d / 2 := by
          have h := min_le_right (cap j - x j) (d / (2 * B))
          have h2 : B * ε ≤ B * (d / (2 * B)) :=
            mul_le_mul_of_nonneg_left h hB.le
          have h3 : B * (d / (2 * B)) = d / 2 := by field_simp
          rwa [h3] at h2
        have hgain := hbest j (x j + ε) (by linarith) (by linarith)
        have hdd := hdiff j (x j + ε)
        rw [show x j + ε - x j = ε by ring,
          show x j + ε + x j = 2 * x j + ε by ring] at hdd
        have hpos : 0 < stratProfit c A B (Function.update x j (x j + ε)) j
            - stratProfit c A B x j := by
          rw [hdd]
          have h1 : A - B * (∑ i, x i - x j) - c j - B * (2 * x j + ε)
              = d - B * ε := by rw [hd]; ring
          rw [h1]
          exact mul_pos (by linarith) hεpos
        linarith
    · intro hx0 hcap
      -- At zero with room to enter: margin must be non-positive.
      by_contra hpos
      push Not at hpos
      set m := A - B * ∑ i, x i - c j with hm
      set ε := min (cap j) (m / (2 * B)) with hε
      have hεpos : 0 < ε := lt_min hcap (div_pos (by linarith) (by linarith))
      have hεcap : ε ≤ cap j := min_le_left _ _
      have hεB : B * ε ≤ m / 2 := by
        have h := min_le_right (cap j) (m / (2 * B))
        have h2 : B * ε ≤ B * (m / (2 * B)) :=
          mul_le_mul_of_nonneg_left h hB.le
        have h3 : B * (m / (2 * B)) = m / 2 := by field_simp
        rwa [h3] at h2
      have hgain := hbest j ε hεpos.le hεcap
      have hdd := hdiff j ε
      rw [hx0] at hdd
      simp only [sub_zero] at hdd
      have hpos' : 0 < stratProfit c A B (Function.update x j ε) j
          - stratProfit c A B x j := by
        rw [hdd]
        have h1 : A - B * ∑ i, x i - c j - B * (ε + 0) = m - B * ε := by
          rw [hm]; ring
        rw [h1]
        exact mul_pos (by linarith) hεpos
      linarith
    · intro hxcap hcap
      -- At capacity: margin must be at least `B * cap j`, else contract.
      by_contra hlt
      push Not at hlt
      set d := A - B * (∑ i, x i - x j) - c j - 2 * B * x j with hd
      have hdneg : d < 0 := by
        have h1 : A - B * ∑ i, x i - c j = d + B * x j := by rw [hd]; ring
        have h2 : B * x j = B * cap j := by rw [hxcap]
        linarith
      set ε := min (cap j) ((-d) / (2 * B)) with hε
      have hεpos : 0 < ε := lt_min hcap (div_pos (by linarith) (by linarith))
      have hεcap : ε ≤ cap j := min_le_left _ _
      have hεB : B * ε ≤ -d / 2 := by
        have h := min_le_right (cap j) ((-d) / (2 * B))
        have h2 : B * ε ≤ B * ((-d) / (2 * B)) :=
          mul_le_mul_of_nonneg_left h hB.le
        have h3 : B * ((-d) / (2 * B)) = (-d) / 2 := by field_simp
        rwa [h3] at h2
      have hgain := hbest j (x j - ε) (by rw [hxcap]; linarith)
        (by rw [hxcap]; linarith)
      have hdd := hdiff j (x j - ε)
      rw [show x j - ε - x j = -ε by ring,
        show x j - ε + x j = 2 * x j - ε by ring] at hdd
      have hpos : 0 < stratProfit c A B (Function.update x j (x j - ε)) j
          - stratProfit c A B x j := by
        rw [hdd]
        have h1 : A - B * (∑ i, x i - x j) - c j - B * (2 * x j - ε)
            = d + B * ε := by rw [hd]; ring
        rw [h1]
        nlinarith [mul_pos hεpos (show (0:ℝ) < -(d + B * ε) by linarith)]
      linarith
  · rintro ⟨hb, hcond⟩
    refine ⟨hb, fun j y hy0 hycap => ?_⟩
    have hdd := hdiff j y
    suffices hle : stratProfit c A B (Function.update x j y) j
        - stratProfit c A B x j ≤ 0 by linarith
    rw [hdd]
    obtain ⟨hint, hzero, hcapc⟩ := hcond j
    -- Write the bracket using the margin at `x`.
    have hmargin : A - B * (∑ i, x i - x j) - c j - B * (y + x j)
        = (A - B * ∑ i, x i - c j) - B * y := by ring
    rw [hmargin]
    rcases eq_or_lt_of_le (hb j).1 with hx0 | hx0
    · -- `x j = 0`: priced out, or capacity is zero and `y = 0`.
      rw [← hx0]
      rcases eq_or_lt_of_le (hb j).2 with hcap0 | hcap0
      · have hy : y = 0 := le_antisymm (by linarith) hy0
        rw [hy]
        simp
      · have hm := hzero hx0.symm (by linarith)
        have : (A - B * ∑ i, x i - c j) - B * y ≤ 0 := by
          have : 0 ≤ B * y := mul_nonneg hB.le hy0
          linarith
        exact mul_nonpos_of_nonpos_of_nonneg this (by linarith)
    · rcases eq_or_lt_of_le (hb j).2 with hxcap | hxcap
      · -- `x j = cap j > 0`: would expand, deviation is contraction.
        have hm := hcapc hxcap (by rw [← hxcap]; exact hx0)
        have h1 : B * cap j ≤ (A - B * ∑ i, x i - c j) - B * y + B * y := by
          linarith
        have h2 : (0:ℝ) ≤ (A - B * ∑ i, x i - c j) - B * y := by
          have hy' : B * y ≤ B * cap j := mul_le_mul_of_nonneg_left hycap hB.le
          linarith
        have h3 : y - x j ≤ 0 := by rw [hxcap]; linarith
        exact mul_nonpos_of_nonneg_of_nonpos h2 h3
      · -- Interior: difference is `-B * (y - x j)^2`.
        have hm := hint hx0 hxcap
        have h1 : (A - B * ∑ i, x i - c j) - B * y = -B * (y - x j) := by
          rw [hm]; ring
        rw [h1]
        have : -B * (y - x j) * (y - x j) = -(B * (y - x j) ^ 2) := by ring
        rw [this]
        have : 0 ≤ B * (y - x j) ^ 2 :=
          mul_nonneg hB.le (sq_nonneg _)
        linarith

/-- **Share markup under Stage 1133 spending demand.** With `p = M / Q`,
rival quantity `R > 0`, and an interior best response `x j` (positive,
below capacity), margin equals price times market share:
`p - c j = p * (x j / Q)` where `Q = R + x j`. Small share, small margin:
this is the bridge formula to the programme's own demand form, and it
needs rival quantity positive — at `R = 0` there is no best response at
all (`spending_demand_monopoly_degenerate`). Proof is algebraic: the
profit difference factors, and explicit perturbations squeeze the
first-order condition to equality. -/
theorem spending_demand_markup {M R xj capj cj : ℝ}
    (hM : 0 < M) (hR : 0 < R) (hx : 0 < xj) (hcap : xj < capj)
    (hbest : ∀ y : ℝ, 0 ≤ y → y ≤ capj →
      (M / (R + y) - cj) * y ≤ (M / (R + xj) - cj) * xj) :
    M / (R + xj) - cj = (M / (R + xj)) * (xj / (R + xj)) := by
  have hQ : (0:ℝ) < R + xj := by linarith
  have hdiff : ∀ y : ℝ, R + y ≠ 0 →
      (M / (R + y) - cj) * y - (M / (R + xj) - cj) * xj
        = (y - xj) * (M * R / ((R + y) * (R + xj)) - cj) := by
    intro y hy
    field_simp
    ring
  -- The first-order quantity `d` must vanish.
  set d := M * R / (R + xj) ^ 2 - cj with hd
  have hd0 : d = 0 := by
    by_contra hdne
    rcases lt_or_gt_of_ne hdne with hdneg | hdpos
    · -- `d < 0`: contract slightly; bracket is negative, difference positive.
      have hcj : 0 < cj := by
        have h1 : (0:ℝ) < M * R / (R + xj) ^ 2 := by positivity
        rw [hd] at hdneg
        linarith
      set ε := min (xj / 2) ((-d) * (R + xj) / (2 * cj)) with hε
      have hεpos : 0 < ε := lt_min (by linarith) (div_pos (mul_pos (by linarith) hQ) (by linarith))
      have hεx : ε ≤ xj / 2 := min_le_left _ _
      have hεbound : cj * (R + xj) * ε ≤ -d * (R + xj) ^ 2 / 2 := by
        have h := min_le_right (xj / 2) ((-d) * (R + xj) / (2 * cj))
        have h2 : cj * (R + xj) * ε
            ≤ cj * (R + xj) * ((-d) * (R + xj) / (2 * cj)) :=
          mul_le_mul_of_nonneg_left h (by positivity)
        refine h2.trans_eq ?_
        field_simp
      set y := xj - ε with hy
      have hy0 : 0 ≤ y := by rw [hy]; linarith
      have hycap : y ≤ capj := by rw [hy]; linarith
      have hRy : (0:ℝ) < R + y := by rw [hy]; linarith
      have hbracket : M * R / ((R + y) * (R + xj)) < cj := by
        rw [div_lt_iff₀ (by positivity : (0:ℝ) < (R + y) * (R + xj))]
        have hMR : M * R = (cj + d) * (R + xj) ^ 2 := by
          rw [hd]
          field_simp
          ring
        rw [hy]
        nlinarith [hεbound, hMR, mul_pos hεpos hQ, mul_neg_of_neg_of_pos hdneg (sq_pos_of_pos hQ)]
      have hgain := hbest y hy0 hycap
      have hdd := hdiff y (ne_of_gt hRy)
      have hpos : 0 < (M / (R + y) - cj) * y - (M / (R + xj) - cj) * xj := by
        rw [hdd, hy]
        have h1 : xj - ε - xj = -ε := by ring
        rw [h1]
        nlinarith [mul_pos hεpos (show (0:ℝ) < cj - M * R / ((R + (xj - ε)) * (R + xj)) by
          have hbr := hbracket
          rw [hy] at hbr
          linarith)]
      linarith
    · -- `d > 0`: expand slightly; bracket is positive, difference positive.
      set ε := min (capj - xj) (d * (R + xj) / (2 * (|cj| + 1))) with hε
      have hεpos : 0 < ε := lt_min (by linarith) (div_pos (mul_pos hdpos hQ) (by positivity))
      have hεcap : ε ≤ capj - xj := min_le_left _ _
      have hεbound : cj * (R + xj) * ε ≤ d * (R + xj) ^ 2 / 2 := by
        have h := min_le_right (capj - xj) (d * (R + xj) / (2 * (|cj| + 1)))
        have h2 : (|cj| + 1) * (R + xj) * ε
            ≤ (|cj| + 1) * (R + xj) * (d * (R + xj) / (2 * (|cj| + 1))) :=
          mul_le_mul_of_nonneg_left h (by positivity)
        have h3 : (|cj| + 1) * (R + xj) * (d * (R + xj) / (2 * (|cj| + 1)))
            = d * (R + xj) ^ 2 / 2 := by
          field_simp
        rw [h3] at h2
        have h4 : cj * (R + xj) * ε ≤ (|cj| + 1) * (R + xj) * ε := by
          have h5 : cj ≤ |cj| + 1 := by
            have := le_abs_self cj
            linarith
          have h6 : (0:ℝ) ≤ (R + xj) * ε := by positivity
          nlinarith [mul_le_mul_of_nonneg_right h5 h6]
        linarith
      set y := xj + ε with hy
      have hy0 : 0 ≤ y := by rw [hy]; linarith
      have hycap : y ≤ capj := by rw [hy]; linarith
      have hRy : (0:ℝ) < R + y := by rw [hy]; linarith
      have hbracket : cj < M * R / ((R + y) * (R + xj)) := by
        rw [lt_div_iff₀ (by positivity : (0:ℝ) < (R + y) * (R + xj))]
        have hMR : M * R = (cj + d) * (R + xj) ^ 2 := by
          rw [hd]
          field_simp
          ring
        rw [hy]
        nlinarith [hεbound, hMR, mul_pos hεpos hQ, mul_pos hdpos (sq_pos_of_pos hQ)]
      have hgain := hbest y hy0 hycap
      have hdd := hdiff y (ne_of_gt hRy)
      have hpos : 0 < (M / (R + y) - cj) * y - (M / (R + xj) - cj) * xj := by
        rw [hdd, hy]
        have h1 : xj + ε - xj = ε := by ring
        rw [h1]
        exact mul_pos hεpos (by
          have := hbracket
          rw [hy] at this
          linarith)
      linarith
  have hcj : cj = M * R / (R + xj) ^ 2 := by
    rw [hd] at hd0
    linarith
  rw [hcj]
  field_simp
  ring

/-- **Asymmetric interior aggregate.** Any interior Nash equilibrium
(every operator positive and below capacity) has total quantity pinned
by costs, `Q = (n * A - ∑ j, c j) / (B * (n + 1))`, and each share pinned
by its own cost. Shares are derived by best responses, not supplied —
contrast Stage 1137 `split_free`. Who is priced out is characterised by
`markup_equation` boundary forms, not solved here. -/
theorem interior_aggregate {x : J → ℝ} (hB : 0 < B)
    (hNash : NashEq c cap A B x)
    (hint : ∀ j, 0 < x j ∧ x j < cap j) :
    ∑ j, x j = ((Fintype.card J : ℝ) * A - ∑ j, c j) / (B * ((Fintype.card J : ℝ) + 1)) ∧
    ∀ j, x j = (A - c j - B * ∑ i, x i) / B := by
  have hcond := (markup_equation hB).mp hNash
  have hmargin : ∀ j, A - B * ∑ i, x i - c j = B * x j :=
    fun j => (hcond.2 j).1 (hint j).1 (hint j).2
  constructor
  · have hsum : ∑ j, (A - B * ∑ i, x i - c j) = ∑ j, B * x j :=
      Finset.sum_congr rfl fun j _ => hmargin j
    rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib] at hsum
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      ← Finset.mul_sum] at hsum
    have hn : (0:ℝ) < (Fintype.card J : ℝ) + 1 := by positivity
    field_simp
    nlinarith [hsum]
  · intro j
    have h := hmargin j
    field_simp
    linarith

/-- **Symmetric equilibrium: closed form, existence, uniqueness.**
With common cost `c₀ < A`, `n ≥ 1` operators and non-binding caps,
`x j = (A - c₀) / (B * (n + 1))` for all `j` is a Nash equilibrium, and
it is the unique interior Nash equilibrium. Existence is this explicit
witness verified against `markup_equation`; general existence with
binding caps and arbitrary costs is not claimed. -/
theorem symmetric_equilibrium [Nonempty J] {c₀ : ℝ} (hB : 0 < B)
    (hcA : c₀ < A) (hc : ∀ j, c j = c₀)
    (hcap : ∀ j, (A - c₀) / (B * ((Fintype.card J : ℝ) + 1)) ≤ cap j) :
    NashEq c cap A B (fun _ => (A - c₀) / (B * ((Fintype.card J : ℝ) + 1))) ∧
    ∀ x : J → ℝ, NashEq c cap A B x → (∀ j, 0 < x j ∧ x j < cap j) →
      ∀ j, x j = (A - c₀) / (B * ((Fintype.card J : ℝ) + 1)) := by
  set n : ℝ := (Fintype.card J : ℝ) with hn
  have hn1 : (0:ℝ) < n + 1 := by positivity
  have hn0 : (0:ℝ) < n := by
    rw [hn]
    exact_mod_cast Fintype.card_pos
  set s : ℝ := (A - c₀) / (B * (n + 1)) with hs
  have hspos : 0 < s := by rw [hs]; positivity
  have hsum : ∑ _j : J, s = n * s := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hn]
  have hmargin : A - B * (n * s) - c₀ = B * s := by
    rw [hs]
    field_simp
    ring
  constructor
  · rw [markup_equation hB]
    refine ⟨fun j => ⟨hspos.le, hcap j⟩, fun j => ⟨?_, ?_, ?_⟩⟩
    · intro _ _
      change A - B * (∑ _j : J, s) - c j = B * s
      rw [hsum, hc j]
      exact hmargin
    · intro h0 _
      change s = 0 at h0
      linarith
    · intro hcapj _
      change B * cap j ≤ A - B * (∑ _j : J, s) - c j
      rw [hsum, hc j, hmargin, ← hcapj]
  · intro x hNash hint j
    have hcond := (markup_equation hB).mp hNash
    have hmarginx : ∀ k, A - B * ∑ i, x i - c k = B * x k :=
      fun k => (hcond.2 k).1 (hint k).1 (hint k).2
    -- All quantities equal under symmetric costs.
    have heq : ∀ k, x k = x j := by
      intro k
      have h1 := hmarginx k
      have h2 := hmarginx j
      rw [hc k] at h1
      rw [hc j] at h2
      have : B * x k = B * x j := by linarith
      exact mul_left_cancel₀ (ne_of_gt hB) this
    have hQ : ∑ i, x i = n * x j := by
      rw [Finset.sum_congr rfl (fun i _ => heq i), Finset.sum_const,
        Finset.card_univ, nsmul_eq_mul, hn]
    have h2 := hmarginx j
    rw [hc j, hQ] at h2
    rw [hs]
    field_simp
    nlinarith [h2]

omit c [DecidableEq J] in
/-- **Withholding.** In the symmetric equilibrium, total quantity
`n * (A - c₀) / (B * (n + 1))` is strictly below the competitive quantity
`(A - c₀) / B` (price equal to cost), price `(A + n * c₀) / (n + 1)` is
strictly above cost, and total capacity above the strategic total is
idle capacity coexisting with above-cost price. The idle capacity here
could serve more at above-cost price and strategically does not —
distinct from bottleneck idle (Stage 1151) and full-regime scarcity
(Stage 1155). -/
theorem withholding [Nonempty J] {c₀ : ℝ} (hB : 0 < B) (hcA : c₀ < A)
    (hcap : (Fintype.card J : ℝ) *
        ((A - c₀) / (B * ((Fintype.card J : ℝ) + 1))) < ∑ j, cap j) :
    (Fintype.card J : ℝ) * ((A - c₀) / (B * ((Fintype.card J : ℝ) + 1)))
        < (A - c₀) / B ∧
    A - B * ((Fintype.card J : ℝ) *
        ((A - c₀) / (B * ((Fintype.card J : ℝ) + 1))))
      = (A + (Fintype.card J : ℝ) * c₀) / ((Fintype.card J : ℝ) + 1) ∧
    c₀ < (A + (Fintype.card J : ℝ) * c₀) / ((Fintype.card J : ℝ) + 1) ∧
    0 < ∑ j, cap j - (Fintype.card J : ℝ) *
        ((A - c₀) / (B * ((Fintype.card J : ℝ) + 1))) := by
  set n : ℝ := (Fintype.card J : ℝ) with hn
  have hn0 : (0:ℝ) < n := by
    rw [hn]
    exact_mod_cast Fintype.card_pos
  have hn1 : (0:ℝ) < n + 1 := by linarith
  have hcomp : (0:ℝ) < (A - c₀) / B := by positivity
  have hQ : n * ((A - c₀) / (B * (n + 1))) = (n / (n + 1)) * ((A - c₀) / B) := by
    field_simp
  refine ⟨?_, ?_, ?_, by linarith⟩
  · rw [hQ]
    have hfrac : n / (n + 1) < 1 := by
      rw [div_lt_one hn1]
      linarith
    calc (n / (n + 1)) * ((A - c₀) / B)
        < 1 * ((A - c₀) / B) :=
          mul_lt_mul_of_pos_right hfrac hcomp
      _ = (A - c₀) / B := one_mul _
  · field_simp
    ring
  · have hmargin : (A + n * c₀) / (n + 1) - c₀ = (A - c₀) / (n + 1) := by
      field_simp
      ring
    have : (0:ℝ) < (A - c₀) / (n + 1) := by positivity
    linarith

omit c cap [DecidableEq J] in
/-- **Competitive limit as finite bounds.** Under spending demand, an
operator whose share is at most `ε` has margin at most `ε * p`
(`spending_demand_markup`); in the symmetric linear case the margin
`(A - c₀) / (n + 1)` is at most `(A - c₀) / n`; and zero margin is
exactly Stage 1133 long-run clearing, price equal to cost. The
finite-`n` bounds are the theorem; no filter limit is claimed. -/
theorem competitive_limit [Nonempty J] {M R xj capj cj c₀ ε : ℝ}
    (hM : 0 < M) (hR : 0 < R) (hx : 0 < xj) (hcap : xj < capj)
    (hbest : ∀ y : ℝ, 0 ≤ y → y ≤ capj →
      (M / (R + y) - cj) * y ≤ (M / (R + xj) - cj) * xj)
    (hshare : xj / (R + xj) ≤ ε) (hcA : c₀ < A) (hc0 : 0 < c₀) :
    M / (R + xj) - cj ≤ ε * (M / (R + xj)) ∧
    (A - c₀) / ((Fintype.card J : ℝ) + 1) ≤ (A - c₀) / (Fintype.card J : ℝ) ∧
    ComputeDemandClearing.LongRunEq c₀ M c₀ (M / c₀) := by
  have hQ : (0:ℝ) < R + xj := by linarith
  have hp : (0:ℝ) < M / (R + xj) := by positivity
  refine ⟨?_, ?_, ?_⟩
  · rw [spending_demand_markup hM hR hx hcap hbest]
    have h := mul_le_mul_of_nonneg_left hshare hp.le
    calc (M / (R + xj)) * (xj / (R + xj))
        ≤ (M / (R + xj)) * ε := h
      _ = ε * (M / (R + xj)) := by ring
  · set n : ℝ := (Fintype.card J : ℝ) with hn
    have hn0 : (0:ℝ) < n := by
      rw [hn]
      exact_mod_cast Fintype.card_pos
    have hfrac : n / (n + 1) ≤ 1 := by
      rw [div_le_one (by linarith : (0:ℝ) < n + 1)]
      linarith
    have hnn : (0:ℝ) ≤ (A - c₀) / n := by positivity
    have hId : (A - c₀) / (n + 1) = ((A - c₀) / n) * (n / (n + 1)) := by
      field_simp
    rw [hId]
    calc ((A - c₀) / n) * (n / (n + 1))
        ≤ ((A - c₀) / n) * 1 := mul_le_mul_of_nonneg_left hfrac hnn
      _ = (A - c₀) / n := mul_one _
  · exact (ComputeDemandClearing.long_run_iff hc0 hM).mpr ⟨rfl, rfl⟩

/-- **Binding caps recover the competitive outcome.** If every operator
is at positive capacity in Nash equilibrium, each would expand if it
could (margin at least `B * cap j`): tight capacity, not conduct, sets
quantity. Under the stated merit-order hypothesis the dispatch is then
cost-minimal among all dispatches of the same total (Stage 1154
`merit_order_optimal`) — the exact hypothesis matters, since a
high-cost operator at capacity is not merit-order dispatch in general.
Slack capacity is where market power lives; this is the converse
boundary to `withholding`'s idle capacity. -/
theorem binding_caps_competitive {x : J → ℝ} {lam : ℝ} (hB : 0 < B)
    (hNash : NashEq c cap A B x)
    (hatcap : ∀ j, x j = cap j) (hcappos : ∀ j, 0 < cap j)
    (hmerit : CostBasedComputeDispatch.MeritOrder c cap x lam) :
    (∀ j, B * cap j ≤ A - B * ∑ i, x i - c j) ∧
    ∀ y : J → ℝ, (∀ j, 0 ≤ y j ∧ y j ≤ cap j) →
      ∑ j, y j = ∑ j, x j →
      CostBasedComputeDispatch.dispatchCost c x
        ≤ CostBasedComputeDispatch.dispatchCost c y := by
  have hcond := (markup_equation hB).mp hNash
  refine ⟨fun j => (hcond.2 j).2.2 (hatcap j) (hcappos j), fun y hyb hyD => ?_⟩
  exact CostBasedComputeDispatch.merit_order_optimal hmerit hcond.1 rfl hyb hyD

/-- **NEGATIVE: pure spending demand has no strategic maximiser.**
Under Stage 1133 demand `p = M / Q`, a single operator's profit
`M - c₀ * Q` is strictly decreasing in `Q`: every positive quantity is
beaten by half of it, and profit stays below the supremum `M`, never
attained. The same holds for any operator facing zero rival quantity.
Strategic analysis cannot be bolted onto spending demand unchanged —
elasticity or a reservation price is required, and linear-demand
results do not transfer beyond `spending_demand_markup`'s interior
identity. -/
theorem spending_demand_monopoly_degenerate {M c₀ : ℝ}
    (_hM : 0 < M) (hc0 : 0 < c₀) :
    ∀ Q : ℝ, 0 < Q → ∃ Q' : ℝ, 0 < Q' ∧ Q' < Q ∧
      M - c₀ * Q < M - c₀ * Q' ∧ M - c₀ * Q' < M := by
  intro Q hQ
  refine ⟨Q / 2, by linarith, by linarith, by nlinarith, by nlinarith⟩

/-- **NEGATIVE: strategic dispatch need not be cost-efficient.** If a
cheaper operator is below capacity while a dearer operator produces,
the outcome is not pairwise merit order, and moving output from dearer
to cheaper (Stage 1154 `exchange_improves`) gives a same-total dispatch
with strictly lower cost. The excess over the Stage 1154 minimum at the
same total is at least `(c j - c i) * ε` for the exchanged amount `ε`.
Merit order is the benchmark, not the strategic outcome. -/
theorem strategic_not_cost_efficient {x : J → ℝ} {i j : J} (hB : 0 < B)
    (hNash : NashEq c cap A B x) (hij : i ≠ j) (hc : c i < c j)
    (hi : x i < cap i) (hj : 0 < x j) :
    ¬ CostBasedComputeDispatch.PairwiseMerit c cap x ∧
    ∃ y : J → ℝ, (∀ l, 0 ≤ y l ∧ y l ≤ cap l) ∧
      ∑ l, y l = ∑ l, x l ∧
      CostBasedComputeDispatch.dispatchCost c y
        < CostBasedComputeDispatch.dispatchCost c x := by
  have hcond := (markup_equation hB).mp hNash
  constructor
  · intro hmerit
    have := hmerit i j hc hj
    linarith
  · set ε := min (cap i - x i) (x j) with hε
    have hεpos : 0 < ε := lt_min (by linarith) hj
    have hεi : x i + ε ≤ cap i := by
      have h := min_le_left (cap i - x i) (x j)
      linarith
    have hεj : ε ≤ x j := min_le_right _ _
    have hex := CostBasedComputeDispatch.exchange_improves
      (ι := J) (a := fun _ _ => (0 : ℝ))
      hij hc.le hcond.1 hεi hεj hεpos
    dsimp only at hex
    obtain ⟨hb, hsum, hcost, -⟩ := hex
    exact ⟨_, hb, hsum, by
      rw [hcost]
      have : (0:ℝ) < (c j - c i) * ε := mul_pos (by linarith) hεpos
      linarith⟩

end StrategicComputeCompetition

#print axioms StrategicComputeCompetition.stratProfit_update
#print axioms StrategicComputeCompetition.markup_equation
#print axioms StrategicComputeCompetition.spending_demand_markup
#print axioms StrategicComputeCompetition.interior_aggregate
#print axioms StrategicComputeCompetition.symmetric_equilibrium
#print axioms StrategicComputeCompetition.withholding
#print axioms StrategicComputeCompetition.competitive_limit
#print axioms StrategicComputeCompetition.binding_caps_competitive
#print axioms StrategicComputeCompetition.spending_demand_monopoly_degenerate
#print axioms StrategicComputeCompetition.strategic_not_cost_efficient
