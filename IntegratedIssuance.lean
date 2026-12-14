/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import Mathlib
import EnterpriseInvest
import ManySaverStable

/-!
# Endogenous ownership issuance and its price (Stage 1013)

Stage 1012 lets the enterprise finance investment `I = K' - (1 - δ) K` by selling
`γ = I / ((1 - δ) K)` new units per unit outstanding (`EnterpriseInvest.issueRate`) at the
price `p = (1 - δ) K` (units outstanding normalised to one). This stage asks what share
dynamics that financing induces, and how they compare with the many-saver map
`stepK γ λ κ s = issue γ λ (saveStep κ s)` of Stages 909 and 984.

**The price.**

* `price_pos`: `p = (1 - δ) K > 0` for `δ < 1`, `K > 0`. `factor_prices_pos`: the wage and the
  rent are positive too (Stage 1005).
* `rate_pos`: `γ > 0` exactly when `I > 0`.
* `full_depreciation_breaks`: with `δ = 1` the price is zero, and selling units at that price
  raises nothing, so no positive investment can be financed this way. Financing by fair-price
  issuance needs `δ < 1`.

**The induced share dynamics, exactly.**

* `stepK_priced`: for any `γ`, `λ`, the many-saver map is the priced issue of Stage 884 applied
  to the post-saving holdings `x = saveStep κ s`, with bids proportional to `x`.
* `stepK_one`: with every new unit sold for money (`λ = 1`), `stepK γ 1 κ s = saveStep κ s`.
* `endogenous_issue`: put `γ = issueRate δ K I` and bids `b_j = I x_j`. Then the clearing price
  is `p = (1 - δ) K` (fair), every household's value transfer is zero, and the shares after the
  sale are exactly `stepK γ 1 κ s`. So the financing of Stage 1012, preceded by the saving step,
  produces the many-saver map with `λ = 1`, and no value moves between households.
* `value_share`: in general, with `γ = issueRate δ K (Σ b)` and any bids, household `i`'s share
  after the sale is `((1 - δ) K s_i + b_i) / K'`: its share of value is its old value plus what
  it paid, over the new capital stock.

**The gap, stated precisely.**

* `grant_transfer`: the equal-grant part of `stepK` (the fraction `1 - λ` of new units given
  equally) is a value transfer. With bids proportional to `x` and the sold part priced at value,
  household `h` receives `V₀ (1 - λ) γ (1 + λ γ) / (1 + γ) · (1/n - x_h)`.
* `grant_transfer_zero_iff`: for `λ < 1`, `γ > 0`, `V₀ > 0`, that transfer is zero exactly when
  `x_h = 1/n`. So `stepK` with `λ < 1` is **not** transfer-free: it moves value from holders
  above the average share to holders below it. Only `λ = 1` is transfer-free, and there the
  issuance rate does not enter the share map at all.
* `patience_gap`: if instead households keep their old units and bid for new ones in proportion
  to `κ_j s_j` (Stage 884's patience bids), the shares after the sale are
  `(s + γ saveStep κ s) / (1 + γ)`, and they differ from `stepK γ 1 κ s` by
  `(s_i - saveStep κ s i) / (1 + γ)`. `patience_gap_zero_iff`: the two agree exactly when
  `saveStep κ s = s`.

**Paths.** `sharePath γ λ κ x₀` is the many-saver path with a date-dependent issuance rate
`γ_t`.

* `sharePath_simplex`, `sharePath_floor`: with `γ_t ≥ 0`, `0 ≤ λ ≤ 1`, `κ > 0` the path stays on
  the simplex, and from date one every share is at least `(1 - λ) γ_{t-1} / (n (1 + γ_{t-1}))`.
* `invest_path_simplex`: in particular with `γ_t = issueRate δ K_t I_t` and `I_t ≥ 0`.
* `sharePath_one`: with `λ = 1` the path does not depend on the issuance rates at all.

Status: **PROVED** for the claims above.

**Not claimed here.** That the saving step `saveStep` (households keep the fraction `κ_i` of
their holding) is the outcome of optimal saving: the fractions `κ_i` are given. That
`stepK` with `λ < 1` can be financed without a transfer: `grant_transfer` shows it cannot.
-/

noncomputable section
open scoped BigOperators
open Finset

namespace IntegratedIssuance
open VotedOwnership ConstrainedShares EnterpriseInvest

/-! ## The price -/

/-- The price of one unit when units outstanding are normalised to one. -/
def price (δ K : ℝ) : ℝ := (1 - δ) * K

theorem price_pos (δ K : ℝ) (hδ1 : δ < 1) (hK : 0 < K) : 0 < price δ K :=
  mul_pos (by linarith) hK

theorem factor_prices_pos (A α K L : ℝ) (hα : 0 < α) (hα1 : α < 1) (hA : 0 < A) (hK : 0 < K)
    (hL : 0 < L) : 0 < FactorPrices.wage A α K L ∧ 0 < FactorPrices.rent A α K L :=
  FactorPrices.prices_pos A α K L hα hα1 hA hK hL

theorem rate_pos (δ K Inv : ℝ) (hδ1 : δ < 1) (hK : 0 < K) :
    0 < issueRate δ K Inv ↔ 0 < Inv := by
  have hV : 0 < (1 - δ) * K := mul_pos (by linarith) hK
  unfold issueRate
  exact div_pos_iff_of_pos_right hV

/-- **With full depreciation nothing can be financed by issuance.** -/
theorem full_depreciation_breaks (K γ : ℝ) :
    price 1 K = 0 ∧ price 1 K * γ = 0 := by
  unfold price
  constructor <;> ring

variable {I : Type*} [Fintype I]

/-! ## The induced share dynamics -/

/-- **The many-saver map is a priced issue of post-saving holdings.** -/
theorem stepK_priced [Nonempty I] (γ lam c : ℝ) (κ s : I → ℝ) (hκ : ∀ i, 0 ≤ κ i)
    (hs : ∀ i, 0 ≤ s i) (hM : 0 < ∑ j, κ j * s j) (hc : 0 < c) :
    stepK γ lam κ s = PricedVote.pricedIssue γ lam (saveStep κ s) (fun j => c * saveStep κ s j) :=
  (PricedVote.proportional_bids γ lam c _ hc (saveStep_simplex κ s hκ hs hM)).symm

/-- With every new unit sold for money, the issuance rate drops out of the share map. -/
theorem stepK_one (γ : ℝ) (κ s : I → ℝ) (hγ : 0 ≤ γ) : stepK γ 1 κ s = saveStep κ s :=
  issue_one γ _ hγ

/-- **Financing investment by fair-price issuance induces the many-saver map with `λ = 1`.** -/
theorem endogenous_issue [Nonempty I] (δ K Inv : ℝ) (κ s : I → ℝ) (hδ1 : δ < 1) (hK : 0 < K)
    (hI : 0 < Inv) (hκ : ∀ i, 0 ≤ κ i) (hs : ∀ i, 0 ≤ s i) (hM : 0 < ∑ j, κ j * s j) :
    let x := saveStep κ s
    let b := fun j => Inv * x j
    PricedVote.clearPrice (issueRate δ K Inv) 1 b = price δ K ∧
      (∀ h, PricedVote.transfer (issueRate δ K Inv) 1 (price δ K) x b h = 0) ∧
      PricedVote.pricedIssue (issueRate δ K Inv) 1 x b = stepK (issueRate δ K Inv) 1 κ s := by
  intro x b
  have hx : Simplex x := saveStep_simplex κ s hκ hs hM
  have hb : ∑ j, b j = Inv := by
    show ∑ j, Inv * x j = Inv
    rw [← mul_sum, hx.2, mul_one]
  have hb0 : 0 < ∑ j, b j := hb ▸ hI
  refine ⟨?_, fun h => ?_, ?_⟩
  · have := fair_price δ K b hδ1 hK hb0
    rw [hb] at this
    exact this
  · have := no_transfer δ K x b hδ1 hK hb0 h
    rw [hb] at this
    exact this
  · rw [stepK_priced (issueRate δ K Inv) 1 Inv κ s hκ hs hM hI]

/-- **Shares after the sale are shares of value.** -/
theorem value_share (δ K : ℝ) (s b : I → ℝ) (hδ1 : δ < 1) (hK : 0 < K) (hb : 0 < ∑ j, b j)
    (i : I) :
    PricedVote.pricedIssue (issueRate δ K (∑ j, b j)) 1 s b i =
      ((1 - δ) * K * s i + b i) / ((1 - δ) * K + ∑ j, b j) := by
  have hV : 0 < (1 - δ) * K := mul_pos (by linarith) hK
  have hD : 0 < (1 - δ) * K + ∑ j, b j := by linarith
  unfold PricedVote.pricedIssue issueRate
  rw [sub_self, zero_mul, zero_div, add_zero, one_mul]
  field_simp

/-! ## The gap -/

/-- **The equal grant is a value transfer.** -/
theorem grant_transfer [Nonempty I] (γ lam V0 : ℝ) (x : I → ℝ) (hγ : 0 ≤ γ)
    (hpos : 0 < lam * γ * V0) (hx : Simplex x) (h : I) :
    PricedVote.transfer γ lam V0 x (fun j => lam * γ * V0 * x j) h =
      V0 * (1 - lam) * γ * (1 + lam * γ) / (1 + γ) * (1 / (Fintype.card I : ℝ) - x h) := by
  have hsum : ∑ j, lam * γ * V0 * x j = lam * γ * V0 := by rw [← mul_sum, hx.2, mul_one]
  have hb : 0 < ∑ j, lam * γ * V0 * x j := by rw [hsum]; exact hpos
  rw [PricedVote.fair_transfer γ lam V0 x _ hγ hb hsum h, hsum,
    mul_div_cancel_left₀ _ hpos.ne']
  ring

theorem grant_transfer_zero_iff [Nonempty I] (γ lam V0 : ℝ) (x : I → ℝ) (hγ : 0 < γ)
    (hl0 : 0 < lam) (hl1 : lam < 1) (hV : 0 < V0) (hx : Simplex x) (h : I) :
    PricedVote.transfer γ lam V0 x (fun j => lam * γ * V0 * x j) h = 0 ↔
      x h = 1 / (Fintype.card I : ℝ) := by
  have hpos : 0 < lam * γ * V0 := mul_pos (mul_pos hl0 hγ) hV
  rw [grant_transfer γ lam V0 x hγ.le hpos hx h]
  have hc : 0 < V0 * (1 - lam) * γ * (1 + lam * γ) / (1 + γ) := by
    have : 0 < 1 + lam * γ := by nlinarith
    have h1 : 0 < V0 * (1 - lam) := mul_pos hV (by linarith)
    exact div_pos (mul_pos (mul_pos h1 hγ) this) (by linarith)
  constructor
  · intro e
    rcases mul_eq_zero.1 e with e | e
    · exact absurd e hc.ne'
    · linarith
  · intro e
    rw [e, sub_self, mul_zero]

/-- **Patience bids keep old units: the gap to the many-saver map.** -/
theorem patience_gap (γ : ℝ) (κ s : I → ℝ) (hγ : 0 ≤ γ) (i : I) :
    PricedVote.patienceIssue γ κ s i = (s i + γ * saveStep κ s i) / (1 + γ) ∧
      PricedVote.patienceIssue γ κ s i - stepK γ 1 κ s i = (s i - saveStep κ s i) / (1 + γ) := by
  have h1γ : (0 : ℝ) < 1 + γ := by linarith
  have e : PricedVote.patienceIssue γ κ s i = (s i + γ * saveStep κ s i) / (1 + γ) := rfl
  refine ⟨e, ?_⟩
  rw [e, stepK_one γ κ s hγ]
  field_simp
  ring

theorem patience_gap_zero_iff (γ : ℝ) (κ s : I → ℝ) (hγ : 0 ≤ γ) :
    PricedVote.patienceIssue γ κ s = stepK γ 1 κ s ↔ saveStep κ s = s := by
  have h1γ : (0 : ℝ) < 1 + γ := by linarith
  constructor
  · intro h
    funext i
    have := (patience_gap γ κ s hγ i).2
    rw [h, sub_self] at this
    have := (div_eq_zero_iff.1 this.symm).resolve_right h1γ.ne'
    linarith
  · intro h
    funext i
    have := (patience_gap γ κ s hγ i).2
    rw [h, sub_self, zero_div] at this
    linarith

/-! ## Paths with a date-dependent issuance rate -/

/-- The many-saver path with issuance rate `γ t` at date `t`. -/
def sharePath (γ : ℕ → ℝ) (lam : ℝ) (κ x0 : I → ℝ) : ℕ → I → ℝ
  | 0 => x0
  | t + 1 => stepK (γ t) lam κ (sharePath γ lam κ x0 t)

theorem sharePath_succ (γ : ℕ → ℝ) (lam : ℝ) (κ x0 : I → ℝ) (t : ℕ) :
    sharePath γ lam κ x0 (t + 1) = stepK (γ t) lam κ (sharePath γ lam κ x0 t) := rfl

theorem sharePath_simplex [Nonempty I] (γ : ℕ → ℝ) (lam : ℝ) (κ x0 : I → ℝ)
    (hγ : ∀ t, 0 ≤ γ t) (hl0 : 0 ≤ lam) (hl1 : lam ≤ 1) (hκ : ∀ i, 0 < κ i)
    (hx0 : Simplex x0) (t : ℕ) : Simplex (sharePath γ lam κ x0 t) := by
  induction t with
  | zero => exact hx0
  | succ t ih => exact ManySaverInvariant.step_simplex (γ t) lam κ _ (hγ t) hl0 hl1 hκ ih

theorem sharePath_floor [Nonempty I] (γ : ℕ → ℝ) (lam : ℝ) (κ x0 : I → ℝ)
    (hγ : ∀ t, 0 ≤ γ t) (hl0 : 0 ≤ lam) (hl1 : lam ≤ 1) (hκ : ∀ i, 0 < κ i)
    (hx0 : Simplex x0) (t : ℕ) (i : I) :
    ManySaverReduce.cc I (γ t) lam / (1 + γ t) ≤ sharePath γ lam κ x0 (t + 1) i :=
  ManySaverInvariant.step_floor (γ t) lam κ _ (hγ t) hl0 hκ
    (sharePath_simplex γ lam κ x0 hγ hl0 hl1 hκ hx0 t) i

theorem invest_path_simplex [Nonempty I] (δ lam : ℝ) (K Inv : ℕ → ℝ) (κ x0 : I → ℝ)
    (hδ1 : δ < 1) (hK : ∀ t, 0 < K t) (hI : ∀ t, 0 ≤ Inv t) (hl0 : 0 ≤ lam) (hl1 : lam ≤ 1)
    (hκ : ∀ i, 0 < κ i) (hx0 : Simplex x0) (t : ℕ) :
    Simplex (sharePath (fun t => issueRate δ (K t) (Inv t)) lam κ x0 t) :=
  sharePath_simplex _ lam κ x0 (fun t => (rate_nonneg δ (K t) (Inv t) hδ1 (hK t)).2 (hI t)) hl0
    hl1 hκ hx0 t

/-- **With all units sold, the issuance rates do not matter.** -/
theorem sharePath_one (γ γ' : ℕ → ℝ) (κ x0 : I → ℝ) (hγ : ∀ t, 0 ≤ γ t)
    (hγ' : ∀ t, 0 ≤ γ' t) (t : ℕ) : sharePath γ 1 κ x0 t = sharePath γ' 1 κ x0 t := by
  induction t with
  | zero => rfl
  | succ t ih => rw [sharePath_succ, sharePath_succ, ih, stepK_one _ _ _ (hγ t),
      stepK_one _ _ _ (hγ' t)]

end IntegratedIssuance

#print axioms IntegratedIssuance.price_pos
#print axioms IntegratedIssuance.factor_prices_pos
#print axioms IntegratedIssuance.rate_pos
#print axioms IntegratedIssuance.full_depreciation_breaks
#print axioms IntegratedIssuance.stepK_priced
#print axioms IntegratedIssuance.stepK_one
#print axioms IntegratedIssuance.endogenous_issue
#print axioms IntegratedIssuance.value_share
#print axioms IntegratedIssuance.grant_transfer
#print axioms IntegratedIssuance.grant_transfer_zero_iff
#print axioms IntegratedIssuance.patience_gap
#print axioms IntegratedIssuance.patience_gap_zero_iff
#print axioms IntegratedIssuance.sharePath_succ
#print axioms IntegratedIssuance.sharePath_simplex
#print axioms IntegratedIssuance.sharePath_floor
#print axioms IntegratedIssuance.invest_path_simplex
#print axioms IntegratedIssuance.sharePath_one
