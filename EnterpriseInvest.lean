/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import Mathlib
import HouseholdState
import VotedPricedIssuance

/-!
# Enterprise production and investment financed by issuing ownership (Stage 1012)

One enterprise produces `Y = A K^α L^(1-α)` with `0 < α < 1` and `A > 0` (Stage 1005). It
rents capital at `r` and hires labour at `w`; its profit is `π(K, L) = Y - r K - w L`.

**Profit maximisation.**

* `rent_mul`, `wage_mul`: `r(K, L) K = α Y` and `w(K, L) L = (1 - α) Y` at the marginal
  products of Stage 1005.
* `cd_le`: `x^α y^(1-α) ≤ α x + (1 - α) y` for `x ≥ 0`, `y > 0` (Bernoulli's inequality).
* `output_le`: output at any `K ≥ 0`, `L > 0` is at most `r_0 K + w_0 L`, where `r_0` and `w_0`
  are the marginal products at a fixed `(K_0, L_0)`.
* `profit_max`: so at the prices `r_0`, `w_0` the plan `(K_0, L_0)` maximises profit over all
  `K ≥ 0`, `L > 0`, and `profit_at`: the maximum is zero.
* `foc_K`, `foc_L`: conversely, if `(K_0, L_0)` with `K_0, L_0 > 0` maximises profit at prices
  `(r, w)` over the positive quadrant, then `r` and `w` are the marginal products there.
* `demand_iff`: so an interior plan is profit maximising exactly when the factor prices are the
  marginal products at that plan.

**Zero profit under constant returns.**

* `zero_profit`: `w L + r K = Y` (Stage 1005's `euler`).
* `prices_per_worker`, `zero_profit_crs`: the prices depend only on `k = K / L` and equal
  Stage 966's `mpk k` and `wage k`; Stage 966's `exhaust` gives zero profit again in per-worker
  form.

**Investment financed by issuing ownership.** Investment is `I = K' - (1 - δ) K`
(`invest`, `law_of_motion`). After paying out the rent, the enterprise holds undepreciated
capital `V_0 = (1 - δ) K`. Normalise units outstanding to one. The enterprise sells `γ` new
units per unit outstanding, with `γ = I / V_0` (`issueRate`), all of them for money (`λ = 1`
in Stage 884). Households bid `b_h ≥ 0` with `Σ b = I`.

* `Finances δ K I γ`: the financing equation `(1 - δ) K γ = I` itself, with no division.
  `eq_issueRate_iff`: for `δ < 1` and `K > 0` it holds exactly when `γ = issueRate δ K I`;
  `finances_unique`: for `δ ≠ 1` and `K ≠ 0` at most one `γ` finances `I`;
  `finances_delta_one_NEGATIVE`: at `δ = 1` no `γ` finances nonzero `I`, although the
  quotient `issueRate 1 K I` is `0` by Lean's division convention. Equilibrium definitions
  therefore carry `Finances`, and recover `γ = issueRate …` only under `δ < 1`.
* `raised`: the units sold at the price `V_0` per unit raise exactly `I`.
* `fair_price`: Stage 884's clearing price is `V_0`: price per unit equals value per unit.
* `value_after`: value after the sale is `V_0 + Σ b = K'`.
* `capital_per_unit`: `K' / (1 + γ) = V_0`. Issuance at this price does not dilute the value
  of a unit.
* `no_transfer`: by Stage 884's `fair_sale_neutral`, every household's value transfer is zero.
  No household gains or loses by the financing; there is no loan and no interest payment.
* `financed_simplex`: ownership after the sale is still a distribution.
* `pro_rata_unchanged`: if every owner bids in proportion to its share, ownership does not
  change.
* `rate_nonneg`: `γ ≥ 0` exactly when `I ≥ 0`.
* `invest_step_sum`, `advance_invest_valid`: with `γ = issueRate`, the many-saver map of
  Stage 984 keeps total ownership one, and Stage 1010's state moved to `K' = (1 - δ) K + I`
  is again valid.

**Goods market.**

* `resource_identity`: `C + I = Y` exactly when `C + K' = Y + (1 - δ) K`; at `L = 1` the right
  side is Stage 979's `fK(K)`.

Status: **PROVED** for the claims above.

**Not claimed here.** That the bids `b_h` are households' optimal saving at these prices
(Stage 1011 gives optimality at given prices; the fixed point that makes them consistent is not
built). That the share update produced by these bids is the many-saver map `stepK`: the bridge
above sets the growth rate of the share base equal to the issuance rate, not the split of new
units. Disinvestment (`I < 0`, a buyback) is excluded from `no_transfer`. Market clearing in
labour is Stage 1006's, for given capital.
-/

noncomputable section
open scoped BigOperators
open Finset Filter Topology Set

namespace EnterpriseInvest
open FactorPrices

/-! ## Profit maximisation -/

/-- Profit at factor prices `r` and `w`. -/
def profit (A α r w K L : ℝ) : ℝ := output A α K L - r * K - w * L

theorem rent_mul (A α K L : ℝ) (hK : 0 < K) : rent A α K L * K = α * output A α K L := by
  have hK' : K ^ (α - 1) * K = K ^ α := by
    rw [Real.rpow_sub_one hK.ne', div_mul_cancel₀ _ hK.ne']
  unfold rent output
  calc α * A * K ^ (α - 1) * L ^ (1 - α) * K = α * A * (K ^ (α - 1) * K) * L ^ (1 - α) := by
        ring
    _ = α * (A * K ^ α * L ^ (1 - α)) := by rw [hK']; ring

theorem wage_mul (A α K L : ℝ) (hL : 0 < L) : wage A α K L * L = (1 - α) * output A α K L := by
  have hL' : L ^ (-α) * L = L ^ (1 - α) := by
    rw [← Real.rpow_add_one hL.ne']
    congr 1
    ring
  unfold wage output
  calc (1 - α) * A * K ^ α * L ^ (-α) * L = (1 - α) * A * K ^ α * (L ^ (-α) * L) := by ring
    _ = (1 - α) * (A * K ^ α * L ^ (1 - α)) := by rw [hL']; ring

/-- **Weighted arithmetic and geometric means.** -/
theorem cd_le (α x y : ℝ) (hα : 0 < α) (hα1 : α < 1) (hx : 0 ≤ x) (hy : 0 < y) :
    x ^ α * y ^ (1 - α) ≤ α * x + (1 - α) * y := by
  have hb := rpow_one_add_le_one_add_mul_self (s := x / y - 1)
    (by linarith [div_nonneg hx hy.le]) hα.le hα1.le
  rw [add_sub_cancel] at hb
  have e : x ^ α * y ^ (1 - α) = y * (x / y) ^ α := by
    rw [Real.div_rpow hx hy.le, Real.rpow_sub hy, Real.rpow_one]
    have := (Real.rpow_pos_of_pos hy α).ne'
    field_simp
  rw [e]
  have h2 := mul_le_mul_of_nonneg_left hb hy.le
  have e2 : y * (1 + α * (x / y - 1)) = α * x + (1 - α) * y := by
    field_simp
    ring
  linarith

/-- **Output lies below the tangent plane at any interior plan.** -/
theorem output_le (A α K0 L0 K L : ℝ) (hα : 0 < α) (hα1 : α < 1) (hA : 0 < A) (hK0 : 0 < K0)
    (hL0 : 0 < L0) (hK : 0 ≤ K) (hL : 0 < L) :
    output A α K L ≤ rent A α K0 L0 * K + wage A α K0 L0 * L := by
  have hx : 0 ≤ K / K0 := div_nonneg hK hK0.le
  have hy : 0 < L / L0 := div_pos hL hL0
  have hKα : K ^ α = K0 ^ α * (K / K0) ^ α := by
    rw [← Real.mul_rpow hK0.le hx]
    congr 1
    field_simp
  have hLα : L ^ (1 - α) = L0 ^ (1 - α) * (L / L0) ^ (1 - α) := by
    rw [← Real.mul_rpow hL0.le hy.le]
    congr 1
    field_simp
  have hout : output A α K L = output A α K0 L0 * ((K / K0) ^ α * (L / L0) ^ (1 - α)) := by
    unfold output
    rw [hKα, hLα]
    ring
  have e1 : rent A α K0 L0 * K = (rent A α K0 L0 * K0) * (K / K0) := by
    field_simp
  have e2 : wage A α K0 L0 * L = (wage A α K0 L0 * L0) * (L / L0) := by
    field_simp
  have hY0 : 0 ≤ output A α K0 L0 := by
    unfold output
    exact (mul_pos (mul_pos hA (Real.rpow_pos_of_pos hK0 α))
      (Real.rpow_pos_of_pos hL0 (1 - α))).le
  rw [e1, e2, rent_mul A α K0 L0 hK0, wage_mul A α K0 L0 hL0, hout]
  have h := mul_le_mul_of_nonneg_left (cd_le α (K / K0) (L / L0) hα hα1 hx hy) hY0
  linarith

theorem profit_at (A α K0 L0 : ℝ) (hK0 : 0 < K0) (hL0 : 0 < L0) :
    profit A α (rent A α K0 L0) (wage A α K0 L0) K0 L0 = 0 := by
  unfold profit
  have h := euler A α K0 L0 hK0 hL0
  linarith

/-- **At the marginal products the plan `(K_0, L_0)` maximises profit.** -/
theorem profit_max (A α K0 L0 K L : ℝ) (hα : 0 < α) (hα1 : α < 1) (hA : 0 < A)
    (hK0 : 0 < K0) (hL0 : 0 < L0) (hK : 0 ≤ K) (hL : 0 < L) :
    profit A α (rent A α K0 L0) (wage A α K0 L0) K L ≤
      profit A α (rent A α K0 L0) (wage A α K0 L0) K0 L0 := by
  rw [profit_at A α K0 L0 hK0 hL0]
  unfold profit
  have h := output_le A α K0 L0 K L hα hα1 hA hK0 hL0 hK hL
  linarith

theorem foc_K (A α r w K0 L0 : ℝ) (hK0 : 0 < K0) (hL0 : 0 < L0)
    (hmax : ∀ K L, 0 < K → 0 < L → profit A α r w K L ≤ profit A α r w K0 L0) :
    r = rent A α K0 L0 := by
  have hd : HasDerivAt (fun K => profit A α r w K L0) (rent A α K0 L0 - r * 1 - 0) K0 :=
    ((hasDerivAt_K A α K0 L0 hK0).sub ((hasDerivAt_id' K0).const_mul r)).sub
      (hasDerivAt_const K0 (w * L0))
  rw [mul_one, sub_zero] at hd
  have hloc : IsLocalMax (fun K => profit A α r w K L0) K0 :=
    Filter.eventually_of_mem (Ioi_mem_nhds hK0) (fun K hK => hmax K L0 hK hL0)
  have := hloc.hasDerivAt_eq_zero hd
  linarith

theorem foc_L (A α r w K0 L0 : ℝ) (hK0 : 0 < K0) (hL0 : 0 < L0)
    (hmax : ∀ K L, 0 < K → 0 < L → profit A α r w K L ≤ profit A α r w K0 L0) :
    w = wage A α K0 L0 := by
  have hd : HasDerivAt (fun L => profit A α r w K0 L) (wage A α K0 L0 - 0 - w * 1) L0 :=
    ((hasDerivAt_L A α K0 L0 hL0).sub (hasDerivAt_const L0 (r * K0))).sub
      ((hasDerivAt_id' L0).const_mul w)
  rw [mul_one, sub_zero] at hd
  have hloc : IsLocalMax (fun L => profit A α r w K0 L) L0 :=
    Filter.eventually_of_mem (Ioi_mem_nhds hL0) (fun L hL => hmax K0 L hK0 hL)
  have := hloc.hasDerivAt_eq_zero hd
  linarith

/-- **Factor demand.** An interior plan maximises profit exactly at its marginal products. -/
theorem demand_iff (A α r w K0 L0 : ℝ) (hα : 0 < α) (hα1 : α < 1) (hA : 0 < A)
    (hK0 : 0 < K0) (hL0 : 0 < L0) :
    (∀ K L, 0 < K → 0 < L → profit A α r w K L ≤ profit A α r w K0 L0) ↔
      r = rent A α K0 L0 ∧ w = wage A α K0 L0 := by
  constructor
  · intro h
    exact ⟨foc_K A α r w K0 L0 hK0 hL0 h, foc_L A α r w K0 L0 hK0 hL0 h⟩
  · rintro ⟨rfl, rfl⟩ K L hK hL
    exact profit_max A α K0 L0 K L hα hα1 hA hK0 hL0 hK.le hL

/-! ## Zero profit under constant returns -/

theorem zero_profit (A α K L : ℝ) (hK : 0 < K) (hL : 0 < L) :
    wage A α K L * L + rent A α K L * K = output A α K L :=
  euler A α K L hK hL

theorem prices_per_worker (A α K L : ℝ) (hK : 0 < K) (hL : 0 < L) :
    rent A α K L = ModifiedGoldenRule.mpk α A (K / L) ∧
      wage A α K L = WageGrant.wage α A (K / L) := by
  have hc : 0 < 1 / L := one_div_pos.2 hL
  have h := homogeneous A α K L (1 / L) hc hK hL
  have e1 : 1 / L * K = K / L := by ring
  have e2 : 1 / L * L = 1 := by field_simp
  rw [e1, e2] at h
  rw [← h.1, ← h.2, HouseholdState.rent_one, HouseholdState.wage_one]
  exact ⟨rfl, rfl⟩

theorem zero_profit_crs (A α K L : ℝ) (hK : 0 < K) (hL : 0 < L) :
    output A α K L = rent A α K L * K + wage A α K L * L := by
  have hk : 0 < K / L := div_pos hK hL
  have hKL : K / L * L = K := by field_simp
  have h := LabourCapitalCRS.exhaust α A (K / L) L hk hL
  rw [hKL, ← output_eq] at h
  obtain ⟨hr, hw⟩ := prices_per_worker A α K L hK hL
  rw [hr, hw]
  exact h

/-! ## Investment financed by issuing ownership -/

/-- Investment: the new capital stock less undepreciated capital. -/
def invest (δ K K' : ℝ) : ℝ := K' - (1 - δ) * K

theorem law_of_motion (δ K K' : ℝ) : K' = (1 - δ) * K + invest δ K K' := by
  unfold invest
  ring

/-- New units per unit outstanding that finance investment `I` at the price `(1 - δ) K`. -/
def issueRate (δ K I : ℝ) : ℝ := I / ((1 - δ) * K)

/-- **The financing equation, with no division.** Issuing `γ` new units per unit
outstanding at the unit price `(1 - δ) K` raises exactly the investment `I`. Unlike
`γ = issueRate δ K I`, this stays meaningful at `δ = 1`, where it correctly has no
solution for nonzero `I` (`finances_delta_one_NEGATIVE`). -/
def Finances (δ K I γ : ℝ) : Prop := (1 - δ) * K * γ = I

/-- **The financing equation is the issue rate, away from full depreciation.** -/
theorem eq_issueRate_iff (δ K I γ : ℝ) (hδ1 : δ < 1) (hK : 0 < K) :
    γ = issueRate δ K I ↔ Finances δ K I γ := by
  have hV : (1 - δ) * K ≠ 0 := mul_ne_zero (by linarith) hK.ne'
  unfold Finances issueRate
  rw [eq_div_iff hV, mul_comm γ ((1 - δ) * K)]

/-- The issue rate itself finances the investment, for `δ < 1` and `K > 0`. -/
theorem finances_issueRate (δ K I : ℝ) (hδ1 : δ < 1) (hK : 0 < K) :
    Finances δ K I (issueRate δ K I) :=
  (eq_issueRate_iff δ K I (issueRate δ K I) hδ1 hK).1 rfl

/-- **At most one issuance rate finances a given investment**, whenever the unit
price `(1 - δ) K` is nonzero. This needs only `δ ≠ 1`, not `δ < 1`. -/
theorem finances_unique (δ K I : ℝ) (hδ : δ ≠ 1) (hK : K ≠ 0) {γ₁ γ₂ : ℝ}
    (h₁ : Finances δ K I γ₁) (h₂ : Finances δ K I γ₂) : γ₁ = γ₂ := by
  have hV : (1 - δ) * K ≠ 0 :=
    mul_ne_zero (sub_ne_zero.mpr (fun h => hδ h.symm)) hK
  unfold Finances at h₁ h₂
  exact mul_left_cancel₀ hV (h₁.trans h₂.symm)

/-- NEGATIVE: at full depreciation the financing equation cannot fund nonzero
investment, although Lean division makes `issueRate 1 K I = 0`. The real constraint
is the equation, not the quotient at the boundary. -/
theorem finances_delta_one_NEGATIVE (K I γ : ℝ) (hI : I ≠ 0) :
    ¬ Finances 1 K I γ ∧ issueRate 1 K I = 0 := by
  constructor
  · intro h
    unfold Finances at h
    simp only [sub_self, zero_mul] at h
    exact hI h.symm
  · unfold issueRate
    simp

/-- Concrete witness applying `eq_issueRate_iff` at nontrivial numbers:
`δ = 1/2`, `K = 4`, `I = 6` is financed by `γ = 3`, since `(1 - 1/2) * 4 * 3 = 6`,
and `3` is the issue rate there. -/
theorem finances_witness :
    (3 : ℝ) = issueRate (1 / 2) 4 6 ∧ Finances (1 / 2) 4 6 3 :=
  ⟨(eq_issueRate_iff (1 / 2) 4 6 3 (by norm_num) (by norm_num)).2 (by norm_num [Finances]),
    by norm_num [Finances]⟩

/-- NEGATIVE: dropping the hypothesis `δ < 1` breaks `eq_issueRate_iff`. At
`δ = 1`, `K = 4`, `I = 6` the quotient side holds for `γ = 0` (division by zero),
but `0` does not finance `6`. -/
theorem eq_issueRate_NEGATIVE_dropping_delta_lt_one :
    ¬ ((0 : ℝ) = issueRate 1 4 6 ↔ Finances 1 4 6 0) := by
  intro h
  have hγ : (0 : ℝ) = issueRate 1 4 6 := by
    unfold issueRate
    norm_num
  exact (finances_delta_one_NEGATIVE 4 6 0 (by norm_num)).1 (h.1 hγ)

theorem raised (δ K I : ℝ) (hδ1 : δ < 1) (hK : 0 < K) :
    (1 - δ) * K * issueRate δ K I = I := by
  have hV : 0 < (1 - δ) * K := mul_pos (by linarith) hK
  unfold issueRate
  field_simp

theorem rate_nonneg (δ K I : ℝ) (hδ1 : δ < 1) (hK : 0 < K) :
    0 ≤ issueRate δ K I ↔ 0 ≤ I := by
  have hV : 0 < (1 - δ) * K := mul_pos (by linarith) hK
  unfold issueRate
  rw [le_div_iff₀ hV, zero_mul]

theorem value_after (δ K K' : ℝ) :
    (1 - δ) * K + invest δ K K' = K' := by
  unfold invest
  ring

/-- **Issuance at value does not dilute a unit.** -/
theorem capital_per_unit (δ K K' : ℝ) (hδ1 : δ < 1) (hK : 0 < K) (hK' : 0 < K') :
    K' / (1 + issueRate δ K (invest δ K K')) = (1 - δ) * K := by
  have hV : 0 < (1 - δ) * K := mul_pos (by linarith) hK
  have e : 1 + issueRate δ K (invest δ K K') = K' / ((1 - δ) * K) := by
    unfold issueRate invest
    field_simp
    ring
  rw [e]
  field_simp

variable {I : Type*} [Fintype I]

/-- **The clearing price is the value of a unit.** -/
theorem fair_price (δ K : ℝ) (b : I → ℝ) (hδ1 : δ < 1) (hK : 0 < K) (hb : 0 < ∑ j, b j) :
    PricedVote.clearPrice (issueRate δ K (∑ j, b j)) 1 b = (1 - δ) * K := by
  have hV : 0 < (1 - δ) * K := mul_pos (by linarith) hK
  unfold PricedVote.clearPrice issueRate
  field_simp

/-- **Financing investment by issuance moves no value between households.** -/
theorem no_transfer [Nonempty I] (δ K : ℝ) (s b : I → ℝ) (hδ1 : δ < 1) (hK : 0 < K)
    (hb : 0 < ∑ j, b j) (h : I) :
    PricedVote.transfer (issueRate δ K (∑ j, b j)) 1 ((1 - δ) * K) s b h = 0 := by
  have hγ : 0 ≤ issueRate δ K (∑ j, b j) := (rate_nonneg δ K _ hδ1 hK).2 hb.le
  refine PricedVote.fair_sale_neutral _ _ s b hγ hb ?_ h
  rw [one_mul, mul_comm, raised δ K _ hδ1 hK]

theorem financed_simplex [Nonempty I] (δ K : ℝ) (s b : I → ℝ) (hδ1 : δ < 1) (hK : 0 < K)
    (hs : VotedOwnership.Simplex s) (hb0 : ∀ j, 0 ≤ b j) (hb : 0 < ∑ j, b j) :
    VotedOwnership.Simplex (PricedVote.pricedIssue (issueRate δ K (∑ j, b j)) 1 s b) :=
  PricedVote.priced_simplex _ 1 s b ((rate_nonneg δ K _ hδ1 hK).2 hb.le) zero_le_one le_rfl hs
    hb0 hb

/-- **Pro-rata bids leave ownership unchanged.** -/
theorem pro_rata_unchanged [Nonempty I] (γ c : ℝ) (s : I → ℝ) (hγ : 0 ≤ γ) (hc : 0 < c)
    (hs : VotedOwnership.Simplex s) :
    PricedVote.pricedIssue γ 1 s (fun j => c * s j) = s := by
  rw [PricedVote.proportional_bids γ 1 c s hc hs, VotedOwnership.issue_one γ s hγ]

theorem invest_step_sum [Nonempty I] (δ K Inv lam : ℝ) (κ s : I → ℝ) (hδ1 : δ < 1)
    (hK : 0 < K) (hI : 0 ≤ Inv) (hM : 0 < ∑ j, κ j * s j) :
    ∑ i, ConstrainedShares.stepK (issueRate δ K Inv) lam κ s i = 1 :=
  ManySaverMap.step_sum _ lam κ s ((rate_nonneg δ K Inv hδ1 hK).2 hI) hM

theorem advance_invest_valid [Nonempty I] (δ Inv lam : ℝ) (E : HouseholdState.Economy I)
    (hE : E.Valid) (hδ1 : δ < 1) (hI : 0 ≤ Inv) (hl0 : 0 ≤ lam) (hl1 : lam ≤ 1)
    (hM : 0 < HouseholdState.savingMass E) (hK' : 0 < (1 - δ) * E.K + Inv) :
    (HouseholdState.advance (issueRate δ E.K Inv) lam ((1 - δ) * E.K + Inv) E).Valid :=
  HouseholdState.advance_valid _ lam _ E hE ((rate_nonneg δ E.K Inv hδ1 hE.K_pos).2 hI) hl0 hl1
    hM hK'

/-! ## Goods market -/

omit [Fintype I] in
theorem resource_identity (A α δ K K' L C : ℝ) :
    C + invest δ K K' = output A α K L ↔ C + K' = output A α K L + (1 - δ) * K := by
  unfold invest
  constructor <;> intro h <;> linarith

omit [Fintype I] in
theorem resource_identity_one (A α δ K K' C : ℝ) :
    C + invest δ K K' = output A α K 1 ↔ C + K' = RamseyConcave.fK α A δ K := by
  rw [resource_identity]
  unfold RamseyConcave.fK output
  rw [Real.one_rpow, mul_one]

/-- NEGATIVE: at full depreciation the financing equation cannot
fund nonzero investment, although Lean division makes
`issueRate 1 K I = 0`. The real constraint is the equation, not
the quotient at the boundary. -/
theorem full_depreciation_financing_NEGATIVE (K I : ℝ) (hI : I ≠ 0) :
    issueRate 1 K I = 0 ∧ ¬ ∃ γ : ℝ, (1 - 1) * K * γ = I := by
  constructor
  · unfold issueRate; simp
  · rintro ⟨γ, hγ⟩; simp at hγ; exact hI hγ.symm

end EnterpriseInvest

#print axioms EnterpriseInvest.rent_mul
#print axioms EnterpriseInvest.wage_mul
#print axioms EnterpriseInvest.cd_le
#print axioms EnterpriseInvest.output_le
#print axioms EnterpriseInvest.profit_at
#print axioms EnterpriseInvest.profit_max
#print axioms EnterpriseInvest.foc_K
#print axioms EnterpriseInvest.foc_L
#print axioms EnterpriseInvest.demand_iff
#print axioms EnterpriseInvest.zero_profit
#print axioms EnterpriseInvest.prices_per_worker
#print axioms EnterpriseInvest.zero_profit_crs
#print axioms EnterpriseInvest.law_of_motion
#print axioms EnterpriseInvest.eq_issueRate_iff
#print axioms EnterpriseInvest.finances_issueRate
#print axioms EnterpriseInvest.finances_unique
#print axioms EnterpriseInvest.finances_delta_one_NEGATIVE
#print axioms EnterpriseInvest.finances_witness
#print axioms EnterpriseInvest.eq_issueRate_NEGATIVE_dropping_delta_lt_one
#print axioms EnterpriseInvest.raised
#print axioms EnterpriseInvest.rate_nonneg
#print axioms EnterpriseInvest.value_after
#print axioms EnterpriseInvest.capital_per_unit
#print axioms EnterpriseInvest.fair_price
#print axioms EnterpriseInvest.no_transfer
#print axioms EnterpriseInvest.financed_simplex
#print axioms EnterpriseInvest.pro_rata_unchanged
#print axioms EnterpriseInvest.invest_step_sum
#print axioms EnterpriseInvest.advance_invest_valid
#print axioms EnterpriseInvest.resource_identity
#print axioms EnterpriseInvest.resource_identity_one
#print axioms EnterpriseInvest.full_depreciation_financing_NEGATIVE
