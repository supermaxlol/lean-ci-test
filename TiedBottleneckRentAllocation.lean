/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import GridCapacityInvestment
import CostBasedComputeDispatch

/-!
# Tied bottleneck rent allocation (Stage 1160)

Stage 1135 proved that one strict bottleneck takes all spending
(`unique_bottleneck`) and left the tied case open: "With ties between
bottlenecks the split of the rent among them is not pinned." Stage 1154
proved the dispatch-side analogue one-sidedly: given shadow prices `μ`
with complementary slackness, merit order in effective cost
`c j + ∑ k, μ k * a j k` is optimal (`shadow_price_sufficient`), but
existence of `μ` for an optimal dispatch was named as LP strong duality
the programme does not have. This stage closes the tied case exactly and
pins the rent accounts in aggregate even when the split is not pinned.

* `tied_equilibria_characterised`: equilibrium input prices in the Stage
  1135 aggregate model are exactly the simplex
  `{w ≥ 0 : supp w ⊆ TieSet X Q₀, ∑ w = M / Q₀}`, where `Q₀` is the
  smallest capacity. Output and price are pinned; only the division of
  rent among tied inputs is free. The singleton tie set is Stage 1135
  `unique_bottleneck` / `exists_equilibrium` by citation.
* `tied_rent_total_pinned`: total bottleneck rent is `M` in every tied
  equilibrium, each tied input's rent lies in `[0, M]`, and rent shares
  form a probability vector supported on the tie set.
* `tied_split_not_pinned` (NEGATIVE): with two tied inputs there are
  equilibria with identical price and output giving all rent to either
  one, and a continuum between them. Market clearing determines total
  bottleneck rent and nothing about its division between tied owners;
  whoever owns tied grid and cooling capacity, the market does not
  decide between them. A rent-allocation rule is an institutional
  choice, not an equilibrium implication.
* `shadow_prices_exist_aggregate`: in the aggregate unit-requirement
  case shadow prices exist — they are the tied equilibrium input prices
  themselves — and the resulting dispatch is optimal by Stage 1154
  `shadow_price_sufficient`. The general heterogeneous existence
  statement is carried as the named interface `ShadowPriceExistence`;
  it is not silently assumed, and
  `optimal_iff_shadow_prices` states the characterisation conditional
  on it, with sufficiency cited from Stage 1154, not re-proved.
* `rent_accounting_identity`: threshold revenue splits exactly into
  dispatch cost, shared-input shadow rent and operator capacity rent,
  `lam * D = dispatchCost c x + ∑ k, μ k * X k + ∑ j, ν j * cap j`.
  Only the capacity-rent part can fund operator replacement; the
  shared-input part accrues to input owners.
* `shadow_price_support_tied`: a positive shadow price occurs only
  where the input binds — the dispatch form of Stage 1135 `slack_free`.
  Only binding capacity earns rent, so only binding capacity pays to
  expand, subject to the next result.
* `tied_expansion_value_zero` (NEGATIVE): expanding one tied input
  alone creates no output and no rent — the other tied input still
  binds, output, price and total rent are unchanged, even though
  equilibria exist paying the expanded input a positive price. A
  positive shadow price at a tie overstates the unilateral expansion
  value; Stage 1135 `bottleneck_pays_iff` is the strict-bottleneck
  statement and does not extend to ties. Joint expansion of all inputs
  is what pays. Tied grid and cooling capacity must be expanded
  jointly or not at all; unilateral investment in one tied input is
  stranded.

**Supplied:** capacities `X`, `cap`, requirements `a`, costs `c`,
demand/spending; the interior/duality content behind
`ShadowPriceExistence` in the general case. **Derived:** the exact
tied-equilibrium simplex, pinned total rent, unpinned split, aggregate
shadow-price existence, the rent decomposition into input versus
capacity rent, zero unilateral expansion value at ties.

**Built on:** Stage 1135 (`ShortRun`, `bottleneck`, `slack_free`,
`zero_profit`, `unique_bottleneck`, `exists_equilibrium`,
`bottleneck_pays_iff`), Stage 1154 (`FeasibleDispatch`, `MeritOrder`,
`dispatchCost`, `shadow_price_sufficient`). Stage 1137 `split_free` is
operator shares under identical cost; `tied_split_not_pinned` is
input-owner rents under tied capacities — different agents, different
indeterminacy, both preserved.

**Status: PARTIAL.** Exact for the aggregate tie case and for the rent
accounts given shadow prices; general shadow-price existence for
heterogeneous dispatch is conditional on the named interface, not
proved here. No allocation rule for tied rent is derived — that is an
ownership/governance assignment, not a market result.

**Not claimed:** general LP strong duality, a rent-allocation rule,
rationing (Stage 1159), capacity choice (Stage 1161/1163), real-economy
numbers.
-/

namespace TiedBottleneckRentAllocation

open scoped BigOperators
open Finset GridCapacityInvestment CostBasedComputeDispatch

variable {J ι : Type*} [Fintype J] [Fintype ι]
variable {c cap : J → ℝ} {a : J → ι → ℝ} {X : ι → ℝ} {D : ℝ}

/-- Inputs whose capacity equals the bottleneck output `Q`. -/
def TieSet (X : ι → ℝ) (Q : ℝ) : Set ι := {k | X k = Q}

/-- Dual-feasible shadow prices for dispatch at threshold `lam`:
nonnegative, complementary slackness, and merit order in effective
cost `c j + ∑ k, μ k * a j k`. Merit order in effective cost already
encodes the sign pattern: full operators have effective cost at most
`lam`, idle operators at least `lam`, partial operators exactly `lam`. -/
def ShadowPrices (c cap : J → ℝ) (a : J → ι → ℝ) (X : ι → ℝ)
    (x : J → ℝ) (μ : ι → ℝ) (lam : ℝ) : Prop :=
  (∀ k, 0 ≤ μ k) ∧
  (∀ k, μ k * (X k - ∑ j, a j k * x j) = 0) ∧
  MeritOrder (fun j => c j + ∑ k, μ k * a j k) cap x lam

/-- Operator capacity rent per unit of capacity: the margin of the
threshold over effective cost, floored at zero. -/
def capacityRent (c : J → ℝ) (a : J → ι → ℝ) (μ : ι → ℝ) (lam : ℝ)
    (j : J) : ℝ :=
  max (lam - (c j + ∑ k, μ k * a j k)) 0

/-- **General shadow-price existence, as a named interface.** Every
cost-minimal feasible dispatch admits dual-feasible shadow prices.
This is LP strong duality for the dispatch programme; it is stated
here so downstream stages consume it explicitly. It is proved below
only in the aggregate unit-requirement case
(`shadow_prices_exist_aggregate`). -/
def ShadowPriceExistence (c cap : J → ℝ) (a : J → ι → ℝ) (X : ι → ℝ)
    (D : ℝ) : Prop :=
  ∀ x, FeasibleDispatch cap a X D x →
    (∀ y, FeasibleDispatch cap a X D y →
      dispatchCost c x ≤ dispatchCost c y) →
    ∃ μ lam, ShadowPrices c cap a X x μ lam

/-- **The tied case of Stage 1135, exact.** With smallest capacity
`Q₀ > 0` and spending `M > 0`, clearing holds iff output is `Q₀`,
price is `M / Q₀`, and input prices form the simplex of nonnegative
vectors supported on the tie set summing to the price. -/
theorem tied_equilibria_characterised {M p Q Q₀ : ℝ} {w : ι → ℝ}
    (hM : 0 < M) (hQ : 0 < Q₀)
    (hmin : ∀ k, Q₀ ≤ X k) (hmin' : ∃ k, X k = Q₀) :
    ShortRun X M p Q w ↔
      Q = Q₀ ∧ p = M / Q₀ ∧ (∀ k, 0 ≤ w k) ∧
      (∀ k, X k ≠ Q₀ → w k = 0) ∧ ∑ k, w k = p := by
  constructor
  · intro E
    obtain ⟨k, hk, -⟩ := bottleneck hM E
    obtain ⟨k₀, hk₀⟩ := hmin'
    have hQQ : Q = Q₀ := by
      have h1 : Q ≤ Q₀ := hk₀ ▸ E.within k₀
      have h2 : Q₀ ≤ Q := hk ▸ hmin k
      linarith
    have hp : p = M / Q₀ := by
      have h := E.demand
      rw [hQQ, eq_div_iff E.p_pos.ne'] at h
      rw [eq_div_iff hQ.ne']
      linarith
    refine ⟨hQQ, hp, E.w_nonneg, fun k hkne => ?_,
      (zero_profit hM E).symm⟩
    exact E.slack k (by
      rw [hQQ]
      exact lt_of_le_of_ne (hmin k) (Ne.symm hkne))
  · rintro ⟨rfl, rfl, hw, hsupp, hsum⟩
    refine ⟨div_pos hM hQ, hQ.le, hw, hmin, fun k hk => ?_,
      fun Q' _ => by rw [hsum]; simp, by field_simp⟩
    exact hsupp k (ne_of_gt hk)

/-- **Total bottleneck rent is pinned even when the split is not.**
In any tied equilibrium total input rent is all of spending `M`,
each input's rent lies in `[0, M]`, and rent shares sum to one. -/
theorem tied_rent_total_pinned {M p Q Q₀ : ℝ} {w : ι → ℝ}
    (hM : 0 < M) (hQ : 0 < Q₀)
    (hmin : ∀ k, Q₀ ≤ X k) (hmin' : ∃ k, X k = Q₀)
    (E : ShortRun X M p Q w) :
    ∑ k, w k * X k = M ∧
    (∀ k, 0 ≤ w k * X k ∧ w k * X k ≤ M) ∧
    ∑ k, (w k * X k) / M = 1 := by
  obtain ⟨-, hp, hw, hsupp, hsum⟩ :=
    (tied_equilibria_characterised hM hQ hmin hmin').mp E
  have hterm : ∀ k, w k * X k = Q₀ * w k := by
    intro k
    by_cases hk : X k = Q₀
    · rw [hk]; ring
    · rw [hsupp k hk]; ring
  have htotal : ∑ k, w k * X k = M := by
    rw [sum_congr rfl fun k _ => hterm k, ← Finset.mul_sum, hsum, hp]
    field_simp
  refine ⟨htotal, fun k => ⟨?_, ?_⟩, ?_⟩
  · rw [hterm k]
    exact mul_nonneg hQ.le (hw k)
  · have hle : w k * X k ≤ ∑ i, w i * X i :=
      Finset.single_le_sum (f := fun i => w i * X i) (fun i _ => by
        rw [hterm i]; exact mul_nonneg hQ.le (hw i)) (mem_univ k)
    rw [htotal] at hle
    exact hle
  · rw [← Finset.sum_div, htotal]
    exact div_self hM.ne'

/-- **NEGATIVE: the tied split is not pinned.** Two tied inputs admit
equilibria with identical price and output giving all rent to either
one, and every convex combination between them is also an
equilibrium. Clearing determines total rent, not its division. -/
theorem tied_split_not_pinned [DecidableEq ι] {M Q₀ : ℝ} {k₁ k₂ : ι}
    (hM : 0 < M) (hQ : 0 < Q₀)
    (hmin : ∀ k, Q₀ ≤ X k) (hk₁ : X k₁ = Q₀) (hk₂ : X k₂ = Q₀)
    (hne : k₁ ≠ k₂) :
    let w₁ : ι → ℝ := Function.update 0 k₁ (M / Q₀)
    let w₂ : ι → ℝ := Function.update 0 k₂ (M / Q₀)
    ShortRun X M (M / Q₀) Q₀ w₁ ∧ ShortRun X M (M / Q₀) Q₀ w₂ ∧
    w₁ ≠ w₂ ∧
    ∀ t : ℝ, 0 ≤ t → t ≤ 1 →
      ShortRun X M (M / Q₀) Q₀ (fun k => t * w₁ k + (1 - t) * w₂ k) := by
  classical
  intro w₁ w₂
  have hsum₁ : ∑ k, w₁ k = M / Q₀ := by
    rw [Fintype.sum_eq_single k₁ (fun k hk => by
      simp [w₁, Function.update_of_ne hk])]
    simp [w₁]
  have hsum₂ : ∑ k, w₂ k = M / Q₀ := by
    rw [Fintype.sum_eq_single k₂ (fun k hk => by
      simp [w₂, Function.update_of_ne hk])]
    simp [w₂]
  have hsupp₁ : ∀ k, X k ≠ Q₀ → w₁ k = 0 := by
    intro k hk
    simp only [w₁, Function.update_apply, Pi.zero_apply]
    split_ifs with h
    · exact absurd (h ▸ hk₁) hk
    · rfl
  have hsupp₂ : ∀ k, X k ≠ Q₀ → w₂ k = 0 := by
    intro k hk
    simp only [w₂, Function.update_apply, Pi.zero_apply]
    split_ifs with h
    · exact absurd (h ▸ hk₂) hk
    · rfl
  have hnonneg₁ : ∀ k, 0 ≤ w₁ k := by
    intro k
    simp only [w₁, Function.update_apply, Pi.zero_apply]
    split_ifs
    · exact (div_pos hM hQ).le
    · exact le_rfl
  have hnonneg₂ : ∀ k, 0 ≤ w₂ k := by
    intro k
    simp only [w₂, Function.update_apply, Pi.zero_apply]
    split_ifs
    · exact (div_pos hM hQ).le
    · exact le_rfl
  have hchar : ∀ w' : ι → ℝ, ShortRun X M (M / Q₀) Q₀ w' ↔
      Q₀ = Q₀ ∧ M / Q₀ = M / Q₀ ∧ (∀ k, 0 ≤ w' k) ∧
      (∀ k, X k ≠ Q₀ → w' k = 0) ∧ ∑ k, w' k = M / Q₀ :=
    fun w' => tied_equilibria_characterised (X := X) (M := M)
      (p := M / Q₀) (Q := Q₀) (Q₀ := Q₀) (w := w') hM hQ hmin ⟨k₁, hk₁⟩
  refine ⟨(hchar w₁).mpr ⟨rfl, rfl, hnonneg₁, hsupp₁, hsum₁⟩,
    (hchar w₂).mpr ⟨rfl, rfl, hnonneg₂, hsupp₂, hsum₂⟩, ?_, ?_⟩
  · intro h
    have h1 : w₁ k₁ = M / Q₀ := by simp [w₁]
    have h2 : w₂ k₁ = 0 := by simp [w₂, hne]
    rw [h] at h1
    rw [h2] at h1
    exact (div_pos hM hQ).ne' h1.symm
  · intro t ht0 ht1
    refine (hchar _).mpr ⟨rfl, rfl, fun k => ?_, fun k hk => ?_, ?_⟩
    · exact add_nonneg (mul_nonneg ht0 (hnonneg₁ k))
        (mul_nonneg (by linarith) (hnonneg₂ k))
    · rw [hsupp₁ k hk, hsupp₂ k hk]; ring
    · rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
        hsum₁, hsum₂]
      ring

/-- **Shadow prices exist in the aggregate case.** One operator with
unit requirements, capacity the bottleneck output, zero own cost:
the tied equilibrium input prices are shadow prices at threshold the
compute price, and the dispatch is optimal by Stage 1154
`shadow_price_sufficient`. -/
theorem shadow_prices_exist_aggregate {M p Q Q₀ : ℝ} {w : ι → ℝ}
    (hM : 0 < M) (hQ : 0 < Q₀)
    (hmin : ∀ k, Q₀ ≤ X k) (hmin' : ∃ k, X k = Q₀)
    (E : ShortRun X M p Q w) :
    ShadowPrices (fun _ : Fin 1 => 0) (fun _ : Fin 1 => Q₀)
        (fun _ _k => 1) X (fun _ : Fin 1 => Q₀) w p ∧
    FeasibleDispatch (fun _ : Fin 1 => Q₀) (fun _ _k => 1) X Q₀
        (fun _ : Fin 1 => Q₀) ∧
    ∀ y, FeasibleDispatch (fun _ : Fin 1 => Q₀) (fun _ _k => 1) X Q₀ y →
      dispatchCost (fun _ : Fin 1 => 0) (fun _ : Fin 1 => Q₀) ≤
        dispatchCost (fun _ : Fin 1 => 0) y := by
  obtain ⟨-, hp, hw, hsupp, hsum⟩ :=
    (tied_equilibria_characterised hM hQ hmin hmin').mp E
  have hcs : ∀ k, w k * (X k - ∑ _j : Fin 1, (1 : ℝ) * Q₀) = 0 := by
    intro k
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      one_smul, one_mul]
    by_cases hk : X k = Q₀
    · rw [hk]; ring
    · rw [hsupp k hk]; ring
  have hmerit : MeritOrder
      (fun _ : Fin 1 => (0 : ℝ) + ∑ k, w k * 1)
      (fun _ : Fin 1 => Q₀) (fun _ : Fin 1 => Q₀) p := by
    intro j
    simp only [mul_one, hsum, zero_add]
    exact ⟨fun h => absurd h (lt_irrefl p),
      fun h => absurd h (lt_irrefl p)⟩
  have hfeas : FeasibleDispatch (fun _ : Fin 1 => Q₀)
      (fun _ k => 1) X Q₀ (fun _ : Fin 1 => Q₀) := by
    refine ⟨fun j => ⟨hQ.le, le_rfl⟩, by simp, fun k => ?_⟩
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      one_smul, one_mul]
    exact hmin k
  refine ⟨⟨hw, hcs, hmerit⟩, hfeas, ?_⟩
  exact shadow_price_sufficient hw hfeas hcs hmerit

/-- **Optimal dispatch characterisation, conditional on the named
interface.** Under `ShadowPriceExistence`, a feasible dispatch is
cost-minimal iff it admits dual-feasible shadow prices. Sufficiency
is Stage 1154 `shadow_price_sufficient`, cited not re-proved. -/
theorem optimal_iff_shadow_prices {x : J → ℝ}
    (hdual : ShadowPriceExistence c cap a X D)
    (hfeas : FeasibleDispatch cap a X D x) :
    (∀ y, FeasibleDispatch cap a X D y →
      dispatchCost c x ≤ dispatchCost c y) ↔
    ∃ μ lam, ShadowPrices c cap a X x μ lam := by
  constructor
  · exact hdual x hfeas
  · rintro ⟨μ, lam, hμ, hcs, hmerit⟩
    exact shadow_price_sufficient hμ hfeas hcs hmerit

/-- **Rent accounting identity.** Threshold revenue splits exactly
into dispatch cost, shared-input shadow rent and operator capacity
rent. Shared-input rent is at most threshold revenue minus dispatch
cost, with equality iff no operator earns capacity rent. -/
theorem rent_accounting_identity {x : J → ℝ} {μ : ι → ℝ} {lam : ℝ}
    (hfeas : FeasibleDispatch cap a X D x)
    (hsp : ShadowPrices c cap a X x μ lam) :
    lam * D = dispatchCost c x + ∑ k, μ k * X k +
        ∑ j, capacityRent c a μ lam j * cap j ∧
    ∑ k, μ k * X k ≤ lam * D - dispatchCost c x ∧
    (∑ k, μ k * X k = lam * D - dispatchCost c x ↔
      ∀ j, capacityRent c a μ lam j * cap j = 0) := by
  obtain ⟨hxb, hxD, -⟩ := hfeas
  obtain ⟨-, hcs, hmerit⟩ := hsp
  have hper : ∀ j, lam * x j = c j * x j +
      (∑ k, μ k * (a j k * x j)) + capacityRent c a μ lam j * cap j := by
    intro j
    have heff : (∑ k, μ k * (a j k * x j)) =
        (∑ k, μ k * a j k) * x j := by
      rw [Finset.sum_mul]
      exact sum_congr rfl fun k _ => by ring
    rw [heff]
    unfold capacityRent
    rcases lt_trichotomy (c j + ∑ k, μ k * a j k) lam with h | h | h
    · have hxj : x j = cap j := (hmerit j).1 h
      rw [max_eq_left (by linarith : (0:ℝ) ≤
        lam - (c j + ∑ k, μ k * a j k)), hxj]
      ring
    · rw [max_eq_right (by linarith : lam - (c j + ∑ k, μ k * a j k) ≤ 0)]
      have : lam = c j + ∑ k, μ k * a j k := h.symm
      rw [this]; ring
    · have hxj : x j = 0 := (hmerit j).2 h
      rw [max_eq_right (by linarith : lam - (c j + ∑ k, μ k * a j k) ≤ 0),
        hxj]
      ring
  have hinput : ∑ j, ∑ k, μ k * (a j k * x j) = ∑ k, μ k * X k := by
    rw [Finset.sum_comm]
    refine sum_congr rfl fun k _ => ?_
    have h1 : ∑ j, μ k * (a j k * x j) =
        μ k * ∑ j, a j k * x j := by
      rw [Finset.mul_sum]
    rw [h1]
    have h2 := hcs k
    have h3 := mul_sub (μ k) (X k) (∑ j, a j k * x j)
    linarith
  have hsum : lam * D = dispatchCost c x + ∑ k, μ k * X k +
      ∑ j, capacityRent c a μ lam j * cap j := by
    have h := congrArg (fun s => s) (sum_congr rfl
      (s₁ := Finset.univ) fun j _ => hper j)
    rw [← Finset.mul_sum, hxD] at h
    rw [h, Finset.sum_add_distrib, Finset.sum_add_distrib, hinput]
    unfold dispatchCost
    ring
  have hcap_nonneg : ∀ j, 0 ≤ capacityRent c a μ lam j * cap j := by
    intro j
    apply mul_nonneg _ (le_trans (hxb j).1 (hxb j).2)
    unfold capacityRent
    exact le_max_right _ _
  refine ⟨hsum, by
    have hnn : 0 ≤ ∑ j, capacityRent c a μ lam j * cap j :=
      Finset.sum_nonneg fun j _ => hcap_nonneg j
    linarith, ?_⟩
  constructor
  · intro heq j
    have htot : ∑ i, capacityRent c a μ lam i * cap i = 0 := by
      linarith
    exact (Finset.sum_eq_zero_iff_of_nonneg
      (fun i _ => hcap_nonneg i)).mp htot j (mem_univ j)
  · intro hall
    rw [Finset.sum_eq_zero (fun j _ => hall j)] at hsum
    linarith

/-- **Positive shadow prices only where the input binds** — the
dispatch form of Stage 1135 `slack_free`. Only binding capacity
earns rent. -/
theorem shadow_price_support_tied {x : J → ℝ} {μ : ι → ℝ} {lam : ℝ}
    (hsp : ShadowPrices c cap a X x μ lam) {k : ι} (hk : 0 < μ k) :
    ∑ j, a j k * x j = X k := by
  have h := hsp.2.1 k
  rcases mul_eq_zero.mp h with hμ | hsub
  · linarith
  · linarith [sub_eq_zero.mp hsub]

/-- **NEGATIVE: expanding one tied input alone creates nothing.**
With two tied bottleneck inputs, equilibria exist paying the first a
positive price, yet after expanding it alone output, price and total
rent are unchanged — the second input still binds. Joint expansion
of every input by `ε` is what pays: output rises to `Q₀ + ε`. Stage
1135 `bottleneck_pays_iff` does not extend to ties. -/
theorem tied_expansion_value_zero [DecidableEq ι] {M Q₀ ε : ℝ}
    {k₁ k₂ : ι}
    (hM : 0 < M) (hQ : 0 < Q₀) (hε : 0 < ε)
    (hmin : ∀ k, Q₀ ≤ X k) (hk₁ : X k₁ = Q₀) (hk₂ : X k₂ = Q₀)
    (hne : k₁ ≠ k₂) :
    (∃ w, ShortRun X M (M / Q₀) Q₀ w ∧ 0 < w k₁) ∧
    (∀ p Q w, ShortRun (Function.update X k₁ (Q₀ + ε)) M p Q w →
      Q = Q₀ ∧ p = M / Q₀ ∧
      ∑ k, w k * Function.update X k₁ (Q₀ + ε) k = M) ∧
    (∃ w, ShortRun (fun k => X k + ε) M (M / (Q₀ + ε)) (Q₀ + ε) w) := by
  classical
  obtain ⟨h1, -, -, -⟩ := tied_split_not_pinned hM hQ hmin hk₁ hk₂ hne
  refine ⟨⟨Function.update 0 k₁ (M / Q₀), h1, by
    simp [div_pos hM hQ]⟩, ?_, ?_⟩
  · intro p Q w E
    have hmin' : ∀ k, Q₀ ≤ Function.update X k₁ (Q₀ + ε) k := by
      intro k
      by_cases hk : k = k₁
      · rw [hk]
        simp only [Function.update_self]
        linarith
      · rw [Function.update_of_ne hk]
        exact hmin k
    have hex : ∃ k, Function.update X k₁ (Q₀ + ε) k = Q₀ :=
      ⟨k₂, by rw [Function.update_of_ne (Ne.symm hne)]; exact hk₂⟩
    obtain ⟨hQ', hp', -⟩ :=
      (tied_equilibria_characterised hM hQ hmin' hex).mp E
    exact ⟨hQ', hp', (tied_rent_total_pinned hM hQ hmin' hex E).1⟩
  · have hQε : 0 < Q₀ + ε := by linarith
    have hmin' : ∀ k, Q₀ + ε ≤ X k + ε := fun k => by
      have := hmin k; linarith
    have hex : ∃ k, X k + ε = Q₀ + ε := ⟨k₁, by rw [hk₁]⟩
    refine ⟨Function.update 0 k₁ (M / (Q₀ + ε)), ?_⟩
    refine (tied_equilibria_characterised hM hQε hmin' hex).mpr
      ⟨rfl, rfl, fun k => ?_, fun k hk => ?_, ?_⟩
    · simp only [Function.update_apply, Pi.zero_apply]
      split_ifs
      · exact (div_pos hM hQε).le
      · exact le_rfl
    · simp only [Function.update_apply, Pi.zero_apply]
      split_ifs with h
      · exact absurd (by rw [h, hk₁] : X k + ε = Q₀ + ε) hk
      · rfl
    · rw [Fintype.sum_eq_single k₁ (fun k hk => by
        simp [Function.update_of_ne hk])]
      simp

end TiedBottleneckRentAllocation

#print axioms TiedBottleneckRentAllocation.tied_equilibria_characterised
#print axioms TiedBottleneckRentAllocation.tied_rent_total_pinned
#print axioms TiedBottleneckRentAllocation.tied_split_not_pinned
#print axioms TiedBottleneckRentAllocation.shadow_prices_exist_aggregate
#print axioms TiedBottleneckRentAllocation.optimal_iff_shadow_prices
#print axioms TiedBottleneckRentAllocation.rent_accounting_identity
#print axioms TiedBottleneckRentAllocation.shadow_price_support_tied
#print axioms TiedBottleneckRentAllocation.tied_expansion_value_zero
