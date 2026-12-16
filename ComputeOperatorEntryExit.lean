/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import DynamicOperatorMarketClearing
import ComputeProjectViabilityPath
import ComputeDemandClearing
import ComputeProjectFinanceability

/-!
# Compute operator entry and exit (Stage 1157)

Stage 1155 clears a market for a fixed set of operators and Stage 1156 says
when one operator's path stops being viable, but nobody enters and nobody
leaves, and the zero-profit boundary of Stages 1133/1137 is proved for
operators already inside with no entry cost. This stage makes the active
set an equilibrium object: clearing (Stage 1155 `ClearsAt`) restricted to
active operators, no inactive operator profits from entry evaluated at the
*post-entry* clearing price, and no active operator prefers exit at salvage
value. Entry cost `F j` is sunk (hardware, grid connection, site); salvage
`S j ≤ F j` is what exit recovers, strictly less once hardware is installed
and partly obsolete (Stages 1138/1148). Continuation value is undiscounted
cumulative rent over the horizon `T`; the one-date form amortises entry
cost and salvage as `F j / T` and `S j / T`, because entry cost is a stock
and rent is a flow. Deviations are single-operator; coalitional entry is
not claimed. Exit here is solvent voluntary exit; insolvent resolution is
Stage 1215.

* `entry_threshold`: entry is taken exactly when cumulative post-entry rent
  exceeds entry cost *and* entry is financeable in Stage 1140's sense
  (`financeable_iff` cited): subscriptions cover entry cost, the outside
  option and the buffer. Profitable entry can be unfinanceable and
  financeable entry unprofitable; the two conditions are stated as a
  conjunction, not merged.
* `exit_threshold`: exit is preferred exactly when salvage exceeds
  cumulative continuation rent. Stage 1133 `demand_fall_loss` is the
  one-operator shadow: spending below `(u + v) * B` puts continuation rent
  below holding cost, so the exit inequality binds whenever salvage covers
  the shortfall. Where continuation is not viable at any horizon (Stage
  1156 `finite_reserve_negative_upkeep`) and salvage is positive, exit
  dominates riding cash to the failure date.
* `hysteresis_band`: if `S j < F j` there is a nonempty interval of
  per-date rents in which an inactive operator does not enter and an
  active operator does not exit. The zero-profit boundary is a band, not
  Stage 1133's point `p = c`, and the same rent is consistent with `j`
  active or inactive depending on history.
* `zero_profit_boundary`: in any `EntryEq` active rents are at least
  `S j / T` and inactive post-entry rents at most `F j / T`; a marginal
  active operator (`p = c j`) earns zero rent, so no-exit forces
  `S j ≤ 0` — slack-regime clearing with positive salvage is unstable to
  exit of the marginal operator.
* `costless_entry_recovers_1133`: at zero entry cost and salvage the band
  collapses to Stage 1133's point boundary (`long_run_iff` cited), rents
  are zero, and owners earn exactly `ρ` (`owners_earn_patience` cited).
  What the slice hides: sunk cost, salvage discount, heterogeneity.
* `entry_lowers_price`, `entry_can_cause_exit`: in the full regime entry
  adds capacity and strictly lowers price `M / ∑ cap` (Stage 1155
  `price_regimes`), strictly lowers incumbent rent, and can push an
  incumbent below its exit threshold. The entrant does not internalise
  the rent destruction.
* `exists_entry_eq_identical`: identical-operator existence by explicit
  witness. General heterogeneous existence is not claimed: with arbitrary
  costs, capacities, entry costs and salvage values the single-deviation
  conditions need not have a fixed point (Stages 1164/1244).
* `active_set_not_pinned` (NEGATIVE): identical operators, costless entry,
  two different active sets are both `EntryEq` at the same price and
  aggregate quantity — the entry form of Stage 1137 `split_free`.
  Equilibrium pins price, aggregate quantity and the rent band, not who
  is active.

**Supplied:** potential operators and costs (Stage 1153), capacity menu,
entry costs `F j`, salvage values `S j` (bounded by Stage 1148 resale,
discounted by Stage 1138 obsolescence; the values themselves supplied),
spending `M`, horizon `T`, shared inputs `X`, budget lines behind
continuation rent (Stage 1149). **Derived:** the active-set equilibrium
definition, entry/exit thresholds with financeability separated, the
hysteresis band, the boundary characterisation, costless recovery of
Stage 1133, the entry externality, identical-operator existence and
active-set multiplicity.

**Built on.** Stage 1155 (`ClearsAt`, `price_regimes`), Stage 1156
(`Viable`, `finite_reserve_negative_upkeep`), Stages 1153/1154 (costs,
capacities, the rent term), Stage 1133 (`long_run_iff`,
`owners_earn_patience`, `demand_fall_loss`), Stage 1137 (`split_free`),
Stage 1140 (`financeable_iff`).

**Status: PARTIAL.** Thresholds, band, boundary, externality and
multiplicity are exact for the stated model and identical-operator
existence is proved, but entry cost, salvage and the capacity menu are
supplied, continuation value is undiscounted cumulative rent, deviations
are single-operator, and general heterogeneous existence is open.

**Not claimed.** Entrant capacity choice (Stage 1163), stationary long-run
equilibrium with entry (Stage 1164), discounted operator value (Stage
1165), strategic deterrence (Stage 1158), coalitional entry, insolvent
resolution (Stage 1215), any number about a real economy.
-/

namespace ComputeOperatorEntryExit

open scoped BigOperators
open Finset DynamicOperatorMarketClearing

variable {J ι : Type*} [Fintype J] [Fintype ι] [DecidableEq J]
variable {c cap F S : J → ℝ} {a : J → ι → ℝ} {X : ι → ℝ} {M : ℝ} {T : ℕ}

/-- Rent of operator `j` at price `p` dispatched `x`: the Stage 1154 rent
term `(p - c j) * x j`. -/
def rent (c : J → ℝ) (p : ℝ) (x : J → ℝ) (j : J) : ℝ :=
  (p - c j) * x j

/-- Cumulative rent over horizon `T` from a dated rent path, undiscounted. -/
def cumRent (r : ℕ → ℝ) (T : ℕ) : ℝ :=
  ∑ t ∈ Finset.range T, r t

/-- One-date active-set equilibrium at horizon `T`: clearing on the active
set, no profitable entry at the post-entry clearing price, no profitable
exit at salvage value. Entry and salvage are amortised over the horizon. -/
structure EntryEq (c cap F S : J → ℝ) (a : J → ι → ℝ) (X : ι → ℝ)
    (M : ℝ) (T : ℕ) (A : Finset J) (p D : ℝ) (x : J → ℝ) : Prop where
  clears : ClearsAt c (fun j => if j ∈ A then cap j else 0) a X M p D x
  inactive_zero : ∀ j ∉ A, x j = 0
  no_entry : ∀ j ∉ A, ∀ p' x',
    ClearsAt c (fun i => if i ∈ insert j A then cap i else 0) a X M p' D x' →
    rent c p' x' j ≤ F j / T
  no_exit : ∀ j ∈ A, S j / T ≤ rent c p x j

omit [Fintype J] [DecidableEq J] in
/-- **Entry threshold.** Entry is taken exactly when cumulative post-entry
rent exceeds the sunk entry cost and entry is financeable: subscriptions
cover entry cost, the outside option and Stage 1140's buffer
(`financeable_iff` cited, not re-proved). -/
theorem entry_threshold {j : J} {r : ℕ → ℝ} {Sub R : ℝ} {xs : List ℝ} :
    (F j < cumRent r T ∧ FormationLedgerCore.CashSafe (Sub - (F j + R)) xs) ↔
      F j < cumRent r T ∧ F j + R + FormationLedgerCore.bufferNeeded xs ≤ Sub := by
  rw [ComputeProjectFinanceability.financeable_iff]

omit [Fintype J] [DecidableEq J] in
/-- **Exit threshold.** Exit at salvage `S j` is strictly preferred exactly
when salvage exceeds cumulative continuation rent; staying is weakly
preferred exactly when continuation rent covers salvage. -/
theorem exit_threshold {j : J} {r : ℕ → ℝ} :
    (cumRent r T < S j ↔ ¬ S j ≤ cumRent r T) ∧
    (S j ≤ cumRent r T ↔ ¬ cumRent r T < S j) := by
  exact ⟨lt_iff_not_ge, not_lt.symm⟩

omit [Fintype J] [DecidableEq J] in
/-- **The zero-profit boundary is a hysteresis band.** If salvage is below
entry cost, some per-date rent leaves an inactive operator unwilling to
enter and an active operator unwilling to exit: the same rent is
consistent with `j` active and with `j` inactive, depending on history. -/
theorem hysteresis_band {j : J} (hSF : S j < F j) (hT : 0 < T) :
    ∃ r : ℝ, S j / T < r ∧ r < F j / T ∧ ¬ F j / T < r ∧ ¬ r < S j / T := by
  have hT' : (0 : ℝ) < T := by exact_mod_cast hT
  refine ⟨(S j / T + F j / T) / 2, ?_, ?_, ?_, ?_⟩ <;>
    · have h : S j / T < F j / T := by
        apply div_lt_div_of_pos_right hSF hT'
      linarith

omit [Fintype ι] in
/-- **Boundary characterisation.** In any active-set equilibrium active
rents cover amortised salvage, inactive post-entry rents do not exceed
amortised entry cost, and a marginal active operator (`p = c j`) forces
`S j ≤ 0`: slack clearing with positive salvage is unstable to exit. -/
theorem zero_profit_boundary {A : Finset J} {p D : ℝ} {x : J → ℝ}
    (hE : EntryEq c cap F S a X M T A p D x) (hT : 0 < T) :
    (∀ j ∈ A, S j / T ≤ rent c p x j) ∧
    (∀ j ∉ A, ∀ p' x',
      ClearsAt c (fun i => if i ∈ insert j A then cap i else 0) a X M p' D x' →
      rent c p' x' j ≤ F j / T) ∧
    (∀ j ∈ A, p = c j → S j ≤ 0) := by
  refine ⟨hE.no_exit, hE.no_entry, fun j hj hpj => ?_⟩
  have h := hE.no_exit j hj
  have hr : rent c p x j = 0 := by unfold rent; rw [hpj]; ring
  rw [hr] at h
  have hT' : (0 : ℝ) < T := by exact_mod_cast hT
  exact (div_nonpos_iff).mp h |>.elim (fun h' => by linarith [h'.2]) (fun h' => h'.1)

omit [Fintype J] [DecidableEq J] in
/-- **Costless entry recovers Stage 1133.** With a single cost `c₀`, the
long-run clearing price is `c₀`, quantity is `M / c₀`
(`long_run_iff` cited), rent at that price is zero for every dispatch,
and owners earn exactly `ρ` in the holding-cost form
(`owners_earn_patience` cited). The band collapses to a point. -/
theorem costless_entry_recovers_1133 {c₀ p D q δh ρ v B : ℝ}
    (hc : 0 < c₀) (hM : 0 < M) (hq : 0 < q) (hB : 0 < B)
    (hEq : ComputeDemandClearing.LongRunEq c₀ M p D) :
    p = c₀ ∧ D = M / c₀ ∧
    (∀ x : J → ℝ, ∀ j, rent (fun _ => c₀) p x j = 0) ∧
    ComputeClaims.cashFlow (q * (δh + ρ) + v - v) q δh 0 B / (q * B) = ρ := by
  obtain ⟨hp, hD⟩ := (ComputeDemandClearing.long_run_iff hc hM).mp hEq
  refine ⟨hp, hD, fun x j => by unfold rent; rw [hp]; ring,
    ComputeDemandClearing.owners_earn_patience hq hB⟩

/-- **Entry lowers the full-regime price.** Adding entrant capacity
`cap j > 0` to active capacity `s > 0` strictly lowers the Stage 1155
full-regime price `M / s` when spending is positive. -/
theorem entry_lowers_price {s capj : ℝ} (hM : 0 < M) (hs : 0 < s)
    (hcap : 0 < capj) :
    M / (s + capj) < M / s := by
  apply div_lt_div_of_pos_left hM hs (by linarith)

/-- **Entry can cause exit.** There are parameters in which an incumbent's
rent covers its amortised salvage before entry and falls below it after
entry lowers the full-regime price: private entry profitability does not
preserve incumbent viability, and the entrant does not internalise the
rent destruction. Constructive witness. -/
theorem entry_can_cause_exit :
    ∃ M s capj ci capi thresh : ℝ,
      0 < M ∧ 0 < s ∧ 0 < capj ∧
      thresh ≤ (M / s - ci) * capi ∧
      (M / (s + capj) - ci) * capi < thresh := by
  refine ⟨1, 1, 1, 0, 1, 3 / 4, one_pos, one_pos, one_pos, by norm_num, by norm_num⟩

/-- The identical-operator witness data: two operators, unit cost and
capacity, unit spending, no shared inputs, costless entry and salvage. -/
private theorem identical_witness (A : Finset (Fin 2)) (x : Fin 2 → ℝ)
    (hx : ∀ j, 0 ≤ x j ∧ x j ≤ (if j ∈ A then (1 : ℝ) else 0))
    (hsum : ∑ j, x j = 1)
    (hin : ∀ j ∉ A, x j = 0) :
    EntryEq (fun _ => 1) (fun _ => 1) (fun _ => 0) (fun _ => 0)
      (fun (_ : Fin 2) (_ : Fin 1) => (0 : ℝ)) (fun _ : Fin 1 => (0 : ℝ)) 1 1 A 1 1 x := by
  refine ⟨⟨one_pos, by norm_num, ⟨hx, hsum, fun k => by simp⟩, 1, ?_, le_rfl,
    fun _ => rfl⟩, hin, ?_, ?_⟩
  · intro j
    constructor <;> intro h <;> linarith
  · intro j _ p' x' hcl
    obtain ⟨hp', hD, -, -⟩ := hcl
    have hp1 : p' = 1 := by
      rw [eq_div_iff (ne_of_gt hp')] at hD
      linarith
    unfold rent
    rw [hp1]
    simp
  · intro j _
    unfold rent
    simp

/-- **Identical-operator existence.** With identical costs, capacities and
costless entry, an active-set equilibrium exists by explicit witness.
General heterogeneous existence is not claimed. -/
theorem exists_entry_eq_identical :
    ∃ A : Finset (Fin 2), ∃ x : Fin 2 → ℝ,
      EntryEq (fun _ => 1) (fun _ => 1) (fun _ => 0) (fun _ => 0)
        (fun (_ : Fin 2) (_ : Fin 1) => (0 : ℝ)) (fun _ : Fin 1 => (0 : ℝ)) 1 1 A 1 1 x := by
  refine ⟨{0}, ![1, 0], identical_witness {0} ![1, 0] ?_ ?_ ?_⟩
  · intro j
    fin_cases j <;> simp
  · simp [Finset.sum_fin_eq_sum_range, Finset.sum_range_succ]
  · intro j hj
    fin_cases j <;> simp at hj ⊢

/-- **NEGATIVE: the active set is not pinned.** Identical operators with
costless entry allow two different active sets as equilibria at the same
price and aggregate quantity. Equilibrium pins price, aggregate quantity
and the rent band, not who is active — the entry form of Stage 1137
`split_free`, with Stage 1157's hysteresis band as a second, distinct
multiplicity under sunk costs. -/
theorem active_set_not_pinned :
    ∃ A A' : Finset (Fin 2), A ≠ A' ∧
      (∃ x : Fin 2 → ℝ,
        EntryEq (fun _ => 1) (fun _ => 1) (fun _ => 0) (fun _ => 0)
          (fun (_ : Fin 2) (_ : Fin 1) => (0 : ℝ)) (fun _ : Fin 1 => (0 : ℝ)) 1 1 A 1 1 x) ∧
      (∃ x : Fin 2 → ℝ,
        EntryEq (fun _ => 1) (fun _ => 1) (fun _ => 0) (fun _ => 0)
          (fun (_ : Fin 2) (_ : Fin 1) => (0 : ℝ)) (fun _ : Fin 1 => (0 : ℝ)) 1 1 A' 1 1 x) := by
  refine ⟨{0}, {1}, by decide, ⟨![1, 0], ?_⟩, ⟨![0, 1], ?_⟩⟩
  · apply identical_witness
    · intro j; fin_cases j <;> simp
    · simp [Finset.sum_fin_eq_sum_range, Finset.sum_range_succ]
    · intro j hj; fin_cases j <;> simp at hj ⊢
  · apply identical_witness
    · intro j; fin_cases j <;> simp
    · simp [Finset.sum_fin_eq_sum_range, Finset.sum_range_succ]
    · intro j hj; fin_cases j <;> simp at hj ⊢

end ComputeOperatorEntryExit

#print axioms ComputeOperatorEntryExit.entry_threshold
#print axioms ComputeOperatorEntryExit.exit_threshold
#print axioms ComputeOperatorEntryExit.hysteresis_band
#print axioms ComputeOperatorEntryExit.zero_profit_boundary
#print axioms ComputeOperatorEntryExit.costless_entry_recovers_1133
#print axioms ComputeOperatorEntryExit.entry_lowers_price
#print axioms ComputeOperatorEntryExit.entry_can_cause_exit
#print axioms ComputeOperatorEntryExit.exists_entry_eq_identical
#print axioms ComputeOperatorEntryExit.active_set_not_pinned
