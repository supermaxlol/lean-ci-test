/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import ComputeOperatorEntryExit
import OperatorCapacityInvestment
import LongRunComputeIndustryEquilibrium
import ComputeReplacementPolicy
import HardwareObsolescenceShocks
import Mathlib.Tactic

/-!
# Firm entry, exit and capacity (Stage 1349)

Milestone 7 (firms, production and markets), target 1349. Base per the
closure map: Stage 1157 entry/exit hysteresis, Stage 1161 capacity
investment, Stage 1163 long-run industry. Gap: entry/exit inside one
equilibrium tuple, with obsolescence. Stages 1157, 1161 and 1163 treat
entry/exit, capacity choice and the long-run industry separately: the
active set clears at one price, firms choose capacity against rivals at
another, and the long run pins aggregates with the split free. This
stage joins them on one tuple. `FirmCapacityEq` carries a single active
set, capacity vector, dispatch, price and additions vector that
simultaneously form a Stage 1157 `EntryEq` (clearing on the active
set, no profitable entry at the post-entry price, no profitable exit at
salvage) and satisfy the Stage 1163 long-run conditions (dispatch at
capacity, replacement-exact additions, zero economic profit after the
holding/replacement charge `u`, no inactive firm facing a price above
full unit cost), with capacity zero off the active set. Entry, exit and
capacity are then statements about the same equilibrium object, not
three objects that might not coincide. The canonical economic state of
Stage 1317, the production network of Stage 1347, endogenous
prices of Stage 1348 and firm joint optimality of Stage
1319 are integrated stages and are not imported; binding this tuple into
that state, with network requirements `a`, shared capacities `X` and
spending `M` derived there, is a named supplied interface, never a
conclusion here.

**Results.**
* `firm_capacity_eq_to_long_run`, `firm_capacity_eq_accounts`: the joined
  tuple is a Stage 1163 `LongRunEq` on the nose, so its accounts hold:
  price times total capacity is spending, spending is exactly operating
  cost plus holding/replacement charges, and additions aggregate to the
  outflow rate times total capacity.
* `active_price_and_salvage_cover`: an active firm with positive
  capacity faces price exactly `c j + u j`, and its amortised salvage
  `S j / T` is covered by the holding/replacement rent `u j * cap j`
  alone. No-exit in the joined equilibrium is a statement about
  reproduction rent, not operating rent.
* `inactive_firm_bounds`: an inactive firm holds no capacity and faces a
  price at most its full unit cost, while Stage 1157's post-entry rent
  bound `F j / T` still applies to it.
* `entry_profitable_and_financeable`, `entry_exit_thresholds_amortised`:
  entry is taken exactly when cumulative post-entry rent exceeds the
  sunk entry cost and entry is financeable in Stage 1140's sense (Stage
  1157 `entry_threshold` cited); at constant per-date rent the
  cumulative and amortised forms of both the entry and the exit
  threshold coincide (`exit_threshold` cited). Profitability and
  financeability remain separate conditions.
* `hysteresis_band_in_firm_eq_NEGATIVE` (NEGATIVE): when salvage is below
  entry cost the band `S j / T < r < F j / T` is nonempty, and a rent
  inside it triggers neither entry nor exit. Price and rent do not pin
  whether the firm is active; history does. The band width is
  `(F j - S j) / T`, and `band_collapses_at_equal_salvage` shows the
  width is exactly the sunk-cost wedge: at `S j = F j` it is zero.
* `zero_charge_active_forces_nonpos_salvage`: an active firm with no
  reproduction charge faces marginal-cost pricing and then salvage must
  be nonpositive (Stage 1157 `zero_profit_boundary` cited); positive
  salvage at `p = c j` is unstable to exit.
* `entry_lowers_price_and_exit_raises_price`,
  `entry_can_destroy_incumbent_viability_NEGATIVE` (NEGATIVE): entrant
  capacity strictly lowers the full-regime price and incumbent rent,
  exit strictly raises it back, and there are parameters where entry
  pushes an incumbent's rent below its amortised salvage threshold
  (Stage 1157 `entry_lowers_price`, `entry_can_cause_exit` cited).
  Free entry does not preserve incumbent viability; the entrant does
  not internalise the rent destruction.
* `nash_capacity_below_firm_eq`, `nash_total_leaves_entry_incentive`,
  `nash_gap_exact_in_firm_eq`: with at least two identical firms, Stage
  1161 symmetric Nash total capacity is strictly below the joined
  equilibrium's total by exactly `M / (n * (c₀ + u₀))`, and at the Nash
  total the Stage 1161 entry-deterrence condition fails: an inactive
  firm strictly gains from entering with positive capacity.
  Finite-firm capacity restraint is exactly what entry then undoes.
* `obsolescence_raises_replacement_and_widens_band`: required
  replacement splits by cause (Stage 1150 `required_decomposition`
  cited), an obsolescence step-up raises it by the step times the
  stock, funding wear alone leaves retirement plus obsolescence
  unfunded and capacity shrinks, and a fall in salvage strictly widens
  the hysteresis band.
* `obsolescence_scraps_capacity_NEGATIVE` (NEGATIVE): when the new
  technology's price falls below the old unit's running cost, running
  value is negative, scrap value is zero and the whole hardware cost is
  lost (Stage 1138 `scrapped` cited). Exit at salvage is not always
  available at a positive value.
* `fixed_entry_cost_uncovered_NEGATIVE` (NEGATIVE): with a positive
  sunk entry cost, exact zero economic profit in the joined
  equilibrium cannot also cover that cost; covering it needs the price
  band `p ≥ c j + u j + F j / cap j`, contradicting the active price.
  The frictionless long run is the zero-entry-cost case.
* `exists_firm_capacity_eq_symmetric`: identical firms, any supplied
  nonnegative capacity split totalling `M / (c₀ + u₀)`, shared inputs
  slack at the split and salvage covered firm by firm, form a joined
  equilibrium with every firm active at price `c₀ + u₀`. Existence is
  proved for the symmetric case, not merely witnessed.
* `split_not_pinned_NEGATIVE` (NEGATIVE): two different capacity splits
  on two identical firms are both joined equilibria at the same price
  and total. The joined equilibrium pins aggregates, not who holds
  capacity (compare Stage 1157 `active_set_not_pinned`, restated as
  `entry_active_set_not_pinned_NEGATIVE`).
* `firm_entry_exit_capacity_headline`: accounts, active price and
  salvage cover, inactive bounds and the hysteresis band at one tuple.
* `witness_1349`, `witness_1349_accounts`: explicit two-firm instance,
  one active and one inactive, with every hypothesis proved: price
  `2`, total capacity `1`, amortised salvage `1` below amortised entry
  cost `3`, additions exactly half of capacity, and the accounts hold
  on it with the stated numbers.

**Built on.** Stage 1157 (`EntryEq`, `entry_threshold`,
`exit_threshold`, `hysteresis_band`, `zero_profit_boundary`,
`entry_lowers_price`, `entry_can_cause_exit`, `active_set_not_pinned`),
Stage 1161 (`nash_markup_and_underinvestment`,
`entry_deterrence_boundary`), Stage 1163 (`LongRunEq`,
`long_run_characterisation`, `long_run_aggregate_unique`,
`nash_gap_exact`, `fixed_entry_cost_breaks_exact_zero_profit`), Stage
1150 (`required_decomposition`, `obsolescence_raises_required`,
`wear_only_reserve_shortfall`), Stage 1138 (`scrapped`), and through
them Stage 1155 clearing (`ClearsAt`), Stage 1140 financeability
(`CashSafe`, `bufferNeeded`) and the dispatch accounts
(`dispatchCost`). Originals are imported and cited, not re-derived.
Draft Stages 1317, 1319, 1347 and 1348 are referenced in prose only.

**Supplied:** the firm set and shared inputs, operating costs `c`,
holding/replacement charges `u`, entry costs `F`, salvage values `S`,
requirements `a`, shared capacities `X`, spending `M`, horizon `T`,
outflow rate `delta`, the capacity split and shared-input slack in the
symmetric existence theorem, salvage cover firm by firm there, and in
general the equilibrium tuple itself (heterogeneous existence is not
proved here; symmetric existence and the witness prove the joined
conditions are jointly satisfiable). Entry costs, the capacity
technology behind `u` and `delta`, and demand through `M` are supplied
parameters, not derived. **Derived:** the join, its accounts, the
active price and salvage-cover identities, inactive bounds, the
amortised thresholds, the band width and its collapse, the
entry/exit price effects, the Nash-versus-entry gap, the obsolescence
consequences, symmetric existence, split multiplicity and the witness.

**Status: PARTIAL.** The entry/exit/capacity join is proved for the
stated tuple and existence is proved in the symmetric case. Embedding
in the canonical economic state, heterogeneous existence, and dynamics
remain open. Integrated.

**Not claimed.** Existence of a joined equilibrium for arbitrary
heterogeneous costs, entry costs and salvage values; coalitional entry;
insolvent exit or resolution; discounted continuation value; stability
or convergence of entry/exit dynamics; welfare ranking; embedding in
the canonical state of Stage 1317; network clearing or endogenous
prices from draft Stages 1347 and 1348; any number about a real
economy.
-/

namespace FirmEntryExitAndCapacity

open scoped BigOperators
open Finset

variable {J : Type*}
variable {ι : Type*}
variable [Fintype J]
variable [Fintype ι]
variable [DecidableEq J]
variable {c : J → ℝ}
variable {u : J → ℝ}
variable {F : J → ℝ}
variable {S : J → ℝ}
variable {a : J → ι → ℝ}
variable {X : ι → ℝ}
variable {M : ℝ}
variable {T : ℕ}
variable {delta : ℝ}

/-- Joined firm entry, exit and capacity equilibrium: one active set,
capacity vector, dispatch, price and additions vector forming a Stage
1157 active-set equilibrium and satisfying the Stage 1163 long-run
conditions, with capacity held only by active firms. -/
structure FirmCapacityEq (c : J → ℝ) (u : J → ℝ) (F : J → ℝ)
    (S : J → ℝ) (a : J → ι → ℝ) (X : ι → ℝ) (M : ℝ) (T : ℕ)
    (delta : ℝ) where
  active : Finset J
  cap : J → ℝ
  x : J → ℝ
  p : ℝ
  D : ℝ
  additions : J → ℝ
  entry : ComputeOperatorEntryExit.EntryEq c cap F S a X M T active p D x
  inactive_cap_zero : ∀ j : J, j ∉ active → cap j = 0
  full : ∀ j : J, x j = cap j
  cap_nonneg : ∀ j : J, 0 ≤ cap j
  replacement_exact : ∀ j : J, additions j = delta * cap j
  zero_econ_profit : ∀ j : J, (p - (c j + u j)) * cap j = 0
  no_entry_long_run : ∀ j : J, cap j = 0 → p ≤ c j + u j

omit [Fintype ι] in
/-- Clearing in the joined tuple is unmasked: capacity is already zero
off the active set, so Stage 1155 clearing holds at `cap` itself. -/
theorem firm_capacity_eq_clears
    (E : FirmCapacityEq c u F S a X M T delta) :
    DynamicOperatorMarketClearing.ClearsAt c E.cap a X M E.p E.D E.x := by
  have hmask : (fun j : J => if j ∈ E.active then E.cap j else 0)
      = E.cap := by
    funext j
    by_cases hj : j ∈ E.active
    · simp [hj]
    · simp [hj, E.inactive_cap_zero j hj]
  have h := E.entry.clears
  rw [hmask] at h
  exact h

/-- The joined tuple is a Stage 1163 long-run equilibrium on the nose:
same capacity, dispatch, price and additions. -/
def firm_capacity_eq_to_long_run
    (E : FirmCapacityEq c u F S a X M T delta) :
    LongRunComputeIndustryEquilibrium.LongRunEq c u a X M delta where
  cap := E.cap
  x := E.x
  p := E.p
  D := E.D
  additions := E.additions
  clears := firm_capacity_eq_clears E
  full := E.full
  cap_nonneg := E.cap_nonneg
  replacement_exact := E.replacement_exact
  zero_econ_profit := E.zero_econ_profit
  no_entry := E.no_entry_long_run

omit [Fintype ι] in
/-- **Accounts of the joined equilibrium.** Price times total capacity
is spending, spending is exactly operating cost plus
holding/replacement charges, and additions aggregate to the outflow
rate times total capacity (Stage 1163 `long_run_characterisation`
cited). Every unit of spending is operating cost or reproduction
cost, at the same tuple where entry and exit are decided. -/
theorem firm_capacity_eq_accounts
    (E : FirmCapacityEq c u F S a X M T delta) :
    E.p * ∑ j : J, E.cap j = M ∧
    M = CostBasedComputeDispatch.dispatchCost c E.cap
      + ∑ j : J, u j * E.cap j ∧
    ∑ j : J, E.additions j = delta * ∑ j : J, E.cap j := by
  have h := LongRunComputeIndustryEquilibrium.long_run_characterisation
    (c := c) (u := u) (a := a) (X := X) (M := M) (δc := delta)
    (firm_capacity_eq_to_long_run E)
  exact ⟨h.1, h.2.1, h.2.2⟩

omit [Fintype ι] in
/-- **Active price and salvage cover.** An active firm with positive
capacity faces price exactly its full unit cost, and amortised salvage
is covered by holding/replacement rent alone: no-exit is funded by the
reproduction charge, not by operating rent. -/
theorem active_price_and_salvage_cover
    (E : FirmCapacityEq c u F S a X M T delta) {j : J}
    (hj : j ∈ E.active) (hcap : 0 < E.cap j) :
    E.p = c j + u j ∧ S j / T ≤ u j * E.cap j := by
  have hp : E.p = c j + u j := by
    have h := E.zero_econ_profit j
    rcases mul_eq_zero.mp h with h1 | h2
    · linarith
    · linarith
  refine ⟨hp, ?_⟩
  have hnoexit := E.entry.no_exit j hj
  have hrent : ComputeOperatorEntryExit.rent c E.p E.x j
      = u j * E.cap j := by
    unfold ComputeOperatorEntryExit.rent
    rw [E.full j, hp]
    ring
  rw [hrent] at hnoexit
  exact hnoexit

omit [Fintype ι] in
/-- **Inactive firm bounds.** An inactive firm holds no capacity, faces
a price at most its full unit cost, and its post-entry rent at any
post-entry clearing price is at most amortised entry cost (Stage 1157
`zero_profit_boundary` cited). -/
theorem inactive_firm_bounds
    (E : FirmCapacityEq c u F S a X M T delta) (hT : 0 < T) {j : J}
    (hj : j ∉ E.active) :
    E.cap j = 0 ∧ E.p ≤ c j + u j ∧
    ∀ p' : ℝ, ∀ x' : J → ℝ,
      DynamicOperatorMarketClearing.ClearsAt c
        (fun i : J => if i ∈ insert j E.active then E.cap i else 0)
        a X M p' E.D x' →
      ComputeOperatorEntryExit.rent c p' x' j ≤ F j / T := by
  have hcap : E.cap j = 0 := E.inactive_cap_zero j hj
  have hbound := ComputeOperatorEntryExit.zero_profit_boundary
    (c := c) (cap := E.cap) (F := F) (S := S) (a := a) (X := X)
    (M := M) (T := T) (A := E.active) (p := E.p) (D := E.D) (x := E.x)
    E.entry hT
  exact ⟨hcap, E.no_entry_long_run j hcap, hbound.2.1 j hj⟩

omit [Fintype J] [DecidableEq J] in
/-- **Entry needs profit and finance.** Entry is taken exactly when
cumulative post-entry rent exceeds the sunk entry cost and subscriptions
cover entry cost, the outside option and the buffer (Stage 1157
`entry_threshold`, Stage 1140 financeability, cited). -/
theorem entry_profitable_and_financeable {j : J} {r : ℕ → ℝ}
    {Sub : ℝ} {R : ℝ} {xs : List ℝ} :
    (F j < ComputeOperatorEntryExit.cumRent r T ∧
      FormationLedgerCore.CashSafe (Sub - (F j + R)) xs) ↔
    F j < ComputeOperatorEntryExit.cumRent r T ∧
      F j + R + FormationLedgerCore.bufferNeeded xs ≤ Sub :=
  ComputeOperatorEntryExit.entry_threshold
    (F := F) (T := T) (j := j) (r := r) (Sub := Sub) (R := R) (xs := xs)

/-- Cumulative rent at a constant per-date rent is the horizon times
that rent: the bridge between Stage 1157's cumulative thresholds and
its amortised per-date thresholds. -/
theorem cum_rent_const {r : ℝ} :
    ComputeOperatorEntryExit.cumRent (fun _ : ℕ => r) T = T * r := by
  unfold ComputeOperatorEntryExit.cumRent
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]

omit [Fintype J] [DecidableEq J] in
/-- **Amortised entry and exit thresholds coincide with the cumulative
ones.** At constant per-date rent `r`, entry is profitable and
financeable exactly in cumulative form (Stage 1157 `entry_threshold`
cited), exit is strictly preferred exactly when cumulative rent falls
below salvage (`exit_threshold` cited), and the per-date comparisons
`F j / T < r` and `r < S j / T` are the same comparisons unamortised.
The hysteresis band is therefore a statement about one rent against
two thresholds, in either units. -/
theorem entry_exit_thresholds_amortised {j : J} {r : ℝ}
    {Sub : ℝ} {R : ℝ} {xs : List ℝ} (hT : 0 < T) :
    ((F j < T * r ∧
        FormationLedgerCore.CashSafe (Sub - (F j + R)) xs) ↔
      (F j < T * r ∧
        F j + R + FormationLedgerCore.bufferNeeded xs ≤ Sub)) ∧
    ((T * r < S j) ↔ ¬ S j ≤ T * r) ∧
    ((F j / T < r) ↔ F j < T * r) ∧
    ((r < S j / T) ↔ T * r < S j) := by
  have hT' : (0 : ℝ) < T := by exact_mod_cast hT
  have hentry := ComputeOperatorEntryExit.entry_threshold
    (F := F) (T := T) (j := j) (r := fun _ : ℕ => r) (Sub := Sub)
    (R := R) (xs := xs)
  rw [cum_rent_const] at hentry
  have hexit := (ComputeOperatorEntryExit.exit_threshold
    (S := S) (T := T) (j := j) (r := fun _ : ℕ => r)).1
  rw [cum_rent_const] at hexit
  refine ⟨hentry, hexit, by rw [div_lt_iff₀ hT', mul_comm], ?_⟩
  rw [lt_div_iff₀ hT', mul_comm r (T : ℝ)]

omit [Fintype J] [DecidableEq J] in
/-- **NEGATIVE: rent does not pin activity.** When salvage is below
entry cost, some per-date rent lies strictly inside the hysteresis band
and triggers neither entry nor exit, and the band width is exactly
`(F j - S j) / T > 0` (Stage 1157 `hysteresis_band` cited). The same
rent is consistent with the firm active or inactive; the joined
equilibrium inherits this history dependence. -/
theorem hysteresis_band_in_firm_eq_NEGATIVE {j : J}
    (hSF : S j < F j) (hT : 0 < T) :
    (∃ r : ℝ, S j / T < r ∧ r < F j / T ∧ ¬ F j / T < r ∧
      ¬ r < S j / T) ∧
    F j / T - S j / T = (F j - S j) / T ∧ 0 < (F j - S j) / T := by
  have hband := ComputeOperatorEntryExit.hysteresis_band
    (F := F) (S := S) (T := T) (j := j) hSF hT
  have hT' : (0 : ℝ) < T := by exact_mod_cast hT
  refine ⟨hband, by rw [sub_div], ?_⟩
  exact div_pos (sub_pos.mpr hSF) hT'

omit [Fintype J] [DecidableEq J] in
/-- **The band is exactly the sunk-cost wedge.** At salvage equal to
entry cost the hysteresis band has width zero and the entry and exit
thresholds coincide; below that, width is strictly increasing in the
wedge `F j - S j`. History dependence is not a generic friction: it is
measured by sunkness alone. -/
theorem band_collapses_at_equal_salvage {j : J} {F' : ℝ} (hT : 0 < T)
    (hFF' : F j < F') :
    (F j - F j) / T = 0 ∧
    (F j - S j) / T < (F' - S j) / T := by
  have hT' : (0 : ℝ) < T := by exact_mod_cast hT
  refine ⟨by simp, ?_⟩
  apply div_lt_div_of_pos_right _ hT'
  linarith

omit [Fintype ι] in
/-- **No reproduction charge, no positive salvage.** An active firm
with positive capacity and zero holding/replacement charge faces
marginal-cost pricing `p = c j`, and then salvage must be nonpositive
(Stage 1157 `zero_profit_boundary` cited): slack clearing with
positive salvage is unstable to exit, so the charge `u` is what funds
staying in. -/
theorem zero_charge_active_forces_nonpos_salvage
    (E : FirmCapacityEq c u F S a X M T delta) (hT : 0 < T) {j : J}
    (hj : j ∈ E.active) (hcap : 0 < E.cap j) (hu : u j = 0) :
    E.p = c j ∧ S j ≤ 0 := by
  have hp : E.p = c j := by
    have h := (active_price_and_salvage_cover E hj hcap).1
    rw [hu, add_zero] at h
    exact h
  have hbound := ComputeOperatorEntryExit.zero_profit_boundary
    (c := c) (cap := E.cap) (F := F) (S := S) (a := a) (X := X)
    (M := M) (T := T) (A := E.active) (p := E.p) (D := E.D) (x := E.x)
    E.entry hT
  exact ⟨hp, hbound.2.2 j hj hp⟩

/-- **Entry lowers the price, exit raises it, incumbent rent moves with
it.** Adding entrant capacity `capj > 0` to active capacity `s > 0`
strictly lowers the full-regime price `M / s` (Stage 1157
`entry_lowers_price` cited) and strictly lowers an incumbent's rent at
positive dispatch; removing that capacity by exit strictly raises the
price back. The two margins are the same inequality read in opposite
directions. -/
theorem entry_lowers_price_and_exit_raises_price {s : ℝ} {capj : ℝ}
    {ci : ℝ} {capi : ℝ} (hM : 0 < M) (hs : 0 < s) (hcap : 0 < capj)
    (hcapi : 0 < capi) :
    M / (s + capj) < M / s ∧
    (M / (s + capj) - ci) * capi < (M / s - ci) * capi := by
  have hprice := ComputeOperatorEntryExit.entry_lowers_price
    (M := M) (s := s) (capj := capj) hM hs hcap
  refine ⟨hprice, ?_⟩
  exact mul_lt_mul_of_pos_right (sub_lt_sub_right hprice ci) hcapi

/-- **NEGATIVE: free entry can destroy incumbent viability.** There are
parameters in which an incumbent's rent covers its amortised salvage
threshold before entry and falls strictly below it after entry lowers
the price (Stage 1157 `entry_can_cause_exit` and `entry_lowers_price`
cited). Entry does not always restore or preserve viability: private
entry profitability does not internalise the rent destruction, and an
entry wave can trigger the exit it was meant to replace. -/
theorem entry_can_destroy_incumbent_viability_NEGATIVE :
    ∃ M' : ℝ, ∃ s : ℝ, ∃ capj : ℝ, ∃ ci : ℝ, ∃ capi : ℝ,
      ∃ thresh : ℝ,
      0 < M' ∧ 0 < s ∧ 0 < capj ∧
      M' / (s + capj) < M' / s ∧
      thresh ≤ (M' / s - ci) * capi ∧
      (M' / (s + capj) - ci) * capi < thresh := by
  obtain ⟨M', s, capj, ci, capi, thresh, hM, hs, hcap, hbefore,
    hafter⟩ := ComputeOperatorEntryExit.entry_can_cause_exit
  have hprice := ComputeOperatorEntryExit.entry_lowers_price
    (M := M') (s := s) (capj := capj) hM hs hcap
  exact ⟨M', s, capj, ci, capi, thresh, hM, hs, hcap, hprice, hbefore,
    hafter⟩

omit [Fintype ι] in
/-- **Nash capacity sits below the joined equilibrium.** With at least
two identical firms and some active capacity, the joined equilibrium
pins price and total capacity at full unit cost and `M / (c₀ + u₀)`
(Stage 1163 `long_run_aggregate_unique` cited), while Stage 1161
symmetric Nash total capacity is strictly below that total
(`nash_markup_and_underinvestment` cited). -/
theorem nash_capacity_below_firm_eq {c₀ : ℝ} {u₀ : ℝ}
    (E : FirmCapacityEq (fun _ : J => c₀) (fun _ : J => u₀) F S a X M T
      delta)
    (hM : 0 < M) (hw : 0 < c₀ + u₀) (hn : 2 ≤ Fintype.card J)
    (hact : ∃ j : J, E.cap j ≠ 0) :
    E.p = c₀ + u₀ ∧ ∑ j : J, E.cap j = M / (c₀ + u₀) ∧
    M * ((Fintype.card J : ℝ) - 1) / ((Fintype.card J : ℝ) * (c₀ + u₀))
      < ∑ j : J, E.cap j := by
  have hagg := LongRunComputeIndustryEquilibrium.long_run_aggregate_unique
    (a := a) (X := X) (M := M) (δc := delta) (c₀ := c₀) (u₀ := u₀)
    (firm_capacity_eq_to_long_run E) hact
  have hnash := OperatorCapacityInvestment.nash_markup_and_underinvestment
    (J := J) (M := M) (c := c₀) (u := u₀) hM hw hn
  have hagg' : E.p = c₀ + u₀ ∧ ∑ j : J, E.cap j = M / (c₀ + u₀) := hagg
  exact ⟨hagg'.1, hagg'.2, by rw [hagg'.2]; exact hnash.2.2.2⟩

omit [Fintype ι] in
/-- **The Nash gap is exactly one firm's share.** The joined
equilibrium total exceeds symmetric Nash total capacity by exactly
`M / (n * (c₀ + u₀))`, one `n`-th of the long-run total (Stage 1163
`nash_gap_exact` cited, at `n = Fintype.card J`). Entry, not a limit
argument, closes a gap of exactly this size. -/
theorem nash_gap_exact_in_firm_eq {c₀ : ℝ} {u₀ : ℝ}
    (E : FirmCapacityEq (fun _ : J => c₀) (fun _ : J => u₀) F S a X M T
      delta)
    (hM : 0 < M) (hw : 0 < c₀ + u₀) (hn : 2 ≤ Fintype.card J)
    (hact : ∃ j : J, E.cap j ≠ 0) :
    ∑ j : J, E.cap j
        - M * ((Fintype.card J : ℝ) - 1)
          / ((Fintype.card J : ℝ) * (c₀ + u₀))
      = M / ((Fintype.card J : ℝ) * (c₀ + u₀)) ∧
    0 < M / ((Fintype.card J : ℝ) * (c₀ + u₀)) := by
  have hnR : (0 : ℝ) < Fintype.card J := by
    have h2 : (2 : ℝ) ≤ Fintype.card J := by exact_mod_cast hn
    linarith
  have hgap := LongRunComputeIndustryEquilibrium.nash_gap_exact
    (M := M) (c₀ := c₀) (u₀ := u₀) (n := (Fintype.card J : ℝ))
    hM hw hnR
  have htotal : ∑ j : J, E.cap j = M / (c₀ + u₀) :=
    (nash_capacity_below_firm_eq E hM hw hn hact).2.1
  refine ⟨by rw [htotal]; exact hgap.1, ?_⟩
  exact div_pos hM (mul_pos hnR hw)

/-- **Nash restraint leaves an entry incentive.** At any capacity
vector totalling the Stage 1161 symmetric Nash total, an inactive firm
staying out is not a best response: the entry-deterrence condition
`M ≤ (c₀ + u₀) * ∑ K` fails (Stage 1161 `entry_deterrence_boundary`
cited). Entry is the margin that closes the Nash gap. -/
theorem nash_total_leaves_entry_incentive {c₀ : ℝ} {u₀ : ℝ}
    {K : J → ℝ} {j : J}
    (hM : 0 < M) (hw : 0 < c₀ + u₀) (hn : 2 ≤ Fintype.card J)
    (hK : ∀ i : J, 0 ≤ K i) (hj : K j = 0)
    (htotal : ∑ i : J, K i
      = M * ((Fintype.card J : ℝ) - 1)
        / ((Fintype.card J : ℝ) * (c₀ + u₀))) :
    ¬ ∀ y : ℝ, 0 ≤ y →
      OperatorCapacityInvestment.investPayoff M c₀ u₀
          (Function.update K j y) j
        ≤ OperatorCapacityInvestment.investPayoff M c₀ u₀ K j := by
  have hdet := OperatorCapacityInvestment.entry_deterrence_boundary
    (J := J) (M := M) (c := c₀) (u := u₀) (K := K) (j := j) hM hw hK hj
  intro hstay
  have hle : M ≤ (c₀ + u₀) * ∑ i : J, K i := hdet.mp hstay
  rw [htotal] at hle
  have hnR : (2 : ℝ) ≤ Fintype.card J := by exact_mod_cast hn
  have hnpos : (0 : ℝ) < Fintype.card J := by linarith
  have heq : (c₀ + u₀) * (M * ((Fintype.card J : ℝ) - 1)
        / ((Fintype.card J : ℝ) * (c₀ + u₀)))
      = M * ((Fintype.card J : ℝ) - 1) / Fintype.card J := by
    have hw' : c₀ + u₀ ≠ 0 := ne_of_gt hw
    have hn' : (Fintype.card J : ℝ) ≠ 0 := ne_of_gt hnpos
    field_simp
  rw [heq] at hle
  have hlt : M * ((Fintype.card J : ℝ) - 1) / Fintype.card J < M := by
    rw [div_lt_iff₀ hnpos]
    nlinarith [hM, hnR]
  linarith

omit [Fintype J] [DecidableEq J] in
/-- **Obsolescence raises replacement, shrinks wear-only capacity and
widens the band.** Required replacement splits by cause (Stage 1150
`required_decomposition` cited); a step-up in the obsolescence rate
raises it by the step times the stock (`obsolescence_raises_required`
cited); funding wear alone leaves retirement plus obsolescence
unfunded and the stock shrinks (`wear_only_reserve_shortfall` cited);
and a fall in salvage strictly widens the hysteresis band. Quantity
and value margins move together: more must be bought exactly when
exit recovers less. -/
theorem obsolescence_raises_replacement_and_widens_band
    {Kc : ℕ → ℝ} {I : ℕ → ℝ} {dw : ℕ → ℝ} {dr : ℕ → ℝ}
    {dObs : ℕ → ℝ} {step : ℝ} {t : ℕ} {j : J} {S' : ℝ}
    (hKc : ∀ s : ℕ, Kc (s + 1)
      = (1 - (dw s + dr s + dObs s)) * Kc s + I s)
    (hI : I t = dw t * Kc t)
    (hpos : 0 < (dr t + dObs t) * Kc t)
    (hstep : 0 < step) (hstock : 0 < Kc t)
    (hS' : S' < S j) (hT : 0 < T) :
    ComputeReplacementPolicy.required Kc dw dr dObs t
      = dw t * Kc t + dr t * Kc t + dObs t * Kc t ∧
    ComputeReplacementPolicy.required Kc dw dr (fun s : ℕ => dObs s + step) t
      = ComputeReplacementPolicy.required Kc dw dr dObs t + step * Kc t ∧
    ComputeReplacementPolicy.required Kc dw dr dObs t
      < ComputeReplacementPolicy.required Kc dw dr
          (fun s : ℕ => dObs s + step) t ∧
    Kc (t + 1) < Kc t ∧
    (F j - S j) / T < (F j - S') / T := by
  have hdecomp := ComputeReplacementPolicy.required_decomposition
    (Kc := Kc) (δw := dw) (δr := dr) (δo := dObs) t
  have hraise := ComputeReplacementPolicy.obsolescence_raises_required
    (Kc := Kc) (δw := dw) (δr := dr) (δo := dObs) step t
  have hwear := ComputeReplacementPolicy.wear_only_reserve_shortfall
    (Kc := Kc) (I := I) (δw := dw) (δr := dr) (δo := dObs)
    hKc t hI hpos
  have hT' : (0 : ℝ) < T := by exact_mod_cast hT
  refine ⟨hdecomp, hraise, ?_, hwear.2, ?_⟩
  · rw [hraise]
    have hpos' : 0 < step * Kc t := mul_pos hstep hstock
    linarith
  · apply div_lt_div_of_pos_right _ hT'
    linarith

/-- **NEGATIVE: obsolescence can scrap capacity outright.** When the
new technology's price falls below the old unit's running cost, running
value is negative, scrap value is zero and the whole hardware cost is
lost (Stage 1138 `scrapped` cited). Salvage-funded exit at a positive
value is not always available. -/
theorem obsolescence_scraps_capacity_NEGATIVE
    {q : ℝ} {runCost : ℝ} {dh : ℝ} {rho : ℝ} {cNew : ℝ}
    (hr : 0 < dh + rho) (hc : cNew < runCost) :
    cNew - runCost < 0 ∧
    HardwareObsolescenceShocks.V runCost dh rho cNew < 0 ∧
    max (HardwareObsolescenceShocks.V runCost dh rho cNew) 0 = 0 ∧
    q - max (HardwareObsolescenceShocks.V runCost dh rho cNew) 0 = q :=
  HardwareObsolescenceShocks.scrapped
    (q := q) (u := runCost) (δh := dh) (ρ := rho) (c' := cNew) hr hc

omit [Fintype ι] in
/-- **NEGATIVE: positive entry cost is uncovered at zero economic
profit.** In the joined equilibrium an active firm with positive
capacity and positive sunk entry cost cannot cover that cost from
economic profit, which is exactly zero; covering it would need price
at least `c j + u j + F j / cap j`, contradicting the active price
(Stage 1163 `fixed_entry_cost_breaks_exact_zero_profit` cited). -/
theorem fixed_entry_cost_uncovered_NEGATIVE
    (E : FirmCapacityEq c u F S a X M T delta) {j : J}
    (hj : j ∈ E.active) (hcap : 0 < E.cap j) (hF : 0 < F j) :
    ¬ F j ≤ (E.p - (c j + u j)) * E.cap j ∧
    ((F j ≤ (E.p - (c j + u j)) * E.cap j) ↔
      c j + u j + F j / E.cap j ≤ E.p) ∧
    E.p < c j + u j + F j / E.cap j := by
  have hfixed :=
    LongRunComputeIndustryEquilibrium.fixed_entry_cost_breaks_exact_zero_profit
      (p := E.p) (c₀ := c j) (u₀ := u j) (F := F j) (capj := E.cap j)
      hF hcap
  have hp : E.p = c j + u j :=
    (active_price_and_salvage_cover E hj hcap).1
  have hband : 0 < F j / E.cap j := div_pos hF hcap
  refine ⟨fun hle => hfixed.1 ⟨E.zero_econ_profit j, hle⟩, hfixed.2, ?_⟩
  linarith

omit [Fintype ι] in
/-- **Symmetric existence, any split.** Identical firms with full unit
cost `c₀ + u₀ > 0` and spending `M > 0`: any supplied nonnegative
capacity split totalling `M / (c₀ + u₀)`, with shared inputs slack at
the split and amortised salvage covered by reproduction rent firm by
firm, is a joined equilibrium with every firm active, dispatch at
capacity, price `c₀ + u₀` and replacement-exact additions. The split,
the slack and the salvage cover are supplied; that they jointly form
an entry/exit/capacity equilibrium is derived. Heterogeneous existence
is not claimed. Restated with `0 ≤ u₀`: without it the price
`c₀ + u₀` lies below marginal cost `c₀` and no merit-order clearing
at that price with positive dispatch exists, so the statement as
first drafted was false. -/
theorem exists_firm_capacity_eq_symmetric {c₀ : ℝ} {u₀ : ℝ}
    {cap : J → ℝ}
    (_hM : 0 < M) (hw : 0 < c₀ + u₀) (hu₀ : 0 ≤ u₀)
    (hcap : ∀ j : J, 0 ≤ cap j)
    (hsum : ∑ j : J, cap j = M / (c₀ + u₀))
    (hX : ∀ k : ι, ∑ j : J, a j k * cap j ≤ X k)
    (hnoexit : ∀ j : J, S j / T ≤ u₀ * cap j) :
    ∃ E : FirmCapacityEq (fun _ : J => c₀) (fun _ : J => u₀) F S a X M T
        delta,
      E.cap = cap ∧ E.p = c₀ + u₀ ∧ (∀ j : J, j ∈ E.active) ∧
      ∑ j : J, E.cap j = M / (c₀ + u₀) := by
  refine ⟨⟨Finset.univ, cap, cap, c₀ + u₀, M / (c₀ + u₀),
    fun j : J => delta * cap j, ?_, ?_, ?_, hcap, ?_, ?_, ?_⟩,
    rfl, rfl, fun j : J => Finset.mem_univ j, hsum⟩
  · refine ⟨⟨hw, rfl, ⟨?_, hsum, hX⟩, c₀, ?_, by linarith, ?_⟩,
      ?_, ?_, ?_⟩
    · intro j
      refine ⟨hcap j, ?_⟩
      simp [Finset.mem_univ]
    · intro j
      exact ⟨fun h => absurd h (lt_irrefl c₀),
        fun h => absurd h (lt_irrefl c₀)⟩
    · intro h
      obtain ⟨j, hj⟩ := h
      simp only [Finset.mem_univ, ite_true] at hj
      exact absurd hj (lt_irrefl (cap j))
    · intro j hj
      exact absurd (Finset.mem_univ j) hj
    · intro j hj
      exact absurd (Finset.mem_univ j) hj
    · intro j _
      unfold ComputeOperatorEntryExit.rent
      change S j / T ≤ (c₀ + u₀ - c₀) * cap j
      rw [show c₀ + u₀ - c₀ = u₀ by ring]
      exact hnoexit j
  · intro j hj
    exact absurd (Finset.mem_univ j) hj
  · intro j
    rfl
  · intro j
    rfl
  · intro j
    show (c₀ + u₀ - (c₀ + u₀)) * cap j = 0
    ring
  · intro j _
    show c₀ + u₀ ≤ c₀ + u₀
    exact le_rfl

/-- **NEGATIVE: the joined equilibrium does not pin the split.** Two
identical firms, costless entry and salvage, spending `2` at full unit
cost `1 + 1`: capacity split `![1, 0]` and split `![0, 1]` are both
joined equilibria (by `exists_firm_capacity_eq_symmetric`) at the same
price and total capacity, with different capacity vectors. Aggregates
are pinned; who holds capacity is not. -/
theorem split_not_pinned_NEGATIVE :
    ∃ E₁ : FirmCapacityEq (fun _ : Fin 2 => (1 : ℝ))
        (fun _ : Fin 2 => (1 : ℝ)) (fun _ : Fin 2 => (0 : ℝ))
        (fun _ : Fin 2 => (0 : ℝ))
        (fun (_ : Fin 2) (_ : Fin 1) => (0 : ℝ))
        (fun _ : Fin 1 => (0 : ℝ)) 2 1 (1 / 2),
      ∃ E₂ : FirmCapacityEq (fun _ : Fin 2 => (1 : ℝ))
          (fun _ : Fin 2 => (1 : ℝ)) (fun _ : Fin 2 => (0 : ℝ))
          (fun _ : Fin 2 => (0 : ℝ))
          (fun (_ : Fin 2) (_ : Fin 1) => (0 : ℝ))
          (fun _ : Fin 1 => (0 : ℝ)) 2 1 (1 / 2),
        E₁.cap ≠ E₂.cap ∧ E₁.p = E₂.p ∧
        ∑ j : Fin 2, E₁.cap j = ∑ j : Fin 2, E₂.cap j ∧
        ∑ j : Fin 2, E₁.cap j = 1 := by
  have hsum₁ : ∑ j : Fin 2, ![1, 0] j = 2 / (1 + 1 : ℝ) := by
    have h : ∑ j : Fin 2, ![1, 0] j = 1 := by
      simp [Finset.sum_fin_eq_sum_range, Finset.sum_range_succ]
    norm_num [h]
  have hsum₂ : ∑ j : Fin 2, ![0, 1] j = 2 / (1 + 1 : ℝ) := by
    have h : ∑ j : Fin 2, ![0, 1] j = 1 := by
      simp [Finset.sum_fin_eq_sum_range, Finset.sum_range_succ]
    norm_num [h]
  obtain ⟨E₁, hcap₁, hp₁, -, htot₁⟩ :=
    exists_firm_capacity_eq_symmetric
      (J := Fin 2) (ι := Fin 1)
      (F := fun _ : Fin 2 => (0 : ℝ)) (S := fun _ : Fin 2 => (0 : ℝ))
      (a := fun (_ : Fin 2) (_ : Fin 1) => (0 : ℝ))
      (X := fun _ : Fin 1 => (0 : ℝ)) (M := 2) (T := 1)
      (delta := 1 / 2) (c₀ := 1) (u₀ := 1) (cap := ![1, 0])
      (by norm_num) (by norm_num) (by norm_num)
      (fun j : Fin 2 => by fin_cases j <;> simp)
      hsum₁
      (fun k : Fin 1 => by
        simp)
      (fun j : Fin 2 => by fin_cases j <;> simp)
  obtain ⟨E₂, hcap₂, hp₂, -, htot₂⟩ :=
    exists_firm_capacity_eq_symmetric
      (J := Fin 2) (ι := Fin 1)
      (F := fun _ : Fin 2 => (0 : ℝ)) (S := fun _ : Fin 2 => (0 : ℝ))
      (a := fun (_ : Fin 2) (_ : Fin 1) => (0 : ℝ))
      (X := fun _ : Fin 1 => (0 : ℝ)) (M := 2) (T := 1)
      (delta := 1 / 2) (c₀ := 1) (u₀ := 1) (cap := ![0, 1])
      (by norm_num) (by norm_num) (by norm_num)
      (fun j : Fin 2 => by fin_cases j <;> simp)
      hsum₂
      (fun k : Fin 1 => by
        simp)
      (fun j : Fin 2 => by fin_cases j <;> simp)
  refine ⟨E₁, E₂, ?_, by rw [hp₁, hp₂], by rw [htot₁, htot₂], ?_⟩
  · rw [hcap₁, hcap₂]
    intro h
    have h0 := congrFun h 0
    simp at h0
  · rw [htot₁]
    norm_num

/-- **NEGATIVE: the active set itself is not pinned at costless
entry.** Identical operators with costless entry allow two different
active sets as Stage 1157 equilibria at the same price and aggregate
quantity (Stage 1157 `active_set_not_pinned` cited). With sunk costs
the hysteresis band is a second, distinct multiplicity; without them
multiplicity remains, in who is active rather than in the rent. -/
theorem entry_active_set_not_pinned_NEGATIVE :
    ∃ A : Finset (Fin 2), ∃ A' : Finset (Fin 2), A ≠ A' ∧
      (∃ x : Fin 2 → ℝ,
        ComputeOperatorEntryExit.EntryEq (fun _ : Fin 2 => (1 : ℝ))
          (fun _ : Fin 2 => (1 : ℝ)) (fun _ : Fin 2 => (0 : ℝ))
          (fun _ : Fin 2 => (0 : ℝ))
          (fun (_ : Fin 2) (_ : Fin 1) => (0 : ℝ))
          (fun _ : Fin 1 => (0 : ℝ)) 1 1 A 1 1 x) ∧
      (∃ x : Fin 2 → ℝ,
        ComputeOperatorEntryExit.EntryEq (fun _ : Fin 2 => (1 : ℝ))
          (fun _ : Fin 2 => (1 : ℝ)) (fun _ : Fin 2 => (0 : ℝ))
          (fun _ : Fin 2 => (0 : ℝ))
          (fun (_ : Fin 2) (_ : Fin 1) => (0 : ℝ))
          (fun _ : Fin 1 => (0 : ℝ)) 1 1 A' 1 1 x) :=
  ComputeOperatorEntryExit.active_set_not_pinned

omit [Fintype ι] in
/-- **Headline: entry, exit and capacity at one tuple.** In a joined
equilibrium with an active firm `j` holding positive capacity and an
inactive firm `k` whose salvage is below its entry cost: the accounts
hold, `j` faces full unit cost with salvage covered by reproduction
rent alone, `k` holds no capacity and faces a price at most full unit
cost with post-entry rent bounded by amortised entry cost, and `k`'s
hysteresis band is nonempty of width exactly `(F k - S k) / T`. One
tuple, all margins. -/
theorem firm_entry_exit_capacity_headline
    (E : FirmCapacityEq c u F S a X M T delta) (hT : 0 < T)
    {j : J} {k : J}
    (hj : j ∈ E.active) (hcap : 0 < E.cap j)
    (hk : k ∉ E.active) (hSF : S k < F k) :
    (E.p * ∑ i : J, E.cap i = M ∧
      M = CostBasedComputeDispatch.dispatchCost c E.cap
        + ∑ i : J, u i * E.cap i ∧
      ∑ i : J, E.additions i = delta * ∑ i : J, E.cap i) ∧
    (E.p = c j + u j ∧ S j / T ≤ u j * E.cap j) ∧
    (E.cap k = 0 ∧ E.p ≤ c k + u k ∧
      ∀ p' : ℝ, ∀ x' : J → ℝ,
        DynamicOperatorMarketClearing.ClearsAt c
          (fun i : J => if i ∈ insert k E.active then E.cap i else 0)
          a X M p' E.D x' →
        ComputeOperatorEntryExit.rent c p' x' k ≤ F k / T) ∧
    (∃ r : ℝ, S k / T < r ∧ r < F k / T ∧ ¬ F k / T < r ∧
      ¬ r < S k / T) ∧
    F k / T - S k / T = (F k - S k) / T ∧ 0 < (F k - S k) / T := by
  have hband := hysteresis_band_in_firm_eq_NEGATIVE
    (F := F) (S := S) (T := T) (j := k) hSF hT
  exact ⟨firm_capacity_eq_accounts E,
    active_price_and_salvage_cover E hj hcap,
    inactive_firm_bounds E hT hk, hband.1, hband.2.1, hband.2.2⟩

/-- **Non-vacuity witness.** Two identical firms, one active with unit
capacity and one inactive with none: price `2` at full unit cost
`1 + 1`, spending `2`, dispatch `1` at capacity, additions half of
capacity, amortised salvage `1` below amortised entry cost `3`. Every
hypothesis of the joined equilibrium is proved, and the active firm's
salvage is exactly covered by replacement rent. -/
theorem witness_1349 :
    ∃ E : FirmCapacityEq (fun _ : Fin 2 => (1 : ℝ))
        (fun _ : Fin 2 => (1 : ℝ)) (fun _ : Fin 2 => (3 : ℝ))
        (fun _ : Fin 2 => (1 : ℝ))
        (fun (_ : Fin 2) (_ : Fin 1) => (0 : ℝ))
        (fun _ : Fin 1 => (0 : ℝ)) 2 1 (1 / 2),
      E.p = 2 ∧ ∑ j : Fin 2, E.cap j = 1 ∧
      (0 : Fin 2) ∈ E.active ∧ (1 : Fin 2) ∉ E.active ∧
      (1 : ℝ) / 1 < 3 / 1 ∧
      (1 : ℝ) ≤ 1 * E.cap 0 := by
  refine ⟨⟨{0}, ![1, 0], ![1, 0], 2, 1, ![1 / 2, 0], ?_, ?_, ?_, ?_,
    ?_, ?_, ?_⟩, rfl, ?_, by simp, by simp, by norm_num, by simp⟩
  · refine ⟨⟨by norm_num, by norm_num, ⟨?_, ?_, ?_⟩, 1, ?_, by norm_num,
      ?_⟩, ?_, ?_, ?_⟩
    · intro j
      fin_cases j <;> simp
    · simp [Finset.sum_fin_eq_sum_range, Finset.sum_range_succ]
    · intro k
      simp
    · intro j
      fin_cases j <;> simp
    · intro h
      obtain ⟨j, hj⟩ := h
      fin_cases j <;> simp at hj
    · intro j hj
      fin_cases j
      · simp at hj
      · simp
    · intro j hj p' x' hcl
      have hj1 : j = 1 := by
        fin_cases j
        · simp at hj
        · rfl
      subst hj1
      obtain ⟨-, -, hfeas, -⟩ := hcl
      have hx1 : x' 1 = 0 := by
        have hb := hfeas.1 1
        simp at hb
        linarith [hb.1, hb.2]
      unfold ComputeOperatorEntryExit.rent
      rw [hx1]
      norm_num
    · intro j hj
      have hj0 : j = 0 := by
        fin_cases j
        · rfl
        · simp at hj
      subst hj0
      simp [ComputeOperatorEntryExit.rent]
      norm_num
  · intro j hj
    fin_cases j
    · simp at hj
    · simp
  · intro j
    fin_cases j <;> simp
  · intro j
    fin_cases j <;> simp
  · intro j
    fin_cases j <;> simp
  · intro j
    fin_cases j <;> simp
    norm_num
  · intro j _
    norm_num
  · simp [Finset.sum_fin_eq_sum_range, Finset.sum_range_succ]

/-- **The accounts hold on the witness with the stated numbers.**
Price times total capacity is the spending `2`, and total additions
are exactly half of total capacity: the headline accounts are not
vacuous on the explicit instance. -/
theorem witness_1349_accounts :
    ∃ E : FirmCapacityEq (fun _ : Fin 2 => (1 : ℝ))
        (fun _ : Fin 2 => (1 : ℝ)) (fun _ : Fin 2 => (3 : ℝ))
        (fun _ : Fin 2 => (1 : ℝ))
        (fun (_ : Fin 2) (_ : Fin 1) => (0 : ℝ))
        (fun _ : Fin 1 => (0 : ℝ)) 2 1 (1 / 2),
      E.p * ∑ j : Fin 2, E.cap j = 2 ∧
      ∑ j : Fin 2, E.additions j = 1 / 2 ∧
      (0 : Fin 2) ∈ E.active ∧ (1 : Fin 2) ∉ E.active := by
  obtain ⟨E, hp, htot, h0, h1, -, -⟩ := witness_1349
  have hacc := firm_capacity_eq_accounts E
  refine ⟨E, hacc.1, ?_, h0, h1⟩
  rw [hacc.2.2, htot]
  norm_num


/-- **Headline witness.** The headline theorem applied to the
two firm witness equilibrium. Firm zero is active. Firm one
is inactive. Salvage is below entry cost. -/
theorem firm_entry_exit_capacity_headline_witness :
    ∃ E : FirmCapacityEq (fun _ : Fin 2 => (1 : ℝ))
        (fun _ : Fin 2 => (1 : ℝ)) (fun _ : Fin 2 => (3 : ℝ))
        (fun _ : Fin 2 => (1 : ℝ))
        (fun (_ : Fin 2) (_ : Fin 1) => (0 : ℝ))
        (fun _ : Fin 1 => (0 : ℝ)) 2 1 (1 / 2),
      E.p * ∑ j : Fin 2, E.cap j = 2 ∧ E.p = 2 ∧
        ∃ r : ℝ, (1 : ℝ) < r ∧ r < 3 := by
  obtain ⟨E, -, -, h0, h1, -, hcap1⟩ := witness_1349
  have hcap : 0 < E.cap 0 := by linarith
  have h := firm_entry_exit_capacity_headline E one_pos h0 hcap
    h1 (show (1 : ℝ) < 3 by norm_num)
  obtain ⟨r, hr1, hr2, -, -⟩ := h.2.2.2.1
  exact ⟨E, h.1.1, by linarith [h.2.1.1], r, by simpa using hr1,
    by simpa using hr2⟩

#print axioms FirmEntryExitAndCapacity.firm_entry_exit_capacity_headline_witness

end FirmEntryExitAndCapacity

#print axioms FirmEntryExitAndCapacity.FirmCapacityEq
#print axioms FirmEntryExitAndCapacity.firm_capacity_eq_clears
#print axioms FirmEntryExitAndCapacity.firm_capacity_eq_to_long_run
#print axioms FirmEntryExitAndCapacity.firm_capacity_eq_accounts
#print axioms FirmEntryExitAndCapacity.active_price_and_salvage_cover
#print axioms FirmEntryExitAndCapacity.inactive_firm_bounds
#print axioms FirmEntryExitAndCapacity.entry_profitable_and_financeable
#print axioms FirmEntryExitAndCapacity.cum_rent_const
#print axioms FirmEntryExitAndCapacity.entry_exit_thresholds_amortised
#print axioms FirmEntryExitAndCapacity.hysteresis_band_in_firm_eq_NEGATIVE
#print axioms FirmEntryExitAndCapacity.band_collapses_at_equal_salvage
#print axioms FirmEntryExitAndCapacity.zero_charge_active_forces_nonpos_salvage
#print axioms FirmEntryExitAndCapacity.entry_lowers_price_and_exit_raises_price
#print axioms FirmEntryExitAndCapacity.entry_can_destroy_incumbent_viability_NEGATIVE
#print axioms FirmEntryExitAndCapacity.nash_capacity_below_firm_eq
#print axioms FirmEntryExitAndCapacity.nash_total_leaves_entry_incentive
#print axioms FirmEntryExitAndCapacity.nash_gap_exact_in_firm_eq
#print axioms FirmEntryExitAndCapacity.obsolescence_raises_replacement_and_widens_band
#print axioms FirmEntryExitAndCapacity.obsolescence_scraps_capacity_NEGATIVE
#print axioms FirmEntryExitAndCapacity.fixed_entry_cost_uncovered_NEGATIVE
#print axioms FirmEntryExitAndCapacity.exists_firm_capacity_eq_symmetric
#print axioms FirmEntryExitAndCapacity.split_not_pinned_NEGATIVE
#print axioms FirmEntryExitAndCapacity.entry_active_set_not_pinned_NEGATIVE
#print axioms FirmEntryExitAndCapacity.firm_entry_exit_capacity_headline
#print axioms FirmEntryExitAndCapacity.witness_1349
#print axioms FirmEntryExitAndCapacity.witness_1349_accounts
