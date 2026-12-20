/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import ComputeCapitalTransition
import ComputeClaims
import HardwareObsolescenceShocks
import ComputeOwnershipDistribution

/-!
# The compute asset register (Stage 1148)

Stage 1147 gave an aggregate compute capital stock,
`Kc (t + 1) = (1 - δc t) Kc t + I_t`, with the outflow split into wear,
retirement and obsolescence rates. It did not say where the hardware
physically is: which operator holds it, how much is serviceable versus
installed-but-degraded, how much sits idle, what was retired or resold,
or whether the financial claims of Stage 1126 are claims on hardware
that exists. This stage is that accounting bridge: an operator-level
physical register reconciled, date by date, with Stage 1147's aggregate
transition and with Stage 1126's claims. Ownership shares are supplied
inputs; the generic share-transition map is not re-proved.

Installed is a physical count; serviceable is in efficiency units (a
degraded unit counts for less than one), which is what `Kc` measures.
Retirement and resale therefore remove whole units from `installed`
(`retiredUnits`, `resoldUnits`) but only their remaining efficiency
from `serviceable` (`retired`, `resold`), with efficiency removed at
most the units removed. Idle (`serviceable - dispatched`) and degraded
(`installed - serviceable`) are derived, not fields.

**Supplied:** the operator set and initial register; per-date flows
(additions allocation, retirement, resale, wear); owner shares; prices
and rates. **Derived:** the aggregate transition and its decomposition
equivalence; the register-equals-`Kc` path; installed and serviceable
horizon accounting; idle and degraded stocks and bounds; additions
funded from derived spending; claims summing to the book value of
serviceable hardware; the replacement reserve split by outflow cause;
resale proceeds and loss conservation; scrapped-unit overstatement;
the double-count impossibility.

* `aggregate_transition`: the register aggregates to a capital
  transition with decomposed outflow — closing serviceable stock is
  opening stock less wear, retirement and resale, plus additions.
* `reconciles_iff_decomposition` (headline): given the register matches
  `Kc` today and additions aggregate to derived investment, it
  reconciles with Stage 1147 tomorrow if and only if the aggregate
  outflow `δc t * Kc t` is exactly wear plus retirement plus resale.
  Depreciation, retirement and obsolescence-driven resale are distinct
  components of one outflow, and the register forces the distinction.
* `register_matches`, `register_matches_1147`: by induction the
  register tracks `Kc` at every date when additions and the
  decomposition hold at every date; the second statement binds the
  abstract sequences to Stage 1147's `Kc`, `inv` and `δc`.
* `register_horizon_accounting`, `installed_accounting`: over any
  horizon, closing serviceable stock plus cumulative wear, retirement
  and resale equals opening stock plus cumulative additions; and the
  physical count separates units that left the site from efficiency
  that wore out on site.
* `idle_degraded_bounds`: idle and degraded stocks are non-negative
  and dispatched never exceeds installed. This records idle off the
  optimum; Stage 1125's `hardware_optimal` says owners leave none idle
  at the chosen optimum, and pricing idle is Stage 1151.
* `additions_funded`: additions allocated by supplied operator shares
  aggregate to derived investment, and at hardware price `q` they cost
  exactly the hardware share `lam * M_t` of derived spending
  (Stage 1147 `spending_split`). The allocation itself is supplied;
  dispatch determines it only at Stage 1154.
* `claims_reconcile`: owner claims sum to the book value `q * Kreg t`
  of serviceable hardware that exists (Stage 1126 `claims_conserve`),
  and the replacement reserve in Stage 1126's cash flow splits by
  outflow cause: wear, retirement and resale each carry their part.
* `resale_proceeds_and_loss`: resold units leave the serviceable stock
  in the same date their proceeds arrive, so proceeds plus remaining
  book value conserve; the seller's loss is borne by owners in
  proportion to shares (Stage 1144 `losses_by_share`, scaled), and the
  used buyer earns exactly `ρ` (Stage 1138 `used_buyer_earns`).
* `scrapped_units_must_retire`: when running cost exceeds the new
  price, Stage 1138's running value is negative with scrap value zero,
  so scrapped units carried as serviceable contribute book claims
  against zero running value; reconciliation requires them in
  `retired`, the whole book value lost and borne by share.
* `no_double_count` (NEGATIVE): if retirement plus resale is positive
  and wear alone is booked as the whole outflow, the register cannot
  reconcile with Stage 1147, and the gap is exactly retirement plus
  resale — a unit cannot be both sold or scrapped and still counted in
  next date's capital. Claims booked on installed hardware overstate
  assets by `q` times degraded stock; claims booked on dispatched
  hardware understate by `q` times idle stock.

**Built on.** Stage 1147 (`Kc`, `inv`, `δc`, `spending_split`,
`stock_flow`, `outflow_decomposition`), Stage 1126 (`cashFlow`,
`cash_flow`, `claims_conserve`), Stage 1138 (`V`, `used_buyer_earns`,
`negative_running_value_at_zero_scrap`, `loss_shared`), Stage 1144 (`losses_by_share`). Stage 1125
is the optimum benchmark for idle; no result from it is re-proved.

**Status: PARTIAL.** The accounting and reconciliation are proved for
the stated register, but flows and shares are supplied, prices are
given, and no operator choice, dispatch or market clearing is derived.

**Not claimed.** Why operators retire or resell (Stages 1150, 1157);
dispatch and idle determination (Stages 1151, 1154); share dynamics;
price formation. Any number about a real economy.
-/

namespace ComputeAssetRegister

open scoped BigOperators
open Finset

variable {J H : Type*} [Fintype J] [Fintype H]

/-- The operator-level physical register. Stocks and flows are in
hardware units; `serviceable`, `dispatched`, `retired`, `resold` and
`wear` are in efficiency units, `installed`, `retiredUnits` and
`resoldUnits` in physical units. New additions are installed at full
efficiency, so one field serves both counts. -/
structure Register (J : Type*) where
  installed    : J → ℕ → ℝ
  serviceable  : J → ℕ → ℝ
  dispatched   : J → ℕ → ℝ
  additions    : J → ℕ → ℝ
  retired      : J → ℕ → ℝ
  resold       : J → ℕ → ℝ
  wear         : J → ℕ → ℝ
  retiredUnits : J → ℕ → ℝ
  resoldUnits  : J → ℕ → ℝ

namespace Register

/-- Serviceable capacity not dispatched at date `t`. -/
def idle (r : Register J) (j : J) (t : ℕ) : ℝ :=
  r.serviceable j t - r.dispatched j t

/-- Installed units that no longer count as serviceable efficiency. -/
def degraded (r : Register J) (j : J) (t : ℕ) : ℝ :=
  r.installed j t - r.serviceable j t

/-- Aggregate serviceable stock: the register's measure of `Kc`. -/
def Kreg (r : Register J) (t : ℕ) : ℝ := ∑ j, r.serviceable j t

/-- Register validity: non-negativity, stock bounds, efficiency removed
at most units removed, and the two dated stock identities. -/
def Valid (r : Register J) : Prop :=
  (∀ j t, 0 ≤ r.installed j t ∧ 0 ≤ r.serviceable j t ∧
    0 ≤ r.dispatched j t ∧ 0 ≤ r.additions j t ∧
    0 ≤ r.retired j t ∧ 0 ≤ r.resold j t ∧ 0 ≤ r.wear j t ∧
    0 ≤ r.retiredUnits j t ∧ 0 ≤ r.resoldUnits j t) ∧
  (∀ j t, r.dispatched j t ≤ r.serviceable j t ∧
    r.serviceable j t ≤ r.installed j t) ∧
  (∀ j t, r.retired j t ≤ r.retiredUnits j t ∧
    r.resold j t ≤ r.resoldUnits j t) ∧
  (∀ j t, r.serviceable j (t + 1) =
    r.serviceable j t - r.wear j t - r.retired j t - r.resold j t
      + r.additions j t) ∧
  (∀ j t, r.installed j (t + 1) =
    r.installed j t + r.additions j t - r.retiredUnits j t
      - r.resoldUnits j t)

end Register

variable {r : Register J} {Kc I δc : ℕ → ℝ}

/-- **The register aggregates to a decomposed capital transition.** -/
theorem aggregate_transition (hr : r.Valid) (t : ℕ) :
    r.Kreg (t + 1) = r.Kreg t - (∑ j, r.wear j t)
      - (∑ j, r.retired j t) - (∑ j, r.resold j t)
      + (∑ j, r.additions j t) := by
  have key : (∑ j, r.serviceable j (t + 1)) =
      ∑ j, (r.serviceable j t - r.wear j t - r.retired j t
        - r.resold j t + r.additions j t) :=
    Finset.sum_congr rfl fun j _ => hr.2.2.2.1 j t
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib,
    Finset.sum_sub_distrib, Finset.sum_sub_distrib] at key
  unfold Register.Kreg
  linarith [key]

/-- **Reconciliation is exactly the outflow decomposition.** The
register reconciles with the aggregate transition if and only if total
outflow is wear plus retirement plus resale. -/
theorem reconciles_iff_decomposition (hr : r.Valid) (t : ℕ)
    (hK : r.Kreg t = Kc t) (hI : ∑ j, r.additions j t = I t) :
    r.Kreg (t + 1) = (1 - δc t) * Kc t + I t ↔
      δc t * Kc t = (∑ j, r.wear j t) + (∑ j, r.retired j t)
        + (∑ j, r.resold j t) := by
  have hexp : (1 - δc t) * Kc t = Kc t - δc t * Kc t := by ring
  rw [aggregate_transition hr t, hK, hI, hexp]
  constructor <;> intro h <;> linarith

/-- **The register tracks the aggregate stock at every date** when
additions and the decomposition hold at every date. -/
theorem register_matches (hr : r.Valid)
    (h0 : r.Kreg 0 = Kc 0)
    (hI : ∀ t, ∑ j, r.additions j t = I t)
    (hdec : ∀ t, δc t * Kc t = (∑ j, r.wear j t)
      + (∑ j, r.retired j t) + (∑ j, r.resold j t))
    (hKc : ∀ t, Kc (t + 1) = (1 - δc t) * Kc t + I t) :
    ∀ t, r.Kreg t = Kc t := by
  intro t
  induction t with
  | zero => exact h0
  | succ n ih =>
    rw [(reconciles_iff_decomposition hr n ih (hI n)).mpr (hdec n),
      hKc n]

/-- **The register tracks Stage 1147's `Kc`** when additions aggregate
to derived investment and the three outflow channels of Stage 1147 are
exactly the register's wear, retirement and resale. -/
theorem register_matches_1147 {ι : Type*} [Fintype ι] {A α β K0 : ℝ}
    (hr : r.Valid) (θ lam q Kc0 : ℝ) (δw δr δo : ℕ → ℝ)
    (h : JointHouseholdSaving.Households ι K0)
    (h0 : r.Kreg 0 = Kc0)
    (hI : ∀ t, ∑ j, r.additions j t =
      ComputeCapitalTransition.inv A α β K0 θ lam q h t)
    (hdec : ∀ t, (δw t + δr t + δo t) *
        ComputeCapitalTransition.Kc A α β K0 θ lam q Kc0 δw δr δo h t =
      (∑ j, r.wear j t) + (∑ j, r.retired j t)
        + (∑ j, r.resold j t)) :
    ∀ t, r.Kreg t =
      ComputeCapitalTransition.Kc A α β K0 θ lam q Kc0 δw δr δo h t := by
  apply register_matches hr (Kc :=
    ComputeCapitalTransition.Kc A α β K0 θ lam q Kc0 δw δr δo h)
    (I := ComputeCapitalTransition.inv A α β K0 θ lam q h)
    (δc := ComputeCapitalTransition.δc δw δr δo) _ hI _ _
  · exact h0
  · exact hdec
  · intro t
    have hs := ComputeCapitalTransition.stock_flow (A := A) (α := α) (β := β)
      (K0 := K0) θ lam q Kc0 δw δr δo h t
    have hd := ComputeCapitalTransition.outflow_decomposition (A := A) (α := α)
      (β := β) (K0 := K0) θ lam q Kc0 δw δr δo h t
    have hexp : (1 - ComputeCapitalTransition.δc δw δr δo t) *
        ComputeCapitalTransition.Kc A α β K0 θ lam q Kc0 δw δr δo h t =
        ComputeCapitalTransition.Kc A α β K0 θ lam q Kc0 δw δr δo h t -
          ComputeCapitalTransition.δc δw δr δo t *
            ComputeCapitalTransition.Kc A α β K0 θ lam q Kc0 δw δr δo h t := by
      ring
    rw [hexp]
    linarith [hs, hd]

/-- **Serviceable horizon accounting.** Closing stock plus cumulative
wear, retirement and resale equals opening stock plus cumulative
additions. -/
theorem register_horizon_accounting (hr : r.Valid) (t : ℕ) :
    r.Kreg t + (∑ s ∈ Finset.range t, ∑ j, r.wear j s)
        + (∑ s ∈ Finset.range t, ∑ j, r.retired j s)
        + (∑ s ∈ Finset.range t, ∑ j, r.resold j s) =
      r.Kreg 0 + ∑ s ∈ Finset.range t, ∑ j, r.additions j s := by
  induction t with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_succ]
    have hstep := aggregate_transition hr n
    linarith [ih, hstep]

/-- **Installed horizon accounting.** Closing physical count plus
cumulative retired and resold units equals opening count plus
cumulative additions: units that left the site, separated from
efficiency that wore out on site. -/
theorem installed_accounting (hr : r.Valid) (t : ℕ) :
    (∑ j, r.installed j t)
        + (∑ s ∈ Finset.range t, ∑ j, r.retiredUnits j s)
        + (∑ s ∈ Finset.range t, ∑ j, r.resoldUnits j s) =
      (∑ j, r.installed j 0)
        + ∑ s ∈ Finset.range t, ∑ j, r.additions j s := by
  induction t with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ]
    have key : (∑ j, r.installed j (n + 1)) =
        ∑ j, (r.installed j n + r.additions j n - r.retiredUnits j n
          - r.resoldUnits j n) :=
      Finset.sum_congr rfl fun j _ => hr.2.2.2.2 j n
    rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib,
      Finset.sum_add_distrib] at key
    linarith [ih, key]

omit [Fintype J] in
/-- **Idle and degraded stocks are non-negative**, and dispatched
capacity never exceeds the installed count. -/
theorem idle_degraded_bounds (hr : r.Valid) (j : J) (t : ℕ) :
    0 ≤ r.idle j t ∧ 0 ≤ r.degraded j t ∧
      r.dispatched j t ≤ r.installed j t := by
  have hb := hr.2.1 j t
  unfold Register.idle Register.degraded
  refine ⟨by linarith [hb.1], by linarith [hb.2], by linarith [hb.1, hb.2]⟩

/-- **Additions are funded from derived spending.** Allocated by
supplied operator shares, additions aggregate to Stage 1147's derived
investment and cost exactly the hardware share of derived spending. -/
theorem additions_funded {ι : Type*} [Fintype ι] {A α β K0 : ℝ}
    (σ : J → ℝ) (hσ : ∑ j, σ j = 1) {q : ℝ} (hq : q ≠ 0)
    (θ lam : ℝ) (h : JointHouseholdSaving.Households ι K0) (t : ℕ)
    (hadd : ∀ j, r.additions j t =
      σ j * ComputeCapitalTransition.inv A α β K0 θ lam q h t) :
    (∑ j, r.additions j t) =
        ComputeCapitalTransition.inv A α β K0 θ lam q h t ∧
      q * (∑ j, r.additions j t) =
        lam * ComputationalOwnershipEquilibrium.M A α β K0 θ h t := by
  have hsum : (∑ j, r.additions j t) =
      ComputeCapitalTransition.inv A α β K0 θ lam q h t := by
    have hcong : (∑ j, r.additions j t) =
        ∑ j, σ j * ComputeCapitalTransition.inv A α β K0 θ lam q h t :=
      Finset.sum_congr rfl fun j _ => hadd j
    rw [hcong]
    exact ComputeClaims.claims_conserve σ hσ
        (ComputeCapitalTransition.inv A α β K0 θ lam q h t)
  refine ⟨hsum, ?_⟩
  have hs := ComputeCapitalTransition.spending_split (A := A) (α := α) (β := β)
      (K0 := K0) hq θ lam h t
  unfold ComputeCapitalTransition.resourceCost at hs
  rw [hsum]
  linarith [hs]

/-- **Claims reconcile with serviceable hardware.** Owner claims sum to
the book value of the serviceable stock, and the replacement reserve
in Stage 1126's cash flow splits by outflow cause. -/
theorem claims_reconcile (α : H → ℝ) (hα : ∑ i, α i = 1)
    (p q c : ℝ) (t : ℕ)
    (hdec : δc t * Kc t = (∑ j, r.wear j t) + (∑ j, r.retired j t)
      + (∑ j, r.resold j t)) :
    (∑ i, α i * (q * r.Kreg t)) = q * r.Kreg t ∧
      ComputeClaims.cashFlow p q (δc t) c (Kc t) =
        p * Kc t - q * ((∑ j, r.wear j t) + (∑ j, r.retired j t)
          + (∑ j, r.resold j t)) - c := by
  refine ⟨ComputeClaims.claims_conserve α hα (q * r.Kreg t), ?_⟩
  have hexp : (p - q * δc t) * Kc t = p * Kc t - q * (δc t * Kc t) := by
    ring
  rw [ComputeClaims.cash_flow, hexp, hdec]

/-- **Resale proceeds and loss conserve.** Resold units leave the
serviceable stock in the date their proceeds arrive; the seller's loss
is borne by owners in proportion to shares, and the used buyer earns
exactly `ρ`. -/
theorem resale_proceeds_and_loss (hr : r.Valid) (α : H → ℝ)
    (hα : ∀ i, 0 ≤ α i) (hαsum : ∑ i, α i = 1)
    {q u δh ρ c' : ℝ} (hρ : 0 < δh + ρ)
    (hc : c' ≤ u + q * (δh + ρ)) (t : ℕ) :
    (∑ j, r.resold j t) * HardwareObsolescenceShocks.V u δh ρ c'
        + q * r.Kreg (t + 1) =
      q * (r.Kreg t - (∑ j, r.wear j t) - (∑ j, r.retired j t)
        + (∑ j, r.additions j t))
        - (∑ j, r.resold j t)
          * (q - HardwareObsolescenceShocks.V u δh ρ c') ∧
    (∑ i, α i * ((∑ j, r.resold j t)
        * (q - HardwareObsolescenceShocks.V u δh ρ c'))) =
      (∑ j, r.resold j t)
        * (q - HardwareObsolescenceShocks.V u δh ρ c') ∧
    (∑ i, α i * (q - HardwareObsolescenceShocks.V u δh ρ c')) =
      q - HardwareObsolescenceShocks.V u δh ρ c' ∧
    c' - u - δh * HardwareObsolescenceShocks.V u δh ρ c' =
      ρ * HardwareObsolescenceShocks.V u δh ρ c' := by
  refine ⟨?_, ComputeClaims.claims_conserve α hαsum
      ((∑ j, r.resold j t) * (q - HardwareObsolescenceShocks.V u δh ρ c')),
    (ComputeOwnershipDistribution.losses_by_share α hα hαsum hρ hc).1,
    HardwareObsolescenceShocks.used_buyer_earns hρ c'⟩
  rw [aggregate_transition hr t]
  ring

/-- **Scrapped units must retire.** When running cost exceeds the new
price, running value is negative with scrap value zero, so book claims
on such units overstate the register by their whole book value, borne
by owners in proportion to shares. -/
theorem scrapped_units_must_retire (α : H → ℝ) (hαsum : ∑ i, α i = 1)
    {q u δh ρ c' S : ℝ} (hρ : 0 < δh + ρ) (hc : c' < u) :
    max (HardwareObsolescenceShocks.V u δh ρ c') 0 = 0 ∧
      (∑ i, α i * (q * S)) = q * S ∧
      q * S - S * max (HardwareObsolescenceShocks.V u δh ρ c') 0 =
        q * S := by
  have hs := HardwareObsolescenceShocks.negative_running_value_at_zero_scrap (q := q) (u := u) (δh := δh)
      (ρ := ρ) (c' := c') hρ hc
  refine ⟨hs.2.2.1, ComputeClaims.claims_conserve α hαsum (q * S), ?_⟩
  rw [hs.2.2.1]
  ring

/-- **NEGATIVE: no double counting.** Wear booked as the whole outflow
while retirement or resale is positive cannot reconcile, and the gap
is exactly retirement plus resale. Claims on installed hardware
overstate by `q` times degraded stock; claims on dispatched hardware
understate by `q` times idle stock. -/
theorem no_double_count (hr : r.Valid) (q : ℝ) (t : ℕ)
    (hK : r.Kreg t = Kc t) (hI : ∑ j, r.additions j t = I t)
    (hpos : 0 < (∑ j, r.retired j t) + (∑ j, r.resold j t))
    (hwear : (∑ j, r.wear j t) = δc t * Kc t) :
    r.Kreg (t + 1) ≠ (1 - δc t) * Kc t + I t ∧
      ((1 - δc t) * Kc t + I t) - r.Kreg (t + 1) =
        (∑ j, r.retired j t) + (∑ j, r.resold j t) ∧
      q * (∑ j, r.installed j t) - q * r.Kreg t =
        q * (∑ j, r.degraded j t) ∧
      q * r.Kreg t - q * (∑ j, r.dispatched j t) =
        q * (∑ j, r.idle j t) := by
  have hagg := aggregate_transition hr t
  have hexp : (1 - δc t) * Kc t = Kc t - δc t * Kc t := by ring
  have hgap : ((1 - δc t) * Kc t + I t) - r.Kreg (t + 1) =
      (∑ j, r.retired j t) + (∑ j, r.resold j t) := by
    rw [hexp]
    linarith [hagg, hK, hI, hwear]
  have hdeg : (∑ j, r.degraded j t) =
      (∑ j, r.installed j t) - ∑ j, r.serviceable j t := by
    unfold Register.degraded
    exact Finset.sum_sub_distrib (fun j => r.installed j t)
      (fun j => r.serviceable j t)
  have hidle : (∑ j, r.idle j t) =
      (∑ j, r.serviceable j t) - ∑ j, r.dispatched j t := by
    unfold Register.idle
    exact Finset.sum_sub_distrib (fun j => r.serviceable j t)
      (fun j => r.dispatched j t)
  refine ⟨fun hcon => by linarith [hgap, hpos, hcon], hgap, ?_, ?_⟩
  · rw [hdeg]
    unfold Register.Kreg
    ring
  · rw [hidle]
    unfold Register.Kreg
    ring

end ComputeAssetRegister

#print axioms ComputeAssetRegister.aggregate_transition
#print axioms ComputeAssetRegister.reconciles_iff_decomposition
#print axioms ComputeAssetRegister.register_matches
#print axioms ComputeAssetRegister.register_matches_1147
#print axioms ComputeAssetRegister.register_horizon_accounting
#print axioms ComputeAssetRegister.installed_accounting
#print axioms ComputeAssetRegister.idle_degraded_bounds
#print axioms ComputeAssetRegister.additions_funded
#print axioms ComputeAssetRegister.claims_reconcile
#print axioms ComputeAssetRegister.resale_proceeds_and_loss
#print axioms ComputeAssetRegister.scrapped_units_must_retire
#print axioms ComputeAssetRegister.no_double_count
