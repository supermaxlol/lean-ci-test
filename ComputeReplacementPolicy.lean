/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import ComputeCapitalTransition
import CapacityReplacement

/-!
# Compute replacement policy (Stage 1150)

Stage 1147 derived investment `I_t = λ M_t / q` and proved the compute
capital stock is maintained at a date exactly when investment replaces
total outflow. This stage turns that one-date condition into a dated
policy under partial, time-varying depreciation: what replacement is
*required* at each date, how the stock moves when investment falls
short of or exceeds the requirement, and what a cash reserve can and
cannot do about a persistent shortfall.

Required replacement at date `t` is the outflow that date,
`(δw t + δr t + δo t) * Kc t`, split by cause into wear, retirement
and obsolescence. The shortfall is required less bought. The stock
then moves by exactly minus the shortfall each date, so over any
horizon the closing stock is the opening stock less cumulative
shortfall. A target capacity `B` is held at every date exactly when
investment meets the time-varying requirement `(δw t + δr t + δo t) * B`
at every date; a reserve rule fixed at the wear component alone does
not meet it once retirement or obsolescence is positive.

Two exhaustion results are the economic point. A persistent unit
shortfall of at least `s > 0` drives capacity below any floor in
finite time, with investment positive throughout; this is distinct
from Stage 1147's zero-demand geometric decay. A persistent cash
shortfall against the spend required to preserve a target exhausts
every finite reserve in finite time: a reserve delays the date, it
does not change the sign. Stage 1141 proved the fixed-cycle case and
Stage 1139 the constant-upkeep case; here rates and shortfalls are
dated and depreciation is partial, with full depreciation appearing
only as the boundary where the whole stock must be rebought.

**Supplied:** the outflow-rate paths, the initial stock and target,
the hardware price, the net cash inflow path and initial reserve
(Stage 1149 owns the receipts inside net inflow), and at
instantiation Stage 1147's `λ, θ`. **Derived:** the required
replacement path and its cause decomposition, the
preservation/shrinkage/growth trichotomy, cumulative shortfall
accounting, the target-preservation condition, wear-only
insufficiency, both finite-time exhaustion results, the dated
reserve identity, and the funded-preservation inequality.

* `required_decomposition`: required replacement splits into worn,
  retired and obsoleted units; under Stage 1148's register
  decomposition these are aggregate wear, retirement and resale.
* `step_eq_neg_shortfall`, `trichotomy`: the stock moves by exactly
  minus the shortfall; preserved, shrinking or growing exactly as
  investment meets, misses or exceeds the requirement.
* `shortfall_accounting`: closing stock is opening stock less
  cumulative shortfall over any horizon.
* `target_preserved_iff`: target `B` held every date iff investment
  meets the time-varying requirement at `B` every date; the constant
  case is Stage 1073 `replacement_holds`.
* `wear_only_reserve_shortfall`: funding wear alone leaves retirement
  plus obsolescence unfunded and the stock shrinks; the quantity-side
  companion to Stage 1138 `reserve_not_insurance`, which is about
  value. An obsolescence step-up raises required replacement by the
  step times the stock that date.
* `persistent_shortfall_exhausts_capacity` (NEGATIVE): a shortfall
  floored above zero drives capacity below any floor in finite time.
* `reserve_identity`: dated reserve accounting under the Stage 1149
  budget interface, and its preserving-policy form.
* `reserve_cannot_fund_persistent_shortfall` (NEGATIVE): required
  spend persistently above net inflow exhausts every finite reserve.
* `funded_preservation_inequality`: funded preservation over a
  horizon bounds cumulative required spend by initial reserve plus
  cumulative inflow; the finite-horizon form of Stage 1139's
  constant-upkeep conditions.
* `partial_depreciation_requirement`: required replacement is the
  outflow fraction of the stock, the whole stock only at full
  depreciation.
* `policy_1147`: Stage 1147's derived investment preserves the stock
  exactly when it meets the requirement; preservation is a
  restriction on `λ, θ`, not a choice the economy has yet made.

**Built on.** Stages 1147, 1148 (register interface), 1149 (budget
interface), 1073, 1138, 1139, 1141.

**Status: PARTIAL.** The policy accounting, trichotomy and both
exhaustion results are proved for the stated dated model, but rates,
price and inflow are supplied, investment is not chosen by operators,
and no market clearing determines the price or the inflow.

**Not claimed.** Operator investment choice (Stage 1163), optimal
replacement timing or vintage choice, stochastic rates, price
formation, a dated viability kernel (Stages 1156, 1204), any number
about a real economy.
-/

namespace ComputeReplacementPolicy

open scoped BigOperators
open Finset

variable {Kc I δw δr δo F g : ℕ → ℝ} {q B : ℝ}

/-- Required replacement at date `t`: units that must be bought to hold
the stock where it is, namely total outflow that date. -/
def required (Kc δw δr δo : ℕ → ℝ) (t : ℕ) : ℝ :=
  (δw t + δr t + δo t) * Kc t

/-- Replacement shortfall at date `t`: required less bought. Positive
means the stock shrinks that date. -/
def shortfall (Kc I δw δr δo : ℕ → ℝ) (t : ℕ) : ℝ :=
  required Kc δw δr δo t - I t

/-- **Required replacement splits by cause.** Worn, retired and
obsoleted units are funded separately or not at all; under Stage
1148's register decomposition the three terms are aggregate wear,
retirement and resale. -/
theorem required_decomposition (t : ℕ) :
    required Kc δw δr δo t
      = δw t * Kc t + δr t * Kc t + δo t * Kc t := by
  unfold required; ring

/-- **The stock moves by exactly minus the shortfall.** -/
theorem step_eq_neg_shortfall
    (hKc : ∀ t, Kc (t + 1)
      = (1 - (δw t + δr t + δo t)) * Kc t + I t) (t : ℕ) :
    Kc (t + 1) - Kc t = - shortfall Kc I δw δr δo t := by
  unfold shortfall required
  have h := hKc t
  linarith

/-- **Preservation, shrinkage and growth are comparisons against the
requirement.** The equality case is Stage 1147 `replacement_iff` at
instantiation; the strict comparisons are what the policy uses. -/
theorem trichotomy
    (hKc : ∀ t, Kc (t + 1)
      = (1 - (δw t + δr t + δo t)) * Kc t + I t) (t : ℕ) :
    (Kc (t + 1) = Kc t ↔ I t = required Kc δw δr δo t) ∧
    (Kc (t + 1) < Kc t ↔ 0 < shortfall Kc I δw δr δo t) ∧
    (Kc t < Kc (t + 1) ↔ shortfall Kc I δw δr δo t < 0) := by
  have h := step_eq_neg_shortfall hKc t
  unfold shortfall at h ⊢
  constructor
  · constructor <;> intro h' <;> linarith
  constructor <;> constructor <;> intro h' <;> linarith

/-- **Cumulative shortfall accounting.** Closing stock is opening
stock less cumulative shortfall over any horizon, with the shortfall
varying by date under partial depreciation. -/
theorem shortfall_accounting
    (hKc : ∀ t, Kc (t + 1)
      = (1 - (δw t + δr t + δo t)) * Kc t + I t) (T : ℕ) :
    Kc T = Kc 0 - ∑ t ∈ Finset.range T, shortfall Kc I δw δr δo t := by
  induction T with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ]
    have h := step_eq_neg_shortfall hKc n
    linarith

/-- **A target is held exactly by meeting the time-varying
requirement at the target.** The requirement path
`(δw t + δr t + δo t) * B` moves with the rates; a reserve rule fixed
at one component meets it only where the total rate equals that
component. -/
theorem target_preserved_iff
    (hKc : ∀ t, Kc (t + 1)
      = (1 - (δw t + δr t + δo t)) * Kc t + I t) :
    (∀ t, Kc t = B) ↔
      Kc 0 = B ∧ ∀ t, I t = (δw t + δr t + δo t) * B := by
  constructor
  · intro h
    refine ⟨h 0, fun t => ?_⟩
    have hstep := (trichotomy hKc t).1.mp (by rw [h (t + 1), h t])
    unfold required at hstep
    rw [h t] at hstep
    exact hstep
  · rintro ⟨h0, hI⟩ t
    induction t with
    | zero => exact h0
    | succ n ih =>
      have hstep := (trichotomy hKc n).1.mpr (by
        unfold required
        rw [ih]
        exact hI n)
      rw [hstep, ih]

/-- **The constant-rate case is Stage 1073.** Constant total outflow
`δ` and constant investment `δ * B` hold capacity at `B`; the dated
requirement above is the generalisation. -/
theorem constant_rate_target (δ B : ℝ) (t : ℕ) :
    CapacityReplacement.K δ (δ * B) B t = B :=
  CapacityReplacement.replacement_holds δ B t

/-- **Funding wear alone does not preserve capacity.** When retirement
or obsolescence removes units, a wear-only reserve leaves exactly
that outflow unfunded and the stock shrinks. The quantity-side
companion to Stage 1138 `reserve_not_insurance`: that result is
about value, this one about units. -/
theorem wear_only_reserve_shortfall
    (hKc : ∀ t, Kc (t + 1)
      = (1 - (δw t + δr t + δo t)) * Kc t + I t) (t : ℕ)
    (hI : I t = δw t * Kc t)
    (hpos : 0 < (δr t + δo t) * Kc t) :
    shortfall Kc I δw δr δo t = (δr t + δo t) * Kc t ∧
      Kc (t + 1) < Kc t := by
  have hshort : shortfall Kc I δw δr δo t = (δr t + δo t) * Kc t := by
    unfold shortfall required
    rw [hI]; ring
  refine ⟨hshort, (trichotomy hKc t).2.1.mpr ?_⟩
  rw [hshort]; exact hpos

/-- **An obsolescence step-up raises the requirement that date.** At
fixed stock, raising the obsolescence rate by `Δ` raises required
replacement by `Δ * Kc t` units: the dated form of Stage 1138's
shock, in units rather than value. -/
theorem obsolescence_raises_required (Δ : ℝ) (t : ℕ) :
    required Kc δw δr (fun s => δo s + Δ) t
      = required Kc δw δr δo t + Δ * Kc t := by
  unfold required; ring

/-- **NEGATIVE: a persistent shortfall exhausts capacity.** Investment
positive but persistently below requirement by a floor `s > 0`
drives the stock below any floor in finite time, at least linearly
in the shortfall floor. Distinct from Stage 1147 `no_demand_decays`,
where investment is zero and decay is geometric; and since the stock
is nonnegative on the Stage 1147 path, such a policy cannot run
forever. -/
theorem persistent_shortfall_exhausts_capacity
    (hKc : ∀ t, Kc (t + 1)
      = (1 - (δw t + δr t + δo t)) * Kc t + I t)
    {s : ℝ} (hs : 0 < s)
    (hshort : ∀ t, s ≤ shortfall Kc I δw δr δo t) (L : ℝ) :
    ∃ T : ℕ, Kc T ≤ L := by
  obtain ⟨T, hT⟩ := exists_nat_gt ((Kc 0 - L) / s)
  refine ⟨T, ?_⟩
  rw [shortfall_accounting hKc T]
  have hsum : (T : ℝ) * s
      ≤ ∑ t ∈ Finset.range T, shortfall Kc I δw δr δo t := by
    calc (T : ℝ) * s = ∑ _t ∈ Finset.range T, s := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      _ ≤ ∑ t ∈ Finset.range T, shortfall Kc I δw δr δo t :=
          Finset.sum_le_sum fun t _ => hshort t
  have hTs : Kc 0 - L < (T : ℝ) * s := by
    have := (div_lt_iff₀ hs).mp hT
    linarith
  linarith

/-- **Dated reserve accounting.** Under the Stage 1149 budget
interface — reserve carried forward plus net inflow less hardware
spend — the reserve at any horizon is the initial reserve plus
cumulative inflow less cumulative spend. If the policy preserves
target `B` throughout, spend is the required spend at `B` each date. -/
theorem reserve_identity
    (hF : ∀ t, F (t + 1) = F t + g t - q * I t) (T : ℕ) :
    F T = F 0 + ∑ t ∈ Finset.range T, g t
      - q * ∑ t ∈ Finset.range T, I t := by
  induction T with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ, hF n, ih]
    ring

/-- **The preserving-policy form of the reserve identity.** -/
theorem reserve_identity_preserving
    (hF : ∀ t, F (t + 1) = F t + g t - q * I t)
    (hpreserve : ∀ t, I t = (δw t + δr t + δo t) * B) (T : ℕ) :
    F T = F 0 + ∑ t ∈ Finset.range T,
      (g t - q * (δw t + δr t + δo t) * B) := by
  induction T with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, hF n, ih, hpreserve n]
    ring

/-- **NEGATIVE: no finite reserve funds a persistent cash shortfall.**
If preserving the target requires spend exceeding net inflow by a
floor `s > 0` every date, every finite initial reserve is exhausted
in finite time; no funded preserving policy exists over an unbounded
horizon. Stage 1141 `underfunded_cycle` is the fixed-cycle case and
Stage 1139 `obsolete_unsustainable` the constant-upkeep case. A
reserve delays the date; it does not change the sign. -/
theorem reserve_cannot_fund_persistent_shortfall
    (hF : ∀ t, F (t + 1) = F t + g t - q * I t)
    (hpreserve : ∀ t, I t = (δw t + δr t + δo t) * B)
    {s : ℝ} (hs : 0 < s)
    (hgap : ∀ t, s ≤ q * (δw t + δr t + δo t) * B - g t) :
    ∃ T : ℕ, F T < 0 := by
  obtain ⟨T, hT⟩ := exists_nat_gt (F 0 / s)
  refine ⟨T, ?_⟩
  rw [reserve_identity_preserving hF hpreserve T]
  have hsum : ∑ t ∈ Finset.range T,
        (g t - q * (δw t + δr t + δo t) * B) ≤ -((T : ℝ) * s) := by
    calc ∑ t ∈ Finset.range T, (g t - q * (δw t + δr t + δo t) * B)
        ≤ ∑ _t ∈ Finset.range T, (-s) :=
          Finset.sum_le_sum fun t _ => by linarith [hgap t]
      _ = -((T : ℝ) * s) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
  have hTs : F 0 < (T : ℝ) * s := by
    have := (div_lt_iff₀ hs).mp hT
    linarith
  linarith

/-- **Funded preservation bounds cumulative required spend.** If the
reserve never goes negative while the target is preserved over a
horizon, cumulative required spend is at most the initial reserve
plus cumulative inflow: the finite-horizon, dated form of Stage
1139's constant-upkeep conditions. No dated kernel claim is made. -/
theorem funded_preservation_inequality
    (hF : ∀ t, F (t + 1) = F t + g t - q * I t)
    (hpreserve : ∀ t, I t = (δw t + δr t + δo t) * B)
    (T : ℕ) (hfunded : 0 ≤ F T) :
    ∑ t ∈ Finset.range T, q * (δw t + δr t + δo t) * B
      ≤ F 0 + ∑ t ∈ Finset.range T, g t := by
  have h := reserve_identity_preserving hF hpreserve T
  have hsplit : ∑ t ∈ Finset.range T,
        (g t - q * (δw t + δr t + δo t) * B)
      = ∑ t ∈ Finset.range T, g t
        - ∑ t ∈ Finset.range T, q * (δw t + δr t + δo t) * B :=
    Finset.sum_sub_distrib _ _
  linarith

/-- **Partial depreciation is the interior.** Required replacement is
the outflow fraction of the stock, at most the whole stock when the
total rate is at most one, and the whole stock only at full
depreciation or zero stock — the boundary where Stage 1141's lump
replacement applies. -/
theorem partial_depreciation_requirement (t : ℕ)
    (hδ : δw t + δr t + δo t ≤ 1) (hKc : 0 ≤ Kc t) :
    required Kc δw δr δo t ≤ Kc t ∧
      (required Kc δw δr δo t = Kc t ↔
        δw t + δr t + δo t = 1 ∨ Kc t = 0) := by
  unfold required
  constructor
  · nlinarith [mul_nonneg (sub_nonneg.mpr hδ) hKc]
  · constructor
    · intro h
      by_cases hK : Kc t = 0
      · exact Or.inr hK
      · left
        have : (δw t + δr t + δo t - 1) * Kc t = 0 := by linarith
        rcases mul_eq_zero.mp this with h' | h'
        · linarith
        · exact absurd h' hK
    · rintro (h | h) <;> rw [h] <;> ring

/-- **Stage 1147's derived investment against the requirement.** The
stock is preserved at date `t` exactly when derived investment
`λ θ (1 - αβ) Y_t / q` meets required replacement. Preservation is
therefore a restriction on the supplied `λ, θ`, not a choice the
economy has yet made; operator investment choice is Stage 1163. -/
theorem policy_1147 {ι : Type*} [Fintype ι] {A α β K0 : ℝ}
    (hA : 0 < A) (hα : 0 < α) (hβ : 0 < β) (hK0 : 0 < K0)
    (θ lam q Kc0 : ℝ) (δw δr δo : ℕ → ℝ)
    (h : JointHouseholdSaving.Households ι K0) (t : ℕ) :
    ComputeCapitalTransition.Kc A α β K0 θ lam q Kc0 δw δr δo h (t + 1)
        = ComputeCapitalTransition.Kc A α β K0 θ lam q Kc0 δw δr δo h t ↔
      lam * (θ * (1 - α * β)
          * JointHouseholdSaving.Yp A α β K0 t) / q
        = required
            (ComputeCapitalTransition.Kc A α β K0 θ lam q Kc0 δw δr δo h)
            δw δr δo t := by
  rw [ComputeCapitalTransition.replacement_iff θ lam q Kc0 δw δr δo h t,
    ComputeCapitalTransition.investment_derived hA hα hβ hK0 θ lam q h t]
  unfold required ComputeCapitalTransition.δc
  exact Iff.rfl

end ComputeReplacementPolicy

#print axioms ComputeReplacementPolicy.required_decomposition
#print axioms ComputeReplacementPolicy.step_eq_neg_shortfall
#print axioms ComputeReplacementPolicy.trichotomy
#print axioms ComputeReplacementPolicy.shortfall_accounting
#print axioms ComputeReplacementPolicy.target_preserved_iff
#print axioms ComputeReplacementPolicy.constant_rate_target
#print axioms ComputeReplacementPolicy.wear_only_reserve_shortfall
#print axioms ComputeReplacementPolicy.obsolescence_raises_required
#print axioms ComputeReplacementPolicy.persistent_shortfall_exhausts_capacity
#print axioms ComputeReplacementPolicy.reserve_identity
#print axioms ComputeReplacementPolicy.reserve_identity_preserving
#print axioms ComputeReplacementPolicy.reserve_cannot_fund_persistent_shortfall
#print axioms ComputeReplacementPolicy.funded_preservation_inequality
#print axioms ComputeReplacementPolicy.partial_depreciation_requirement
#print axioms ComputeReplacementPolicy.policy_1147
