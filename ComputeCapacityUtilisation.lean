/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import ComputeAssetRegister
import JointComputeFactorChoice
import ComputeDemandClearing

/-!
# Installed, available, dispatched: capacity utilisation (Stage 1151)

Four quantities are routinely conflated. Stage 1148's register records, per
operator and date, installed hardware (physical units), serviceable hardware
(efficiency units that can run) and dispatched hardware, with idle defined as
serviceable minus dispatched. Stage 1133 proved hardware sits idle when
spending is too low, for one aggregate stock. Stage 1135 proved output equals
the smallest input capacity. Stage 1136 proved a feasible plan needs
`a k * Q ≤ X k` for every input. None of them defines *available* capacity —
serviceable hardware further limited by the inputs actually on hand at that
operator on that date — or decomposes idle capacity by cause. This stage is
that decomposition.

Per operator `j` and date `t`, in efficiency units except installed:

* `installed j t`, `serviceable j t` — from the register (Stage 1148); the
  degraded gap is `installed - serviceable`.
* `available a r X j t = min (serviceable j t) (min_k (X j k t / a k))` —
  serviceable units the dated input stocks can actually run, where `a k > 0`
  is the Stage 1136 input requirement and `X j k t` the dated input stock.
* output `Q j t` — a supplied dated sequence, identified with the register's
  dispatched stock at instantiation (one dispatched efficiency unit produces
  one unit of compute, the Stage 1133/1135/1136 normalisation).

Utilisation is `Q / serviceable`; idle is `serviceable - Q`, split as
bottleneck idle `serviceable - available` plus demand idle `available - Q`.

**Supplied:** the register and its validity (Stage 1148), requirements
`a k > 0`, dated input stocks `X`, the output path `Q` (subject to the
feasibility and demand hypotheses where stated), and prices and spending only
inside the Stage 1133 instantiation. **Derived:** available capacity and its
feasibility equivalence; the idle decomposition by cause, per operator and
aggregate; utilisation bounds and the full-utilisation characterisation;
demand-bound and bottleneck-bound idle quantities; hardware-addition
invariance above the input cap; the installed-overstatement bound; dated
bottleneck-idle movement.

* `available_bounds`, `feasible_iff_le_available`: available capacity is
  serviceable hardware the inputs can run, and output is feasible in Stage
  1136's sense and within serviceable stock exactly when it is within
  available capacity.
* `idle_decomposition`: total idle — Stage 1148's idle, when output is the
  dispatched stock — splits exactly into bottleneck idle plus demand idle,
  both non-negative, per operator and in aggregate.
* `utilisation_bounds`: utilisation lies in `[0, 1]`, equals one exactly at
  full dispatch, and equals one minus total idle over serviceable stock;
  aggregate utilisation against `Kreg` likewise.
* `demand_bound_idle`, `full_spending_no_demand_idle`: the demand regime,
  importing Stage 1133 with its abstract stock identified as aggregate
  available capacity. Too little spending leaves demand idle `B - M / v > 0`;
  enough spending leaves demand idle zero and any remaining idle is
  bottleneck idle alone.
* `bottleneck_bound_idle`: an input binding below serviceable stock caps
  output there however large demand is — the per-operator, dated,
  requirement-weighted form of Stage 1135's bottleneck bound.
* `hardware_addition_no_return`: serviceable hardware added above the input
  cap raises bottleneck idle one-for-one and the output ceiling not at all —
  the register-level dual of Stage 1136 `nonbinding_no_return`.
* `full_utilisation_iff`: utilisation one exactly when both idle components
  vanish.
* `installed_overstates_output` (NEGATIVE): installed capacity is not output
  capacity. Feasible output falls short of installed by at least degraded
  units plus the bottleneck gap, and no demand level closes the bottleneck
  part — in Stage 1133's full-spending regime utilisation against serviceable
  stock is still below one whenever bottleneck idle is positive. This extends
  Stage 1148's claims-overstatement bound from book value to physical output.
* `utilisation_path`: with serviceable stock maintained, a falling input cap
  strictly raises bottleneck idle and lowers the utilisation ceiling, with no
  change in installed or serviceable hardware.

**Built on.** Stage 1148 (`Register`, `Register.idle`, `Register.degraded`,
`Register.Kreg`, `Register.Valid`), Stage 1136 (`Feasible`), Stage 1133
(`ShortRunEq`, `short_run_idle`, `short_run_full`). Stage 1135's bottleneck
and Stage 1125's `output_eq` are the aggregate, one-date ancestors of
available capacity; their equilibrium and optimisation results are cited in
prose, not re-proved.

**Status: PARTIAL.** The identities, bounds and regime quantities are exact
for the stated register and input stocks, but output and input stocks are
supplied, prices enter only through Stage 1133's instantiation, and no
dispatch, scheduling or choice is derived.

**Not claimed.** Dispatch across operators (Stage 1154), workload scheduling
(Stage 1152), rationing when demand exceeds available capacity (Stage 1159),
input prices or bottleneck rents under ties (Stage 1160), operator choice of
hardware or inputs, utilisation choice under maintenance trade-offs. Any
number about a real economy.
-/

namespace ComputeCapacityUtilisation

open scoped BigOperators
open Finset ComputeAssetRegister

variable {J ι : Type*} [Fintype J] [Fintype ι] [Nonempty ι]
variable {a : ι → ℝ} {r : Register J} {X : J → ι → ℕ → ℝ} {Q : J → ℕ → ℝ}

/-- Input-limited capacity: the most output the dated input stocks allow. -/
noncomputable def inputCap (a : ι → ℝ) (X : J → ι → ℕ → ℝ) (j : J) (t : ℕ) : ℝ :=
  Finset.inf' Finset.univ Finset.univ_nonempty (fun k => X j k t / a k)

/-- Available capacity: serviceable hardware the inputs can actually run. -/
noncomputable def available (a : ι → ℝ) (r : Register J) (X : J → ι → ℕ → ℝ)
    (j : J) (t : ℕ) : ℝ :=
  min (r.serviceable j t) (inputCap a X j t)

/-- Idle capacity caused by an input bottleneck: serviceable hardware the
inputs cannot run. -/
noncomputable def bottleneckIdle (a : ι → ℝ) (r : Register J) (X : J → ι → ℕ → ℝ)
    (j : J) (t : ℕ) : ℝ :=
  r.serviceable j t - available a r X j t

/-- Idle capacity caused by insufficient demand: available capacity not
dispatched. -/
noncomputable def demandIdle (a : ι → ℝ) (Q : J → ℕ → ℝ) (r : Register J)
    (X : J → ι → ℕ → ℝ) (j : J) (t : ℕ) : ℝ :=
  available a r X j t - Q j t

/-- Utilisation: output over serviceable stock. -/
noncomputable def utilisation (r : Register J) (Q : J → ℕ → ℝ)
    (j : J) (t : ℕ) : ℝ :=
  Q j t / r.serviceable j t

omit [Fintype J] in
/-- **Available capacity is serviceable hardware the inputs can run.** -/
theorem available_bounds (ha : ∀ k, 0 < a k) (j : J) (t : ℕ) :
    available a r X j t ≤ r.serviceable j t ∧
      ∀ k, a k * available a r X j t ≤ X j k t := by
  refine ⟨min_le_left _ _, fun k => ?_⟩
  have h1 : available a r X j t ≤ X j k t / a k :=
    le_trans (min_le_right _ _)
      (Finset.inf'_le _ (Finset.mem_univ k))
  rw [mul_comm]
  exact (le_div_iff₀ (ha k)).mp h1

omit [Fintype J] in
/-- **Feasibility is output within available capacity.** The dated,
register-aware form of Stage 1136 feasibility. -/
theorem feasible_iff_le_available (ha : ∀ k, 0 < a k) {j : J} {t : ℕ} {q : ℝ} :
    q ≤ r.serviceable j t ∧
        JointComputeFactorChoice.Feasible a q (fun k => X j k t) ↔
      q ≤ available a r X j t := by
  unfold available inputCap JointComputeFactorChoice.Feasible
  rw [le_min_iff]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨h1, Finset.le_inf' _ _ fun k _ => ?_⟩
    exact (le_div_iff₀ (ha k)).mpr (by rw [mul_comm]; exact h2 k)
  · rintro ⟨h1, h2⟩
    refine ⟨h1, fun k => ?_⟩
    rw [mul_comm]
    exact (le_div_iff₀ (ha k)).mp
      (le_trans h2 (Finset.inf'_le _ (Finset.mem_univ k)))

omit [Fintype J] in
/-- **Idle splits exactly by cause.** Total idle is bottleneck idle plus
demand idle, both non-negative; with output the dispatched stock the total
is Stage 1148's idle, so the two stages' idle quantities are the same
object, decomposed. -/
theorem idle_decomposition {j : J} {t : ℕ}
    (hQ : Q j t ≤ available a r X j t) :
    r.serviceable j t - Q j t
        = bottleneckIdle a r X j t + demandIdle a Q r X j t ∧
      0 ≤ bottleneckIdle a r X j t ∧ 0 ≤ demandIdle a Q r X j t ∧
      (Q = r.dispatched → r.idle j t
        = bottleneckIdle a r X j t + demandIdle a Q r X j t) := by
  have hb : 0 ≤ bottleneckIdle a r X j t := by
    unfold bottleneckIdle
    have := min_le_left (r.serviceable j t) (inputCap a X j t)
    unfold available at *
    linarith
  have hd : 0 ≤ demandIdle a Q r X j t := by
    unfold demandIdle; linarith
  refine ⟨by unfold bottleneckIdle demandIdle; ring, hb, hd, fun h => ?_⟩
  unfold Register.idle bottleneckIdle demandIdle
  rw [h]
  ring

/-- **The decomposition aggregates.** -/
theorem idle_decomposition_aggregate {t : ℕ}
    (hQ : ∀ j, Q j t ≤ available a r X j t) :
    (∑ j, (r.serviceable j t - Q j t))
      = (∑ j, bottleneckIdle a r X j t) + ∑ j, demandIdle a Q r X j t := by
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j _ => (idle_decomposition (hQ j)).1

/-- **Utilisation lies in `[0, 1]`**, equals one exactly at full dispatch,
and equals one minus total idle over serviceable stock; aggregate
utilisation against `Kreg` likewise. -/
theorem utilisation_bounds {j : J} {t : ℕ} (hs : 0 < r.serviceable j t)
    (hQ0 : 0 ≤ Q j t) (hQ : Q j t ≤ available a r X j t)
    (hQa : ∀ j, 0 ≤ Q j t ∧ Q j t ≤ available a r X j t)
    (hK : 0 < r.Kreg t) :
    0 ≤ utilisation r Q j t ∧ utilisation r Q j t ≤ 1 ∧
      (utilisation r Q j t = 1 ↔ Q j t = r.serviceable j t) ∧
      utilisation r Q j t
        = 1 - (bottleneckIdle a r X j t + demandIdle a Q r X j t)
            / r.serviceable j t ∧
      0 ≤ (∑ j, Q j t) / r.Kreg t ∧ (∑ j, Q j t) / r.Kreg t ≤ 1 := by
  have hle : Q j t ≤ r.serviceable j t :=
    le_trans hQ (min_le_left _ _)
  have hsum : (∑ j, Q j t) ≤ r.Kreg t := by
    unfold Register.Kreg
    exact Finset.sum_le_sum fun j _ =>
      le_trans (hQa j).2 (min_le_left _ _)
  have hsum0 : 0 ≤ ∑ j, Q j t :=
    Finset.sum_nonneg fun j _ => (hQa j).1
  refine ⟨div_nonneg hQ0 hs.le, (div_le_one hs).mpr hle, ?_, ?_,
    div_nonneg hsum0 hK.le, (div_le_one hK).mpr hsum⟩
  · unfold utilisation
    constructor
    · intro h
      exact (div_eq_one_iff_eq hs.ne').mp h
    · intro h
      rw [h, div_self hs.ne']
  · unfold utilisation bottleneckIdle demandIdle
    field_simp
    ring

/-- **Demand-bound idle.** With aggregate available capacity `B`, spending
below `v * B` leaves demand idle `B - M / v > 0` and utilisation against
available capacity `M / (v * B) < 1` (Stage 1133 `short_run_idle`). -/
theorem demand_bound_idle {v M p Qtot : ℝ} {t : ℕ}
    (hv : 0 < v) (hM : 0 < M)
    (hB : 0 < ∑ j, available a r X j t)
    (h : M < v * ∑ j, available a r X j t)
    (heq : ComputeDemandClearing.ShortRunEq v
      (∑ j, available a r X j t) M p Qtot) :
    Qtot = M / v ∧
      (∑ j, available a r X j t) - Qtot
        = (∑ j, available a r X j t) - M / v ∧
      0 < (∑ j, available a r X j t) - Qtot ∧
      Qtot / (∑ j, available a r X j t)
        = M / (v * ∑ j, available a r X j t) ∧
      Qtot / (∑ j, available a r X j t) < 1 := by
  have hQ : Qtot = M / v :=
    ((ComputeDemandClearing.short_run_idle hv hM h).mp heq).2
  refine ⟨hQ, by rw [hQ], ?_, ?_, ?_⟩
  · rw [hQ]
    have : M / v < ∑ j, available a r X j t := by
      rw [div_lt_iff₀ hv]
      linarith [mul_comm v (∑ j, available a r X j t)]
    linarith
  · rw [hQ]
    field_simp
  · rw [div_lt_one hB]
    rw [hQ, div_lt_iff₀ hv]
    linarith [mul_comm v (∑ j, available a r X j t)]

/-- **Full spending leaves no demand idle.** Any remaining idle is
bottleneck idle alone (Stage 1133 `short_run_full`, with theorem
`idle_decomposition`). -/
theorem full_spending_no_demand_idle {v M p Qtot : ℝ} {t : ℕ}
    (hv : 0 < v) (hB : 0 < ∑ j, available a r X j t)
    (h : v * ∑ j, available a r X j t ≤ M)
    (heq : ComputeDemandClearing.ShortRunEq v
      (∑ j, available a r X j t) M p Qtot)
    (hQ : ∀ j, Q j t ≤ available a r X j t)
    (hsum : ∑ j, Q j t = Qtot) :
    Qtot = ∑ j, available a r X j t ∧
      (∑ j, demandIdle a Q r X j t) = 0 ∧
      (∑ j, (r.serviceable j t - Q j t))
        = ∑ j, bottleneckIdle a r X j t := by
  have hQtot : Qtot = ∑ j, available a r X j t :=
    ((ComputeDemandClearing.short_run_full hv hB h).mp heq).2
  have hd : (∑ j, demandIdle a Q r X j t) = 0 := by
    unfold demandIdle
    rw [Finset.sum_sub_distrib, hsum, hQtot, sub_self]
  refine ⟨hQtot, hd, ?_⟩
  rw [idle_decomposition_aggregate hQ, hd, add_zero]

omit [Fintype J] in
/-- **Bottleneck-bound idle.** An input binding below serviceable stock
caps output there however large demand is, and utilisation below one. -/
theorem bottleneck_bound_idle (_ha : ∀ k, 0 < a k) {j : J} {t : ℕ} {k0 : ι}
    (hs : 0 < r.serviceable j t)
    (hbind : X j k0 t / a k0 < r.serviceable j t) :
    available a r X j t ≤ X j k0 t / a k0 ∧
      r.serviceable j t - X j k0 t / a k0 ≤ bottleneckIdle a r X j t ∧
      0 < bottleneckIdle a r X j t ∧
      (∀ q : ℝ, q ≤ available a r X j t → q ≤ X j k0 t / a k0) ∧
      (∀ q : ℝ, 0 ≤ q → q ≤ available a r X j t →
        q / r.serviceable j t ≤ (X j k0 t / a k0) / r.serviceable j t ∧
          q / r.serviceable j t < 1) := by
  have hcap : available a r X j t ≤ X j k0 t / a k0 :=
    le_trans (min_le_right _ _)
      (Finset.inf'_le _ (Finset.mem_univ k0))
  refine ⟨hcap, by unfold bottleneckIdle; linarith,
    by unfold bottleneckIdle; linarith,
    fun q hq => le_trans hq hcap, fun q _ hq => ?_⟩
  constructor
  · gcongr
    exact le_trans hq hcap
  · rw [div_lt_one hs]
    exact lt_of_le_of_lt (le_trans hq hcap) hbind

omit [Fintype J] in
/-- **Hardware added above the input cap earns nothing.** Available
capacity and the output ceiling are unchanged; bottleneck idle rises by
exactly the addition. -/
theorem hardware_addition_no_return {j : J} {t : ℕ} {ε : ℝ} (hε : 0 ≤ ε)
    (hcap : inputCap a X j t ≤ r.serviceable j t) :
    min (r.serviceable j t + ε) (inputCap a X j t)
        = available a r X j t ∧
      (r.serviceable j t + ε) - available a r X j t
        = bottleneckIdle a r X j t + ε := by
  have hav : available a r X j t = inputCap a X j t :=
    min_eq_right hcap
  refine ⟨?_, by unfold bottleneckIdle; ring⟩
  rw [hav, min_eq_right (le_trans hcap (by linarith))]

omit [Fintype J] in
/-- **Full utilisation exactly when both idle components vanish.** -/
theorem full_utilisation_iff {j : J} {t : ℕ}
    (hQ : Q j t ≤ available a r X j t) :
    Q j t = r.serviceable j t ↔
      bottleneckIdle a r X j t = 0 ∧ demandIdle a Q r X j t = 0 := by
  have h := idle_decomposition (r := r) (Q := Q) hQ
  constructor
  · intro hfull
    have hsum : bottleneckIdle a r X j t + demandIdle a Q r X j t = 0 := by
      rw [← h.1, hfull, sub_self]
    exact ⟨le_antisymm (by linarith [h.2.1, h.2.2.1]) h.2.1,
      le_antisymm (by linarith [h.2.1, h.2.2.1]) h.2.2.1⟩
  · rintro ⟨hb, hd⟩
    have : r.serviceable j t - Q j t = 0 := by
      rw [h.1, hb, hd, add_zero]
    linarith

omit [Fintype J] in
/-- **NEGATIVE: installed capacity is not output capacity.** Feasible
output falls short of installed by at least degraded units plus the
bottleneck gap; demand cannot fix a bottleneck — even at full dispatch of
available capacity, utilisation against serviceable stock is below one
whenever bottleneck idle is positive. -/
theorem installed_overstates_output {j : J} {t : ℕ} {k0 : ι}
    (hr : r.Valid) (hs : 0 < r.serviceable j t)
    (hbind : X j k0 t / a k0 < r.serviceable j t)
    (hQ : Q j t ≤ available a r X j t) :
    r.degraded j t + (r.serviceable j t - X j k0 t / a k0)
        ≤ r.installed j t - Q j t ∧
      Q j t < r.installed j t ∧
      available a r X j t / r.serviceable j t < 1 := by
  have hcap : available a r X j t ≤ X j k0 t / a k0 :=
    le_trans (min_le_right _ _)
      (Finset.inf'_le _ (Finset.mem_univ k0))
  have hQcap : Q j t ≤ X j k0 t / a k0 := le_trans hQ hcap
  have hdeg : 0 ≤ r.degraded j t := by
    unfold Register.degraded
    have := (hr.2.1 j t).2
    linarith
  refine ⟨by unfold Register.degraded; linarith, ?_, ?_⟩
  · unfold Register.degraded at hdeg
    linarith
  · rw [div_lt_one hs]
    exact lt_of_le_of_lt hcap hbind

omit [Fintype J] in
/-- **A falling input cap raises bottleneck idle** with serviceable stock
maintained: the utilisation ceiling falls with no change in hardware. -/
theorem utilisation_path {j : J} {t : ℕ}
    (hs : r.serviceable j (t + 1) = r.serviceable j t)
    (hfall : inputCap a X j (t + 1) < inputCap a X j t)
    (hle : inputCap a X j t ≤ r.serviceable j t) :
    bottleneckIdle a r X j t < bottleneckIdle a r X j (t + 1) ∧
      available a r X j (t + 1) < available a r X j t := by
  have h1 : available a r X j t = inputCap a X j t := min_eq_right hle
  have h2 : available a r X j (t + 1) = inputCap a X j (t + 1) := by
    unfold available
    rw [hs]
    exact min_eq_right (le_trans hfall.le hle)
  refine ⟨by unfold bottleneckIdle; rw [hs, h1, h2]; linarith,
    by rw [h1, h2]; exact hfall⟩

end ComputeCapacityUtilisation

#print axioms ComputeCapacityUtilisation.available_bounds
#print axioms ComputeCapacityUtilisation.feasible_iff_le_available
#print axioms ComputeCapacityUtilisation.idle_decomposition
#print axioms ComputeCapacityUtilisation.idle_decomposition_aggregate
#print axioms ComputeCapacityUtilisation.utilisation_bounds
#print axioms ComputeCapacityUtilisation.demand_bound_idle
#print axioms ComputeCapacityUtilisation.full_spending_no_demand_idle
#print axioms ComputeCapacityUtilisation.bottleneck_bound_idle
#print axioms ComputeCapacityUtilisation.hardware_addition_no_return
#print axioms ComputeCapacityUtilisation.full_utilisation_iff
#print axioms ComputeCapacityUtilisation.installed_overstates_output
#print axioms ComputeCapacityUtilisation.utilisation_path
