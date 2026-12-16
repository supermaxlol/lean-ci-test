/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import OwnerSavingPath
import JointHouseholdSaving
import ComputeAugmentedProduction
import FirmComputeInvestmentFunding

/-!
# Household saving under partial depreciation (Stage 1177)

Stage 1130's equilibrium saves the fixed share `α * β` of output, because goods
capital depreciates fully. Stage 1117 derived the owners' saving share along a
transition with partial depreciation, but without compute in production. This
stage puts the two together: goods output is Stage 1167's compute-augmented
`Y A α γ K L C`, capital earns the gross return `1 - δ + rentC A α γ K L C`
with `δ ∈ (0, 1)`, and the household saving share becomes a derived,
state-dependent policy rather than the constant `α * β`.

Timing convention: wealth `a t` is held at the start of date `t`, consumption
is `(1 - β) * a t`, and the saved part `β * a t` earns the date-`t` gross
return, so `a (t + 1) = β * R t * a t` with `R t` the return on capital
installed at date `t`. This is Stage 1117's convention (`Rk t` is built from
`Ko t`); Stage 1116 indexes the same return one date later, and the
optimality theorem below makes the shift explicit.

**Results.**
* `grossReturn`, `grossReturn_pos`: the dated gross return and its positivity.
* `policyWealth`, `policyCons`, `euler_partial`: the log policy path and its
  Euler equation `con (t + 1) = β * R t * con t` with the compute-augmented
  rent inside `R t`.
* `policy_optimal_partial`: no feasible plan beats the policy for the return
  path the state paths produce (Stage 1116 `policy_optimal`, cited with the
  index shift made explicit).
* `saving_share_partial`: net investment is the share
  `α * β - (1 - β) * (1 - δ) * K / Y` of compute-augmented output
  (Stage 1117 `rule_iff` with Stage 1167 `factor_shares`).
* `policy_not_constant` (headline): a constant share agrees with the policy at
  two dates only if the capital-output ratio is the same at both
  (Stage 1117 `constant_share_negative`); along a transition with `K / Y`
  moving, the optimal share moves.
* `stationary_share`: the share equals Stage 1106's pinned `sstar` exactly at
  the stationary capital-output ratio `sstar / δ`, which is also exactly where
  the stationary Euler equation `β * R = 1` holds
  (Stage 1117 `share_eq_sstar_iff`).
* `full_depreciation_recovers_1130`: at `δ = 1`, `γ = 0`, `L = C = 1` the
  policy wealth path is Stage 1130's capital path `Kp`, saving `α * β` of
  output at every date (`law`).
* `saving_funds_replacement`: stationary saving plus retained cash funds goods
  replacement `δ * K` and the compute replacement bill exactly when the bill
  fits the funds left after goods replacement (Stage 1173
  `replacement_funded_iff`).
* `fixed_share_suboptimal` (NEGATIVE): any fixed share different from the
  policy share violates the saving rule by the signed margin
  `(s - share) * Y`; in particular the full-depreciation share `α * β`
  over-saves whenever `δ < 1`.

**Supplied:** `A α β γ δ`, the labour and compute paths `L C`, initial wealth.
**Derived:** the return path, the policy wealth and consumption paths, the
saving share path and its stationary value.

**Built on.** Stage 1116 (`policy_optimal`, `polW`, `polC`), Stage 1117
(`rule_iff`, `constant_share_negative`, `share_eq_sstar_iff`), Stage 1106
(`sstar` pinning, through Stage 1117), Stage 1130 (`Kp`, `law`), Stage 1167
(`Y`, `rentC`, `factor_shares`), Stage 1173 (`replacement_funded_iff`).

Status: **PARTIAL.**

**Not claimed here.** Labour and compute paths are supplied, not chosen
(Stages 1179 and 1174); workers' saving and unequal patience are Stages
1180–1181; CRRA curvature is Stage 1178; joint clearing of the saving policy
against firm investment is Stage 1184. The household here lives on returns,
as in Stage 1117.
-/

noncomputable section
open Finset Filter Topology

namespace PartialDepreciationHouseholdSaving

/-- The gross return on goods capital installed at a date with state
`(K, L, C)`: surviving capital `1 - δ` plus the compute-augmented rent. -/
def grossReturn (A α γ δ K L C : ℝ) : ℝ :=
  1 - δ + ComputeAugmentedProduction.rentC A α γ K L C

/-- The policy wealth path: save the share `β` of wealth each date, earning
the dated gross return on the state paths `L`, `C`. -/
def policyWealth (A α γ β δ a0 : ℝ) (L C : ℕ → ℝ) : ℕ → ℝ
  | 0 => a0
  | t + 1 => β * grossReturn A α γ δ (policyWealth A α γ β δ a0 L C t) (L t) (C t)
      * policyWealth A α γ β δ a0 L C t

/-- Policy consumption: the share `1 - β` of wealth. -/
def policyCons (A α γ β δ a0 : ℝ) (L C : ℕ → ℝ) (t : ℕ) : ℝ :=
  (1 - β) * policyWealth A α γ β δ a0 L C t

/-- The derived saving share of output at capital-output ratio `K / Y`:
Stage 1117's share, now read against compute-augmented output. -/
def saveShare (α β δ K Y : ℝ) : ℝ :=
  α * β - (1 - β) * (1 - δ) * K / Y

theorem grossReturn_pos {A α γ δ K L C : ℝ} (hα : 0 < α) (hγ : 0 < γ)
    (hαγ : α + γ < 1) (hA : 0 < A) (hδ1 : δ ≤ 1) (hK : 0 < K) (hL : 0 < L)
    (hC : 0 < C) : 0 < grossReturn A α γ δ K L C := by
  unfold grossReturn
  have hrent := (ComputeAugmentedProduction.prices_pos A α γ K L C
    hα hγ hαγ hA hK hL hC).1
  linarith

/-- **The Euler equation under partial depreciation.** Policy consumption
grows at `β` times the dated gross return, with the compute-augmented rent
inside the return. -/
theorem euler_partial (A α γ β δ a0 : ℝ) (L C : ℕ → ℝ) (t : ℕ) :
    policyCons A α γ β δ a0 L C (t + 1)
      = β * grossReturn A α γ δ (policyWealth A α γ β δ a0 L C t) (L t) (C t)
        * policyCons A α γ β δ a0 L C t := by
  have heq : policyWealth A α γ β δ a0 L C (t + 1)
      = β * grossReturn A α γ δ (policyWealth A α γ β δ a0 L C t) (L t) (C t)
        * policyWealth A α γ β δ a0 L C t := rfl
  unfold policyCons
  rw [heq]
  ring

/-- The policy wealth path is Stage 1116's `polW` for the return path
shifted by one date: Stage 1116's `R (t + 1)` is this stage's date-`t`
return. -/
theorem wealth_eq_polW (A α γ β δ a0 : ℝ) (L C : ℕ → ℝ) (t : ℕ) :
    policyWealth A α γ β δ a0 L C t
      = OwnerTransition.polW β a0
          (fun s => grossReturn A α γ δ
            (policyWealth A α γ β δ a0 L C (s - 1)) (L (s - 1)) (C (s - 1))) t := by
  induction t with
  | zero => simp [policyWealth, OwnerTransition.polW, OwnerTransition.D]
  | succ t ih =>
    have heq : policyWealth A α γ β δ a0 L C (t + 1)
        = β * grossReturn A α γ δ (policyWealth A α γ β δ a0 L C t) (L t) (C t)
          * policyWealth A α γ β δ a0 L C t := rfl
    have hstep : OwnerTransition.polW β a0
          (fun s => grossReturn A α γ δ
            (policyWealth A α γ β δ a0 L C (s - 1)) (L (s - 1)) (C (s - 1))) (t + 1)
        = β * grossReturn A α γ δ (policyWealth A α γ β δ a0 L C t) (L t) (C t)
          * OwnerTransition.polW β a0
            (fun s => grossReturn A α γ δ
              (policyWealth A α γ β δ a0 L C (s - 1)) (L (s - 1)) (C (s - 1))) t := by
      unfold OwnerTransition.polW
      rw [OwnerTransition.D_succ, pow_succ]
      simp only [Nat.add_sub_cancel]
      ring
    rw [heq, hstep, ih]

/-- **The policy is optimal for the return path the economy produces.**
Facing the dated gross returns from the state paths, no feasible plan beats
the policy consumption path, when both discounted utilities converge
(Stage 1116 `policy_optimal`). -/
theorem policy_optimal_partial {A α γ β δ a0 : ℝ} {L C : ℕ → ℝ}
    (hα : 0 < α) (hγ : 0 < γ) (hαγ : α + γ < 1) (hA : 0 < A)
    (hβ : 0 < β) (hβ1 : β < 1) (hδ1 : δ ≤ 1) (ha0 : 0 < a0)
    (hL : ∀ t, 0 < L t) (hC : ∀ t, 0 < C t)
    (hK : ∀ t, 0 < policyWealth A α γ β δ a0 L C t)
    {W c : ℕ → ℝ}
    (P : OwnerTransition.Plan
      (fun s => grossReturn A α γ δ
        (policyWealth A α γ β δ a0 L C (s - 1)) (L (s - 1)) (C (s - 1)))
      a0 W c)
    {U U' : ℝ}
    (hU : Tendsto (fun n => ∑ t ∈ range n, β ^ t *
      Real.log (policyCons A α γ β δ a0 L C t)) atTop (𝓝 U))
    (hU' : Tendsto (fun n => ∑ t ∈ range n, β ^ t * Real.log (c t))
      atTop (𝓝 U')) :
    U' ≤ U := by
  have hR : ∀ s, 0 < (fun s => grossReturn A α γ δ
      (policyWealth A α γ β δ a0 L C (s - 1)) (L (s - 1)) (C (s - 1))) s :=
    fun s => grossReturn_pos hα hγ hαγ hA hδ1 (hK (s - 1)) (hL (s - 1)) (hC (s - 1))
  have hcons : ∀ t, policyCons A α γ β δ a0 L C t
      = OwnerTransition.polC β a0
          (fun s => grossReturn A α γ δ
            (policyWealth A α γ β δ a0 L C (s - 1)) (L (s - 1)) (C (s - 1))) t := by
    intro t
    unfold policyCons OwnerTransition.polC
    rw [wealth_eq_polW]
  simp_rw [hcons] at hU
  exact OwnerTransition.policy_optimal
    (R := fun s => grossReturn A α γ δ
      (policyWealth A α γ β δ a0 L C (s - 1)) (L (s - 1)) (C (s - 1)))
    (β := β) (W0 := a0) hR hβ hβ1 ha0 P hU hU'

/-- **The saving share along the policy path.** Net investment next date is
the derived share of compute-augmented output, plus surviving capital. The
share is state-dependent through `K / Y` whenever `δ < 1`. -/
theorem saving_share_partial {A α γ β δ a0 : ℝ} {L C : ℕ → ℝ}
    (hA : 0 < A) (hK : ∀ t, 0 < policyWealth A α γ β δ a0 L C t)
    (hL : ∀ t, 0 < L t) (hC : ∀ t, 0 < C t) (t : ℕ) :
    policyWealth A α γ β δ a0 L C (t + 1)
      = saveShare α β δ (policyWealth A α γ β δ a0 L C t)
          (ComputeAugmentedProduction.Y A α γ
            (policyWealth A α γ β δ a0 L C t) (L t) (C t))
        * ComputeAugmentedProduction.Y A α γ
            (policyWealth A α γ β δ a0 L C t) (L t) (C t)
        + (1 - δ) * policyWealth A α γ β δ a0 L C t := by
  have hY : 0 < ComputeAugmentedProduction.Y A α γ
      (policyWealth A α γ β δ a0 L C t) (L t) (C t) :=
    ComputeAugmentedProduction.output_pos A α γ _ _ _ hA (hK t) (hL t) (hC t)
  have hrK : ComputeAugmentedProduction.rentC A α γ
        (policyWealth A α γ β δ a0 L C t) (L t) (C t)
        * policyWealth A α γ β δ a0 L C t
      = α * ComputeAugmentedProduction.Y A α γ
          (policyWealth A α γ β δ a0 L C t) (L t) (C t) :=
    (ComputeAugmentedProduction.factor_shares A α γ _ _ _ (hK t) (hL t) (hC t)).1
  have h := (OwnerSavingPath.rule_iff (α := α)
    (s := saveShare α β δ (policyWealth A α γ β δ a0 L C t)
      (ComputeAugmentedProduction.Y A α γ
        (policyWealth A α γ β δ a0 L C t) (L t) (C t)))
    (β := β) (δ := δ) hY hrK).2 rfl
  have heq : policyWealth A α γ β δ a0 L C (t + 1)
      = β * grossReturn A α γ δ (policyWealth A α γ β δ a0 L C t) (L t) (C t)
        * policyWealth A α γ β δ a0 L C t := rfl
  rw [heq]
  unfold grossReturn
  linarith [h]

/-- **The policy share is not constant off the stationary state.** If one
constant share `s` agrees with the saving rule at two dates (states
`(K₁, L₁, C₁)` and `(K₂, L₂, C₂)` with positive output), the
capital-output ratios at the two dates are equal. So along a transition
where `K / Y` moves, the optimal share moves with it (Stage 1117
`constant_share_negative`, extended to compute-augmented output). -/
theorem policy_not_constant {A α γ s β δ K₁ L₁ C₁ K₂ L₂ C₂ : ℝ}
    (hβ1 : β < 1) (hδ1 : δ < 1) (hA : 0 < A)
    (hK₁ : 0 < K₁) (hL₁ : 0 < L₁) (hC₁ : 0 < C₁)
    (hK₂ : 0 < K₂) (hL₂ : 0 < L₂) (hC₂ : 0 < C₂)
    (e₁ : s * ComputeAugmentedProduction.Y A α γ K₁ L₁ C₁ + (1 - δ) * K₁
      = β * grossReturn A α γ δ K₁ L₁ C₁ * K₁)
    (e₂ : s * ComputeAugmentedProduction.Y A α γ K₂ L₂ C₂ + (1 - δ) * K₂
      = β * grossReturn A α γ δ K₂ L₂ C₂ * K₂) :
    K₁ / ComputeAugmentedProduction.Y A α γ K₁ L₁ C₁
      = K₂ / ComputeAugmentedProduction.Y A α γ K₂ L₂ C₂ := by
  have hY₁ := ComputeAugmentedProduction.output_pos A α γ K₁ L₁ C₁ hA hK₁ hL₁ hC₁
  have hY₂ := ComputeAugmentedProduction.output_pos A α γ K₂ L₂ C₂ hA hK₂ hL₂ hC₂
  have hr₁ : ComputeAugmentedProduction.rentC A α γ K₁ L₁ C₁ * K₁
      = α * ComputeAugmentedProduction.Y A α γ K₁ L₁ C₁ :=
    (ComputeAugmentedProduction.factor_shares A α γ K₁ L₁ C₁ hK₁ hL₁ hC₁).1
  have hr₂ : ComputeAugmentedProduction.rentC A α γ K₂ L₂ C₂ * K₂
      = α * ComputeAugmentedProduction.Y A α γ K₂ L₂ C₂ :=
    (ComputeAugmentedProduction.factor_shares A α γ K₂ L₂ C₂ hK₂ hL₂ hC₂).1
  unfold grossReturn at e₁ e₂
  exact OwnerSavingPath.constant_share_negative (α := α) (s := s) (β := β)
    (δ := δ) hβ1 hδ1 hY₁ hY₂ hr₁ hr₂ e₁ e₂

/-- **The stationary share.** The policy share equals Stage 1106's pinned
`sstar` exactly at the stationary capital-output ratio, and that ratio is
exactly where the stationary Euler equation `β * R = 1` holds at a state
with rent share `α` (Stage 1117 `share_eq_sstar_iff`). -/
theorem stationary_share {A α γ β δ K L C : ℝ}
    (hβ : 0 < β) (hβ1 : β < 1) (hδ : 0 < δ) (hδ1 : δ < 1) (hA : 0 < A)
    (hα : 0 < α) (hK : 0 < K) (hL : 0 < L) (hC : 0 < C) :
    (saveShare α β δ K (ComputeAugmentedProduction.Y A α γ K L C)
        = LabourConverge.sstar α β δ
      ↔ K / ComputeAugmentedProduction.Y A α γ K L C
        = LabourConverge.sstar α β δ / δ)
    ∧ (β * grossReturn A α γ δ K L C = 1
      ↔ K / ComputeAugmentedProduction.Y A α γ K L C
        = LabourConverge.sstar α β δ / δ) := by
  have hY := ComputeAugmentedProduction.output_pos A α γ K L C hA hK hL hC
  have hrK : ComputeAugmentedProduction.rentC A α γ K L C * K
      = α * ComputeAugmentedProduction.Y A α γ K L C :=
    (ComputeAugmentedProduction.factor_shares A α γ K L C hK hL hC).1
  have hshare : saveShare α β δ K (ComputeAugmentedProduction.Y A α γ K L C)
      = α * β - (1 - β) * (1 - δ)
        * (K / ComputeAugmentedProduction.Y A α γ K L C) := by
    unfold saveShare
    rw [mul_div_assoc']
  constructor
  · rw [hshare]
    exact OwnerSavingPath.share_eq_sstar_iff (α := α) hβ hβ1 hδ hδ1
  · unfold grossReturn LabourConverge.sstar
    have hd : 0 < 1 - β * (1 - δ) := by nlinarith
    have hr : ComputeAugmentedProduction.rentC A α γ K L C
        = α * ComputeAugmentedProduction.Y A α γ K L C / K := by
      rw [eq_div_iff hK.ne']
      linarith [hrK]
    rw [hr]
    constructor
    · intro h
      have h' : β * (1 - δ) * K
          + α * β * ComputeAugmentedProduction.Y A α γ K L C = K := by
        have h3 := congrArg (fun x => x * K) h
        simp only [one_mul] at h3
        have h4 : β * (1 - δ
              + α * ComputeAugmentedProduction.Y A α γ K L C / K) * K
            = β * ((1 - δ) * K
              + α * ComputeAugmentedProduction.Y A α γ K L C) := by
          field_simp
        rw [h4] at h3
        linear_combination h3
      rw [div_div, div_eq_div_iff hY.ne' (mul_ne_zero hd.ne' hδ.ne')]
      linear_combination (-δ) * h'
    · intro h
      rw [div_div, div_eq_div_iff hY.ne' (mul_ne_zero hd.ne' hδ.ne')] at h
      have h' : K * (1 - β * (1 - δ))
          = α * β * ComputeAugmentedProduction.Y A α γ K L C := by
        have h2 : (K * (1 - β * (1 - δ))) * δ
            = (α * β * ComputeAugmentedProduction.Y A α γ K L C) * δ := by
          linear_combination h
        exact mul_right_cancel₀ hδ.ne' h2
      have key : β * (1 - δ
            + α * ComputeAugmentedProduction.Y A α γ K L C / K)
          = (β * ((1 - δ) * K
            + α * ComputeAugmentedProduction.Y A α γ K L C)) / K := by
        field_simp
      rw [key, div_eq_iff hK.ne']
      linear_combination (-1) * h'

/-- **Full depreciation recovers Stage 1130.** At `δ = 1`, `γ = 0` and unit
labour and compute, the policy wealth path is Stage 1130's capital path,
saving the fixed share `α * β` of output at every date. -/
theorem full_depreciation_recovers_1130 {A α β K0 : ℝ}
    (hA : 0 < A) (hα : 0 < α) (hβ : 0 < β) (hK0 : 0 < K0) (t : ℕ) :
    policyWealth A α 0 β 1 K0 (fun _ => 1) (fun _ => 1) t
      = JointHouseholdSaving.Kp A α β K0 t
    ∧ policyWealth A α 0 β 1 K0 (fun _ => 1) (fun _ => 1) (t + 1)
      = α * β * JointHouseholdSaving.Yp A α β K0 t := by
  have hpath : ∀ t, policyWealth A α 0 β 1 K0 (fun _ => 1) (fun _ => 1) t
      = JointHouseholdSaving.Kp A α β K0 t := by
    intro t
    induction t with
    | zero => rfl
    | succ t ih =>
      have hK : 0 < policyWealth A α 0 β 1 K0 (fun _ => 1) (fun _ => 1) t := by
        rw [ih]
        exact JointHouseholdSaving.Kp_pos (A := A) (α := α) (β := β)
          (K0 := K0) hA hα hβ hK0 t
      have hrK : ComputeAugmentedProduction.rentC A α 0
            (policyWealth A α 0 β 1 K0 (fun _ => 1) (fun _ => 1) t) 1 1
            * policyWealth A α 0 β 1 K0 (fun _ => 1) (fun _ => 1) t
          = α * ComputeAugmentedProduction.Y A α 0
              (policyWealth A α 0 β 1 K0 (fun _ => 1) (fun _ => 1) t) 1 1 :=
        (ComputeAugmentedProduction.factor_shares A α 0 _ 1 1 hK one_pos one_pos).1
      have hY : ComputeAugmentedProduction.Y A α 0
            (policyWealth A α 0 β 1 K0 (fun _ => 1) (fun _ => 1) t) 1 1
          = FactorPrices.output A α
              (policyWealth A α 0 β 1 K0 (fun _ => 1) (fun _ => 1) t) 1 := by
        unfold ComputeAugmentedProduction.Y FactorPrices.output
        simp
      unfold policyWealth grossReturn
      rw [JointHouseholdSaving.law (A := A) (α := α) (β := β) (K0 := K0) t]
      unfold JointHouseholdSaving.Yp
      rw [← ih, ← hY]
      have h1 : (1 : ℝ) - 1 = 0 := sub_self 1
      rw [h1, zero_add]
      calc β * ComputeAugmentedProduction.rentC A α 0
              (policyWealth A α 0 β 1 K0 (fun _ => 1) (fun _ => 1) t) 1 1
            * policyWealth A α 0 β 1 K0 (fun _ => 1) (fun _ => 1) t
          = β * (ComputeAugmentedProduction.rentC A α 0
              (policyWealth A α 0 β 1 K0 (fun _ => 1) (fun _ => 1) t) 1 1
            * policyWealth A α 0 β 1 K0 (fun _ => 1) (fun _ => 1) t) := by ring
        _ = α * β * ComputeAugmentedProduction.Y A α 0
              (policyWealth A α 0 β 1 K0 (fun _ => 1) (fun _ => 1) t) 1 1 := by
            rw [hrK]; ring
  refine ⟨hpath t, ?_⟩
  rw [hpath (t + 1)]
  exact JointHouseholdSaving.law (A := A) (α := α) (β := β) (K0 := K0) t

/-- **Stationary saving funds replacement, or the state is not stationary.**
With saving at the pinned stationary share of output and goods replacement
`δ * K` as the goods investment line, the compute replacement bill is
fundable from stationary saving plus retained cash exactly when it fits
what remains after goods replacement (Stage 1173
`replacement_funded_iff`). -/
theorem saving_funds_replacement {Kc I δw δr δo : ℕ → ℝ}
    {α β δ K Y q retained : ℝ} (t : ℕ)
    (hsav : 0 ≤ LabourConverge.sstar α β δ * Y) (hret : 0 ≤ retained) :
    FirmComputeInvestmentFunding.Fundable
        (LabourConverge.sstar α β δ * Y) retained (δ * K)
        (q * ComputeReplacementPolicy.required Kc δw δr δo t)
      ↔ q * ComputeReplacementPolicy.required Kc δw δr δo t + δ * K
        ≤ LabourConverge.sstar α β δ * Y + retained := by
  have h := (FirmComputeInvestmentFunding.replacement_funded_iff
    (Kc := Kc) (I := I) (δw := δw) (δr := δr) (δo := δo) (q := q)
    (savings := LabourConverge.sstar α β δ * Y) (retained := retained)
    (invGoods := δ * K) t hsav hret).1
  rw [h]
  constructor <;> intro hh <;> linarith

/-- **NEGATIVE: a fixed share is suboptimal off the policy.** Imposing any
share `s` different from the policy share violates the saving rule by the
signed margin `(s - share) * Y`. In particular the full-depreciation share
`α * β` over-saves at every state with `K / Y > 0` when `δ < 1`: partial
depreciation needs less saving than Stage 1130's fixed share, because part
of the stock survives. -/
theorem fixed_share_suboptimal {A α γ s β δ K L C : ℝ}
    (_hβ : 0 < β) (hβ1 : β < 1) (hδ1 : δ < 1) (hA : 0 < A)
    (hK : 0 < K) (hL : 0 < L) (hC : 0 < C) :
    (s * ComputeAugmentedProduction.Y A α γ K L C + (1 - δ) * K
        - β * grossReturn A α γ δ K L C * K
      = (s - saveShare α β δ K (ComputeAugmentedProduction.Y A α γ K L C))
        * ComputeAugmentedProduction.Y A α γ K L C)
    ∧ (s ≠ saveShare α β δ K (ComputeAugmentedProduction.Y A α γ K L C)
      → s * ComputeAugmentedProduction.Y A α γ K L C + (1 - δ) * K
        ≠ β * grossReturn A α γ δ K L C * K)
    ∧ saveShare α β δ K (ComputeAugmentedProduction.Y A α γ K L C) < α * β := by
  have hY := ComputeAugmentedProduction.output_pos A α γ K L C hA hK hL hC
  have hrK : ComputeAugmentedProduction.rentC A α γ K L C * K
      = α * ComputeAugmentedProduction.Y A α γ K L C :=
    (ComputeAugmentedProduction.factor_shares A α γ K L C hK hL hC).1
  have hmargin : s * ComputeAugmentedProduction.Y A α γ K L C + (1 - δ) * K
        - β * grossReturn A α γ δ K L C * K
      = (s - saveShare α β δ K (ComputeAugmentedProduction.Y A α γ K L C))
        * ComputeAugmentedProduction.Y A α γ K L C := by
    unfold grossReturn saveShare
    field_simp
    linear_combination (-β) * hrK
  refine ⟨hmargin, fun hs heq => ?_, ?_⟩
  · have h0 : (s - saveShare α β δ K
        (ComputeAugmentedProduction.Y A α γ K L C))
        * ComputeAugmentedProduction.Y A α γ K L C = 0 := by
      rw [← hmargin, heq, sub_self]
    have := (mul_eq_zero.mp h0).resolve_right hY.ne'
    exact hs (by linarith [this])
  · unfold saveShare
    have hpos : 0 < (1 - β) * (1 - δ) * K
        / ComputeAugmentedProduction.Y A α γ K L C :=
      div_pos (mul_pos (mul_pos (by linarith) (by linarith)) hK) hY
    linarith

end PartialDepreciationHouseholdSaving

#print axioms PartialDepreciationHouseholdSaving.grossReturn_pos
#print axioms PartialDepreciationHouseholdSaving.euler_partial
#print axioms PartialDepreciationHouseholdSaving.wealth_eq_polW
#print axioms PartialDepreciationHouseholdSaving.policy_optimal_partial
#print axioms PartialDepreciationHouseholdSaving.saving_share_partial
#print axioms PartialDepreciationHouseholdSaving.policy_not_constant
#print axioms PartialDepreciationHouseholdSaving.stationary_share
#print axioms PartialDepreciationHouseholdSaving.full_depreciation_recovers_1130
#print axioms PartialDepreciationHouseholdSaving.saving_funds_replacement
#print axioms PartialDepreciationHouseholdSaving.fixed_share_suboptimal
