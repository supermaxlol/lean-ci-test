/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import ConstrainedShares
import VotedOwnership
import UnequalPatienceComputeGE
import PatienceConverge
import LabourTransition
import GovernanceWelfare
import ConstrainedWelfare
import ZeroCapitalExit
import LeviesAndInheritance

/-!
# Floor design costs (Stage 1286)

Stage 1285 corrected the existence question for the issuance grant
floor: interior stationary shares exist under equal patience or an
active grant leg (`γ > 0`, `lam < 1`), and the floor never literally
binds at an interior split. This stage prices that floor. The answer
is channel-specific, and two of the three channels are NEGATIVEs.

**Supplied:** the patience profile `β`, constant `(γ, lam)`, the
dividend pool, and two normative/identifying choices, labelled as
such wherever they are used. First, there is no patience-weighted
welfare object in the base, so `patienceWelfare` below is a supplied
criterion (`∑ i, log (y + x i * T) / (1 - β i)`), not a derived one;
cross-`β` welfare scale is a modelling choice (Stage 914's honesty
pattern). Second, identifying the aggregate saving share with
`aggPatience β ss` is **not derived**: heterogeneous general
equilibrium does not give it, Stage 1249 left the weights
identification as a modelling choice, and the `ks` form is a
representative-agent object. Every output statement therefore
carries the identification as a named hypothesis. **Derived:** the
signs, gaps and incidence below.

* `aggPatience_lt_of_interior`, `floor_lowers_aggPatience`: at the
  unique interior stationary split under an active grant leg, with a
  uniquely most patient type `i`, aggregate patience is strictly
  below `β i`, while at the concentration vertex it equals `β i`
  exactly. The gap is the whole content of the floor on the saving
  margin. Monotonicity of aggregate patience in `lam` is not in the
  base and is not asserted; endpoints only.
* `output_cost_conditional`: **conditional** on the supplied
  identification of the saving share with aggregate patience, the
  stationary capital intensity ratio against the concentration limit
  is the `(aggPatience β ss / β i) ^ (1 / (1 - α))` power form,
  strictly below one, while the consumption-share factor
  `(1 - aggPatience β ss) / (1 - β i)` is strictly above one. No
  unconditional output-cost claim is made.
* `no_output_cost_at_fixed_aggregates` (NEGATIVE): at a fixed
  dividend pool the floor is a zero-sum transfer — every simplex
  split pays out exactly the pool. Output cost exists only through
  the saving channel above, not from the grant leg itself.
* `welfare_sign_not_unambiguous` (NEGATIVE): at a fixed pool,
  utilitarian log welfare is strictly higher at the interior witness
  split than at the concentration vertex for every background
  `y > 0`, while patience-weighted welfare ranks them either way
  depending on background against pool. "What the floor costs in
  welfare" has no criterion-free answer, and Pareto does not rank
  full-payout rules (Stage 432).
* `incidence_signed`: who pays. The grant transfer (Stage 1026
  formula) is positive exactly for holders below the equal share,
  negative exactly above it, zero exactly at it, and sums to zero.
* `levy_alternative_incidence`: the same interiority is available
  from a positive levy at `lam = 1` (Stage 1261), with its own signed
  incidence and budget closure; floor-versus-levy comparison is only
  meaningful under a stated criterion.
* `floor_cost_witness`: the Stage 1285 Fin 2 split
  `β = ![1/2, 5/6]`, `ss = ![1/4, 3/4]` at `γ = 1/3`, `lam = 0`
  satisfies every hypothesis above: aggregate patience `3/4`, gap
  `1/12`, conditional output ratio `9/10` at `α = 1/2`,
  consumption-share factor `3/2`, consumption ratio `27/20` — output
  down, consumption up, same witness; neither leg is quoted alone.
* `floor_cost_regressions`: grant keeps lifetime value finite
  (Stage 914), full-payout Pareto (Stage 432), aggregate holdings
  clear after the grant (Stage 1260).

**Built on.** Stage 1181 (`UnequalPatienceComputeGE.aggPatience`,
`aggregate_saving_heterogeneous`), Stage 992
(`PatienceConverge.joint_converges`, `limit_floor`), Stage 1285
(witness split, corrected floor language), Stage 1026 (grant
transfer formula, transported), Stage 432
(`GovernanceWelfare.full_payout_pareto`), Stage 914
(`ConstrainedWelfare.grant_floor_value`), Stage 1260
(`ZeroCapitalExit.grant_exit_capital`), Stage 1261
(`LeviesAndInheritance.levy_interior_limit`, `levy_funds_grant`),
and the representative-agent `LabourTransition.ks` form.

**Status: PARTIAL.** Constant `(γ, lam)` throughout, as in Stage
1285; date-varying grant-regime convergence remains open. The output
cost is conditional on a supplied identification, the welfare
criterion is supplied, and monotonicity in `lam` is open. What is
proved is the gap, the conditional power form, the zero-sum
incidence, and the sign ambiguity.

**Not claimed.** Any unconditional output cost, any criterion-free
welfare ranking, floor-versus-levy superiority, or any number about
a real economy.
-/

open Finset Filter Topology

namespace FloorDesignCosts

variable {I : Type*} [Fintype I] [Nonempty I]

/-- **Supplied criterion, not derived.** Patience-weighted log
welfare of a split `x` of pool `T` over background `y`. The base
contains no such object; the cross-`β` scale `1 / (1 - β i)` is a
normative choice. -/
noncomputable def patienceWelfare (β : I → ℝ) (y T : ℝ) (x : I → ℝ) : ℝ :=
  ∑ i, Real.log (y + x i * T) / (1 - β i)

/-- Utilitarian log welfare of a split `x` of pool `T` over
background `y`, for comparison against the supplied criterion. -/
noncomputable def utilWelfare (y T : ℝ) (x : I → ℝ) : ℝ :=
  ∑ i, Real.log (y + x i * T)

/-- The grant transfer of Stage 1026, as a function of the
post-saving holdings `xs`: value `V0`, issue size `γ`, sold share
`lam`. Positive exactly below the equal share. -/
noncomputable def grantTransfer (γ lam V0 : ℝ) (xs : I → ℝ) (h : I) : ℝ :=
  V0 * (1 - lam) * γ * (1 + lam * γ) / (1 + γ) *
    (1 / (Fintype.card I : ℝ) - xs h)

omit [Nonempty I] in
/-- **Interior splits have aggregate patience strictly below the
maximum.** If every share is positive, some type is strictly less
patient than `i`, and no type is more patient than `i`, then
`aggPatience β ss < β i`. -/
theorem aggPatience_lt_of_interior {β ss : I → ℝ} {i : I}
    (hss : VotedOwnership.Simplex ss)
    (hpos : ∀ j, 0 < ss j)
    (hmax : ∀ j, β j ≤ β i)
    (hlt : ∃ j, β j < β i) :
    UnequalPatienceComputeGE.aggPatience β ss < β i := by
  obtain ⟨j, hj⟩ := hlt
  have hsum : (∑ k, β k * ss k) < ∑ k, β i * ss k :=
    Finset.sum_lt_sum
      (fun k _ => mul_le_mul_of_nonneg_right (hmax k) (hss.1 k))
      ⟨j, Finset.mem_univ j,
        mul_lt_mul_of_pos_right hj (hpos j)⟩
  have htot : (∑ k, β i * ss k) = β i := by
    rw [← Finset.mul_sum, hss.2, mul_one]
  unfold UnequalPatienceComputeGE.aggPatience
  rwa [htot] at hsum

open Classical in
/-- **The floor lowers aggregate patience, endpoints exact.** Under
an active grant leg (`γ > 0`, `0 ≤ lam < 1`) with a uniquely most
patient type `i`, the unique stationary split is interior and its
aggregate patience is strictly below `β i`, while aggregate
patience at the concentration vertex on `i` equals `β i` exactly
(Stage 1181). Monotonicity in `lam` is not claimed. -/
theorem floor_lowers_aggPatience {γ lam : ℝ} {β : I → ℝ} {i : I}
    (hγ : 0 < γ) (hl0 : 0 ≤ lam) (hl1 : lam < 1)
    (hβ : ∀ j, 0 < β j)
    (hmax : ∀ j, j ≠ i → β j < β i)
    (hlt : ∃ j, β j < β i) :
    ∃ ss : I → ℝ, VotedOwnership.Simplex ss ∧
      ConstrainedShares.stepK γ lam β ss = ss ∧
      (∀ j, 0 < ss j) ∧
      UnequalPatienceComputeGE.aggPatience β ss < β i ∧
      UnequalPatienceComputeGE.aggPatience β
          (fun j => if j = i then (1 : ℝ) else 0) = β i := by
  obtain ⟨ss, ⟨hss, hf, -⟩, -⟩ :=
    PatienceConverge.joint_converges (I := I) γ lam β hγ hl0 hl1 hβ
  have hpos : ∀ j, 0 < ss j := fun j =>
    lt_of_lt_of_le
      (PatienceConverge.limit_floor (I := I) γ lam β ss hγ hl0 hl1
        hβ hss hf j).1
      (PatienceConverge.limit_floor (I := I) γ lam β ss hγ hl0 hl1
        hβ hss hf j).2
  have hle : ∀ j, β j ≤ β i := fun j => by
    by_cases hji : j = i
    · rw [hji]
    · exact (hmax j hji).le
  refine ⟨ss, hss, hf, hpos,
    aggPatience_lt_of_interior hss hpos hle hlt, ?_⟩
  exact (UnequalPatienceComputeGE.aggregate_saving_heterogeneous
    (I := I) (β := β)).2.2.1 i

/-- **Conditional output cost.** Under the **supplied identification**
of the aggregate saving share with `s` (in use `s = aggPatience β ss`,
which heterogeneous equilibrium does not derive), the stationary
capital intensity ratio against saving share `b` is the power form
`(s / b) ^ (1 / (1 - α))`, strictly below one when `s < b`; the
consumption-share factor `(1 - s) / (1 - b)` is strictly above one
when additionally `b < 1`. Both legs are stated together. -/
theorem output_cost_conditional {A α δ s b : ℝ}
    (hA : 0 < A) (_hα0 : 0 < α) (hα1 : α < 1) (hδ : 0 < δ)
    (hs : 0 < s) (hsb : s < b) (hb1 : b < 1) :
    LabourTransition.ks A α s δ / LabourTransition.ks A α b δ
        = (s / b) ^ (1 / (1 - α)) ∧
      LabourTransition.ks A α s δ / LabourTransition.ks A α b δ < 1 ∧
      1 < (1 - s) / (1 - b) := by
  have hb : 0 < b := lt_trans hs hsb
  have hratio : LabourTransition.ks A α s δ
        / LabourTransition.ks A α b δ
      = (s / b) ^ (1 / (1 - α)) := by
    unfold LabourTransition.ks
    rw [← Real.div_rpow (by positivity) (by positivity)]
    congr 1
    field_simp
  refine ⟨hratio, ?_, ?_⟩
  · rw [hratio]
    exact Real.rpow_lt_one (div_nonneg hs.le hb.le)
      ((div_lt_one hb).2 hsb)
      (by positivity)
  · rw [lt_div_iff₀ (by linarith : (0 : ℝ) < 1 - b)]
    linarith

omit [Nonempty I] in
/-- **NEGATIVE: no output cost at fixed aggregates.** At a fixed pool
`T`, every simplex split pays out exactly `T`; the floor split and
the concentration vertex distribute the same aggregate. Any output
cost runs through the saving channel of
`output_cost_conditional`, not through the grant leg itself. -/
theorem no_output_cost_at_fixed_aggregates {T : ℝ}
    {x z : I → ℝ}
    (hx : VotedOwnership.Simplex x)
    (hz : VotedOwnership.Simplex z) :
    (∑ i, x i * T) = T ∧ (∑ i, z i * T) = T ∧
      (∑ i, x i * T) = ∑ i, z i * T := by
  have h1 : (∑ i, x i * T) = T := by
    rw [← Finset.sum_mul, hx.2, one_mul]
  have h2 : (∑ i, z i * T) = T := by
    rw [← Finset.sum_mul, hz.2, one_mul]
  exact ⟨h1, h2, by rw [h1, h2]⟩

/-- **NEGATIVE: the welfare sign is not unambiguous.** On the Stage
1285 witness (`β = ![1/2, 5/6]`, interior split `![1/4, 3/4]`,
vertex `![0, 1]`, pool `T = 1`): utilitarian log welfare is strictly
higher at the interior split for every background `y > 0`, while the
supplied patience-weighted criterion ranks the interior split
higher at `y = 1/10` and lower at `y = 1`. There is no
criterion-free welfare cost of the floor. -/
theorem welfare_sign_not_unambiguous :
    (∀ y : ℝ, 0 < y →
      utilWelfare y 1 ![0, 1] < utilWelfare y 1 ![1 / 4, 3 / 4]) ∧
    patienceWelfare ![1 / 2, 5 / 6] (1 / 10) 1 ![0, 1]
      < patienceWelfare ![1 / 2, 5 / 6] (1 / 10) 1 ![1 / 4, 3 / 4] ∧
    patienceWelfare ![1 / 2, 5 / 6] 1 1 ![1 / 4, 3 / 4]
      < patienceWelfare ![1 / 2, 5 / 6] 1 1 ![0, 1] := by
  have hutil : ∀ y : ℝ, 0 < y →
      utilWelfare y 1 ![0, 1] < utilWelfare y 1 ![1 / 4, 3 / 4] := by
    intro y hy
    have e1 : utilWelfare y 1 (![0, 1] : Fin 2 → ℝ)
        = Real.log y + Real.log (y + 1) := by
      unfold utilWelfare
      rw [Fin.sum_univ_two]
      norm_num
    have e2 : utilWelfare y 1 (![1 / 4, 3 / 4] : Fin 2 → ℝ)
        = Real.log (y + 1 / 4) + Real.log (y + 3 / 4) := by
      unfold utilWelfare
      rw [Fin.sum_univ_two]
      norm_num
    rw [e1, e2, ← Real.log_mul hy.ne' (by positivity),
      ← Real.log_mul (by positivity) (by positivity)]
    apply Real.log_lt_log (by positivity)
    nlinarith
  have hpat1 : patienceWelfare ![1 / 2, 5 / 6] (1 / 10) 1 ![0, 1]
      < patienceWelfare ![1 / 2, 5 / 6] (1 / 10) 1 ![1 / 4, 3 / 4] := by
    have e1 : patienceWelfare ![1 / 2, 5 / 6] (1 / 10) 1
          (![0, 1] : Fin 2 → ℝ)
        = 2 * Real.log (1 / 10) + 6 * Real.log (11 / 10) := by
      unfold patienceWelfare
      rw [Fin.sum_univ_two]
      norm_num
      ring
    have e2 : patienceWelfare ![1 / 2, 5 / 6] (1 / 10) 1
          (![1 / 4, 3 / 4] : Fin 2 → ℝ)
        = 2 * Real.log (7 / 20) + 6 * Real.log (17 / 20) := by
      unfold patienceWelfare
      rw [Fin.sum_univ_two]
      norm_num
      ring
    rw [e1, e2]
    have key : Real.log ((1 / 10 : ℝ) ^ 2 * (11 / 10) ^ 6)
        < Real.log ((7 / 20 : ℝ) ^ 2 * (17 / 20) ^ 6) :=
      Real.log_lt_log (by positivity) (by norm_num)
    rw [Real.log_mul (by norm_num) (by norm_num),
      Real.log_mul (by norm_num) (by norm_num),
      Real.log_pow, Real.log_pow, Real.log_pow, Real.log_pow] at key
    push_cast at key
    linarith
  have hpat2 : patienceWelfare ![1 / 2, 5 / 6] 1 1 ![1 / 4, 3 / 4]
      < patienceWelfare ![1 / 2, 5 / 6] 1 1 ![0, 1] := by
    have e1 : patienceWelfare ![1 / 2, 5 / 6] 1 1
          (![1 / 4, 3 / 4] : Fin 2 → ℝ)
        = 2 * Real.log (5 / 4) + 6 * Real.log (7 / 4) := by
      unfold patienceWelfare
      rw [Fin.sum_univ_two]
      norm_num
      ring
    have e2 : patienceWelfare ![1 / 2, 5 / 6] 1 1
          (![0, 1] : Fin 2 → ℝ)
        = 6 * Real.log 2 := by
      unfold patienceWelfare
      rw [Fin.sum_univ_two]
      norm_num
      ring
    rw [e1, e2]
    have key : Real.log ((5 / 4 : ℝ) ^ 2 * (7 / 4) ^ 6)
        < Real.log ((2 : ℝ) ^ 6) :=
      Real.log_lt_log (by positivity) (by norm_num)
    rw [Real.log_mul (by norm_num) (by norm_num),
      Real.log_pow, Real.log_pow, Real.log_pow] at key
    push_cast at key
    linarith
  exact ⟨hutil, hpat1, hpat2⟩

/-- **Incidence is signed and zero-sum.** With `V0 > 0`, `γ > 0`,
`0 ≤ lam < 1`, the grant transfer to `h` is positive exactly when
post-saving holdings are below the equal share, negative exactly
when above, zero exactly at it, and transfers sum to zero: holders
above the average pay for the floor. -/
theorem incidence_signed {γ lam V0 : ℝ} {xs : I → ℝ}
    (hγ : 0 < γ) (hl0 : 0 ≤ lam) (hl1 : lam < 1) (hV0 : 0 < V0)
    (hxs : VotedOwnership.Simplex xs) :
    (∀ h, 0 < grantTransfer γ lam V0 xs h
        ↔ xs h < 1 / (Fintype.card I : ℝ)) ∧
    (∀ h, grantTransfer γ lam V0 xs h < 0
        ↔ 1 / (Fintype.card I : ℝ) < xs h) ∧
    (∀ h, grantTransfer γ lam V0 xs h = 0
        ↔ xs h = 1 / (Fintype.card I : ℝ)) ∧
    (∑ h, grantTransfer γ lam V0 xs h) = 0 := by
  have hc : 0 < V0 * (1 - lam) * γ * (1 + lam * γ) / (1 + γ) := by
    apply div_pos _ (by linarith)
    exact mul_pos (mul_pos (mul_pos hV0 (by linarith)) hγ)
      (by nlinarith [mul_nonneg hl0 hγ.le])
  have hcard : (0 : ℝ) < (Fintype.card I : ℝ) :=
    VotedOwnership.card_pos_real
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, ?_⟩
  · unfold grantTransfer
    rw [mul_pos_iff_of_pos_left hc]
    exact sub_pos
  · unfold grantTransfer
    constructor
    · intro hlt
      by_contra hcon
      push Not at hcon
      have : 0 ≤ (1 / (Fintype.card I : ℝ) - xs h) := by linarith
      have := mul_nonneg hc.le this
      linarith
    · intro hlt
      have hneg : (1 / (Fintype.card I : ℝ) - xs h) < 0 := by
        linarith
      exact mul_neg_of_pos_of_neg hc hneg
  · unfold grantTransfer
    constructor
    · intro hzero
      have hsub : (1 / (Fintype.card I : ℝ) - xs h) = 0 := by
        rcases mul_eq_zero.mp hzero with h1 | h2
        · linarith [hc.ne']
        · exact h2
      linarith
    · intro heq
      rw [← heq]
      simp
  · unfold grantTransfer
    rw [← Finset.mul_sum]
    have hsum : (∑ h, (1 / (Fintype.card I : ℝ) - xs h)) = 0 := by
      rw [Finset.sum_sub_distrib, hxs.2]
      simp [Finset.sum_const, Finset.card_univ, hcard.ne']
    rw [hsum, mul_zero]

/-- **The levy alternative and its incidence.** A positive levy
gives an interior stationary split even at `lam = 1` (Stage 1261),
and levy revenue funds the equal-part grant exactly, with signed
net incidence `τ * (1 / card I - x i)` and aggregate holdings
preserved. Floor versus levy is a comparison under a stated
criterion, not a theorem of superiority either way. -/
theorem levy_alternative_incidence [DecidableEq I]
    {γi τ V : ℝ} {w x0 x : I → ℝ} {wmin wmax : ℝ}
    (hγi : 0 ≤ γi) (hτ0 : 0 < τ) (hτ1 : τ ≤ 1) (hV : 0 < V)
    (hwmin : ∀ i, wmin ≤ w i) (hwmax : ∀ i, w i ≤ wmax)
    (hwminpos : 0 < wmin)
    (hx0 : VotedOwnership.Simplex x0)
    (hx : VotedOwnership.Simplex x)
    (hγi' : 0 < γi) :
    (∃ xstar, VotedOwnership.Simplex xstar ∧
        LeviesAndInheritance.levySuccessor γi 1 w τ xstar = xstar ∧
        ∀ i, τ / (Fintype.card I : ℝ) ≤ xstar i) ∧
    (∑ i, LeviesAndInheritance.levyStep τ x i * V) = V ∧
    (∀ i, LeviesAndInheritance.levyStep τ x i - x i
        = τ * (1 / (Fintype.card I : ℝ) - x i)) := by
  have hlevy := LeviesAndInheritance.levy_interior_limit
    (I := I) (γi := γi) (lam := 1) (τ := τ) (w := w) (x0 := x0)
    (wmin := wmin) (wmax := wmax)
    hγi (by norm_num) (by norm_num) hτ0 hτ1 hwmin hwmax hwminpos hx0
  have hfund := LeviesAndInheritance.levy_funds_grant
    (I := I) (τ := τ) (V := V) (γi := γi) (lam := 0) (x := x)
    (j := Classical.arbitrary I)
    hτ0.le hτ1 hV hx hγi' (by norm_num)
  exact ⟨hlevy.2.2.1, hfund.2.1, hfund.2.2.1⟩

/-- **Non-vacuity witness.** The Stage 1285 Fin 2 split
`β = ![1/2, 5/6]`, `ss = ![1/4, 3/4]` is stationary at
`γ = 1/3`, `lam = 0`, interior, with aggregate patience `3/4` and
gap `1/12` below the most patient type. Under the supplied
identification at `α = 1/2`, the conditional output ratio is
`9/10`, the consumption-share factor is `3/2`, and the consumption
ratio is `27/20 > 1`: output down, consumption up, same witness.
The welfare sign flip of `welfare_sign_not_unambiguous` holds at
this split. -/
theorem floor_cost_witness :
    VotedOwnership.Simplex (![1 / 4, 3 / 4] : Fin 2 → ℝ) ∧
    (∀ i, 0 < (![1 / 4, 3 / 4] : Fin 2 → ℝ) i) ∧
    ConstrainedShares.stepK (1 / 3) 0 ![1 / 2, 5 / 6]
        ![1 / 4, 3 / 4] = ![1 / 4, 3 / 4] ∧
    UnequalPatienceComputeGE.aggPatience ![1 / 2, 5 / 6]
        ![1 / 4, 3 / 4] = 3 / 4 ∧
    (5 / 6 : ℝ) - UnequalPatienceComputeGE.aggPatience ![1 / 2, 5 / 6]
        ![1 / 4, 3 / 4] = 1 / 12 ∧
    ((3 / 4 : ℝ) / (5 / 6)) ^ ((1 / 2 : ℝ) / (1 - 1 / 2)) = 9 / 10 ∧
    (1 - (3 / 4 : ℝ)) / (1 - 5 / 6) = 3 / 2 ∧
    (3 / 2 : ℝ) * (9 / 10) = 27 / 20 ∧
    patienceWelfare ![1 / 2, 5 / 6] (1 / 10) 1 ![0, 1]
      < patienceWelfare ![1 / 2, 5 / 6] (1 / 10) 1 ![1 / 4, 3 / 4] ∧
    patienceWelfare ![1 / 2, 5 / 6] 1 1 ![1 / 4, 3 / 4]
      < patienceWelfare ![1 / 2, 5 / 6] 1 1 ![0, 1] := by
  refine ⟨⟨fun i => by fin_cases i <;> norm_num, by
      norm_num [Fin.sum_univ_two]⟩,
    fun i => by fin_cases i <;> norm_num,
    ?_, ?_, ?_, ?_, by norm_num, by norm_num,
    welfare_sign_not_unambiguous.2.1,
    welfare_sign_not_unambiguous.2.2⟩
  · funext i
    fin_cases i <;>
      norm_num [ConstrainedShares.stepK,
        ConstrainedShares.saveStep, VotedOwnership.issue,
        Fin.sum_univ_two]
  · unfold UnequalPatienceComputeGE.aggPatience
    norm_num [Fin.sum_univ_two]
  · unfold UnequalPatienceComputeGE.aggPatience
    norm_num [Fin.sum_univ_two]
  · have hexp : (1 / 2 : ℝ) / (1 - 1 / 2) = 1 := by norm_num
    rw [hexp, Real.rpow_one]
    norm_num

/-- **Regressions.** A positive grant keeps lifetime value finite
(Stage 914 `grant_floor_value`); every full-payout rule is Pareto
efficient, so Pareto does not rank floor against vertex (Stage 432
`full_payout_pareto`, identity utility form); aggregate holdings
clear exactly at aggregate capital after the grant (Stage 1260
`grant_exit_capital`). -/
theorem floor_cost_regressions [DecidableEq I]
    {β y T : ℝ} {b d d' : I → ℝ}
    (hβ0 : 0 ≤ β) (hβ1 : β < 1)
    (hd : ∑ i, d i = T) (hd' : ∑ i, d' i ≤ T)
    (hge : ∀ i, b i + d i ≤ b i + d' i)
    {γi lam : ℝ} (hγi : 0 < γi) (hl0 : 0 ≤ lam) (hl1 : lam < 1)
    {κ x : I → ℝ} (hκ : ∀ j, 0 < κ j)
    (hx : VotedOwnership.Simplex x) {i : I} (hi : x i = 0)
    {K : ℝ} (hK : 0 < K) :
    Summable (fun t : ℕ => β ^ t * Real.log y) ∧
    (∀ i, b i + d' i = b i + d i) ∧
    (∑ j, ZeroCapitalExit.holdings
        (ConstrainedShares.stepK γi lam κ x) K j) = K := by
  refine ⟨ConstrainedWelfare.grant_floor_value β y hβ0 hβ1, ?_, ?_⟩
  · have h := GovernanceWelfare.full_payout_pareto
      (H := I) (fun z : ℝ => z) strictMono_id b d d' hd hd'
      (fun i => hge i)
    exact h
  · exact (ZeroCapitalExit.grant_exit_capital (I := I) γi lam hγi
      hl0 hl1 κ x hκ hx i hi K hK).2.1

end FloorDesignCosts

#print axioms FloorDesignCosts.patienceWelfare
#print axioms FloorDesignCosts.utilWelfare
#print axioms FloorDesignCosts.grantTransfer
#print axioms FloorDesignCosts.aggPatience_lt_of_interior
#print axioms FloorDesignCosts.floor_lowers_aggPatience
#print axioms FloorDesignCosts.output_cost_conditional
#print axioms FloorDesignCosts.no_output_cost_at_fixed_aggregates
#print axioms FloorDesignCosts.welfare_sign_not_unambiguous
#print axioms FloorDesignCosts.incidence_signed
#print axioms FloorDesignCosts.levy_alternative_incidence
#print axioms FloorDesignCosts.floor_cost_witness
#print axioms FloorDesignCosts.floor_cost_regressions
