/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
Parts adapted from LeanEconomics (https://github.com/LeanEconomics/LeanEconomics), Apache License 2.0.
-/
import Mathlib
import HorizonOptimal
import RamseyUnique

/-!
# The infinite-horizon optimum satisfies the Bellman equation at every date (Stage 1021)

Setting of Stage 1020's `HorizonOptimal.Model`: resources `f(K) = A K^α + (1-δ)K`,
`0 ≤ α < 1`, `A > 0`, `0 < δ ≤ 1`, `K_0 ≥ 0`, `0 ≤ β < 1`, bounded continuous `u`, state space
`[0, M]`, value function `V` (the unique sup-norm fixed point of the Bellman operator) and
optimal policy correspondence `policy`. Infinite plans and their value
`Σ_t β^t u(f(k_t) - k_{t+1})` are those of Stage 996 (`feasibleInf`, `valueInf`).

**`V` is the infinite-horizon value.**

* `summable_term`, `tendsto_partial`: the value of any plan is the limit of its partial sums.
* `plan_mem`: plans from a start in `[0, M]` stay in `[0, M]`.
* `valueInf_le_V`: no plan from `k` is worth more than `V(k)` (each partial sum is a
  horizon-`T` value, which is at most `V_T(k) → V(k)`).
* `value_of_bellman_path`: a path along which `V(k_t) = u(c_t) + β V(k_{t+1})` at every date
  is worth `V(k_0)` (telescoping, with `β^T V(k_T) → 0`).
* `polPath_feasible`, `polPath_bellman`, `V_isGreatest`: following a selection from the policy
  correspondence is feasible and attains `V(k)`; so `V(k) = max` over infinite plans from `k`.
* `opt_value`: every optimal plan from `k` has value `V(k)`.
* `follows_policy_optimal`: **sufficiency**: a plan whose next capital is in the policy
  correspondence at every date is optimal.

**The principle of optimality** (needs `β > 0`; with `β = 0` an optimal plan is unrestricted
after date 1).

* `shift_feasible`, `valueInf_shift`: the plan from date `t` on is a plan from `k_t`, and
  `value(from t) = u(c_t) + β value(from t+1)`.
* `tail_value`: for an optimal plan, the plan from every date `t` on is optimal from `k_t`:
  its value is `V(k_t)`.
* `bellman_every_date`: an optimal plan of Stage 996 satisfies
  `V(k_t) = u(f(k_t) - k_{t+1}) + β V(k_{t+1})` and `k_{t+1} ∈ policy(k_t)` **at every date**.
* `exists_optimal_bellman`: Stage 996's optimum from `K_0` exists, has value `V(K_0)`, and
  satisfies the Bellman equation at every date.
* `horizon_to_infinite`: **the horizon-`T` optimal values of Stage 995 from `K_0` converge to
  the optimal value of Stage 996**, with `|V_T(K_0) - Σ β^t u(c*_t)| ≤ β^T ‖u‖ / (1 - β)`.

**Strictly concave, nondecreasing utility on `[0, M]`** (`StrictConcaveOn ℝ [0, M] u`,
`MonotoneOn u [0, M]`; only values on `[0, M]` matter, and a bounded `u` cannot be strictly
concave on all of `ℝ`).

* `bellman_midConc`, `iterate_midConc`, `V_midConc`: the Bellman operator preserves midpoint
  concavity (mixing two optimal choices is feasible at the mixed state, by concavity of `f`,
  Stage 998's `fK_mid`), so `V` is midpoint concave.
* `policy_unique`, `policy_singleton`: the optimal choice is unique (Stage 998's averaging
  argument at one date): `policy(k) = {g(k)}`.
* `pol_continuous`: **the optimal policy function `g : [0, M] → ℝ` is continuous** (Berge's
  upper hemicontinuity plus single-valuedness).
* `optimal_follows_pol`, `optimal_unique`: with `β > 0`, every optimal plan satisfies
  `k_{t+1} = g(k_t)`, so **the infinite-horizon optimum is unique**.
* `hypotheses_consistent`: a model (`α = 1/2`, `A = δ = K_0 = 1`, `β = 1/2`,
  `u(c) = -(c - 2)^2` on `[0, 1]`, clamped outside) satisfies all of these hypotheses.

**For the integrated economy.** For a representative household (planner) with bounded
continuous utility, saving is chosen optimally: next period's capital is `k_{t+1} = g(k_t)`, a
continuous function of current capital, rather than the constant share `s Y_t` assumed in
Stages 1014-1016 and in 1020's `HorizonLimit` and 1021's `InfiniteEquilibrium`. This module
does not decentralise `g` into prices, does not combine it with the endogenous labour and
share dynamics of those stages, and does not show that `g(k)/f(k)` is constant (it is not, in
general).

Status: **PROVED** (bounded continuous `u`, `0 ≤ β < 1`; the date-by-date results need
`β > 0`; the policy results need `u` strictly concave and nondecreasing on `[0, M]`).

**Not claimed here.** Log utility, or any utility unbounded on `[0, M]`: open. Interiority,
an Euler equation or a transversality condition for the infinite optimum. Monotonicity of `g`,
convergence of the optimal path to a steady state, or a decentralised equilibrium built on `g`.
Convergence of the finite-horizon optimal plans (only values).
-/

noncomputable section
open scoped BigOperators
open Set Filter Topology BoundedContinuousFunction

namespace InfiniteOptimal
open RamseyConcave RamseyFinite RamseyBounded HorizonOptimal HorizonOptimal.Model

variable (P : Model)

/-! ## Infinite plans and partial sums -/

/-- The date-`t` discounted utility of an infinite plan. -/
def term (p : ℕ → ℝ) (t : ℕ) : ℝ := P.β ^ t * P.u (fK P.α P.A P.δ (p t) - p (t + 1))

theorem summable_term (p : ℕ → ℝ) : Summable (term P p) := by
  refine Summable.of_norm_bounded
    ((summable_geometric_of_lt_one P.hβ0 P.hβ1).mul_right ‖P.u‖) fun t => ?_
  rw [term, Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg P.hβ0 t)]
  exact mul_le_mul_of_nonneg_left
    (by simpa [Real.norm_eq_abs] using P.u.norm_coe_le_norm _) (pow_nonneg P.hβ0 t)

theorem valueInf_eq (p : ℕ → ℝ) :
    valueInf P.α P.A P.δ P.β P.u p = ∑' t, term P p t := rfl

theorem tendsto_partial (p : ℕ → ℝ) :
    Tendsto (fun T => ∑ t ∈ Finset.range T, term P p t) atTop
      (𝓝 (valueInf P.α P.A P.δ P.β P.u p)) :=
  (summable_term P p).hasSum.tendsto_sum_nat

/-- Every infinite plan from a start in `[0, M]` stays in `[0, M]`. -/
theorem plan_mem {k : ℝ} (hk : k ∈ Set.Icc (0 : ℝ) P.M) {p : ℕ → ℝ}
    (hp : p ∈ feasibleInf P.α P.A P.δ k) (t : ℕ) : p t ∈ Set.Icc (0 : ℝ) P.M := by
  induction t with
  | zero => rw [hp.1]; exact hk
  | succ t ih => exact ⟨(hp.2 t).1, (hp.2 t).2.trans (P.fK_le ⟨p t, ih⟩)⟩

theorem restrict_feasible {k : ℝ} {p : ℕ → ℝ} (hp : p ∈ feasibleInf P.α P.A P.δ k) (T : ℕ) :
    (fun i : Fin (T + 1) => p i) ∈ feasible P.α P.A P.δ k T :=
  ⟨hp.1, fun t => hp.2 t⟩

theorem value_restrict (p : ℕ → ℝ) (T : ℕ) :
    value P.α P.A P.δ P.β P.u T (fun i : Fin (T + 1) => p i) =
      ∑ t ∈ Finset.range T, term P p t :=
  Fin.sum_univ_eq_sum_range (fun t => P.β ^ t * P.u (fK P.α P.A P.δ (p t) - p (t + 1))) T

theorem tendsto_eval (k : P.St) :
    Tendsto (fun T => (P.bellman^[T] 0) k) atTop (𝓝 (P.V k)) :=
  ((continuous_eval_const k).tendsto _).comp P.tendsto_horizon

/-- **No infinite plan beats the value function.** -/
theorem valueInf_le_V (k : P.St) {p : ℕ → ℝ} (hp : p ∈ feasibleInf P.α P.A P.δ k) :
    valueInf P.α P.A P.δ P.β P.u p ≤ P.V k := by
  refine le_of_tendsto_of_tendsto' (tendsto_partial P p) (tendsto_eval P k) fun T => ?_
  rw [← value_restrict P p T]
  exact (P.iterate_isGreatest T k).2 ⟨_, restrict_feasible P hp T, rfl⟩

/-- A path along which the Bellman equation holds with equality collects `V` of its start. -/
theorem value_of_bellman_path (x : ℕ → P.St)
    (hx : ∀ t, P.V (x t) =
      P.u (fK P.α P.A P.δ (x t) - x (t + 1)) + P.β * P.V (x (t + 1))) :
    valueInf P.α P.A P.δ P.β P.u (fun t => x t) = P.V (x 0) := by
  have htel : ∀ T : ℕ, P.V (x 0) =
      ∑ t ∈ Finset.range T, term P (fun t => x t) t + P.β ^ T * P.V (x T) := by
    intro T
    induction T with
    | zero => simp
    | succ T ih =>
      rw [Finset.sum_range_succ, ih, hx T]
      unfold term
      ring
  have hlim : Tendsto (fun T => P.β ^ T * P.V (x T)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun T : ℕ => P.β ^ T * ‖P.V‖) atTop (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one P.hβ0 P.hβ1).mul_const ‖P.V‖
    refine squeeze_zero_norm (fun T => ?_) h1
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg P.hβ0 T)]
    exact mul_le_mul_of_nonneg_left
      (by simpa [Real.norm_eq_abs] using P.V.norm_coe_le_norm (x T)) (pow_nonneg P.hβ0 T)
  have e : (fun T => ∑ t ∈ Finset.range T, term P (fun t => x t) t) =
      fun T => P.V (x 0) - P.β ^ T * P.V (x T) := by
    funext T
    exact eq_sub_of_add_eq (htel T).symm
  have hS : Tendsto (fun T => ∑ t ∈ Finset.range T, term P (fun t => x t) t) atTop
      (𝓝 (P.V (x 0))) := by
    rw [e]
    simpa using (tendsto_const_nhds (x := P.V (x 0))).sub hlim
  exact tendsto_nhds_unique (tendsto_partial P _) hS

/-! ## Following the optimal policy -/

/-- A selection from the optimal policy correspondence. -/
def pol (k : P.St) : ℝ := (P.policy_nonempty k).some

theorem pol_mem (k : P.St) : pol P k ∈ P.policy k := (P.policy_nonempty k).some_mem

/-- The selection as a map of the state space. -/
def polSt (k : P.St) : P.St := ⟨pol P k, P.Γ_sub (pol_mem P k).1⟩

/-- The path that follows the selection from `k`. -/
def polPath (k : P.St) (t : ℕ) : P.St := (polSt P)^[t] k

theorem polPath_feasible (k : P.St) :
    (fun t => (polPath P k t : ℝ)) ∈ feasibleInf P.α P.A P.δ k := by
  refine ⟨rfl, fun t => ?_⟩
  show 0 ≤ ((polSt P)^[t + 1] k : ℝ) ∧ ((polSt P)^[t + 1] k : ℝ) ≤ fK P.α P.A P.δ ((polSt P)^[t] k)
  rw [Function.iterate_succ_apply']
  exact (pol_mem P _).1

theorem polPath_bellman (k : P.St) (t : ℕ) :
    P.V (polPath P k t) = P.u (fK P.α P.A P.δ (polPath P k t) - polPath P k (t + 1)) +
      P.β * P.V (polPath P k (t + 1)) := by
  have h := ((P.mem_policy_iff _ _).1 (pol_mem P (polPath P k t))).2
  rw [P.obj_of_mem _ _ (P.Γ_sub (pol_mem P (polPath P k t)).1)] at h
  have e : polPath P k (t + 1) = polSt P (polPath P k t) := by
    simp only [polPath]
    rw [Function.iterate_succ_apply']
  rw [e]
  exact h.symm

/-- **The value function is the infinite-horizon value**, attained by following the policy. -/
theorem V_isGreatest (k : P.St) :
    IsGreatest (valueInf P.α P.A P.δ P.β P.u '' feasibleInf P.α P.A P.δ k) (P.V k) := by
  refine ⟨⟨_, polPath_feasible P k, ?_⟩, ?_⟩
  · exact value_of_bellman_path P (polPath P k) (polPath_bellman P k)
  · rintro _ ⟨p, hp, rfl⟩
    exact valueInf_le_V P k hp

/-- **An optimal infinite plan has value `V(k)`.** -/
theorem opt_value (k : P.St) {p : ℕ → ℝ} (hp : p ∈ feasibleInf P.α P.A P.δ k)
    (hopt : ∀ q ∈ feasibleInf P.α P.A P.δ k,
      valueInf P.α P.A P.δ P.β P.u q ≤ valueInf P.α P.A P.δ P.β P.u p) :
    valueInf P.α P.A P.δ P.β P.u p = P.V k := by
  refine le_antisymm (valueInf_le_V P k hp) ?_
  obtain ⟨⟨q, hq, hqv⟩, -⟩ := V_isGreatest P k
  rw [← hqv]
  exact hopt q hq

/-- **Sufficiency:** a plan that chooses from the policy correspondence at every date is
optimal. -/
theorem follows_policy_optimal (k : P.St) {p : ℕ → ℝ} (hp : p ∈ feasibleInf P.α P.A P.δ k)
    (hpol : ∀ t, p (t + 1) ∈ P.policy (P.proj (p t))) :
    ∀ q ∈ feasibleInf P.α P.A P.δ k,
      valueInf P.α P.A P.δ P.β P.u q ≤ valueInf P.α P.A P.δ P.β P.u p := by
  have hmem := plan_mem P k.2 hp
  let x : ℕ → P.St := fun t => ⟨p t, hmem t⟩
  have hx : ∀ t, P.V (x t) =
      P.u (fK P.α P.A P.δ (x t) - x (t + 1)) + P.β * P.V (x (t + 1)) := by
    intro t
    have h := ((P.mem_policy_iff _ _).1 (hpol t)).2
    rw [P.proj_of_mem (hmem t), P.obj_of_mem _ _ (hmem (t + 1))] at h
    exact h.symm
  have hv : valueInf P.α P.A P.δ P.β P.u p = P.V k := by
    have := value_of_bellman_path P x hx
    have e0 : x 0 = k := Subtype.ext hp.1
    rw [e0] at this
    exact this
  intro q hq
  rw [hv]
  exact valueInf_le_V P k hq

/-! ## The principle of optimality -/

/-- The plan from date `t` on. -/
def shift (p : ℕ → ℝ) (t : ℕ) : ℕ → ℝ := fun s => p (s + t)

theorem shift_feasible {k : ℝ} {p : ℕ → ℝ} (hp : p ∈ feasibleInf P.α P.A P.δ k) (t : ℕ) :
    shift p t ∈ feasibleInf P.α P.A P.δ (p t) := by
  refine ⟨by simp [shift], fun s => ?_⟩
  show 0 ≤ p (s + 1 + t) ∧ p (s + 1 + t) ≤ fK P.α P.A P.δ (p (s + t))
  rw [show s + 1 + t = s + t + 1 by omega]
  exact hp.2 (s + t)

theorem valueInf_shift (p : ℕ → ℝ) (t : ℕ) :
    valueInf P.α P.A P.δ P.β P.u (shift p t) =
      P.u (fK P.α P.A P.δ (p t) - p (t + 1)) +
        P.β * valueInf P.α P.A P.δ P.β P.u (shift p (t + 1)) := by
  rw [valueInf_eq, valueInf_eq, (summable_term P _).tsum_eq_zero_add, ← tsum_mul_left]
  congr 1
  · simp [term, shift, Nat.add_comm 1 t]
  · congr 1
    funext s
    simp only [term, shift, pow_succ]
    rw [show s + 1 + t = s + (t + 1) by omega, show s + 1 + 1 + t = s + 1 + (t + 1) by omega]
    ring

/-- **From every date on, an optimal plan is optimal** (needs `β > 0`). -/
theorem tail_value (hβ : 0 < P.β) (k : P.St) {p : ℕ → ℝ}
    (hp : p ∈ feasibleInf P.α P.A P.δ k)
    (hopt : ∀ q ∈ feasibleInf P.α P.A P.δ k,
      valueInf P.α P.A P.δ P.β P.u q ≤ valueInf P.α P.A P.δ P.β P.u p) (t : ℕ) :
    valueInf P.α P.A P.δ P.β P.u (shift p t) = P.V (P.proj (p t)) := by
  have hmem := plan_mem P k.2 hp
  induction t with
  | zero =>
    have e : shift p 0 = p := by
      funext s
      simp [shift]
    have e2 : P.proj (p 0) = k := by
      rw [P.proj_of_mem (hmem 0)]
      exact Subtype.ext hp.1
    rw [e, e2]
    exact opt_value P k hp hopt
  | succ t ih =>
    have hrec := valueInf_shift P p t
    have e1 : P.proj (p t) = ⟨p t, hmem t⟩ := P.proj_of_mem (hmem t)
    have e2 : P.proj (p (t + 1)) = ⟨p (t + 1), hmem (t + 1)⟩ := P.proj_of_mem (hmem (t + 1))
    have hΓ : p (t + 1) ∈ P.Γ ⟨p t, hmem t⟩ := hp.2 t
    have h1 := valueInf_le_V P ⟨p (t + 1), hmem (t + 1)⟩ (shift_feasible P hp (t + 1))
    have h2 := P.V_ge ⟨p t, hmem t⟩ hΓ
    rw [P.obj_of_mem _ _ (hmem (t + 1))] at h2
    rw [e1] at ih
    rw [e2]
    have h3 : P.β * P.V ⟨p (t + 1), hmem (t + 1)⟩ ≤
        P.β * valueInf P.α P.A P.δ P.β P.u (shift p (t + 1)) := by
      have h4 : fK P.α P.A P.δ (((⟨p t, hmem t⟩ : P.St)) : ℝ) = fK P.α P.A P.δ (p t) := rfl
      rw [h4] at h2
      linarith
    exact le_antisymm h1 (le_of_mul_le_mul_left h3 hβ)

/-- **The principle of optimality.** With `β > 0`, an optimal infinite plan of Stage 996
satisfies the Bellman equation at every date, and its next capital stock is in the optimal
policy correspondence at every date. -/
theorem bellman_every_date (hβ : 0 < P.β) (k : P.St) {p : ℕ → ℝ}
    (hp : p ∈ feasibleInf P.α P.A P.δ k)
    (hopt : ∀ q ∈ feasibleInf P.α P.A P.δ k,
      valueInf P.α P.A P.δ P.β P.u q ≤ valueInf P.α P.A P.δ P.β P.u p) (t : ℕ) :
    P.V (P.proj (p t)) = P.u (fK P.α P.A P.δ (p t) - p (t + 1)) + P.β * P.V (P.proj (p (t + 1)))
      ∧ p (t + 1) ∈ P.policy (P.proj (p t)) := by
  have hmem := plan_mem P k.2 hp
  have h0 := tail_value P hβ k hp hopt t
  have h1 := tail_value P hβ k hp hopt (t + 1)
  have hrec := valueInf_shift P p t
  have heq : P.V (P.proj (p t)) =
      P.u (fK P.α P.A P.δ (p t) - p (t + 1)) + P.β * P.V (P.proj (p (t + 1))) := by
    rw [← h0, ← h1, hrec]
  refine ⟨heq, (P.mem_policy_iff _ _).2 ⟨?_, ?_⟩⟩
  · rw [P.proj_of_mem (hmem t)]
    exact hp.2 t
  · rw [heq, obj, P.proj_of_mem (hmem t)]

/-- The infinite-horizon optimum of Stage 996 from `K_0` exists and satisfies the Bellman
equation at every date. -/
theorem exists_optimal_bellman (hβ : 0 < P.β) :
    ∃ p ∈ feasibleInf P.α P.A P.δ P.K0,
      (∀ q ∈ feasibleInf P.α P.A P.δ P.K0,
        valueInf P.α P.A P.δ P.β P.u q ≤ valueInf P.α P.A P.δ P.β P.u p) ∧
      valueInf P.α P.A P.δ P.β P.u p = P.V (P.proj P.K0) ∧
      ∀ t, P.V (P.proj (p t)) =
          P.u (fK P.α P.A P.δ (p t) - p (t + 1)) + P.β * P.V (P.proj (p (t + 1))) ∧
        p (t + 1) ∈ P.policy (P.proj (p t)) := by
  have hK : P.K0 ∈ Set.Icc (0 : ℝ) P.M := ⟨P.hK0, le_max_left _ _⟩
  obtain ⟨p, hp, hopt⟩ := exists_optimal_inf P.α P.A P.δ P.β P.K0 ‖P.u‖ P.u P.u.continuous
    (fun c => by simpa [Real.norm_eq_abs] using P.u.norm_coe_le_norm c) P.hβ0 P.hβ1 P.hα0
    P.hα1 P.hA P.hδ P.hδ1 P.hK0
  have e : P.proj P.K0 = ⟨P.K0, hK⟩ := P.proj_of_mem hK
  refine ⟨p, hp, hopt, ?_, fun t => ?_⟩
  · rw [e]
    exact opt_value P ⟨P.K0, hK⟩ hp hopt
  · exact bellman_every_date P hβ ⟨P.K0, hK⟩ hp hopt t

/-- **Finite horizons converge to the infinite-horizon optimum (values).** The horizon-`T`
optimal values of Stage 995 from `K_0` converge to the optimal value of Stage 996, with
`|V_T(K_0) - Σ β^t u(c*_t)| ≤ β^T ‖u‖ / (1 - β)`. -/
theorem horizon_to_infinite {p : ℕ → ℝ} (hp : p ∈ feasibleInf P.α P.A P.δ P.K0)
    (hopt : ∀ q ∈ feasibleInf P.α P.A P.δ P.K0,
      valueInf P.α P.A P.δ P.β P.u q ≤ valueInf P.α P.A P.δ P.β P.u p) :
    Tendsto (fun T => P.horizonValue T (P.proj P.K0)) atTop
        (𝓝 (valueInf P.α P.A P.δ P.β P.u p)) ∧
      ∀ T, |P.horizonValue T (P.proj P.K0) - valueInf P.α P.A P.δ P.β P.u p| ≤
        P.β ^ T * ‖P.u‖ / (1 - P.β) := by
  have hK : P.K0 ∈ Set.Icc (0 : ℝ) P.M := ⟨P.hK0, le_max_left _ _⟩
  have e : P.proj P.K0 = ⟨P.K0, hK⟩ := P.proj_of_mem hK
  have hv : valueInf P.α P.A P.δ P.β P.u p = P.V (P.proj P.K0) := by
    rw [e]
    exact opt_value P ⟨P.K0, hK⟩ hp hopt
  rw [hv]
  refine ⟨?_, fun T => P.horizon_rate T _⟩
  have h := tendsto_eval P (P.proj P.K0)
  refine h.congr fun T => ?_
  exact (P.horizonValue_eq T _).symm

/-! ## Strictly concave increasing utility: a single-valued continuous policy -/

/-- Midpoint concavity of a value function on `[0, M]`. -/
def MidConc (v : P.St →ᵇ ℝ) : Prop :=
  ∀ x y : P.St, (v x + v y) / 2 ≤ v (P.proj (((x : ℝ) + y) / 2))

theorem mid_mem {a b : ℝ} (ha : a ∈ Set.Icc (0 : ℝ) P.M) (hb : b ∈ Set.Icc (0 : ℝ) P.M) :
    (a + b) / 2 ∈ Set.Icc (0 : ℝ) P.M :=
  ⟨by linarith [ha.1, hb.1], by linarith [ha.2, hb.2]⟩

theorem u_mid (hconc : StrictConcaveOn ℝ (Set.Icc 0 P.M) P.u) {a b : ℝ}
    (ha : a ∈ Set.Icc (0 : ℝ) P.M) (hb : b ∈ Set.Icc (0 : ℝ) P.M) :
    (P.u a + P.u b) / 2 ≤ P.u ((a + b) / 2) := by
  have h := hconc.concaveOn.2 ha hb (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  simp only [smul_eq_mul] at h
  have e : 1 / 2 * a + 1 / 2 * b = (a + b) / 2 := by ring
  rw [e] at h
  linarith

theorem u_mid_lt (hconc : StrictConcaveOn ℝ (Set.Icc 0 P.M) P.u) {a b : ℝ}
    (ha : a ∈ Set.Icc (0 : ℝ) P.M) (hb : b ∈ Set.Icc (0 : ℝ) P.M) (hab : a ≠ b) :
    (P.u a + P.u b) / 2 < P.u ((a + b) / 2) := by
  have h := hconc.2 ha hb hab (by norm_num : (0 : ℝ) < 1 / 2)
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
  simp only [smul_eq_mul] at h
  have e : 1 / 2 * a + 1 / 2 * b = (a + b) / 2 := by ring
  rw [e] at h
  linarith

/-- **The Bellman operator preserves midpoint concavity** for concave nondecreasing `u`
(the convexity of the feasible graph uses the concavity of `f`, as in Stage 998). -/
theorem bellman_midConc (hconc : StrictConcaveOn ℝ (Set.Icc 0 P.M) P.u)
    (hmono : MonotoneOn P.u (Set.Icc 0 P.M)) (v : P.St →ᵇ ℝ) (hv : MidConc P v) :
    MidConc P (P.bellman v) := by
  intro x y
  obtain ⟨ax, hax, hx, -⟩ := exists_maxValue_eq (P.obj_continuous v) (P.Γ_nonempty x)
    (P.Γ_compact x)
  obtain ⟨ay, hay, hy, -⟩ := exists_maxValue_eq (P.obj_continuous v) (P.Γ_nonempty y)
    (P.Γ_compact y)
  have hxyM := mid_mem P x.2 y.2
  set m : P.St := P.proj (((x : ℝ) + y) / 2) with hm_def
  have hm : (m : ℝ) = ((x : ℝ) + y) / 2 := by rw [hm_def, P.proj_of_mem hxyM]
  have hfm : (fK P.α P.A P.δ x + fK P.α P.A P.δ y) / 2 ≤ fK P.α P.A P.δ m := by
    rw [hm]
    exact RamseyUnique.fK_mid P.α P.A P.δ x y P.hα0 P.hα1.le P.hA.le x.2.1 y.2.1
  have haΓ : (ax + ay) / 2 ∈ P.Γ m :=
    ⟨by linarith [hax.1, hay.1], by linarith [hax.2, hay.2]⟩
  have haxM := P.Γ_sub hax
  have hayM := P.Γ_sub hay
  have hcx : fK P.α P.A P.δ x - ax ∈ Set.Icc (0 : ℝ) P.M :=
    ⟨by linarith [hax.2], by linarith [hax.1, P.fK_le x]⟩
  have hcy : fK P.α P.A P.δ y - ay ∈ Set.Icc (0 : ℝ) P.M :=
    ⟨by linarith [hay.2], by linarith [hay.1, P.fK_le y]⟩
  have hcm : fK P.α P.A P.δ m - (ax + ay) / 2 ∈ Set.Icc (0 : ℝ) P.M :=
    ⟨by linarith [haΓ.2], by linarith [haΓ.1, P.fK_le m]⟩
  have hcbar := mid_mem P hcx hcy
  have hle : ((fK P.α P.A P.δ x - ax) + (fK P.α P.A P.δ y - ay)) / 2 ≤
      fK P.α P.A P.δ m - (ax + ay) / 2 := by linarith
  have hu1 := hmono hcbar hcm hle
  have hu2 := u_mid P hconc hcx hcy
  have hv' := hv (P.proj ax) (P.proj ay)
  rw [P.proj_of_mem haxM, P.proj_of_mem hayM] at hv'
  have hTm := P.le_bellman v m haΓ
  rw [P.bellman_apply, P.bellman_apply, hx, hy]
  rw [obj, obj, P.proj_of_mem haxM, P.proj_of_mem hayM]
  rw [obj] at hTm
  have hβv := mul_le_mul_of_nonneg_left hv' P.hβ0
  change P.β * ((v ⟨ax, haxM⟩ + v ⟨ay, hayM⟩) / 2) ≤ P.β * v (P.proj ((ax + ay) / 2)) at hβv
  linarith

theorem iterate_midConc (hconc : StrictConcaveOn ℝ (Set.Icc 0 P.M) P.u)
    (hmono : MonotoneOn P.u (Set.Icc 0 P.M)) (n : ℕ) : MidConc P (P.bellman^[n] 0) := by
  induction n with
  | zero => intro x y; simp
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact bellman_midConc P hconc hmono _ ih

/-- **The value function is midpoint concave.** -/
theorem V_midConc (hconc : StrictConcaveOn ℝ (Set.Icc 0 P.M) P.u)
    (hmono : MonotoneOn P.u (Set.Icc 0 P.M)) : MidConc P P.V := by
  intro x y
  exact le_of_tendsto_of_tendsto' (((tendsto_eval P x).add (tendsto_eval P y)).div_const 2)
    (tendsto_eval P _) fun n => iterate_midConc P hconc hmono n x y

/-- **The optimal choice is unique** (the argument of Stage 998, at one date). -/
theorem policy_unique (hconc : StrictConcaveOn ℝ (Set.Icc 0 P.M) P.u)
    (hmono : MonotoneOn P.u (Set.Icc 0 P.M)) (k : P.St) {a b : ℝ} (ha : a ∈ P.policy k)
    (hb : b ∈ P.policy k) : a = b := by
  by_contra hne
  obtain ⟨haΓ, haV⟩ := (P.mem_policy_iff k a).1 ha
  obtain ⟨hbΓ, hbV⟩ := (P.mem_policy_iff k b).1 hb
  have haM := P.Γ_sub haΓ
  have hbM := P.Γ_sub hbΓ
  have hmΓ : (a + b) / 2 ∈ P.Γ k := ⟨by linarith [haΓ.1, hbΓ.1], by linarith [haΓ.2, hbΓ.2]⟩
  have hca : fK P.α P.A P.δ k - a ∈ Set.Icc (0 : ℝ) P.M :=
    ⟨by linarith [haΓ.2], by linarith [haΓ.1, P.fK_le k]⟩
  have hcb : fK P.α P.A P.δ k - b ∈ Set.Icc (0 : ℝ) P.M :=
    ⟨by linarith [hbΓ.2], by linarith [hbΓ.1, P.fK_le k]⟩
  have hne' : fK P.α P.A P.δ k - a ≠ fK P.α P.A P.δ k - b := fun h => hne (by linarith)
  have hu := u_mid_lt P hconc hca hcb hne'
  have e : ((fK P.α P.A P.δ k - a) + (fK P.α P.A P.δ k - b)) / 2 =
      fK P.α P.A P.δ k - (a + b) / 2 := by ring
  rw [e] at hu
  have hV := V_midConc P hconc hmono (P.proj a) (P.proj b)
  rw [P.proj_of_mem haM, P.proj_of_mem hbM] at hV
  have hge := P.V_ge k hmΓ
  rw [obj, P.proj_of_mem haM] at haV
  rw [obj, P.proj_of_mem hbM] at hbV
  rw [obj] at hge
  have hβV := mul_le_mul_of_nonneg_left hV P.hβ0
  change P.β * ((P.V ⟨a, haM⟩ + P.V ⟨b, hbM⟩) / 2) ≤ P.β * P.V (P.proj ((a + b) / 2)) at hβV
  linarith

/-- **The optimal policy correspondence is single-valued.** -/
theorem policy_singleton (hconc : StrictConcaveOn ℝ (Set.Icc 0 P.M) P.u)
    (hmono : MonotoneOn P.u (Set.Icc 0 P.M)) (k : P.St) : P.policy k = {pol P k} :=
  Set.eq_singleton_iff_unique_mem.2
    ⟨pol_mem P k, fun _ ha => policy_unique P hconc hmono k ha (pol_mem P k)⟩

/-- **The optimal policy function `g : [0, M] → ℝ` is continuous** (Berge plus uniqueness). -/
theorem pol_continuous (hconc : StrictConcaveOn ℝ (Set.Icc 0 P.M) P.u)
    (hmono : MonotoneOn P.u (Set.Icc 0 P.M)) : Continuous (pol P) :=
  continuous_of_upperHemicontinuous_singleton P.policy_uhc (policy_singleton P hconc hmono)

/-- **Optimal saving is the policy function.** With `β > 0`, every optimal infinite plan
satisfies `k_{t+1} = g(k_t)` at every date. -/
theorem optimal_follows_pol (hconc : StrictConcaveOn ℝ (Set.Icc 0 P.M) P.u)
    (hmono : MonotoneOn P.u (Set.Icc 0 P.M)) (hβ : 0 < P.β) (k : P.St) {p : ℕ → ℝ}
    (hp : p ∈ feasibleInf P.α P.A P.δ k)
    (hopt : ∀ q ∈ feasibleInf P.α P.A P.δ k,
      valueInf P.α P.A P.δ P.β P.u q ≤ valueInf P.α P.A P.δ P.β P.u p) (t : ℕ) :
    p (t + 1) = pol P (P.proj (p t)) := by
  have h := (bellman_every_date P hβ k hp hopt t).2
  rw [policy_singleton P hconc hmono] at h
  exact h

/-- **The infinite-horizon optimum is unique** (with `β > 0`). -/
theorem optimal_unique (hconc : StrictConcaveOn ℝ (Set.Icc 0 P.M) P.u)
    (hmono : MonotoneOn P.u (Set.Icc 0 P.M)) (hβ : 0 < P.β) (k : P.St) {p q : ℕ → ℝ}
    (hp : p ∈ feasibleInf P.α P.A P.δ k)
    (hpopt : ∀ r ∈ feasibleInf P.α P.A P.δ k,
      valueInf P.α P.A P.δ P.β P.u r ≤ valueInf P.α P.A P.δ P.β P.u p)
    (hq : q ∈ feasibleInf P.α P.A P.δ k)
    (hqopt : ∀ r ∈ feasibleInf P.α P.A P.δ k,
      valueInf P.α P.A P.δ P.β P.u r ≤ valueInf P.α P.A P.δ P.β P.u q) : p = q := by
  funext t
  induction t with
  | zero => rw [hp.1, hq.1]
  | succ t ih =>
    rw [optimal_follows_pol P hconc hmono hβ k hp hpopt t,
      optimal_follows_pol P hconc hmono hβ k hq hqopt t, ih]

/-! ## The hypotheses can hold together -/

/-- Quadratic utility `u(c) = -(c̃ - 2)^2`, with `c̃` the clamp of `c` to `[0, 1]`. -/
def uq : ℝ →ᵇ ℝ :=
  BoundedContinuousFunction.ofNormedAddCommGroup
    (fun c => -(((Set.projIcc (0 : ℝ) 1 zero_le_one c : ℝ)) - 2) ^ 2)
    (((continuous_subtype_val.comp continuous_projIcc).sub continuous_const).pow 2).neg 4
    fun c => by
      have h := (Set.projIcc (0 : ℝ) 1 zero_le_one c).2
      rw [Real.norm_eq_abs, abs_neg, abs_of_nonneg (sq_nonneg _)]
      nlinarith [h.1, h.2]

/-- `α = 1/2`, `A = δ = K_0 = 1`, `β = 1/2`, quadratic utility; here `Kbar = M = 1`. -/
def exampleModel : Model where
  α := 1 / 2
  A := 1
  δ := 1
  β := 1 / 2
  K0 := 1
  u := uq
  hα0 := by norm_num
  hα1 := by norm_num
  hA := by norm_num
  hδ := by norm_num
  hδ1 := le_refl 1
  hK0 := zero_le_one
  hβ0 := by norm_num
  hβ1 := by norm_num

theorem exampleModel_M : exampleModel.M = 1 := by
  show max 1 (kbar (1 / 2) 1 1) = 1
  unfold kbar
  norm_num

theorem uq_eq {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) : exampleModel.u x = -(x - 2) ^ 2 := by
  show -(((Set.projIcc (0 : ℝ) 1 zero_le_one x : ℝ)) - 2) ^ 2 = -(x - 2) ^ 2
  rw [Set.projIcc_of_mem zero_le_one hx]

/-- **The hypotheses of the policy results are consistent:** a model with `β > 0` and utility
strictly concave and nondecreasing on `[0, M]`. -/
theorem hypotheses_consistent :
    ∃ P : Model, 0 < P.β ∧ StrictConcaveOn ℝ (Set.Icc 0 P.M) P.u ∧
      MonotoneOn P.u (Set.Icc 0 P.M) := by
  refine ⟨exampleModel, by show (0 : ℝ) < 1 / 2; norm_num, ?_, ?_⟩
  · rw [exampleModel_M]
    refine ⟨convex_Icc 0 1, fun x hx y hy hxy a b ha hb hab => ?_⟩
    have hm : a • x + b • y ∈ Set.Icc (0 : ℝ) 1 := convex_Icc 0 1 hx hy ha.le hb.le hab
    rw [uq_eq hx, uq_eq hy, uq_eq hm]
    simp only [smul_eq_mul]
    have hb' : b = 1 - a := by linarith
    subst hb'
    have hxy' : 0 < (x - y) ^ 2 := by
      have : x - y ≠ 0 := sub_ne_zero.2 hxy
      positivity
    nlinarith [mul_pos (mul_pos ha hb) hxy']
  · rw [exampleModel_M]
    intro x hx y hy hxy
    rw [uq_eq hx, uq_eq hy]
    nlinarith [hx.1, hx.2, hy.1, hy.2]

end InfiniteOptimal

#print axioms InfiniteOptimal.summable_term
#print axioms InfiniteOptimal.plan_mem
#print axioms InfiniteOptimal.valueInf_le_V
#print axioms InfiniteOptimal.value_of_bellman_path
#print axioms InfiniteOptimal.polPath_feasible
#print axioms InfiniteOptimal.polPath_bellman
#print axioms InfiniteOptimal.V_isGreatest
#print axioms InfiniteOptimal.opt_value
#print axioms InfiniteOptimal.follows_policy_optimal
#print axioms InfiniteOptimal.shift_feasible
#print axioms InfiniteOptimal.valueInf_shift
#print axioms InfiniteOptimal.tail_value
#print axioms InfiniteOptimal.bellman_every_date
#print axioms InfiniteOptimal.exists_optimal_bellman
#print axioms InfiniteOptimal.horizon_to_infinite
#print axioms InfiniteOptimal.bellman_midConc
#print axioms InfiniteOptimal.V_midConc
#print axioms InfiniteOptimal.policy_unique
#print axioms InfiniteOptimal.policy_singleton
#print axioms InfiniteOptimal.pol_continuous
#print axioms InfiniteOptimal.optimal_follows_pol
#print axioms InfiniteOptimal.optimal_unique
#print axioms InfiniteOptimal.exampleModel_M
#print axioms InfiniteOptimal.hypotheses_consistent
