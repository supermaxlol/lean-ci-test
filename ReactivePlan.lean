import EZPlan

/-! Stage 695 (draft): environments that react to the household's own plan (677 open item).

In 694 the environment (prices, payoffs, beliefs) may depend arbitrarily on the history of states, but not on what
the household itself does. Here it may. The environment has a state `e` that moves to `T e κ θ s` after the
household consumes the fraction `κ` of wealth, holds portfolio shares `θ` (with `q e · θ = 1`), and the next state
`s` arrives. This is a form of niche construction: the household's choices shape its future opportunities. The
treatment follows the state-feedback formulation of the OpenWorldRecursiveViability library (`Core/RecursiveViability`,
`feedback_suffices`; `Dynamics/CoupledEndogenous`, niche shaping `η`).

The household can now steer its environment, so the value coefficients of 694 are no longer fixed numbers. What
survives is homotheticity, provided the environment reacts only to scale-free choices (the consumption RATE and
the portfolio SHARES), not to the size of wealth.

(i)   `scale_val`: for any feasible policy `p`, the rescaled policy `p^t (n, e, W) := p (n, e, W/t)` is feasible
      from wealth `tW`, and `Val p^t n e (tW) = t^ρ · Val p n e W`. The environment path is the same, since the
      environment sees only rates and shares.
(ii)  `best_scale`: if `p` is optimal among all feasible policies at `(n, e, W)`, then `p^t` is optimal at
      `(n, e, tW)`. So at every environment state the optimal consumption rate and portfolio shares do not depend
      on wealth, and the optimal value has the form `C(n, e) · U(W)`, with the coefficient now depending on the
      environment state the household has steered to.
(iii) The atomistic case needs no new theorem. When the environment depends only on a path the household takes
      as given (an aggregate it cannot move), 694 applies to that path history by history, because 694 allows any
      history dependence.

OPEN: environments that react to the SIZE of the household's wealth or positions (a large trader moving prices).
Then rescaling changes the environment path and homotheticity can fail. A closed form for `C(n, e)` under
reaction is also OPEN; (ii) proves only that the consumption rate does not depend on wealth.
Scope: these policies spend all wealth (`c + q·z = W`).
Status: PROVED ON PAPER, Lean draft not yet compiled. -/
noncomputable section
open Finset

namespace ReactivePlan
open EISPlan EZHorizonHist EZPlan

variable {J S E : Type*} [Fintype J] [Fintype S]

/-- A normalised policy: consumption rate `κ` and portfolio shares `θ`, as functions of horizon, environment, wealth. -/
abbrev Pol (J E : Type*) := ℕ → E → ℝ → ℝ × (J → ℝ)

section env
variable (ρ β : ℝ) (G : E → (S → ℝ) → ℝ) (R : E → S → J → ℝ) (q : E → J → ℝ)
  (T : E → ℝ → (J → ℝ) → S → E)

/-- Next-state wealth. -/
def nextW (p : Pol J E) (n : ℕ) (e : E) (W : ℝ) (s : S) : ℝ :=
  (1 - (p n e W).1) * W * pay (R e) (p n e W).2 s

/-- The recursive Epstein–Zin value in a reactive environment. -/
def Val (p : Pol J E) : ℕ → E → ℝ → ℝ
  | 0, _, W => U ρ W
  | n + 1, e, W => U ρ ((p n e W).1 * W) +
      β * U ρ (G e (fun s => Uinv ρ (Val p n (T e (p n e W).1 (p n e W).2 s) (nextW R p n e W s))))

/-- Feasibility. -/
def Feas (p : Pol J E) : ℕ → E → ℝ → Prop
  | 0, _, _ => True
  | n + 1, e, W => 0 < (p n e W).1 ∧ (p n e W).1 < 1 ∧ (∀ j, 0 ≤ (p n e W).2 j) ∧
      ∑ j, q e j * (p n e W).2 j = 1 ∧ (∀ s, 0 < pay (R e) (p n e W).2 s) ∧
      ∀ s, Feas p n (T e (p n e W).1 (p n e W).2 s) (nextW R p n e W s)

end env

/-- The policy rescaled to wealth `t·W`. -/
def scale (p : Pol J E) (t : ℝ) : Pol J E := fun n e W => p n e (W / t)

section lemmas
variable {ρ : ℝ}

lemma U_scale {t x : ℝ} (ht : 0 < t) (hx : 0 ≤ x) : U ρ (t * x) = t ^ ρ * U ρ x := by
  unfold U; rw [Real.mul_rpow ht.le hx]; ring

lemma Uinv_scale (hρ0 : ρ ≠ 0) {t x : ℝ} (ht : 0 < t) (hx : 0 < ρ * x) :
    Uinv ρ (t ^ ρ * x) = t * Uinv ρ x := by
  unfold Uinv
  rw [show ρ * (t ^ ρ * x) = t ^ ρ * (ρ * x) by ring,
    Real.mul_rpow (Real.rpow_nonneg ht.le _) hx.le, one_div, Real.rpow_rpow_inv ht.le hρ0]

end lemmas

section main
variable {ρ β : ℝ} {G : E → (S → ℝ) → ℝ} {R : E → S → J → ℝ} {q : E → J → ℝ}
  {T : E → ℝ → (J → ℝ) → S → E}

omit [Fintype S] in
/-- (i) Rescaling a policy rescales its value by `t^ρ`. -/
theorem scale_val (hρ0 : ρ ≠ 0) (hβ : 0 < β)
    (hG : ∀ e (v : S → ℝ) (t : ℝ), (∀ s, 0 ≤ v s) → 0 < t → G e (t • v) = t * G e v)
    (hGpos : ∀ e (v : S → ℝ), (∀ s, 0 < v s) → 0 < G e v)
    (p : Pol J E) {t : ℝ} (ht : 0 < t) :
    ∀ n e W, 0 < W → Feas R q T p n e W →
      Feas R q T (scale p t) n e (t * W) ∧
      Val ρ β G R T (scale p t) n e (t * W) = t ^ ρ * Val ρ β G R T p n e W ∧
      0 < ρ * Val ρ β G R T p n e W := by
  intro n
  induction n with
  | zero =>
    intro e W hW _
    refine ⟨trivial, U_scale ht hW.le, ?_⟩
    show 0 < ρ * U ρ W
    rw [rho_U hρ0]; exact Real.rpow_pos_of_pos hW _
  | succ n ih =>
    intro e W hW hF
    obtain ⟨hk0, hk1, hθ, hq, hpay, hnext⟩ := hF
    have hp : scale p t n e (t * W) = p n e W := by
      show p n e (t * W / t) = p n e W
      rw [mul_div_cancel_left₀ W ht.ne']
    have hwpos : ∀ s, 0 < nextW R p n e W s := fun s =>
      mul_pos (mul_pos (by linarith) hW) (hpay s)
    have hw : ∀ s, nextW R (scale p t) n e (t * W) s = t * nextW R p n e W s := fun s => by
      unfold nextW; rw [hp]; ring
    have hs := fun s => ih _ _ (hwpos s) (hnext s)
    refine ⟨?_, ?_, ?_⟩
    · show 0 < (scale p t n e (t * W)).1 ∧ (scale p t n e (t * W)).1 < 1 ∧
        (∀ j, 0 ≤ (scale p t n e (t * W)).2 j) ∧ ∑ j, q e j * (scale p t n e (t * W)).2 j = 1 ∧
        (∀ s, 0 < pay (R e) (scale p t n e (t * W)).2 s) ∧
        ∀ s, Feas R q T (scale p t) n (T e (scale p t n e (t * W)).1 (scale p t n e (t * W)).2 s)
          (nextW R (scale p t) n e (t * W) s)
      rw [hp]
      refine ⟨hk0, hk1, hθ, hq, hpay, fun s => ?_⟩
      rw [hw s]; exact (hs s).1
    · show U ρ ((scale p t n e (t * W)).1 * (t * W)) +
          β * U ρ (G e (fun s => Uinv ρ (Val ρ β G R T (scale p t) n
            (T e (scale p t n e (t * W)).1 (scale p t n e (t * W)).2 s)
            (nextW R (scale p t) n e (t * W) s)))) =
        t ^ ρ * (U ρ ((p n e W).1 * W) +
          β * U ρ (G e (fun s => Uinv ρ (Val ρ β G R T p n (T e (p n e W).1 (p n e W).2 s)
            (nextW R p n e W s)))))
      have hfun : (fun s => Uinv ρ (Val ρ β G R T (scale p t) n
            (T e (scale p t n e (t * W)).1 (scale p t n e (t * W)).2 s)
            (nextW R (scale p t) n e (t * W) s))) =
          t • fun s => Uinv ρ (Val ρ β G R T p n (T e (p n e W).1 (p n e W).2 s)
            (nextW R p n e W s)) := by
        funext s
        rw [hp, hw s, (hs s).2.1, Uinv_scale hρ0 ht (hs s).2.2]
        rfl
      have hvpos : ∀ s, 0 < Uinv ρ (Val ρ β G R T p n (T e (p n e W).1 (p n e W).2 s)
          (nextW R p n e W s)) := fun s => Uinv_pos (hs s).2.2
      rw [hfun, hG e _ t (fun s => (hvpos s).le) ht, U_scale ht (hGpos e _ hvpos).le, hp,
        show (p n e W).1 * (t * W) = t * ((p n e W).1 * W) by ring,
        U_scale ht (mul_pos hk0 hW).le]
      ring
    · show 0 < ρ * (U ρ ((p n e W).1 * W) +
          β * U ρ (G e (fun s => Uinv ρ (Val ρ β G R T p n (T e (p n e W).1 (p n e W).2 s)
            (nextW R p n e W s)))))
      have hx := hGpos e _ fun s => Uinv_pos (hs s).2.2
      rw [mul_add, show ∀ y, ρ * (β * U ρ y) = β * (ρ * U ρ y) from fun y => by ring,
        rho_U hρ0, rho_U hρ0]
      exact add_pos (Real.rpow_pos_of_pos (mul_pos hk0 hW) _) (mul_pos hβ (Real.rpow_pos_of_pos hx _))

/-- Optimality among all feasible policies at a node. -/
def Best (ρ β : ℝ) (G : E → (S → ℝ) → ℝ) (R : E → S → J → ℝ) (q : E → J → ℝ)
    (T : E → ℝ → (J → ℝ) → S → E) (p : Pol J E) (n : ℕ) (e : E) (W : ℝ) : Prop :=
  Feas R q T p n e W ∧ ∀ p' : Pol J E, Feas R q T p' n e W →
    Val ρ β G R T p' n e W ≤ Val ρ β G R T p n e W

omit [Fintype S] in
/-- (ii) Optimal policies rescale: the optimal rate and shares do not depend on wealth. -/
theorem best_scale (hρ0 : ρ ≠ 0) (hβ : 0 < β)
    (hG : ∀ e (v : S → ℝ) (t : ℝ), (∀ s, 0 ≤ v s) → 0 < t → G e (t • v) = t * G e v)
    (hGpos : ∀ e (v : S → ℝ), (∀ s, 0 < v s) → 0 < G e v)
    {p : Pol J E} {n : ℕ} {e : E} {W t : ℝ} (hW : 0 < W) (ht : 0 < t)
    (hbest : Best ρ β G R q T p n e W) :
    Best ρ β G R q T (scale p t) n e (t * W) ∧ scale p t n e (t * W) = p n e W := by
  have hpt := scale_val hρ0 hβ hG hGpos p ht n e W hW hbest.1
  have hp : scale p t n e (t * W) = p n e W := by
    show p n e (t * W / t) = p n e W
    rw [mul_div_cancel_left₀ W ht.ne']
  refine ⟨⟨hpt.1, fun p' hp' => ?_⟩, hp⟩
  have htW : 0 < t * W := mul_pos ht hW
  have hti : 0 < t⁻¹ := inv_pos.2 ht
  have hback := scale_val hρ0 hβ hG hGpos p' hti n e (t * W) htW hp'
  rw [show t⁻¹ * (t * W) = W by field_simp] at hback
  have hle := hbest.2 _ hback.1
  rw [hback.2.1] at hle
  -- multiply through by `t^ρ`
  have htr : 0 < t ^ ρ := Real.rpow_pos_of_pos ht _
  have hone : t ^ ρ * t⁻¹ ^ ρ = 1 := by
    rw [← Real.mul_rpow ht.le hti.le, mul_inv_cancel₀ ht.ne', Real.one_rpow]
  rw [hpt.2.1]
  calc Val ρ β G R T p' n e (t * W) = t ^ ρ * (t⁻¹ ^ ρ * Val ρ β G R T p' n e (t * W)) := by
        rw [← mul_assoc, hone, one_mul]
    _ ≤ t ^ ρ * Val ρ β G R T p n e W := mul_le_mul_of_nonneg_left hle htr.le

end main

end ReactivePlan

end

#print axioms ReactivePlan.scale_val
#print axioms ReactivePlan.best_scale
