import StochasticInfinite

/-! Stage 744 (draft): history-dependent policies in the finite-shock infinite-horizon problem (739's open item).

A history-dependent policy `τ : List Sx → X → Act` chooses the action from the list of shocks seen so far (most
recent first) and the current state. From a fixed start this covers every non-anticipating policy: date, past
states and past actions are all functions of the start and the shock history.
(i)   `JH`: its expected discounted `n`-period value.
(ii)  `history_le`: no history-dependent policy beats `v*` beyond the tail `βⁿ‖v*‖` (same induction as 739
      `policy_le`, generalised over the policy subtree).
(iii) `markov_eq`: Markov policies are the special case `τ h = τM (length h)`, with the same value as 739 `J`.
(iv)  `history_limsup`: hence for every history-dependent policy whose value converges, the limit is ≤ v*(x); the greedy
      stationary policy of 739 attains `v*` (739 `greedy_tendsto`); so `v*` is the optimal value over all
      non-anticipating policies.
Status: PROVED (REPL-clean 2026-12-01). -/
noncomputable section
open scoped BigOperators
open Set Filter Topology Finset
open scoped BoundedContinuousFunction

namespace StochasticHistory
open StochasticInfinite

variable {X Act Sx : Type*} [TopologicalSpace X] [TopologicalSpace Act] [Fintype Sx]
variable {A : Set Act} {r : X → Act → ℝ} {f : X → Act → Sx → X} {p : Sx → ℝ} {β Rb : ℝ}

/-- (i) Value of a history-dependent policy. -/
def JH (r : X → Act → ℝ) (f : X → Act → Sx → X) (p : Sx → ℝ) (β : ℝ) :
    ℕ → (List Sx → X → Act) → X → ℝ
  | 0, _, _ => 0
  | n + 1, τ, x => r x (τ [] x) + β * ∑ s, p s * JH r f p β n (fun h => τ (h ++ [s])) (f x (τ [] x) s)

/-- (ii) No history-dependent policy beats `v*` up to the tail. -/
theorem history_le (H : Hyp A r f p β Rb) (n : ℕ) :
    ∀ (τ : List Sx → X → Act), (∀ h x, τ h x ∈ A) → ∀ x, JH r f p β n τ x ≤ vstar H x + β ^ n * ‖vstar H‖ := by
  induction n with
  | zero => intro τ _ x; simp only [JH, pow_zero, one_mul]; linarith [neg_abs_le (vstar H x), vabs H x]
  | succ n ih =>
    intro τ hτ x
    have hE : ∑ s, p s * JH r f p β n (fun h => τ (h ++ [s])) (f x (τ [] x) s) ≤
        Ev f p (vstar H) x (τ [] x) + β ^ n * ‖vstar H‖ := by
      rw [← Ev_add H]
      exact Finset.sum_le_sum fun s _ =>
        mul_le_mul_of_nonneg_left (ih _ (fun h y => hτ _ y) _) (H.hp0 s)
    have h1 := le_bell H x (hτ [] x)
    have h2 := mul_le_mul_of_nonneg_left hE H.hβ0
    simp only [JH]
    rw [pow_succ]
    nlinarith

omit [TopologicalSpace X] [TopologicalSpace Act] in
/-- (iii) Markov policies are the history-dependent policies that read only the length of the history. -/
theorem markov_eq (n : ℕ) :
    ∀ (τ : ℕ → X → Act) (x : X), JH r f p β n (fun h => τ h.length) x = J r f p β n τ x := by
  induction n with
  | zero => intro τ x; rfl
  | succ n ih =>
    intro τ x
    simp only [JH, J, List.length_nil]
    congr 2
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [← ih (fun t => τ (t + 1))]
    simp only [List.length_append, List.length_singleton]

/-- (iv) `v*` bounds the limit value of every history-dependent policy. -/
theorem history_limsup (H : Hyp A r f p β Rb) {τ : List Sx → X → Act} (hτ : ∀ h x, τ h x ∈ A) (x : X)
    {L : ℝ} (hL : Tendsto (fun n => JH r f p β n τ x) atTop (𝓝 L)) : L ≤ vstar H x := by
  have ht : Tendsto (fun n => vstar H x + β ^ n * ‖vstar H‖) atTop (𝓝 (vstar H x)) := by
    have := (tendsto_pow_atTop_nhds_zero_of_lt_one H.hβ0 H.hβ1).mul_const ‖vstar H‖
    simpa using tendsto_const_nhds.add this
  exact le_of_tendsto_of_tendsto' hL ht fun n => history_le H n τ hτ x

end StochasticHistory

end

#print axioms StochasticHistory.history_le
#print axioms StochasticHistory.markov_eq
#print axioms StochasticHistory.history_limsup
