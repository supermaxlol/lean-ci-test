import Mathlib

/-! Stage 739: the infinite horizon WITH random transitions (736's on-paper item; 708).

736's setting (state in any topological space, compact action set `A`, continuous bounded reward `|r| ≤ Rb`,
`0 ≤ β < 1`) with 730's random transitions: the next state is `f x a s` for finitely many shocks `s` of
probabilities `p s ≥ 0`, `Σ p = 1`, each `f · · s` continuous.
(i)   `T_contr`: the Bellman operator `T v x = sup_{a∈A} (r x a + β Σ_s p s v (f x a s))` is a `β`-contraction on
      bounded continuous functions (736's argument; the expectation is monotone and adds constants).
(ii)  `vstar`, `vstar_unique`: its unique fixed point (Banach).
(iii) `greedy`: a stationary policy attaining the supremum in every state exists.
(iv)  `policy_le`: for every Markov policy `τ` (action `τ t x` at date `t`, state `x`), the expected discounted
      reward up to `n` is at most `v*(x0) + βⁿ ‖v*‖`; `greedy_tendsto`: the greedy policy's expected discounted rewards
      converge to `v*(x0)`. So `v*` is the optimal value and a stationary policy attains it.
Not claimed: history-dependent policies (Markov policies only); shocks with infinitely many values (needs
measurable selection); unbounded rewards.
Status: compiled in the library build (see the stage note for the label). 
Update 2026-12-02: partly closed by later stages: history-dependent policies (744); log rewards with finitely many shocks (746) (744, 746). The rest stays OPEN.
-/
noncomputable section
open scoped BigOperators
open Set Filter Topology Finset
open scoped BoundedContinuousFunction

namespace StochasticInfinite

variable {X Act Sx : Type*} [TopologicalSpace X] [TopologicalSpace Act] [Fintype Sx]

structure Hyp (A : Set Act) (r : X → Act → ℝ) (f : X → Act → Sx → X) (p : Sx → ℝ) (β Rb : ℝ) : Prop where
  hA : IsCompact A
  hne : A.Nonempty
  hr : Continuous (Function.uncurry r)
  hf : ∀ s, Continuous (Function.uncurry fun x a => f x a s)
  hrb : ∀ x a, |r x a| ≤ Rb
  hp0 : ∀ s, 0 ≤ p s
  hp1 : ∑ s, p s = 1
  hβ0 : 0 ≤ β
  hβ1 : β < 1

/-- Expected continuation value. -/
def Ev (f : X → Act → Sx → X) (p : Sx → ℝ) (v : X → ℝ) (x : X) (a : Act) : ℝ := ∑ s, p s * v (f x a s)

def obj (r : X → Act → ℝ) (f : X → Act → Sx → X) (p : Sx → ℝ) (β : ℝ) (v : X →ᵇ ℝ) (x : X) (a : Act) : ℝ :=
  r x a + β * Ev f p v x a

def Tf (A : Set Act) (r : X → Act → ℝ) (f : X → Act → Sx → X) (p : Sx → ℝ) (β : ℝ) (v : X →ᵇ ℝ) (x : X) : ℝ :=
  sSup (obj r f p β v x '' A)

variable {A : Set Act} {r : X → Act → ℝ} {f : X → Act → Sx → X} {p : Sx → ℝ} {β Rb : ℝ}

/-- The expectation is monotone. -/
lemma Ev_mono (H : Hyp A r f p β Rb) {v w : X → ℝ} (h : ∀ y, v y ≤ w y) (x : X) (a : Act) :
    Ev f p v x a ≤ Ev f p w x a :=
  Finset.sum_le_sum fun s _ => mul_le_mul_of_nonneg_left (h _) (H.hp0 s)

/-- The expectation of a constant shift. -/
lemma Ev_add (H : Hyp A r f p β Rb) (v : X → ℝ) (c : ℝ) (x : X) (a : Act) :
    Ev f p (fun y => v y + c) x a = Ev f p v x a + c := by
  unfold Ev
  simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, H.hp1, one_mul]

lemma Ev_abs (H : Hyp A r f p β Rb) (v : X →ᵇ ℝ) (x : X) (a : Act) : |Ev f p v x a| ≤ ‖v‖ := by
  have hb : ∀ y, |v y| ≤ ‖v‖ := fun y => by rw [← Real.norm_eq_abs]; exact v.norm_coe_le_norm y
  rw [abs_le]; constructor
  · have := Ev_mono H (v := fun _ => -‖v‖) (w := v) (fun y => by linarith [neg_abs_le (v y), hb y]) x a
    have e : Ev f p (fun _ => -‖v‖) x a = -‖v‖ := by
      have := Ev_add H (fun _ => (0 : ℝ)) (-‖v‖) x a
      simp only [zero_add] at this; rw [this]; simp [Ev]
    linarith
  · have := Ev_mono H (v := v) (w := fun _ => ‖v‖) (fun y => by linarith [le_abs_self (v y), hb y]) x a
    have e : Ev f p (fun _ => ‖v‖) x a = ‖v‖ := by
      have := Ev_add H (fun _ => (0 : ℝ)) ‖v‖ x a
      simp only [zero_add] at this; rw [this]; simp [Ev]
    linarith

lemma obj_le (H : Hyp A r f p β Rb) (v : X →ᵇ ℝ) (x : X) (a : Act) : obj r f p β v x a ≤ Rb + β * ‖v‖ := by
  have h2 := mul_le_mul_of_nonneg_left ((le_abs_self _).trans (Ev_abs H v x a)) H.hβ0
  unfold obj; linarith [le_abs_self (r x a), H.hrb x a]

lemma obj_ge (H : Hyp A r f p β Rb) (v : X →ᵇ ℝ) (x : X) (a : Act) :
    -(Rb + β * ‖v‖) ≤ obj r f p β v x a := by
  have h2 : β * (-‖v‖) ≤ β * Ev f p v x a :=
    mul_le_mul_of_nonneg_left (by linarith [neg_abs_le (Ev f p v x a), Ev_abs H v x a]) H.hβ0
  unfold obj; linarith [neg_abs_le (r x a), H.hrb x a]

lemma bdd (H : Hyp A r f p β Rb) (v : X →ᵇ ℝ) (x : X) : BddAbove (obj r f p β v x '' A) :=
  ⟨Rb + β * ‖v‖, by rintro _ ⟨a, -, rfl⟩; exact obj_le H v x a⟩

lemma obj_cont (H : Hyp A r f p β Rb) (v : X →ᵇ ℝ) : Continuous (Function.uncurry (obj r f p β v)) := by
  show Continuous fun q : X × Act => r q.1 q.2 + β * ∑ s, p s * v (f q.1 q.2 s)
  exact H.hr.add (continuous_const.mul (continuous_finsetSum _ fun s _ =>
    continuous_const.mul (v.continuous.comp (H.hf s))))

lemma Tf_cont (H : Hyp A r f p β Rb) (v : X →ᵇ ℝ) : Continuous (Tf A r f p β v) :=
  H.hA.continuous_sSup (obj_cont H v)

lemma Tf_abs (H : Hyp A r f p β Rb) (v : X →ᵇ ℝ) (x : X) : |Tf A r f p β v x| ≤ Rb + β * ‖v‖ := by
  obtain ⟨a, ha⟩ := H.hne
  rw [abs_le]
  constructor
  · exact (obj_ge H v x a).trans (le_csSup (bdd H v x) ⟨a, ha, rfl⟩)
  · exact csSup_le (H.hne.image _) (by rintro _ ⟨b, -, rfl⟩; exact obj_le H v x b)

/-- (i) The Bellman operator on bounded continuous functions. -/
def T (H : Hyp A r f p β Rb) (v : X →ᵇ ℝ) : X →ᵇ ℝ :=
  BoundedContinuousFunction.ofNormedAddCommGroup (Tf A r f p β v) (Tf_cont H v) (Rb + β * ‖v‖)
    (fun x => by rw [Real.norm_eq_abs]; exact Tf_abs H v x)

lemma T_apply (H : Hyp A r f p β Rb) (v : X →ᵇ ℝ) (x : X) : T H v x = Tf A r f p β v x := rfl

lemma T_dist (H : Hyp A r f p β Rb) (v w : X →ᵇ ℝ) (x : X) :
    dist (T H v x) (T H w x) ≤ β * dist v w := by
  have key : ∀ v w : X →ᵇ ℝ, Tf A r f p β v x ≤ Tf A r f p β w x + β * dist v w := by
    intro v w
    unfold Tf
    apply csSup_le (H.hne.image _)
    rintro _ ⟨a, ha, rfl⟩
    have h1 : Ev f p v x a ≤ Ev f p w x a + dist v w := by
      rw [← Ev_add H]
      refine Ev_mono H (fun y => ?_) x a
      have := BoundedContinuousFunction.dist_coe_le_dist (f := v) (g := w) y
      rw [Real.dist_eq] at this
      linarith [le_abs_self (v y - w y)]
    have h2 : obj r f p β w x a ≤ sSup (obj r f p β w x '' A) := le_csSup (bdd H w x) ⟨a, ha, rfl⟩
    have h3 := mul_le_mul_of_nonneg_left h1 H.hβ0
    unfold obj at h2 ⊢
    linarith
  rw [T_apply, T_apply, Real.dist_eq, abs_le]
  constructor
  · have := key w v; rw [dist_comm] at this; linarith
  · have := key v w; linarith

/-- (i) `T` is a contraction. -/
theorem T_contr (H : Hyp A r f p β Rb) : ContractingWith ⟨β, H.hβ0⟩ (T H) := by
  refine ⟨NNReal.coe_lt_coe.1 H.hβ1, ?_⟩
  refine LipschitzWith.of_dist_le_mul fun v w => ?_
  show dist (T H v) (T H w) ≤ β * dist v w
  exact (BoundedContinuousFunction.dist_le (mul_nonneg H.hβ0 dist_nonneg)).2 fun x => T_dist H v w x

/-- (ii) The value function. -/
def vstar (H : Hyp A r f p β Rb) : X →ᵇ ℝ := ContractingWith.fixedPoint (T H) (T_contr H)

lemma vstar_fixed (H : Hyp A r f p β Rb) : T H (vstar H) = vstar H :=
  ContractingWith.fixedPoint_isFixedPt (T_contr H)

/-- (ii) Uniqueness. -/
theorem vstar_unique (H : Hyp A r f p β Rb) {v : X →ᵇ ℝ} (hv : T H v = v) : v = vstar H :=
  ContractingWith.fixedPoint_unique (T_contr H) hv

lemma bell (H : Hyp A r f p β Rb) (x : X) : vstar H x = sSup (obj r f p β (vstar H) x '' A) :=
  (congrArg (fun v : X →ᵇ ℝ => v x) (vstar_fixed H)).symm

lemma le_bell (H : Hyp A r f p β Rb) (x : X) {a : Act} (ha : a ∈ A) :
    r x a + β * Ev f p (vstar H) x a ≤ vstar H x := by
  rw [bell H x]
  exact le_csSup (bdd H _ x) ⟨a, ha, rfl⟩

/-- (iii) A greedy stationary policy. -/
theorem greedy (H : Hyp A r f p β Rb) :
    ∃ σ : X → Act, ∀ x, σ x ∈ A ∧ vstar H x = r x (σ x) + β * Ev f p (vstar H) x (σ x) := by
  have : ∀ x, ∃ a ∈ A, vstar H x = r x a + β * Ev f p (vstar H) x a := fun x => by
    have hc : ContinuousOn (obj r f p β (vstar H) x) A :=
      ((obj_cont H (vstar H)).comp (Continuous.prodMk_right x)).continuousOn
    obtain ⟨a, ha, hmax⟩ := H.hA.exists_isMaxOn H.hne hc
    refine ⟨a, ha, ?_⟩
    rw [bell H x]
    exact IsGreatest.csSup_eq ⟨⟨a, ha, rfl⟩, by rintro _ ⟨b, hb, rfl⟩; exact hmax hb⟩
  choose σ hσA hσ using this
  exact ⟨σ, fun x => ⟨hσA x, hσ x⟩⟩

/-- Expected discounted reward of the Markov policy `τ` (action `τ t x` at date `t`) over `n` periods. -/
def J (r : X → Act → ℝ) (f : X → Act → Sx → X) (p : Sx → ℝ) (β : ℝ) : ℕ → (ℕ → X → Act) → X → ℝ
  | 0, _, _ => 0
  | n + 1, τ, x => r x (τ 0 x) + β * ∑ s, p s * J r f p β n (fun t => τ (t + 1)) (f x (τ 0 x) s)

lemma vabs (H : Hyp A r f p β Rb) (y : X) : |vstar H y| ≤ ‖vstar H‖ := by
  rw [← Real.norm_eq_abs]; exact (vstar H).norm_coe_le_norm y

/-- (iv) No Markov policy beats `v*` (up to a vanishing tail). -/
theorem policy_le (H : Hyp A r f p β Rb) (n : ℕ) :
    ∀ (τ : ℕ → X → Act), (∀ t x, τ t x ∈ A) → ∀ x, J r f p β n τ x ≤ vstar H x + β ^ n * ‖vstar H‖ := by
  induction n with
  | zero => intro τ _ x; simp only [J, pow_zero, one_mul]; linarith [neg_abs_le (vstar H x), vabs H x]
  | succ n ih =>
    intro τ hτ x
    have hE : ∑ s, p s * J r f p β n (fun t => τ (t + 1)) (f x (τ 0 x) s) ≤
        Ev f p (vstar H) x (τ 0 x) + β ^ n * ‖vstar H‖ := by
      rw [← Ev_add H]
      exact Finset.sum_le_sum fun s _ =>
        mul_le_mul_of_nonneg_left (ih _ (fun t y => hτ (t + 1) y) _) (H.hp0 s)
    have h1 := le_bell H x (hτ 0 x)
    have h2 := mul_le_mul_of_nonneg_left hE H.hβ0
    simp only [J]
    rw [pow_succ]
    nlinarith

/-- (iv) The greedy stationary policy attains `v*` in the limit. -/
theorem greedy_close (H : Hyp A r f p β Rb) {σ : X → Act}
    (hσ : ∀ x, σ x ∈ A ∧ vstar H x = r x (σ x) + β * Ev f p (vstar H) x (σ x)) (n : ℕ) :
    ∀ x, |J r f p β n (fun _ => σ) x - vstar H x| ≤ β ^ n * ‖vstar H‖ := by
  induction n with
  | zero => intro x; simp only [J, pow_zero, one_mul, zero_sub, abs_neg]; exact vabs H x
  | succ n ih =>
    intro x
    have e : J r f p β (n + 1) (fun _ => σ) x - vstar H x =
        β * ∑ s, p s * (J r f p β n (fun _ => σ) (f x (σ x) s) - vstar H (f x (σ x) s)) := by
      simp only [J]
      rw [(hσ x).2]
      unfold Ev
      simp only [mul_sub, Finset.sum_sub_distrib]
      ring
    rw [e, abs_mul, abs_of_nonneg H.hβ0, pow_succ, mul_comm (β ^ n) β, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ H.hβ0
    calc |∑ s, p s * (J r f p β n (fun _ => σ) (f x (σ x) s) - vstar H (f x (σ x) s))|
        ≤ ∑ s, |p s * (J r f p β n (fun _ => σ) (f x (σ x) s) - vstar H (f x (σ x) s))| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ s, p s * (β ^ n * ‖vstar H‖) := Finset.sum_le_sum fun s _ => by
          rw [abs_mul, abs_of_nonneg (H.hp0 s)]
          exact mul_le_mul_of_nonneg_left (ih _) (H.hp0 s)
      _ = β ^ n * ‖vstar H‖ := by rw [← Finset.sum_mul, H.hp1, one_mul]

theorem greedy_tendsto (H : Hyp A r f p β Rb) {σ : X → Act}
    (hσ : ∀ x, σ x ∈ A ∧ vstar H x = r x (σ x) + β * Ev f p (vstar H) x (σ x)) (x0 : X) :
    Tendsto (fun n => J r f p β n (fun _ => σ) x0) atTop (𝓝 (vstar H x0)) := by
  have h0 : Tendsto (fun n => β ^ n * ‖vstar H‖) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one H.hβ0 H.hβ1).mul_const ‖vstar H‖
  rw [tendsto_iff_norm_sub_tendsto_zero]
  exact squeeze_zero (fun n => norm_nonneg _)
    (fun n => by rw [Real.norm_eq_abs]; exact greedy_close H hσ n x0) h0

end StochasticInfinite

end

#print axioms StochasticInfinite.vstar_unique
#print axioms StochasticInfinite.greedy
#print axioms StochasticInfinite.policy_le
#print axioms StochasticInfinite.greedy_tendsto
