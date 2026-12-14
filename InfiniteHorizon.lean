import Mathlib

/-! Stage 736 (draft): the INFINITE-horizon problem (708/726's open item).

State `x` in any topological space, actions in a fixed nonempty compact set `A`, deterministic transition `f`
(size-reactive allowed), continuous bounded reward `|r| ≤ Rb`, discount `0 ≤ β < 1`.
(i)   `T`: the Bellman operator `T v x = sup_{a∈A} (r x a + β v (f x a))` maps bounded continuous functions to
      bounded continuous functions; `T_contr`: it is a `β`-contraction.
(ii)  `vstar`: its unique fixed point (Banach), the value function; `vstar_unique`.
(iii) `greedy`: a stationary policy `σ` attaining the supremum in every state exists.
(iv)  `plan_le`: every feasible plan's discounted reward up to `n` is at most `v*(x0) + βⁿ ‖v*‖`, so no plan
      beats `v*(x0)` in the limit; `greedy_tendsto`: the greedy policy's discounted rewards converge to `v*(x0)`.
So an optimal stationary policy exists over the infinite horizon. Log rewards: combine with 735's product form on
a horizon, or bound rewards below (log of a rate bounded away from zero); unbounded log rewards are not covered.
Not claimed: random transitions on the infinite horizon (same contraction with an expectation; on paper).
Status: PROVED ON PAPER, Lean draft not yet compiled. 
Update 2026-12-02: closed by later stages: stochastic / log infinite horizon (739, 740).
-/
noncomputable section
open scoped BigOperators
open Set Filter Topology Finset
open scoped BoundedContinuousFunction

namespace InfiniteHorizon

variable {X Act : Type*} [TopologicalSpace X] [TopologicalSpace Act]

structure Hyp (A : Set Act) (r : X → Act → ℝ) (f : X → Act → X) (β Rb : ℝ) : Prop where
  hA : IsCompact A
  hne : A.Nonempty
  hr : Continuous (Function.uncurry r)
  hf : Continuous (Function.uncurry f)
  hrb : ∀ x a, |r x a| ≤ Rb
  hβ0 : 0 ≤ β
  hβ1 : β < 1

def obj (r : X → Act → ℝ) (f : X → Act → X) (β : ℝ) (v : X →ᵇ ℝ) (x : X) (a : Act) : ℝ :=
  r x a + β * v (f x a)

def Tf (A : Set Act) (r : X → Act → ℝ) (f : X → Act → X) (β : ℝ) (v : X →ᵇ ℝ) (x : X) : ℝ :=
  sSup (obj r f β v x '' A)

variable {A : Set Act} {r : X → Act → ℝ} {f : X → Act → X} {β Rb : ℝ}

lemma obj_le (H : Hyp A r f β Rb) (v : X →ᵇ ℝ) (x : X) (a : Act) : obj r f β v x a ≤ Rb + β * ‖v‖ := by
  have h1 := v.norm_coe_le_norm (f x a)
  rw [Real.norm_eq_abs] at h1
  have h2 : β * v (f x a) ≤ β * ‖v‖ :=
    mul_le_mul_of_nonneg_left ((le_abs_self _).trans h1) H.hβ0
  unfold obj; linarith [le_abs_self (r x a), H.hrb x a]

lemma obj_ge (H : Hyp A r f β Rb) (v : X →ᵇ ℝ) (x : X) (a : Act) : -(Rb + β * ‖v‖) ≤ obj r f β v x a := by
  have h1 := v.norm_coe_le_norm (f x a)
  rw [Real.norm_eq_abs] at h1
  have h2 : β * (-‖v‖) ≤ β * v (f x a) :=
    mul_le_mul_of_nonneg_left (by linarith [neg_abs_le (v (f x a))]) H.hβ0
  unfold obj; linarith [neg_abs_le (r x a), H.hrb x a]

lemma bdd (H : Hyp A r f β Rb) (v : X →ᵇ ℝ) (x : X) : BddAbove (obj r f β v x '' A) :=
  ⟨Rb + β * ‖v‖, by rintro _ ⟨a, -, rfl⟩; exact obj_le H v x a⟩

lemma obj_cont (H : Hyp A r f β Rb) (v : X →ᵇ ℝ) : Continuous (Function.uncurry (obj r f β v)) := by
  show Continuous fun p : X × Act => r p.1 p.2 + β * v (f p.1 p.2)
  exact H.hr.add (continuous_const.mul (v.continuous.comp H.hf))

lemma Tf_cont (H : Hyp A r f β Rb) (v : X →ᵇ ℝ) : Continuous (Tf A r f β v) :=
  H.hA.continuous_sSup (obj_cont H v)

lemma Tf_abs (H : Hyp A r f β Rb) (v : X →ᵇ ℝ) (x : X) : |Tf A r f β v x| ≤ Rb + β * ‖v‖ := by
  obtain ⟨a, ha⟩ := H.hne
  rw [abs_le]
  constructor
  · exact (obj_ge H v x a).trans (le_csSup (bdd H v x) ⟨a, ha, rfl⟩)
  · exact csSup_le (H.hne.image _) (by rintro _ ⟨b, -, rfl⟩; exact obj_le H v x b)

/-- (i) The Bellman operator on bounded continuous functions. -/
def T (H : Hyp A r f β Rb) (v : X →ᵇ ℝ) : X →ᵇ ℝ :=
  BoundedContinuousFunction.ofNormedAddCommGroup (Tf A r f β v) (Tf_cont H v) (Rb + β * ‖v‖)
    (fun x => by rw [Real.norm_eq_abs]; exact Tf_abs H v x)

lemma T_apply (H : Hyp A r f β Rb) (v : X →ᵇ ℝ) (x : X) : T H v x = Tf A r f β v x := rfl

lemma T_dist (H : Hyp A r f β Rb) (v w : X →ᵇ ℝ) (x : X) : dist (T H v x) (T H w x) ≤ β * dist v w := by
  have key : ∀ v w : X →ᵇ ℝ, Tf A r f β v x ≤ Tf A r f β w x + β * dist v w := by
    intro v w
    unfold Tf
    apply csSup_le (H.hne.image _)
    rintro _ ⟨a, ha, rfl⟩
    have h1 : v (f x a) ≤ w (f x a) + dist v w := by
      have := BoundedContinuousFunction.dist_coe_le_dist (f := v) (g := w) (f x a)
      rw [Real.dist_eq] at this
      linarith [le_abs_self (v (f x a) - w (f x a))]
    have h2 : obj r f β w x a ≤ sSup (obj r f β w x '' A) := le_csSup (bdd H w x) ⟨a, ha, rfl⟩
    have h3 := mul_le_mul_of_nonneg_left h1 H.hβ0
    unfold obj at h2 ⊢
    linarith
  rw [T_apply, T_apply, Real.dist_eq, abs_le]
  constructor
  · have := key w v; rw [dist_comm] at this; linarith
  · have := key v w; linarith

/-- (i) `T` is a contraction. -/
theorem T_contr (H : Hyp A r f β Rb) : ContractingWith ⟨β, H.hβ0⟩ (T H) := by
  refine ⟨NNReal.coe_lt_coe.1 H.hβ1, ?_⟩
  refine LipschitzWith.of_dist_le_mul fun v w => ?_
  show dist (T H v) (T H w) ≤ β * dist v w
  exact (BoundedContinuousFunction.dist_le (mul_nonneg H.hβ0 dist_nonneg)).2 fun x => T_dist H v w x

/-- (ii) The value function: the fixed point of `T`. -/
def vstar (H : Hyp A r f β Rb) : X →ᵇ ℝ := ContractingWith.fixedPoint (T H) (T_contr H)

lemma vstar_fixed (H : Hyp A r f β Rb) : T H (vstar H) = vstar H :=
  ContractingWith.fixedPoint_isFixedPt (T_contr H)

/-- (ii) Uniqueness. -/
theorem vstar_unique (H : Hyp A r f β Rb) {v : X →ᵇ ℝ} (hv : T H v = v) : v = vstar H :=
  ContractingWith.fixedPoint_unique (T_contr H) hv

lemma bell (H : Hyp A r f β Rb) (x : X) : vstar H x = sSup (obj r f β (vstar H) x '' A) := by
  have := congrArg (fun v : X →ᵇ ℝ => v x) (vstar_fixed H)
  exact this.symm

lemma le_bell (H : Hyp A r f β Rb) (x : X) {a : Act} (ha : a ∈ A) :
    r x a + β * vstar H (f x a) ≤ vstar H x := by
  rw [bell H x]
  exact le_csSup (bdd H _ x) ⟨a, ha, rfl⟩

/-- (iii) A greedy stationary policy. -/
theorem greedy (H : Hyp A r f β Rb) :
    ∃ σ : X → Act, ∀ x, σ x ∈ A ∧ vstar H x = r x (σ x) + β * vstar H (f x (σ x)) := by
  have : ∀ x, ∃ a ∈ A, vstar H x = r x a + β * vstar H (f x a) := fun x => by
    have hc : ContinuousOn (obj r f β (vstar H) x) A :=
      ((obj_cont H (vstar H)).comp (Continuous.prodMk_right x)).continuousOn
    obtain ⟨a, ha, hmax⟩ := H.hA.exists_isMaxOn H.hne hc
    refine ⟨a, ha, ?_⟩
    rw [bell H x]
    exact IsGreatest.csSup_eq ⟨⟨a, ha, rfl⟩, by rintro _ ⟨b, hb, rfl⟩; exact hmax hb⟩
  choose σ hσA hσ using this
  exact ⟨σ, fun x => ⟨hσA x, hσ x⟩⟩

/-- State path of an open-loop plan. -/
def path (f : X → Act → X) (x0 : X) (p : ℕ → Act) : ℕ → X
  | 0 => x0
  | n + 1 => f (path f x0 p n) (p n)

/-- Discounted reward up to `n`. -/
def disc (r : X → Act → ℝ) (f : X → Act → X) (β : ℝ) (x0 : X) (p : ℕ → Act) (n : ℕ) : ℝ :=
  ∑ t ∈ range n, β ^ t * r (path f x0 p t) (p t)

omit [TopologicalSpace X] [TopologicalSpace Act] in
lemma disc_succ (x0 : X) (p : ℕ → Act) (n : ℕ) :
    disc r f β x0 p (n + 1) = disc r f β x0 p n + β ^ n * r (path f x0 p n) (p n) := by
  simp only [disc, Finset.sum_range_succ]

lemma plan_bound (H : Hyp A r f β Rb) (x0 : X) (p : ℕ → Act) (hp : ∀ t, p t ∈ A) (n : ℕ) :
    disc r f β x0 p n + β ^ n * vstar H (path f x0 p n) ≤ vstar H x0 := by
  induction n with
  | zero => simp [disc, path]
  | succ n ih =>
    have h := le_bell H (path f x0 p n) (hp n)
    have hb : 0 ≤ β ^ n := pow_nonneg H.hβ0 n
    have h2 := mul_le_mul_of_nonneg_left h hb
    rw [disc_succ]
    show _ + β ^ (n + 1) * vstar H (f (path f x0 p n) (p n)) ≤ _
    rw [pow_succ]
    nlinarith

/-- (iv) No plan beats `v*` (up to a vanishing tail). -/
theorem plan_le (H : Hyp A r f β Rb) (x0 : X) (p : ℕ → Act) (hp : ∀ t, p t ∈ A) (n : ℕ) :
    disc r f β x0 p n ≤ vstar H x0 + β ^ n * ‖vstar H‖ := by
  have h1 := plan_bound H x0 p hp n
  have h3 := (vstar H).norm_coe_le_norm (path f x0 p n)
  rw [Real.norm_eq_abs] at h3
  have h4 : β ^ n * (-‖vstar H‖) ≤ β ^ n * vstar H (path f x0 p n) :=
    mul_le_mul_of_nonneg_left (by linarith [neg_abs_le (vstar H (path f x0 p n))]) (pow_nonneg H.hβ0 n)
  linarith

/-- Greedy path and plan. -/
def gpath (f : X → Act → X) (σ : X → Act) (x0 : X) : ℕ → X
  | 0 => x0
  | n + 1 => f (gpath f σ x0 n) (σ (gpath f σ x0 n))

omit [TopologicalSpace X] [TopologicalSpace Act] in
lemma path_greedy (σ : X → Act) (x0 : X) (n : ℕ) :
    path f x0 (fun t => σ (gpath f σ x0 t)) n = gpath f σ x0 n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [path, gpath, ih]

/-- (iv) The greedy policy attains `v*` in the limit. -/
theorem greedy_tendsto (H : Hyp A r f β Rb) {σ : X → Act}
    (hσ : ∀ x, σ x ∈ A ∧ vstar H x = r x (σ x) + β * vstar H (f x (σ x))) (x0 : X) :
    Tendsto (fun n => disc r f β x0 (fun t => σ (gpath f σ x0 t)) n) atTop (𝓝 (vstar H x0)) := by
  set p : ℕ → Act := fun t => σ (gpath f σ x0 t) with hpdef
  have heq : ∀ n, disc r f β x0 p n + β ^ n * vstar H (path f x0 p n) = vstar H x0 := by
    intro n
    induction n with
    | zero => simp [disc, path]
    | succ n ih =>
      rw [disc_succ]
      show _ + β ^ (n + 1) * vstar H (f (path f x0 p n) (p n)) = _
      have hb := (hσ (path f x0 p n)).2
      have hpn : p n = σ (path f x0 p n) := by
        show σ (gpath f σ x0 n) = σ (path f x0 (fun t => σ (gpath f σ x0 t)) n)
        rw [path_greedy]
      rw [← hpn] at hb
      rw [pow_succ]
      linear_combination ih - β ^ n * hb
  have hb : ∀ n, |disc r f β x0 p n - vstar H x0| ≤ β ^ n * ‖vstar H‖ := by
    intro n
    have e : disc r f β x0 p n - vstar H x0 = -(β ^ n * vstar H (path f x0 p n)) := by
      linarith [heq n]
    rw [e, abs_neg, abs_mul, abs_of_nonneg (pow_nonneg H.hβ0 n)]
    have h3 := (vstar H).norm_coe_le_norm (path f x0 p n)
    rw [Real.norm_eq_abs] at h3
    exact mul_le_mul_of_nonneg_left h3 (pow_nonneg H.hβ0 n)
  have h0 : Tendsto (fun n => β ^ n * ‖vstar H‖) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one H.hβ0 H.hβ1).mul_const ‖vstar H‖
  rw [tendsto_iff_norm_sub_tendsto_zero]
  exact squeeze_zero (fun n => norm_nonneg _) (fun n => by rw [Real.norm_eq_abs]; exact hb n) h0

end InfiniteHorizon

end

#print axioms InfiniteHorizon.vstar_unique
#print axioms InfiniteHorizon.greedy
#print axioms InfiniteHorizon.plan_le
#print axioms InfiniteHorizon.greedy_tendsto
