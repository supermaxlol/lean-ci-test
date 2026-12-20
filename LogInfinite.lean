import InfiniteHorizon

/-! Stage 740: UNBOUNDED log rewards on the infinite horizon, in 708's price-impact model (736's open item).

708: consume `κ W`, save `z = (1 − κ) W`, next wealth `g(W, κ) = z (2 − z)` (linear price impact). For `0 < W ≤ 1`
and `0 < κ < 1` next wealth stays in `(0, 1]`. Reward `log (κ W)` is unbounded below (`κ → 0` or `W → 0`), so 736
(bounded rewards) does not apply directly. Change of variables `v(W) = log W / (1 − β) + u(W)` (a weighted norm):
the log-wealth terms cancel and `u` solves a Bellman equation with reward
  `r0(W, κ) = log κ + β/(1 − β) · (log (1 − κ) + log (2 − (1 − κ) W))`,
which is bounded above. Then:
(i)   `H`: on the truncated action set `[ε, 1 − ε]` the transformed problem satisfies 736's hypotheses on the state
      space `(0, 1]`, so 736 gives `u* = vstar` (Banach), a greedy stationary policy, and convergence.
(ii)  `ustar_le`, `ustar_ge`: `u*` lies between `(log ½)(1 + β/(1−β))/(1−β)` and `(β/(1−β)) log 2 /(1−β)`,
      bounds that do not depend on `ε`.
(iii) `bell_all`: for `ε` small (`eps_exists`; needs `β > 0`), actions outside `[ε, 1 − ε]` are strictly worse, so
      the Bellman inequality holds for EVERY `κ ∈ (0, 1)`: the truncation does not bind.
(iv)  `log_telescope`: for any plan, discounted log utility up to `n` equals transformed reward plus
      `(log W₀ − βⁿ log Wₙ)/(1 − β)`.
(v)   `plan_optimal`: any plan with `κ_t ∈ (0, 1)` whose discounted log utility converges has limit at most
      `V(W₀) = u*(W₀) + log W₀/(1 − β)`; `greedy_value`: the greedy stationary policy's discounted log utility
      converges to `V(W₀)`. So an optimal stationary policy exists without truncation.
Needs `0 < β < 1` (at `β = 0` the optimum `κ = 1` is not attained in `(0, 1)`). Only 708's model; general unbounded
rewards are not covered.
Status: compiled in the library build (see the stage note for the label). -/
noncomputable section
open scoped BigOperators
open Set Filter Topology Finset
open scoped BoundedContinuousFunction

namespace LogInfinite
open InfiniteHorizon

/-- States: wealth in `(0, 1]`. -/
abbrev X := {W : ℝ // W ∈ Ioc (0 : ℝ) 1}

def g (W κ : ℝ) : ℝ := (1 - κ) * W * (2 - (1 - κ) * W)

def r0 (β W κ : ℝ) : ℝ := Real.log κ + β / (1 - β) * (Real.log (1 - κ) + Real.log (2 - (1 - κ) * W))

def clamp (ε κ : ℝ) : ℝ := max ε (min κ (1 - ε))

lemma clamp_mem {ε : ℝ} (hε : ε ≤ 1 / 2) (κ : ℝ) : clamp ε κ ∈ Icc ε (1 - ε) :=
  ⟨le_max_left _ _, max_le (by linarith) (min_le_right _ _)⟩

lemma clamp_id {ε κ : ℝ} (h : κ ∈ Icc ε (1 - ε)) : clamp ε κ = κ := by
  unfold clamp; rw [min_eq_left h.2, max_eq_right h.1]

lemma z_mem {W κ : ℝ} (hW : W ∈ Ioc (0 : ℝ) 1) (hκ : κ ∈ Ioo (0 : ℝ) 1) :
    0 < (1 - κ) * W ∧ (1 - κ) * W ≤ 1 := by
  refine ⟨mul_pos (by linarith [hκ.2]) hW.1, ?_⟩
  have := mul_le_mul (by linarith [hκ.1] : 1 - κ ≤ 1) hW.2 hW.1.le zero_le_one
  linarith

lemma g_mem {W κ : ℝ} (hW : W ∈ Ioc (0 : ℝ) 1) (hκ : κ ∈ Ioo (0 : ℝ) 1) : g W κ ∈ Ioc (0 : ℝ) 1 := by
  obtain ⟨h0, h1⟩ := z_mem hW hκ
  unfold g
  exact ⟨mul_pos h0 (by linarith), by nlinarith [sq_nonneg ((1 - κ) * W - 1)]⟩

lemma two_sub {W κ : ℝ} (hW : W ∈ Ioc (0 : ℝ) 1) (hκ : κ ∈ Ioo (0 : ℝ) 1) :
    1 ≤ 2 - (1 - κ) * W ∧ 2 - (1 - κ) * W ≤ 2 := by
  obtain ⟨h0, h1⟩ := z_mem hW hκ; constructor <;> linarith

lemma Icc_sub {ε : ℝ} (hε0 : 0 < ε) {κ : ℝ} (h : κ ∈ Icc ε (1 - ε)) : κ ∈ Ioo (0 : ℝ) 1 :=
  ⟨hε0.trans_le h.1, by linarith [h.2]⟩

/-- Transformed reward and transition with the clamped action. -/
def rt (β ε : ℝ) (x : X) (κ : ℝ) : ℝ := r0 β x.1 (clamp ε κ)

def ft {ε : ℝ} (hε0 : 0 < ε) (hε : ε ≤ 1 / 2) (x : X) (κ : ℝ) : X :=
  ⟨g x.1 (clamp ε κ), g_mem x.2 (Icc_sub hε0 (clamp_mem hε κ))⟩

variable {β ε : ℝ}

lemma rt_le (hβ0 : 0 ≤ β) (hβ1 : β < 1) (hε0 : 0 < ε) (hε : ε ≤ 1 / 2) (x : X) (κ : ℝ) :
    rt β ε x κ ≤ β / (1 - β) * Real.log 2 := by
  have hk := Icc_sub hε0 (clamp_mem hε κ)
  have hc : 0 ≤ β / (1 - β) := div_nonneg hβ0 (by linarith)
  have a1 : Real.log (clamp ε κ) ≤ 0 := Real.log_nonpos hk.1.le hk.2.le
  have a2 : Real.log (1 - clamp ε κ) ≤ 0 := Real.log_nonpos (by linarith [hk.2]) (by linarith [hk.1])
  have a3 : Real.log (2 - (1 - clamp ε κ) * x.1) ≤ Real.log 2 :=
    Real.log_le_log (by linarith [(two_sub x.2 hk).1]) (two_sub x.2 hk).2
  unfold rt r0
  nlinarith [mul_le_mul_of_nonneg_left (add_le_add a2 a3) hc]

lemma rt_abs (hβ0 : 0 ≤ β) (hβ1 : β < 1) (hε0 : 0 < ε) (hε : ε ≤ 1 / 2) (x : X) (κ : ℝ) :
    |rt β ε x κ| ≤ -Real.log ε + β / (1 - β) * (-Real.log ε + Real.log 2) := by
  have hk := clamp_mem hε κ
  have hk' := Icc_sub hε0 hk
  have hc : 0 ≤ β / (1 - β) := div_nonneg hβ0 (by linarith)
  have b1 : Real.log ε ≤ Real.log (clamp ε κ) := Real.log_le_log hε0 hk.1
  have b2 : Real.log ε ≤ Real.log (1 - clamp ε κ) := Real.log_le_log hε0 (by linarith [hk.2])
  have b3 : 0 ≤ Real.log (2 - (1 - clamp ε κ) * x.1) := Real.log_nonneg (two_sub x.2 hk').1
  have hl2 : 0 ≤ Real.log 2 := Real.log_nonneg one_le_two
  have hle : Real.log ε ≤ 0 := Real.log_nonpos hε0.le (by linarith)
  have up := rt_le hβ0 hβ1 hε0 hε x κ
  have lo : Real.log ε + β / (1 - β) * Real.log ε ≤ rt β ε x κ := by
    unfold rt r0
    nlinarith [mul_le_mul_of_nonneg_left (add_le_add b2 b3) hc]
  rw [abs_le]; constructor
  · nlinarith [mul_nonneg hc hl2]
  · nlinarith [mul_nonneg hc hl2, mul_nonneg hc (neg_nonneg.2 hle)]

lemma r0_cont_at {W κ : ℝ} (hW : W ∈ Ioc (0 : ℝ) 1) (hκ : κ ∈ Ioo (0 : ℝ) 1) :
    κ ≠ 0 ∧ 1 - κ ≠ 0 ∧ 2 - (1 - κ) * W ≠ 0 :=
  ⟨hκ.1.ne', by linarith [hκ.2], by linarith [(two_sub hW hκ).1]⟩

lemma clamp_cont (ε : ℝ) : Continuous (clamp ε) := by unfold clamp; fun_prop

/-- (i) 736's hypotheses for the transformed, truncated problem. -/
theorem H (hβ0 : 0 ≤ β) (hβ1 : β < 1) (hε0 : 0 < ε) (hε : ε ≤ 1 / 2) :
    Hyp (Icc ε (1 - ε)) (rt β ε) (ft hε0 hε) β
      (-Real.log ε + β / (1 - β) * (-Real.log ε + Real.log 2)) := by
  have hK : Continuous fun p : X × ℝ => clamp ε p.2 := (clamp_cont ε).comp continuous_snd
  have hW : Continuous fun p : X × ℝ => (p.1 : ℝ) := continuous_subtype_val.comp continuous_fst
  refine ⟨isCompact_Icc, ⟨ε, ⟨le_rfl, by linarith⟩⟩, ?_, ?_, fun x a => rt_abs hβ0 hβ1 hε0 hε x a, hβ0, hβ1⟩
  · show Continuous fun p : X × ℝ => r0 β p.1.1 (clamp ε p.2)
    unfold r0
    have hn := fun p : X × ℝ => r0_cont_at p.1.2 (Icc_sub hε0 (clamp_mem hε p.2))
    exact (hK.log fun p => (hn p).1).add (continuous_const.mul
      (((continuous_const.sub hK).log fun p => (hn p).2.1).add
        ((continuous_const.sub ((continuous_const.sub hK).mul hW)).log fun p => (hn p).2.2)))
  · show Continuous fun p : X × ℝ => ft hε0 hε p.1 p.2
    unfold ft g
    exact Continuous.subtype_mk (((continuous_const.sub hK).mul hW).mul
      (continuous_const.sub ((continuous_const.sub hK).mul hW))) _

/-- The point `W = 1`. -/
def one : X := ⟨1, by norm_num, le_rfl⟩

lemma vbdd (hβ0 : 0 ≤ β) (hβ1 : β < 1) (hε0 : 0 < ε) (hε : ε ≤ 1 / 2) :
    BddAbove (range fun x => vstar (H hβ0 hβ1 hε0 hε) x) ∧ BddBelow (range fun x => vstar (H hβ0 hβ1 hε0 hε) x) := by
  set v := vstar (H hβ0 hβ1 hε0 hε)
  have hb : ∀ x, |v x| ≤ ‖v‖ := fun x => by rw [← Real.norm_eq_abs]; exact v.norm_coe_le_norm x
  exact ⟨⟨‖v‖, by rintro _ ⟨x, rfl⟩; exact (le_abs_self _).trans (hb x)⟩,
    ⟨-‖v‖, by rintro _ ⟨x, rfl⟩; linarith [neg_abs_le (v x), hb x]⟩⟩

/-- (ii) Upper bound on `u*`, independent of `ε`. -/
theorem ustar_le (hβ0 : 0 ≤ β) (hβ1 : β < 1) (hε0 : 0 < ε) (hε : ε ≤ 1 / 2) (x : X) :
    vstar (H hβ0 hβ1 hε0 hε) x ≤ β / (1 - β) * Real.log 2 / (1 - β) := by
  set Hy := H hβ0 hβ1 hε0 hε
  set s := ⨆ y, vstar Hy y
  have hB := (vbdd hβ0 hβ1 hε0 hε).1
  have step : ∀ y, vstar Hy y ≤ β / (1 - β) * Real.log 2 + β * s := fun y => by
    rw [bell Hy y]
    apply csSup_le (Hy.hne.image _)
    rintro _ ⟨a, -, rfl⟩
    have := mul_le_mul_of_nonneg_left (le_ciSup hB (ft hε0 hε y a)) hβ0
    unfold obj; linarith [rt_le hβ0 hβ1 hε0 hε y a]
  have hs : s ≤ β / (1 - β) * Real.log 2 + β * s := ciSup_le step
  have h1 : 0 < 1 - β := by linarith
  have hs' : s ≤ β / (1 - β) * Real.log 2 / (1 - β) := by
    rw [le_div_iff₀ h1]; linarith
  exact (le_ciSup hB x).trans hs'

/-- The lower constant: transformed reward of `κ = 1/2`. -/
def Rh (β : ℝ) : ℝ := Real.log (1 / 2) + β / (1 - β) * Real.log (1 / 2)

/-- (ii) Lower bound on `u*`, independent of `ε`. -/
theorem ustar_ge (hβ0 : 0 ≤ β) (hβ1 : β < 1) (hε0 : 0 < ε) (hε : ε ≤ 1 / 2) (x : X) :
    Rh β / (1 - β) ≤ vstar (H hβ0 hβ1 hε0 hε) x := by
  set Hy := H hβ0 hβ1 hε0 hε
  set i := ⨅ y, vstar Hy y
  have hB := (vbdd hβ0 hβ1 hε0 hε).2
  have hhalf : (1 / 2 : ℝ) ∈ Icc ε (1 - ε) := ⟨hε, by linarith⟩
  have hc : 0 ≤ β / (1 - β) := div_nonneg hβ0 (by linarith)
  have step : ∀ y, Rh β + β * i ≤ vstar Hy y := fun y => by
    have h1 := le_bell Hy y hhalf
    have h2 := mul_le_mul_of_nonneg_left (ciInf_le hB (ft hε0 hε y (1 / 2))) hβ0
    have h3 : Rh β ≤ rt β ε y (1 / 2) := by
      unfold rt r0 Rh
      rw [clamp_id hhalf]
      have hk : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
      have := Real.log_nonneg (two_sub y.2 hk).1
      have e : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
      rw [e]
      nlinarith [mul_nonneg hc this]
    linarith
  have : Nonempty X := ⟨one⟩
  have hi : Rh β + β * i ≤ i := le_ciInf step
  have h1 : 0 < 1 - β := by linarith
  have hi' : Rh β / (1 - β) ≤ i := by rw [div_le_iff₀ h1]; linarith
  exact hi'.trans (ciInf_le hB x)

/-- The constant `ε` must beat. -/
def Kc (β : ℝ) : ℝ := Rh β / (1 - β) - β * (β / (1 - β) * Real.log 2 / (1 - β)) - β / (1 - β) * Real.log 2

/-- Small enough `ε`. -/
structure Small (β ε : ℝ) : Prop where
  pos : 0 < ε
  half : ε ≤ 1 / 2
  lo : Real.log ε < Kc β
  hi : β / (1 - β) * Real.log ε < Kc β

theorem eps_exists (hβ0 : 0 < β) (hβ1 : β < 1) : ∃ ε, Small β ε := by
  have hc : 0 < β / (1 - β) := div_pos hβ0 (by linarith)
  set K := min (Kc β) (Kc β / (β / (1 - β))) - 1 with hK
  refine ⟨min (1 / 2) (Real.exp K), lt_min (by norm_num) (Real.exp_pos _), min_le_left _ _, ?_, ?_⟩ <;>
  · have hl : Real.log (min (1 / 2) (Real.exp K)) ≤ K := by
      calc Real.log (min (1 / 2) (Real.exp K)) ≤ Real.log (Real.exp K) :=
            Real.log_le_log (lt_min (by norm_num) (Real.exp_pos _)) (min_le_right _ _)
        _ = K := Real.log_exp K
    first
    | (have := min_le_left (Kc β) (Kc β / (β / (1 - β))); linarith [hK])
    | (have h2 := min_le_right (Kc β) (Kc β / (β / (1 - β)))
       have h3 : Real.log (min (1 / 2) (Real.exp K)) < Kc β / (β / (1 - β)) := by linarith [hK]
       have := mul_lt_mul_of_pos_left h3 hc
       rwa [mul_div_cancel₀ _ hc.ne'] at this)

/-- (iii) The truncation does not bind: the Bellman inequality for every `κ ∈ (0, 1)`. -/
theorem bell_all (hβ0 : 0 < β) (hβ1 : β < 1) (hS : Small β ε) (x : X) {κ : ℝ} (hκ : κ ∈ Ioo (0 : ℝ) 1) :
    r0 β x.1 κ + β * vstar (H hβ0.le hβ1 hS.pos hS.half) ⟨g x.1 κ, g_mem x.2 hκ⟩ ≤
      vstar (H hβ0.le hβ1 hS.pos hS.half) x := by
  set Hy := H hβ0.le hβ1 hS.pos hS.half
  have hc : 0 < β / (1 - β) := div_pos hβ0 (by linarith)
  by_cases hA : κ ∈ Icc ε (1 - ε)
  · have := le_bell Hy x hA
    have e1 : rt β ε x κ = r0 β x.1 κ := by unfold rt; rw [clamp_id hA]
    have e2 : ft hS.pos hS.half x κ = ⟨g x.1 κ, g_mem x.2 hκ⟩ := by
      unfold ft; congr 2; rw [clamp_id hA]
    rw [e1, e2] at this; exact this
  · have hU := mul_le_mul_of_nonneg_left (ustar_le hβ0.le hβ1 hS.pos hS.half ⟨g x.1 κ, g_mem x.2 hκ⟩) hβ0.le
    have hL := ustar_ge hβ0.le hβ1 hS.pos hS.half x
    have a1 : Real.log κ ≤ 0 := Real.log_nonpos hκ.1.le hκ.2.le
    have a2 : Real.log (1 - κ) ≤ 0 := Real.log_nonpos (by linarith [hκ.2]) (by linarith [hκ.1])
    have a3 : Real.log (2 - (1 - κ) * x.1) ≤ Real.log 2 :=
      Real.log_le_log (by linarith [(two_sub x.2 hκ).1]) (two_sub x.2 hκ).2
    have hr : r0 β x.1 κ < Kc β + β / (1 - β) * Real.log 2 := by
      unfold r0
      simp only [Set.mem_Icc, not_and_or, not_le] at hA
      rcases hA with h | h
      · have : Real.log κ < Real.log ε := Real.log_lt_log hκ.1 h
        nlinarith [mul_le_mul_of_nonneg_left (add_le_add a2 a3) hc.le, hS.lo]
      · have : Real.log (1 - κ) < Real.log ε := Real.log_lt_log (by linarith [hκ.2]) (by linarith)
        nlinarith [mul_lt_mul_of_pos_left this hc, mul_le_mul_of_nonneg_left a3 hc.le, hS.hi]
    unfold Kc at hr
    linarith

/-- (iv) Telescoping identity for one period. -/
lemma log_step {W κ : ℝ} (hW : W ∈ Ioc (0 : ℝ) 1) (hκ : κ ∈ Ioo (0 : ℝ) 1) (hβ1 : β < 1) :
    Real.log (κ * W) = r0 β W κ + Real.log W / (1 - β) - β * Real.log (g W κ) / (1 - β) := by
  have hn := r0_cont_at hW hκ
  have h1 : (1 - β) ≠ 0 := by linarith
  have eg : Real.log (g W κ) = Real.log (1 - κ) + Real.log W + Real.log (2 - (1 - κ) * W) := by
    unfold g; rw [Real.log_mul (mul_ne_zero hn.2.1 hW.1.ne') hn.2.2, Real.log_mul hn.2.1 hW.1.ne']
  rw [Real.log_mul hn.1 hW.1.ne', eg]
  unfold r0
  field_simp
  ring

/-- A plan: actions in `(0, 1)` and wealth following `g`. -/
structure Plan (W κ : ℕ → ℝ) : Prop where
  w0 : W 0 ∈ Ioc (0 : ℝ) 1
  act : ∀ t, κ t ∈ Ioo (0 : ℝ) 1
  law : ∀ t, W (t + 1) = g (W t) (κ t)

lemma Plan.mem {W κ : ℕ → ℝ} (P : Plan W κ) : ∀ t, W t ∈ Ioc (0 : ℝ) 1
  | 0 => P.w0
  | t + 1 => by rw [P.law t]; exact g_mem (P.mem t) (P.act t)

/-- (iv) Discounted log utility = transformed reward + boundary terms. -/
theorem log_telescope (hβ1 : β < 1) {W κ : ℕ → ℝ} (P : Plan W κ) (n : ℕ) :
    ∑ t ∈ range n, β ^ t * Real.log (κ t * W t) =
      ∑ t ∈ range n, β ^ t * r0 β (W t) (κ t) + (Real.log (W 0) - β ^ n * Real.log (W n)) / (1 - β) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ, ih, log_step (P.mem n) (P.act n) hβ1, ← P.law n]
    have h1 : (1 - β) ≠ 0 := by linarith
    field_simp
    ring

/-- Bound along any plan (transformed problem). -/
lemma plan_bound (hβ0 : 0 < β) (hβ1 : β < 1) (hS : Small β ε) {W κ : ℕ → ℝ} (P : Plan W κ) (n : ℕ) :
    ∑ t ∈ range n, β ^ t * r0 β (W t) (κ t) + β ^ n * vstar (H hβ0.le hβ1 hS.pos hS.half) ⟨W n, P.mem n⟩ ≤
      vstar (H hβ0.le hβ1 hS.pos hS.half) ⟨W 0, P.mem 0⟩ := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h := bell_all hβ0 hβ1 hS ⟨W n, P.mem n⟩ (P.act n)
    have e : (⟨g (W n) (κ n), g_mem (P.mem n) (P.act n)⟩ : X) = ⟨W (n + 1), P.mem (n + 1)⟩ :=
      Subtype.ext (P.law n).symm
    rw [e] at h
    have h2 := mul_le_mul_of_nonneg_left h (pow_nonneg hβ0.le n)
    rw [Finset.sum_range_succ, pow_succ]
    nlinarith

/-- The value function of the original problem. -/
def V (hβ0 : 0 < β) (hβ1 : β < 1) (hS : Small β ε) (W0 : X) : ℝ :=
  vstar (H hβ0.le hβ1 hS.pos hS.half) W0 + Real.log W0.1 / (1 - β)

/-- (v) No plan whose discounted log utility converges beats `V`. -/
theorem plan_optimal (hβ0 : 0 < β) (hβ1 : β < 1) (hS : Small β ε) {W κ : ℕ → ℝ} (P : Plan W κ) {U : ℝ}
    (hU : Tendsto (fun n => ∑ t ∈ range n, β ^ t * Real.log (κ t * W t)) atTop (𝓝 U)) :
    U ≤ V hβ0 hβ1 hS ⟨W 0, P.mem 0⟩ := by
  set Hy := H hβ0.le hβ1 hS.pos hS.half
  have h1 : 0 < 1 - β := by linarith
  -- terms of a convergent series tend to zero
  have hterm : Tendsto (fun n => β ^ n * Real.log (κ n * W n)) atTop (𝓝 0) := by
    have := (hU.comp (tendsto_add_atTop_nat 1)).sub hU
    simp only [sub_self] at this
    refine this.congr fun n => ?_
    simp only [Function.comp, Finset.sum_range_succ]; ring
  -- hence β^n log W_n → 0 (squeeze: log c_n ≤ log W_n ≤ 0)
  have htail : Tendsto (fun n => β ^ n * Real.log (W n)) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le hterm tendsto_const_nhds (fun n => ?_) (fun n => ?_)
    · have hW := P.mem n; have hk := P.act n
      exact mul_le_mul_of_nonneg_left (Real.log_le_log (mul_pos hk.1 hW.1)
        (by nlinarith [hk.2, hW.1])) (pow_nonneg hβ0.le n)
    · exact mul_nonpos_of_nonneg_of_nonpos (pow_nonneg hβ0.le n) (Real.log_nonpos (P.mem n).1.le (P.mem n).2)
  -- the bound at every horizon
  have hb : ∀ n, ∑ t ∈ range n, β ^ t * Real.log (κ t * W t) ≤
      V hβ0 hβ1 hS ⟨W 0, P.mem 0⟩ + β ^ n * ‖vstar Hy‖ - β ^ n * Real.log (W n) / (1 - β) := fun n => by
    rw [log_telescope hβ1 P n]
    have hp := plan_bound hβ0 hβ1 hS P n
    have hv : -‖vstar Hy‖ ≤ vstar Hy ⟨W n, P.mem n⟩ := by
      have := (vstar Hy).norm_coe_le_norm ⟨W n, P.mem n⟩
      rw [Real.norm_eq_abs] at this; linarith [neg_abs_le (vstar Hy ⟨W n, P.mem n⟩)]
    have hv' := mul_le_mul_of_nonneg_left hv (pow_nonneg hβ0.le n)
    unfold V
    rw [sub_div]
    linarith
  have hlim : Tendsto (fun n => V hβ0 hβ1 hS ⟨W 0, P.mem 0⟩ + β ^ n * ‖vstar Hy‖ -
      β ^ n * Real.log (W n) / (1 - β)) atTop (𝓝 (V hβ0 hβ1 hS ⟨W 0, P.mem 0⟩ + 0 * ‖vstar Hy‖ - 0 / (1 - β))) :=
    (tendsto_const_nhds.add ((tendsto_pow_atTop_nhds_zero_of_lt_one hβ0.le hβ1).mul_const _)).sub
      (htail.div_const _)
  simp only [zero_mul, add_zero, zero_div, sub_zero] at hlim
  exact le_of_tendsto_of_tendsto' hU hlim hb

/-- (v) The greedy stationary policy of the truncated problem attains `V`. -/
theorem greedy_value (hβ0 : 0 < β) (hβ1 : β < 1) (hS : Small β ε) (x0 : X) :
    ∃ σ : X → ℝ, (∀ x, σ x ∈ Icc ε (1 - ε)) ∧
      Plan (fun t => (gpath (ft hS.pos hS.half) σ x0 t).1) (fun t => σ (gpath (ft hS.pos hS.half) σ x0 t)) ∧
      Tendsto (fun n => ∑ t ∈ range n, β ^ t *
        Real.log (σ (gpath (ft hS.pos hS.half) σ x0 t) * (gpath (ft hS.pos hS.half) σ x0 t).1))
        atTop (𝓝 (V hβ0 hβ1 hS x0)) := by
  set Hy := H hβ0.le hβ1 hS.pos hS.half
  obtain ⟨σ, hσ⟩ := greedy Hy
  set G := gpath (ft hS.pos hS.half) σ x0
  have hA : ∀ t, σ (G t) ∈ Icc ε (1 - ε) := fun t => (hσ (G t)).1
  have P : Plan (fun t => (G t).1) (fun t => σ (G t)) := by
    refine ⟨x0.2, fun t => Icc_sub hS.pos (hA t), fun t => ?_⟩
    show (ft hS.pos hS.half (G t) (σ (G t))).1 = g (G t).1 (σ (G t))
    simp only [ft]; rw [clamp_id (hA t)]
  refine ⟨σ, fun x => (hσ x).1, P, ?_⟩
  -- transformed rewards converge to u*(x0) (736 greedy_tendsto)
  have e1 : ∀ n, disc (rt β ε) (ft hS.pos hS.half) β x0 (fun t => σ (G t)) n =
      ∑ t ∈ range n, β ^ t * r0 β (G t).1 (σ (G t)) := fun n => by
    unfold disc
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [path_greedy]; unfold rt; rw [clamp_id (hA t)]
  have h1 : Tendsto (fun n => ∑ t ∈ range n, β ^ t * r0 β (G t).1 (σ (G t))) atTop (𝓝 (vstar Hy x0)) :=
    (greedy_tendsto Hy hσ x0).congr e1
  -- β^n log W_n → 0 along the greedy path: W_n ≥ εⁿ W_0
  have hWlow : ∀ n, ε ^ n * x0.1 ≤ (G n).1 := by
    intro n
    induction n with
    | zero => simp [G, gpath]
    | succ n ih =>
      have hW := (G n).2; have hk := hA n
      have e : (G (n + 1)).1 = g (G n).1 (σ (G n)) := by
        show (ft hS.pos hS.half (G n) (σ (G n))).1 = g (G n).1 (σ (G n))
        simp only [ft]; rw [clamp_id hk]
      rw [e, pow_succ]
      have hz := z_mem hW (Icc_sub hS.pos hk)
      have h2 : ε * (G n).1 ≤ (1 - σ (G n)) * (G n).1 :=
        mul_le_mul_of_nonneg_right (by linarith [hk.2]) hW.1.le
      have h3 : (1 - σ (G n)) * (G n).1 ≤ g (G n).1 (σ (G n)) := by
        unfold g; nlinarith [hz.1, hz.2]
      nlinarith [mul_le_mul_of_nonneg_left ih hS.pos.le, x0.2.1, pow_pos hS.pos n]
  have htail : Tendsto (fun n => β ^ n * Real.log (G n).1) atTop (𝓝 0) := by
    have hup : ∀ n, β ^ n * Real.log (G n).1 ≤ 0 := fun n =>
      mul_nonpos_of_nonneg_of_nonpos (pow_nonneg hβ0.le n) (Real.log_nonpos (G n).2.1.le (G n).2.2)
    have hlo : ∀ n, β ^ n * (n * Real.log ε + Real.log x0.1) ≤ β ^ n * Real.log (G n).1 := fun n => by
      refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg hβ0.le n)
      have := Real.log_le_log (mul_pos (pow_pos hS.pos n) x0.2.1) (hWlow n)
      rwa [Real.log_mul (pow_pos hS.pos n).ne' x0.2.1.ne', Real.log_pow] at this
    have h0 : Tendsto (fun n : ℕ => β ^ n * (n * Real.log ε + Real.log x0.1)) atTop (𝓝 0) := by
      have a : Tendsto (fun n : ℕ => (n : ℝ) * β ^ n) atTop (𝓝 0) :=
        tendsto_self_mul_const_pow_of_lt_one hβ0.le hβ1
      have b := (a.mul_const (Real.log ε)).add
        ((tendsto_pow_atTop_nhds_zero_of_lt_one hβ0.le hβ1).mul_const (Real.log x0.1))
      simp only [zero_mul, add_zero] at b
      exact b.congr fun n => by ring
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le h0 tendsto_const_nhds hlo hup
  have hsum := log_telescope hβ1 P
  have hlim := h1.add ((tendsto_const_nhds (x := Real.log x0.1)).sub htail |>.div_const (1 - β))
  simp only [sub_zero] at hlim
  unfold V
  refine hlim.congr fun n => ?_
  rw [hsum n]
  rfl

end LogInfinite

end

#print axioms LogInfinite.bell_all
#print axioms LogInfinite.plan_optimal
#print axioms LogInfinite.greedy_value
