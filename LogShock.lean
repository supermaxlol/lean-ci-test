import LogInfinite
import StochasticInfinite

/-! Stage 746 (draft): unbounded log rewards on the infinite horizon WITH finitely many random shocks (740 × 739).

708's price-impact model as in 740 (consume `κ W`, next wealth `g(W, κ) = z(2 − z)`, `z = (1 − κ)W`), now hit by a
multiplicative shock: next wealth `ρ(s)·g(W, κ)` with probability `p(s)`, `0 < ρ(s) ≤ 1`. The 740 change of
variables `v(W) = log W/(1 − β) + u(W)` still cancels the log-wealth terms; the shock only adds the constant
`β/(1 − β)·L`, `L = Σ_s p(s) log ρ(s) ≤ 0`, to the transformed reward. So:
(i)   `HS`: the transformed, truncated problem satisfies 739's hypotheses; `u* = vstar`.
(ii)  `ustar_le`, `ustar_ge`: `ε`-free bounds on `u*`.
(iii) `bell_all`: for `ε` small (`eps_exists`, needs `β > 0`), the Bellman inequality holds for every `κ ∈ (0,1)`.
(iv)  History-dependent policies `τ : List Sx → ℝ → ℝ` (action from the shock history and current wealth, in
      `(0,1)`): `JU_le` (transformed value ≤ `u* + βⁿ‖u*‖`), `JL_eq` (expected discounted log utility = transformed
      value + `(log W₀ − E βⁿ log Wₙ)/(1 − β)`), `JL_succ`, `ET_le_EL`.
(v)   `policy_optimal`: every such policy whose expected discounted log utility converges has limit at most
      `V(W₀) = u*(W₀) + log W₀/(1 − β)`; `greedy_value`: the greedy stationary policy of the truncated problem
      attains `V(W₀)`. So an optimal stationary policy exists for log rewards with random shocks, no truncation.
Needs `0 < β < 1`, finitely many shocks, `ρ(s) ∈ (0, 1]` (wealth stays in `(0, 1]`). Only 708's model.
Status: PROVED (REPL-clean 2026-12-02). -/
noncomputable section
open scoped BigOperators
open Set Filter Topology Finset
open scoped BoundedContinuousFunction

namespace LogShock
open LogInfinite (X g r0 clamp clamp_mem clamp_id z_mem g_mem two_sub Icc_sub r0_cont_at clamp_cont log_step
  Rh rt rt_le rt_abs one)
open StochasticInfinite (Hyp vstar bell le_bell greedy J Ev obj greedy_tendsto)

variable {Sx : Type*} [Fintype Sx]

/-- Shock primitives. -/
structure Shock (p ρ : Sx → ℝ) : Prop where
  hp0 : ∀ s, 0 ≤ p s
  hp1 : ∑ s, p s = 1
  hρ0 : ∀ s, 0 < ρ s
  hρ1 : ∀ s, ρ s ≤ 1

def Lr (p ρ : Sx → ℝ) : ℝ := ∑ s, p s * Real.log (ρ s)

variable {p ρ : Sx → ℝ}

lemma Lr_nonpos (S : Shock p ρ) : Lr p ρ ≤ 0 :=
  Finset.sum_nonpos fun s _ => mul_nonpos_of_nonneg_of_nonpos (S.hp0 s) (Real.log_nonpos (S.hρ0 s).le (S.hρ1 s))

lemma next_mem (S : Shock p ρ) {W κ : ℝ} (hW : W ∈ Ioc (0 : ℝ) 1) (hκ : κ ∈ Ioo (0 : ℝ) 1) (s : Sx) :
    ρ s * g W κ ∈ Ioc (0 : ℝ) 1 := by
  have h := g_mem hW hκ
  exact ⟨mul_pos (S.hρ0 s) h.1, by nlinarith [S.hρ0 s, S.hρ1 s, h.1, h.2]⟩

variable {β ε : ℝ}

/-- Transformed reward and shocked transition with the clamped action. -/
def rs (β ε L : ℝ) (x : X) (κ : ℝ) : ℝ := rt β ε x κ + β / (1 - β) * L

def fs (S : Shock p ρ) (hε0 : 0 < ε) (hε : ε ≤ 1 / 2) (x : X) (κ : ℝ) (s : Sx) : X :=
  ⟨ρ s * g x.1 (clamp ε κ), next_mem S x.2 (Icc_sub hε0 (clamp_mem hε κ)) s⟩

/-- (i) 739's hypotheses for the transformed, truncated, shocked problem. -/
theorem HS (S : Shock p ρ) (hβ0 : 0 ≤ β) (hβ1 : β < 1) (hε0 : 0 < ε) (hε : ε ≤ 1 / 2) :
    Hyp (Icc ε (1 - ε)) (rs β ε (Lr p ρ)) (fs S hε0 hε) p β
      (-Real.log ε + β / (1 - β) * (-Real.log ε + Real.log 2) + β / (1 - β) * (-Lr p ρ)) := by
  have H0 := LogInfinite.H hβ0 hβ1 hε0 hε
  have hc : 0 ≤ β / (1 - β) := div_nonneg hβ0 (by linarith)
  have hK : Continuous fun q : X × ℝ => clamp ε q.2 := (clamp_cont ε).comp continuous_snd
  have hW : Continuous fun q : X × ℝ => (q.1 : ℝ) := continuous_subtype_val.comp continuous_fst
  refine ⟨isCompact_Icc, ⟨ε, ⟨le_rfl, by linarith⟩⟩, ?_, fun s => ?_, fun x a => ?_, S.hp0, S.hp1, hβ0, hβ1⟩
  · exact H0.hr.add continuous_const
  · show Continuous fun q : X × ℝ => fs S hε0 hε q.1 q.2 s
    unfold fs g
    exact Continuous.subtype_mk (continuous_const.mul (((continuous_const.sub hK).mul hW).mul
      (continuous_const.sub ((continuous_const.sub hK).mul hW)))) _
  · unfold rs
    have h1 := rt_abs hβ0 hβ1 hε0 hε x a
    have h2 : |β / (1 - β) * Lr p ρ| = β / (1 - β) * (-Lr p ρ) := by
      rw [abs_of_nonpos (mul_nonpos_of_nonneg_of_nonpos hc (Lr_nonpos S))]; ring
    calc |rt β ε x a + β / (1 - β) * Lr p ρ| ≤ |rt β ε x a| + |β / (1 - β) * Lr p ρ| := abs_add_le _ _
      _ ≤ _ := by rw [h2]; linarith

section bounds
variable (S : Shock p ρ) (hβ0 : 0 ≤ β) (hβ1 : β < 1) (hε0 : 0 < ε) (hε : ε ≤ 1 / 2)

lemma vbdd : BddAbove (range fun x => vstar (HS S hβ0 hβ1 hε0 hε) x) ∧
    BddBelow (range fun x => vstar (HS S hβ0 hβ1 hε0 hε) x) := by
  set v := vstar (HS S hβ0 hβ1 hε0 hε)
  have hb : ∀ x, |v x| ≤ ‖v‖ := fun x => by rw [← Real.norm_eq_abs]; exact v.norm_coe_le_norm x
  exact ⟨⟨‖v‖, by rintro _ ⟨x, rfl⟩; exact (le_abs_self _).trans (hb x)⟩,
    ⟨-‖v‖, by rintro _ ⟨x, rfl⟩; linarith [neg_abs_le (v x), hb x]⟩⟩

/-- (ii) Upper bound on `u*`, independent of `ε`. -/
theorem ustar_le (x : X) : vstar (HS S hβ0 hβ1 hε0 hε) x ≤ β / (1 - β) * Real.log 2 / (1 - β) := by
  set Hy := HS S hβ0 hβ1 hε0 hε
  set sp := ⨆ y, vstar Hy y
  have hB := (vbdd S hβ0 hβ1 hε0 hε).1
  have hc : 0 ≤ β / (1 - β) := div_nonneg hβ0 (by linarith)
  have hL := mul_nonpos_of_nonneg_of_nonpos hc (Lr_nonpos S)
  have step : ∀ y, vstar Hy y ≤ β / (1 - β) * Real.log 2 + β * sp := fun y => by
    rw [bell Hy y]
    apply csSup_le (Hy.hne.image _)
    rintro _ ⟨a, -, rfl⟩
    have hE : Ev (fs S hε0 hε) p (vstar Hy) y a ≤ sp := by
      unfold Ev
      calc ∑ s, p s * vstar Hy (fs S hε0 hε y a s) ≤ ∑ s, p s * sp :=
            Finset.sum_le_sum fun s _ => mul_le_mul_of_nonneg_left (le_ciSup hB _) (S.hp0 s)
        _ = sp := by rw [← Finset.sum_mul, S.hp1, one_mul]
    have := mul_le_mul_of_nonneg_left hE hβ0
    have e : rs β ε (Lr p ρ) y a = rt β ε y a + β / (1 - β) * Lr p ρ := rfl
    unfold obj; rw [e]; linarith [rt_le hβ0 hβ1 hε0 hε y a]
  have hs : sp ≤ β / (1 - β) * Real.log 2 + β * sp := ciSup_le step
  have h1 : 0 < 1 - β := by linarith
  have hs' : sp ≤ β / (1 - β) * Real.log 2 / (1 - β) := by rw [le_div_iff₀ h1]; linarith
  exact (le_ciSup hB x).trans hs'

/-- (ii) Lower bound on `u*`, independent of `ε`. -/
theorem ustar_ge (x : X) :
    (Rh β + β / (1 - β) * Lr p ρ) / (1 - β) ≤ vstar (HS S hβ0 hβ1 hε0 hε) x := by
  set Hy := HS S hβ0 hβ1 hε0 hε
  set i := ⨅ y, vstar Hy y
  have hB := (vbdd S hβ0 hβ1 hε0 hε).2
  have hhalf : (1 / 2 : ℝ) ∈ Icc ε (1 - ε) := ⟨hε, by linarith⟩
  have hc : 0 ≤ β / (1 - β) := div_nonneg hβ0 (by linarith)
  have step : ∀ y, Rh β + β / (1 - β) * Lr p ρ + β * i ≤ vstar Hy y := fun y => by
    have h1 := le_bell Hy y hhalf
    have hE : i ≤ Ev (fs S hε0 hε) p (vstar Hy) y (1 / 2) := by
      unfold Ev
      calc i = ∑ s, p s * i := by rw [← Finset.sum_mul, S.hp1, one_mul]
        _ ≤ _ := Finset.sum_le_sum fun s _ => mul_le_mul_of_nonneg_left (ciInf_le hB _) (S.hp0 s)
    have h2 := mul_le_mul_of_nonneg_left hE hβ0
    have h3 : Rh β ≤ rt β ε y (1 / 2) := by
      unfold rt r0 Rh
      rw [clamp_id hhalf]
      have hk : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
      have := Real.log_nonneg (two_sub y.2 hk).1
      have e : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
      rw [e]
      nlinarith [mul_nonneg hc this]
    have e : rs β ε (Lr p ρ) y (1 / 2) = rt β ε y (1 / 2) + β / (1 - β) * Lr p ρ := rfl
    unfold obj at h1; rw [e] at h1
    linarith
  have : Nonempty X := ⟨one⟩
  have hi : Rh β + β / (1 - β) * Lr p ρ + β * i ≤ i := le_ciInf step
  have h1 : 0 < 1 - β := by linarith
  have hi' : (Rh β + β / (1 - β) * Lr p ρ) / (1 - β) ≤ i := by rw [div_le_iff₀ h1]; linarith
  exact hi'.trans (ciInf_le hB x)

end bounds

/-- The constant `ε` must beat. -/
def Kc (β L : ℝ) : ℝ :=
  (Rh β + β / (1 - β) * L) / (1 - β) - β * (β / (1 - β) * Real.log 2 / (1 - β)) - β / (1 - β) * Real.log 2
    - β / (1 - β) * L

structure Small (β L ε : ℝ) : Prop where
  pos : 0 < ε
  half : ε ≤ 1 / 2
  lo : Real.log ε < Kc β L
  hi : β / (1 - β) * Real.log ε < Kc β L

theorem eps_exists (hβ0 : 0 < β) (hβ1 : β < 1) (L : ℝ) : ∃ ε, Small β L ε := by
  have hc : 0 < β / (1 - β) := div_pos hβ0 (by linarith)
  set K := min (Kc β L) (Kc β L / (β / (1 - β))) - 1 with hK
  refine ⟨min (1 / 2) (Real.exp K), lt_min (by norm_num) (Real.exp_pos _), min_le_left _ _, ?_, ?_⟩ <;>
  · have hl : Real.log (min (1 / 2) (Real.exp K)) ≤ K := by
      calc Real.log (min (1 / 2) (Real.exp K)) ≤ Real.log (Real.exp K) :=
            Real.log_le_log (lt_min (by norm_num) (Real.exp_pos _)) (min_le_right _ _)
        _ = K := Real.log_exp K
    first
    | (have := min_le_left (Kc β L) (Kc β L / (β / (1 - β))); linarith [hK])
    | (have h2 := min_le_right (Kc β L) (Kc β L / (β / (1 - β)))
       have h3 : Real.log (min (1 / 2) (Real.exp K)) < Kc β L / (β / (1 - β)) := by linarith [hK]
       have := mul_lt_mul_of_pos_left h3 hc
       rwa [mul_div_cancel₀ _ hc.ne'] at this)

/-- (iii) The truncation does not bind. -/
theorem bell_all (S : Shock p ρ) (hβ0 : 0 < β) (hβ1 : β < 1) (hS : Small β (Lr p ρ) ε) (x : X) {κ : ℝ}
    (hκ : κ ∈ Ioo (0 : ℝ) 1) :
    r0 β x.1 κ + β / (1 - β) * Lr p ρ +
      β * ∑ s, p s * vstar (HS S hβ0.le hβ1 hS.pos hS.half) ⟨ρ s * g x.1 κ, next_mem S x.2 hκ s⟩ ≤
      vstar (HS S hβ0.le hβ1 hS.pos hS.half) x := by
  set Hy := HS S hβ0.le hβ1 hS.pos hS.half
  have hc : 0 < β / (1 - β) := div_pos hβ0 (by linarith)
  by_cases hA : κ ∈ Icc ε (1 - ε)
  · have := le_bell Hy x hA
    have e1 : rs β ε (Lr p ρ) x κ = r0 β x.1 κ + β / (1 - β) * Lr p ρ := by unfold rs rt; rw [clamp_id hA]
    have e2 : Ev (fs S hS.pos hS.half) p (vstar Hy) x κ =
        ∑ s, p s * vstar Hy ⟨ρ s * g x.1 κ, next_mem S x.2 hκ s⟩ := by
      unfold Ev fs
      refine Finset.sum_congr rfl fun s _ => ?_
      congr 3; rw [clamp_id hA]
    unfold obj at this
    rw [e1, e2] at this; exact this
  · have hE : ∑ s, p s * vstar Hy ⟨ρ s * g x.1 κ, next_mem S x.2 hκ s⟩ ≤
        β / (1 - β) * Real.log 2 / (1 - β) := by
      calc _ ≤ ∑ s, p s * (β / (1 - β) * Real.log 2 / (1 - β)) :=
            Finset.sum_le_sum fun s _ => mul_le_mul_of_nonneg_left
              (ustar_le S hβ0.le hβ1 hS.pos hS.half _) (S.hp0 s)
        _ = _ := by rw [← Finset.sum_mul, S.hp1, one_mul]
    have hU := mul_le_mul_of_nonneg_left hE hβ0.le
    have hL := ustar_ge S hβ0.le hβ1 hS.pos hS.half x
    have a1 : Real.log κ ≤ 0 := Real.log_nonpos hκ.1.le hκ.2.le
    have a2 : Real.log (1 - κ) ≤ 0 := Real.log_nonpos (by linarith [hκ.2]) (by linarith [hκ.1])
    have a3 : Real.log (2 - (1 - κ) * x.1) ≤ Real.log 2 :=
      Real.log_le_log (by linarith [(two_sub x.2 hκ).1]) (two_sub x.2 hκ).2
    have hr : r0 β x.1 κ < Kc β (Lr p ρ) + β / (1 - β) * Real.log 2 := by
      unfold r0
      simp only [Set.mem_Icc, not_and_or, not_le] at hA
      rcases hA with h | h
      · have : Real.log κ < Real.log ε := Real.log_lt_log hκ.1 h
        nlinarith [mul_le_mul_of_nonneg_left (add_le_add a2 a3) hc.le, hS.lo]
      · have : Real.log (1 - κ) < Real.log ε := Real.log_lt_log (by linarith [hκ.2]) (by linarith)
        nlinarith [mul_lt_mul_of_pos_left this hc, mul_le_mul_of_nonneg_left a3 hc.le, hS.hi]
    unfold Kc at hr
    linarith

/-! ### History-dependent policies on wealth -/

/-- Transformed value. -/
def JU (β L : ℝ) (p ρ : Sx → ℝ) : ℕ → (List Sx → ℝ → ℝ) → ℝ → ℝ
  | 0, _, _ => 0
  | n + 1, τ, W => r0 β W (τ [] W) + β / (1 - β) * L +
      β * ∑ s, p s * JU β L p ρ n (fun h => τ (h ++ [s])) (ρ s * g W (τ [] W))

/-- Expected discounted log utility. -/
def JL (β : ℝ) (p ρ : Sx → ℝ) : ℕ → (List Sx → ℝ → ℝ) → ℝ → ℝ
  | 0, _, _ => 0
  | n + 1, τ, W => Real.log (τ [] W * W) +
      β * ∑ s, p s * JL β p ρ n (fun h => τ (h ++ [s])) (ρ s * g W (τ [] W))

/-- Expected `βⁿ log Wₙ`. -/
def EL (β : ℝ) (p ρ : Sx → ℝ) : ℕ → (List Sx → ℝ → ℝ) → ℝ → ℝ
  | 0, _, W => Real.log W
  | n + 1, τ, W => β * ∑ s, p s * EL β p ρ n (fun h => τ (h ++ [s])) (ρ s * g W (τ [] W))

/-- Expected `βⁿ log (κₙ Wₙ)`. -/
def ET (β : ℝ) (p ρ : Sx → ℝ) : ℕ → (List Sx → ℝ → ℝ) → ℝ → ℝ
  | 0, τ, W => Real.log (τ [] W * W)
  | n + 1, τ, W => β * ∑ s, p s * ET β p ρ n (fun h => τ (h ++ [s])) (ρ s * g W (τ [] W))

def Adm (τ : List Sx → ℝ → ℝ) : Prop := ∀ h W, W ∈ Ioc (0 : ℝ) 1 → τ h W ∈ Ioo (0 : ℝ) 1

/-- (iv) Transformed value of any admissible policy. -/
theorem JU_le (S : Shock p ρ) (hβ0 : 0 < β) (hβ1 : β < 1) (hS : Small β (Lr p ρ) ε) (n : ℕ) :
    ∀ τ, Adm τ → ∀ W (hW : W ∈ Ioc (0 : ℝ) 1),
      JU β (Lr p ρ) p ρ n τ W ≤ vstar (HS S hβ0.le hβ1 hS.pos hS.half) ⟨W, hW⟩ +
        β ^ n * ‖vstar (HS S hβ0.le hβ1 hS.pos hS.half)‖ := by
  set Hy := HS S hβ0.le hβ1 hS.pos hS.half
  induction n with
  | zero =>
    intro τ _ W hW
    have := (vstar Hy).norm_coe_le_norm ⟨W, hW⟩
    rw [Real.norm_eq_abs] at this
    simp only [JU, pow_zero, one_mul]; linarith [neg_abs_le (vstar Hy ⟨W, hW⟩)]
  | succ n ih =>
    intro τ hτ W hW
    have hk := hτ [] W hW
    have hE : ∑ s, p s * JU β (Lr p ρ) p ρ n (fun h => τ (h ++ [s])) (ρ s * g W (τ [] W)) ≤
        ∑ s, p s * vstar Hy ⟨ρ s * g W (τ [] W), next_mem S hW hk s⟩ + β ^ n * ‖vstar Hy‖ := by
      calc _ ≤ ∑ s, p s * (vstar Hy ⟨ρ s * g W (τ [] W), next_mem S hW hk s⟩ + β ^ n * ‖vstar Hy‖) :=
            Finset.sum_le_sum fun s _ => mul_le_mul_of_nonneg_left
              (ih _ (fun h W' hW' => hτ _ W' hW') _ _) (S.hp0 s)
        _ = _ := by rw [Finset.sum_congr rfl fun s _ => mul_add (p s) _ _, Finset.sum_add_distrib,
              ← Finset.sum_mul, S.hp1, one_mul]
    have h1 := bell_all S hβ0 hβ1 hS ⟨W, hW⟩ hk
    have h2 := mul_le_mul_of_nonneg_left hE hβ0.le
    simp only [JU]
    rw [pow_succ]
    nlinarith

/-- (iv) Log utility = transformed value + boundary terms. -/
theorem JL_eq (S : Shock p ρ) (hβ1 : β < 1) (n : ℕ) :
    ∀ τ, Adm τ → ∀ W, W ∈ Ioc (0 : ℝ) 1 →
      JL β p ρ n τ W = JU β (Lr p ρ) p ρ n τ W + (Real.log W - EL β p ρ n τ W) / (1 - β) := by
  induction n with
  | zero => intro τ _ W _; simp [JL, JU, EL]
  | succ n ih =>
    intro τ hτ W hW
    have hk := hτ [] W hW
    have hg := g_mem hW hk
    set G := g W (τ [] W)
    have e : ∀ s, p s * JL β p ρ n (fun h => τ (h ++ [s])) (ρ s * G) =
        p s * JU β (Lr p ρ) p ρ n (fun h => τ (h ++ [s])) (ρ s * G) +
        (p s * Real.log (ρ s) + p s * Real.log G - p s * EL β p ρ n (fun h => τ (h ++ [s])) (ρ s * G)) /
          (1 - β) := fun s => by
      rw [ih _ (fun h W' hW' => hτ _ W' hW') _ (next_mem S hW hk s),
        Real.log_mul (S.hρ0 s).ne' hg.1.ne']
      ring
    have hsum : ∑ s, p s * JL β p ρ n (fun h => τ (h ++ [s])) (ρ s * G) =
        ∑ s, p s * JU β (Lr p ρ) p ρ n (fun h => τ (h ++ [s])) (ρ s * G) +
        (Lr p ρ + Real.log G - ∑ s, p s * EL β p ρ n (fun h => τ (h ++ [s])) (ρ s * G)) / (1 - β) := by
      rw [Finset.sum_congr rfl fun s _ => e s, Finset.sum_add_distrib, ← Finset.sum_div,
        Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.sum_mul, S.hp1, one_mul]
      rfl
    have hls := log_step (β := β) hW hk hβ1
    have h1 : (1 - β) ≠ 0 := by linarith
    simp only [JL, JU, EL]
    rw [hsum, hls]
    field_simp
    ring

/-- (iv) Successive differences of the log value. -/
theorem JL_succ (n : ℕ) : ∀ τ W, JL β p ρ (n + 1) τ W = JL β p ρ n τ W + ET β p ρ n τ W := by
  induction n with
  | zero => intro τ W; simp [JL, ET]
  | succ n ih =>
    intro τ W
    show Real.log (τ [] W * W) + β * ∑ s, p s * JL β p ρ (n + 1) (fun h => τ (h ++ [s])) (ρ s * g W (τ [] W)) =
      (Real.log (τ [] W * W) + β * ∑ s, p s * JL β p ρ n (fun h => τ (h ++ [s])) (ρ s * g W (τ [] W))) +
        β * ∑ s, p s * ET β p ρ n (fun h => τ (h ++ [s])) (ρ s * g W (τ [] W))
    simp only [ih, mul_add, Finset.sum_add_distrib]
    ring

theorem ET_le_EL (S : Shock p ρ) (hβ0 : 0 ≤ β) (n : ℕ) :
    ∀ τ, Adm τ → ∀ W, W ∈ Ioc (0 : ℝ) 1 → ET β p ρ n τ W ≤ EL β p ρ n τ W ∧ EL β p ρ n τ W ≤ 0 := by
  induction n with
  | zero =>
    intro τ hτ W hW
    have hk := hτ [] W hW
    exact ⟨Real.log_le_log (mul_pos hk.1 hW.1) (by nlinarith [hk.2, hW.1]),
      Real.log_nonpos hW.1.le hW.2⟩
  | succ n ih =>
    intro τ hτ W hW
    have hk := hτ [] W hW
    have hs := fun s => ih (fun h => τ (h ++ [s])) (fun h W' hW' => hτ _ W' hW') _ (next_mem S hW hk s)
    refine ⟨mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun s _ =>
      mul_le_mul_of_nonneg_left (hs s).1 (S.hp0 s)) hβ0, ?_⟩
    exact mul_nonpos_of_nonneg_of_nonpos hβ0
      (Finset.sum_nonpos fun s _ => mul_nonpos_of_nonneg_of_nonpos (S.hp0 s) (hs s).2)

/-- The value function of the original problem. -/
def V (S : Shock p ρ) (hβ0 : 0 < β) (hβ1 : β < 1) (hS : Small β (Lr p ρ) ε) (W0 : X) : ℝ :=
  vstar (HS S hβ0.le hβ1 hS.pos hS.half) W0 + Real.log W0.1 / (1 - β)

/-- (v) No admissible history-dependent policy whose expected log utility converges beats `V`. -/
theorem policy_optimal (S : Shock p ρ) (hβ0 : 0 < β) (hβ1 : β < 1) (hS : Small β (Lr p ρ) ε)
    {τ : List Sx → ℝ → ℝ} (hτ : Adm τ) (W0 : X) {U : ℝ}
    (hU : Tendsto (fun n => JL β p ρ n τ W0.1) atTop (𝓝 U)) : U ≤ V S hβ0 hβ1 hS W0 := by
  set Hy := HS S hβ0.le hβ1 hS.pos hS.half
  have hET : Tendsto (fun n => ET β p ρ n τ W0.1) atTop (𝓝 0) := by
    have := (hU.comp (tendsto_add_atTop_nat 1)).sub hU
    simp only [sub_self] at this
    refine this.congr fun n => ?_
    simp only [Function.comp, JL_succ n τ W0.1]; ring
  have hEL : Tendsto (fun n => EL β p ρ n τ W0.1) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le hET tendsto_const_nhds
      (fun n => (ET_le_EL S hβ0.le n τ hτ W0.1 W0.2).1) (fun n => (ET_le_EL S hβ0.le n τ hτ W0.1 W0.2).2)
  have hb : ∀ n, JL β p ρ n τ W0.1 ≤
      vstar Hy W0 + β ^ n * ‖vstar Hy‖ + (Real.log W0.1 - EL β p ρ n τ W0.1) / (1 - β) := fun n => by
    rw [JL_eq S hβ1 n τ hτ W0.1 W0.2]
    have := JU_le S hβ0 hβ1 hS n τ hτ W0.1 W0.2
    linarith
  have hlim : Tendsto (fun n => vstar Hy W0 + β ^ n * ‖vstar Hy‖ +
      (Real.log W0.1 - EL β p ρ n τ W0.1) / (1 - β)) atTop
      (𝓝 (vstar Hy W0 + 0 * ‖vstar Hy‖ + (Real.log W0.1 - 0) / (1 - β))) :=
    (tendsto_const_nhds.add ((tendsto_pow_atTop_nhds_zero_of_lt_one hβ0.le hβ1).mul_const _)).add
      ((tendsto_const_nhds.sub hEL).div_const _)
  simp only [zero_mul, add_zero, sub_zero] at hlim
  exact le_of_tendsto_of_tendsto' hU hlim hb

/-- Transformed value of a policy that follows a stationary rule `σ` agrees with 739's `J`. -/
lemma JU_eq_J (S : Shock p ρ) (hβ0 : 0 ≤ β) (hβ1 : β < 1) (hε0 : 0 < ε) (hε : ε ≤ 1 / 2)
    {σ : X → ℝ} (hσ : ∀ x, σ x ∈ Icc ε (1 - ε)) (n : ℕ) :
    ∀ τ : List Sx → ℝ → ℝ, (∀ h (x : X), τ h x.1 = σ x) → ∀ x : X,
      JU β (Lr p ρ) p ρ n τ x.1 = J (rs β ε (Lr p ρ)) (fs S hε0 hε) p β n (fun _ => σ) x := by
  induction n with
  | zero => intro τ _ x; rfl
  | succ n ih =>
    intro τ hτ x
    have e0 : τ [] x.1 = σ x := hτ [] x
    have e1 : rs β ε (Lr p ρ) x (σ x) = r0 β x.1 (σ x) + β / (1 - β) * Lr p ρ := by
      unfold rs rt; rw [clamp_id (hσ x)]
    have e2 : ∀ s, (fs S hε0 hε x (σ x) s).1 = ρ s * g x.1 (σ x) := fun s => by
      unfold fs; simp only; rw [clamp_id (hσ x)]
    show r0 β x.1 (τ [] x.1) + β / (1 - β) * Lr p ρ +
        β * ∑ s, p s * JU β (Lr p ρ) p ρ n (fun h => τ (h ++ [s])) (ρ s * g x.1 (τ [] x.1)) =
      rs β ε (Lr p ρ) x (σ x) + β * ∑ s, p s * J (rs β ε (Lr p ρ)) (fs S hε0 hε) p β n (fun _ => σ)
        (fs S hε0 hε x (σ x) s)
    rw [e0, e1]
    congr 2
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [← ih (fun h => τ (h ++ [s])) (fun h y => hτ _ y), e2]

/-- Along a policy with actions in `[ε, 1 − ε]`, expected `βⁿ log Wₙ` is bounded below. -/
lemma EL_lower (S : Shock p ρ) (hβ0 : 0 ≤ β) {ρl : ℝ} (hρl0 : 0 < ρl) (hρl : ∀ s, ρl ≤ ρ s)
    (hε0 : 0 < ε) (n : ℕ) :
    ∀ τ : List Sx → ℝ → ℝ, (∀ h W, W ∈ Ioc (0 : ℝ) 1 → τ h W ∈ Icc ε (1 - ε)) →
      ∀ W, W ∈ Ioc (0 : ℝ) 1 → β ^ n * (n * Real.log (ε * ρl) + Real.log W) ≤ EL β p ρ n τ W := by
  induction n with
  | zero => intro τ _ W _; simp [EL]
  | succ n ih =>
    intro τ hτ W hW
    have hk := hτ [] W hW
    have hk' := Icc_sub hε0 hk
    have hz := z_mem hW hk'
    have hlow : ∀ s, ε * ρl * W ≤ ρ s * g W (τ [] W) := fun s => by
      have h2 : ε * W ≤ (1 - τ [] W) * W := mul_le_mul_of_nonneg_right (by linarith [hk.2]) hW.1.le
      have h3 : (1 - τ [] W) * W ≤ g W (τ [] W) := by unfold g; nlinarith [hz.1, hz.2]
      have hg := g_mem hW hk'
      nlinarith [hρl s, S.hρ0 s, hg.1]
    have hlog : ∀ s, Real.log (ε * ρl) + Real.log W ≤ Real.log (ρ s * g W (τ [] W)) := fun s => by
      rw [← Real.log_mul (mul_pos hε0 hρl0).ne' hW.1.ne']
      exact Real.log_le_log (mul_pos (mul_pos hε0 hρl0) hW.1) (hlow s)
    have hs : ∀ s, β ^ n * ((n + 1) * Real.log (ε * ρl) + Real.log W) ≤
        EL β p ρ n (fun h => τ (h ++ [s])) (ρ s * g W (τ [] W)) := fun s => by
      have := ih (fun h => τ (h ++ [s])) (fun h W' hW' => hτ _ W' hW') _ (next_mem S hW hk' s)
      have := mul_le_mul_of_nonneg_left (hlog s) (pow_nonneg hβ0 n)
      nlinarith
    have hsum : β ^ n * ((n + 1) * Real.log (ε * ρl) + Real.log W) ≤
        ∑ s, p s * EL β p ρ n (fun h => τ (h ++ [s])) (ρ s * g W (τ [] W)) := by
      calc _ = ∑ s, p s * (β ^ n * ((n + 1) * Real.log (ε * ρl) + Real.log W)) := by
            rw [← Finset.sum_mul, S.hp1, one_mul]
        _ ≤ _ := Finset.sum_le_sum fun s _ => mul_le_mul_of_nonneg_left (hs s) (S.hp0 s)
    have := mul_le_mul_of_nonneg_left hsum hβ0
    simp only [EL]
    push_cast
    rw [pow_succ]
    nlinarith

/-- (v) The greedy stationary policy attains `V`. -/
theorem greedy_value (S : Shock p ρ) (hβ0 : 0 < β) (hβ1 : β < 1) (hS : Small β (Lr p ρ) ε)
    {ρl : ℝ} (hρl0 : 0 < ρl) (hρl : ∀ s, ρl ≤ ρ s) (W0 : X) :
    ∃ τ : List Sx → ℝ → ℝ, Adm τ ∧ (∀ h W, W ∈ Ioc (0 : ℝ) 1 → τ h W ∈ Icc ε (1 - ε)) ∧
      Tendsto (fun n => JL β p ρ n τ W0.1) atTop (𝓝 (V S hβ0 hβ1 hS W0)) := by
  set Hy := HS S hβ0.le hβ1 hS.pos hS.half
  obtain ⟨σ, hσ⟩ := greedy Hy
  let τ : List Sx → ℝ → ℝ := fun _ W => if h : W ∈ Ioc (0 : ℝ) 1 then σ ⟨W, h⟩ else 1 / 2
  have hτI : ∀ h W, W ∈ Ioc (0 : ℝ) 1 → τ h W ∈ Icc ε (1 - ε) := fun h W hW => by
    simp only [τ, dif_pos hW]; exact (hσ _).1
  have hτA : Adm τ := fun h W hW => Icc_sub hS.pos (hτI h W hW)
  have hτσ : ∀ h (x : X), τ h x.1 = σ x := fun h x => by simp only [τ, dif_pos x.2]
  refine ⟨τ, hτA, hτI, ?_⟩
  have h1 : Tendsto (fun n => JU β (Lr p ρ) p ρ n τ W0.1) atTop (𝓝 (vstar Hy W0)) :=
    (greedy_tendsto Hy hσ W0).congr fun n =>
      (JU_eq_J S hβ0.le hβ1 hS.pos hS.half (fun x => (hσ x).1) n τ hτσ W0).symm
  have hEL : Tendsto (fun n => EL β p ρ n τ W0.1) atTop (𝓝 0) := by
    have h0 : Tendsto (fun n : ℕ => β ^ n * (n * Real.log (ε * ρl) + Real.log W0.1)) atTop (𝓝 0) := by
      have a : Tendsto (fun n : ℕ => (n : ℝ) * β ^ n) atTop (𝓝 0) :=
        tendsto_self_mul_const_pow_of_lt_one hβ0.le hβ1
      have b := (a.mul_const (Real.log (ε * ρl))).add
        ((tendsto_pow_atTop_nhds_zero_of_lt_one hβ0.le hβ1).mul_const (Real.log W0.1))
      simp only [zero_mul, add_zero] at b
      exact b.congr fun n => by ring
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le h0 tendsto_const_nhds
      (fun n => EL_lower S hβ0.le hρl0 hρl hS.pos n τ hτI W0.1 W0.2)
      (fun n => (ET_le_EL S hβ0.le n τ hτA W0.1 W0.2).2)
  have hlim := h1.add ((tendsto_const_nhds (x := Real.log W0.1)).sub hEL |>.div_const (1 - β))
  simp only [sub_zero] at hlim
  unfold V
  exact hlim.congr fun n => (JL_eq S hβ1 n τ hτA W0.1 W0.2).symm

end LogShock

end

#print axioms LogShock.bell_all
#print axioms LogShock.policy_optimal
#print axioms LogShock.greedy_value
