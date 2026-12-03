import CRRAValueIteration

/-! Stage 769 (draft): verification theorem for the CRRA saver of Stage 768 (768's open item).

Stage 768 found the Bellman solution `v* W = A* W^{1−γ}/(1−γ)` on `W ∈ (0, ∞)`. Here `v*` is compared with what saving
plans actually deliver. A plan `σ` picks the saved fraction `σ h ∈ (0, 1)` after every finite shock history `h`
(history-dependent plans are allowed). `val v σ n h W` is the expected utility of `n` periods of `σ` from history `h`
and wealth `W`, plus the discounted terminal value `v` of wealth after `n` periods. `val 0` is the plain `n`-period
utility, and `tail v` is the discounted expected terminal value alone.

(i)   `split`: `val v = val 0 + tail v` (expected utility is linear in the terminal value).
(ii)  `val_le`: for EVERY plan, every horizon and every `W > 0`, `val v* σ n h W ≤ v* W`. The proof is induction on
      `n` with the Bellman inequality of 768 (`T_hom`, `next_Astar`) at each step.
(iii) `util_le` (`γ < 1`): `v* ≥ 0`, so the tail is nonnegative and every plan's `n`-period utility is at most `v* W`.
      `limit_le` (any `γ`): if a plan's expected discounted terminal value `β^n E v*(W_n)` tends to `0`
      (transversality) and its `n`-period utility converges to `L`, then `L ≤ v* W`.
(iv)  `greedy_attains`: the stationary plan `s* = a/(1+a)`, `a = (κ A*)^{1/γ}`, has `n`-period utility
      `c_n W^{1−γ}/(1−γ)` with `c_n = A*(1 − qⁿ)`, `q = κ s*^{1−γ} ∈ (0, 1)`, so its utility converges to `v* W`.

So `v*` is the value of the saving problem: no plan does better (for `γ < 1` at every horizon, for `γ > 1` among plans
meeting transversality), and the greedy plan attains it in the limit. Not claimed: for `γ > 1`, plans that violate
transversality (the tail does not vanish) are not covered; infinitely many shock values.
Status: draft. -/
noncomputable section
open scoped BigOperators
open Set Filter Topology

namespace CRRAVerification
open CRRAValueIteration

variable {J : Type*} [Fintype J] {γ β R : ℝ} {p ρ : J → ℝ}

/-- The Bellman value `v*` of Stage 768. -/
abbrev vstar (γ β R : ℝ) (p ρ : J → ℝ) : ℝ → ℝ := hom γ (Astar γ (kap γ β R p ρ))

/-- `n` periods of plan `σ` from history `h` at wealth `W`, with terminal value `v`. -/
def val (γ β R : ℝ) (p ρ : J → ℝ) (v : ℝ → ℝ) (σ : List J → ℝ) : ℕ → List J → ℝ → ℝ
  | 0, _, W => v W
  | n + 1, h, W => ((1 - σ h) * W) ^ (1 - γ) / (1 - γ) +
      β * ∑ j, p j * val γ β R p ρ v σ n (j :: h) (ρ j * R * σ h * W)

/-- The discounted expected terminal value alone. -/
def tail (β R : ℝ) (p ρ : J → ℝ) (v : ℝ → ℝ) (σ : List J → ℝ) : ℕ → List J → ℝ → ℝ
  | 0, _, W => v W
  | n + 1, h, W => β * ∑ j, p j * tail β R p ρ v σ n (j :: h) (ρ j * R * σ h * W)

/-- (i) Utility plus tail. -/
theorem split (v : ℝ → ℝ) (σ : List J → ℝ) :
    ∀ n h W, val γ β R p ρ v σ n h W = val γ β R p ρ (fun _ => 0) σ n h W + tail β R p ρ v σ n h W
  | 0, h, W => by simp [val, tail]
  | n + 1, h, W => by
    simp only [val, tail]
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    have : ∀ j, β * (p j * val γ β R p ρ v σ n (j :: h) (ρ j * R * σ h * W)) =
        β * (p j * val γ β R p ρ (fun _ => 0) σ n (j :: h) (ρ j * R * σ h * W)) +
          β * (p j * tail β R p ρ v σ n (j :: h) (ρ j * R * σ h * W)) := by
      intro j; rw [split v σ n (j :: h)]; ring
    simp only [this, Finset.sum_add_distrib]
    ring

lemma wpos (H : Hyp γ β R p ρ) {s W : ℝ} (hs : 0 < s) (hW : 0 < W) (j : J) : 0 < ρ j * R * s * W :=
  mul_pos (mul_pos (mul_pos (H.hρ j) H.hR) hs) hW

/-- (ii) No plan beats `v*` once the terminal value `v*` is counted. -/
theorem val_le (H : Hyp γ β R p ρ) {σ : List J → ℝ} (hσ : ∀ h, σ h ∈ Ioo (0 : ℝ) 1) :
    ∀ n h W, 0 < W → val γ β R p ρ (vstar γ β R p ρ) σ n h W ≤ vstar γ β R p ρ W
  | 0, h, W, _ => le_rfl
  | n + 1, h, W, hW => by
    have hs := hσ h
    have hsum : ∑ j, p j * val γ β R p ρ (vstar γ β R p ρ) σ n (j :: h) (ρ j * R * σ h * W) ≤
        ∑ j, p j * vstar γ β R p ρ (ρ j * R * σ h * W) :=
      Finset.sum_le_sum fun j _ =>
        mul_le_mul_of_nonneg_left (val_le H hσ n (j :: h) _ (wpos H hs.1 hW j)) (H.hp j)
    have hstep : val γ β R p ρ (vstar γ β R p ρ) σ (n + 1) h W ≤
        obj γ β R p ρ (vstar γ β R p ρ) W (σ h) := by
      simp only [val, obj]
      linarith [mul_le_mul_of_nonneg_left hsum H.hβ.le]
    have hG := T_hom H (Astar_pos H.hγ (kap_pos H) H.hκ) hW
    rw [next_Astar H.hγ (kap_pos H) H.hκ] at hG
    exact hstep.trans (hG.2 ⟨σ h, hs, rfl⟩)

lemma vstar_nonneg (H : Hyp γ β R p ρ) (hγ1 : γ < 1) {W : ℝ} (hW : 0 < W) : 0 ≤ vstar γ β R p ρ W := by
  have hA := Astar_pos H.hγ (kap_pos H) H.hκ
  have hWe := Real.rpow_pos_of_pos hW (1 - γ)
  have h1 : (0 : ℝ) < 1 - γ := by linarith
  unfold vstar hom
  positivity

lemma tail_nonneg (H : Hyp γ β R p ρ) {v : ℝ → ℝ} (hv : ∀ x, 0 < x → 0 ≤ v x) {σ : List J → ℝ}
    (hσ : ∀ h, σ h ∈ Ioo (0 : ℝ) 1) : ∀ n h W, 0 < W → 0 ≤ tail β R p ρ v σ n h W
  | 0, _, W, hW => hv W hW
  | n + 1, h, W, hW => by
    simp only [tail]
    exact mul_nonneg H.hβ.le (Finset.sum_nonneg fun j _ => mul_nonneg (H.hp j)
      (tail_nonneg H hv hσ n (j :: h) _ (wpos H (hσ h).1 hW j)))

/-- (iii) For `γ < 1`, every plan's `n`-period utility is at most `v*`. -/
theorem util_le (H : Hyp γ β R p ρ) (hγ1 : γ < 1) {σ : List J → ℝ} (hσ : ∀ h, σ h ∈ Ioo (0 : ℝ) 1)
    (n : ℕ) (h : List J) {W : ℝ} (hW : 0 < W) :
    val γ β R p ρ (fun _ => 0) σ n h W ≤ vstar γ β R p ρ W := by
  have e := split (γ := γ) (β := β) (R := R) (p := p) (ρ := ρ) (vstar γ β R p ρ) σ n h W
  have t := tail_nonneg H (fun x hx => vstar_nonneg H hγ1 hx) hσ n h W hW
  have v := val_le H hσ n h W hW
  linarith

/-- (iii) Any `γ`: under transversality the limit utility of a plan is at most `v*`. -/
theorem limit_le (H : Hyp γ β R p ρ) {σ : List J → ℝ} (hσ : ∀ h, σ h ∈ Ioo (0 : ℝ) 1) {W L : ℝ}
    (hW : 0 < W) (htv : Tendsto (fun n => tail β R p ρ (vstar γ β R p ρ) σ n [] W) atTop (𝓝 0))
    (hU : Tendsto (fun n => val γ β R p ρ (fun _ => 0) σ n [] W) atTop (𝓝 L)) :
    L ≤ vstar γ β R p ρ W := by
  have h2 : Tendsto (fun n => vstar γ β R p ρ W - tail β R p ρ (vstar γ β R p ρ) σ n [] W) atTop
      (𝓝 (vstar γ β R p ρ W - 0)) := tendsto_const_nhds.sub htv
  rw [sub_zero] at h2
  refine le_of_tendsto_of_tendsto' hU h2 fun n => ?_
  have e := split (γ := γ) (β := β) (R := R) (p := p) (ρ := ρ) (vstar γ β R p ρ) σ n [] W
  have v := val_le H hσ n [] W hW
  linarith

/-- Utility coefficients of a stationary plan. -/
def cU (b q : ℝ) : ℕ → ℝ
  | 0 => 0
  | n + 1 => b + q * cU b q n

lemma cU_eq {b q A : ℝ} (hb : b + q * A = A) : ∀ n, cU b q n = A - q ^ n * A
  | 0 => by simp [cU]
  | n + 1 => by
    rw [cU, cU_eq hb n, pow_succ]
    linear_combination hb

/-- The greedy fraction `s* = a/(1+a)`, `a = (κ A*)^{1/γ}`. -/
def sstar (γ β R : ℝ) (p ρ : J → ℝ) : ℝ :=
  (kap γ β R p ρ * Astar γ (kap γ β R p ρ)) ^ (1 / γ) /
    (1 + (kap γ β R p ρ * Astar γ (kap γ β R p ρ)) ^ (1 / γ))

lemma val_stationary (H : Hyp γ β R p ρ) {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) :
    ∀ n h W, 0 < W → val γ β R p ρ (fun _ => 0) (fun _ => s) n h W =
      hom γ (cU ((1 - s) ^ (1 - γ)) (kap γ β R p ρ * s ^ (1 - γ)) n) W
  | 0, h, W, _ => by simp [val, cU, hom]
  | n + 1, h, W, hW => by
    have e : val γ β R p ρ (fun _ => 0) (fun _ => s) (n + 1) h W =
        obj γ β R p ρ (hom γ (cU ((1 - s) ^ (1 - γ)) (kap γ β R p ρ * s ^ (1 - γ)) n)) W s := by
      simp only [val, obj]
      congr 2
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [val_stationary H hs0 hs1 n (j :: h) _ (wpos H hs0 hW j)]
    rw [e, obj_hom H _ hW hs0 hs1]
    unfold hom
    simp only [cU]
    ring

/-- (iv) The greedy plan attains `v*` in the limit. -/
theorem greedy_attains (H : Hyp γ β R p ρ) {W : ℝ} (hW : 0 < W) :
    sstar γ β R p ρ ∈ Ioo (0 : ℝ) 1 ∧
    Tendsto (fun n => val γ β R p ρ (fun _ => 0) (fun _ => sstar γ β R p ρ) n [] W) atTop
      (𝓝 (vstar γ β R p ρ W)) := by
  set k := kap γ β R p ρ with hk
  set A := Astar γ k with hAdef
  have hk0 : 0 < k := kap_pos H
  have hA : 0 < A := Astar_pos H.hγ hk0 H.hκ
  have hK : 0 < k * A := mul_pos hk0 hA
  obtain ⟨h0, h1, heq⟩ := attain H.hγ hK
  have hs : sstar γ β R p ρ = (k * A) ^ (1 / γ) / (1 + (k * A) ^ (1 / γ)) := rfl
  rw [← hs] at h0 h1 heq
  refine ⟨⟨h0, h1⟩, ?_⟩
  set s := sstar γ β R p ρ
  have hne : (1 - γ) ≠ 0 := fun h => H.hγ1 (by linarith)
  have hfix : (1 - s) ^ (1 - γ) + k * s ^ (1 - γ) * A = A := by
    have e := (div_left_inj' hne).mp heq
    have hn : (1 + (k * A) ^ (1 / γ)) ^ γ = A := by
      have := next_Astar H.hγ hk0 H.hκ
      unfold next at this
      exact this
    rw [hn] at e
    linear_combination e
  have hb : 0 < (1 - s) ^ (1 - γ) := Real.rpow_pos_of_pos (by linarith) _
  have hq0 : 0 < k * s ^ (1 - γ) := mul_pos hk0 (Real.rpow_pos_of_pos h0 _)
  have hq1 : k * s ^ (1 - γ) < 1 := by nlinarith
  have hc : Tendsto (fun n => cU ((1 - s) ^ (1 - γ)) (k * s ^ (1 - γ)) n) atTop (𝓝 A) := by
    have h := ((tendsto_pow_atTop_nhds_zero_of_lt_one hq0.le hq1).mul_const A).const_sub A
    simp only [zero_mul, sub_zero] at h
    exact h.congr fun n => (cU_eq hfix n).symm
  have hval : ∀ n, val γ β R p ρ (fun _ => 0) (fun _ => s) n [] W =
      hom γ (cU ((1 - s) ^ (1 - γ)) (k * s ^ (1 - γ)) n) W :=
    fun n => val_stationary H h0 h1 n [] W hW
  simp only [hval]
  unfold vstar hom
  exact (hc.mul_const _).div_const _

end CRRAVerification

end

#print axioms CRRAVerification.split
#print axioms CRRAVerification.val_le
#print axioms CRRAVerification.util_le
#print axioms CRRAVerification.limit_le
#print axioms CRRAVerification.greedy_attains
