import MedianStrategyProof

/-! Stage 757 (draft): concavity is preserved by the Bellman operator (CLOSE_PLAN_2 T5; 711/712/723 open item
"concave continuation values inside the loop").

(i)   `sup_concave`: let `G ⊆ E × A` be a convex graph (feasible actions at each state) and `F` jointly concave on
      `G`. Then `x ↦ sup {F (x, a) | (x, a) ∈ G}` is concave on the states. The sets of values must be bounded
      above; no attainment is needed (an `ε`-argument).
(ii)  `cont_concave`: the one-period objective `r (x, a) + β · Σ_s π s · V (g_s (x, a))` is jointly concave on `G`
      when `r` is jointly concave on `G`, `V` is concave on `D`, each `g_s` is affine and maps `G` into `D`, and
      `β, π ≥ 0`.
(iii) `bellman_concave`: combining (i) and (ii), the Bellman operator sends a concave continuation value to a concave value.
(iv)  `concave_of_tendsto`, `value_concave`: concave functions are closed under pointwise limits. So if value
      iteration from a concave start converges pointwise on the states (e.g. by 258 `blackwell_fixed_point`, or for
      the log saver), the value function is concave.
(v)   `loop_rate_concave`, `loop_strategyproof`, `loop_undefeated`: in the 711 retention loop, the value of retention
      rate `λ` to household `k` is `Σ_s π s · (u (p_s + λ q_s) + β · W (p'_s + λ q'_s))`. Here `u` is concave
      period utility and `W` is the concave continuation value from (iv). Payouts and next-period wealth only need to
      be affine in `λ`, and their slopes may have either sign. So the value is concave in `λ`. 723's ideal points and
      single-peakedness, 755's strategy-proofness and 712's undefeated median then hold inside the loop, not only for
      one-period affine payouts (745).
Not claimed: that value iteration converges for unbounded rewards on a continuum of states (258 covers finite
states, and the log saver is verified directly); strict concavity (so ideal points may be sets, and the median
uses any selection); concavity when the feasible graph is not convex (e.g. integer project sizes).
Status: PROVED (REPL-clean 2026-12-02). -/
noncomputable section
open scoped BigOperators
open scoped Classical
open Finset Set Filter Topology

namespace BellmanConcave

section sup
variable {E A : Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup A] [Module ℝ A]

/-- The value at a state: supremum of the objective over feasible actions. -/
def supv (G : Set (E × A)) (F : E × A → ℝ) (x : E) : ℝ := sSup ((fun a => F (x, a)) '' {a | (x, a) ∈ G})

/-- (i) The supremum of a jointly concave objective over a convex graph is concave. -/
theorem sup_concave {G : Set (E × A)} {C : Set E} {F : E × A → ℝ} (hG : Convex ℝ G) (hC : Convex ℝ C)
    (hF : ConcaveOn ℝ G F) (hne : ∀ x ∈ C, ∃ a, (x, a) ∈ G)
    (hbdd : ∀ x ∈ C, BddAbove ((fun a => F (x, a)) '' {a | (x, a) ∈ G})) :
    ConcaveOn ℝ C (supv G F) := by
  refine ⟨hC, fun x hx y hy a b ha hb hab => ?_⟩
  have hz : a • x + b • y ∈ C := hC hx hy ha hb hab
  simp only [smul_eq_mul]
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨u0, hu0⟩ := hne x hx
  obtain ⟨w0, hw0⟩ := hne y hy
  have nx : ((fun a => F (x, a)) '' {a | (x, a) ∈ G}).Nonempty := ⟨_, u0, hu0, rfl⟩
  have ny : ((fun a => F (y, a)) '' {a | (y, a) ∈ G}).Nonempty := ⟨_, w0, hw0, rfl⟩
  obtain ⟨_, ⟨u, hu, rfl⟩, hux⟩ := exists_lt_of_lt_csSup nx (show supv G F x - ε < supv G F x by linarith)
  obtain ⟨_, ⟨w, hw, rfl⟩, hwy⟩ := exists_lt_of_lt_csSup ny (show supv G F y - ε < supv G F y by linarith)
  have hm : a • (x, u) + b • (y, w) = (a • x + b • y, a • u + b • w) := by simp
  have hmem : (a • x + b • y, a • u + b • w) ∈ G := hm ▸ hG hu hw ha hb hab
  have hc := hF.2 hu hw ha hb hab
  rw [hm] at hc
  simp only [smul_eq_mul] at hc
  have hle : F (a • x + b • y, a • u + b • w) ≤ supv G F (a • x + b • y) :=
    le_csSup (hbdd _ hz) ⟨_, hmem, rfl⟩
  have k1 := mul_le_mul_of_nonneg_left hux.le ha
  have k2 := mul_le_mul_of_nonneg_left hwy.le hb
  have k3 : a * (supv G F x - ε) + b * (supv G F y - ε) = a * supv G F x + b * supv G F y - ε := by
    rw [show b = 1 - a by linarith]; ring
  linarith

end sup

section cont
variable {E A Sx : Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup A] [Module ℝ A] [Fintype Sx]

/-- One-period objective: reward plus discounted expected continuation value. -/
def obj (r : E × A → ℝ) (β : ℝ) (π : Sx → ℝ) (V : ℝ → ℝ) (g : Sx → (E × A) →ᵃ[ℝ] ℝ) (p : E × A) : ℝ :=
  r p + β * ∑ s, π s * V (g s p)

/-- (ii) The objective is jointly concave. -/
theorem cont_concave {G : Set (E × A)} {D : Set ℝ} {r : E × A → ℝ} {β : ℝ} {π : Sx → ℝ} {V : ℝ → ℝ}
    {g : Sx → (E × A) →ᵃ[ℝ] ℝ} (hr : ConcaveOn ℝ G r) (hβ : 0 ≤ β) (hπ : ∀ s, 0 ≤ π s)
    (hV : ConcaveOn ℝ D V) (hg : ∀ s, ∀ p ∈ G, g s p ∈ D) :
    ConcaveOn ℝ G (obj r β π V g) := by
  refine ⟨hr.1, fun p hp q hq a b ha hb hab => ?_⟩
  have hs : ∀ s, a * V (g s p) + b * V (g s q) ≤ V (g s (a • p + b • q)) := fun s => by
    have e : g s (a • p + b • q) = a • g s p + b • g s q := by
      rw [show a • p + b • q = AffineMap.lineMap q p a by
        rw [AffineMap.lineMap_apply]; simp only [vsub_eq_sub, vadd_eq_add, smul_sub]
        rw [show b = 1 - a by linarith]; simp only [sub_smul, one_smul]; abel]
      rw [AffineMap.apply_lineMap, AffineMap.lineMap_apply]
      simp only [vsub_eq_sub, vadd_eq_add, smul_eq_mul]
      rw [show b = 1 - a by linarith]; ring
    rw [e]; exact hV.2 (hg s p hp) (hg s q hq) ha hb hab
  have hsum : a * ∑ s, π s * V (g s p) + b * ∑ s, π s * V (g s q) ≤
      ∑ s, π s * V (g s (a • p + b • q)) := by
    rw [mul_sum, mul_sum, ← sum_add_distrib]
    refine sum_le_sum fun s _ => ?_
    have := mul_le_mul_of_nonneg_left (hs s) (hπ s)
    nlinarith
  have h1 := hr.2 hp hq ha hb hab
  simp only [smul_eq_mul] at h1 ⊢
  unfold obj
  nlinarith [mul_le_mul_of_nonneg_left hsum hβ]

/-- (iii) The Bellman operator sends a concave continuation value to a concave value. -/
theorem bellman_concave {G : Set (E × A)} {C : Set E} {D : Set ℝ} {r : E × A → ℝ} {β : ℝ} {π : Sx → ℝ}
    {V : ℝ → ℝ} {g : Sx → (E × A) →ᵃ[ℝ] ℝ} (hG : Convex ℝ G) (hC : Convex ℝ C) (hr : ConcaveOn ℝ G r)
    (hβ : 0 ≤ β) (hπ : ∀ s, 0 ≤ π s) (hV : ConcaveOn ℝ D V) (hg : ∀ s, ∀ p ∈ G, g s p ∈ D)
    (hne : ∀ x ∈ C, ∃ a, (x, a) ∈ G)
    (hbdd : ∀ x ∈ C, BddAbove ((fun a => obj r β π V g (x, a)) '' {a | (x, a) ∈ G})) :
    ConcaveOn ℝ C (supv G (obj r β π V g)) :=
  sup_concave hG hC (cont_concave hr hβ hπ hV hg) hne hbdd

end cont

section lim
variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- (iv) Concave functions are closed under pointwise limits. -/
theorem concave_of_tendsto {C : Set E} {v : ℕ → E → ℝ} {V : E → ℝ} (hv : ∀ n, ConcaveOn ℝ C (v n))
    (hC : Convex ℝ C) (hlim : ∀ x ∈ C, Tendsto (fun n => v n x) atTop (𝓝 (V x))) : ConcaveOn ℝ C V := by
  refine ⟨hC, fun x hx y hy a b ha hb hab => ?_⟩
  simp only [smul_eq_mul]
  have h1 : Tendsto (fun n => a * v n x + b * v n y) atTop (𝓝 (a * V x + b * V y)) :=
    ((hlim x hx).const_mul a).add ((hlim y hy).const_mul b)
  exact le_of_tendsto_of_tendsto' h1 (hlim _ (hC hx hy ha hb hab)) fun n => by
    have := (hv n).2 hx hy ha hb hab; simpa only [smul_eq_mul] using this

/-- (iv) Value iteration from a concave start under a concavity-preserving operator has a concave limit. -/
theorem value_concave {C : Set E} {T : (E → ℝ) → (E → ℝ)} {v0 V : E → ℝ} (hC : Convex ℝ C)
    (hT : ∀ v, ConcaveOn ℝ C v → ConcaveOn ℝ C (T v)) (h0 : ConcaveOn ℝ C v0)
    (hlim : ∀ x ∈ C, Tendsto (fun n => T^[n] v0 x) atTop (𝓝 (V x))) : ConcaveOn ℝ C V := by
  have hv : ∀ n, ConcaveOn ℝ C (T^[n] v0) := fun n => by
    induction n with
    | zero => exact h0
    | succ n ih => rw [Function.iterate_succ_apply']; exact hT _ ih
  exact concave_of_tendsto hv hC hlim

end lim

section loop
variable {Sx ι : Type*} [Fintype Sx] [Fintype ι]

/-- Concavity survives an affine change of variable `λ ↦ p + λ q` on `[0,1]`. -/
lemma concave_affine1 {D : Set ℝ} {f : ℝ → ℝ} (hf : ConcaveOn ℝ D f) {p q : ℝ}
    (h : ∀ l ∈ Icc (0 : ℝ) 1, p + l * q ∈ D) : ConcaveOn ℝ (Icc 0 1) (fun l => f (p + l * q)) := by
  refine ⟨convex_Icc 0 1, fun x hx y hy a b ha hb hab => ?_⟩
  have e : p + (a • x + b • y) * q = a • (p + x * q) + b • (p + y * q) := by
    simp only [smul_eq_mul]; rw [show b = 1 - a by linarith]; ring
  simp only [e]
  exact hf.2 (h x hx) (h y hy) ha hb hab

/-- The value of retention rate `λ` inside the loop. -/
def rateVal (π : Sx → ℝ) (u W : ℝ → ℝ) (β : ℝ) (p q p' q' : Sx → ℝ) (l : ℝ) : ℝ :=
  ∑ s, π s * (u (p s + l * q s) + β * W (p' s + l * q' s))

/-- (v) The loop value of the retention rate is concave. -/
theorem loop_rate_concave {Du DW : Set ℝ} {π : Sx → ℝ} {u W : ℝ → ℝ} {β : ℝ} {p q p' q' : Sx → ℝ}
    (hπ : ∀ s, 0 ≤ π s) (hβ : 0 ≤ β) (hu : ConcaveOn ℝ Du u) (hW : ConcaveOn ℝ DW W)
    (hpu : ∀ s, ∀ l ∈ Icc (0 : ℝ) 1, p s + l * q s ∈ Du)
    (hpW : ∀ s, ∀ l ∈ Icc (0 : ℝ) 1, p' s + l * q' s ∈ DW) :
    ConcaveOn ℝ (Icc 0 1) (rateVal π u W β p q p' q') := by
  refine ⟨convex_Icc 0 1, fun x hx y hy a b ha hb hab => ?_⟩
  simp only [smul_eq_mul, rateVal]
  rw [mul_sum, mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun s _ => ?_
  have h1 := (concave_affine1 hu (hpu s)).2 hx hy ha hb hab
  have h2 := (concave_affine1 hW (hpW s)).2 hx hy ha hb hab
  simp only [smul_eq_mul] at h1 h2
  have h3 := mul_le_mul_of_nonneg_left h2 hβ
  have h4 := mul_le_mul_of_nonneg_left (add_le_add h1 h3) (hπ s)
  nlinarith

omit [Fintype ι] in
/-- (v) Ideal rates exist when `u` and `W` are also continuous. -/
theorem loop_ideals {Du DW : Set ℝ} {π : ι → Sx → ℝ} {u W : ℝ → ℝ} {β : ℝ} {p q p' q' : ι → Sx → ℝ}
    (hu : ContinuousOn u Du) (hW : ContinuousOn W DW)
    (hpu : ∀ k s, ∀ l ∈ Icc (0 : ℝ) 1, p k s + l * q k s ∈ Du)
    (hpW : ∀ k s, ∀ l ∈ Icc (0 : ℝ) 1, p' k s + l * q' k s ∈ DW) :
    ∃ tk : ι → ℝ, ∀ k, tk k ∈ Icc (0 : ℝ) 1 ∧ ∀ x ∈ Icc (0 : ℝ) 1,
      rateVal (π k) u W β (p k) (q k) (p' k) (q' k) x ≤ rateVal (π k) u W β (p k) (q k) (p' k) (q' k) (tk k) := by
  have hc : ∀ k, ContinuousOn (rateVal (π k) u W β (p k) (q k) (p' k) (q' k)) (Icc 0 1) := fun k => by
    unfold rateVal
    refine continuousOn_finsetSum _ fun s _ => ContinuousOn.mul continuousOn_const (ContinuousOn.add ?_ ?_)
    · exact hu.comp (by fun_prop) (fun l hl => hpu k s l hl)
    · exact continuousOn_const.mul (hW.comp (by fun_prop) (fun l hl => hpW k s l hl))
  have := fun k => RetentionIdeal.ideal_exists (hc k)
  choose tk htk hmax using this
  exact ⟨tk, fun k => ⟨htk k, hmax k⟩⟩

/-- (v) Inside the loop the median retention vote is strategy-proof (755) and undefeated (712/723). -/
theorem loop_vote {Du DW : Set ℝ} {π : ι → Sx → ℝ} {u W : ℝ → ℝ} {β : ℝ} {p q p' q' : ι → Sx → ℝ}
    (hπ : ∀ k s, 0 ≤ π k s) (hβ : 0 ≤ β) (hu : ConcaveOn ℝ Du u) (hW : ConcaveOn ℝ DW W)
    (huc : ContinuousOn u Du) (hWc : ContinuousOn W DW)
    (hpu : ∀ k s, ∀ l ∈ Icc (0 : ℝ) 1, p k s + l * q k s ∈ Du)
    (hpW : ∀ k s, ∀ l ∈ Icc (0 : ℝ) 1, p' k s + l * q' k s ∈ DW) {w : ι → ℝ} (hw : ∀ k, 0 ≤ w k) :
    ∃ tk : ι → ℝ, (∀ k, tk k ∈ Icc (0 : ℝ) 1) ∧
      (∀ i, ∀ r ∈ Icc (0 : ℝ) 1,
        rateVal (π i) u W β (p i) (q i) (p' i) (q' i) (RetentionVote.rmed w (Function.update tk i r)) ≤
        rateVal (π i) u W β (p i) (q i) (p' i) (q' i) (RetentionVote.rmed w tk)) ∧
      ∀ x ∈ Icc (0 : ℝ) 1, ∑ k, w k ≤ 2 * ∑ k ∈ univ.filter (fun k =>
        rateVal (π k) u W β (p k) (q k) (p' k) (q' k) x ≤
        rateVal (π k) u W β (p k) (q k) (p' k) (q' k) (RetentionVote.rmed w tk)), w k := by
  obtain ⟨tk, htk⟩ := loop_ideals (π := π) (β := β) huc hWc hpu hpW
  have hV : ∀ k, ConcaveOn ℝ (Icc 0 1) (rateVal (π k) u W β (p k) (q k) (p' k) (q' k)) :=
    fun k => loop_rate_concave (hπ k) hβ hu hW (hpu k) (hpW k)
  refine ⟨tk, fun k => (htk k).1, fun i r hr => ?_, fun x hx => ?_⟩
  · exact MedianStrategyProof.concave_strategyproof hw hV (fun k => (htk k).1) (fun k => (htk k).2) i hr
  · exact RetentionIdeal.voted_undefeated hw hV (fun k => (htk k).1) (fun k => (htk k).2) x hx

end loop

end BellmanConcave

end

#print axioms BellmanConcave.sup_concave
#print axioms BellmanConcave.bellman_concave
#print axioms BellmanConcave.value_concave
#print axioms BellmanConcave.loop_vote
