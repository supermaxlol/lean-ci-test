import MaximumTheorem
import EquilibriumContinuity
import OverlapHeteroExistence
import IncomeMultiplier

/-! Stage 738: the spending shares are continuous in the planner weights (737's remaining hypothesis).

737 found Negishi weights by Brouwer, given that each household's spending share `Φ_h` at the weighted planner
optimum is continuous in the weight profile. Here that hypothesis is derived, from theorems already in the program:

(i)   `argmax_image_continuous` (abstract): a continuous objective on a fixed compact set, whose maximisers all have
      the same image under a continuous map `g`, gives a continuous `g`-value of any selection of maximisers.
      Closed graph of the argmax is 257 `MaximumTheorem.argmax_closedGraph`; projection along the compact choice
      set is a proper map; 651 `EquilibriumContinuity.cont_of_unique` finishes.
(ii)  `wealth_unique`: with reserve income `y_h > 0` and positive weights and beliefs, all maximisers of the
      weighted planner `Σ_h w_h Σ_s π_h(s) log(W_h(s) + y_h) − costs` over feasible allocations have the same
      wealth profile (strict concavity of `log`, convex costs; the 386 `planner_unique` argument for this planner).
(iii) `negishi_shares_continuous`: a maximiser exists for every positive weight profile, and the wealth profile and
      every spending share `Φ_h(w) = Σ_s π_h(s) W_h(s)/(W_h(s) + y_h)` are continuous in the weights.

With income `y_h > 0` the log term is finite at zero wealth, so no wealth floor is needed (unlike 490, 724).
Not claimed here: that the weighted planner's first-order conditions are the households' first-order conditions
at income-adjusted reservation prices (the planner VI with income; the y = 0 case is 490 `planner_vi`).
Status: compiled in the library build (see the stage note for the label). 
Update 2026-12-02: closed by later stages: price step and full D1 (742, 747, 748, 749).
-/
noncomputable section
open scoped BigOperators
open Set Filter Topology

namespace NegishiContinuity
open MaximumTheorem EquilibriumContinuity OverlapUniqueness OverlapHeteroExistence IncomeMultiplier

/-- (i) Maximum theorem with a unique image: the image of the maximisers moves continuously. -/
theorem argmax_image_continuous {P X Y : Type*} [TopologicalSpace P] [FirstCountableTopology P]
    [TopologicalSpace X] [FirstCountableTopology X] [TopologicalSpace Y] [T2Space Y]
    (F : P × X → ℝ) (hF : Continuous F) {B : Set X} (hBc : IsClosed B) (hB : IsCompact B)
    (g : X → Y) (hg : Continuous g)
    (huniq : ∀ p x x', x ∈ argmax F (fun _ => B) p → x' ∈ argmax F (fun _ => B) p → g x = g x')
    (sel : P → X) (hsel : ∀ p, sel p ∈ argmax F (fun _ => B) p) :
    Continuous fun p => g (sel p) := by
  have hA : IsClosed {pr : P × X | pr.2 ∈ argmax F (fun _ => B) pr.1} :=
    argmax_closedGraph F hF (fun _ => B) (hBc.preimage continuous_snd)
      (fun p y hy q _ => ⟨fun _ => y, fun _ => hy, tendsto_const_nhds⟩)
  have : CompactSpace B := isCompact_iff_compactSpace.1 hB
  let m : P × B → P × Y := Prod.map id (fun b : B => g b)
  have hm : IsClosedMap m :=
    (isProperMap_id.prodMap ((hg.comp continuous_subtype_val).isProperMap)).isClosedMap
  let A' : Set (P × B) := (fun pr : P × B => (pr.1, (pr.2 : X))) ⁻¹'
    {pr : P × X | pr.2 ∈ argmax F (fun _ => B) pr.1}
  have hA' : IsClosed A' :=
    hA.preimage (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))
  let Gr : P → Y → Prop := fun p y => ∃ x ∈ argmax F (fun _ => B) p, g x = y
  have hE : IsClosed {pr : P × Y | Gr pr.1 pr.2} := by
    have : {pr : P × Y | Gr pr.1 pr.2} = m '' A' := by
      ext ⟨p, y⟩
      constructor
      · rintro ⟨x, hx, rfl⟩
        exact ⟨(p, ⟨x, hx.1⟩), hx, rfl⟩
      · rintro ⟨⟨p', ⟨x, hxB⟩⟩, hx, he⟩
        simp only [m, Prod.map, id, Prod.mk.injEq] at he
        obtain ⟨rfl, rfl⟩ := he
        exact ⟨x, hx, rfl⟩
    rw [this]; exact hm _ hA'
  have hU : ∀ p y, Gr p y ↔ y = g (sel p) := fun p y =>
    ⟨fun ⟨x, hx, hxy⟩ => hxy ▸ huniq p x (sel p) hx (hsel p),
      fun h => ⟨sel p, hsel p, h.symm⟩⟩
  exact cont_of_unique hE hU (hB.image hg) fun p => ⟨sel p, (hsel p).1, rfl⟩

variable {Sx J Hh : Type*} [Fintype Sx] [Fintype J] [Fintype Hh]

/-- Positive weight profiles. -/
abbrev Pos (Hh : Type*) := {w : Hh → ℝ // ∀ h, 0 < w h}

/-- The weighted planner with reserve income (log clamped below at `y_h / 2`, inactive on feasible
allocations, so the objective is continuous everywhere). -/
def F (θ c : J → ℝ) (π : Hh → Sx → ℝ) (R : Sx → J → ℝ) (y : Hh → ℝ)
    (pr : Pos Hh × (Hh → J → ℝ)) : ℝ :=
  ∑ h, pr.1.1 h * ∑ s, π h s * Real.log (max (W R (pr.2 h) s + y h) (y h / 2)) - costs θ c pr.2

/-- Wealth profile of an allocation. -/
def prof (R : Sx → J → ℝ) (u : Hh → J → ℝ) : Hh → Sx → ℝ := fun h s => W R (u h) s

omit [Fintype Sx] [Fintype Hh] in
lemma W_cont (R : Sx → J → ℝ) (h : Hh) (s : Sx) : Continuous fun u : Hh → J → ℝ => W R (u h) s := by
  unfold W; fun_prop

lemma F_cont {θ c : J → ℝ} {π : Hh → Sx → ℝ} {R : Sx → J → ℝ} {y : Hh → ℝ} (hy : ∀ h, 0 < y h) :
    Continuous (F θ c π R y) := by
  unfold F costs
  refine Continuous.sub (continuous_finsetSum _ fun h _ => ?_) (by fun_prop)
  refine ((continuous_apply h).comp (continuous_subtype_val.comp continuous_fst)).mul
    (continuous_finsetSum _ fun s _ => continuous_const.mul ?_)
  refine Continuous.log ?_ fun pr => ?_
  · exact (((W_cont R h s).comp continuous_snd).add continuous_const).max continuous_const
  · exact (lt_of_lt_of_le (half_pos (hy h)) (le_max_right _ _)).ne'

omit [Fintype J] in
lemma feas_closed (K : J → ℝ) : IsClosed {u : Hh → J → ℝ | Feas K u} := by
  have e : {u : Hh → J → ℝ | Feas K u} =
      (⋂ h, ⋂ j, {u : Hh → J → ℝ | 0 ≤ u h j}) ∩ ⋂ j, {u : Hh → J → ℝ | ∑ h, u h j ≤ K j} := by
    ext u; simp only [Feas, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter]
  rw [e]
  exact (isClosed_iInter fun h => isClosed_iInter fun j =>
      isClosed_le continuous_const
        (show Continuous fun u : Hh → J → ℝ => u h j from (continuous_apply j).comp (continuous_apply h))).inter
    (isClosed_iInter fun j => isClosed_le (show Continuous fun u : Hh → J → ℝ => ∑ h, u h j by fun_prop)
      continuous_const)

omit [Fintype J] in
lemma feas_compact (K : J → ℝ) : IsCompact {u : Hh → J → ℝ | Feas K u} := by
  refine (isCompact_univ_pi fun _ => isCompact_univ_pi fun j => isCompact_Icc (a := 0) (b := K j)).of_isClosed_subset
    (feas_closed K) fun u hu h _ j _ => ⟨hu.1 h j, unit_le hu h j⟩

omit [Fintype J] in
lemma feas_mid {K : J → ℝ} {u v : Hh → J → ℝ} (hu : Feas K u) (hv : Feas K v) :
    Feas K (fun h j => (u h j + v h j) / 2) := by
  refine ⟨fun h j => by have := hu.1 h j; have := hv.1 h j; positivity, fun j => ?_⟩
  have e : ∑ h, (u h j + v h j) / 2 = ((∑ h, u h j) + ∑ h, v h j) / 2 := by
    rw [← Finset.sum_div, Finset.sum_add_distrib]
  rw [e]; linarith [hu.2 j, hv.2 j]

omit [Fintype Sx] in
lemma W_mid (R : Sx → J → ℝ) (u v : J → ℝ) (s : Sx) :
    W R (fun j => (u j + v j) / 2) s = (W R u s + W R v s) / 2 := by
  unfold W; rw [← Finset.sum_add_distrib, Finset.sum_div]
  exact Finset.sum_congr rfl fun j _ => by dsimp only; ring

/-- Midpoint inequality for `log`, strict off the diagonal. -/
lemma log_mid {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    (Real.log a + Real.log b) / 2 ≤ Real.log ((a + b) / 2) ∧
      (a ≠ b → (Real.log a + Real.log b) / 2 < Real.log ((a + b) / 2)) := by
  have e1 : (Real.log a + Real.log b) / 2 = (1 / 2 : ℝ) • Real.log a + (1 / 2 : ℝ) • Real.log b := by
    simp only [smul_eq_mul]; ring
  have e2 : (a + b) / 2 = (1 / 2 : ℝ) • a + (1 / 2 : ℝ) • b := by simp only [smul_eq_mul]; ring
  rw [e1, e2]
  exact ⟨strictConcaveOn_log_Ioi.concaveOn.2 ha hb (by norm_num) (by norm_num) (by norm_num),
    fun hab => strictConcaveOn_log_Ioi.2 ha hb hab (by norm_num) (by norm_num) (by norm_num)⟩

/-- (ii) All maximisers share one wealth profile. -/
theorem wealth_unique {θ K c : J → ℝ} (hθ : ∀ j, 0 < θ j) {π : Hh → Sx → ℝ} (hπ : ∀ h s, 0 < π h s)
    {R : Sx → J → ℝ} (hR : ∀ s j, 0 ≤ R s j) {y : Hh → ℝ} (hy : ∀ h, 0 < y h) (w : Pos Hh)
    {u u' : Hh → J → ℝ}
    (hu : u ∈ argmax (F θ c π R y) (fun _ => {v | Feas K v}) w)
    (hu' : u' ∈ argmax (F θ c π R y) (fun _ => {v | Feas K v}) w) :
    prof R u = prof R u' := by
  set m : Hh → J → ℝ := fun h j => (u h j + u' h j) / 2
  have hm : Feas K m := feas_mid hu.1 hu'.1
  have hWu : ∀ h s, 0 ≤ W R (u h) s := fun h s => wealth_nonneg hR (hu.1.1 h) s
  have hWu' : ∀ h s, 0 ≤ W R (u' h) s := fun h s => wealth_nonneg hR (hu'.1.1 h) s
  have clamp : ∀ (v : Hh → J → ℝ), Feas K v → ∀ h s,
      max (W R (v h) s + y h) (y h / 2) = W R (v h) s + y h := fun v hv h s =>
    max_eq_left (by have := wealth_nonneg hR (hv.1 h) (s := s); linarith [hy h])
  -- utility part, term by term
  have hterm : ∀ h s, (Real.log (W R (u h) s + y h) + Real.log (W R (u' h) s + y h)) / 2 ≤
      Real.log (W R (m h) s + y h) := fun h s => by
    have := (log_mid (a := W R (u h) s + y h) (b := W R (u' h) s + y h)
      (by linarith [hWu h s, hy h]) (by linarith [hWu' h s, hy h])).1
    rw [show W R (m h) s + y h = ((W R (u h) s + y h) + (W R (u' h) s + y h)) / 2 by
      rw [W_mid]; ring]
    exact this
  -- cost part
  have hcost : costs θ c m ≤ (costs θ c u + costs θ c u') / 2 := by
    unfold costs
    rw [← Finset.sum_add_distrib, Finset.sum_div]
    refine Finset.sum_le_sum fun j _ => ?_
    have e : ∑ h, m h j = ((∑ h, u h j) + ∑ h, u' h j) / 2 := by
      simp only [m]; rw [← Finset.sum_div, Finset.sum_add_distrib]
    rw [e]
    set a := ∑ h, u h j; set b := ∑ h, u' h j
    have hθ2 : 0 < 2 * θ j := by linarith [hθ j]
    have hsq : ((a + b) / 2) ^ 2 / (2 * θ j) ≤ (a ^ 2 / (2 * θ j) + b ^ 2 / (2 * θ j)) / 2 := by
      rw [← add_div, div_div, div_le_div_iff₀ hθ2 (by positivity)]
      nlinarith [sq_nonneg (a - b), hθ j]
    nlinarith
  by_contra hne
  obtain ⟨h0, s0, hd⟩ : ∃ h s, W R (u h) s ≠ W R (u' h) s := by
    by_contra hc; push Not at hc; exact hne (funext fun h => funext fun s => hc h s)
  have hstrict : (Real.log (W R (u h0) s0 + y h0) + Real.log (W R (u' h0) s0 + y h0)) / 2 <
      Real.log (W R (m h0) s0 + y h0) := by
    have := (log_mid (a := W R (u h0) s0 + y h0) (b := W R (u' h0) s0 + y h0)
      (by linarith [hWu h0 s0, hy h0]) (by linarith [hWu' h0 s0, hy h0])).2 (by intro e; exact hd (by linarith))
    rw [show W R (m h0) s0 + y h0 = ((W R (u h0) s0 + y h0) + (W R (u' h0) s0 + y h0)) / 2 by
      rw [W_mid]; ring]
    exact this
  -- welfare at the midpoint strictly exceeds the average
  have hwel : (∑ h, w.1 h * ∑ s, π h s * Real.log (W R (u h) s + y h) +
      ∑ h, w.1 h * ∑ s, π h s * Real.log (W R (u' h) s + y h)) / 2 <
      ∑ h, w.1 h * ∑ s, π h s * Real.log (W R (m h) s + y h) := by
    rw [← Finset.sum_add_distrib, Finset.sum_div]
    refine Finset.sum_lt_sum (fun h _ => ?_) ⟨h0, Finset.mem_univ _, ?_⟩
    · rw [← mul_add, mul_div_assoc, ← Finset.sum_add_distrib, Finset.sum_div]
      refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun s _ => ?_) (w.2 h).le
      rw [← mul_add, mul_div_assoc]
      exact mul_le_mul_of_nonneg_left (hterm h s) (hπ h s).le
    · rw [← mul_add, mul_div_assoc, ← Finset.sum_add_distrib, Finset.sum_div]
      refine mul_lt_mul_of_pos_left (Finset.sum_lt_sum (fun s _ => ?_) ⟨s0, Finset.mem_univ _, ?_⟩) (w.2 h0)
      · rw [← mul_add, mul_div_assoc]
        exact mul_le_mul_of_nonneg_left (hterm h0 s) (hπ h0 s).le
      · rw [← mul_add, mul_div_assoc]
        exact mul_lt_mul_of_pos_left hstrict (hπ h0 s0)
  have hFu : F θ c π R y (w, u) = ∑ h, w.1 h * ∑ s, π h s * Real.log (W R (u h) s + y h) - costs θ c u := by
    unfold F; simp only [clamp u hu.1]
  have hFu' : F θ c π R y (w, u') =
      ∑ h, w.1 h * ∑ s, π h s * Real.log (W R (u' h) s + y h) - costs θ c u' := by
    unfold F; simp only [clamp u' hu'.1]
  have hFm : F θ c π R y (w, m) = ∑ h, w.1 h * ∑ s, π h s * Real.log (W R (m h) s + y h) - costs θ c m := by
    unfold F; simp only [clamp m hm]
  have h1 := hu.2 m hm
  have h2 := hu'.2 u hu.1
  have h3 := hu.2 u' hu'.1
  linarith

/-- The spending share as a function of the wealth profile. -/
def share (π : Hh → Sx → ℝ) (y : Hh → ℝ) (P : Hh → Sx → ℝ) (h : Hh) : ℝ :=
  ∑ s, π h s * (P h s / (P h s + y h))

/-- (iii) Maximisers exist, and the wealth profile and spending shares are continuous in the weights. -/
theorem negishi_shares_continuous {θ K c : J → ℝ} (hθ : ∀ j, 0 < θ j) (hK : ∀ j, 0 ≤ K j)
    {π : Hh → Sx → ℝ} (hπ : ∀ h s, 0 < π h s) {R : Sx → J → ℝ} (hR : ∀ s j, 0 ≤ R s j)
    {y : Hh → ℝ} (hy : ∀ h, 0 < y h) :
    ∃ sel : Pos Hh → Hh → J → ℝ, (∀ w, sel w ∈ argmax (F θ c π R y) (fun _ => {v | Feas K v}) w) ∧
      Continuous (fun w => prof R (sel w)) ∧ ∀ h, Continuous fun w => share π y (prof R (sel w)) h := by
  have hne : ({v | Feas K v} : Set (Hh → J → ℝ)).Nonempty :=
    ⟨0, fun _ _ => le_rfl, fun j => by simp [hK j]⟩
  have hex : ∀ w : Pos Hh, (argmax (F θ c π R y) (fun _ => {v | Feas K v}) w).Nonempty := fun w =>
    argmax_nonempty _ _ w (feas_compact K) hne ((F_cont hy).comp (Continuous.prodMk_right w))
  choose sel hsel using hex
  have hP : Continuous fun w => prof R (sel w) :=
    argmax_image_continuous _ (F_cont hy) (feas_closed K) (feas_compact K) (prof R)
      (continuous_pi fun h => continuous_pi fun s => W_cont R h s)
      (fun w x x' hx hx' => wealth_unique hθ hπ hR hy w hx hx') sel hsel
  refine ⟨sel, hsel, hP, fun h => ?_⟩
  unfold share
  refine continuous_finsetSum _ fun s _ => continuous_const.mul ?_
  have hc : Continuous fun w => prof R (sel w) h s := (continuous_apply s).comp ((continuous_apply h).comp hP)
  refine hc.div (hc.add continuous_const) fun w => ?_
  have := wealth_nonneg hR ((hsel w).1.1 h) (s := s)
  simp only [prof]; linarith [hy h]

/-- (iv) The planner VI with income: at a maximiser, income-adjusted reservation prices minus marginal cost
form a variational inequality over feasible allocations (490 `planner_vi`, with `W + y` in place of `W`). -/
theorem planner_vi_y {θ K c : J → ℝ} (hθ : ∀ j, 0 < θ j) {π : Hh → Sx → ℝ} {R : Sx → J → ℝ}
    (hR : ∀ s j, 0 ≤ R s j) {y : Hh → ℝ} (hy : ∀ h, 0 < y h) (w : Pos Hh) {u : Hh → J → ℝ}
    (hu : u ∈ argmax (F θ c π R y) (fun _ => {v | Feas K v}) w) {v : Hh → J → ℝ} (hv : Feas K v) :
    ∑ j, ∑ h, (resvY (π h) R (w.1 h) (y h) (u h) j - (c j + (∑ k, u k j) / θ j)) * (v h j - u h j) ≤ 0 := by
  have hf := hu.1
  have hWy : ∀ h s, 0 < W R (u h) s + y h := fun h s => by
    have := wealth_nonneg hR (hf.1 h) s; linarith [hy h]
  set X : J → ℝ := fun j => ∑ h, u h j with hX
  set D : J → ℝ := fun j => ∑ h, (v h j - u h j) with hD
  set d : Hh → Sx → ℝ := fun h s => W R (v h) s - W R (u h) s with hd
  set p : ℝ → Hh → J → ℝ := fun t h j => u h j + t * (v h j - u h j) with hp
  have hWp : ∀ t h s, W R (p t h) s = W R (u h) s + t * d h s := fun t h s =>
    W_seg R (u h) (v h) t s
  have hXp : ∀ t j, ∑ h, p t h j = X j + t * D j := fun t j => by
    simp only [hp, hX, hD, Finset.sum_add_distrib, ← Finset.mul_sum]
  set g : ℝ → ℝ := fun t => (∑ h, w.1 h * ∑ s, π h s * Real.log (W R (u h) s + t * d h s + y h))
    - ∑ j, (c j * (X j + t * D j) + (X j + t * D j) ^ 2 / (2 * θ j)) with hgdef
  have hfeas : ∀ t, 0 ≤ t → t ≤ 1 → Feas K (p t) := fun t ht0 ht1 => by
    refine ⟨fun h j => ?_, fun j => ?_⟩
    · have e : p t h j = (1 - t) * u h j + t * v h j := by simp only [hp]; ring
      rw [e]
      exact add_nonneg (mul_nonneg (by linarith) (hf.1 h j)) (mul_nonneg ht0 (hv.1 h j))
    · have e : ∑ h, p t h j = (1 - t) * ∑ h, u h j + t * ∑ h, v h j := by
        rw [hXp]; simp only [hX, hD, Finset.sum_sub_distrib]; ring
      rw [e]
      have a1 := mul_le_mul_of_nonneg_left (hf.2 j) (by linarith : (0 : ℝ) ≤ 1 - t)
      have a2 := mul_le_mul_of_nonneg_left (hv.2 j) ht0
      linarith
  have hFg : ∀ t, 0 ≤ t → t ≤ 1 → F θ c π R y (w, p t) = g t := fun t ht0 ht1 => by
    have hc : ∀ h s, max (W R (p t h) s + y h) (y h / 2) = W R (p t h) s + y h := fun h s =>
      max_eq_left (by have := wealth_nonneg hR ((hfeas t ht0 ht1).1 h) s; linarith [hy h])
    simp only [F, hc]; simp only [hWp, costs, hXp, hgdef]
  have hp0 : p 0 = u := by funext h j; simp [hp]
  have hder : HasDerivAt g ((∑ h, w.1 h * ∑ s, π h s * (d h s / (W R (u h) s + y h)))
      - ∑ j, (c j * D j + X j * D j / θ j)) 0 := by
    refine HasDerivAt.sub (HasDerivAt.fun_sum fun h _ => HasDerivAt.const_mul _
      (HasDerivAt.fun_sum fun s _ => ?_)) (HasDerivAt.fun_sum fun j _ => ?_)
    · have h1 : HasDerivAt (fun t : ℝ => W R (u h) s + t * d h s + y h) (d h s) 0 := by
        simpa using (((hasDerivAt_id (0 : ℝ)).mul_const (d h s)).const_add (W R (u h) s)).add_const (y h)
      have h2 := (h1.log (by simp only [zero_mul, add_zero]; exact (hWy h s).ne')).const_mul (π h s)
      convert h2 using 2; simp
    · have h1 : HasDerivAt (fun t : ℝ => X j + t * D j) (D j) 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (D j)).const_add (X j)
      have h2 := (h1.const_mul (c j)).add ((h1.pow 2).div_const (2 * θ j))
      have h3 := (hθ j).ne'
      have e0 : c j * D j + X j * D j / θ j
          = c j * D j + ((2 : ℕ) : ℝ) * (X j + 0 * D j) ^ (2 - 1) * D j / (2 * θ j) := by
        norm_num
        field_simp
      rw [e0]
      exact h2
  have hle : ∀ᶠ t in 𝓝[>] (0 : ℝ), g t ≤ g 0 := by
    filter_upwards [Ioo_mem_nhdsGT (zero_lt_one' ℝ)] with t ht
    rw [← hFg t ht.1.le ht.2.le, ← hFg 0 le_rfl zero_le_one, hp0]
    exact hu.2 (p t) (hfeas t ht.1.le ht.2.le)
  have hD0 := IncompleteMarketsExistence.deriv_nonpos g _ hder hle
  have e1 : ∀ h, w.1 h * ∑ s, π h s * (d h s / (W R (u h) s + y h))
      = ∑ j, resvY (π h) R (w.1 h) (y h) (u h) j * (v h j - u h j) := fun h => by
    have e2 : ∀ s, π h s * (d h s / (W R (u h) s + y h))
        = ∑ j, π h s * R s j / (W R (u h) s + y h) * (v h j - u h j) := fun s => by
      have e3 : d h s = ∑ j, R s j * (v h j - u h j) := by
        simp only [hd, W, mul_sub, Finset.sum_sub_distrib]
      rw [e3, Finset.sum_div, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by ring
    simp only [e2, resvY]
    rw [Finset.sum_comm, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by rw [← Finset.sum_mul]; ring
  have e4 : ∑ j, ∑ h, (resvY (π h) R (w.1 h) (y h) (u h) j - (c j + X j / θ j)) * (v h j - u h j)
      = (∑ h, w.1 h * ∑ s, π h s * (d h s / (W R (u h) s + y h))) - ∑ j, (c j * D j + X j * D j / θ j) := by
    simp only [e1]
    rw [Finset.sum_comm (s := (Finset.univ : Finset Hh)), ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [sub_mul, Finset.sum_sub_distrib, hD, ← Finset.mul_sum]
    ring
  rw [e4]; exact hD0

end NegishiContinuity

end

#print axioms NegishiContinuity.argmax_image_continuous
#print axioms NegishiContinuity.wealth_unique
#print axioms NegishiContinuity.negishi_shares_continuous
#print axioms NegishiContinuity.planner_vi_y
