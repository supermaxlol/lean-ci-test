import FixedPointTheorems.brouwer
import UtilFloor

/-! Stage 575: stage 390's event-tree argument for any `Util` (Gap C redesign, step 2).

This is `ConsumptionFloor` (stage 390) from `inc` to `equilibrium_exists`, with CRRA's `u γ`
replaced by a `Util` `V` (stage 574) and `c^{−γ}` by `V.d c`. The price cap `Vb · E^γ / π`
becomes `Vb · (V.d E)⁻¹ / π`. The γ-free parts (the event tree, the box, the clip map, the
truncated clearing, `Sb`) are copied unchanged.

Status: PROVED (Lean-clean 2026-11-29). The lift to `u = log` is stage 576 (`LogEquilibrium`). -/

noncomputable section

open Finset Filter Topology
open UtilFloor

namespace UtilTree

variable {Nd J : Type*} [Fintype Nd] [Fintype J]

def inc (par : Nd → Option Nd) (d : J → Nd → ℝ) (θ : Nd → J → ℝ) (n : Nd) : ℝ :=
  match par n with
  | none => 0
  | some m => ∑ k, θ m k * d k n

/-- Consumption implied by the node budgets. -/
def cons (par : Nd → Option Nd) (d : J → Nd → ℝ) (q : Nd → J → ℝ) (e : Nd → ℝ)
    (θ : Nd → J → ℝ) (n : Nd) : ℝ :=
  e n + inc par d θ n - ∑ k, q n k * θ n k

/-! ## Part C: a Brouwer fixed point of the clipped price map -/

/-- Clip to `[lo, hi]`. -/
def clip (lo hi x : ℝ) : ℝ := max lo (min hi x)

/-- A fixed point of the clipped map is interior with zero excess, at the cap with excess
`≥ 0`, or at the floor with excess `≤ 0`. -/
theorem clip_fix (lo hi q z : ℝ) (hlh : lo < hi) (hq : lo ≤ q ∧ q ≤ hi)
    (h : clip lo hi (q + z) = q) :
    z = 0 ∨ (q = hi ∧ 0 ≤ z) ∨ (q = lo ∧ z ≤ 0) := by
  unfold clip at h
  rcases lt_trichotomy z 0 with hz | hz | hz
  · right; right
    refine ⟨?_, hz.le⟩
    rw [min_eq_right (by linarith : q + z ≤ hi)] at h
    rcases le_total lo (q + z) with h1 | h1
    · rw [max_eq_right h1] at h; linarith
    · rw [max_eq_left h1] at h; exact h.symm
  · left; exact hz
  · right; left
    refine ⟨?_, hz.le⟩
    rcases le_total hi (q + z) with h1 | h1
    · rw [min_eq_left h1, max_eq_right hlh.le] at h; exact h.symm
    · rw [min_eq_right h1, max_eq_right (by linarith : lo ≤ q + z)] at h; linarith

/-- The price box `[lo, hi]^(Nd × J)`. -/
def box (lo hi : ℝ) : Set (Nd → J → ℝ) :=
  Set.pi Set.univ fun _ => Set.pi Set.univ fun _ => Set.Icc lo hi

/-- **Brouwer on the price box.** For an excess-demand map continuous on the box, some price
in the box satisfies, at every node and asset: zero excess, or price at the cap with excess
`≥ 0`, or price at the floor with excess `≤ 0`. -/
theorem box_fixed (lo hi : ℝ) (hlh : lo < hi) (z : (Nd → J → ℝ) → Nd → J → ℝ)
    (hz : ContinuousOn z (box lo hi)) :
    ∃ q ∈ box (Nd := Nd) (J := J) lo hi, ∀ n j,
      z q n j = 0 ∨ (q n j = hi ∧ 0 ≤ z q n j) ∨ (q n j = lo ∧ z q n j ≤ 0) := by
  set B := box (Nd := Nd) (J := J) lo hi with hBdef
  have hB : Convex ℝ B := convex_pi fun _ _ => convex_pi fun _ _ => convex_Icc lo hi
  have hBc : IsCompact B := isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_Icc
  have hBn : B.Nonempty := ⟨fun _ _ => lo, fun _ _ _ _ => ⟨le_rfl, hlh.le⟩⟩
  have hmem : ∀ q : Nd → J → ℝ, (fun n j => clip lo hi (q n j + z q n j)) ∈ B :=
    fun q _ _ _ _ => ⟨le_max_left _ _, max_le hlh.le (min_le_left _ _)⟩
  have hzc : Continuous fun q : B => z q.1 := hz.domRestrict
  let f : C(B, B) := ⟨fun q => ⟨fun n j => clip lo hi (q.1 n j + z q.1 n j), hmem q.1⟩, by
    apply Continuous.subtype_mk
    apply continuous_pi; intro n
    apply continuous_pi; intro j
    have h1 : Continuous fun q : B => q.1 n j :=
      (continuous_apply j).comp ((continuous_apply n).comp continuous_subtype_val)
    have h2 : Continuous fun q : B => z q.1 n j :=
      (continuous_apply j).comp ((continuous_apply n).comp hzc)
    show Continuous fun q : B => max lo (min hi (q.1 n j + z q.1 n j))
    exact continuous_const.max (continuous_const.min (h1.add h2))⟩
  obtain ⟨q, hq⟩ := brouwer_fixed_point B hB hBc hBn f
  refine ⟨q.1, q.2, fun n j => ?_⟩
  have h : clip lo hi (q.1 n j + z q.1 n j) = q.1 n j := congrArg (fun r : B => r.1 n j) hq
  exact clip_fix lo hi _ _ hlh (q.2 n (Set.mem_univ n) j (Set.mem_univ j)) h

/-! ## Part B (continuity): a unique maximiser on a fixed compact set is continuous -/

/-- **Berge, unique-maximiser case.** -/
theorem argmax_continuousAt {P X : Type*} [TopologicalSpace P] [TopologicalSpace X]
    (K : Set X) (hK : IsCompact K) (f : P × X → ℝ) (hf : Continuous f) (g : P → X)
    (hgK : ∀ p, g p ∈ K) (hg : ∀ p, ∀ x ∈ K, f (p, x) ≤ f (p, g p))
    (huniq : ∀ p, ∀ x ∈ K, (∀ y ∈ K, f (p, y) ≤ f (p, x)) → x = g p) (p0 : P) :
    ContinuousAt g p0 := by
  refine hK.tendsto_nhds_of_unique_mapClusterPt (Filter.Eventually.of_forall hgK)
    fun x hxK hcl => ?_
  apply huniq p0 x hxK
  intro y hy
  by_contra hlt
  rw [not_le] at hlt
  have hc : Continuous fun p : P × X => f p - f (p.1, y) :=
    hf.sub (hf.comp (by fun_prop))
  have hev : ∀ᶠ p in 𝓝 (p0, x), f p - f (p.1, y) < 0 :=
    hc.continuousAt.eventually (gt_mem_nhds (show f (p0, x) - f (p0, y) < 0 by linarith))
  rw [nhds_prod_eq] at hev
  obtain ⟨pa, hpa, pb, hpb, hprod⟩ := Filter.eventually_prod_iff.1 hev
  obtain ⟨p, hpb', hpa'⟩ := ((hcl.frequently hpb).and_eventually hpa).exists
  have h1 := hprod hpa' hpb'
  have h2 := hg p y hy
  simp only at h1
  linarith

variable [DecidableEq Nd] [DecidableEq J]

/-- Sell `t` more units of asset `j` at node `m`. -/
def sell (θ : Nd → J → ℝ) (m : Nd) (j : J) (t : ℝ) : Nd → J → ℝ :=
  fun n k => θ n k - (if n = m ∧ k = j then t else 0)

/-- Payoff weight of the children of `m`. -/
def w (par : Nd → Option Nd) (d : J → Nd → ℝ) (m : Nd) (j : J) (n : Nd) : ℝ :=
  if par n = some m then d j n else 0

/-- Consumption change per unit sold. -/
def a (par : Nd → Option Nd) (d : J → Nd → ℝ) (q : Nd → J → ℝ) (m : Nd) (j : J) (n : Nd) : ℝ :=
  (if n = m then q m j else 0) - w par d m j n

omit [Fintype Nd] in
theorem cons_line (par : Nd → Option Nd) (d : J → Nd → ℝ) (q : Nd → J → ℝ) (e : Nd → ℝ)
    (θ : Nd → J → ℝ) (m : Nd) (j : J) (t : ℝ) (n : Nd) :
    cons par d q e (sell θ m j t) n = cons par d q e θ n + t * a par d q m j n := by
  have hq : ∑ k, q n k * sell θ m j t n k =
      ∑ k, q n k * θ n k - (if n = m then t * q m j else 0) := by
    unfold sell
    by_cases hn : n = m
    · subst hn
      simp only [true_and, mul_sub, Finset.sum_sub_distrib, ite_true]
      congr 1
      rw [Finset.sum_eq_single j (fun k _ hk => by simp [hk]) (by simp)]
      simp [mul_comm]
    · simp [hn]
  have hi : inc par d (sell θ m j t) n = inc par d θ n - t * w par d m j n := by
    unfold inc w sell
    cases hp : par n with
    | none => simp
    | some m' =>
      simp only
      by_cases hm : m' = m
      · subst hm
        simp only [true_and, ite_true, sub_mul, Finset.sum_sub_distrib]
        congr 1
        rw [Finset.sum_eq_single j (fun k _ hk => by simp [hk]) (by simp)]
        simp
      · have : (some m' = some m) = False := by simp [hm]
        simp [hm]
  unfold cons a
  rw [hq, hi]
  split_ifs <;> ring

omit [DecidableEq Nd] in
/-- Consumption stays positive for small sales. -/
theorem line_pos (c a' : Nd → ℝ) (hc : ∀ n, 0 < c n) :
    ∀ᶠ t in 𝓝 (0 : ℝ), ∀ n, 0 < c n + t * a' n := by
  rw [Filter.eventually_all]
  intro n
  have ht : Tendsto (fun t : ℝ => c n + t * a' n) (𝓝 0) (𝓝 (c n)) := by
    have : Continuous fun t : ℝ => c n + t * a' n := by fun_prop
    simpa using this.tendsto 0
  exact ht.eventually (lt_mem_nhds (hc n))

theorem deriv_nonpos (g : ℝ → ℝ) (D : ℝ) (hg : HasDerivAt g D 0)
    (hle : ∀ᶠ t in 𝓝[>] (0 : ℝ), g t ≤ g 0) : D ≤ 0 := by
  by_contra hD
  push Not at hD
  have h1 := hg.tendsto_slope_zero_right
  have h2 : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < t⁻¹ • (g (0 + t) - g 0) :=
    h1.eventually (lt_mem_nhds hD)
  have h3 : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < t := self_mem_nhdsWithin
  obtain ⟨t, ht1, ht2, ht3⟩ := (hle.and (h2.and h3)).exists
  rw [zero_add, smul_eq_mul] at ht2
  have h4 : 0 < t * (t⁻¹ * (g t - g 0)) := mul_pos ht3 ht2
  rw [← mul_assoc, mul_inv_cancel₀ ht3.ne', one_mul] at h4
  linarith

/-- **One-sided first-order condition for selling.** -/
theorem foc_sell (V : Util) (π : Nd → ℝ) (par : Nd → Option Nd) (d : J → Nd → ℝ)
    (q : Nd → J → ℝ) (e : Nd → ℝ) (θ : Nd → J → ℝ) (m : Nd) (j : J)
    (hc : ∀ n, 0 < cons par d q e θ n)
    (hopt : ∀ᶠ t in 𝓝[>] (0 : ℝ),
      U V π (cons par d q e (sell θ m j t)) ≤ U V π (cons par d q e θ)) :
    π m * V.d (cons par d q e θ m) * q m j ≤
      ∑ n, π n * V.d (cons par d q e θ n) * w par d m j n := by
  set c := cons par d q e θ
  set a' := a par d q m j
  have hg : HasDerivAt (fun t => ∑ n, π n * V.u (c n + t * a' n))
      (∑ n, π n * (V.d (c n) * a' n)) 0 := by
    apply HasDerivAt.fun_sum
    intro n _
    have h1 : HasDerivAt (fun t : ℝ => c n + t * a' n) (a' n) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (a' n)).const_add (c n)
    have h2 : HasDerivAt (V.u) (V.d (c n)) (c n + 0 * a' n) := by
      simpa using V.deriv _ (hc n)
    exact (h2.comp 0 h1).const_mul (π n)
  have hle : ∀ᶠ t in 𝓝[>] (0 : ℝ), (fun t => ∑ n, π n * V.u (c n + t * a' n)) t ≤
      (fun t => ∑ n, π n * V.u (c n + t * a' n)) 0 := by
    filter_upwards [hopt] with t ht
    simp only [zero_mul, add_zero]
    have : ∀ n, cons par d q e (sell θ m j t) n = c n + t * a' n :=
      fun n => cons_line par d q e θ m j t n
    unfold U at ht
    simp only [this] at ht
    exact ht
  have hD := deriv_nonpos _ _ hg hle
  have hsplit : ∑ n, π n * (V.d (c n) * a' n) =
      π m * V.d (c m) * q m j - ∑ n, π n * V.d (c n) * w par d m j n := by
    simp only [a', a, mul_sub, Finset.sum_sub_distrib]
    congr 1
    · rw [Finset.sum_eq_single m (fun n _ hn => by simp [hn]) (by simp)]
      simp; ring
    · apply Finset.sum_congr rfl; intro n _; ring
  linarith

/-- **Price bound with no price in the constant.** -/
theorem price_bound (V : Util) (π : Nd → ℝ) (hπ : ∀ n, 0 < π n)
    (par : Nd → Option Nd) (d : J → Nd → ℝ) (hd : ∀ k n, 0 ≤ d k n)
    (q : Nd → J → ℝ) (e : Nd → ℝ) (_he : ∀ n, 0 < e n) (θ : Nd → J → ℝ) (m : Nd) (j : J)
    (hc : ∀ n, 0 < cons par d q e θ n)
    (hU : U V π e ≤ U V π (cons par d q e θ))
    (hopt : ∀ᶠ t in 𝓝[>] (0 : ℝ),
      U V π (cons par d q e (sell θ m j t)) ≤ U V π (cons par d q e θ)) :
    q m j * (π m * V.d (cons par d q e θ m)) ≤
      ∑ n, π n * V.d (δ V π e n) * w par d m j n := by
  have h1 := foc_sell V π par d q e θ m j hc hopt
  have hw : ∀ n, 0 ≤ w par d m j n := fun n => by unfold w; split_ifs <;> simp [hd]
  calc q m j * (π m * V.d (cons par d q e θ m))
      = π m * V.d (cons par d q e θ m) * q m j := by ring
    _ ≤ ∑ n, π n * V.d (cons par d q e θ n) * w par d m j n := h1
    _ ≤ ∑ n, π n * V.d (δ V π e n) * w par d m j n := by
        apply Finset.sum_le_sum
        intro n _
        apply mul_le_mul_of_nonneg_right _ (hw n)
        exact mul_le_mul_of_nonneg_left
          (marg_le V π e _ hπ hc hU n) (hπ n).le

/-- The price bound when consumption at `m` is at most `E` (e.g. aggregate endowment). -/
theorem price_bound_E (V : Util) (π : Nd → ℝ) (hπ : ∀ n, 0 < π n)
    (par : Nd → Option Nd) (d : J → Nd → ℝ) (hd : ∀ k n, 0 ≤ d k n)
    (q : Nd → J → ℝ) (e : Nd → ℝ) (he : ∀ n, 0 < e n) (θ : Nd → J → ℝ) (m : Nd) (j : J)
    (hc : ∀ n, 0 < cons par d q e θ n)
    (hU : U V π e ≤ U V π (cons par d q e θ))
    (hopt : ∀ᶠ t in 𝓝[>] (0 : ℝ),
      U V π (cons par d q e (sell θ m j t)) ≤ U V π (cons par d q e θ))
    (E : ℝ) (hE : cons par d q e θ m ≤ E) :
    q m j ≤ (∑ n, π n * V.d (δ V π e n) * w par d m j n) * (V.d E)⁻¹ / π m := by
  have h := price_bound V π hπ par d hd q e he θ m j hc hU hopt
  have hcm := hc m
  have hE0 : 0 < E := lt_of_lt_of_le hcm hE
  have hdE := V.d_pos E hE0
  -- d is decreasing, so d(c_m) ≥ d(E)
  have hmarg : V.d E ≤ V.d (cons par d q e θ m) := V.d_anti hcm hE
  have hEγ : V.d E * (V.d E)⁻¹ = 1 := mul_inv_cancel₀ hdE.ne'
  rw [le_div_iff₀ (hπ m)]
  by_cases hq : q m j ≤ 0
  · have hw : ∀ n, 0 ≤ w par d m j n := fun n => by unfold w; split_ifs <;> simp [hd]
    have hV : 0 ≤ ∑ n, π n * V.d (δ V π e n) * w par d m j n :=
      Finset.sum_nonneg fun n _ => mul_nonneg (mul_nonneg (hπ n).le
        (V.d_pos _ (δ_pos V π e n)).le) (hw n)
    have h1 := mul_nonneg hV (inv_nonneg.2 hdE.le)
    have h2 := mul_nonpos_of_nonpos_of_nonneg hq (hπ m).le
    linarith
  · push Not at hq
    have h2 : q m j * (π m * V.d E) ≤ q m j * (π m * V.d (cons par d q e θ m)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hmarg (hπ m).le) hq.le
    have h3 := le_trans h2 h
    have h4 := mul_le_mul_of_nonneg_right h3 (inv_nonneg.2 hdE.le)
    calc q m j * π m = q m j * (π m * V.d E) * (V.d E)⁻¹ := by
          rw [mul_assoc, mul_assoc, hEγ, mul_one]
      _ ≤ _ := h4

/-! ## Closing the cap: clearing at a fixed point of the truncated economy -/

variable {I : Type*} [Fintype I]

/-- Aggregate asset holdings (zero net supply). -/
def Zθ (θ : I → Nd → J → ℝ) (n : Nd) (j : J) : ℝ := ∑ i, θ i n j

omit [Fintype Nd] [DecidableEq Nd] [DecidableEq J] in
theorem inc_sum (par : Nd → Option Nd) (d : J → Nd → ℝ) (θ : I → Nd → J → ℝ) (n : Nd) :
    ∑ i, inc par d (θ i) n = inc par d (Zθ θ) n := by
  unfold inc Zθ
  cases par n with
  | none => simp
  | some m =>
    simp only
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j _
    rw [Finset.sum_mul]

omit [Fintype Nd] [DecidableEq Nd] [DecidableEq J] in
/-- Summed node budgets (node Walras law with the good as numeraire). -/
theorem cons_sum (par : Nd → Option Nd) (d : J → Nd → ℝ) (q : Nd → J → ℝ) (e : I → Nd → ℝ)
    (θ : I → Nd → J → ℝ) (n : Nd) :
    ∑ i, cons par d q (e i) (θ i) n =
      ∑ i, e i n + inc par d (Zθ θ) n - ∑ k, q n k * Zθ θ n k := by
  unfold cons
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, inc_sum]
  congr 1
  unfold Zθ
  simp only [Finset.mul_sum]
  exact Finset.sum_comm

/-- The price-free constant of household data. -/
def Vb (V : Util) (π e : Nd → ℝ) (par : Nd → Option Nd) (d : J → Nd → ℝ) (n : Nd) (j : J) : ℝ :=
  ∑ k, π k * V.d (δ V π e k) * w par d n j k

/-- **Clearing at the cap.** At a fixed point of the truncated price map every asset price is
either interior (excess zero) or at the cap `Q` with nonnegative excess. If `Q` exceeds the
price-free bound `Vb · (V.d E)⁻¹ / π` with `E n = Σ_i e i n`, every asset market clears at every node
and aggregate consumption equals aggregate endowment. The cap `Q` depends only on preferences,
endowments and payoffs: not on prices and not on any portfolio bound. -/
theorem clear_at_cap (par : Nd → Option Nd) (rank : Nd → ℕ)
    (hrank : ∀ n m, par n = some m → rank m < rank n)
    (d : J → Nd → ℝ) (hd : ∀ k n, 0 ≤ d k n) (q : Nd → J → ℝ) (Q : ℝ) (hQ0 : 0 ≤ Q)
    (V : I → Util) (π e : I → Nd → ℝ) (hπ : ∀ i n, 0 < π i n)
    (he : ∀ i n, 0 < e i n) (θ : I → Nd → J → ℝ)
    (hc : ∀ i n, 0 < cons par d q (e i) (θ i) n)
    (hU : ∀ i, U (V i) (π i) (e i) ≤ U (V i) (π i) (cons par d q (e i) (θ i)))
    (hsell : ∀ i n j, 0 < θ i n j → ∀ᶠ t in 𝓝[>] (0 : ℝ),
      U (V i) (π i) (cons par d q (e i) (sell (θ i) n j t)) ≤
        U (V i) (π i) (cons par d q (e i) (θ i)))
    (hfix : ∀ n j, Zθ θ n j = 0 ∨ (q n j = Q ∧ 0 ≤ Zθ θ n j))
    (hQ : ∀ i n j, Vb (V i) (π i) (e i) par d n j * ((V i).d (∑ l, e l n))⁻¹ / π i n < Q) :
    ∀ n, (∀ j, Zθ θ n j = 0) ∧ ∑ i, cons par d q (e i) (θ i) n = ∑ i, e i n := by
  have key : ∀ k, ∀ n, rank n = k →
      (∀ j, Zθ θ n j = 0) ∧ ∑ i, cons par d q (e i) (θ i) n = ∑ i, e i n := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      intro n hn
      have hinc : inc par d (Zθ θ) n = 0 := by
        unfold inc
        cases hpn : par n with
        | none => rfl
        | some m =>
          simp only
          have hm := (ih (rank m) (hn ▸ hrank n m hpn) m rfl).1
          simp [hm]
      have hsum := cons_sum par d q e θ n
      rw [hinc, add_zero] at hsum
      have hS : 0 ≤ ∑ j, q n j * Zθ θ n j := by
        apply Finset.sum_nonneg
        intro j _
        rcases hfix n j with h | ⟨h1, h2⟩
        · rw [h, mul_zero]
        · rw [h1]; exact mul_nonneg hQ0 h2
      have hcap : ∀ i, cons par d q (e i) (θ i) n ≤ ∑ l, e l n := by
        intro i
        have h1 : cons par d q (e i) (θ i) n ≤ ∑ l, cons par d q (e l) (θ l) n :=
          Finset.single_le_sum (f := fun l => cons par d q (e l) (θ l) n)
            (fun l _ => (hc l n).le) (mem_univ i)
        linarith
      have hz : ∀ j, Zθ θ n j = 0 := by
        intro j
        rcases hfix n j with h | ⟨h1, h2⟩
        · exact h
        · by_contra hne
          have hpos : 0 < Zθ θ n j := lt_of_le_of_ne h2 (Ne.symm hne)
          obtain ⟨i, -, hi⟩ : ∃ i ∈ (univ : Finset I), 0 < θ i n j := by
            by_contra hall
            push Not at hall
            have : Zθ θ n j ≤ 0 := by
              unfold Zθ; exact Finset.sum_nonpos fun i hi => hall i hi
            linarith
          have hb := price_bound_E (V i) (π i) (hπ i) par d hd q (e i) (he i) (θ i) n j
            (hc i) (hU i) (hsell i n j hi) (∑ l, e l n) (hcap i)
          have h3 := hQ i n j
          unfold Vb at h3
          rw [h1] at hb
          linarith
      refine ⟨hz, ?_⟩
      have : ∑ j, q n j * Zθ θ n j = 0 := by simp [hz]
      linarith
  exact fun n => key (rank n) n rfl

/-! ## Part D: the lower boundary of the price box -/

/-- **One-sided first-order condition for buying.** -/
theorem foc_buy (V : Util) (π : Nd → ℝ) (par : Nd → Option Nd) (d : J → Nd → ℝ)
    (q : Nd → J → ℝ) (e : Nd → ℝ) (θ : Nd → J → ℝ) (m : Nd) (j : J)
    (hc : ∀ n, 0 < cons par d q e θ n)
    (hopt : ∀ᶠ t in 𝓝[>] (0 : ℝ),
      U V π (cons par d q e (sell θ m j (-t))) ≤ U V π (cons par d q e θ)) :
    ∑ n, π n * V.d (cons par d q e θ n) * w par d m j n ≤
      π m * V.d (cons par d q e θ m) * q m j := by
  set c := cons par d q e θ
  set a' := a par d q m j
  have hg : HasDerivAt (fun t => ∑ n, π n * V.u (c n + (-t) * a' n))
      (∑ n, π n * (V.d (c n) * (-a' n))) 0 := by
    apply HasDerivAt.fun_sum
    intro n _
    have h1 : HasDerivAt (fun t : ℝ => c n + (-t) * a' n) (-a' n) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).neg.mul_const (a' n)).const_add (c n)
    have h2 : HasDerivAt (V.u) (V.d (c n)) (c n + (-0) * a' n) := by
      simpa using V.deriv _ (hc n)
    exact (h2.comp 0 h1).const_mul (π n)
  have hle : ∀ᶠ t in 𝓝[>] (0 : ℝ), (fun t => ∑ n, π n * V.u (c n + (-t) * a' n)) t ≤
      (fun t => ∑ n, π n * V.u (c n + (-t) * a' n)) 0 := by
    filter_upwards [hopt] with t ht
    simp only [neg_zero, zero_mul, add_zero]
    have : ∀ n, cons par d q e (sell θ m j (-t)) n = c n + (-t) * a' n :=
      fun n => cons_line par d q e θ m j (-t) n
    unfold U at ht
    simp only [this] at ht
    exact ht
  have hD := deriv_nonpos _ _ hg hle
  have hneg : ∑ n, π n * (V.d (c n) * (-a' n)) = -∑ n, π n * (V.d (c n) * a' n) := by
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl; intro n _; ring
  have hsplit : ∑ n, π n * (V.d (c n) * a' n) =
      π m * V.d (c m) * q m j - ∑ n, π n * V.d (c n) * w par d m j n := by
    simp only [a', a, mul_sub, Finset.sum_sub_distrib]
    congr 1
    · rw [Finset.sum_eq_single m (fun n _ hn => by simp [hn]) (by simp)]
      simp; ring
    · apply Finset.sum_congr rfl; intro n _; ring
  linarith

/-- **Positive price.** If buying more does not help and asset `j` pays a positive amount at some
child of `m`, its price at `m` is positive. -/
theorem q_pos (V : Util) (π : Nd → ℝ) (hπ : ∀ n, 0 < π n) (par : Nd → Option Nd)
    (d : J → Nd → ℝ) (hd : ∀ k n, 0 ≤ d k n)
    (q : Nd → J → ℝ) (e : Nd → ℝ) (θ : Nd → J → ℝ) (m : Nd) (j : J)
    (hc : ∀ n, 0 < cons par d q e θ n)
    (hopt : ∀ᶠ t in 𝓝[>] (0 : ℝ),
      U V π (cons par d q e (sell θ m j (-t))) ≤ U V π (cons par d q e θ))
    (hpay : ∃ n, par n = some m ∧ 0 < d j n) : 0 < q m j := by
  have hb := foc_buy V π par d q e θ m j hc hopt
  obtain ⟨n0, hp0, hd0⟩ := hpay
  have hS : 0 < ∑ n, π n * V.d (cons par d q e θ n) * w par d m j n := by
    apply Finset.sum_pos'
    · intro n _
      apply mul_nonneg (mul_nonneg (hπ n).le (V.d_pos _ (hc n)).le)
      unfold w; split_ifs <;> simp [hd]
    · refine ⟨n0, mem_univ _, ?_⟩
      apply mul_pos (mul_pos (hπ n0) (V.d_pos _ (hc n0)))
      unfold w; simpa [hp0] using hd0
  have hk : 0 ≤ π m * V.d (cons par d q e θ m) :=
    mul_nonneg (hπ m).le (V.d_pos _ (hc m)).le
  exact pos_of_mul_pos_right (by linarith) hk

/-- **Clearing at a fixed point of the clipped price map**, with both boundaries. Each price is
interior with zero excess, at the cap `Q` with excess `≥ 0`, or at a floor `≤ 0` with excess
`≤ 0`. The floor case is excluded by `q_pos`; the cap case by `clear_at_cap`. Assets at nodes
without a paying child (e.g. leaves) are not traded. -/
theorem clear_at_box (par : Nd → Option Nd) (rank : Nd → ℕ)
    (hrank : ∀ n m, par n = some m → rank m < rank n)
    (d : J → Nd → ℝ) (hd : ∀ k n, 0 ≤ d k n) (q : Nd → J → ℝ) (Q : ℝ) (hQ0 : 0 ≤ Q)
    (V : I → Util) (π e : I → Nd → ℝ) (hπ : ∀ i n, 0 < π i n)
    (he : ∀ i n, 0 < e i n) (θ : I → Nd → J → ℝ)
    (hc : ∀ i n, 0 < cons par d q (e i) (θ i) n)
    (hU : ∀ i, U (V i) (π i) (e i) ≤ U (V i) (π i) (cons par d q (e i) (θ i)))
    (hsell : ∀ i n j, 0 < θ i n j → ∀ᶠ t in 𝓝[>] (0 : ℝ),
      U (V i) (π i) (cons par d q (e i) (sell (θ i) n j t)) ≤
        U (V i) (π i) (cons par d q (e i) (θ i)))
    (hbuy : ∀ i n j, θ i n j < 0 → ∀ᶠ t in 𝓝[>] (0 : ℝ),
      U (V i) (π i) (cons par d q (e i) (sell (θ i) n j (-t))) ≤
        U (V i) (π i) (cons par d q (e i) (θ i)))
    (hpay : ∀ n j, (∃ k, par k = some n ∧ 0 < d j k) ∨ ∀ i, θ i n j = 0)
    (hfix : ∀ n j, Zθ θ n j = 0 ∨ (q n j = Q ∧ 0 ≤ Zθ θ n j) ∨ (q n j ≤ 0 ∧ Zθ θ n j ≤ 0))
    (hQ : ∀ i n j, Vb (V i) (π i) (e i) par d n j * ((V i).d (∑ l, e l n))⁻¹ / π i n < Q) :
    ∀ n, (∀ j, Zθ θ n j = 0) ∧ ∑ i, cons par d q (e i) (θ i) n = ∑ i, e i n := by
  have hfix2 : ∀ n j, Zθ θ n j = 0 ∨ (q n j = Q ∧ 0 ≤ Zθ θ n j) := by
    intro n j
    rcases hfix n j with h | h | ⟨h1, h2⟩
    · exact Or.inl h
    · exact Or.inr h
    · left
      rcases hpay n j with ⟨k, hk, hdk⟩ | hz
      · by_contra hne
        have hneg : Zθ θ n j < 0 := lt_of_le_of_ne h2 hne
        obtain ⟨i, -, hi⟩ : ∃ i ∈ (univ : Finset I), θ i n j < 0 := by
          by_contra hall
          push Not at hall
          have : 0 ≤ Zθ θ n j := by
            unfold Zθ; exact Finset.sum_nonneg fun i hi => hall i hi
          linarith
        have := q_pos (V i) (π i) (hπ i) par d hd q (e i) (θ i) n j (hc i)
          (hbuy i n j hi) ⟨k, hk, hdk⟩
        linarith
      · unfold Zθ; simp [hz]
  exact clear_at_cap par rank hrank d hd q Q hQ0 V π e hπ he θ hc hU hsell hfix2 hQ

/-! ## Part E: portfolio bounds that do not depend on the portfolio limit -/

/-- The bound after `k` steps up from the leaves. -/
def Bseq (M C Q : ℝ) (nJ : ℕ) : ℕ → ℝ
  | 0 => 0
  | k + 1 => M * (C + Q * (nJ : ℝ) * Bseq M C Q nJ k)

theorem Bseq_nonneg {M C Q : ℝ} {nJ : ℕ} (hM : 0 ≤ M) (hC : 0 ≤ C) (hQ : 0 ≤ Q) :
    ∀ k, 0 ≤ Bseq M C Q nJ k
  | 0 => by simp [Bseq]
  | k + 1 => by
    have := Bseq_nonneg (nJ := nJ) hM hC hQ k
    simp only [Bseq]
    positivity

omit [Fintype Nd] [DecidableEq Nd] [DecidableEq J] in
/-- **Portfolio bound independent of `K`.** Suppose holdings are zero at nodes of rank `≥ R`,
prices satisfy `|q| ≤ Q`, consumption satisfies `|c − e| ≤ C` (at a cleared fixed point
`0 < c ≤ E` gives this), and payoffs are non-redundant with constant `M` for the holdings: if the payoff of `θ m` at
every child of `m` is at most `b` in absolute value, every entry of `θ m` is at most `M b`
(trivial where nothing is held, e.g. at leaves; implied by a left inverse of the payoff
matrix at nodes where trade happens).
Then every holding is bounded by `Bseq M C Q |J| R`, which involves no portfolio limit. -/
theorem theta_bound (par : Nd → Option Nd) (rank : Nd → ℕ)
    (hrank : ∀ n m, par n = some m → rank m < rank n) (R : ℕ) (d : J → Nd → ℝ)
    (q : Nd → J → ℝ) (Q : ℝ) (hQ0 : 0 ≤ Q) (e : Nd → ℝ) (θ : Nd → J → ℝ) (M C : ℝ)
    (hM : 0 ≤ M) (hC : 0 ≤ C)
    (hleaf : ∀ n, R ≤ rank n → ∀ j, θ n j = 0)
    (hq : ∀ n j, |q n j| ≤ Q)
    (hce : ∀ n, |cons par d q e θ n - e n| ≤ C)
    (hinv : ∀ m (b : ℝ), 0 ≤ b → (∀ n, par n = some m → |∑ j, θ m j * d j n| ≤ b) →
      ∀ j, |θ m j| ≤ M * b) :
    ∀ n j, |θ n j| ≤ Bseq M C Q (Fintype.card J) R := by
  have key : ∀ k, ∀ n, R ≤ rank n + k → ∀ j, |θ n j| ≤ Bseq M C Q (Fintype.card J) k := by
    intro k
    induction k with
    | zero =>
      intro n hn j
      rw [Nat.add_zero] at hn
      rw [hleaf n hn j]; simp [Bseq]
    | succ k ih =>
      intro m hm j
      by_cases hR : R ≤ rank m
      · rw [hleaf m hR j, abs_zero]; exact Bseq_nonneg hM hC hQ0 _
      · show |θ m j| ≤ M * (C + Q * (Fintype.card J : ℝ) * Bseq M C Q (Fintype.card J) k)
        refine hinv m _ (add_nonneg hC (mul_nonneg (mul_nonneg hQ0 (Nat.cast_nonneg _))
          (Bseq_nonneg hM hC hQ0 k))) (fun n hpar => ?_) j
        have hchild : ∀ l, |θ n l| ≤ Bseq M C Q (Fintype.card J) k :=
          ih n (by have := hrank n m hpar; omega)
        have hinc : ∑ l, θ m l * d l n = cons par d q e θ n - e n + ∑ l, q n l * θ n l := by
          have h0 : inc par d θ n = ∑ l, θ m l * d l n := by simp [inc, hpar]
          rw [← h0]; unfold cons; ring
        rw [hinc]
        have h1 : |∑ l, q n l * θ n l| ≤ Q * (Fintype.card J : ℝ) *
            Bseq M C Q (Fintype.card J) k := by
          calc |∑ l, q n l * θ n l| ≤ ∑ l, |q n l * θ n l| := Finset.abs_sum_le_sum_abs _ _
            _ ≤ ∑ _l : J, Q * Bseq M C Q (Fintype.card J) k := by
                apply Finset.sum_le_sum
                intro l _
                rw [abs_mul]
                exact mul_le_mul (hq n l) (hchild l) (abs_nonneg _) hQ0
            _ = Q * (Fintype.card J : ℝ) * Bseq M C Q (Fintype.card J) k := by
                rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
        calc |cons par d q e θ n - e n + ∑ l, q n l * θ n l|
            ≤ |cons par d q e θ n - e n| + |∑ l, q n l * θ n l| := abs_add_le _ _
          _ ≤ C + Q * (Fintype.card J : ℝ) * Bseq M C Q (Fintype.card J) k :=
              add_le_add (hce n) h1
  intro n j
  exact key R n (by omega) j


/-! ## Part B (local conditions): optimality in the box gives the one-sided conditions -/

omit [Fintype Nd] [DecidableEq Nd] [DecidableEq J] in
theorem cons_zero (par : Nd → Option Nd) (d : J → Nd → ℝ) (q : Nd → J → ℝ) (e : Nd → ℝ)
    (n : Nd) : cons par d q e 0 n = e n := by
  unfold cons inc
  cases par n <;> simp

omit [DecidableEq Nd] [DecidableEq J] in
/-- Moving a holding toward zero never leaves the box `|θ| ≤ K`, so optimality in the box
implies that selling a positive holding (`s = 1`) or buying back a short position (`s = −1`)
does not help. -/
theorem box_sell (V : Util) (π : Nd → ℝ) (par : Nd → Option Nd) (d : J → Nd → ℝ)
    (q : Nd → J → ℝ) (e : Nd → ℝ) (K : ℝ) (θ : Nd → J → ℝ) [DecidableEq Nd] [DecidableEq J]
    (hK : ∀ n j, |θ n j| ≤ K) (tr : Nd → J → Bool) (htr : ∀ n j, tr n j = false → θ n j = 0)
    (hc : ∀ n, 0 < cons par d q e θ n)
    (hopt : ∀ θ' : Nd → J → ℝ, (∀ n j, |θ' n j| ≤ K) → (∀ n j, tr n j = false → θ' n j = 0) →
      (∀ n, 0 < cons par d q e θ' n) →
      U V π (cons par d q e θ') ≤ U V π (cons par d q e θ))
    (m : Nd) (j : J) (s : ℝ) (hs1 : s = 1 ∨ s = -1) (hs : 0 < s * θ m j) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ),
      U V π (cons par d q e (sell θ m j (s * t))) ≤ U V π (cons par d q e θ) := by
  have hθ0 : θ m j ≠ 0 := by rintro h; rw [h, mul_zero] at hs; exact lt_irrefl _ hs
  have hlt : ∀ᶠ t in 𝓝[>] (0 : ℝ), t < |θ m j| :=
    (gt_mem_nhds (abs_pos.mpr hθ0)).filter_mono nhdsWithin_le_nhds
  have hpos : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ n,
      0 < cons par d q e θ n + t * (s * a par d q m j n) :=
    (line_pos _ (fun n => s * a par d q m j n) hc).filter_mono nhdsWithin_le_nhds
  filter_upwards [eventually_mem_nhdsWithin, hlt, hpos] with t h0 h1 h2
  have ht : 0 < t := h0
  apply hopt
  · intro n k
    unfold sell
    split_ifs with h
    · rw [h.1, h.2]
      have hKm := hK m j
      rcases hs1 with rfl | rfl
      · have hθ : 0 < θ m j := by linarith
        rw [abs_of_pos hθ] at h1 hKm
        rw [abs_le]; constructor <;> linarith
      · have hθ : θ m j < 0 := by linarith
        rw [abs_of_neg hθ] at h1 hKm
        rw [abs_le]; constructor <;> linarith
    · rw [sub_zero]; exact hK n k
  · intro n k hnk
    unfold sell
    split_ifs with h
    · rw [h.1, h.2] at hnk; exact absurd (htr m j hnk) hθ0
    · rw [sub_zero]; exact htr n k hnk
  · intro n
    rw [cons_line, show s * t * a par d q m j n = t * (s * a par d q m j n) by ring]
    exact h2 n

/-- **Clearing from truncated demands.** Suppose each household has a truncated demand
`D i q` (portfolios with `|θ| ≤ K`) that is continuous on the price box `[−1, Q]`, keeps
consumption positive, does not trade assets outside the mask `tr`, and is optimal among such
box portfolios with positive consumption; every asset in the mask has a paying child; and the cap `Q` is above the price-free bound. Then there
are prices in the box at which every asset market clears at every node and aggregate
consumption equals aggregate endowment. (Brouwer + `clear_at_box`.) -/
theorem exists_truncated_clearing (par : Nd → Option Nd) (rank : Nd → ℕ)
    (hrank : ∀ n m, par n = some m → rank m < rank n)
    (d : J → Nd → ℝ) (hd : ∀ k n, 0 ≤ d k n) (Q : ℝ) (hQ0 : 0 ≤ Q)
    (V : I → Util) (π e : I → Nd → ℝ) (hπ : ∀ i n, 0 < π i n)
    (he : ∀ i n, 0 < e i n) (K : ℝ) (hK0 : 0 ≤ K)
    (D : I → (Nd → J → ℝ) → Nd → J → ℝ)
    (hDc : ∀ i, ContinuousOn (D i) (box (-1) Q))
    (hDK : ∀ i q, q ∈ box (Nd := Nd) (J := J) (-1) Q → ∀ n j, |D i q n j| ≤ K)
    (hDpos : ∀ i q, q ∈ box (Nd := Nd) (J := J) (-1) Q → ∀ n,
      0 < cons par d q (e i) (D i q) n)
    (tr : Nd → J → Bool)
    (hDtr : ∀ i q, q ∈ box (Nd := Nd) (J := J) (-1) Q → ∀ n j, tr n j = false → D i q n j = 0)
    (hDopt : ∀ i q, q ∈ box (Nd := Nd) (J := J) (-1) Q → ∀ θ' : Nd → J → ℝ,
      (∀ n j, |θ' n j| ≤ K) → (∀ n j, tr n j = false → θ' n j = 0) →
      (∀ n, 0 < cons par d q (e i) θ' n) →
      U (V i) (π i) (cons par d q (e i) θ') ≤ U (V i) (π i) (cons par d q (e i) (D i q)))
    (hpay : ∀ n j, tr n j = true → ∃ k, par k = some n ∧ 0 < d j k)
    (hQ : ∀ i n j, Vb (V i) (π i) (e i) par d n j * ((V i).d (∑ l, e l n))⁻¹ / π i n < Q) :
    ∃ q ∈ box (Nd := Nd) (J := J) (-1) Q, ∀ n,
      (∀ j, Zθ (fun i => D i q) n j = 0) ∧
        ∑ i, cons par d q (e i) (D i q) n = ∑ i, e i n := by
  have hzc : ContinuousOn (fun q => Zθ (fun i => D i q)) (box (Nd := Nd) (J := J) (-1) Q) := by
    apply continuousOn_pi.2; intro n
    apply continuousOn_pi.2; intro j
    unfold Zθ
    apply continuousOn_finsetSum
    intro i _
    exact (continuous_apply j).comp_continuousOn ((continuous_apply n).comp_continuousOn (hDc i))
  obtain ⟨q, hqB, hfix⟩ := box_fixed (-1) Q (by linarith) _ hzc
  refine ⟨q, hqB, ?_⟩
  have hc0 : ∀ i, cons par d q (e i) 0 = e i := fun i => funext (cons_zero par d q (e i))
  apply clear_at_box par rank hrank d hd q Q hQ0 V π e hπ he (fun i => D i q)
    (fun i => hDpos i q hqB)
  · intro i
    have h := hDopt i q hqB 0 (fun n j => by simp [hK0]) (fun _ _ _ => rfl)
      (fun n => by rw [cons_zero]; exact he i n)
    rw [hc0] at h
    exact h
  · intro i n j hi
    have h := box_sell (V i) (π i) par d q (e i) K (D i q) (hDK i q hqB) tr (hDtr i q hqB) (hDpos i q hqB)
      (hDopt i q hqB) n j 1 (Or.inl rfl) (by rw [one_mul]; exact hi)
    simp only [one_mul] at h
    exact h
  · intro i n j hi
    have h := box_sell (V i) (π i) par d q (e i) K (D i q) (hDK i q hqB) tr (hDtr i q hqB) (hDpos i q hqB)
      (hDopt i q hqB) n j (-1) (Or.inr rfl) (by linarith)
    simp only [neg_one_mul] at h
    exact h
  · intro n j
    cases htrnj : tr n j
    · exact Or.inr fun i => hDtr i q hqB n j htrnj
    · exact Or.inl (hpay n j htrnj)
  · exact fun n j => (hfix n j).imp id (Or.imp id fun h => ⟨by linarith [h.1], h.2⟩)
  · exact hQ

/-! ## Part B′: constructing the truncated demand, and removing `K` -/

/-- Strict tangent-line inequality for `u` (strict concavity). -/
def Sb (tr : Nd → J → Bool) (K : ℝ) : Set (Nd → J → ℝ) :=
  {θ | ∀ n j, |θ n j| ≤ K ∧ (tr n j = false → θ n j = 0)}

omit [Fintype Nd] [Fintype J] [DecidableEq Nd] [DecidableEq J] in
theorem mem_Sb {tr : Nd → J → Bool} {K : ℝ} {θ : Nd → J → ℝ} :
    θ ∈ Sb tr K ↔ ∀ n j, |θ n j| ≤ K ∧ (tr n j = false → θ n j = 0) := Iff.rfl

omit [Fintype Nd] [Fintype J] [DecidableEq Nd] [DecidableEq J] in
theorem zero_mem_Sb {tr : Nd → J → Bool} {K : ℝ} (hK : 0 ≤ K) :
    (0 : Nd → J → ℝ) ∈ Sb tr K :=
  mem_Sb.2 fun _ _ => ⟨by simp [hK], fun _ => rfl⟩

omit [Fintype Nd] [Fintype J] [DecidableEq Nd] [DecidableEq J] in
theorem Sb_comb {tr : Nd → J → Bool} {K : ℝ} {x y : Nd → J → ℝ} {s t : ℝ} (hs : 0 ≤ s)
    (ht : 0 ≤ t) (hst : s + t = 1) (hx : x ∈ Sb tr K) (hy : y ∈ Sb tr K) :
    (fun n j => s * x n j + t * y n j) ∈ Sb tr K := by
  rw [mem_Sb] at hx hy ⊢
  intro n j
  refine ⟨?_, fun h => by simp [(hx n j).2 h, (hy n j).2 h]⟩
  calc |s * x n j + t * y n j| ≤ s * |x n j| + t * |y n j| := by
        have := abs_add_le (s * x n j) (t * y n j)
        rwa [abs_mul, abs_mul, abs_of_nonneg hs, abs_of_nonneg ht] at this
    _ ≤ s * K + t * K := add_le_add (mul_le_mul_of_nonneg_left (hx n j).1 hs)
        (mul_le_mul_of_nonneg_left (hy n j).1 ht)
    _ = K := by rw [← add_mul, hst, one_mul]

omit [Fintype Nd] [Fintype J] [DecidableEq Nd] [DecidableEq J] in
theorem Sb_compact (tr : Nd → J → Bool) (K : ℝ) : IsCompact (Sb tr K) := by
  have hB : IsCompact (box (Nd := Nd) (J := J) (-K) K) :=
    isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_Icc
  refine hB.of_isClosed_subset ?_ ?_
  · have : Sb tr K = ⋂ n, ⋂ j,
        {θ : Nd → J → ℝ | |θ n j| ≤ K ∧ (tr n j = false → θ n j = 0)} := by
      ext θ; simp [Sb]
    rw [this]
    refine isClosed_iInter fun n => isClosed_iInter fun j => ?_
    have hc : Continuous fun θ : Nd → J → ℝ => θ n j :=
      (continuous_apply j).comp (continuous_apply n)
    rw [Set.ofPred_and]
    refine IsClosed.inter (isClosed_le (continuous_abs.comp hc) continuous_const) ?_
    cases tr n j
    · simpa using isClosed_eq hc continuous_const
    · simp
  · intro θ hθ n _ j _
    exact abs_le.mp ((mem_Sb.1 hθ) n j).1

omit [Fintype Nd] [DecidableEq Nd] [DecidableEq J] in
/-- Consumption is affine in the portfolio. -/
theorem cons_comb (par : Nd → Option Nd) (d : J → Nd → ℝ) (q : Nd → J → ℝ) (e : Nd → ℝ)
    (x y : Nd → J → ℝ) (s t : ℝ) (n : Nd) :
    cons par d q e (fun n j => s * x n j + t * y n j) n =
      s * cons par d q e x n + t * cons par d q e y n + (1 - s - t) * e n := by
  have h2 : ∑ k, q n k * (s * x n k + t * y n k) =
      s * ∑ k, q n k * x n k + t * ∑ k, q n k * y n k := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k _ => by ring
  have h1 : inc par d (fun n j => s * x n j + t * y n j) n =
      s * inc par d x n + t * inc par d y n := by
    unfold inc
    cases par n with
    | none => simp
    | some m =>
      simp only
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun k _ => by ring
  simp only [cons]
  rw [h1, h2]
  ring

omit [Fintype Nd] [DecidableEq Nd] [DecidableEq J] in
theorem cons_cont (par : Nd → Option Nd) (d : J → Nd → ℝ) (e : Nd → ℝ) (n : Nd) :
    Continuous fun p : (Nd → J → ℝ) × (Nd → J → ℝ) => cons par d p.1 e p.2 n := by
  have hc : ∀ (m : Nd) (k : J), Continuous fun p : (Nd → J → ℝ) × (Nd → J → ℝ) => p.2 m k :=
    fun m k => (continuous_apply k).comp ((continuous_apply m).comp continuous_snd)
  have hq : ∀ k, Continuous fun p : (Nd → J → ℝ) × (Nd → J → ℝ) => p.1 n k :=
    fun k => (continuous_apply k).comp ((continuous_apply n).comp continuous_fst)
  have hs : Continuous fun p : (Nd → J → ℝ) × (Nd → J → ℝ) => ∑ k, p.1 n k * p.2 n k :=
    continuous_finsetSum _ fun k _ => (hq k).mul (hc n k)
  unfold cons inc
  cases par n with
  | none => exact (continuous_const.add continuous_const).sub hs
  | some m =>
    exact (continuous_const.add
      (continuous_finsetSum _ fun k _ => (hc m k).mul continuous_const)).sub hs

/-- The objective with the extended utility, as a function of (prices, portfolio). -/
def Fobj (V : Util) (ε : ℝ) (π : Nd → ℝ) (par : Nd → Option Nd) (d : J → Nd → ℝ) (e : Nd → ℝ)
    (p : (Nd → J → ℝ) × (Nd → J → ℝ)) : ℝ :=
  ∑ n, π n * uh V ε (cons par d p.1 e p.2 n)

omit [DecidableEq Nd] [DecidableEq J] in
theorem Fobj_cont (V : Util) (ε : ℝ) (hε : 0 < ε) (π : Nd → ℝ) (par : Nd → Option Nd)
    (d : J → Nd → ℝ) (e : Nd → ℝ) : Continuous (Fobj V ε π par d e) := by
  unfold Fobj
  exact continuous_finsetSum _ fun n _ =>
    continuous_const.mul ((uh_cont V hε).comp (cons_cont par d e n))

omit [DecidableEq Nd] [DecidableEq J] in
/-- A maximiser of the extended objective over the masked box lies above the floor. -/
theorem max_floor (V : Util) (π e : Nd → ℝ) (hπ : ∀ n, 0 < π n)
    (_he : ∀ n, 0 < e n) (ε : ℝ) (hε : 0 < ε) (hεδ : ∀ n, ε < δ V π e n)
    (hεe : ∀ n, ε ≤ e n) (par : Nd → Option Nd) (d : J → Nd → ℝ) (q : Nd → J → ℝ)
    (tr : Nd → J → Bool) (K : ℝ) (hK : 0 ≤ K) (θ : Nd → J → ℝ)
    (hmax : ∀ θ' ∈ Sb tr K, Fobj V ε π par d e (q, θ') ≤ Fobj V ε π par d e (q, θ))
    (n : Nd) : δ V π e n ≤ cons par d q e θ n := by
  have h1 := hmax 0 (zero_mem_Sb hK)
  have h2 : Fobj V ε π par d e (q, 0) = U V π e := by
    simp only [Fobj, U]
    exact Finset.sum_congr rfl fun n _ => by rw [cons_zero, uh_eq V (hεe n)]
  have h3 : Fobj V ε π par d e (q, θ) ≤ U V π (fun n => max (cons par d q e θ n) ε) := by
    simp only [Fobj, U]
    exact Finset.sum_le_sum fun n _ => mul_le_mul_of_nonneg_left (uh_le V hε _) (hπ n).le
  have h4 : δ V π e n ≤ max (cons par d q e θ n) ε :=
    floor V π e (fun n => max (cons par d q e θ n) ε) hπ
      (fun n => lt_of_lt_of_le hε (le_max_right _ _)) (by linarith) n
  rcases le_total ε (cons par d q e θ n) with h | h
  · rwa [max_eq_left h] at h4
  · rw [max_eq_right h] at h4; linarith [hεδ n]

theorem Bseq_zero (M Q : ℝ) (nJ : ℕ) : ∀ k, Bseq M 0 Q nJ k = 0
  | 0 => by simp [Bseq]
  | k + 1 => by simp [Bseq, Bseq_zero M Q nJ k]

omit [DecidableEq Nd] [DecidableEq J] in
/-- **Consumption determines the portfolio** (non-redundant traded payoffs). -/
theorem cons_inj (par : Nd → Option Nd) (rank : Nd → ℕ)
    (hrank : ∀ n m, par n = some m → rank m < rank n) (R : ℕ) (hR : ∀ n, rank n < R)
    (d : J → Nd → ℝ) (q : Nd → J → ℝ) (tr : Nd → J → Bool) (M : ℝ) (hM : 0 ≤ M)
    (hinvM : ∀ m (v : J → ℝ) (b : ℝ), 0 ≤ b → (∀ j, tr m j = false → v j = 0) →
      (∀ n, par n = some m → |∑ j, v j * d j n| ≤ b) → ∀ j, |v j| ≤ M * b)
    (e : Nd → ℝ) (x y : Nd → J → ℝ) (hx : ∀ n j, tr n j = false → x n j = 0)
    (hy : ∀ n j, tr n j = false → y n j = 0)
    (hxy : ∀ n, cons par d q e x n = cons par d q e y n) : x = y := by
  obtain ⟨v, hv⟩ : ∃ v : Nd → J → ℝ, v = fun n j => 1 * x n j + (-1) * y n j := ⟨_, rfl⟩
  have hQ0 : 0 ≤ ∑ m, ∑ k, |q m k| :=
    Finset.sum_nonneg fun m _ => Finset.sum_nonneg fun k _ => abs_nonneg (q m k)
  have hQ : ∀ n j, |q n j| ≤ ∑ m, ∑ k, |q m k| := fun n j =>
    (Finset.single_le_sum (f := fun k => |q n k|) (fun k _ => abs_nonneg _)
      (Finset.mem_univ j)).trans
      (Finset.single_le_sum (f := fun m => ∑ k, |q m k|)
        (fun m _ => Finset.sum_nonneg fun k _ => abs_nonneg _) (Finset.mem_univ n))
  have hce : ∀ n, |cons par d q e v n - e n| ≤ 0 := fun n => by
    have : cons par d q e v n - e n = 0 := by rw [hv, cons_comb, hxy n]; ring
    rw [this, abs_zero]
  have hb := theta_bound par rank hrank R d q _ hQ0 e v M 0 hM le_rfl
    (fun n hn _ => absurd (hR n) (by omega)) hQ hce
    (fun m b hb h => hinvM m (v m) b hb
      (fun j hj => by rw [hv]; simp [hx m j hj, hy m j hj]) h)
  funext n j
  have h := hb n j
  rw [Bseq_zero] at h
  have h0 : v n j = 0 := abs_eq_zero.mp (le_antisymm h (abs_nonneg _))
  rw [hv] at h0
  simp only [one_mul, neg_one_mul] at h0
  linarith

omit [DecidableEq Nd] [DecidableEq J] in
/-- **The truncated demand exists and is continuous.** For one household (any `Util` `V`), with the
mask `tr` and non-redundant traded payoffs, there is a demand `D`, continuous in prices, in the
masked box `|θ| ≤ K`, with consumption above the price-free floor, and optimal for the true
utility among masked box portfolios with positive consumption. -/
theorem exists_demand (V : Util) (π e : Nd → ℝ) (hπ : ∀ n, 0 < π n)
    (he : ∀ n, 0 < e n) (par : Nd → Option Nd) (rank : Nd → ℕ)
    (hrank : ∀ n m, par n = some m → rank m < rank n) (R : ℕ) (hR : ∀ n, rank n < R)
    (d : J → Nd → ℝ) (tr : Nd → J → Bool) (M : ℝ) (hM : 0 ≤ M)
    (hinvM : ∀ m (v : J → ℝ) (b : ℝ), 0 ≤ b → (∀ j, tr m j = false → v j = 0) →
      (∀ n, par n = some m → |∑ j, v j * d j n| ≤ b) → ∀ j, |v j| ≤ M * b)
    (K : ℝ) (hK : 0 ≤ K) :
    ∃ D : (Nd → J → ℝ) → Nd → J → ℝ, Continuous D ∧ ∀ q, D q ∈ Sb tr K ∧
      (∀ n, δ V π e n ≤ cons par d q e (D q) n) ∧
      ∀ θ' ∈ Sb tr K, (∀ n, 0 < cons par d q e θ' n) →
        U V π (cons par d q e θ') ≤ U V π (cons par d q e (D q)) := by
  obtain ⟨ε, hε, hεδ, hεe⟩ := exists_eps V π e he
  have hF := Fobj_cont V ε hε π par d e
  have hSc := Sb_compact (Nd := Nd) (J := J) tr K
  have hex : ∀ q : Nd → J → ℝ, ∃ θ ∈ Sb tr K, ∀ θ' ∈ Sb tr K,
      Fobj V ε π par d e (q, θ') ≤ Fobj V ε π par d e (q, θ) := by
    intro q
    obtain ⟨θ, hθ, hmax⟩ := hSc.exists_isMaxOn ⟨0, zero_mem_Sb hK⟩
      (hF.comp (Continuous.prodMk continuous_const continuous_id)).continuousOn
    exact ⟨θ, hθ, fun θ' h => isMaxOn_iff.mp hmax θ' h⟩
  choose g hgS hgmax using hex
  have hfl : ∀ q θ, (∀ θ' ∈ Sb tr K,
      Fobj V ε π par d e (q, θ') ≤ Fobj V ε π par d e (q, θ)) →
      ∀ n, δ V π e n ≤ cons par d q e θ n :=
    fun q θ hmax n => max_floor V π e hπ he ε hε hεδ hεe par d q tr K hK θ hmax n
  have hFU : ∀ q θ, (∀ n, ε ≤ cons par d q e θ n) →
      Fobj V ε π par d e (q, θ) = U V π (cons par d q e θ) := by
    intro q θ h
    simp only [Fobj, U]
    exact Finset.sum_congr rfl fun n _ => by rw [uh_eq V (h n)]
  have hUF : ∀ q θ, (∀ n, 0 < cons par d q e θ n) →
      U V π (cons par d q e θ) ≤ Fobj V ε π par d e (q, θ) := by
    intro q θ h
    simp only [Fobj, U]
    exact Finset.sum_le_sum fun n _ =>
      mul_le_mul_of_nonneg_left (u_le_uh V hε (h n)) (hπ n).le
  have huniq : ∀ q, ∀ x ∈ Sb tr K, (∀ y ∈ Sb tr K,
      Fobj V ε π par d e (q, y) ≤ Fobj V ε π par d e (q, x)) → x = g q := by
    intro q x hx hxmax
    have fx := hfl q x hxmax
    have fg := hfl q (g q) (hgmax q)
    have hcx : ∀ n, 0 < cons par d q e x n :=
      fun n => lt_of_lt_of_le (δ_pos V π e n) (fx n)
    have hcg : ∀ n, 0 < cons par d q e (g q) n :=
      fun n => lt_of_lt_of_le (δ_pos V π e n) (fg n)
    have hcons : ∀ n, cons par d q e x n = cons par d q e (g q) n := by
      by_contra hne
      push Not at hne
      obtain ⟨mid, hmid⟩ : ∃ mid : Nd → J → ℝ,
          mid = fun n j => (1 / 2) * x n j + (1 / 2) * g q n j := ⟨_, rfl⟩
      have hm : mid ∈ Sb tr K := by
        rw [hmid]; exact Sb_comb (by norm_num) (by norm_num) (by norm_num) hx (hgS q)
      have hcm : cons par d q e mid =
          fun n => (1 / 2) * cons par d q e x n + (1 / 2) * cons par d q e (g q) n := by
        funext n; rw [hmid, cons_comb]; ring
      have hcm0 : ∀ n, 0 < cons par d q e mid n := fun n => by
        rw [hcm]; have := hcx n; have := hcg n; positivity
      have h1 := (hUF q mid hcm0).trans (hxmax mid hm)
      have h2 := hgmax q x hx
      have h2' := hxmax (g q) (hgS q)
      rw [hFU q x fun n => (hεδ n).le.trans (fx n)] at h1 h2 h2'
      rw [hFU q (g q) fun n => (hεδ n).le.trans (fg n)] at h2 h2'
      have h3 := U_mid_lt V π _ _ hπ hcx hcg hne
      rw [hcm] at h1
      linarith
    exact cons_inj par rank hrank R hR d q tr M hM hinvM e x (g q)
      (fun n j h => ((mem_Sb.1 hx) n j).2 h) (fun n j h => ((mem_Sb.1 (hgS q)) n j).2 h) hcons
  refine ⟨g, continuous_iff_continuousAt.2 fun q =>
    argmax_continuousAt (Sb tr K) hSc _ hF g hgS hgmax huniq q,
    fun q => ⟨hgS q, hfl q (g q) (hgmax q), fun θ' hθ' hpos => ?_⟩⟩
  calc U V π (cons par d q e θ') ≤ Fobj V ε π par d e (q, θ') := hUF q θ' hpos
    _ ≤ Fobj V ε π par d e (q, g q) := hgmax q θ' hθ'
    _ = U V π (cons par d q e (g q)) :=
        hFU q (g q) fun n => (hεδ n).le.trans (hfl q (g q) (hgmax q) n)

/-- **Equilibrium of the sequential incomplete-markets economy (any `Util`), with no portfolio
bound.** Every asset in the mask `tr` has a paying child, traded payoffs are non-redundant
(constant `M`), and the price cap `Q ≥ 1` is above the price-free bound. Then there are prices
in `[−1, Q]` and portfolios such that each household's plan is optimal among **all** portfolios
respecting the mask with positive consumption (no bound `K`), every asset market clears at every
node, and aggregate consumption equals aggregate endowment. -/
theorem exists_equilibrium (par : Nd → Option Nd) (rank : Nd → ℕ)
    (hrank : ∀ n m, par n = some m → rank m < rank n) (R : ℕ) (hR : ∀ n, rank n < R)
    (d : J → Nd → ℝ) (hd : ∀ k n, 0 ≤ d k n) (tr : Nd → J → Bool)
    (htr : ∀ n j, tr n j = true → ∃ k, par k = some n ∧ 0 < d j k) (M : ℝ) (hM : 0 ≤ M)
    (hinvM : ∀ m (v : J → ℝ) (b : ℝ), 0 ≤ b → (∀ j, tr m j = false → v j = 0) →
      (∀ n, par n = some m → |∑ j, v j * d j n| ≤ b) → ∀ j, |v j| ≤ M * b)
    (Q : ℝ) (hQ1 : 1 ≤ Q)
    (V : I → Util) (π e : I → Nd → ℝ) (hπ : ∀ i n, 0 < π i n)
    (he : ∀ i n, 0 < e i n)
    (hQ : ∀ i n j, Vb (V i) (π i) (e i) par d n j * ((V i).d (∑ l, e l n))⁻¹ / π i n < Q) :
    ∃ q ∈ box (Nd := Nd) (J := J) (-1) Q, ∃ θ : I → Nd → J → ℝ,
      (∀ i n j, tr n j = false → θ i n j = 0) ∧
      (∀ i n, 0 < cons par d q (e i) (θ i) n) ∧
      (∀ i (θ' : Nd → J → ℝ), (∀ n j, tr n j = false → θ' n j = 0) →
        (∀ n, 0 < cons par d q (e i) θ' n) →
        U (V i) (π i) (cons par d q (e i) θ') ≤ U (V i) (π i) (cons par d q (e i) (θ i))) ∧
      ∀ n, (∀ j, Zθ θ n j = 0) ∧ ∑ i, cons par d q (e i) (θ i) n = ∑ i, e i n := by
  obtain ⟨C, hCdef⟩ : ∃ C : ℝ, C = ∑ n, ∑ l, e l n := ⟨_, rfl⟩
  have hC : 0 ≤ C := by
    rw [hCdef]; exact Finset.sum_nonneg fun n _ => Finset.sum_nonneg fun l _ => (he l n).le
  obtain ⟨B, hBdef⟩ : ∃ B : ℝ, B = Bseq M C Q (Fintype.card J) R := ⟨_, rfl⟩
  have hB : 0 ≤ B := by rw [hBdef]; exact Bseq_nonneg hM hC (by linarith) R
  have hdem := fun i => exists_demand (V i) (π i) (e i) (hπ i) (he i) par rank hrank R hR
    d tr M hM hinvM (B + 1) (by linarith)
  choose D hDc hD using hdem
  have hDpos : ∀ i q n, 0 < cons par d q (e i) (D i q) n := fun i q n =>
    lt_of_lt_of_le (δ_pos (V i) (π i) (e i) n) ((hD i q).2.1 n)
  obtain ⟨q, hqB, hclr⟩ := exists_truncated_clearing par rank hrank d hd Q (by linarith) V π e
    hπ he (B + 1) (by linarith) D (fun i => (hDc i).continuousOn)
    (fun i q _ n j => ((mem_Sb.1 (hD i q).1) n j).1) (fun i q _ n => hDpos i q n) tr
    (fun i q _ n j h => ((mem_Sb.1 (hD i q).1) n j).2 h)
    (fun i q _ θ' hK hmask hpos =>
      (hD i q).2.2 θ' (mem_Sb.2 fun n j => ⟨hK n j, hmask n j⟩) hpos)
    htr hQ
  refine ⟨q, hqB, fun i => D i q, fun i n j h => ((mem_Sb.1 (hD i q).1) n j).2 h,
    fun i n => hDpos i q n, ?_, hclr⟩
  intro i θ' hmask hpos'
  -- the bound from `theta_bound`, which does not involve `K`
  have hqabs : ∀ n j, |q n j| ≤ Q := fun n j => by
    have h := hqB n (Set.mem_univ n) j (Set.mem_univ j)
    exact abs_le.2 ⟨by linarith [h.1], h.2⟩
  have hce : ∀ n, |cons par d q (e i) (D i q) n - e i n| ≤ C := fun n => by
    have hsum := (hclr n).2
    have h1 : cons par d q (e i) (D i q) n ≤ ∑ l, cons par d q (e l) (D l q) n :=
      Finset.single_le_sum (f := fun l => cons par d q (e l) (D l q) n)
        (fun l _ => (hDpos l q n).le) (Finset.mem_univ i)
    have h2 : e i n ≤ ∑ l, e l n :=
      Finset.single_le_sum (f := fun l => e l n) (fun l _ => (he l n).le) (Finset.mem_univ i)
    have h3 : ∑ l, e l n ≤ C := by
      rw [hCdef]
      exact Finset.single_le_sum (f := fun n => ∑ l, e l n)
        (fun n _ => Finset.sum_nonneg fun l _ => (he l n).le) (Finset.mem_univ n)
    have h4 := hDpos i q n
    have h5 := he i n
    rw [abs_sub_le_iff]; constructor <;> linarith
  have hbound : ∀ n j, |D i q n j| ≤ B := by
    rw [hBdef]
    exact theta_bound par rank hrank R d q Q (by linarith) (e i) (D i q) M C hM hC
      (fun n hn _ => absurd (hR n) (by omega)) hqabs hce
      (fun m b hb h => hinvM m (D i q m) b hb
        (fun j hj => ((mem_Sb.1 (hD i q).1) m j).2 hj) h)
  -- move a little toward `θ'`; this stays in the box, so concavity gives global optimality
  obtain ⟨W, hW⟩ : ∃ W : ℝ, W = ∑ n, ∑ j, |θ' n j| := ⟨_, rfl⟩
  have hW0 : 0 ≤ W := by
    rw [hW]; exact Finset.sum_nonneg fun n _ => Finset.sum_nonneg fun j _ => abs_nonneg _
  have hθ'W : ∀ n j, |θ' n j| ≤ W := fun n j => by
    rw [hW]
    exact (Finset.single_le_sum (f := fun k => |θ' n k|) (fun k _ => abs_nonneg _)
      (Finset.mem_univ j)).trans
      (Finset.single_le_sum (f := fun m => ∑ k, |θ' m k|)
        (fun m _ => Finset.sum_nonneg fun k _ => abs_nonneg _) (Finset.mem_univ n))
  obtain ⟨t, ht⟩ : ∃ t : ℝ, t = 1 / (1 + W) := ⟨_, rfl⟩
  have ht0 : 0 < t := by rw [ht]; positivity
  have ht1 : t ≤ 1 := by rw [ht, div_le_one (by linarith)]; linarith
  have htW : t * W ≤ 1 := by
    rw [ht, div_mul_eq_mul_div, one_mul, div_le_one (by linarith)]; linarith
  obtain ⟨θt, hθt⟩ : ∃ θt : Nd → J → ℝ,
      θt = fun n j => (1 - t) * D i q n j + t * θ' n j := ⟨_, rfl⟩
  have hct : cons par d q (e i) θt = fun n =>
      (1 - t) * cons par d q (e i) (D i q) n + t * cons par d q (e i) θ' n := by
    funext n; rw [hθt, cons_comb]; ring
  have hmem : θt ∈ Sb tr (B + 1) := by
    rw [mem_Sb]; intro n j
    refine ⟨?_, fun h => by rw [hθt]; simp [((mem_Sb.1 (hD i q).1) n j).2 h, hmask n j h]⟩
    rw [hθt]
    calc |(1 - t) * D i q n j + t * θ' n j| ≤ (1 - t) * |D i q n j| + t * |θ' n j| := by
          have := abs_add_le ((1 - t) * D i q n j) (t * θ' n j)
          rwa [abs_mul, abs_mul, abs_of_nonneg (by linarith : (0 : ℝ) ≤ 1 - t),
            abs_of_pos ht0] at this
      _ ≤ (1 - t) * B + t * W :=
          add_le_add (mul_le_mul_of_nonneg_left (hbound n j) (by linarith))
            (mul_le_mul_of_nonneg_left (hθ'W n j) ht0.le)
      _ ≤ B + 1 := by nlinarith [mul_nonneg ht0.le hB]
  have hpt : ∀ n, 0 < cons par d q (e i) θt n := fun n => by
    rw [hct]
    have h1 := hDpos i q n
    have h2 := hpos' n
    nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ 1 - t) h1.le, mul_pos ht0 h2]
  have hopt := (hD i q).2.2 θt hmem hpt
  have hcomb := U_comb (V i) (π i) (cons par d q (e i) (D i q)) (cons par d q (e i) θ')
    (hπ i) (hDpos i q) hpos' ht0.le ht1
  rw [hct] at hopt
  by_contra hlt
  push Not at hlt
  have := mul_lt_mul_of_pos_left hlt ht0
  linarith

/-! ## Part C: fewer hypotheses, positive prices, and a concrete instance -/

omit [Fintype Nd] [DecidableEq Nd] in
/-- **Traded assets pay somewhere** follows from non-redundancy: an asset paying nothing at
every child would give `|1| ≤ M · 0`. -/
theorem pay_of_inv (par : Nd → Option Nd) (d : J → Nd → ℝ) (hd : ∀ k n, 0 ≤ d k n)
    (tr : Nd → J → Bool) (M : ℝ)
    (hinvM : ∀ m (v : J → ℝ) (b : ℝ), 0 ≤ b → (∀ j, tr m j = false → v j = 0) →
      (∀ n, par n = some m → |∑ j, v j * d j n| ≤ b) → ∀ j, |v j| ≤ M * b)
    (m : Nd) (j : J) (hj : tr m j = true) : ∃ k, par k = some m ∧ 0 < d j k := by
  by_contra hno
  push Not at hno
  have h := hinvM m (fun k => if k = j then 1 else 0) 0 le_rfl
    (fun k hk => by
      have : k ≠ j := by rintro rfl; rw [hj] at hk; exact absurd hk (by decide)
      simp [this])
    (fun n hn => by
      have h0 : d j n = 0 := le_antisymm (hno n hn) (hd j n)
      simp [h0]) j
  norm_num at h

/-- **Traded prices are positive** for a household that is optimal among masked portfolios. -/
theorem traded_pos (V : Util) (π : Nd → ℝ) (hπ : ∀ n, 0 < π n)
    (par : Nd → Option Nd) (d : J → Nd → ℝ) (hd : ∀ k n, 0 ≤ d k n) (q : Nd → J → ℝ)
    (e : Nd → ℝ) (θ : Nd → J → ℝ) (tr : Nd → J → Bool)
    (hθtr : ∀ n j, tr n j = false → θ n j = 0) (hc : ∀ n, 0 < cons par d q e θ n)
    (hopt : ∀ θ' : Nd → J → ℝ, (∀ n j, tr n j = false → θ' n j = 0) →
      (∀ n, 0 < cons par d q e θ' n) → U V π (cons par d q e θ') ≤ U V π (cons par d q e θ))
    (m : Nd) (j : J) (hj : tr m j = true) (hpay : ∃ k, par k = some m ∧ 0 < d j k) :
    0 < q m j := by
  refine q_pos V π hπ par d hd q e θ m j hc ?_ hpay
  have hpos : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ n,
      0 < cons par d q e θ n + t * (-1 * a par d q m j n) :=
    (line_pos _ (fun n => -1 * a par d q m j n) hc).filter_mono nhdsWithin_le_nhds
  filter_upwards [hpos] with t h2
  apply hopt
  · intro n k hnk
    unfold sell
    split_ifs with h
    · rw [h.1, h.2, hj] at hnk; exact absurd hnk (by decide)
    · rw [sub_zero]; exact hθtr n k hnk
  · intro n
    rw [cons_line, show -t * a par d q m j n = t * (-1 * a par d q m j n) by ring]
    exact h2 n

/-- **Equilibrium, final form (any `Util`).** No portfolio bound, no price cap and no paying-child
hypothesis: on a finite-depth event tree with non-negative payoffs and quantitatively
non-redundant traded payoffs, there are prices, strictly positive on every traded asset, and
portfolios such that each household's plan is optimal among all portfolios respecting the mask
with positive consumption, every asset market clears at every node, and goods clear. -/
theorem equilibrium_exists [Nonempty I] (par : Nd → Option Nd) (rank : Nd → ℕ)
    (hrank : ∀ n m, par n = some m → rank m < rank n) (R : ℕ) (hR : ∀ n, rank n < R)
    (d : J → Nd → ℝ) (hd : ∀ k n, 0 ≤ d k n) (tr : Nd → J → Bool) (M : ℝ) (hM : 0 ≤ M)
    (hinvM : ∀ m (v : J → ℝ) (b : ℝ), 0 ≤ b → (∀ j, tr m j = false → v j = 0) →
      (∀ n, par n = some m → |∑ j, v j * d j n| ≤ b) → ∀ j, |v j| ≤ M * b)
    (V : I → Util) (π e : I → Nd → ℝ) (hπ : ∀ i n, 0 < π i n)
    (he : ∀ i n, 0 < e i n) :
    ∃ q : Nd → J → ℝ, (∀ n j, tr n j = true → 0 < q n j) ∧ ∃ θ : I → Nd → J → ℝ,
      (∀ i n j, tr n j = false → θ i n j = 0) ∧
      (∀ i n, 0 < cons par d q (e i) (θ i) n) ∧
      (∀ i (θ' : Nd → J → ℝ), (∀ n j, tr n j = false → θ' n j = 0) →
        (∀ n, 0 < cons par d q (e i) θ' n) →
        U (V i) (π i) (cons par d q (e i) θ') ≤ U (V i) (π i) (cons par d q (e i) (θ i))) ∧
      ∀ n, (∀ j, Zθ θ n j = 0) ∧ ∑ i, cons par d q (e i) (θ i) n = ∑ i, e i n := by
  obtain ⟨X, hX⟩ : ∃ X : I → Nd → J → ℝ,
      X = fun i n j => Vb (V i) (π i) (e i) par d n j * ((V i).d (∑ l, e l n))⁻¹ / π i n := ⟨_, rfl⟩
  obtain ⟨Q, hQdef⟩ : ∃ Q : ℝ, Q = 1 + ∑ i, ∑ n, ∑ j, |X i n j| := ⟨_, rfl⟩
  have hS0 : 0 ≤ ∑ i, ∑ n, ∑ j, |X i n j| :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
      abs_nonneg _
  have hQ : ∀ i n j, Vb (V i) (π i) (e i) par d n j * ((V i).d (∑ l, e l n))⁻¹ / π i n < Q := by
    intro i n j
    have hx : X i n j = Vb (V i) (π i) (e i) par d n j * ((V i).d (∑ l, e l n))⁻¹ / π i n := by
      rw [hX]
    have h1 : |X i n j| ≤ ∑ i, ∑ n, ∑ j, |X i n j| :=
      calc |X i n j| ≤ ∑ j', |X i n j'| :=
            Finset.single_le_sum (f := fun j' => |X i n j'|) (fun _ _ => abs_nonneg _)
              (Finset.mem_univ j)
        _ ≤ ∑ n', ∑ j', |X i n' j'| :=
            Finset.single_le_sum (f := fun n' => ∑ j', |X i n' j'|)
              (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ n)
        _ ≤ ∑ i', ∑ n', ∑ j', |X i' n' j'| :=
            Finset.single_le_sum (f := fun i' => ∑ n', ∑ j', |X i' n' j'|)
              (fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
                abs_nonneg _) (Finset.mem_univ i)
    have h2 := le_abs_self (X i n j)
    rw [← hx]; linarith
  have hQ1 : 1 ≤ Q := by linarith
  obtain ⟨q, -, θ, hmask, hpos, hopt, hclr⟩ := exists_equilibrium par rank hrank R hR d hd tr
    (pay_of_inv par d hd tr M hinvM) M hM hinvM Q hQ1 V π e hπ he hQ
  obtain ⟨i0⟩ := ‹Nonempty I›
  exact ⟨q, fun m j hj => traded_pos (V i0) (π i0) (hπ i0) par d hd q (e i0) (θ i0) tr
    (hmask i0) (hpos i0) (hopt i0) m j hj (pay_of_inv par d hd tr M hinvM m j hj),
    θ, hmask, hpos, hopt, hclr⟩



end UtilTree

end

#print axioms UtilTree.equilibrium_exists
