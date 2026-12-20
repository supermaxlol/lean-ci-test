import FixedPointTheorems.brouwer
import Mathlib

/-!
# Stage 390: sequential incomplete-markets equilibrium on an event tree (CRRA, γ > 1)

The existence proof for sequential incomplete markets on an event tree needs
a bound on asset prices. Bounding prices through first-order conditions needs a floor under
consumption, and in stage 382 the available floor depended on the price set, which made the
argument circular. This file removes the circularity for curvature `γ > 1`.

## What is proved

* `floor` (**no prices appear**): with `u(c) = −c^{1−γ}/(γ−1)`, `γ > 1`, positive weights `π`
  and positive endowment `e`, every positive consumption plan at least as good as the
  endowment satisfies `c n ≥ δ n = (π n / A)^{1/(γ−1)}`, `A = Σ_k π k e_k^{1−γ}`. The bound
  depends only on `γ`, `π`, `e`: not on asset prices, payoffs, or any portfolio bound.
* `marg_le`: hence marginal utility is bounded, `c n ^ (−γ) ≤ δ n ^ (−γ)`.
* `cons_line`, `line_pos`: on an event tree with node budgets (good as numeraire at every node),
  selling `t` units of asset `j` at node `m` changes consumption by `t · a n`, with
  `a m = q m j` and `a n = −d j n` at the children of `m`; for small `t` consumption stays
  positive.
* `foc_sell`: if selling a little more of asset `j` at `m` does not raise utility, then
  `π m · c m^{−γ} · q m j ≤ Σ_{children n} π n · c n^{−γ} · d j n`.
* **`price_bound`**: for a plan at least as good as the endowment, with `d ≥ 0`, this gives
  `q m j · π m · c m^{−γ} ≤ V m j := Σ_{children n} π n · δ n^{−γ} · d j n`,
  where `V` does not depend on prices or on any portfolio bound. In particular, if `c m ≤ E`
  then `q m j ≤ V m j · E^γ / π m` (`price_bound_E`).

* **`clear_at_cap`** (closes the cap `c m ≤ E`): at a fixed point of the truncated price map
  (each asset price interior with zero excess, or at the cap `Q` with nonnegative excess), if
  `Q > Vb · E^γ / π` with `E n = Σ_i e_i n`, then every asset market clears at every node and
  aggregate consumption equals aggregate endowment. Proof down the tree: once the parent clears,
  the summed node budgets give `Σ_i c_i n ≤ E n`, so each `c_i n ≤ E n`; a household holding a
  positive amount could sell, and the price bound then contradicts `q = Q`. The cap `Q` depends
  on neither prices nor any portfolio bound.

* **`foc_buy`, `q_pos`, `clear_at_box`** (part D): buying back a short position does not help, so
  a price with a positive-paying child is positive; a price stuck at the floor with negative
  excess is therefore impossible, and the full box fixed point clears.
* **`theta_bound`** (part E): with `|q| ≤ Q`, `|c − e| ≤ C` and non-redundant payoffs for the
  holdings, every holding is bounded by `Bseq M C Q |J| R`, which involves no portfolio limit.
* **`clip_fix`, `box_fixed`** (part C): Brouwer on the price box `[lo, hi]^(Nd × J)` for the
  clipped map `q ↦ clip (q + z q)`.
* **`argmax_continuousAt`** (part B, continuity): a unique maximiser of a jointly continuous
  objective on a fixed compact set is continuous in the parameter.
* **`box_sell`, `exists_truncated_clearing`** (B + C + D assembled): moving a holding toward zero
  stays in the box, so box optimality gives the one-sided conditions; with Brouwer and
  `clear_at_box`, truncated demands yield prices at which every market clears at every node.

## Limits (stated honestly)

* Only `γ > 1` (the same `γ` at all nodes for one household; households may differ).
  The argument uses that `u` is bounded above. For `γ ≤ 1` the floor obtained this way depends
  on an upper bound for consumption and the circularity remains.
* **Part B′ (now built; earlier drafts assumed it).** `exists_demand` constructs the truncated
  demand: `u` is continued below a level `ε < δ` by its tangent line (`uh`), the problem is posed on
  the fixed compact masked box `Sb tr K`, a maximiser exists (`IsCompact.exists_isMaxOn`), it lies
  above the floor (`max_floor`), it is unique (strict concavity `U_mid_lt` + `cons_inj`), and so
  it is continuous in prices (`argmax_continuousAt`).
* **`exists_equilibrium` (K removed).** `theta_bound` bounds holdings by `B`, which does not depend on
  `K`; with `K = B + 1` the box is slack, and concavity (`U_comb`) along the segment to any rival
  portfolio turns box optimality into optimality among **all** masked portfolios with positive
  consumption. Result: prices in `[−1, Q]` and portfolios with each plan optimal, every asset
  market clearing at every node, and aggregate consumption equal to aggregate endowment.
* Hypotheses of `exists_equilibrium`: event tree with finite depth (`rank < R`); payoffs `d ≥ 0`;
  a mask `tr` of traded (node, asset) pairs, each with a positive-paying child; quantitative
  non-redundancy of traded payoffs (`hinvM`, constant `M`); positive endowments and weights; and
  the cap `Q ≥ 1` above the price-free bound `Vb · E^γ / π`. The statement only places prices in
  `[−1, Q]`; positivity of traded prices (`q_pos`) is not restated in the final theorem.
* **`equilibrium_exists` (final form).** Drops the price cap `Q` (chosen inside the proof) and the
  paying-child hypothesis (`pay_of_inv`: it follows from `hinvM` and `d ≥ 0`), and adds that every
  traded price is strictly positive (`traded_pos`). `example_two_period` applies it to a concrete
  economy (root + two states, one asset paying 1 and 2, two households, `γ = 2`), so the
  hypotheses are jointly satisfiable.
* Still open: `γ ≤ 1`; heterogeneous `γ` within a household across nodes; non-negative payoffs are
  assumed (`d ≥ 0`); `box_sell` and `exists_truncated_clearing` now carry the mask `tr`.
-/

noncomputable section

open Finset Filter Topology

namespace ConsumptionFloor

/-! ## The floor -/

/-- CRRA utility for `γ > 1`: `u c = −c^{1−γ}/(γ−1)`, negative on `c > 0`. -/
def u (γ c : ℝ) : ℝ := -(c ^ (1 - γ)) / (γ - 1)

variable {Nd J : Type*} [Fintype Nd] [Fintype J]

def U (γ : ℝ) (π c : Nd → ℝ) : ℝ := ∑ n, π n * u γ (c n)

def A (γ : ℝ) (π e : Nd → ℝ) : ℝ := ∑ n, π n * e n ^ (1 - γ)

/-- The floor. -/
def δ (γ : ℝ) (π e : Nd → ℝ) (n : Nd) : ℝ := (π n / A γ π e) ^ (γ - 1)⁻¹

theorem u_nonpos {γ c : ℝ} (hγ : 1 < γ) (hc : 0 ≤ c) : u γ c ≤ 0 := by
  unfold u
  exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Real.rpow_nonneg hc _)) (by linarith)

theorem A_pos {γ : ℝ} {π e : Nd → ℝ} (hπ : ∀ n, 0 < π n) (he : ∀ n, 0 < e n) (n : Nd) :
    0 < A γ π e :=
  lt_of_lt_of_le (mul_pos (hπ n) (Real.rpow_pos_of_pos (he n) _))
    (Finset.single_le_sum (f := fun k => π k * e k ^ (1 - γ))
      (fun k _ => (mul_pos (hπ k) (Real.rpow_pos_of_pos (he k) _)).le) (mem_univ n))

theorem U_e (γ : ℝ) (π e : Nd → ℝ) : U γ π e = -A γ π e / (γ - 1) := by
  unfold U A u
  have h : ∀ n, π n * (-e n ^ (1 - γ) / (γ - 1)) = -(π n * e n ^ (1 - γ)) / (γ - 1) :=
    fun n => by ring
  simp_rw [h, ← Finset.sum_div, Finset.sum_neg_distrib]

/-- **Price-free consumption floor.** -/
theorem floor (γ : ℝ) (hγ : 1 < γ) (π e c : Nd → ℝ) (hπ : ∀ n, 0 < π n) (he : ∀ n, 0 < e n)
    (hc : ∀ n, 0 < c n) (hU : U γ π e ≤ U γ π c) (n : Nd) : δ γ π e n ≤ c n := by
  classical
  have hA := A_pos (γ := γ) hπ he n
  have hγ1 : 0 < γ - 1 := by linarith
  -- one term dominates the sum
  have hone : U γ π c ≤ π n * u γ (c n) := by
    unfold U
    rw [← Finset.add_sum_erase _ _ (mem_univ n)]
    have : ∑ k ∈ univ.erase n, π k * u γ (c k) ≤ 0 :=
      Finset.sum_nonpos fun k _ => mul_nonpos_of_nonneg_of_nonpos (hπ k).le
        (u_nonpos hγ (hc k).le)
    linarith
  rw [U_e γ] at hU
  have h1 : π n * c n ^ (1 - γ) ≤ A γ π e := by
    have h2 : -A γ π e / (γ - 1) ≤ π n * (-(c n ^ (1 - γ)) / (γ - 1)) := le_trans hU hone
    rw [show π n * (-(c n ^ (1 - γ)) / (γ - 1)) = -(π n * c n ^ (1 - γ)) / (γ - 1) by ring,
      div_le_div_iff_of_pos_right hγ1] at h2
    linarith
  have hcg : 0 < c n ^ (γ - 1) := Real.rpow_pos_of_pos (hc n) _
  have h3 : c n ^ (1 - γ) = (c n ^ (γ - 1))⁻¹ := by
    rw [show 1 - γ = -(γ - 1) by ring, Real.rpow_neg (hc n).le]
  rw [h3, ← div_eq_mul_inv, div_le_iff₀ hcg] at h1
  have h4 : π n / A γ π e ≤ c n ^ (γ - 1) := by
    rw [div_le_iff₀ hA]; linarith
  unfold δ
  calc (π n / A γ π e) ^ (γ - 1)⁻¹ ≤ (c n ^ (γ - 1)) ^ (γ - 1)⁻¹ :=
        Real.rpow_le_rpow (div_pos (hπ n) hA).le h4 (inv_nonneg.mpr hγ1.le)
    _ = c n := Real.rpow_rpow_inv (hc n).le hγ1.ne'

theorem δ_pos (γ : ℝ) (π e : Nd → ℝ) (hπ : ∀ n, 0 < π n) (he : ∀ n, 0 < e n) (n : Nd) :
    0 < δ γ π e n :=
  Real.rpow_pos_of_pos (div_pos (hπ n) (A_pos hπ he n)) _

theorem marg_le (γ : ℝ) (hγ : 1 < γ) (π e c : Nd → ℝ) (hπ : ∀ n, 0 < π n)
    (he : ∀ n, 0 < e n) (hc : ∀ n, 0 < c n) (hU : U γ π e ≤ U γ π c) (n : Nd) :
    c n ^ (-γ) ≤ δ γ π e n ^ (-γ) :=
  Real.rpow_le_rpow_of_nonpos (δ_pos γ π e hπ he n) (floor γ hγ π e c hπ he hc hU n)
    (by linarith)

/-! ## The event tree, with the good as numeraire at every node -/

/-- Asset income at `n` from holdings bought at the parent. -/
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

theorem u_deriv (γ : ℝ) (hγ : 1 < γ) {c : ℝ} (hc : 0 < c) :
    HasDerivAt (u γ) (c ^ (-γ)) c := by
  have h := (Real.hasDerivAt_rpow_const (p := 1 - γ) (Or.inl hc.ne')).neg.div_const (γ - 1)
  have hγ1 : γ - 1 ≠ 0 := by linarith
  have hd : -((1 - γ) * c ^ (1 - γ - 1)) / (γ - 1) = c ^ (-γ) := by
    rw [show 1 - γ - 1 = -γ by ring, div_eq_iff hγ1]; ring
  exact h.congr_deriv hd

/-- A function with a derivative at `0` that is not exceeded just to the right of `0` has a
nonpositive derivative there (as in stage 382). -/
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
theorem foc_sell (γ : ℝ) (hγ : 1 < γ) (π : Nd → ℝ) (par : Nd → Option Nd) (d : J → Nd → ℝ)
    (q : Nd → J → ℝ) (e : Nd → ℝ) (θ : Nd → J → ℝ) (m : Nd) (j : J)
    (hc : ∀ n, 0 < cons par d q e θ n)
    (hopt : ∀ᶠ t in 𝓝[>] (0 : ℝ),
      U γ π (cons par d q e (sell θ m j t)) ≤ U γ π (cons par d q e θ)) :
    π m * cons par d q e θ m ^ (-γ) * q m j ≤
      ∑ n, π n * cons par d q e θ n ^ (-γ) * w par d m j n := by
  set c := cons par d q e θ
  set a' := a par d q m j
  have hg : HasDerivAt (fun t => ∑ n, π n * u γ (c n + t * a' n))
      (∑ n, π n * (c n ^ (-γ) * a' n)) 0 := by
    apply HasDerivAt.fun_sum
    intro n _
    have h1 : HasDerivAt (fun t : ℝ => c n + t * a' n) (a' n) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (a' n)).const_add (c n)
    have h2 : HasDerivAt (u γ) (c n ^ (-γ)) (c n + 0 * a' n) := by
      simpa using u_deriv γ hγ (hc n)
    exact (h2.comp 0 h1).const_mul (π n)
  have hle : ∀ᶠ t in 𝓝[>] (0 : ℝ), (fun t => ∑ n, π n * u γ (c n + t * a' n)) t ≤
      (fun t => ∑ n, π n * u γ (c n + t * a' n)) 0 := by
    filter_upwards [hopt] with t ht
    simp only [zero_mul, add_zero]
    have : ∀ n, cons par d q e (sell θ m j t) n = c n + t * a' n :=
      fun n => cons_line par d q e θ m j t n
    unfold U at ht
    simp only [this] at ht
    exact ht
  have hD := deriv_nonpos _ _ hg hle
  have hsplit : ∑ n, π n * (c n ^ (-γ) * a' n) =
      π m * c m ^ (-γ) * q m j - ∑ n, π n * c n ^ (-γ) * w par d m j n := by
    simp only [a', a, mul_sub, Finset.sum_sub_distrib]
    congr 1
    · rw [Finset.sum_eq_single m (fun n _ hn => by simp [hn]) (by simp)]
      simp; ring
    · apply Finset.sum_congr rfl; intro n _; ring
  linarith

/-- **Price bound with no price in the constant.** -/
theorem price_bound (γ : ℝ) (hγ : 1 < γ) (π : Nd → ℝ) (hπ : ∀ n, 0 < π n)
    (par : Nd → Option Nd) (d : J → Nd → ℝ) (hd : ∀ k n, 0 ≤ d k n)
    (q : Nd → J → ℝ) (e : Nd → ℝ) (he : ∀ n, 0 < e n) (θ : Nd → J → ℝ) (m : Nd) (j : J)
    (hc : ∀ n, 0 < cons par d q e θ n)
    (hU : U γ π e ≤ U γ π (cons par d q e θ))
    (hopt : ∀ᶠ t in 𝓝[>] (0 : ℝ),
      U γ π (cons par d q e (sell θ m j t)) ≤ U γ π (cons par d q e θ)) :
    q m j * (π m * cons par d q e θ m ^ (-γ)) ≤
      ∑ n, π n * δ γ π e n ^ (-γ) * w par d m j n := by
  have h1 := foc_sell γ hγ π par d q e θ m j hc hopt
  have hw : ∀ n, 0 ≤ w par d m j n := fun n => by unfold w; split_ifs <;> simp [hd]
  calc q m j * (π m * cons par d q e θ m ^ (-γ))
      = π m * cons par d q e θ m ^ (-γ) * q m j := by ring
    _ ≤ ∑ n, π n * cons par d q e θ n ^ (-γ) * w par d m j n := h1
    _ ≤ ∑ n, π n * δ γ π e n ^ (-γ) * w par d m j n := by
        apply Finset.sum_le_sum
        intro n _
        apply mul_le_mul_of_nonneg_right _ (hw n)
        exact mul_le_mul_of_nonneg_left
          (marg_le γ hγ π e _ hπ he hc hU n) (hπ n).le

/-- The price bound when consumption at `m` is at most `E` (e.g. aggregate endowment). -/
theorem price_bound_E (γ : ℝ) (hγ : 1 < γ) (π : Nd → ℝ) (hπ : ∀ n, 0 < π n)
    (par : Nd → Option Nd) (d : J → Nd → ℝ) (hd : ∀ k n, 0 ≤ d k n)
    (q : Nd → J → ℝ) (e : Nd → ℝ) (he : ∀ n, 0 < e n) (θ : Nd → J → ℝ) (m : Nd) (j : J)
    (hc : ∀ n, 0 < cons par d q e θ n)
    (hU : U γ π e ≤ U γ π (cons par d q e θ))
    (hopt : ∀ᶠ t in 𝓝[>] (0 : ℝ),
      U γ π (cons par d q e (sell θ m j t)) ≤ U γ π (cons par d q e θ))
    (E : ℝ) (hE : cons par d q e θ m ≤ E) :
    q m j ≤ (∑ n, π n * δ γ π e n ^ (-γ) * w par d m j n) * E ^ γ / π m := by
  have h := price_bound γ hγ π hπ par d hd q e he θ m j hc hU hopt
  have hcm := hc m
  have hE0 : 0 < E := lt_of_lt_of_le hcm hE
  have hγ0 : 0 < γ := by linarith
  -- c^(-γ) ≥ E^(-γ)
  have hmarg : E ^ (-γ) ≤ cons par d q e θ m ^ (-γ) :=
    Real.rpow_le_rpow_of_nonpos hcm hE (by linarith)
  have hEγ : E ^ (-γ) * E ^ γ = 1 := by
    rw [← Real.rpow_add hE0, neg_add_cancel, Real.rpow_zero]
  rw [le_div_iff₀ (hπ m)]
  by_cases hq : q m j ≤ 0
  · have hw : ∀ n, 0 ≤ w par d m j n := fun n => by unfold w; split_ifs <;> simp [hd]
    have hV : 0 ≤ ∑ n, π n * δ γ π e n ^ (-γ) * w par d m j n :=
      Finset.sum_nonneg fun n _ => mul_nonneg (mul_nonneg (hπ n).le
        (Real.rpow_nonneg (δ_pos γ π e hπ he n).le _)) (hw n)
    have h1 := mul_nonneg hV (Real.rpow_nonneg hE0.le γ)
    have h2 := mul_nonpos_of_nonpos_of_nonneg hq (hπ m).le
    linarith
  · push Not at hq
    have h2 : q m j * (π m * E ^ (-γ)) ≤ q m j * (π m * cons par d q e θ m ^ (-γ)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hmarg (hπ m).le) hq.le
    have h3 := le_trans h2 h
    have h4 := mul_le_mul_of_nonneg_right h3 (Real.rpow_nonneg hE0.le γ)
    calc q m j * π m = q m j * (π m * E ^ (-γ)) * E ^ γ := by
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
def Vb (γ : ℝ) (π e : Nd → ℝ) (par : Nd → Option Nd) (d : J → Nd → ℝ) (n : Nd) (j : J) : ℝ :=
  ∑ k, π k * δ γ π e k ^ (-γ) * w par d n j k

/-- **Clearing at the cap.** At a fixed point of the truncated price map every asset price is
either interior (excess zero) or at the cap `Q` with nonnegative excess. If `Q` exceeds the
price-free bound `Vb · E^γ / π` with `E n = Σ_i e i n`, every asset market clears at every node
and aggregate consumption equals aggregate endowment. The cap `Q` depends only on preferences,
endowments and payoffs: not on prices and not on any portfolio bound. -/
theorem clear_at_cap (par : Nd → Option Nd) (rank : Nd → ℕ)
    (hrank : ∀ n m, par n = some m → rank m < rank n)
    (d : J → Nd → ℝ) (hd : ∀ k n, 0 ≤ d k n) (q : Nd → J → ℝ) (Q : ℝ) (hQ0 : 0 ≤ Q)
    (γ : I → ℝ) (hγ : ∀ i, 1 < γ i) (π e : I → Nd → ℝ) (hπ : ∀ i n, 0 < π i n)
    (he : ∀ i n, 0 < e i n) (θ : I → Nd → J → ℝ)
    (hc : ∀ i n, 0 < cons par d q (e i) (θ i) n)
    (hU : ∀ i, U (γ i) (π i) (e i) ≤ U (γ i) (π i) (cons par d q (e i) (θ i)))
    (hsell : ∀ i n j, 0 < θ i n j → ∀ᶠ t in 𝓝[>] (0 : ℝ),
      U (γ i) (π i) (cons par d q (e i) (sell (θ i) n j t)) ≤
        U (γ i) (π i) (cons par d q (e i) (θ i)))
    (hfix : ∀ n j, Zθ θ n j = 0 ∨ (q n j = Q ∧ 0 ≤ Zθ θ n j))
    (hQ : ∀ i n j, Vb (γ i) (π i) (e i) par d n j * (∑ l, e l n) ^ γ i / π i n < Q) :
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
          have hb := price_bound_E (γ i) (hγ i) (π i) (hπ i) par d hd q (e i) (he i) (θ i) n j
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
theorem foc_buy (γ : ℝ) (hγ : 1 < γ) (π : Nd → ℝ) (par : Nd → Option Nd) (d : J → Nd → ℝ)
    (q : Nd → J → ℝ) (e : Nd → ℝ) (θ : Nd → J → ℝ) (m : Nd) (j : J)
    (hc : ∀ n, 0 < cons par d q e θ n)
    (hopt : ∀ᶠ t in 𝓝[>] (0 : ℝ),
      U γ π (cons par d q e (sell θ m j (-t))) ≤ U γ π (cons par d q e θ)) :
    ∑ n, π n * cons par d q e θ n ^ (-γ) * w par d m j n ≤
      π m * cons par d q e θ m ^ (-γ) * q m j := by
  set c := cons par d q e θ
  set a' := a par d q m j
  have hg : HasDerivAt (fun t => ∑ n, π n * u γ (c n + (-t) * a' n))
      (∑ n, π n * (c n ^ (-γ) * (-a' n))) 0 := by
    apply HasDerivAt.fun_sum
    intro n _
    have h1 : HasDerivAt (fun t : ℝ => c n + (-t) * a' n) (-a' n) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).neg.mul_const (a' n)).const_add (c n)
    have h2 : HasDerivAt (u γ) (c n ^ (-γ)) (c n + (-0) * a' n) := by
      simpa using u_deriv γ hγ (hc n)
    exact (h2.comp 0 h1).const_mul (π n)
  have hle : ∀ᶠ t in 𝓝[>] (0 : ℝ), (fun t => ∑ n, π n * u γ (c n + (-t) * a' n)) t ≤
      (fun t => ∑ n, π n * u γ (c n + (-t) * a' n)) 0 := by
    filter_upwards [hopt] with t ht
    simp only [neg_zero, zero_mul, add_zero]
    have : ∀ n, cons par d q e (sell θ m j (-t)) n = c n + (-t) * a' n :=
      fun n => cons_line par d q e θ m j (-t) n
    unfold U at ht
    simp only [this] at ht
    exact ht
  have hD := deriv_nonpos _ _ hg hle
  have hneg : ∑ n, π n * (c n ^ (-γ) * (-a' n)) = -∑ n, π n * (c n ^ (-γ) * a' n) := by
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl; intro n _; ring
  have hsplit : ∑ n, π n * (c n ^ (-γ) * a' n) =
      π m * c m ^ (-γ) * q m j - ∑ n, π n * c n ^ (-γ) * w par d m j n := by
    simp only [a', a, mul_sub, Finset.sum_sub_distrib]
    congr 1
    · rw [Finset.sum_eq_single m (fun n _ hn => by simp [hn]) (by simp)]
      simp; ring
    · apply Finset.sum_congr rfl; intro n _; ring
  linarith

/-- **Positive price.** If buying more does not help and asset `j` pays a positive amount at some
child of `m`, its price at `m` is positive. -/
theorem q_pos (γ : ℝ) (hγ : 1 < γ) (π : Nd → ℝ) (hπ : ∀ n, 0 < π n) (par : Nd → Option Nd)
    (d : J → Nd → ℝ) (hd : ∀ k n, 0 ≤ d k n)
    (q : Nd → J → ℝ) (e : Nd → ℝ) (θ : Nd → J → ℝ) (m : Nd) (j : J)
    (hc : ∀ n, 0 < cons par d q e θ n)
    (hopt : ∀ᶠ t in 𝓝[>] (0 : ℝ),
      U γ π (cons par d q e (sell θ m j (-t))) ≤ U γ π (cons par d q e θ))
    (hpay : ∃ n, par n = some m ∧ 0 < d j n) : 0 < q m j := by
  have hb := foc_buy γ hγ π par d q e θ m j hc hopt
  obtain ⟨n0, hp0, hd0⟩ := hpay
  have hS : 0 < ∑ n, π n * cons par d q e θ n ^ (-γ) * w par d m j n := by
    apply Finset.sum_pos'
    · intro n _
      apply mul_nonneg (mul_nonneg (hπ n).le (Real.rpow_nonneg (hc n).le _))
      unfold w; split_ifs <;> simp [hd]
    · refine ⟨n0, mem_univ _, ?_⟩
      apply mul_pos (mul_pos (hπ n0) (Real.rpow_pos_of_pos (hc n0) _))
      unfold w; simpa [hp0] using hd0
  have hk : 0 ≤ π m * cons par d q e θ m ^ (-γ) :=
    mul_nonneg (hπ m).le (Real.rpow_nonneg (hc m).le _)
  exact pos_of_mul_pos_right (by linarith) hk

/-- **Clearing at a fixed point of the clipped price map**, with both boundaries. Each price is
interior with zero excess, at the cap `Q` with excess `≥ 0`, or at a floor `≤ 0` with excess
`≤ 0`. The floor case is excluded by `q_pos`; the cap case by `clear_at_cap`. Assets at nodes
without a paying child (e.g. leaves) are not traded. -/
theorem clear_at_box (par : Nd → Option Nd) (rank : Nd → ℕ)
    (hrank : ∀ n m, par n = some m → rank m < rank n)
    (d : J → Nd → ℝ) (hd : ∀ k n, 0 ≤ d k n) (q : Nd → J → ℝ) (Q : ℝ) (hQ0 : 0 ≤ Q)
    (γ : I → ℝ) (hγ : ∀ i, 1 < γ i) (π e : I → Nd → ℝ) (hπ : ∀ i n, 0 < π i n)
    (he : ∀ i n, 0 < e i n) (θ : I → Nd → J → ℝ)
    (hc : ∀ i n, 0 < cons par d q (e i) (θ i) n)
    (hU : ∀ i, U (γ i) (π i) (e i) ≤ U (γ i) (π i) (cons par d q (e i) (θ i)))
    (hsell : ∀ i n j, 0 < θ i n j → ∀ᶠ t in 𝓝[>] (0 : ℝ),
      U (γ i) (π i) (cons par d q (e i) (sell (θ i) n j t)) ≤
        U (γ i) (π i) (cons par d q (e i) (θ i)))
    (hbuy : ∀ i n j, θ i n j < 0 → ∀ᶠ t in 𝓝[>] (0 : ℝ),
      U (γ i) (π i) (cons par d q (e i) (sell (θ i) n j (-t))) ≤
        U (γ i) (π i) (cons par d q (e i) (θ i)))
    (hpay : ∀ n j, (∃ k, par k = some n ∧ 0 < d j k) ∨ ∀ i, θ i n j = 0)
    (hfix : ∀ n j, Zθ θ n j = 0 ∨ (q n j = Q ∧ 0 ≤ Zθ θ n j) ∨ (q n j ≤ 0 ∧ Zθ θ n j ≤ 0))
    (hQ : ∀ i n j, Vb (γ i) (π i) (e i) par d n j * (∑ l, e l n) ^ γ i / π i n < Q) :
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
        have := q_pos (γ i) (hγ i) (π i) (hπ i) par d hd q (e i) (θ i) n j (hc i)
          (hbuy i n j hi) ⟨k, hk, hdk⟩
        linarith
      · unfold Zθ; simp [hz]
  exact clear_at_cap par rank hrank d hd q Q hQ0 γ hγ π e hπ he θ hc hU hsell hfix2 hQ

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
theorem box_sell (γ : ℝ) (π : Nd → ℝ) (par : Nd → Option Nd) (d : J → Nd → ℝ)
    (q : Nd → J → ℝ) (e : Nd → ℝ) (K : ℝ) (θ : Nd → J → ℝ) [DecidableEq Nd] [DecidableEq J]
    (hK : ∀ n j, |θ n j| ≤ K) (tr : Nd → J → Bool) (htr : ∀ n j, tr n j = false → θ n j = 0)
    (hc : ∀ n, 0 < cons par d q e θ n)
    (hopt : ∀ θ' : Nd → J → ℝ, (∀ n j, |θ' n j| ≤ K) → (∀ n j, tr n j = false → θ' n j = 0) →
      (∀ n, 0 < cons par d q e θ' n) →
      U γ π (cons par d q e θ') ≤ U γ π (cons par d q e θ))
    (m : Nd) (j : J) (s : ℝ) (hs1 : s = 1 ∨ s = -1) (hs : 0 < s * θ m j) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ),
      U γ π (cons par d q e (sell θ m j (s * t))) ≤ U γ π (cons par d q e θ) := by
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
    (γ : I → ℝ) (hγ : ∀ i, 1 < γ i) (π e : I → Nd → ℝ) (hπ : ∀ i n, 0 < π i n)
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
      U (γ i) (π i) (cons par d q (e i) θ') ≤ U (γ i) (π i) (cons par d q (e i) (D i q)))
    (hpay : ∀ n j, tr n j = true → ∃ k, par k = some n ∧ 0 < d j k)
    (hQ : ∀ i n j, Vb (γ i) (π i) (e i) par d n j * (∑ l, e l n) ^ γ i / π i n < Q) :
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
  apply clear_at_box par rank hrank d hd q Q hQ0 γ hγ π e hπ he (fun i => D i q)
    (fun i => hDpos i q hqB)
  · intro i
    have h := hDopt i q hqB 0 (fun n j => by simp [hK0]) (fun _ _ _ => rfl)
      (fun n => by rw [cons_zero]; exact he i n)
    rw [hc0] at h
    exact h
  · intro i n j hi
    have h := box_sell (γ i) (π i) par d q (e i) K (D i q) (hDK i q hqB) tr (hDtr i q hqB) (hDpos i q hqB)
      (hDopt i q hqB) n j 1 (Or.inl rfl) (by rw [one_mul]; exact hi)
    simp only [one_mul] at h
    exact h
  · intro i n j hi
    have h := box_sell (γ i) (π i) par d q (e i) K (D i q) (hDK i q hqB) tr (hDtr i q hqB) (hDpos i q hqB)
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
theorem u_tan_lt (γ : ℝ) (hγ : 1 < γ) {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (hxy : x ≠ y) :
    u γ y - u γ x < x ^ (-γ) * (y - x) := by
  have hu : ∀ c, 0 < c → HasDerivAt (u γ) (c ^ (-γ)) c := fun c hc => u_deriv γ hγ hc
  rcases lt_or_gt_of_ne hxy with h | h
  · obtain ⟨c, hc, hcs⟩ := exists_hasDerivAt_eq_slope (u γ) (fun z => z ^ (-γ)) h
      (fun z hz => (hu z (by linarith [hz.1])).continuousAt.continuousWithinAt)
      (fun z hz => hu z (by linarith [hz.1]))
    have h1 : c ^ (-γ) < x ^ (-γ) := Real.rpow_lt_rpow_of_neg hx hc.1 (by linarith)
    rw [eq_div_iff (by linarith)] at hcs
    have := mul_lt_mul_of_pos_right h1 (sub_pos.2 h)
    linarith
  · obtain ⟨c, hc, hcs⟩ := exists_hasDerivAt_eq_slope (u γ) (fun z => z ^ (-γ)) h
      (fun z hz => (hu z (by linarith [hz.1])).continuousAt.continuousWithinAt)
      (fun z hz => hu z (by linarith [hz.1]))
    have h1 : x ^ (-γ) < c ^ (-γ) :=
      Real.rpow_lt_rpow_of_neg (by linarith [hc.1]) hc.2 (by linarith)
    rw [eq_div_iff (by linarith)] at hcs
    have := mul_lt_mul_of_pos_right h1 (sub_pos.2 h)
    linarith

theorem u_tan (γ : ℝ) (hγ : 1 < γ) {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    u γ y - u γ x ≤ x ^ (-γ) * (y - x) := by
  rcases eq_or_ne x y with h | h
  · subst h; simp
  · exact (u_tan_lt γ hγ hx hy h).le

theorem u_comb (γ : ℝ) (hγ : 1 < γ) {x y t : ℝ} (hx : 0 < x) (hy : 0 < y) (ht0 : 0 ≤ t)
    (ht1 : t ≤ 1) : (1 - t) * u γ x + t * u γ y ≤ u γ ((1 - t) * x + t * y) := by
  have hz : 0 < (1 - t) * x + t * y := by
    have hm : 0 < min x y := lt_min hx hy
    nlinarith [mul_le_mul_of_nonneg_left (min_le_left x y) (sub_nonneg.2 ht1),
      mul_le_mul_of_nonneg_left (min_le_right x y) ht0]
  have h1 := mul_le_mul_of_nonneg_left (u_tan γ hγ hz hx) (sub_nonneg.2 ht1)
  have h2 := mul_le_mul_of_nonneg_left (u_tan γ hγ hz hy) ht0
  have h3 : (1 - t) * (((1 - t) * x + t * y) ^ (-γ) * (x - ((1 - t) * x + t * y))) +
      t * (((1 - t) * x + t * y) ^ (-γ) * (y - ((1 - t) * x + t * y))) = 0 := by ring
  linarith

theorem u_mid_lt (γ : ℝ) (hγ : 1 < γ) {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (hxy : x ≠ y) :
    (1 / 2) * u γ x + (1 / 2) * u γ y < u γ ((1 / 2) * x + (1 / 2) * y) := by
  have hz : 0 < (1 / 2) * x + (1 / 2) * y := by linarith
  have hzx : (1 / 2) * x + (1 / 2) * y ≠ x := by
    intro h; apply hxy; linarith
  have h1 := u_tan_lt γ hγ hz hx hzx
  have h2 := u_tan γ hγ hz hy
  have h3 : ((1 / 2) * x + (1 / 2) * y) ^ (-γ) * (x - ((1 / 2) * x + (1 / 2) * y)) +
      ((1 / 2) * x + (1 / 2) * y) ^ (-γ) * (y - ((1 / 2) * x + (1 / 2) * y)) = 0 := by ring
  linarith

omit [DecidableEq Nd] in
theorem U_comb (γ : ℝ) (hγ : 1 < γ) (π c c' : Nd → ℝ) (hπ : ∀ n, 0 < π n)
    (hc : ∀ n, 0 < c n) (hc' : ∀ n, 0 < c' n) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    (1 - t) * U γ π c + t * U γ π c' ≤ U γ π (fun n => (1 - t) * c n + t * c' n) := by
  unfold U
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro n _
  have h := mul_le_mul_of_nonneg_left (u_comb γ hγ (hc n) (hc' n) ht0 ht1) (hπ n).le
  linarith

omit [DecidableEq Nd] in
theorem U_mid_lt (γ : ℝ) (hγ : 1 < γ) (π c c' : Nd → ℝ) (hπ : ∀ n, 0 < π n)
    (hc : ∀ n, 0 < c n) (hc' : ∀ n, 0 < c' n) (hne : ∃ n, c n ≠ c' n) :
    (1 / 2) * U γ π c + (1 / 2) * U γ π c' <
      U γ π (fun n => (1 / 2) * c n + (1 / 2) * c' n) := by
  unfold U
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  obtain ⟨n0, hn0⟩ := hne
  apply Finset.sum_lt_sum
  · intro n _
    show _ ≤ π n * u γ ((1 / 2) * c n + (1 / 2) * c' n)
    rcases eq_or_ne (c n) (c' n) with h | h
    · rw [h, show (1 / 2) * c' n + (1 / 2) * c' n = c' n by ring]; linarith
    · have := mul_lt_mul_of_pos_left (u_mid_lt γ hγ (hc n) (hc' n) h) (hπ n); linarith
  · refine ⟨n0, Finset.mem_univ _, ?_⟩
    show _ < π n0 * u γ ((1 / 2) * c n0 + (1 / 2) * c' n0)
    have := mul_lt_mul_of_pos_left (u_mid_lt γ hγ (hc n0) (hc' n0) hn0) (hπ n0)
    linarith

/-- `u` continued below `ε` by its tangent line at `ε`: continuous on all of `ℝ`. -/
def uh (γ ε c : ℝ) : ℝ := u γ (max c ε) + ε ^ (-γ) * min (c - ε) 0

theorem uh_eq {γ ε c : ℝ} (h : ε ≤ c) : uh γ ε c = u γ c := by
  unfold uh
  rw [max_eq_left h, min_eq_right (by linarith : (0 : ℝ) ≤ c - ε)]
  ring

theorem uh_le (γ : ℝ) {ε : ℝ} (hε : 0 < ε) (c : ℝ) : uh γ ε c ≤ u γ (max c ε) := by
  unfold uh
  have h0 : 0 ≤ ε ^ (-γ) := (Real.rpow_pos_of_pos hε _).le
  have := mul_nonpos_of_nonneg_of_nonpos h0 (min_le_right (c - ε) 0)
  linarith

theorem u_le_uh (γ : ℝ) (hγ : 1 < γ) {ε c : ℝ} (hε : 0 < ε) (hc : 0 < c) :
    u γ c ≤ uh γ ε c := by
  rcases le_total ε c with h | h
  · rw [uh_eq h]
  · unfold uh
    rw [max_eq_right h, min_eq_left (by linarith : c - ε ≤ 0)]
    have := u_tan γ hγ hε hc
    linarith

theorem uh_cont (γ : ℝ) {ε : ℝ} (hε : 0 < ε) : Continuous (uh γ ε) := by
  unfold uh u
  have h1 : Continuous fun c : ℝ => (max c ε) ^ (1 - γ) :=
    (continuous_id.max continuous_const).rpow_const fun c =>
      Or.inl (ne_of_gt (lt_of_lt_of_le hε (le_max_right c ε)))
  exact (h1.neg.div_const _).add
    (continuous_const.mul ((continuous_id.sub continuous_const).min continuous_const))

omit [DecidableEq Nd] in
/-- A level `ε` strictly below every floor and below the endowment. -/
theorem exists_eps (γ : ℝ) (π e : Nd → ℝ) (hπ : ∀ n, 0 < π n) (he : ∀ n, 0 < e n) :
    ∃ ε, 0 < ε ∧ (∀ n, ε < δ γ π e n) ∧ ∀ n, ε ≤ e n := by
  obtain ⟨s, hs⟩ : ∃ s : ℝ, s = 1 + ∑ n, (1 / δ γ π e n + 1 / e n) := ⟨_, rfl⟩
  have hterm : ∀ n, 0 ≤ 1 / δ γ π e n + 1 / e n := fun n =>
    add_nonneg (one_div_pos.2 (δ_pos γ π e hπ he n)).le (one_div_pos.2 (he n)).le
  have hle : ∀ n, 1 / δ γ π e n + 1 / e n < s := fun n => by
    have := Finset.single_le_sum (f := fun n => 1 / δ γ π e n + 1 / e n)
      (fun k _ => hterm k) (Finset.mem_univ n)
    linarith
  have hs0 : 0 < s := by
    have := Finset.sum_nonneg fun k (_ : k ∈ Finset.univ) => hterm k
    linarith
  refine ⟨1 / s, one_div_pos.2 hs0, fun n => ?_, fun n => ?_⟩
  · have h1 : 1 / δ γ π e n < s := by
      have := (one_div_pos.2 (he n)).le; linarith [hle n]
    have := one_div_lt_one_div_of_lt (one_div_pos.2 (δ_pos γ π e hπ he n)) h1
    rwa [one_div_one_div] at this
  · have h1 : 1 / e n < s := by
      have := (one_div_pos.2 (δ_pos γ π e hπ he n)).le; linarith [hle n]
    have := one_div_lt_one_div_of_lt (one_div_pos.2 (he n)) h1
    rw [one_div_one_div] at this
    exact this.le

/-- Portfolios with `|θ| ≤ K` that hold nothing outside the mask `tr`. -/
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
def Fobj (γ ε : ℝ) (π : Nd → ℝ) (par : Nd → Option Nd) (d : J → Nd → ℝ) (e : Nd → ℝ)
    (p : (Nd → J → ℝ) × (Nd → J → ℝ)) : ℝ :=
  ∑ n, π n * uh γ ε (cons par d p.1 e p.2 n)

omit [DecidableEq Nd] [DecidableEq J] in
theorem Fobj_cont (γ ε : ℝ) (hε : 0 < ε) (π : Nd → ℝ) (par : Nd → Option Nd)
    (d : J → Nd → ℝ) (e : Nd → ℝ) : Continuous (Fobj γ ε π par d e) := by
  unfold Fobj
  exact continuous_finsetSum _ fun n _ =>
    continuous_const.mul ((uh_cont γ hε).comp (cons_cont par d e n))

omit [DecidableEq Nd] [DecidableEq J] in
/-- A maximiser of the extended objective over the masked box lies above the floor. -/
theorem max_floor (γ : ℝ) (hγ : 1 < γ) (π e : Nd → ℝ) (hπ : ∀ n, 0 < π n)
    (he : ∀ n, 0 < e n) (ε : ℝ) (hε : 0 < ε) (hεδ : ∀ n, ε < δ γ π e n)
    (hεe : ∀ n, ε ≤ e n) (par : Nd → Option Nd) (d : J → Nd → ℝ) (q : Nd → J → ℝ)
    (tr : Nd → J → Bool) (K : ℝ) (hK : 0 ≤ K) (θ : Nd → J → ℝ)
    (hmax : ∀ θ' ∈ Sb tr K, Fobj γ ε π par d e (q, θ') ≤ Fobj γ ε π par d e (q, θ))
    (n : Nd) : δ γ π e n ≤ cons par d q e θ n := by
  have h1 := hmax 0 (zero_mem_Sb hK)
  have h2 : Fobj γ ε π par d e (q, 0) = U γ π e := by
    simp only [Fobj, U]
    exact Finset.sum_congr rfl fun n _ => by rw [cons_zero, uh_eq (hεe n)]
  have h3 : Fobj γ ε π par d e (q, θ) ≤ U γ π (fun n => max (cons par d q e θ n) ε) := by
    simp only [Fobj, U]
    exact Finset.sum_le_sum fun n _ => mul_le_mul_of_nonneg_left (uh_le γ hε _) (hπ n).le
  have h4 : δ γ π e n ≤ max (cons par d q e θ n) ε :=
    floor γ hγ π e (fun n => max (cons par d q e θ n) ε) hπ he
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
/-- **The truncated demand exists and is continuous.** For one household (`γ > 1`), with the
mask `tr` and non-redundant traded payoffs, there is a demand `D`, continuous in prices, in the
masked box `|θ| ≤ K`, with consumption above the price-free floor, and optimal for the true
utility among masked box portfolios with positive consumption. -/
theorem exists_demand (γ : ℝ) (hγ : 1 < γ) (π e : Nd → ℝ) (hπ : ∀ n, 0 < π n)
    (he : ∀ n, 0 < e n) (par : Nd → Option Nd) (rank : Nd → ℕ)
    (hrank : ∀ n m, par n = some m → rank m < rank n) (R : ℕ) (hR : ∀ n, rank n < R)
    (d : J → Nd → ℝ) (tr : Nd → J → Bool) (M : ℝ) (hM : 0 ≤ M)
    (hinvM : ∀ m (v : J → ℝ) (b : ℝ), 0 ≤ b → (∀ j, tr m j = false → v j = 0) →
      (∀ n, par n = some m → |∑ j, v j * d j n| ≤ b) → ∀ j, |v j| ≤ M * b)
    (K : ℝ) (hK : 0 ≤ K) :
    ∃ D : (Nd → J → ℝ) → Nd → J → ℝ, Continuous D ∧ ∀ q, D q ∈ Sb tr K ∧
      (∀ n, δ γ π e n ≤ cons par d q e (D q) n) ∧
      ∀ θ' ∈ Sb tr K, (∀ n, 0 < cons par d q e θ' n) →
        U γ π (cons par d q e θ') ≤ U γ π (cons par d q e (D q)) := by
  obtain ⟨ε, hε, hεδ, hεe⟩ := exists_eps γ π e hπ he
  have hF := Fobj_cont γ ε hε π par d e
  have hSc := Sb_compact (Nd := Nd) (J := J) tr K
  have hex : ∀ q : Nd → J → ℝ, ∃ θ ∈ Sb tr K, ∀ θ' ∈ Sb tr K,
      Fobj γ ε π par d e (q, θ') ≤ Fobj γ ε π par d e (q, θ) := by
    intro q
    obtain ⟨θ, hθ, hmax⟩ := hSc.exists_isMaxOn ⟨0, zero_mem_Sb hK⟩
      (hF.comp (Continuous.prodMk continuous_const continuous_id)).continuousOn
    exact ⟨θ, hθ, fun θ' h => isMaxOn_iff.mp hmax θ' h⟩
  choose g hgS hgmax using hex
  have hfl : ∀ q θ, (∀ θ' ∈ Sb tr K,
      Fobj γ ε π par d e (q, θ') ≤ Fobj γ ε π par d e (q, θ)) →
      ∀ n, δ γ π e n ≤ cons par d q e θ n :=
    fun q θ hmax n => max_floor γ hγ π e hπ he ε hε hεδ hεe par d q tr K hK θ hmax n
  have hFU : ∀ q θ, (∀ n, ε ≤ cons par d q e θ n) →
      Fobj γ ε π par d e (q, θ) = U γ π (cons par d q e θ) := by
    intro q θ h
    simp only [Fobj, U]
    exact Finset.sum_congr rfl fun n _ => by rw [uh_eq (h n)]
  have hUF : ∀ q θ, (∀ n, 0 < cons par d q e θ n) →
      U γ π (cons par d q e θ) ≤ Fobj γ ε π par d e (q, θ) := by
    intro q θ h
    simp only [Fobj, U]
    exact Finset.sum_le_sum fun n _ =>
      mul_le_mul_of_nonneg_left (u_le_uh γ hγ hε (h n)) (hπ n).le
  have huniq : ∀ q, ∀ x ∈ Sb tr K, (∀ y ∈ Sb tr K,
      Fobj γ ε π par d e (q, y) ≤ Fobj γ ε π par d e (q, x)) → x = g q := by
    intro q x hx hxmax
    have fx := hfl q x hxmax
    have fg := hfl q (g q) (hgmax q)
    have hcx : ∀ n, 0 < cons par d q e x n :=
      fun n => lt_of_lt_of_le (δ_pos γ π e hπ he n) (fx n)
    have hcg : ∀ n, 0 < cons par d q e (g q) n :=
      fun n => lt_of_lt_of_le (δ_pos γ π e hπ he n) (fg n)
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
      have h3 := U_mid_lt γ hγ π _ _ hπ hcx hcg hne
      rw [hcm] at h1
      linarith
    exact cons_inj par rank hrank R hR d q tr M hM hinvM e x (g q)
      (fun n j h => ((mem_Sb.1 hx) n j).2 h) (fun n j h => ((mem_Sb.1 (hgS q)) n j).2 h) hcons
  refine ⟨g, continuous_iff_continuousAt.2 fun q =>
    argmax_continuousAt (Sb tr K) hSc _ hF g hgS hgmax huniq q,
    fun q => ⟨hgS q, hfl q (g q) (hgmax q), fun θ' hθ' hpos => ?_⟩⟩
  calc U γ π (cons par d q e θ') ≤ Fobj γ ε π par d e (q, θ') := hUF q θ' hpos
    _ ≤ Fobj γ ε π par d e (q, g q) := hgmax q θ' hθ'
    _ = U γ π (cons par d q e (g q)) :=
        hFU q (g q) fun n => (hεδ n).le.trans (hfl q (g q) (hgmax q) n)

/-- **Equilibrium of the sequential incomplete-markets economy (`γ > 1`), with no portfolio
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
    (γ : I → ℝ) (hγ : ∀ i, 1 < γ i) (π e : I → Nd → ℝ) (hπ : ∀ i n, 0 < π i n)
    (he : ∀ i n, 0 < e i n)
    (hQ : ∀ i n j, Vb (γ i) (π i) (e i) par d n j * (∑ l, e l n) ^ γ i / π i n < Q) :
    ∃ q ∈ box (Nd := Nd) (J := J) (-1) Q, ∃ θ : I → Nd → J → ℝ,
      (∀ i n j, tr n j = false → θ i n j = 0) ∧
      (∀ i n, 0 < cons par d q (e i) (θ i) n) ∧
      (∀ i (θ' : Nd → J → ℝ), (∀ n j, tr n j = false → θ' n j = 0) →
        (∀ n, 0 < cons par d q (e i) θ' n) →
        U (γ i) (π i) (cons par d q (e i) θ') ≤ U (γ i) (π i) (cons par d q (e i) (θ i))) ∧
      ∀ n, (∀ j, Zθ θ n j = 0) ∧ ∑ i, cons par d q (e i) (θ i) n = ∑ i, e i n := by
  obtain ⟨C, hCdef⟩ : ∃ C : ℝ, C = ∑ n, ∑ l, e l n := ⟨_, rfl⟩
  have hC : 0 ≤ C := by
    rw [hCdef]; exact Finset.sum_nonneg fun n _ => Finset.sum_nonneg fun l _ => (he l n).le
  obtain ⟨B, hBdef⟩ : ∃ B : ℝ, B = Bseq M C Q (Fintype.card J) R := ⟨_, rfl⟩
  have hB : 0 ≤ B := by rw [hBdef]; exact Bseq_nonneg hM hC (by linarith) R
  have hdem := fun i => exists_demand (γ i) (hγ i) (π i) (e i) (hπ i) (he i) par rank hrank R hR
    d tr M hM hinvM (B + 1) (by linarith)
  choose D hDc hD using hdem
  have hDpos : ∀ i q n, 0 < cons par d q (e i) (D i q) n := fun i q n =>
    lt_of_lt_of_le (δ_pos (γ i) (π i) (e i) (hπ i) (he i) n) ((hD i q).2.1 n)
  obtain ⟨q, hqB, hclr⟩ := exists_truncated_clearing par rank hrank d hd Q (by linarith) γ hγ π e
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
  have hcomb := U_comb (γ i) (hγ i) (π i) (cons par d q (e i) (D i q)) (cons par d q (e i) θ')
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
theorem traded_pos (γ : ℝ) (hγ : 1 < γ) (π : Nd → ℝ) (hπ : ∀ n, 0 < π n)
    (par : Nd → Option Nd) (d : J → Nd → ℝ) (hd : ∀ k n, 0 ≤ d k n) (q : Nd → J → ℝ)
    (e : Nd → ℝ) (θ : Nd → J → ℝ) (tr : Nd → J → Bool)
    (hθtr : ∀ n j, tr n j = false → θ n j = 0) (hc : ∀ n, 0 < cons par d q e θ n)
    (hopt : ∀ θ' : Nd → J → ℝ, (∀ n j, tr n j = false → θ' n j = 0) →
      (∀ n, 0 < cons par d q e θ' n) → U γ π (cons par d q e θ') ≤ U γ π (cons par d q e θ))
    (m : Nd) (j : J) (hj : tr m j = true) (hpay : ∃ k, par k = some m ∧ 0 < d j k) :
    0 < q m j := by
  refine q_pos γ hγ π hπ par d hd q e θ m j hc ?_ hpay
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

/-- **Equilibrium, final form (`γ > 1`).** No portfolio bound, no price cap and no paying-child
hypothesis: on a finite-depth event tree with non-negative payoffs and quantitatively
non-redundant traded payoffs, there are prices, strictly positive on every traded asset, and
portfolios such that each household's plan is optimal among all portfolios respecting the mask
with positive consumption, every asset market clears at every node, and goods clear. -/
theorem equilibrium_exists [Nonempty I] (par : Nd → Option Nd) (rank : Nd → ℕ)
    (hrank : ∀ n m, par n = some m → rank m < rank n) (R : ℕ) (hR : ∀ n, rank n < R)
    (d : J → Nd → ℝ) (hd : ∀ k n, 0 ≤ d k n) (tr : Nd → J → Bool) (M : ℝ) (hM : 0 ≤ M)
    (hinvM : ∀ m (v : J → ℝ) (b : ℝ), 0 ≤ b → (∀ j, tr m j = false → v j = 0) →
      (∀ n, par n = some m → |∑ j, v j * d j n| ≤ b) → ∀ j, |v j| ≤ M * b)
    (γ : I → ℝ) (hγ : ∀ i, 1 < γ i) (π e : I → Nd → ℝ) (hπ : ∀ i n, 0 < π i n)
    (he : ∀ i n, 0 < e i n) :
    ∃ q : Nd → J → ℝ, (∀ n j, tr n j = true → 0 < q n j) ∧ ∃ θ : I → Nd → J → ℝ,
      (∀ i n j, tr n j = false → θ i n j = 0) ∧
      (∀ i n, 0 < cons par d q (e i) (θ i) n) ∧
      (∀ i (θ' : Nd → J → ℝ), (∀ n j, tr n j = false → θ' n j = 0) →
        (∀ n, 0 < cons par d q (e i) θ' n) →
        U (γ i) (π i) (cons par d q (e i) θ') ≤ U (γ i) (π i) (cons par d q (e i) (θ i))) ∧
      ∀ n, (∀ j, Zθ θ n j = 0) ∧ ∑ i, cons par d q (e i) (θ i) n = ∑ i, e i n := by
  obtain ⟨X, hX⟩ : ∃ X : I → Nd → J → ℝ,
      X = fun i n j => Vb (γ i) (π i) (e i) par d n j * (∑ l, e l n) ^ γ i / π i n := ⟨_, rfl⟩
  obtain ⟨Q, hQdef⟩ : ∃ Q : ℝ, Q = 1 + ∑ i, ∑ n, ∑ j, |X i n j| := ⟨_, rfl⟩
  have hS0 : 0 ≤ ∑ i, ∑ n, ∑ j, |X i n j| :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
      abs_nonneg _
  have hQ : ∀ i n j, Vb (γ i) (π i) (e i) par d n j * (∑ l, e l n) ^ γ i / π i n < Q := by
    intro i n j
    have hx : X i n j = Vb (γ i) (π i) (e i) par d n j * (∑ l, e l n) ^ γ i / π i n := by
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
    (pay_of_inv par d hd tr M hinvM) M hM hinvM Q hQ1 γ hγ π e hπ he hQ
  obtain ⟨i0⟩ := ‹Nonempty I›
  exact ⟨q, fun m j hj => traded_pos (γ i0) (hγ i0) (π i0) (hπ i0) par d hd q (e i0) (θ i0) tr
    (hmask i0) (hpos i0) (hopt i0) m j hj (pay_of_inv par d hd tr M hinvM m j hj),
    θ, hmask, hpos, hopt, hclr⟩

/-! ### A concrete instance: the hypotheses are jointly satisfiable

Root `0` with two children `1, 2`; one asset traded only at the root, paying `1` in state `1`
and `2` in state `2`; two households with `γ = 2`, equal weights and unit endowments. -/

def exPar : Fin 3 → Option (Fin 3) := ![none, some 0, some 0]
def exRank : Fin 3 → ℕ := ![0, 1, 1]
def exD : Fin 1 → Fin 3 → ℝ := fun _ => ![0, 1, 2]
def exTr : Fin 3 → Fin 1 → Bool := fun n _ => decide (n = 0)

theorem ex_hrank : ∀ n m, exPar n = some m → exRank m < exRank n := by
  intro n m h
  fin_cases n <;> fin_cases m <;> simp_all [exPar, exRank]

theorem ex_hR : ∀ n, exRank n < 2 := by
  intro n; fin_cases n <;> simp [exRank]

theorem ex_hd : ∀ k n, 0 ≤ exD k n := by
  intro k n; fin_cases n <;> norm_num [exD]

theorem ex_hinv : ∀ m (v : Fin 1 → ℝ) (b : ℝ), 0 ≤ b → (∀ j, exTr m j = false → v j = 0) →
    (∀ n, exPar n = some m → |∑ j, v j * exD j n| ≤ b) → ∀ j, |v j| ≤ 1 * b := by
  intro m v b hb hv hch j
  obtain rfl : j = 0 := Subsingleton.elim _ _
  fin_cases m
  · have h := hch 1 (by simp [exPar])
    simpa [exD] using h
  · have h0 := hv 0 (by simp [exTr])
    simp [h0, hb]
  · have h0 := hv 0 (by simp [exTr])
    simp [h0, hb]

/-- **Non-vacuity.** The final theorem applies to this economy: there is an equilibrium with a
strictly positive asset price, cleared asset markets and optimal plans. -/
theorem example_two_period :
    ∃ (q : Fin 3 → Fin 1 → ℝ) (θ : Fin 2 → Fin 3 → Fin 1 → ℝ), 0 < q 0 0 ∧
      (∀ n j, Zθ θ n j = 0) ∧
      ∀ i (θ' : Fin 3 → Fin 1 → ℝ), (∀ n j, exTr n j = false → θ' n j = 0) →
        (∀ n, 0 < cons exPar exD q (fun _ => 1) θ' n) →
        U 2 (fun _ => 1) (cons exPar exD q (fun _ => 1) θ') ≤
          U 2 (fun _ => 1) (cons exPar exD q (fun _ => 1) (θ i)) := by
  obtain ⟨q, hq, θ, -, -, hopt, hclr⟩ := equilibrium_exists (I := Fin 2) exPar exRank ex_hrank 2
    ex_hR exD ex_hd exTr 1 zero_le_one ex_hinv (fun _ => 2) (fun _ => by norm_num)
    (fun _ _ => 1) (fun _ _ => 1) (fun _ _ => one_pos) (fun _ _ => one_pos)
  exact ⟨q, θ, hq 0 0 (by decide), fun n j => (hclr n).1 j, hopt⟩

/-- Non-vacuity witness for `equilibrium_exists`: the concrete economy
of `example_two_period` (root `0` with children `1, 2`, one asset
traded only at the root paying `![0, 1, 2]`, two households with
`γ = ![2, 2]`, unit weights and unit endowments), with every hypothesis
checked and the headline applied in its full form. -/
theorem witness_equilibrium_exists :
    (∀ n m : Fin 3, exPar n = some m → exRank m < exRank n) ∧
    (∀ n : Fin 3, exRank n < 2) ∧
    (∀ (k : Fin 1) (n : Fin 3), 0 ≤ exD k n) ∧
    (0 ≤ (1 : ℝ)) ∧
    (∀ (m : Fin 3) (v : Fin 1 → ℝ) (b : ℝ), 0 ≤ b →
      (∀ j : Fin 1, exTr m j = false → v j = 0) →
      (∀ n : Fin 3, exPar n = some m →
        |∑ j : Fin 1, v j * exD j n| ≤ b) →
      ∀ j : Fin 1, |v j| ≤ 1 * b) ∧
    (∀ i : Fin 2, 1 < (![2, 2] : Fin 2 → ℝ) i) ∧
    (∀ (i : Fin 2) (n : Fin 3),
      0 < (fun (_ : Fin 2) (_ : Fin 3) => (1 : ℝ)) i n) ∧
    (∀ (i : Fin 2) (n : Fin 3),
      0 < (fun (_ : Fin 2) (_ : Fin 3) => (1 : ℝ)) i n) ∧
    ∃ q : Fin 3 → Fin 1 → ℝ,
      (∀ (n : Fin 3) (j : Fin 1), exTr n j = true → 0 < q n j) ∧
      ∃ θ : Fin 2 → Fin 3 → Fin 1 → ℝ,
        (∀ (i : Fin 2) (n : Fin 3) (j : Fin 1),
          exTr n j = false → θ i n j = 0) ∧
        (∀ (i : Fin 2) (n : Fin 3),
          0 < cons exPar exD q
            ((fun (_ : Fin 2) (_ : Fin 3) => (1 : ℝ)) i) (θ i) n) ∧
        (∀ (i : Fin 2) (θ' : Fin 3 → Fin 1 → ℝ),
          (∀ (n : Fin 3) (j : Fin 1), exTr n j = false → θ' n j = 0) →
          (∀ n : Fin 3, 0 < cons exPar exD q
            ((fun (_ : Fin 2) (_ : Fin 3) => (1 : ℝ)) i) θ' n) →
          U ((![2, 2] : Fin 2 → ℝ) i)
              ((fun (_ : Fin 2) (_ : Fin 3) => (1 : ℝ)) i)
              (cons exPar exD q
                ((fun (_ : Fin 2) (_ : Fin 3) => (1 : ℝ)) i) θ') ≤
            U ((![2, 2] : Fin 2 → ℝ) i)
              ((fun (_ : Fin 2) (_ : Fin 3) => (1 : ℝ)) i)
              (cons exPar exD q
                ((fun (_ : Fin 2) (_ : Fin 3) => (1 : ℝ)) i) (θ i))) ∧
        ∀ n : Fin 3, (∀ j : Fin 1, Zθ θ n j = 0) ∧
          (∑ i : Fin 2, cons exPar exD q
            ((fun (_ : Fin 2) (_ : Fin 3) => (1 : ℝ)) i) (θ i) n) =
            ∑ i : Fin 2, (fun (_ : Fin 2) (_ : Fin 3) => (1 : ℝ)) i n := by
  refine ⟨ex_hrank, ex_hR, ex_hd, by norm_num, ex_hinv,
    fun i => by fin_cases i <;> norm_num,
    fun _ _ => by norm_num, fun _ _ => by norm_num, ?_⟩
  exact equilibrium_exists (I := Fin 2) exPar exRank ex_hrank 2 ex_hR
    exD ex_hd exTr 1 (by norm_num) ex_hinv (![2, 2] : Fin 2 → ℝ)
    (fun i => by fin_cases i <;> norm_num)
    (fun (_ : Fin 2) (_ : Fin 3) => (1 : ℝ))
    (fun (_ : Fin 2) (_ : Fin 3) => (1 : ℝ))
    (fun _ _ => by norm_num) (fun _ _ => by norm_num)

/-- NEGATIVE for `equilibrium_exists`, dropping the named hypothesis
`he : ∀ i n, 0 < e i n`. The same economy with zero endowments
satisfies every other hypothesis, but no equilibrium exists:
consumption is positive for both households at the root, so it cannot
clear against zero aggregate endowment there. -/
theorem equilibrium_exists_NEGATIVE :
    (∀ n m : Fin 3, exPar n = some m → exRank m < exRank n) ∧
    (∀ n : Fin 3, exRank n < 2) ∧
    (∀ (k : Fin 1) (n : Fin 3), 0 ≤ exD k n) ∧
    (0 ≤ (1 : ℝ)) ∧
    (∀ (m : Fin 3) (v : Fin 1 → ℝ) (b : ℝ), 0 ≤ b →
      (∀ j : Fin 1, exTr m j = false → v j = 0) →
      (∀ n : Fin 3, exPar n = some m →
        |∑ j : Fin 1, v j * exD j n| ≤ b) →
      ∀ j : Fin 1, |v j| ≤ 1 * b) ∧
    (∀ i : Fin 2, 1 < (![2, 2] : Fin 2 → ℝ) i) ∧
    (∀ (i : Fin 2) (n : Fin 3),
      0 < (fun (_ : Fin 2) (_ : Fin 3) => (1 : ℝ)) i n) ∧
    ¬ (∀ (i : Fin 2) (n : Fin 3),
      0 < (fun (_ : Fin 2) (_ : Fin 3) => (0 : ℝ)) i n) ∧
    ¬ ∃ q : Fin 3 → Fin 1 → ℝ,
      (∀ (n : Fin 3) (j : Fin 1), exTr n j = true → 0 < q n j) ∧
      ∃ θ : Fin 2 → Fin 3 → Fin 1 → ℝ,
        (∀ (i : Fin 2) (n : Fin 3) (j : Fin 1),
          exTr n j = false → θ i n j = 0) ∧
        (∀ (i : Fin 2) (n : Fin 3),
          0 < cons exPar exD q
            ((fun (_ : Fin 2) (_ : Fin 3) => (0 : ℝ)) i) (θ i) n) ∧
        (∀ (i : Fin 2) (θ' : Fin 3 → Fin 1 → ℝ),
          (∀ (n : Fin 3) (j : Fin 1), exTr n j = false → θ' n j = 0) →
          (∀ n : Fin 3, 0 < cons exPar exD q
            ((fun (_ : Fin 2) (_ : Fin 3) => (0 : ℝ)) i) θ' n) →
          U ((![2, 2] : Fin 2 → ℝ) i)
              ((fun (_ : Fin 2) (_ : Fin 3) => (1 : ℝ)) i)
              (cons exPar exD q
                ((fun (_ : Fin 2) (_ : Fin 3) => (0 : ℝ)) i) θ') ≤
            U ((![2, 2] : Fin 2 → ℝ) i)
              ((fun (_ : Fin 2) (_ : Fin 3) => (1 : ℝ)) i)
              (cons exPar exD q
                ((fun (_ : Fin 2) (_ : Fin 3) => (0 : ℝ)) i) (θ i))) ∧
        ∀ n : Fin 3, (∀ j : Fin 1, Zθ θ n j = 0) ∧
          (∑ i : Fin 2, cons exPar exD q
            ((fun (_ : Fin 2) (_ : Fin 3) => (0 : ℝ)) i) (θ i) n) =
            ∑ i : Fin 2, (fun (_ : Fin 2) (_ : Fin 3) => (0 : ℝ)) i n := by
  refine ⟨ex_hrank, ex_hR, ex_hd, by norm_num, ex_hinv,
    fun i => by fin_cases i <;> norm_num,
    fun _ _ => by norm_num, ?_, ?_⟩
  · intro h
    have h00 := h 0 0
    norm_num at h00
  · rintro ⟨q, -, θ, -, hpos, -, hclr⟩
    have hsum : 0 < ∑ i : Fin 2, cons exPar exD q
        ((fun (_ : Fin 2) (_ : Fin 3) => (0 : ℝ)) i) (θ i) 0 :=
      Finset.sum_pos (fun i _ => hpos i 0) Finset.univ_nonempty
    have h0 := (hclr 0).2
    norm_num [Fin.sum_univ_two] at h0 hsum
    linarith

end ConsumptionFloor

#print axioms ConsumptionFloor.floor
#print axioms ConsumptionFloor.marg_le
#print axioms ConsumptionFloor.cons_line
#print axioms ConsumptionFloor.line_pos
#print axioms ConsumptionFloor.foc_sell
#print axioms ConsumptionFloor.price_bound
#print axioms ConsumptionFloor.price_bound_E
#print axioms ConsumptionFloor.inc_sum
#print axioms ConsumptionFloor.cons_sum
#print axioms ConsumptionFloor.clear_at_cap
#print axioms ConsumptionFloor.foc_buy
#print axioms ConsumptionFloor.q_pos
#print axioms ConsumptionFloor.clear_at_box
#print axioms ConsumptionFloor.Bseq_nonneg
#print axioms ConsumptionFloor.theta_bound
#print axioms ConsumptionFloor.clip_fix
#print axioms ConsumptionFloor.box_fixed
#print axioms ConsumptionFloor.argmax_continuousAt
#print axioms ConsumptionFloor.cons_zero
#print axioms ConsumptionFloor.box_sell
#print axioms ConsumptionFloor.exists_truncated_clearing
#print axioms ConsumptionFloor.u_tan_lt
#print axioms ConsumptionFloor.u_tan
#print axioms ConsumptionFloor.u_comb
#print axioms ConsumptionFloor.u_mid_lt
#print axioms ConsumptionFloor.U_comb
#print axioms ConsumptionFloor.U_mid_lt
#print axioms ConsumptionFloor.uh_cont
#print axioms ConsumptionFloor.u_le_uh
#print axioms ConsumptionFloor.exists_eps
#print axioms ConsumptionFloor.Sb_compact
#print axioms ConsumptionFloor.cons_comb
#print axioms ConsumptionFloor.cons_inj
#print axioms ConsumptionFloor.max_floor
#print axioms ConsumptionFloor.exists_demand
#print axioms ConsumptionFloor.exists_equilibrium
#print axioms ConsumptionFloor.pay_of_inv
#print axioms ConsumptionFloor.traded_pos
#print axioms ConsumptionFloor.equilibrium_exists
#print axioms ConsumptionFloor.example_two_period
#print axioms ConsumptionFloor.witness_equilibrium_exists
#print axioms ConsumptionFloor.equilibrium_exists_NEGATIVE
