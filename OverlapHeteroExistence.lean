import OverlapUniqueness
import IncompleteMarketsExistence

/-! Stage 490 (draft): joint equilibrium with overlapping payoffs, heterogeneous beliefs and
endogenous project selection.

Stage 483 proved uniqueness for log households with any positive beliefs; stage 489 proved
existence only when all households share one belief, and every issue was always financed. Here
beliefs may differ, and issue `j` has cost `c_j k + k²/(2θ_j)` with `c_j ≥ 0`, so a project whose
price does not exceed `c_j` is not financed.

No fixed-point theorem is used. Consider the concave programme (Eisenberg–Gale form)

  maximise  `Φ(u) = Σ_h S_h EU_h(u_h) − Σ_j (c_j X_j + X_j²/(2 θ_j))`,  `X_j = Σ_h u_hj`,
  subject to `u ≥ 0`, `X_j ≤ K_j`.

(i) `planner_exists`: a maximiser with positive state wealth exists. The search is restricted to
    a compact set by a wealth floor; any feasible point at least as good as the equal split lies
    above the floor.
(ii) `planner_vi`: at the maximiser, `Σ_j Σ_h (r_hj − c_j − X_j/θ_j)(v_hj − u_hj) ≤ 0` for every
     feasible `v`, where `r_hj` is household `h`'s reservation price of issue `j`.
(iii) `column`: for one issue this inequality gives a price `q_j > 0` with `r_hj ≤ q_j`, equality
      for every holder, and `X_j` equal to the firm's supply at `q_j`.
(iv) `sel_exists`: those prices and holdings form a joint equilibrium `SelEq` of funding,
     capacity and ownership. `funded_iff`: project `j` is financed exactly when `c_j < q_j`.
(v) `sel_unique`: every household's state wealth, the capacity of every project (hence the set of
    financed projects) and the price of every financed project are unique.
(vi) `overlap_hetero_exists`, `overlap_hetero_exists_unique`: with `c = 0` this is the stage-483
     equilibrium `OverlapEq`, which therefore exists for heterogeneous beliefs.

Assumptions: log households with `π h s > 0`, `Σ_s π h s = 1`, `S_h > 0`; `R s j ≥ 0`; every state is
covered and every issue pays in some state; `θ_j, K_j > 0`.

Not proved: non-log utility with overlap (the programme relies on log utility), short sales,
fixed (non-convex) start-up costs, and endogenous savings. The programme is a proof device; no
welfare claim is made for it. -/
noncomputable section
open scoped BigOperators
open Filter Topology Set
open scoped Classical

namespace OverlapHeteroExistence
open OverlapUniqueness JointProduction

variable {Sx J Hh : Type*} [Fintype Sx] [Fintype J] [Fintype Hh]

/-- Feasible allocations. -/
def Feas (K : J → ℝ) (u : Hh → J → ℝ) : Prop :=
  (∀ h j, 0 ≤ u h j) ∧ ∀ j, ∑ h, u h j ≤ K j

/-- Savings-weighted expected log utility. -/
def welfare (π : Hh → Sx → ℝ) (R : Sx → J → ℝ) (S : Hh → ℝ) (u : Hh → J → ℝ) : ℝ :=
  ∑ h, S h * EU (π h) R (u h)

/-- Firm supply at price `q`: the profit maximiser for cost `c k + k²/(2θ)` on `[0, K]`. -/
def supplyC (θ K c q : ℝ) : ℝ := min (θ * max (q - c) 0) K

/-- Total cost of the issues. -/
def costs (θ c : J → ℝ) (u : Hh → J → ℝ) : ℝ :=
  ∑ j, (c j * (∑ h, u h j) + (∑ h, u h j) ^ 2 / (2 * θ j))

/-- The planner's objective. -/
def Phi (θ c : J → ℝ) (π : Hh → Sx → ℝ) (R : Sx → J → ℝ) (S : Hh → ℝ) (u : Hh → J → ℝ) : ℝ :=
  welfare π R S u - costs θ c u

/-- Wealth bound on feasible allocations. -/
def Mb (R : Sx → J → ℝ) (K : J → ℝ) : ℝ := ∑ s, ∑ j, R s j * K j + 1

/-- The wealth floor implied by an objective value of at least `E`. -/
def floor (π : Hh → Sx → ℝ) (R : Sx → J → ℝ) (S : Hh → ℝ) (K : J → ℝ) (E : ℝ) (h : Hh)
    (s : Sx) : ℝ :=
  Real.exp (Real.log (Mb R K) - ((∑ h, S h) * Real.log (Mb R K) - E) / (S h * π h s))

omit [Fintype J] in
theorem unit_le {K : J → ℝ} {u : Hh → J → ℝ} (hf : Feas K u) (h : Hh) (j : J) : u h j ≤ K j :=
  le_trans (Finset.single_le_sum (f := fun h => u h j) (fun k _ => hf.1 k j) (Finset.mem_univ h))
    (hf.2 j)

omit [Fintype Sx] in
theorem wealth_nonneg {R : Sx → J → ℝ} (hR : ∀ s j, 0 ≤ R s j) {v : J → ℝ} (hv : ∀ j, 0 ≤ v j)
    (s : Sx) : 0 ≤ W R v s :=
  Finset.sum_nonneg fun j _ => mul_nonneg (hR s j) (hv j)

theorem wealth_le {R : Sx → J → ℝ} (hR : ∀ s j, 0 ≤ R s j) {K : J → ℝ} (hK : ∀ j, 0 < K j)
    {u : Hh → J → ℝ} (hf : Feas K u) (h : Hh) (s : Sx) : W R (u h) s ≤ Mb R K := by
  have h1 : W R (u h) s ≤ ∑ j, R s j * K j :=
    Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (unit_le hf h j) (hR s j)
  have h2 : ∑ j, R s j * K j ≤ ∑ s, ∑ j, R s j * K j :=
    Finset.single_le_sum (f := fun s => ∑ j, R s j * K j)
      (fun t _ => Finset.sum_nonneg fun j _ => mul_nonneg (hR t j) (hK j).le) (Finset.mem_univ s)
  unfold Mb; linarith

/-- Feasible points with objective at least `E` have state wealth above the floor. -/
theorem wealth_floor {θ K c : J → ℝ} (hθ : ∀ j, 0 < θ j) (hc0 : ∀ j, 0 ≤ c j)
    (hK : ∀ j, 0 < K j)
    {π : Hh → Sx → ℝ} {R : Sx → J → ℝ} {S : Hh → ℝ} (hS : ∀ h, 0 < S h)
    (hπ : ∀ h s, 0 < π h s) (hπ1 : ∀ h, ∑ s, π h s = 1) (hR : ∀ s j, 0 ≤ R s j)
    {u : Hh → J → ℝ} (hf : Feas K u) (hW : ∀ h s, 0 < W R (u h) s) {E : ℝ}
    (hE : E ≤ Phi θ c π R S u) (h : Hh) (s : Sx) : floor π R S K E h s ≤ W R (u h) s := by
  set L := Real.log (Mb R K) with hL
  have hterm : ∀ h s, 0 ≤ S h * (π h s * (L - Real.log (W R (u h) s))) := fun h s =>
    mul_nonneg (hS h).le (mul_nonneg (hπ h s).le
      (sub_nonneg.2 (Real.log_le_log (hW h s) (wealth_le hR hK hf h s))))
  have hsum : ∑ h, ∑ s, S h * (π h s * (L - Real.log (W R (u h) s)))
      = (∑ h, S h) * L - welfare π R S u := by
    have e : ∀ h, ∑ s, S h * (π h s * (L - Real.log (W R (u h) s)))
        = S h * L - S h * EU (π h) R (u h) := fun h => by
      rw [← Finset.mul_sum]
      simp only [mul_sub, Finset.sum_sub_distrib, EU, ← Finset.sum_mul, hπ1, one_mul]
    simp only [e, Finset.sum_sub_distrib, ← Finset.sum_mul, welfare]
  have hcost : 0 ≤ costs θ c u := Finset.sum_nonneg fun j _ =>
    add_nonneg (mul_nonneg (hc0 j) (Finset.sum_nonneg fun h _ => hf.1 h j))
      (div_nonneg (sq_nonneg _) (by have := hθ j; linarith))
  have h1 : S h * (π h s * (L - Real.log (W R (u h) s))) ≤ (∑ h, S h) * L - E := by
    have a1 := Finset.single_le_sum (f := fun s => S h * (π h s * (L - Real.log (W R (u h) s))))
      (fun t _ => hterm h t) (Finset.mem_univ s)
    have a2 := Finset.single_le_sum
      (f := fun h => ∑ s, S h * (π h s * (L - Real.log (W R (u h) s))))
      (fun k _ => Finset.sum_nonneg fun t _ => hterm k t) (Finset.mem_univ h)
    rw [hsum] at a2
    unfold Phi at hE
    linarith
  have hSp : 0 < S h * π h s := mul_pos (hS h) (hπ h s)
  have h2 : L - Real.log (W R (u h) s) ≤ ((∑ h, S h) * L - E) / (S h * π h s) := by
    rw [le_div_iff₀ hSp]; linarith
  calc floor π R S K E h s ≤ Real.exp (Real.log (W R (u h) s)) := by
        unfold floor; exact Real.exp_le_exp.2 (by rw [← hL]; linarith)
    _ = W R (u h) s := Real.exp_log (hW h s)

/-- (i) The planner's programme has a maximiser with positive state wealth. -/
theorem planner_exists [Nonempty Hh] {θ K c : J → ℝ} (hθ : ∀ j, 0 < θ j)
    (hc0 : ∀ j, 0 ≤ c j) (hK : ∀ j, 0 < K j)
    {π : Hh → Sx → ℝ} {R : Sx → J → ℝ} {S : Hh → ℝ} (hS : ∀ h, 0 < S h)
    (hπ : ∀ h s, 0 < π h s) (hπ1 : ∀ h, ∑ s, π h s = 1) (hR : ∀ s j, 0 ≤ R s j)
    (hcov : ∀ s, ∃ j, 0 < R s j) :
    ∃ u : Hh → J → ℝ, Feas K u ∧ (∀ h s, 0 < W R (u h) s) ∧
      ∀ v : Hh → J → ℝ, Feas K v → (∀ h s, 0 < W R (v h) s) →
        Phi θ c π R S v ≤ Phi θ c π R S u := by
  have hc : (0 : ℝ) < Fintype.card Hh := by exact_mod_cast Fintype.card_pos
  set r : Hh → J → ℝ := fun _ j => K j / Fintype.card Hh with hr
  have hrpos : ∀ h j, 0 < r h j := fun h j => div_pos (hK j) hc
  have hrf : Feas K r := by
    refine ⟨fun h j => (hrpos h j).le, fun j => le_of_eq ?_⟩
    simp only [hr, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    field_simp
  have hrW : ∀ h s, 0 < W R (r h) s := fun h s => by
    obtain ⟨j, hj⟩ := hcov s
    exact Finset.sum_pos' (fun k _ => mul_nonneg (hR s k) (hrpos h k).le)
      ⟨j, Finset.mem_univ j, mul_pos hj (hrpos h j)⟩
  set E := Phi θ c π R S r with hE
  have hWc : ∀ h s, Continuous fun u : Hh → J → ℝ => W R (u h) s := fun h s => by
    unfold W; fun_prop
  set C : Set (Hh → J → ℝ) := {u | Feas K u ∧ ∀ h s, floor π R S K E h s ≤ W R (u h) s} with hC
  have hcl : IsClosed C := by
    have hCeq : C = ((⋂ h, ⋂ j, {u : Hh → J → ℝ | 0 ≤ u h j}) ∩
        ⋂ j, {u : Hh → J → ℝ | ∑ h, u h j ≤ K j}) ∩
        ⋂ h, ⋂ s, {u : Hh → J → ℝ | floor π R S K E h s ≤ W R (u h) s} := by
      ext u
      simp only [hC, Feas, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter]
    rw [hCeq]
    refine ((isClosed_iInter fun h => isClosed_iInter fun j =>
      isClosed_le continuous_const (by fun_prop)).inter
      (isClosed_iInter fun j => isClosed_le (by fun_prop) continuous_const)).inter
      (isClosed_iInter fun h => isClosed_iInter fun s =>
        isClosed_le continuous_const (hWc h s))
  have hcpt : IsCompact C := by
    refine (isCompact_univ_pi fun _ : Hh => isCompact_univ_pi fun j : J =>
      isCompact_Icc (a := (0 : ℝ)) (b := K j)).of_isClosed_subset hcl fun u hu => ?_
    exact Set.mem_univ_pi.2 fun h => Set.mem_univ_pi.2 fun j => ⟨hu.1.1 h j, unit_le hu.1 h j⟩
  have hpos : ∀ u ∈ C, ∀ h s, 0 < W R (u h) s := fun u hu h s =>
    lt_of_lt_of_le (Real.exp_pos _) (hu.2 h s)
  have hmem : r ∈ C :=
    ⟨hrf, wealth_floor hθ hc0 hK hS hπ hπ1 hR hrf hrW le_rfl⟩
  have hcont : ContinuousOn (Phi θ c π R S) C := by
    have h1 : ContinuousOn (fun u : Hh → J → ℝ => ∑ h, S h * ∑ s, π h s * Real.log (W R (u h) s))
        C :=
      continuousOn_finsetSum _ fun h _ => continuousOn_const.mul
        (continuousOn_finsetSum _ fun s _ => continuousOn_const.mul
          ((hWc h s).continuousOn.log fun u hu => (hpos u hu h s).ne'))
    have h2 : Continuous (fun u : Hh → J → ℝ => ∑ j, (c j * (∑ h, u h j) +
        (∑ h, u h j) ^ 2 / (2 * θ j))) := by
      fun_prop
    exact h1.sub h2.continuousOn
  obtain ⟨u, huC, hmax⟩ := hcpt.exists_isMaxOn ⟨r, hmem⟩ hcont
  refine ⟨u, huC.1, hpos u huC, fun v hv hW => ?_⟩
  by_cases hge : E ≤ Phi θ c π R S v
  · exact hmax ⟨hv, wealth_floor hθ hc0 hK hS hπ hπ1 hR hv hW hge⟩
  · push Not at hge
    exact le_trans hge.le (hmax hmem)

omit [Fintype Sx] in
/-- State wealth is affine along a segment. -/
theorem W_seg (R : Sx → J → ℝ) (u v : J → ℝ) (t : ℝ) (s : Sx) :
    W R (fun j => u j + t * (v j - u j)) s = W R u s + t * (W R v s - W R u s) := by
  unfold W
  rw [← Finset.sum_sub_distrib, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j _ => by ring

/-- (ii) The variational inequality at the planner's optimum. -/
theorem planner_vi {θ K c : J → ℝ} (hθ : ∀ j, 0 < θ j)
    {π : Hh → Sx → ℝ} {R : Sx → J → ℝ} {S : Hh → ℝ} (hR : ∀ s j, 0 ≤ R s j)
    {u : Hh → J → ℝ} (hf : Feas K u) (hW : ∀ h s, 0 < W R (u h) s)
    (hopt : ∀ v : Hh → J → ℝ, Feas K v → (∀ h s, 0 < W R (v h) s) →
      Phi θ c π R S v ≤ Phi θ c π R S u)
    {v : Hh → J → ℝ} (hv : Feas K v) :
    ∑ j, ∑ h, (resv (π h) R (S h) (u h) j - (c j + (∑ k, u k j) / θ j)) * (v h j - u h j) ≤ 0 := by
  set X : J → ℝ := fun j => ∑ h, u h j with hX
  set D : J → ℝ := fun j => ∑ h, (v h j - u h j) with hD
  set d : Hh → Sx → ℝ := fun h s => W R (v h) s - W R (u h) s with hd
  set p : ℝ → Hh → J → ℝ := fun t h j => u h j + t * (v h j - u h j) with hp
  have hWp : ∀ t h s, W R (p t h) s = W R (u h) s + t * d h s := fun t h s =>
    W_seg R (u h) (v h) t s
  have hXp : ∀ t j, ∑ h, p t h j = X j + t * D j := fun t j => by
    simp only [hp, hX, hD, Finset.sum_add_distrib, ← Finset.mul_sum]
  set g : ℝ → ℝ := fun t => (∑ h, S h * ∑ s, π h s * Real.log (W R (u h) s + t * d h s))
    - ∑ j, (c j * (X j + t * D j) + (X j + t * D j) ^ 2 / (2 * θ j)) with hgdef
  have hg : ∀ t, Phi θ c π R S (p t) = g t := fun t => by
    simp only [Phi, welfare, costs, EU, hWp, hXp, hgdef]
  have hg0 : g 0 = Phi θ c π R S u := by
    simp only [hgdef, zero_mul, add_zero, Phi, welfare, costs, EU, hX]
  have hder : HasDerivAt g ((∑ h, S h * ∑ s, π h s * (d h s / W R (u h) s))
      - ∑ j, (c j * D j + X j * D j / θ j)) 0 := by
    refine HasDerivAt.sub (HasDerivAt.fun_sum fun h _ => HasDerivAt.const_mul _
      (HasDerivAt.fun_sum fun s _ => ?_)) (HasDerivAt.fun_sum fun j _ => ?_)
    · have h1 : HasDerivAt (fun t : ℝ => W R (u h) s + t * d h s) (d h s) 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (d h s)).const_add (W R (u h) s)
      have h2 := (h1.log (by simp only [zero_mul, add_zero]; exact (hW h s).ne')).const_mul (π h s)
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
    have ht0 := ht.1.le
    have ht1 : 0 < 1 - t := sub_pos.2 ht.2
    rw [← hg, hg0]
    refine hopt (p t) ⟨fun h j => ?_, fun j => ?_⟩ fun h s => ?_
    · have e : p t h j = (1 - t) * u h j + t * v h j := by simp only [hp]; ring
      rw [e]
      exact add_nonneg (mul_nonneg ht1.le (hf.1 h j)) (mul_nonneg ht0 (hv.1 h j))
    · have e : ∑ h, p t h j = (1 - t) * ∑ h, u h j + t * ∑ h, v h j := by
        rw [hXp]; simp only [hX, hD, Finset.sum_sub_distrib]; ring
      rw [e]
      have a1 := mul_le_mul_of_nonneg_left (hf.2 j) ht1.le
      have a2 := mul_le_mul_of_nonneg_left (hv.2 j) ht0
      linarith
    · have e : W R (p t h) s = (1 - t) * W R (u h) s + t * W R (v h) s := by
        rw [hWp]; simp only [hd]; ring
      rw [e]
      exact add_pos_of_pos_of_nonneg (mul_pos ht1 (hW h s))
        (mul_nonneg ht0 (wealth_nonneg hR (hv.1 h) s))
  have hD0 := IncompleteMarketsExistence.deriv_nonpos g _ hder hle
  have e1 : ∀ h, S h * ∑ s, π h s * (d h s / W R (u h) s)
      = ∑ j, resv (π h) R (S h) (u h) j * (v h j - u h j) := fun h => by
    have e2 : ∀ s, π h s * (d h s / W R (u h) s)
        = ∑ j, π h s * R s j / W R (u h) s * (v h j - u h j) := fun s => by
      have e3 : d h s = ∑ j, R s j * (v h j - u h j) := by
        simp only [hd, W, mul_sub, Finset.sum_sub_distrib]
      rw [e3, Finset.sum_div, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by ring
    simp only [e2, resv]
    rw [Finset.sum_comm, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by rw [← Finset.sum_mul]; ring
  have e4 : ∑ j, ∑ h, (resv (π h) R (S h) (u h) j - (c j + X j / θ j)) * (v h j - u h j)
      = (∑ h, S h * ∑ s, π h s * (d h s / W R (u h) s)) - ∑ j, (c j * D j + X j * D j / θ j) := by
    simp only [e1]
    rw [Finset.sum_comm (s := (Finset.univ : Finset Hh)), ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [sub_mul, Finset.sum_sub_distrib, hD, ← Finset.mul_sum]
    ring
  rw [e4]; exact hD0

/-- (iii) One issue: the variational inequality gives a clearing price. -/
theorem column [Nonempty Hh] {θ K c : ℝ} (hθ : 0 < θ) (hK : 0 < K) {a x : Hh → ℝ}
    (ha : ∀ h, 0 < a h) (hx : ∀ h, 0 ≤ x h) (hxK : ∑ h, x h ≤ K)
    (hvi : ∀ y : Hh → ℝ, (∀ h, 0 ≤ y h) → ∑ h, y h ≤ K →
      ∑ h, (a h - (c + (∑ k, x k) / θ)) * (y h - x h) ≤ 0) :
    ∃ q, 0 < q ∧ (∀ h, a h ≤ q) ∧ (∀ h, 0 < x h → a h = q) ∧
      ∑ h, x h = supplyC θ K c q := by
  obtain ⟨m, hm⟩ := Finite.exists_max a
  set X := ∑ h, x h with hX
  set μ := c + X / θ with hμ
  have hX0 : 0 ≤ X := Finset.sum_nonneg fun h _ => hx h
  -- the inequality at the point that gives `b` units to household `m`
  have hpt : ∀ b, 0 ≤ b → b ≤ K → (a m - μ) * b - (∑ h, a h * x h - μ * X) ≤ 0 := by
    intro b hb0 hbK
    have h1 := hvi (fun h => if h = m then b else 0)
      (fun h => by by_cases hh : h = m <;> simp [hh, hb0]) (by simpa using hbK)
    have e : ∑ h, (a h - μ) * ((if h = m then b else 0) - x h)
        = (a m - μ) * b - (∑ h, a h * x h - μ * X) := by
      simp only [mul_sub, Finset.sum_sub_distrib, mul_ite, mul_zero, Finset.sum_ite_eq',
        Finset.mem_univ, ite_true, sub_mul, ← Finset.mul_sum]
      rw [← hX]
    rw [e] at h1; exact h1
  have hax : ∑ h, a h * x h ≤ a m * X := by
    rw [hX, Finset.mul_sum]
    exact Finset.sum_le_sum fun h _ => mul_le_mul_of_nonneg_right (hm h) (hx h)
  have heq : ∑ h, a h * x h = a m * X := by
    have := hpt X hX0 hxK
    exact le_antisymm hax (by linarith)
  have hge : 0 < X → μ ≤ a m := fun hXpos => by
    have h1 := hpt 0 le_rfl hK.le
    rw [heq] at h1
    have h2 : 0 ≤ (a m - μ) * X := by linarith
    have := nonneg_of_mul_nonneg_left h2 hXpos
    linarith
  have hcap : (a m - μ) * (K - X) ≤ 0 := by
    have h1 := hpt K hK.le le_rfl
    rw [heq] at h1
    linarith
  refine ⟨a m, ha m, hm, fun h hh => ?_, ?_⟩
  · have hz : ∑ h, (a m - a h) * x h = 0 := by
      simp only [sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum]
      rw [heq, ← hX, sub_self]
    have h1 := (Finset.sum_eq_zero_iff_of_nonneg fun k _ =>
      mul_nonneg (sub_nonneg.2 (hm k)) (hx k)).1 hz h (Finset.mem_univ h)
    rcases mul_eq_zero.1 h1 with h2 | h2
    · linarith
    · exact absurd h2 hh.ne'
  · have hXle : X ≤ θ * max (a m - c) 0 := by
      rcases eq_or_lt_of_le hX0 with h0 | h0
      · rw [← h0]; exact mul_nonneg hθ.le (le_max_right _ _)
      · have h1 : X / θ ≤ a m - c := by have := hge h0; linarith
        rw [div_le_iff₀ hθ, mul_comm] at h1
        exact le_trans h1 (mul_le_mul_of_nonneg_left (le_max_left _ _) hθ.le)
    unfold supplyC
    refine le_antisymm (le_min hXle hxK) ?_
    by_contra hcon
    push Not at hcon
    obtain ⟨h1, h2⟩ := lt_min_iff.1 hcon
    have hmax : max (a m - c) 0 = a m - c := by
      refine max_eq_left ?_
      by_contra hneg
      push Not at hneg
      rw [max_eq_right hneg.le, mul_zero] at h1
      linarith
    rw [hmax] at h1
    have h3 : X / θ < a m - c := by rw [div_lt_iff₀ hθ]; linarith
    have := mul_pos (show 0 < a m - μ by linarith) (sub_pos.2 h2)
    linarith

/-- Savings equal the holdings valued at reservation prices. -/
theorem resv_budget {π : Sx → ℝ} {R : Sx → J → ℝ} {S : ℝ} {u : J → ℝ} (hπ1 : ∑ s, π s = 1)
    (hW : ∀ s, 0 < W R u s) : ∑ j, u j * resv π R S u j = S := by
  have key : ∀ s, ∑ j, u j * (S * (π s * R s j / W R u s)) = S * π s := fun s => by
    have hw := (hW s).ne'
    have e : ∑ j, u j * (S * (π s * R s j / W R u s))
        = S * π s / W R u s * ∑ j, R s j * u j := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
    rw [e, show (∑ j, R s j * u j) = W R u s from rfl]; field_simp
  unfold resv
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  simp only [key, ← Finset.mul_sum, hπ1, mul_one]

/-- Joint equilibrium of funding, capacity and ownership with project selection. -/
structure SelEq (θ K c : J → ℝ) (π : Hh → Sx → ℝ) (R : Sx → J → ℝ) (S : Hh → ℝ)
    (q : J → ℝ) (u : Hh → J → ℝ) : Prop where
  price_pos : ∀ j, 0 < q j
  kelly : ∀ h, Kelly (π h) R (S h) q (u h)
  clears : ∀ j, ∑ h, u h j = supplyC (θ j) (K j) (c j) (q j)

/-- (iv) Existence. -/
theorem sel_exists [Nonempty Hh] {θ K c : J → ℝ} (hθ : ∀ j, 0 < θ j) (hc0 : ∀ j, 0 ≤ c j)
    (hK : ∀ j, 0 < K j) {π : Hh → Sx → ℝ} {R : Sx → J → ℝ} {S : Hh → ℝ} (hS : ∀ h, 0 < S h)
    (hπ : ∀ h s, 0 < π h s) (hπ1 : ∀ h, ∑ s, π h s = 1) (hR : ∀ s j, 0 ≤ R s j)
    (hcov : ∀ s, ∃ j, 0 < R s j) (hpay : ∀ j, ∃ s, 0 < R s j) :
    ∃ q u, SelEq θ K c π R S q u := by
  obtain ⟨u, hf, hW, hopt⟩ := planner_exists hθ hc0 hK hS hπ hπ1 hR hcov
  have hres : ∀ h j, 0 < resv (π h) R (S h) (u h) j := fun h j => by
    obtain ⟨s, hs⟩ := hpay j
    unfold resv
    refine mul_pos (hS h) (Finset.sum_pos' (fun t _ =>
      div_nonneg (mul_nonneg (hπ h t).le (hR t j)) (hW h t).le) ⟨s, Finset.mem_univ s, ?_⟩)
    exact div_pos (mul_pos (hπ h s) hs) (hW h s)
  have hcol : ∀ j, ∃ q, 0 < q ∧ (∀ h, resv (π h) R (S h) (u h) j ≤ q) ∧
      (∀ h, 0 < u h j → resv (π h) R (S h) (u h) j = q) ∧
      ∑ h, u h j = supplyC (θ j) (K j) (c j) q := by
    intro j
    refine column (hθ j) (hK j) (fun h => hres h j) (fun h => hf.1 h j) (hf.2 j)
      fun y hy hyK => ?_
    -- replace column `j` by `y`
    have hv : Feas K (fun h k => if k = j then y h else u h k) := by
      refine ⟨fun h k => ?_, fun k => ?_⟩
      · by_cases hk : k = j
        · simp only [hk, ite_true]; exact hy h
        · simp only [hk, ite_false]; exact hf.1 h k
      · by_cases hk : k = j
        · subst hk; simpa using hyK
        · simp only [hk, ite_false]; exact hf.2 k
    have h1 := planner_vi hθ hR hf hW hopt hv
    rw [Finset.sum_eq_single j] at h1
    · simpa using h1
    · intro k _ hk
      exact Finset.sum_eq_zero fun h _ => by simp [hk]
    · intro hj; exact absurd (Finset.mem_univ j) hj
  choose q hq0 hqle hqeq hqcl using hcol
  refine ⟨q, u, hq0, fun h => ⟨hf.1 h, ?_, hW h, fun j => hqle j h, fun j => hqeq j h⟩, hqcl⟩
  rw [← resv_budget (S := S h) (hπ1 h) (hW h)]
  refine Finset.sum_congr rfl fun j _ => ?_
  rcases eq_or_lt_of_le (hf.1 h j) with h0 | h0
  · rw [← h0]; ring
  · rw [hqeq j h h0]; ring

/-- The firm's supply is its profit maximiser over `[0, K]`. -/
theorem supplyC_optimal {θ K c q : ℝ} (hθ : 0 < θ) (hK : 0 < K) {k : ℝ} (hk : 0 ≤ k)
    (hkK : k ≤ K) :
    q * k - (c * k + k ^ 2 / (2 * θ)) ≤
      q * supplyC θ K c q - (c * supplyC θ K c q + supplyC θ K c q ^ 2 / (2 * θ)) := by
  set y := supplyC θ K c q with hy
  have hd : ∀ z : ℝ, q * z - (c * z + z ^ 2 / (2 * θ)) = (2 * θ * (q - c) * z - z ^ 2) / (2 * θ) :=
    fun z => by field_simp; ring
  rw [hd, hd, div_le_div_iff_of_pos_right (by linarith)]
  rcases le_total (q - c) 0 with h | h
  · have hy0 : y = 0 := by
      rw [hy, supplyC, max_eq_right h, mul_zero, min_eq_left hK.le]
    rw [hy0]
    nlinarith [mul_nonneg hθ.le (mul_nonneg hk (neg_nonneg.2 h)), sq_nonneg k]
  · have e : y = min (θ * (q - c)) K := by rw [hy, supplyC, max_eq_left h]
    rcases le_total (θ * (q - c)) K with h2 | h2
    · rw [e, min_eq_left h2]; nlinarith [sq_nonneg (k - θ * (q - c))]
    · rw [e, min_eq_right h2]
      nlinarith [mul_nonneg (sub_nonneg.2 hkK) (show 0 ≤ 2 * (θ * (q - c)) - K - k by linarith)]

/-- A project is financed exactly when its price exceeds its start-up marginal cost. -/
theorem funded_iff {θ K c : J → ℝ} (hθ : ∀ j, 0 < θ j) (hK : ∀ j, 0 < K j)
    {π : Hh → Sx → ℝ} {R : Sx → J → ℝ} {S : Hh → ℝ} {q : J → ℝ} {u : Hh → J → ℝ}
    (e : SelEq θ K c π R S q u) (j : J) : 0 < ∑ h, u h j ↔ c j < q j := by
  rw [e.clears j]
  unfold supplyC
  constructor
  · intro h
    by_contra hn
    push Not at hn
    rw [max_eq_right (by linarith), mul_zero] at h
    exact absurd (lt_min_iff.1 h).1 (lt_irrefl _)
  · intro h
    exact lt_min (mul_pos (hθ j) (lt_max_of_lt_left (by linarith))) (hK j)

/-- Supply is nondecreasing in price. -/
theorem supplyC_mono {θ K c x y : ℝ} (hθ : 0 < θ) :
    0 ≤ (supplyC θ K c x - supplyC θ K c y) * (x - y) := by
  have hm : ∀ {a b : ℝ}, a ≤ b → supplyC θ K c a ≤ supplyC θ K c b := fun {a b} h =>
    min_le_min (mul_le_mul_of_nonneg_left (max_le_max (by linarith) le_rfl) hθ.le) le_rfl
  rcases le_total x y with h | h
  · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.2 (hm h)) (sub_nonpos.2 h)
  · exact mul_nonneg (sub_nonneg.2 (hm h)) (sub_nonneg.2 h)

/-- (v) Uniqueness of state wealth, capacities and the prices of financed projects. -/
theorem sel_unique {θ K c : J → ℝ} (hθ : ∀ j, 0 < θ j)
    {π : Hh → Sx → ℝ} {R : Sx → J → ℝ} {S : Hh → ℝ} (hS : ∀ h, 0 < S h)
    (hπ : ∀ h s, 0 < π h s) (hπ1 : ∀ h, ∑ s, π h s = 1) {q q' : J → ℝ} {u u' : Hh → J → ℝ}
    (e1 : SelEq θ K c π R S q u) (e2 : SelEq θ K c π R S q' u') :
    (∀ h s, W R (u h) s = W R (u' h) s) ∧ (∀ j, ∑ h, u h j = ∑ h, u' h j) ∧
      ∀ j, 0 < ∑ h, u h j → q j = q' j := by
  set E : Hh → ℝ := fun h => ∑ j, (u h j - u' h j) * (q j - q' j)
  have hsum : ∑ j, (∑ h, u h j - ∑ h, u' h j) * (q j - q' j) = ∑ h, E h := by
    simp only [E]
    conv_rhs => rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ => by rw [← Finset.sum_sub_distrib, Finset.sum_mul]
  have hj0 : ∀ j, 0 ≤ (∑ h, u h j - ∑ h, u' h j) * (q j - q' j) := fun j => by
    rw [e1.clears j, e2.clears j]; exact supplyC_mono (hθ j)
  have hsup := Finset.sum_nonneg fun j (_ : j ∈ Finset.univ) => hj0 j
  have hle : ∀ h, E h ≤ 0 := fun h =>
    (house_overlap (e1.kelly h) (e2.kelly h) (hS h) (hπ h) (hπ1 h)).1
  have he0 : ∑ h, E h = 0 := le_antisymm (Finset.sum_nonpos fun h _ => hle h) (hsum ▸ hsup)
  have heach := (Finset.sum_eq_zero_iff_of_nonpos fun h _ => hle h).1 he0
  have hW : ∀ h s, W R (u h) s = W R (u' h) s := fun h =>
    (house_overlap (e1.kelly h) (e2.kelly h) (hS h) (hπ h) (hπ1 h)).2 (heach h (Finset.mem_univ _))
  have hres : ∀ h j, resv (π h) R (S h) (u h) j = resv (π h) R (S h) (u' h) j := fun h j => by
    unfold resv; simp only [hW h]
  have hX : ∀ j, ∑ h, u h j = ∑ h, u' h j := fun j => by
    have h1 := (Finset.sum_eq_zero_iff_of_nonneg fun k _ => hj0 k).1 (hsum.trans he0) j
      (Finset.mem_univ j)
    rcases mul_eq_zero.1 h1 with h2 | h2
    · linarith
    · rw [e1.clears j, e2.clears j, show q j = q' j by linarith]
  have holder : ∀ {u : Hh → J → ℝ} {j : J}, 0 < ∑ h, u h j → ∃ h, 0 < u h j := by
    intro u j h
    by_contra hc
    push Not at hc
    exact absurd (Finset.sum_nonpos fun h _ => hc h) (not_le.2 h)
  refine ⟨hW, hX, fun j hj => le_antisymm ?_ ?_⟩
  · obtain ⟨h, hh⟩ := holder hj
    rw [← (e1.kelly h).foc_eq j hh, hres h j]
    exact (e2.kelly h).foc_le j
  · obtain ⟨h, hh⟩ := holder (hX j ▸ hj)
    rw [← (e2.kelly h).foc_eq j hh, ← hres h j]
    exact (e1.kelly h).foc_le j

/-- (vi) Existence of the stage-483 equilibrium with heterogeneous beliefs. -/
theorem overlap_hetero_exists [Nonempty Hh] {θ K : J → ℝ} (hθ : ∀ j, 0 < θ j)
    (hK : ∀ j, 0 < K j) {π : Hh → Sx → ℝ} {R : Sx → J → ℝ} {S : Hh → ℝ} (hS : ∀ h, 0 < S h)
    (hπ : ∀ h s, 0 < π h s) (hπ1 : ∀ h, ∑ s, π h s = 1) (hR : ∀ s j, 0 ≤ R s j)
    (hcov : ∀ s, ∃ j, 0 < R s j) (hpay : ∀ j, ∃ s, 0 < R s j) :
    ∃ q u, OverlapEq θ K π R S q u := by
  obtain ⟨q, u, e⟩ := sel_exists (c := fun _ => 0) hθ (fun _ => le_rfl) hK hS hπ hπ1 hR hcov hpay
  refine ⟨q, u, e.price_pos, e.kelly, fun j => ?_⟩
  rw [e.clears j]
  unfold supplyC supplyAt
  rw [sub_zero, max_eq_left (e.price_pos j).le]

/-- Existence, with prices and every household's state wealth unique. -/
theorem overlap_hetero_exists_unique [Nonempty Hh] {θ K : J → ℝ} (hθ : ∀ j, 0 < θ j)
    (hK : ∀ j, 0 < K j) {π : Hh → Sx → ℝ} {R : Sx → J → ℝ} {S : Hh → ℝ} (hS : ∀ h, 0 < S h)
    (hπ : ∀ h s, 0 < π h s) (hπ1 : ∀ h, ∑ s, π h s = 1) (hR : ∀ s j, 0 ≤ R s j)
    (hcov : ∀ s, ∃ j, 0 < R s j) (hpay : ∀ j, ∃ s, 0 < R s j) :
    ∃ q u, OverlapEq θ K π R S q u ∧ ∀ q' u', OverlapEq θ K π R S q' u' →
      q' = q ∧ ∀ h s, W R (u' h) s = W R (u h) s := by
  obtain ⟨q, u, e⟩ := overlap_hetero_exists hθ hK hS hπ hπ1 hR hcov hpay
  exact ⟨q, u, e, fun q' u' e' => overlap_unique θ K hθ hK hS hπ hπ1 e' e⟩

end OverlapHeteroExistence

end

#print axioms OverlapHeteroExistence.wealth_floor
#print axioms OverlapHeteroExistence.planner_exists
#print axioms OverlapHeteroExistence.planner_vi
#print axioms OverlapHeteroExistence.column
#print axioms OverlapHeteroExistence.resv_budget
#print axioms OverlapHeteroExistence.sel_exists
#print axioms OverlapHeteroExistence.supplyC_optimal
#print axioms OverlapHeteroExistence.funded_iff
#print axioms OverlapHeteroExistence.sel_unique
#print axioms OverlapHeteroExistence.overlap_hetero_exists
#print axioms OverlapHeteroExistence.overlap_hetero_exists_unique
