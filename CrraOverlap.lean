import OverlapHeteroExistence

/-! Stage 504 (draft): non-log utility with overlapping payoffs.

Household `h` has constant relative risk aversion `1 + δ_h`, with `δ_h > 0` differing across households,
and its own beliefs. Payoffs overlap freely. Supply is that of stage 490 (start-up cost, convex cost,
capacity). Since the portfolio budget is fixed, the household maximises the log of its certainty
equivalent, `logU = −(1/δ) log Σ π W^{−δ}`.

(i) `grad`: the gradient bound of `logU`, with the gap a sum of nonnegative log terms.
(ii) `crra_optimal`: portfolios satisfying the Kuhn–Tucker conditions minimise `Σ π W^{−δ}` among
     affordable portfolios, i.e. maximise expected utility `−(1/δ) Σ π W^{−δ}`.
(iii) `planner_exists`, `planner_vi`: the savings-weighted programme `Σ S_h logU_h − costs` has a
      maximiser with positive state wealth, and its variational inequality.
(iv) `crra_exists`: hence an equilibrium exists.
(v) `crra_unique`: state wealth, capacities and prices of financed projects are unique.

Assumptions: `π h s > 0`, `Σ_s π h s = 1`, `S_h > 0`; `R ≥ 0`, every state covered, every issue pays somewhere.

Not proved: relative risk aversion below one (the wealth floor used here fails), other utility
functions, and use of this equilibrium in the multi-period cycle, where saving would no longer be a
constant fraction. -/
noncomputable section
open scoped BigOperators
open Filter Topology Set
open scoped Classical

namespace CrraOverlap
open OverlapUniqueness OverlapHeteroExistence

variable {Sx J Hh : Type*} [Fintype Sx] [Fintype J] [Fintype Hh]

/-- `w^{-δ}` for `w > 0`. -/
def pw (δ w : ℝ) : ℝ := Real.exp (-δ * Real.log w)

theorem pw_rpow (δ : ℝ) {w : ℝ} (hw : 0 < w) : pw δ w = w ^ (-δ) := by
  unfold pw; rw [Real.rpow_def_of_pos hw, mul_comm]

/-- `Σ π W^{-δ}`. -/
def G (π : Sx → ℝ) (δ : ℝ) (R : Sx → J → ℝ) (u : J → ℝ) : ℝ := ∑ s, π s * pw δ (W R u s)

/-- Marginal weights. -/
def kw (π : Sx → ℝ) (δ : ℝ) (R : Sx → J → ℝ) (u : J → ℝ) (s : Sx) : ℝ :=
  π s * (pw δ (W R u s) / W R u s)

/-- Log certainty equivalent. -/
def logU (π : Sx → ℝ) (δ : ℝ) (R : Sx → J → ℝ) (u : J → ℝ) : ℝ :=
  -(1 / δ) * Real.log (G π δ R u)

/-- Reservation price. -/
def mrs (π : Sx → ℝ) (δ : ℝ) (R : Sx → J → ℝ) (S : ℝ) (u : J → ℝ) (j : J) : ℝ :=
  S / G π δ R u * ∑ s, kw π δ R u s * R s j

theorem G_pos {π : Sx → ℝ} (hπ : ∀ s, 0 < π s) (hπ1 : ∑ s, π s = 1) (δ : ℝ) (R : Sx → J → ℝ)
    (u : J → ℝ) : 0 < G π δ R u := by
  have hne : Nonempty Sx := by
    by_contra h
    rw [not_nonempty_iff] at h
    simp at hπ1
  exact Finset.sum_pos (fun s _ => mul_pos (hπ s) (Real.exp_pos _)) Finset.univ_nonempty

theorem mrs_dot (π : Sx → ℝ) (δ : ℝ) (R : Sx → J → ℝ) (S : ℝ) (u x : J → ℝ) :
    ∑ j, mrs π δ R S u j * x j = S / G π δ R u * ∑ s, kw π δ R u s * W R x s := by
  have e : ∀ j, mrs π δ R S u j * x j
      = S / G π δ R u * ∑ s, kw π δ R u s * (R s j * x j) := fun j => by
    unfold mrs
    rw [mul_assoc, Finset.sum_mul]
    congr 1
    exact Finset.sum_congr rfl fun s _ => by ring
  simp only [e, ← Finset.mul_sum]
  rw [Finset.sum_comm]
  congr 1
  refine Finset.sum_congr rfl fun s _ => ?_
  unfold W
  rw [← Finset.mul_sum]

theorem kw_self {π : Sx → ℝ} {δ : ℝ} {R : Sx → J → ℝ} {u : J → ℝ} (hW : ∀ s, 0 < W R u s) :
    ∑ s, kw π δ R u s * W R u s = G π δ R u := by
  refine Finset.sum_congr rfl fun s _ => ?_
  have := (hW s).ne'
  unfold kw; field_simp

/-- Savings equal holdings valued at reservation prices. -/
theorem mrs_budget {π : Sx → ℝ} (hπ : ∀ s, 0 < π s) (hπ1 : ∑ s, π s = 1) (δ : ℝ)
    {R : Sx → J → ℝ} (S : ℝ) {u : J → ℝ} (hW : ∀ s, 0 < W R u s) :
    ∑ j, mrs π δ R S u j * u j = S := by
  rw [mrs_dot, kw_self hW, div_mul_cancel₀ _ (G_pos hπ hπ1 δ R u).ne']

/-- The gap in the gradient bound. -/
def gap (π : Sx → ℝ) (δ : ℝ) (R : Sx → J → ℝ) (u v : J → ℝ) : ℝ :=
  ∑ s, π s * pw δ (W R u s) / G π δ R u
    * (W R v s / W R u s - 1 - Real.log (W R v s / W R u s))

theorem gap_term_nonneg {π : Sx → ℝ} (hπ : ∀ s, 0 < π s) (hπ1 : ∑ s, π s = 1) (δ : ℝ)
    {R : Sx → J → ℝ} {u v : J → ℝ} (hu : ∀ s, 0 < W R u s) (hv : ∀ s, 0 < W R v s) (s : Sx) :
    0 ≤ π s * pw δ (W R u s) / G π δ R u
      * (W R v s / W R u s - 1 - Real.log (W R v s / W R u s)) :=
  mul_nonneg (div_nonneg (mul_nonneg (hπ s).le (Real.exp_pos _).le) (G_pos hπ hπ1 δ R u).le)
    (by linarith [Real.log_le_sub_one_of_pos (div_pos (hv s) (hu s))])

/-- (i) The gradient bound. -/
theorem grad {π : Sx → ℝ} (hπ : ∀ s, 0 < π s) (hπ1 : ∑ s, π s = 1) {δ : ℝ} (hδ : 0 < δ)
    {R : Sx → J → ℝ} {u v : J → ℝ} (hu : ∀ s, 0 < W R u s) (hv : ∀ s, 0 < W R v s) :
    logU π δ R v + gap π δ R u v
      ≤ logU π δ R u + (∑ s, kw π δ R u s * W R v s) / G π δ R u - 1 := by
  have hG := G_pos hπ hπ1 δ R u
  set p : Sx → ℝ := fun s => π s * pw δ (W R u s) / G π δ R u with hp
  set x : Sx → ℝ := fun s => Real.log (W R v s / W R u s) with hx
  have hp1 : ∑ s, p s = 1 := by
    simp only [hp, ← Finset.sum_div]
    exact div_self hG.ne'
  have hp0 : ∀ s, 0 ≤ p s := fun s =>
    div_nonneg (mul_nonneg (hπ s).le (Real.exp_pos _).le) hG.le
  set m := ∑ s, p s * (-δ * x s) with hm
  have hGv : G π δ R v = G π δ R u * ∑ s, p s * Real.exp (-δ * x s) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    have e1 : pw δ (W R v s) = pw δ (W R u s) * Real.exp (-δ * x s) := by
      unfold pw
      rw [← Real.exp_add]
      congr 1
      simp only [hx]
      rw [Real.log_div (hv s).ne' (hu s).ne']
      ring
    rw [e1]
    simp only [hp]
    field_simp
  have hexp : Real.exp m ≤ ∑ s, p s * Real.exp (-δ * x s) := by
    have h1 : ∀ s, p s * Real.exp m * (1 + (-δ * x s - m)) ≤ p s * Real.exp (-δ * x s) :=
      fun s => by
        have h2 := Real.add_one_le_exp (-δ * x s - m)
        have h3 := mul_le_mul_of_nonneg_left h2 (mul_nonneg (hp0 s) (Real.exp_pos m).le)
        have h4 : p s * Real.exp m * Real.exp (-δ * x s - m) = p s * Real.exp (-δ * x s) := by
          rw [mul_assoc, ← Real.exp_add]
          congr 2
          ring
        rw [h4] at h3
        linarith
    have h5 := Finset.sum_le_sum fun s (_ : s ∈ Finset.univ) => h1 s
    have h6 : ∑ s, p s * Real.exp m * (1 + (-δ * x s - m)) = Real.exp m := by
      have e : ∀ s, p s * Real.exp m * (1 + (-δ * x s - m))
          = Real.exp m * (p s + p s * (-δ * x s) - p s * m) := fun s => by ring
      simp only [e, ← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_add_distrib,
        ← Finset.sum_mul, hp1]
      rw [← hm]
      ring
    rw [h6] at h5
    exact h5
  have hlog : Real.log (G π δ R u) + m ≤ Real.log (G π δ R v) := by
    rw [hGv, Real.log_mul hG.ne' (lt_of_lt_of_le (Real.exp_pos m) hexp).ne']
    have := (Real.le_log_iff_exp_le (lt_of_lt_of_le (Real.exp_pos m) hexp)).2 hexp
    linarith
  have hm2 : m = -δ * ∑ s, p s * x s := by
    rw [hm, Finset.mul_sum]
    exact Finset.sum_congr rfl fun s _ => by ring
  have h7 : logU π δ R v ≤ logU π δ R u + ∑ s, p s * x s := by
    have h8 := mul_le_mul_of_nonneg_left hlog (one_div_pos.2 hδ).le
    have h9 : 1 / δ * (Real.log (G π δ R u) + m)
        = 1 / δ * Real.log (G π δ R u) - ∑ s, p s * x s := by
      rw [hm2]; field_simp; ring
    rw [h9] at h8
    unfold logU
    linarith
  have h10 : gap π δ R u v
      = (∑ s, kw π δ R u s * W R v s) / G π δ R u - 1 - ∑ s, p s * x s := by
    have e : ∀ s, p s * (W R v s / W R u s - 1 - x s)
        = kw π δ R u s * W R v s / G π δ R u - p s - p s * x s := fun s => by
      have := (hu s).ne'
      simp only [hp]
      unfold kw
      field_simp
    unfold gap
    change ∑ s, p s * (W R v s / W R u s - 1 - x s) = _
    simp only [e, Finset.sum_sub_distrib, hp1, ← Finset.sum_div]
  rw [h10]
  linarith

/-- Kuhn–Tucker conditions of the household. -/
structure Kkt (π : Sx → ℝ) (δ : ℝ) (R : Sx → J → ℝ) (S : ℝ) (q u : J → ℝ) : Prop where
  nonneg : ∀ j, 0 ≤ u j
  budget : ∑ j, q j * u j = S
  wpos : ∀ s, 0 < W R u s
  foc_le : ∀ j, mrs π δ R S u j ≤ q j
  foc_eq : ∀ j, 0 < u j → mrs π δ R S u j = q j

theorem kkt_gap {π : Sx → ℝ} (hπ : ∀ s, 0 < π s) (hπ1 : ∑ s, π s = 1) {δ : ℝ} (hδ : 0 < δ)
    {R : Sx → J → ℝ} {S : ℝ} (hS : 0 < S) {q u v : J → ℝ} (hk : Kkt π δ R S q u)
    (hv : ∀ j, 0 ≤ v j) (hWv : ∀ s, 0 < W R v s) :
    S * (logU π δ R v + gap π δ R u v - logU π δ R u) ≤ ∑ j, q j * v j - S := by
  have h1 := mul_le_mul_of_nonneg_left (grad hπ hπ1 hδ hk.wpos hWv) hS.le
  have h2 : ∑ j, mrs π δ R S u j * v j ≤ ∑ j, q j * v j :=
    Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (hk.foc_le j) (hv j)
  rw [mrs_dot] at h2
  have e : S * ((∑ s, kw π δ R u s * W R v s) / G π δ R u)
      = S / G π δ R u * ∑ s, kw π δ R u s * W R v s := by ring
  have h3 : S * (logU π δ R u + (∑ s, kw π δ R u s * W R v s) / G π δ R u - 1)
      = S * logU π δ R u + S * ((∑ s, kw π δ R u s * W R v s) / G π δ R u) - S := by ring
  rw [h3, e] at h1
  linarith

/-- (ii) Optimality. -/
theorem crra_optimal {π : Sx → ℝ} (hπ : ∀ s, 0 < π s) (hπ1 : ∑ s, π s = 1) {δ : ℝ} (hδ : 0 < δ)
    {R : Sx → J → ℝ} {S : ℝ} (hS : 0 < S) {q u v : J → ℝ} (hk : Kkt π δ R S q u)
    (hv : ∀ j, 0 ≤ v j) (hWv : ∀ s, 0 < W R v s) (hb : ∑ j, q j * v j ≤ S) :
    G π δ R u ≤ G π δ R v := by
  have h1 := kkt_gap hπ hπ1 hδ hS hk hv hWv
  have h2 : 0 ≤ gap π δ R u v :=
    Finset.sum_nonneg fun s _ => gap_term_nonneg hπ hπ1 δ hk.wpos hWv s
  have h3 : logU π δ R v + gap π δ R u v - logU π δ R u ≤ 0 := by
    by_contra hc
    have := mul_pos hS (not_le.1 hc)
    linarith
  have h4 : logU π δ R v ≤ logU π δ R u := by linarith
  unfold logU at h4
  have h5 : Real.log (G π δ R u) ≤ Real.log (G π δ R v) := by
    have hd := one_div_pos.2 hδ
    by_contra hc
    have := mul_lt_mul_of_pos_left (not_le.1 hc) hd
    linarith
  exact (Real.log_le_log_iff (G_pos hπ hπ1 δ R u) (G_pos hπ hπ1 δ R v)).1 h5

/-- The planner's objective. -/
def Psi (θ c : J → ℝ) (π : Hh → Sx → ℝ) (δ : Hh → ℝ) (R : Sx → J → ℝ) (S : Hh → ℝ)
    (u : Hh → J → ℝ) : ℝ :=
  ∑ h, S h * logU (π h) (δ h) R (u h) - costs θ c u

theorem logU_le {π : Sx → ℝ} (hπ : ∀ s, 0 < π s) (hπ1 : ∑ s, π s = 1) {δ : ℝ} (hδ : 0 < δ)
    {R : Sx → J → ℝ} {u : J → ℝ} (hu : ∀ s, 0 < W R u s) {M : ℝ} (hM : ∀ s, W R u s ≤ M) :
    logU π δ R u ≤ Real.log M := by
  have h1 : Real.exp (-δ * Real.log M) ≤ G π δ R u := by
    have h2 : ∑ s, π s * Real.exp (-δ * Real.log M) ≤ G π δ R u := by
      refine Finset.sum_le_sum fun s _ => mul_le_mul_of_nonneg_left ?_ (hπ s).le
      refine Real.exp_le_exp.2 ?_
      have := mul_le_mul_of_nonneg_left (Real.log_le_log (hu s) (hM s)) hδ.le
      linarith
    rwa [← Finset.sum_mul, hπ1, one_mul] at h2
  have h3 := (Real.le_log_iff_exp_le (G_pos hπ hπ1 δ R u)).2 h1
  have h4 := mul_le_mul_of_nonneg_left h3 (one_div_pos.2 hδ).le
  have h5 : 1 / δ * (-δ * Real.log M) = -Real.log M := by field_simp
  rw [h5] at h4
  unfold logU
  linarith

theorem logU_le_state {π : Sx → ℝ} (hπ : ∀ s, 0 < π s) {δ : ℝ} (hδ : 0 < δ)
    (R : Sx → J → ℝ) (u : J → ℝ) (s : Sx) :
    logU π δ R u ≤ Real.log (W R u s) - Real.log (π s) / δ := by
  have h1 : π s * pw δ (W R u s) ≤ G π δ R u :=
    Finset.single_le_sum (f := fun s => π s * pw δ (W R u s))
      (fun t _ => mul_nonneg (hπ t).le (Real.exp_pos _).le) (Finset.mem_univ s)
  have h2 := Real.log_le_log (mul_pos (hπ s) (Real.exp_pos _)) h1
  rw [Real.log_mul (hπ s).ne' (Real.exp_pos _).ne'] at h2
  rw [Real.log_exp] at h2
  have h3 := mul_le_mul_of_nonneg_left h2 (one_div_pos.2 hδ).le
  have h4 : 1 / δ * (Real.log (π s) + -δ * Real.log (W R u s))
      = Real.log (π s) / δ - Real.log (W R u s) := by field_simp; ring
  rw [h4] at h3
  unfold logU
  linarith

/-- Wealth floor. -/
def flr (π : Hh → Sx → ℝ) (δ : Hh → ℝ) (R : Sx → J → ℝ) (S : Hh → ℝ) (K : J → ℝ) (E : ℝ) (h : Hh)
    (s : Sx) : ℝ :=
  Real.exp (Real.log (Mb R K) - ((∑ h, S h) * Real.log (Mb R K) - E) / S h
    + Real.log (π h s) / δ h)

theorem wealth_floor {θ K c : J → ℝ} (hθ : ∀ j, 0 < θ j) (hc0 : ∀ j, 0 ≤ c j)
    (hK : ∀ j, 0 < K j) {π : Hh → Sx → ℝ} {δ : Hh → ℝ} {R : Sx → J → ℝ} {S : Hh → ℝ}
    (hS : ∀ h, 0 < S h) (hπ : ∀ h s, 0 < π h s) (hπ1 : ∀ h, ∑ s, π h s = 1) (hδ : ∀ h, 0 < δ h)
    (hR : ∀ s j, 0 ≤ R s j) {u : Hh → J → ℝ} (hf : Feas K u) (hW : ∀ h s, 0 < W R (u h) s)
    {E : ℝ} (hE : E ≤ Psi θ c π δ R S u) (h : Hh) (s : Sx) :
    flr π δ R S K E h s ≤ W R (u h) s := by
  set L := Real.log (Mb R K) with hL
  have hterm : ∀ h, 0 ≤ S h * (L - logU (π h) (δ h) R (u h)) := fun h =>
    mul_nonneg (hS h).le (sub_nonneg.2 (logU_le (hπ h) (hπ1 h) (hδ h) (hW h)
      (wealth_le hR hK hf h)))
  have hcost : 0 ≤ costs θ c u := Finset.sum_nonneg fun j _ =>
    add_nonneg (mul_nonneg (hc0 j) (Finset.sum_nonneg fun h _ => hf.1 h j))
      (div_nonneg (sq_nonneg _) (by have := hθ j; linarith))
  have h1 : S h * (L - logU (π h) (δ h) R (u h)) ≤ (∑ h, S h) * L - E := by
    have a1 := Finset.single_le_sum (f := fun h => S h * (L - logU (π h) (δ h) R (u h)))
      (fun k _ => hterm k) (Finset.mem_univ h)
    have e : ∑ h, S h * (L - logU (π h) (δ h) R (u h))
        = (∑ h, S h) * L - ∑ h, S h * logU (π h) (δ h) R (u h) := by
      simp only [mul_sub, Finset.sum_sub_distrib, Finset.sum_mul]
    rw [e] at a1
    unfold Psi at hE
    linarith
  have h2 : L - logU (π h) (δ h) R (u h) ≤ ((∑ h, S h) * L - E) / S h := by
    rw [le_div_iff₀ (hS h)]; linarith
  have h3 := logU_le_state (hπ h) (hδ h) R (u h) s
  calc flr π δ R S K E h s ≤ Real.exp (Real.log (W R (u h) s)) := by
        unfold flr; exact Real.exp_le_exp.2 (by rw [← hL]; linarith)
    _ = W R (u h) s := Real.exp_log (hW h s)

/-- (iii) The programme has a maximiser with positive state wealth. -/
theorem planner_exists [Nonempty Hh] {θ K c : J → ℝ} (hθ : ∀ j, 0 < θ j)
    (hc0 : ∀ j, 0 ≤ c j) (hK : ∀ j, 0 < K j) {π : Hh → Sx → ℝ} {δ : Hh → ℝ} {R : Sx → J → ℝ}
    {S : Hh → ℝ} (hS : ∀ h, 0 < S h) (hπ : ∀ h s, 0 < π h s) (hπ1 : ∀ h, ∑ s, π h s = 1)
    (hδ : ∀ h, 0 < δ h) (hR : ∀ s j, 0 ≤ R s j) (hcov : ∀ s, ∃ j, 0 < R s j) :
    ∃ u : Hh → J → ℝ, Feas K u ∧ (∀ h s, 0 < W R (u h) s) ∧
      ∀ v : Hh → J → ℝ, Feas K v → (∀ h s, 0 < W R (v h) s) →
        Psi θ c π δ R S v ≤ Psi θ c π δ R S u := by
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
  set E := Psi θ c π δ R S r with hE
  have hWc : ∀ h s, Continuous fun u : Hh → J → ℝ => W R (u h) s := fun h s => by
    unfold W; fun_prop
  set C : Set (Hh → J → ℝ) := {u | Feas K u ∧ ∀ h s, flr π δ R S K E h s ≤ W R (u h) s} with hC
  have hcl : IsClosed C := by
    have hCeq : C = ((⋂ h, ⋂ j, {u : Hh → J → ℝ | 0 ≤ u h j}) ∩
        ⋂ j, {u : Hh → J → ℝ | ∑ h, u h j ≤ K j}) ∩
        ⋂ h, ⋂ s, {u : Hh → J → ℝ | flr π δ R S K E h s ≤ W R (u h) s} := by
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
    ⟨hrf, wealth_floor hθ hc0 hK hS hπ hπ1 hδ hR hrf hrW le_rfl⟩
  have hcont : ContinuousOn (Psi θ c π δ R S) C := by
    have h0 : ∀ h, ContinuousOn (fun u : Hh → J → ℝ => G (π h) (δ h) R (u h)) C := fun h =>
      continuousOn_finsetSum _ fun s _ => continuousOn_const.mul
        (Real.continuous_exp.comp_continuousOn (continuousOn_const.mul
          ((hWc h s).continuousOn.log fun u hu => (hpos u hu h s).ne')))
    have h1 : ContinuousOn (fun u : Hh → J → ℝ => ∑ h, S h * logU (π h) (δ h) R (u h)) C :=
      continuousOn_finsetSum _ fun h _ => continuousOn_const.mul
        (continuousOn_const.mul ((h0 h).log fun u _ => (G_pos (hπ h) (hπ1 h) _ _ _).ne'))
    have h2 : Continuous (fun u : Hh → J → ℝ => ∑ j, (c j * (∑ h, u h j) +
        (∑ h, u h j) ^ 2 / (2 * θ j))) := by
      fun_prop
    exact h1.sub h2.continuousOn
  obtain ⟨u, huC, hmax⟩ := hcpt.exists_isMaxOn ⟨r, hmem⟩ hcont
  refine ⟨u, huC.1, hpos u huC, fun v hv hW => ?_⟩
  by_cases hge : E ≤ Psi θ c π δ R S v
  · exact hmax ⟨hv, wealth_floor hθ hc0 hK hS hπ hπ1 hδ hR hv hW hge⟩
  · push Not at hge
    exact le_trans hge.le (hmax hmem)

/-- (iii) The variational inequality at the optimum. -/
theorem planner_vi {θ K c : J → ℝ} (hθ : ∀ j, 0 < θ j)
    {π : Hh → Sx → ℝ} {δ : Hh → ℝ} {R : Sx → J → ℝ} {S : Hh → ℝ} (hπ : ∀ h s, 0 < π h s)
    (hπ1 : ∀ h, ∑ s, π h s = 1) (hδ : ∀ h, δ h ≠ 0) (hR : ∀ s j, 0 ≤ R s j)
    {u : Hh → J → ℝ} (hf : Feas K u) (hW : ∀ h s, 0 < W R (u h) s)
    (hopt : ∀ v : Hh → J → ℝ, Feas K v → (∀ h s, 0 < W R (v h) s) →
      Psi θ c π δ R S v ≤ Psi θ c π δ R S u)
    {v : Hh → J → ℝ} (hv : Feas K v) :
    ∑ j, ∑ h, (mrs (π h) (δ h) R (S h) (u h) j - (c j + (∑ k, u k j) / θ j))
      * (v h j - u h j) ≤ 0 := by
  set X : J → ℝ := fun j => ∑ h, u h j with hX
  set D : J → ℝ := fun j => ∑ h, (v h j - u h j) with hD
  set d : Hh → Sx → ℝ := fun h s => W R (v h) s - W R (u h) s with hd
  set p : ℝ → Hh → J → ℝ := fun t h j => u h j + t * (v h j - u h j) with hp
  have hWp : ∀ t h s, W R (p t h) s = W R (u h) s + t * d h s := fun t h s =>
    W_seg R (u h) (v h) t s
  have hXp : ∀ t j, ∑ h, p t h j = X j + t * D j := fun t j => by
    simp only [hp, hX, hD, Finset.sum_add_distrib, ← Finset.mul_sum]
  set g : ℝ → ℝ := fun t => (∑ h, S h * (-(1 / δ h) * Real.log (∑ s, π h s *
      Real.exp (-δ h * Real.log (W R (u h) s + t * d h s)))))
    - ∑ j, (c j * (X j + t * D j) + (X j + t * D j) ^ 2 / (2 * θ j)) with hgdef
  have hg : ∀ t, Psi θ c π δ R S (p t) = g t := fun t => by
    simp only [Psi, logU, G, pw, costs, hWp, hXp, hgdef]
  have hg0 : g 0 = Psi θ c π δ R S u := by
    simp only [hgdef, zero_mul, add_zero, Psi, logU, G, pw, costs, hX]
  have hder : HasDerivAt g ((∑ h, S h * (-(1 / δ h) * ((∑ s, π h s *
      (pw (δ h) (W R (u h) s) * (-δ h * (d h s / W R (u h) s)))) / G (π h) (δ h) R (u h))))
      - ∑ j, (c j * D j + X j * D j / θ j)) 0 := by
    refine HasDerivAt.sub (HasDerivAt.fun_sum fun h _ => HasDerivAt.const_mul _
      (HasDerivAt.const_mul _ ?_)) (HasDerivAt.fun_sum fun j _ => ?_)
    · have hs : ∀ s, HasDerivAt (fun t : ℝ => π h s *
          Real.exp (-δ h * Real.log (W R (u h) s + t * d h s)))
          (π h s * (pw (δ h) (W R (u h) s) * (-δ h * (d h s / W R (u h) s)))) 0 := fun s => by
        have h1 : HasDerivAt (fun t : ℝ => W R (u h) s + t * d h s) (d h s) 0 := by
          simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (d h s)).const_add (W R (u h) s)
        have h2 := (((h1.log (by simp only [zero_mul, add_zero]; exact (hW h s).ne')).const_mul
          (-δ h)).exp).const_mul (π h s)
        simp only [zero_mul, add_zero] at h2
        exact h2
      have h3 := HasDerivAt.fun_sum (u := Finset.univ) fun s _ => hs s
      have hGp := G_pos (hπ h) (hπ1 h) (δ h) R (u h)
      have e0 : (∑ s, π h s * Real.exp (-δ h * Real.log (W R (u h) s + 0 * d h s)))
          = G (π h) (δ h) R (u h) := by simp only [zero_mul, add_zero, G, pw]
      have h4 := h3.log (by rw [e0]; exact hGp.ne')
      rw [e0] at h4
      exact h4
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
  have e1 : ∀ h, S h * (-(1 / δ h) * ((∑ s, π h s *
      (pw (δ h) (W R (u h) s) * (-δ h * (d h s / W R (u h) s)))) / G (π h) (δ h) R (u h)))
      = ∑ j, mrs (π h) (δ h) R (S h) (u h) j * (v h j - u h j) := fun h => by
    rw [mrs_dot]
    have e2 : ∀ s, π h s * (pw (δ h) (W R (u h) s) * (-δ h * (d h s / W R (u h) s)))
        = -δ h * (kw (π h) (δ h) R (u h) s * W R (fun j => v h j - u h j) s) := fun s => by
      have e3 : d h s = W R (fun j => v h j - u h j) s := by
        simp only [hd, W, mul_sub, Finset.sum_sub_distrib]
      rw [← e3]
      unfold kw
      ring
    simp only [e2, ← Finset.mul_sum]
    have := hδ h
    have := (G_pos (hπ h) (hπ1 h) (δ h) R (u h)).ne'
    field_simp
  have e4 : ∑ j, ∑ h, (mrs (π h) (δ h) R (S h) (u h) j - (c j + X j / θ j)) * (v h j - u h j)
      = (∑ h, S h * (-(1 / δ h) * ((∑ s, π h s *
        (pw (δ h) (W R (u h) s) * (-δ h * (d h s / W R (u h) s)))) / G (π h) (δ h) R (u h))))
        - ∑ j, (c j * D j + X j * D j / θ j) := by
    simp only [e1]
    rw [Finset.sum_comm (s := (Finset.univ : Finset Hh)), ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [sub_mul, Finset.sum_sub_distrib, hD, ← Finset.mul_sum]
    ring
  rw [e4]; exact hD0

/-- Equilibrium. -/
structure CEq (θ K c : J → ℝ) (π : Hh → Sx → ℝ) (δ : Hh → ℝ) (R : Sx → J → ℝ) (S : Hh → ℝ)
    (q : J → ℝ) (u : Hh → J → ℝ) : Prop where
  price_pos : ∀ j, 0 < q j
  kkt : ∀ h, Kkt (π h) (δ h) R (S h) q (u h)
  clears : ∀ j, ∑ h, u h j = supplyC (θ j) (K j) (c j) (q j)

/-- An allocation with positive state wealth satisfying the variational inequality is an equilibrium allocation. -/
theorem of_vi [Nonempty Hh] {θ K c : J → ℝ} (hθ : ∀ j, 0 < θ j)
    (hK : ∀ j, 0 < K j) {π : Hh → Sx → ℝ} {δ : Hh → ℝ} {R : Sx → J → ℝ} {S : Hh → ℝ}
    (hS : ∀ h, 0 < S h) (hπ : ∀ h s, 0 < π h s) (hπ1 : ∀ h, ∑ s, π h s = 1)
    (hR : ∀ s j, 0 ≤ R s j) (hpay : ∀ j, ∃ s, 0 < R s j) {u : Hh → J → ℝ} (hf : Feas K u)
    (hW : ∀ h s, 0 < W R (u h) s)
    (hvi : ∀ v : Hh → J → ℝ, Feas K v →
      ∑ j, ∑ h, (mrs (π h) (δ h) R (S h) (u h) j - (c j + (∑ k, u k j) / θ j))
        * (v h j - u h j) ≤ 0) : ∃ q, CEq θ K c π δ R S q u := by
  have hres : ∀ h j, 0 < mrs (π h) (δ h) R (S h) (u h) j := fun h j => by
    obtain ⟨s, hs⟩ := hpay j
    unfold mrs
    have hkw : ∀ t, 0 < kw (π h) (δ h) R (u h) t := fun t =>
      mul_pos (hπ h t) (div_pos (Real.exp_pos _) (hW h t))
    exact mul_pos (div_pos (hS h) (G_pos (hπ h) (hπ1 h) _ _ _))
      (Finset.sum_pos' (fun t _ => mul_nonneg (hkw t).le (hR t j))
        ⟨s, Finset.mem_univ s, mul_pos (hkw s) hs⟩)
  have hcol : ∀ j, ∃ q, 0 < q ∧ (∀ h, mrs (π h) (δ h) R (S h) (u h) j ≤ q) ∧
      (∀ h, 0 < u h j → mrs (π h) (δ h) R (S h) (u h) j = q) ∧
      ∑ h, u h j = supplyC (θ j) (K j) (c j) q := by
    intro j
    refine column (hθ j) (hK j) (fun h => hres h j) (fun h => hf.1 h j) (hf.2 j)
      fun y hy hyK => ?_
    have hv : Feas K (fun h k => if k = j then y h else u h k) := by
      refine ⟨fun h k => ?_, fun k => ?_⟩
      · by_cases hk : k = j
        · simp only [hk, ite_true]; exact hy h
        · simp only [hk, ite_false]; exact hf.1 h k
      · by_cases hk : k = j
        · subst hk; simpa using hyK
        · simp only [hk, ite_false]; exact hf.2 k
    have h1 := hvi _ hv
    rw [Finset.sum_eq_single j] at h1
    · simpa using h1
    · intro k _ hk
      exact Finset.sum_eq_zero fun h _ => by simp [hk]
    · intro hj; exact absurd (Finset.mem_univ j) hj
  choose q hq0 hqle hqeq hqcl using hcol
  refine ⟨q, hq0, fun h => ⟨hf.1 h, ?_, hW h, fun j => hqle j h, fun j => hqeq j h⟩, hqcl⟩
  rw [← mrs_budget (hπ h) (hπ1 h) (δ h) (S h) (hW h)]
  refine Finset.sum_congr rfl fun j _ => ?_
  rcases eq_or_lt_of_le (hf.1 h j) with h0 | h0
  · rw [← h0]; ring
  · rw [hqeq j h h0]

/-- A maximiser with positive state wealth is an equilibrium allocation. -/
theorem of_planner [Nonempty Hh] {θ K c : J → ℝ} (hθ : ∀ j, 0 < θ j)
    (hK : ∀ j, 0 < K j) {π : Hh → Sx → ℝ} {δ : Hh → ℝ} {R : Sx → J → ℝ} {S : Hh → ℝ}
    (hS : ∀ h, 0 < S h) (hπ : ∀ h s, 0 < π h s) (hπ1 : ∀ h, ∑ s, π h s = 1) (hδ : ∀ h, δ h ≠ 0)
    (hR : ∀ s j, 0 ≤ R s j) (hpay : ∀ j, ∃ s, 0 < R s j) {u : Hh → J → ℝ} (hf : Feas K u)
    (hW : ∀ h s, 0 < W R (u h) s)
    (hopt : ∀ v : Hh → J → ℝ, Feas K v → (∀ h s, 0 < W R (v h) s) →
      Psi θ c π δ R S v ≤ Psi θ c π δ R S u) : ∃ q, CEq θ K c π δ R S q u :=
  of_vi hθ hK hS hπ hπ1 hR hpay hf hW fun _ hv => planner_vi hθ hπ hπ1 hδ hR hf hW hopt hv

/-- (iv) Existence. -/
theorem crra_exists [Nonempty Hh] {θ K c : J → ℝ} (hθ : ∀ j, 0 < θ j) (hc0 : ∀ j, 0 ≤ c j)
    (hK : ∀ j, 0 < K j) {π : Hh → Sx → ℝ} {δ : Hh → ℝ} {R : Sx → J → ℝ} {S : Hh → ℝ}
    (hS : ∀ h, 0 < S h) (hπ : ∀ h s, 0 < π h s) (hπ1 : ∀ h, ∑ s, π h s = 1) (hδ : ∀ h, 0 < δ h)
    (hR : ∀ s j, 0 ≤ R s j) (hcov : ∀ s, ∃ j, 0 < R s j) (hpay : ∀ j, ∃ s, 0 < R s j) :
    ∃ q u, CEq θ K c π δ R S q u := by
  obtain ⟨u, hf, hW, hopt⟩ := planner_exists hθ hc0 hK hS hπ hπ1 hδ hR hcov
  obtain ⟨q, e⟩ := of_planner hθ hK hS hπ hπ1 (fun h => (hδ h).ne') hR hpay hf hW hopt
  exact ⟨q, u, e⟩

/-- One household: the law of demand and its equality case. -/
theorem house {π : Sx → ℝ} (hπ : ∀ s, 0 < π s) (hπ1 : ∑ s, π s = 1) {δ : ℝ} (hδ : 0 < δ)
    {R : Sx → J → ℝ} {S : ℝ} (hS : 0 < S) {q q' u u' : J → ℝ} (hk : Kkt π δ R S q u)
    (hk' : Kkt π δ R S q' u') :
    ∑ j, (u j - u' j) * (q j - q' j) ≤ 0 ∧
    (∑ j, (u j - u' j) * (q j - q' j) = 0 → ∀ s, W R u s = W R u' s) := by
  have hE : ∑ j, (u j - u' j) * (q j - q' j)
      = 2 * S - (∑ j, q j * u' j) - (∑ j, q' j * u j) := by
    have e : ∀ j, (u j - u' j) * (q j - q' j)
        = q j * u j + q' j * u' j - q j * u' j - q' j * u j := fun j => by ring
    simp only [e, Finset.sum_sub_distrib, Finset.sum_add_distrib, hk.budget, hk'.budget]
    ring
  have a1 := kkt_gap hπ hπ1 hδ hS hk hk'.nonneg hk'.wpos
  have a2 := kkt_gap hπ hπ1 hδ hS hk' hk.nonneg hk.wpos
  have g1 : 0 ≤ gap π δ R u u' :=
    Finset.sum_nonneg fun s _ => gap_term_nonneg hπ hπ1 δ hk.wpos hk'.wpos s
  have g2 : 0 ≤ gap π δ R u' u :=
    Finset.sum_nonneg fun s _ => gap_term_nonneg hπ hπ1 δ hk'.wpos hk.wpos s
  have hsum : S * (gap π δ R u u' + gap π δ R u' u)
      ≤ (∑ j, q j * u' j) + (∑ j, q' j * u j) - 2 * S := by linarith
  have hnn := mul_nonneg hS.le (add_nonneg g1 g2)
  refine ⟨by rw [hE]; linarith, fun hz s => ?_⟩
  rw [hE] at hz
  have h0 : S * (gap π δ R u u' + gap π δ R u' u) = 0 := le_antisymm (by linarith) hnn
  have h1 : gap π δ R u u' = 0 := by
    have := (mul_eq_zero.1 h0).resolve_left hS.ne'
    linarith
  have h2 := (Finset.sum_eq_zero_iff_of_nonneg fun s _ =>
    gap_term_nonneg hπ hπ1 δ hk.wpos hk'.wpos s).1 h1 s (Finset.mem_univ s)
  have hw : π s * pw δ (W R u s) / G π δ R u ≠ 0 :=
    (div_pos (mul_pos (hπ s) (Real.exp_pos _)) (G_pos hπ hπ1 δ R u)).ne'
  have h3 := (mul_eq_zero.1 h2).resolve_left hw
  have h4 : W R u' s / W R u s = 1 := by
    by_contra hne
    linarith [Real.log_lt_sub_one_of_pos (div_pos (hk'.wpos s) (hk.wpos s)) hne]
  exact ((div_eq_one_iff_eq (hk.wpos s).ne').1 h4).symm

/-- Uniqueness from the households' law of demand. -/
theorem unique_of_house {θ K c : J → ℝ} (hθ : ∀ j, 0 < θ j)
    {π : Hh → Sx → ℝ} {δ : Hh → ℝ} {R : Sx → J → ℝ} {S : Hh → ℝ} {q q' : J → ℝ}
    {u u' : Hh → J → ℝ} (e1 : CEq θ K c π δ R S q u) (e2 : CEq θ K c π δ R S q' u')
    (hh : ∀ h, ∑ j, (u h j - u' h j) * (q j - q' j) ≤ 0 ∧
      (∑ j, (u h j - u' h j) * (q j - q' j) = 0 → ∀ s, W R (u h) s = W R (u' h) s)) :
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
  have hle : ∀ h, E h ≤ 0 := fun h => (hh h).1
  have he0 : ∑ h, E h = 0 := le_antisymm (Finset.sum_nonpos fun h _ => hle h) (hsum ▸ hsup)
  have heach := (Finset.sum_eq_zero_iff_of_nonpos fun h _ => hle h).1 he0
  have hW : ∀ h s, W R (u h) s = W R (u' h) s := fun h =>
    (hh h).2 (heach h (Finset.mem_univ _))
  have hres : ∀ h j, mrs (π h) (δ h) R (S h) (u h) j = mrs (π h) (δ h) R (S h) (u' h) j :=
    fun h j => by unfold mrs G kw; simp only [hW h]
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
    rw [← (e1.kkt h).foc_eq j hh, hres h j]
    exact (e2.kkt h).foc_le j
  · obtain ⟨h, hh⟩ := holder (hX j ▸ hj)
    rw [← (e2.kkt h).foc_eq j hh, ← hres h j]
    exact (e1.kkt h).foc_le j

/-- (v) Uniqueness. -/
theorem crra_unique {θ K c : J → ℝ} (hθ : ∀ j, 0 < θ j)
    {π : Hh → Sx → ℝ} {δ : Hh → ℝ} {R : Sx → J → ℝ} {S : Hh → ℝ} (hS : ∀ h, 0 < S h)
    (hπ : ∀ h s, 0 < π h s) (hπ1 : ∀ h, ∑ s, π h s = 1) (hδ : ∀ h, 0 < δ h) {q q' : J → ℝ}
    {u u' : Hh → J → ℝ} (e1 : CEq θ K c π δ R S q u) (e2 : CEq θ K c π δ R S q' u') :
    (∀ h s, W R (u h) s = W R (u' h) s) ∧ (∀ j, ∑ h, u h j = ∑ h, u' h j) ∧
      ∀ j, 0 < ∑ h, u h j → q j = q' j :=
  unique_of_house hθ e1 e2 fun h =>
    house (hπ h) (hπ1 h) (hδ h) (hS h) (e1.kkt h) (e2.kkt h)

end CrraOverlap

end

#print axioms CrraOverlap.pw_rpow
#print axioms CrraOverlap.mrs_budget
#print axioms CrraOverlap.grad
#print axioms CrraOverlap.crra_optimal
#print axioms CrraOverlap.wealth_floor
#print axioms CrraOverlap.planner_exists
#print axioms CrraOverlap.planner_vi
#print axioms CrraOverlap.crra_exists
#print axioms CrraOverlap.house
#print axioms CrraOverlap.crra_unique
