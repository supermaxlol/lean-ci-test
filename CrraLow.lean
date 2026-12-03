import CrraOverlap

/-! Stage 512 (draft): risk aversion below one.

Stage 504 covers constant relative risk aversion above one. Here household `h` has relative risk aversion
`1 − ε_h` with `0 < ε_h < 1`, so utility is `w^ε/ε` and is finite at zero wealth. The definitions are those of
stage 504 at `δ = −ε`.

(i) `grad_low`: the gradient bound, with a gap that vanishes only at equal state wealth.
(ii) `low_optimal`: portfolios satisfying the Kuhn–Tucker conditions maximise `Σ π W^ε` among affordable portfolios.
(iii) `programme`: the programme, posed on all feasible allocations with positive expected utility, has a maximiser.
(iv) `interior`: at a maximiser every household has positive wealth in every state. Marginal utility is
     unbounded at zero, and a small move towards an interior allocation costs only a multiple of its size.
(v) `low_exists`: an equilibrium exists.
(vi) `low_unique`: state wealth, capacities and prices of financed projects are unique.

Limits: one period. All households are below one here; mixing with those above one, and the cycle, are not covered. -/
noncomputable section
open scoped BigOperators
open scoped Classical

namespace CrraLow
open OverlapUniqueness OverlapHeteroExistence CrraOverlap

variable {Sx J Hh : Type*} [Fintype Sx] [Fintype J] [Fintype Hh]

theorem pw_low (ε : ℝ) {w : ℝ} (hw : 0 < w) : pw (-ε) w = w ^ ε := by
  rw [pw_rpow _ hw, neg_neg]

/-- The gap in the gradient bound. -/
def gapL (π : Sx → ℝ) (ε : ℝ) (R : Sx → J → ℝ) (u v : J → ℝ) : ℝ :=
  ∑ s, π s * pw (-ε) (W R u s) / G π (-ε) R u
    * ((1 + ε * (W R v s / W R u s - 1) - (W R v s / W R u s) ^ ε) / ε)

theorem term_nonneg {ε r : ℝ} (h0 : 0 < ε) (h1 : ε < 1) (hr : 0 < r) :
    0 ≤ (1 + ε * (r - 1) - r ^ ε) / ε := by
  have h := rpow_one_add_le_one_add_mul_self (s := r - 1) (by linarith) h0.le h1.le
  rw [add_sub_cancel] at h
  exact div_nonneg (by linarith) h0.le

theorem term_eq {ε r : ℝ} (h0 : 0 < ε) (h1 : ε < 1) (hr : 0 < r)
    (h : (1 + ε * (r - 1) - r ^ ε) / ε = 0) : r = 1 := by
  by_contra hne
  have h2 := rpow_one_add_lt_one_add_mul_self (s := r - 1) (by linarith)
    (sub_ne_zero.2 hne) h0 h1
  rw [add_sub_cancel] at h2
  have := div_pos (show 0 < 1 + ε * (r - 1) - r ^ ε by linarith) h0
  linarith

theorem gap_term {π : Sx → ℝ} (hπ : ∀ s, 0 < π s) (hπ1 : ∑ s, π s = 1) {ε : ℝ} (h0 : 0 < ε)
    (h1 : ε < 1) {R : Sx → J → ℝ} {u v : J → ℝ} (hu : ∀ s, 0 < W R u s) (hv : ∀ s, 0 < W R v s)
    (s : Sx) : 0 ≤ π s * pw (-ε) (W R u s) / G π (-ε) R u
    * ((1 + ε * (W R v s / W R u s - 1) - (W R v s / W R u s) ^ ε) / ε) :=
  mul_nonneg (div_nonneg (mul_nonneg (hπ s).le (Real.exp_pos _).le) (G_pos hπ hπ1 _ R u).le)
    (term_nonneg h0 h1 (div_pos (hv s) (hu s)))

/-- (i) The gradient bound. -/
theorem grad_low {π : Sx → ℝ} (hπ : ∀ s, 0 < π s) (hπ1 : ∑ s, π s = 1) {ε : ℝ} (h0 : 0 < ε)
    {R : Sx → J → ℝ} {u v : J → ℝ} (hu : ∀ s, 0 < W R u s) (hv : ∀ s, 0 < W R v s) :
    logU π (-ε) R v + gapL π ε R u v
      ≤ logU π (-ε) R u + (∑ s, kw π (-ε) R u s * W R v s) / G π (-ε) R u - 1 := by
  have hG := G_pos hπ hπ1 (-ε) R u
  set p : Sx → ℝ := fun s => π s * pw (-ε) (W R u s) / G π (-ε) R u with hp
  set r : Sx → ℝ := fun s => W R v s / W R u s with hr
  have hr0 : ∀ s, 0 < r s := fun s => div_pos (hv s) (hu s)
  have hp1 : ∑ s, p s = 1 := by
    simp only [hp, ← Finset.sum_div]
    exact div_self hG.ne'
  set M := ∑ s, p s * r s ^ ε with hM
  have hGv : G π (-ε) R v = G π (-ε) R u * M := by
    rw [hM, Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    have e1 : pw (-ε) (W R v s) = pw (-ε) (W R u s) * r s ^ ε := by
      rw [pw_low ε (hv s), pw_low ε (hu s), ← Real.mul_rpow (hu s).le (hr0 s).le]
      congr 1
      simp only [hr]
      rw [mul_div_cancel₀ _ (hu s).ne']
    rw [e1]
    simp only [hp]
    field_simp
  have hMpos : 0 < M := by
    have h1 := G_pos hπ hπ1 (-ε) R v
    rw [hGv] at h1
    exact (mul_pos_iff_of_pos_left hG).1 h1
  have hlog : Real.log (G π (-ε) R v) ≤ Real.log (G π (-ε) R u) + (M - 1) := by
    rw [hGv, Real.log_mul hG.ne' hMpos.ne']
    linarith [Real.log_le_sub_one_of_pos hMpos]
  have hU : ∀ x : J → ℝ, logU π (-ε) R x = 1 / ε * Real.log (G π (-ε) R x) := fun x => by
    unfold logU
    rw [div_neg, neg_neg]
  have h2 := mul_le_mul_of_nonneg_left hlog (one_div_pos.2 h0).le
  have h3 : gapL π ε R u v = 1 / ε * (1 - M)
      + (∑ s, kw π (-ε) R u s * W R v s) / G π (-ε) R u - 1 := by
    have e : ∀ s, p s * ((1 + ε * (r s - 1) - r s ^ ε) / ε)
        = 1 / ε * (p s - p s * r s ^ ε) + kw π (-ε) R u s * W R v s / G π (-ε) R u - p s :=
      fun s => by
        have hk : kw π (-ε) R u s * W R v s / G π (-ε) R u = p s * r s := by
          simp only [hp, hr]
          unfold kw
          ring
        rw [hk]
        have := h0.ne'
        field_simp
        ring
    unfold gapL
    change ∑ s, p s * ((1 + ε * (r s - 1) - r s ^ ε) / ε) = _
    simp only [e, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, hp1,
      ← Finset.sum_div]
    rw [← hM]
  rw [h3, hU v, hU u]
  rw [mul_add] at h2
  linarith [mul_sub (1 / ε) M 1, mul_sub (1 / ε) 1 M]

theorem kkt_gap_low {π : Sx → ℝ} (hπ : ∀ s, 0 < π s) (hπ1 : ∑ s, π s = 1) {ε : ℝ} (h0 : 0 < ε)
    {R : Sx → J → ℝ} {S : ℝ} (hS : 0 < S) {q u v : J → ℝ} (hk : Kkt π (-ε) R S q u)
    (hv : ∀ j, 0 ≤ v j) (hWv : ∀ s, 0 < W R v s) :
    S * (logU π (-ε) R v + gapL π ε R u v - logU π (-ε) R u) ≤ ∑ j, q j * v j - S := by
  have h1 := mul_le_mul_of_nonneg_left (grad_low hπ hπ1 h0 hk.wpos hWv) hS.le
  have h2 : ∑ j, mrs π (-ε) R S u j * v j ≤ ∑ j, q j * v j :=
    Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (hk.foc_le j) (hv j)
  rw [mrs_dot] at h2
  have e : S * ((∑ s, kw π (-ε) R u s * W R v s) / G π (-ε) R u)
      = S / G π (-ε) R u * ∑ s, kw π (-ε) R u s * W R v s := by ring
  have h3 : S * (logU π (-ε) R u + (∑ s, kw π (-ε) R u s * W R v s) / G π (-ε) R u - 1)
      = S * logU π (-ε) R u + S * ((∑ s, kw π (-ε) R u s * W R v s) / G π (-ε) R u) - S := by
    ring
  rw [h3, e] at h1
  linarith

/-- (ii) Optimality. -/
theorem low_optimal {π : Sx → ℝ} (hπ : ∀ s, 0 < π s) (hπ1 : ∑ s, π s = 1) {ε : ℝ} (h0 : 0 < ε)
    (h1 : ε < 1) {R : Sx → J → ℝ} {S : ℝ} (hS : 0 < S) {q u v : J → ℝ}
    (hk : Kkt π (-ε) R S q u) (hv : ∀ j, 0 ≤ v j) (hWv : ∀ s, 0 < W R v s)
    (hb : ∑ j, q j * v j ≤ S) :
    ∑ s, π s * W R v s ^ ε ≤ ∑ s, π s * W R u s ^ ε := by
  have a1 := kkt_gap_low hπ hπ1 h0 hS hk hv hWv
  have a2 : 0 ≤ gapL π ε R u v :=
    Finset.sum_nonneg fun s _ => gap_term hπ hπ1 h0 h1 hk.wpos hWv s
  have a3 : logU π (-ε) R v ≤ logU π (-ε) R u := by
    by_contra hc
    have := mul_pos hS (show 0 < logU π (-ε) R v + gapL π ε R u v - logU π (-ε) R u by
      linarith [not_le.1 hc])
    linarith
  unfold logU at a3
  rw [div_neg, neg_neg] at a3
  have a4 : Real.log (G π (-ε) R v) ≤ Real.log (G π (-ε) R u) :=
    le_of_mul_le_mul_left a3 (one_div_pos.2 h0)
  have a5 := (Real.log_le_log_iff (G_pos hπ hπ1 (-ε) R v) (G_pos hπ hπ1 (-ε) R u)).1 a4
  have e : ∀ x : J → ℝ, (∀ s, 0 < W R x s) → G π (-ε) R x = ∑ s, π s * W R x s ^ ε :=
    fun x hx => Finset.sum_congr rfl fun s _ => by rw [pw_low ε (hx s)]
  rwa [e v hWv, e u hk.wpos] at a5

/-- `Σ π W^ε`, defined at zero wealth. -/
def Ge (π : Sx → ℝ) (ε : ℝ) (R : Sx → J → ℝ) (u : J → ℝ) : ℝ := ∑ s, π s * W R u s ^ ε

theorem Ge_eq {π : Sx → ℝ} {ε : ℝ} {R : Sx → J → ℝ} {u : J → ℝ} (hu : ∀ s, 0 < W R u s) :
    Ge π ε R u = G π (-ε) R u :=
  Finset.sum_congr rfl fun s _ => by rw [pw_low ε (hu s)]

/-- The programme's objective. -/
def Obj (θ c : J → ℝ) (π : Hh → Sx → ℝ) (ε : Hh → ℝ) (R : Sx → J → ℝ) (S : Hh → ℝ)
    (u : Hh → J → ℝ) : ℝ :=
  ∑ h, S h * (1 / ε h * Real.log (Ge (π h) (ε h) R (u h))) - costs θ c u

theorem obj_eq {θ c : J → ℝ} {π : Hh → Sx → ℝ} {ε : Hh → ℝ} {R : Sx → J → ℝ} {S : Hh → ℝ}
    {u : Hh → J → ℝ} (hu : ∀ h s, 0 < W R (u h) s) :
    Obj θ c π ε R S u = Psi θ c π (fun h => -ε h) R S u := by
  unfold Obj Psi logU
  congr 1
  refine Finset.sum_congr rfl fun h _ => ?_
  rw [Ge_eq (hu h), div_neg, neg_neg]

theorem Ge_pos {π : Sx → ℝ} (hπ : ∀ s, 0 < π s) (hπ1 : ∑ s, π s = 1) {ε : ℝ} {R : Sx → J → ℝ}
    {u : J → ℝ} (hu : ∀ s, 0 < W R u s) : 0 < Ge π ε R u := by
  rw [Ge_eq hu]; exact G_pos hπ hπ1 _ R u

theorem costs_nonneg {θ K c : J → ℝ} (hθ : ∀ j, 0 < θ j) (hc0 : ∀ j, 0 ≤ c j)
    {u : Hh → J → ℝ} (hf : Feas K u) : 0 ≤ costs θ c u :=
  Finset.sum_nonneg fun j _ =>
    add_nonneg (mul_nonneg (hc0 j) (Finset.sum_nonneg fun h _ => hf.1 h j))
      (div_nonneg (sq_nonneg _) (by have := hθ j; linarith))

/-- The equal split of capacities. -/
def even (K : J → ℝ) : Hh → J → ℝ := fun _ j => K j / Fintype.card Hh

omit [Fintype J] in
theorem even_feas [Nonempty Hh] {K : J → ℝ} (hK : ∀ j, 0 < K j) :
    Feas K (even K : Hh → J → ℝ) := by
  have hc : (0 : ℝ) < Fintype.card Hh := by exact_mod_cast Fintype.card_pos
  refine ⟨fun h j => (div_pos (hK j) hc).le, fun j => le_of_eq ?_⟩
  simp only [even, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  field_simp

omit [Fintype Sx] in
theorem even_pos [Nonempty Hh] {K : J → ℝ} (hK : ∀ j, 0 < K j) {R : Sx → J → ℝ}
    (hR : ∀ s j, 0 ≤ R s j) (hcov : ∀ s, ∃ j, 0 < R s j) (h : Hh) (s : Sx) :
    0 < W R ((even K : Hh → J → ℝ) h) s := by
  have hc : (0 : ℝ) < Fintype.card Hh := by exact_mod_cast Fintype.card_pos
  obtain ⟨j, hj⟩ := hcov s
  exact Finset.sum_pos' (fun k _ => mul_nonneg (hR s k) (div_pos (hK k) hc).le)
    ⟨j, Finset.mem_univ j, mul_pos hj (div_pos (hK j) hc)⟩

/-- Lower bound on `Σ π W^ε` from the objective. -/
def gfl (ε : Hh → ℝ) (R : Sx → J → ℝ) (S : Hh → ℝ) (K : J → ℝ) (E : ℝ) (h : Hh) : ℝ :=
  Real.exp (ε h * (Real.log (Mb R K) - ((∑ h, S h) * Real.log (Mb R K) - E) / S h))

theorem ge_floor {θ K c : J → ℝ} (hθ : ∀ j, 0 < θ j) (hc0 : ∀ j, 0 ≤ c j)
    (hK : ∀ j, 0 < K j) {π : Hh → Sx → ℝ} {ε : Hh → ℝ} {R : Sx → J → ℝ} {S : Hh → ℝ}
    (hS : ∀ h, 0 < S h) (hπ : ∀ h s, 0 < π h s) (hπ1 : ∀ h, ∑ s, π h s = 1)
    (h0 : ∀ h, 0 < ε h) (hR : ∀ s j, 0 ≤ R s j) {u : Hh → J → ℝ} (hf : Feas K u)
    (hG : ∀ h, 0 < Ge (π h) (ε h) R (u h)) {E : ℝ} (hE : E ≤ Obj θ c π ε R S u) (h : Hh) :
    gfl ε R S K E h ≤ Ge (π h) (ε h) R (u h) := by
  set L := Real.log (Mb R K) with hL
  have hMb : 0 < Mb R K := by
    have : 0 ≤ ∑ s, ∑ j, R s j * K j :=
      Finset.sum_nonneg fun s _ => Finset.sum_nonneg fun j _ => mul_nonneg (hR s j) (hK j).le
    unfold Mb; linarith
  have hup : ∀ h, 1 / ε h * Real.log (Ge (π h) (ε h) R (u h)) ≤ L := fun h => by
    have a1 : Ge (π h) (ε h) R (u h) ≤ Mb R K ^ ε h := by
      calc Ge (π h) (ε h) R (u h) ≤ ∑ s, π h s * Mb R K ^ ε h :=
            Finset.sum_le_sum fun s _ => mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow (wealth_nonneg hR (hf.1 h) s) (wealth_le hR hK hf h s)
                (h0 h).le) (hπ h s).le
        _ = Mb R K ^ ε h := by rw [← Finset.sum_mul, hπ1 h, one_mul]
    have a2 := Real.log_le_log (hG h) a1
    rw [Real.log_rpow hMb] at a2
    rw [one_div, inv_mul_le_iff₀ (h0 h)]
    exact a2
  have hcost := costs_nonneg hθ hc0 hf
  have h1 : S h * (L - 1 / ε h * Real.log (Ge (π h) (ε h) R (u h))) ≤ (∑ h, S h) * L - E := by
    have a1 := Finset.single_le_sum
      (f := fun h => S h * (L - 1 / ε h * Real.log (Ge (π h) (ε h) R (u h))))
      (fun k _ => mul_nonneg (hS k).le (sub_nonneg.2 (hup k))) (Finset.mem_univ h)
    have e : ∑ h, S h * (L - 1 / ε h * Real.log (Ge (π h) (ε h) R (u h)))
        = (∑ h, S h) * L - ∑ h, S h * (1 / ε h * Real.log (Ge (π h) (ε h) R (u h))) := by
      simp only [mul_sub, Finset.sum_sub_distrib, Finset.sum_mul]
    rw [e] at a1
    unfold Obj at hE
    linarith
  have h2 : L - 1 / ε h * Real.log (Ge (π h) (ε h) R (u h)) ≤ ((∑ h, S h) * L - E) / S h := by
    rw [le_div_iff₀ (hS h)]; linarith
  have h3 : ε h * (L - ((∑ h, S h) * L - E) / S h) ≤ Real.log (Ge (π h) (ε h) R (u h)) := by
    have a1 : L - ((∑ h, S h) * L - E) / S h
        ≤ 1 / ε h * Real.log (Ge (π h) (ε h) R (u h)) := by linarith
    rw [one_div, le_inv_mul_iff₀ (h0 h)] at a1
    exact a1
  calc gfl ε R S K E h ≤ Real.exp (Real.log (Ge (π h) (ε h) R (u h))) := by
        unfold gfl; exact Real.exp_le_exp.2 h3
    _ = _ := Real.exp_log (hG h)

/-- (iii) The programme has a maximiser. -/
theorem programme [Nonempty Hh] {θ K c : J → ℝ} (hθ : ∀ j, 0 < θ j) (hc0 : ∀ j, 0 ≤ c j)
    (hK : ∀ j, 0 < K j) {π : Hh → Sx → ℝ} {ε : Hh → ℝ} {R : Sx → J → ℝ} {S : Hh → ℝ}
    (hS : ∀ h, 0 < S h) (hπ : ∀ h s, 0 < π h s) (hπ1 : ∀ h, ∑ s, π h s = 1)
    (h0 : ∀ h, 0 < ε h) (hR : ∀ s j, 0 ≤ R s j) (hcov : ∀ s, ∃ j, 0 < R s j) :
    ∃ u : Hh → J → ℝ, Feas K u ∧ (∀ h, 0 < Ge (π h) (ε h) R (u h)) ∧
      ∀ v : Hh → J → ℝ, Feas K v → (∀ h, 0 < Ge (π h) (ε h) R (v h)) →
        Obj θ c π ε R S v ≤ Obj θ c π ε R S u := by
  set r : Hh → J → ℝ := even K with hr
  have hrf : Feas K r := even_feas hK
  have hrG : ∀ h, 0 < Ge (π h) (ε h) R (r h) := fun h =>
    Ge_pos (hπ h) (hπ1 h) (even_pos hK hR hcov h)
  set E := Obj θ c π ε R S r with hE
  have hGc : ∀ h, Continuous fun u : Hh → J → ℝ => Ge (π h) (ε h) R (u h) := fun h => by
    unfold Ge
    refine continuous_finsetSum _ fun s _ => continuous_const.mul ?_
    have hWc : Continuous fun u : Hh → J → ℝ => W R (u h) s := by unfold W; fun_prop
    exact hWc.rpow_const fun _ => Or.inr (h0 h).le
  set C : Set (Hh → J → ℝ) := {u | Feas K u ∧ ∀ h, gfl ε R S K E h ≤ Ge (π h) (ε h) R (u h)}
    with hC
  have hcl : IsClosed C := by
    have hCeq : C = ((⋂ h, ⋂ j, {u : Hh → J → ℝ | 0 ≤ u h j}) ∩
        ⋂ j, {u : Hh → J → ℝ | ∑ h, u h j ≤ K j}) ∩
        ⋂ h, {u : Hh → J → ℝ | gfl ε R S K E h ≤ Ge (π h) (ε h) R (u h)} := by
      ext u
      simp only [hC, Feas, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter]
    rw [hCeq]
    exact ((isClosed_iInter fun h => isClosed_iInter fun j =>
      isClosed_le continuous_const (by fun_prop)).inter
      (isClosed_iInter fun j => isClosed_le (by fun_prop) continuous_const)).inter
      (isClosed_iInter fun h => isClosed_le continuous_const (hGc h))
  have hcpt : IsCompact C := by
    refine (isCompact_univ_pi fun _ : Hh => isCompact_univ_pi fun j : J =>
      isCompact_Icc (a := (0 : ℝ)) (b := K j)).of_isClosed_subset hcl fun u hu => ?_
    exact Set.mem_univ_pi.2 fun h => Set.mem_univ_pi.2 fun j => ⟨hu.1.1 h j, unit_le hu.1 h j⟩
  have hpos : ∀ u ∈ C, ∀ h, 0 < Ge (π h) (ε h) R (u h) := fun u hu h =>
    lt_of_lt_of_le (Real.exp_pos _) (hu.2 h)
  have hmem : r ∈ C := ⟨hrf, ge_floor hθ hc0 hK hS hπ hπ1 h0 hR hrf hrG le_rfl⟩
  have hcont : ContinuousOn (Obj θ c π ε R S) C := by
    have h1 : ContinuousOn (fun u : Hh → J → ℝ =>
        ∑ h, S h * (1 / ε h * Real.log (Ge (π h) (ε h) R (u h)))) C :=
      continuousOn_finsetSum _ fun h _ => continuousOn_const.mul
        (continuousOn_const.mul ((hGc h).continuousOn.log fun u hu => (hpos u hu h).ne'))
    have h2 : Continuous (fun u : Hh → J → ℝ => ∑ j, (c j * (∑ h, u h j) +
        (∑ h, u h j) ^ 2 / (2 * θ j))) := by
      fun_prop
    exact h1.sub h2.continuousOn
  obtain ⟨u, huC, hmax⟩ := hcpt.exists_isMaxOn ⟨r, hmem⟩ hcont
  refine ⟨u, huC.1, hpos u huC, fun v hv hG => ?_⟩
  by_cases hge : E ≤ Obj θ c π ε R S v
  · exact hmax ⟨hv, ge_floor hθ hc0 hK hS hπ hπ1 h0 hR hv hG hge⟩
  · push Not at hge
    exact le_trans hge.le (hmax hmem)

/-- A power below one beats a linear term near zero. -/
theorem small_step {a b ε : ℝ} (ha : 0 < a) (hb : 0 ≤ b) (h0 : 0 < ε) (h1 : ε < 1) :
    ∃ t : ℝ, 0 < t ∧ t ≤ 1 / 2 ∧ b * t < a * t ^ ε := by
  have hk : 0 < a / (b + 1) := div_pos ha (by linarith)
  have he : 0 < 1 - ε := by linarith
  set t := min (1 / 2) ((a / (b + 1)) ^ (1 / (1 - ε))) with ht
  have ht0 : 0 < t := lt_min (by norm_num) (Real.rpow_pos_of_pos hk _)
  refine ⟨t, ht0, min_le_left _ _, ?_⟩
  have h2 : t ^ (1 - ε) ≤ a / (b + 1) := by
    calc t ^ (1 - ε) ≤ ((a / (b + 1)) ^ (1 / (1 - ε))) ^ (1 - ε) :=
          Real.rpow_le_rpow ht0.le (min_le_right _ _) he.le
      _ = a / (b + 1) := by
          rw [← Real.rpow_mul hk.le, one_div_mul_cancel he.ne', Real.rpow_one]
  have h3 : t = t ^ ε * t ^ (1 - ε) := by
    rw [← Real.rpow_add ht0, show ε + (1 - ε) = 1 by ring, Real.rpow_one]
  have hp : 0 < t ^ ε := Real.rpow_pos_of_pos ht0 _
  have h4 : b * (a / (b + 1)) < a := by
    rw [mul_div_assoc', div_lt_iff₀ (by linarith)]; nlinarith
  calc b * t = t ^ ε * (b * t ^ (1 - ε)) := by nth_rewrite 1 [h3]; ring
    _ ≤ t ^ ε * (b * (a / (b + 1))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h2 hb) hp.le
    _ < t ^ ε * a := mul_lt_mul_of_pos_left h4 hp
    _ = a * t ^ ε := mul_comm _ _

theorem log_half {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1 / 2) : -(2 * t) ≤ Real.log (1 - t) := by
  have hp : 0 < 1 - t := by linarith
  have h2 := Real.one_sub_inv_le_log_of_pos hp
  have h3 : (1 - t)⁻¹ ≤ 1 + 2 * t := by
    rw [inv_le_iff_one_le_mul₀ hp]; nlinarith
  linarith

omit [Fintype Sx] in
theorem costs_move {θ K c : J → ℝ} (hθ : ∀ j, 0 < θ j) (hc0 : ∀ j, 0 ≤ c j)
    {u r : Hh → J → ℝ} (hf : Feas K u) {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) :
    costs θ c (fun h j => u h j + t * (r h j - u h j)) ≤ costs θ c u + t * costs θ c r := by
  have hj : ∀ j, (c j * (∑ h, (u h j + t * (r h j - u h j)))
      + (∑ h, (u h j + t * (r h j - u h j))) ^ 2 / (2 * θ j))
      ≤ (1 - t) * (c j * (∑ h, u h j) + (∑ h, u h j) ^ 2 / (2 * θ j))
        + t * (c j * (∑ h, r h j) + (∑ h, r h j) ^ 2 / (2 * θ j)) := fun j => by
    have e : ∑ h, (u h j + t * (r h j - u h j)) = (1 - t) * ∑ h, u h j + t * ∑ h, r h j := by
      simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib]
      ring
    rw [e]
    set X := ∑ h, u h j
    set Y := ∑ h, r h j
    have hsq : ((1 - t) * X + t * Y) ^ 2 ≤ (1 - t) * X ^ 2 + t * Y ^ 2 := by
      nlinarith [mul_nonneg (mul_nonneg h0 (sub_nonneg.2 h1)) (sq_nonneg (X - Y))]
    have h2 : ((1 - t) * X + t * Y) ^ 2 / (2 * θ j)
        ≤ ((1 - t) * X ^ 2 + t * Y ^ 2) / (2 * θ j) :=
      div_le_div_of_nonneg_right hsq (by have := hθ j; linarith)
    have e2 : ((1 - t) * X ^ 2 + t * Y ^ 2) / (2 * θ j)
        = (1 - t) * (X ^ 2 / (2 * θ j)) + t * (Y ^ 2 / (2 * θ j)) := by ring
    rw [e2] at h2
    linarith
  have hs := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) => hj j
  have e3 : ∑ j, ((1 - t) * (c j * (∑ h, u h j) + (∑ h, u h j) ^ 2 / (2 * θ j))
      + t * (c j * (∑ h, r h j) + (∑ h, r h j) ^ 2 / (2 * θ j)))
      = (1 - t) * costs θ c u + t * costs θ c r := by
    unfold costs; rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  rw [e3] at hs
  have hu := costs_nonneg hθ hc0 hf
  have h3 := mul_nonneg h0 hu
  exact le_trans hs (by nlinarith)

/-- (iv) At a maximiser state wealth is positive. -/
theorem interior [Nonempty Hh] {θ K c : J → ℝ} (hθ : ∀ j, 0 < θ j) (hc0 : ∀ j, 0 ≤ c j)
    (hK : ∀ j, 0 < K j) {π : Hh → Sx → ℝ} {ε : Hh → ℝ} {R : Sx → J → ℝ} {S : Hh → ℝ}
    (hS : ∀ h, 0 < S h) (hπ : ∀ h s, 0 < π h s) (hπ1 : ∀ h, ∑ s, π h s = 1)
    (h0 : ∀ h, 0 < ε h) (h1 : ∀ h, ε h < 1) (hR : ∀ s j, 0 ≤ R s j)
    (hcov : ∀ s, ∃ j, 0 < R s j) {u : Hh → J → ℝ} (hf : Feas K u)
    (hG : ∀ h, 0 < Ge (π h) (ε h) R (u h))
    (hopt : ∀ v : Hh → J → ℝ, Feas K v → (∀ h, 0 < Ge (π h) (ε h) R (v h)) →
      Obj θ c π ε R S v ≤ Obj θ c π ε R S u) (h : Hh) (s : Sx) : 0 < W R (u h) s := by
  by_contra hcon
  have hW0 : W R (u h) s = 0 := le_antisymm (not_lt.1 hcon) (wealth_nonneg hR (hf.1 h) s)
  set r : Hh → J → ℝ := even K with hr
  have hrf : Feas K r := even_feas hK
  have hrW : ∀ k x, 0 < W R (r k) x := even_pos hK hR hcov
  set w := W R (r h) s with hw
  set g := Ge (π h) (ε h) R (u h) with hg
  have hg0 : 0 < g := hG h
  set k := π h s * w ^ ε h / g with hk
  have hk0 : 0 < k :=
    div_pos (mul_pos (hπ h s) (Real.rpow_pos_of_pos (hrW h s) _)) hg0
  set a := S h * (1 / ε h * (k / (1 + k))) with ha
  have ha0 : 0 < a := mul_pos (hS h) (mul_pos (one_div_pos.2 (h0 h)) (div_pos hk0 (by linarith)))
  set b := 2 * (∑ h, S h) + costs θ c r with hb
  have hb0 : 0 ≤ b := add_nonneg (mul_nonneg two_pos.le (Finset.sum_nonneg fun h _ => (hS h).le))
    (costs_nonneg hθ hc0 hrf)
  obtain ⟨t, ht0, ht2, hlt⟩ := small_step ha0 hb0 (h0 h) (h1 h)
  have ht1 : 0 < 1 - t := by linarith
  set p : Hh → J → ℝ := fun h j => u h j + t * (r h j - u h j) with hp
  have hWp : ∀ m x, W R (p m) x = (1 - t) * W R (u m) x + t * W R (r m) x := fun m x => by
    have e : W R (p m) x = W R (u m) x + t * (W R (r m) x - W R (u m) x) :=
      W_seg R (u m) (r m) t x
    rw [e]; ring
  have hpf : Feas K p := by
    refine ⟨fun m j => ?_, fun j => ?_⟩
    · have e : p m j = (1 - t) * u m j + t * r m j := by simp only [hp]; ring
      rw [e]
      exact add_nonneg (mul_nonneg ht1.le (hf.1 m j)) (mul_nonneg ht0.le (hrf.1 m j))
    · have e : ∑ m, p m j = (1 - t) * ∑ m, u m j + t * ∑ m, r m j := by
        simp only [hp, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib]
        ring
      rw [e]
      have a1 := mul_le_mul_of_nonneg_left (hf.2 j) ht1.le
      have a2 := mul_le_mul_of_nonneg_left (hrf.2 j) ht0.le
      linarith
  have hpW : ∀ m x, 0 < W R (p m) x := fun m x => by
    rw [hWp]
    exact add_pos_of_nonneg_of_pos (mul_nonneg ht1.le (wealth_nonneg hR (hf.1 m) x))
      (mul_pos ht0 (hrW m x))
  have hpG : ∀ m, 0 < Ge (π m) (ε m) R (p m) := fun m => Ge_pos (hπ m) (hπ1 m) (hpW m)
  have hsh : 0 < (1 - t) ^ ε h := Real.rpow_pos_of_pos ht1 _
  -- every household loses at most `2t` in logs
  have hterm : ∀ m x, (1 - t) ^ ε m * (π m x * W R (u m) x ^ ε m)
      ≤ π m x * W R (p m) x ^ ε m := fun m x => by
    have hu := wealth_nonneg hR (hf.1 m) x
    have a1 : ((1 - t) * W R (u m) x) ^ ε m ≤ W R (p m) x ^ ε m :=
      Real.rpow_le_rpow (mul_nonneg ht1.le hu) (by
        rw [hWp]; linarith [mul_pos ht0 (hrW m x)]) (h0 m).le
    rw [Real.mul_rpow ht1.le hu] at a1
    have a2 := mul_le_mul_of_nonneg_left a1 (hπ m x).le
    calc (1 - t) ^ ε m * (π m x * W R (u m) x ^ ε m)
        = π m x * ((1 - t) ^ ε m * W R (u m) x ^ ε m) := by ring
      _ ≤ _ := a2
  have hlogm : ∀ m, -(2 * t) + 1 / ε m * Real.log (Ge (π m) (ε m) R (u m))
      ≤ 1 / ε m * Real.log (Ge (π m) (ε m) R (p m)) := fun m => by
    have a1 : (1 - t) ^ ε m * Ge (π m) (ε m) R (u m) ≤ Ge (π m) (ε m) R (p m) := by
      unfold Ge
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun x _ => hterm m x
    have a2 := Real.log_le_log (mul_pos (Real.rpow_pos_of_pos ht1 _) (hG m)) a1
    rw [Real.log_mul (Real.rpow_pos_of_pos ht1 _).ne' (hG m).ne', Real.log_rpow ht1] at a2
    have a3 := mul_le_mul_of_nonneg_left a2 (one_div_pos.2 (h0 m)).le
    have e : 1 / ε m * (ε m * Real.log (1 - t) + Real.log (Ge (π m) (ε m) R (u m)))
        = Real.log (1 - t) + 1 / ε m * Real.log (Ge (π m) (ε m) R (u m)) := by
      have := (h0 m).ne'; field_simp
    rw [e] at a3
    linarith [log_half ht0.le ht2]
  -- the household with zero wealth gains a power of `t`
  have hgain : -(2 * t) + 1 / ε h * Real.log g + 1 / ε h * (k / (1 + k)) * t ^ ε h
      ≤ 1 / ε h * Real.log (Ge (π h) (ε h) R (p h)) := by
    have htp : 0 < t ^ ε h := Real.rpow_pos_of_pos ht0 _
    have hle1 : (1 - t) ^ ε h ≤ 1 := Real.rpow_le_one ht1.le (by linarith) (h0 h).le
    have htle : t ^ ε h ≤ 1 := Real.rpow_le_one ht0.le (by linarith) (h0 h).le
    have b1 : (1 - t) ^ ε h * g + π h s * (t * w) ^ ε h ≤ Ge (π h) (ε h) R (p h) := by
      have c1 : ∀ x, (1 - t) ^ ε h * (π h x * W R (u h) x ^ ε h)
          + (if x = s then π h s * (t * w) ^ ε h else 0) ≤ π h x * W R (p h) x ^ ε h := fun x => by
        by_cases hx : x = s
        · subst hx
          rw [ite_eq_left rfl, hWp, hW0, Real.zero_rpow (h0 h).ne', mul_zero, mul_zero, mul_zero,
            zero_add, zero_add]
        · rw [ite_eq_right hx, add_zero]; exact hterm h x
      have c2 := Finset.sum_le_sum fun x (_ : x ∈ Finset.univ) => c1 x
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_ite_eq' Finset.univ s] at c2
      simp only [Finset.mem_univ, ite_true] at c2
      rw [hg]; unfold Ge; exact c2
    have b2 : (1 - t) ^ ε h * (g * (1 + k * t ^ ε h)) ≤ Ge (π h) (ε h) R (p h) := by
      refine le_trans ?_ b1
      rw [Real.mul_rpow ht0.le (hrW h s).le]
      have e : g * (1 + k * t ^ ε h) = g + π h s * w ^ ε h * t ^ ε h := by
        rw [hk]; field_simp
      rw [e, mul_add]
      have hnn : 0 ≤ π h s * w ^ ε h * t ^ ε h :=
        mul_nonneg (mul_nonneg (hπ h s).le (Real.rpow_pos_of_pos (hrW h s) _).le) htp.le
      have := mul_le_mul_of_nonneg_right hle1 hnn
      have e2 : π h s * (t ^ ε h * w ^ ε h) = 1 * (π h s * w ^ ε h * t ^ ε h) := by ring
      rw [e2]
      linarith
    have hx0 : 0 < k * t ^ ε h := mul_pos hk0 htp
    have b3 := Real.log_le_log (mul_pos hsh (mul_pos hg0 (by linarith))) b2
    rw [Real.log_mul hsh.ne' (mul_pos hg0 (by linarith)).ne', Real.log_rpow ht1,
      Real.log_mul hg0.ne' (by linarith)] at b3
    have b4 : k / (1 + k) * t ^ ε h ≤ Real.log (1 + k * t ^ ε h) := by
      have d1 := Real.one_sub_inv_le_log_of_pos (show 0 < 1 + k * t ^ ε h by linarith)
      have d2 : k / (1 + k) * t ^ ε h ≤ 1 - (1 + k * t ^ ε h)⁻¹ := by
        have e : 1 - (1 + k * t ^ ε h)⁻¹ = k * t ^ ε h / (1 + k * t ^ ε h) := by
          have : 1 + k * t ^ ε h ≠ 0 := by linarith
          field_simp
          ring
        rw [e, div_mul_eq_mul_div]
        refine div_le_div_of_nonneg_left hx0.le (by linarith) ?_
        have := mul_le_mul_of_nonneg_left htle hk0.le
        linarith
      linarith
    have b5 := mul_le_mul_of_nonneg_left (show ε h * Real.log (1 - t)
      + (Real.log g + k / (1 + k) * t ^ ε h) ≤ Real.log (Ge (π h) (ε h) R (p h)) by linarith)
      (one_div_pos.2 (h0 h)).le
    have e : 1 / ε h * (ε h * Real.log (1 - t) + (Real.log g + k / (1 + k) * t ^ ε h))
        = Real.log (1 - t) + 1 / ε h * Real.log g + 1 / ε h * (k / (1 + k)) * t ^ ε h := by
      have := (h0 h).ne'
      rw [mul_add, ← mul_assoc, one_div_mul_cancel this, one_mul]
      ring
    rw [e] at b5
    linarith [log_half ht0.le ht2]
  have hm : ∀ m, S m * (1 / ε m * Real.log (Ge (π m) (ε m) R (u m))) - 2 * t * S m
      + (if m = h then a * t ^ ε h else 0)
      ≤ S m * (1 / ε m * Real.log (Ge (π m) (ε m) R (p m))) := fun m => by
    by_cases hmh : m = h
    · subst hmh
      rw [ite_eq_left rfl]
      have := mul_le_mul_of_nonneg_left hgain (hS m).le
      rw [ha]
      linarith
    · rw [ite_eq_right hmh, add_zero]
      have := mul_le_mul_of_nonneg_left (hlogm m) (hS m).le
      linarith
  have hsum := Finset.sum_le_sum fun m (_ : m ∈ Finset.univ) => hm m
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    Finset.sum_ite_eq' Finset.univ h] at hsum
  simp only [Finset.mem_univ, ite_true] at hsum
  have hcm : costs θ c p ≤ costs θ c u + t * costs θ c r :=
    costs_move hθ hc0 hf ht0.le (by linarith)
  have hfin := hopt p hpf hpG
  unfold Obj at hfin
  have e : b * t = 2 * t * (∑ m, S m) + t * costs θ c r := by rw [hb]; ring
  linarith

/-- (v) Existence. -/
theorem low_exists [Nonempty Hh] {θ K c : J → ℝ} (hθ : ∀ j, 0 < θ j) (hc0 : ∀ j, 0 ≤ c j)
    (hK : ∀ j, 0 < K j) {π : Hh → Sx → ℝ} {ε : Hh → ℝ} {R : Sx → J → ℝ} {S : Hh → ℝ}
    (hS : ∀ h, 0 < S h) (hπ : ∀ h s, 0 < π h s) (hπ1 : ∀ h, ∑ s, π h s = 1)
    (h0 : ∀ h, 0 < ε h) (h1 : ∀ h, ε h < 1) (hR : ∀ s j, 0 ≤ R s j)
    (hcov : ∀ s, ∃ j, 0 < R s j) (hpay : ∀ j, ∃ s, 0 < R s j) :
    ∃ q u, CEq θ K c π (fun h => -ε h) R S q u := by
  obtain ⟨u, hf, hG, hopt⟩ := programme (θ := θ) (c := c) hθ hc0 hK hS hπ hπ1 h0 hR hcov
  have hW := interior hθ hc0 hK hS hπ hπ1 h0 h1 hR hcov hf hG hopt
  obtain ⟨q, e⟩ := of_planner (δ := fun h => -ε h) hθ hK hS hπ hπ1
    (fun h => neg_ne_zero.2 (h0 h).ne') hR hpay hf hW fun v hv hWv => by
      rw [← obj_eq hWv, ← obj_eq hW]
      exact hopt v hv fun h => Ge_pos (hπ h) (hπ1 h) (hWv h)
  exact ⟨q, u, e⟩

/-- The household's law of demand and its equality case. -/
theorem house_low {π : Sx → ℝ} (hπ : ∀ s, 0 < π s) (hπ1 : ∑ s, π s = 1) {ε : ℝ} (h0 : 0 < ε)
    (h1 : ε < 1) {R : Sx → J → ℝ} {S : ℝ} (hS : 0 < S) {q q' u u' : J → ℝ}
    (hk : Kkt π (-ε) R S q u) (hk' : Kkt π (-ε) R S q' u') :
    ∑ j, (u j - u' j) * (q j - q' j) ≤ 0 ∧
    (∑ j, (u j - u' j) * (q j - q' j) = 0 → ∀ s, W R u s = W R u' s) := by
  have hE : ∑ j, (u j - u' j) * (q j - q' j)
      = 2 * S - (∑ j, q j * u' j) - (∑ j, q' j * u j) := by
    have e : ∀ j, (u j - u' j) * (q j - q' j)
        = q j * u j + q' j * u' j - q j * u' j - q' j * u j := fun j => by ring
    simp only [e, Finset.sum_sub_distrib, Finset.sum_add_distrib, hk.budget, hk'.budget]
    ring
  have a1 := kkt_gap_low hπ hπ1 h0 hS hk hk'.nonneg hk'.wpos
  have a2 := kkt_gap_low hπ hπ1 h0 hS hk' hk.nonneg hk.wpos
  have g1 : 0 ≤ gapL π ε R u u' :=
    Finset.sum_nonneg fun s _ => gap_term hπ hπ1 h0 h1 hk.wpos hk'.wpos s
  have g2 : 0 ≤ gapL π ε R u' u :=
    Finset.sum_nonneg fun s _ => gap_term hπ hπ1 h0 h1 hk'.wpos hk.wpos s
  have hsum : S * (gapL π ε R u u' + gapL π ε R u' u)
      ≤ (∑ j, q j * u' j) + (∑ j, q' j * u j) - 2 * S := by linarith
  have hnn := mul_nonneg hS.le (add_nonneg g1 g2)
  refine ⟨by rw [hE]; linarith, fun hz s => ?_⟩
  rw [hE] at hz
  have hz0 : S * (gapL π ε R u u' + gapL π ε R u' u) = 0 := le_antisymm (by linarith) hnn
  have hz1 : gapL π ε R u u' = 0 := by
    have := (mul_eq_zero.1 hz0).resolve_left hS.ne'
    linarith
  have hz2 := (Finset.sum_eq_zero_iff_of_nonneg fun s _ =>
    gap_term hπ hπ1 h0 h1 hk.wpos hk'.wpos s).1 hz1 s (Finset.mem_univ s)
  have hw : π s * pw (-ε) (W R u s) / G π (-ε) R u ≠ 0 :=
    (div_pos (mul_pos (hπ s) (Real.exp_pos _)) (G_pos hπ hπ1 _ R u)).ne'
  have hz4 := term_eq h0 h1 (div_pos (hk'.wpos s) (hk.wpos s))
    ((mul_eq_zero.1 hz2).resolve_left hw)
  exact ((div_eq_one_iff_eq (hk.wpos s).ne').1 hz4).symm

/-- (vi) Uniqueness. -/
theorem low_unique {θ K c : J → ℝ} (hθ : ∀ j, 0 < θ j)
    {π : Hh → Sx → ℝ} {ε : Hh → ℝ} {R : Sx → J → ℝ} {S : Hh → ℝ} (hS : ∀ h, 0 < S h)
    (hπ : ∀ h s, 0 < π h s) (hπ1 : ∀ h, ∑ s, π h s = 1) (h0 : ∀ h, 0 < ε h) (h1 : ∀ h, ε h < 1)
    {q q' : J → ℝ} {u u' : Hh → J → ℝ} (e1 : CEq θ K c π (fun h => -ε h) R S q u)
    (e2 : CEq θ K c π (fun h => -ε h) R S q' u') :
    (∀ h s, W R (u h) s = W R (u' h) s) ∧ (∀ j, ∑ h, u h j = ∑ h, u' h j) ∧
      ∀ j, 0 < ∑ h, u h j → q j = q' j :=
  unique_of_house hθ e1 e2 fun h =>
    house_low (hπ h) (hπ1 h) (h0 h) (h1 h) (hS h) (e1.kkt h) (e2.kkt h)

end CrraLow

end

#print axioms CrraLow.grad_low
#print axioms CrraLow.low_optimal
#print axioms CrraLow.programme
#print axioms CrraLow.small_step
#print axioms CrraLow.interior
#print axioms CrraLow.low_exists
#print axioms CrraLow.house_low
#print axioms CrraLow.low_unique
