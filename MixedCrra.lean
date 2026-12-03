import CrraLow

/-! Stage 516 (draft): households with any constant relative risk aversion together.

Household `h` has relative risk aversion `1 + δ_h` with `δ_h > −1`: above one for `δ_h > 0` (stage 504), log for
`δ_h = 0` (stage 490), below one for `δ_h < 0` (stage 512). All three kinds may be present at once, with different beliefs.
`Val` is the log certainty equivalent, defined at zero wealth when `δ_h < 0`.

(i) `grad_any`: one gradient bound for all `δ > −1`, with a gap that vanishes only at equal state wealth.
(ii) `bound_all`, `mixed_optimal`: portfolios satisfying the Kuhn–Tucker conditions are best among affordable
     portfolios. For `δ < 0` this includes portfolios worth nothing in some states.
(iii) `programme`, `interior`: the programme has a maximiser, and every household's state wealth there is positive.
(iv) `mixed_exists`: an equilibrium exists.
(v) `mixed_unique`: state wealth, capacities and prices of financed projects are unique.

Limits: one period. Risk neutrality (`δ = −1`) and utilities outside the constant relative risk aversion class
are not covered. -/
noncomputable section
open scoped BigOperators
open Filter Topology
open scoped Classical

namespace MixedCrra
open OverlapUniqueness OverlapHeteroExistence CrraOverlap CrraLow

variable {Sx J Hh : Type*} [Fintype Sx] [Fintype J] [Fintype Hh]

theorem pw_zero (w : ℝ) : pw 0 w = 1 := by
  unfold pw; rw [neg_zero, zero_mul, Real.exp_zero]

theorem G_zero {π : Sx → ℝ} (hπ1 : ∑ s, π s = 1) (R : Sx → J → ℝ) (u : J → ℝ) :
    G π 0 R u = 1 := by
  unfold G
  simp only [pw_zero, mul_one, hπ1]

theorem mrs_zero {π : Sx → ℝ} (hπ1 : ∑ s, π s = 1) (R : Sx → J → ℝ) (S : ℝ) (u : J → ℝ)
    (j : J) : mrs π 0 R S u j = resv π R S u j := by
  unfold mrs resv
  rw [G_zero hπ1, div_one]
  congr 1
  refine Finset.sum_congr rfl fun s _ => ?_
  unfold kw
  rw [pw_zero]
  ring

/-- At `δ = 0` the conditions are those of log utility. -/
theorem kelly_of {π : Sx → ℝ} (hπ1 : ∑ s, π s = 1) {R : Sx → J → ℝ} {S : ℝ} {q u : J → ℝ}
    (hk : Kkt π 0 R S q u) : Kelly π R S q u :=
  ⟨hk.nonneg, hk.budget, hk.wpos, fun j => by rw [← mrs_zero hπ1]; exact hk.foc_le j,
    fun j hj => by rw [← mrs_zero hπ1]; exact hk.foc_eq j hj⟩

/-- Log certainty equivalent at positive wealth. -/
def Cq (π : Sx → ℝ) (δ : ℝ) (R : Sx → J → ℝ) (u : J → ℝ) : ℝ :=
  if δ = 0 then ∑ s, π s * Real.log (W R u s) else logU π δ R u

/-- Log certainty equivalent. -/
def Val (π : Sx → ℝ) (δ : ℝ) (R : Sx → J → ℝ) (u : J → ℝ) : ℝ :=
  if δ < 0 then 1 / (-δ) * Real.log (Ge π (-δ) R u) else Cq π δ R u

/-- Where it is finite. -/
def Dom (π : Sx → ℝ) (δ : ℝ) (R : Sx → J → ℝ) (u : J → ℝ) : Prop :=
  (0 ≤ δ → ∀ s, 0 < W R u s) ∧ (δ < 0 → 0 < Ge π (-δ) R u)

section defs
variable {π : Sx → ℝ} {δ : ℝ} {R : Sx → J → ℝ} {u v : J → ℝ}

theorem cq_zero : Cq π 0 R u = ∑ s, π s * Real.log (W R u s) := by
  unfold Cq; simp only [↓reduceIte]

theorem cq_ne (h : δ ≠ 0) : Cq π δ R u = logU π δ R u := by
  unfold Cq; simp only [h, ↓reduceIte]

theorem val_neg (h : δ < 0) : Val π δ R u = 1 / (-δ) * Real.log (Ge π (-δ) R u) := by
  unfold Val; simp only [h, ↓reduceIte]

theorem val_nonneg (h : 0 ≤ δ) : Val π δ R u = Cq π δ R u := by
  unfold Val; simp only [not_lt.2 h, ↓reduceIte]

theorem val_eq (hu : ∀ s, 0 < W R u s) : Val π δ R u = Cq π δ R u := by
  rcases lt_or_ge δ 0 with h | h
  · rw [val_neg h, cq_ne h.ne, Ge_eq hu, neg_neg]
    unfold logU
    rw [div_neg]
  · exact val_nonneg h

theorem dom_of_pos (hπ : ∀ s, 0 < π s) (hπ1 : ∑ s, π s = 1) (hu : ∀ s, 0 < W R u s) :
    Dom π δ R u := ⟨fun _ => hu, fun _ => Ge_pos hπ hπ1 hu⟩

theorem gap_zero (hπ : ∀ s, 0 < π s) (hπ1 : ∑ s, π s = 1) (hu : ∀ s, 0 < W R u s)
    (hv : ∀ s, 0 < W R v s) (hz : gap π δ R u v = 0) (s : Sx) : W R v s = W R u s := by
  have ht : ∀ s ∈ Finset.univ, 0 ≤ π s * pw δ (W R u s) / G π δ R u
      * (W R v s / W R u s - 1 - Real.log (W R v s / W R u s)) := fun s _ =>
    gap_term_nonneg hπ hπ1 δ hu hv s
  have hs := (Finset.sum_eq_zero_iff_of_nonneg ht).1 hz s (Finset.mem_univ s)
  have hw : π s * pw δ (W R u s) / G π δ R u ≠ 0 :=
    (div_pos (mul_pos (hπ s) (Real.exp_pos _)) (G_pos hπ hπ1 δ R u)).ne'
  have h4 := (mul_eq_zero.1 hs).resolve_left hw
  by_contra hne
  have hne' : W R v s / W R u s ≠ 1 := fun h0 => hne ((div_eq_one_iff_eq (hu s).ne').1 h0)
  linarith [Real.log_lt_sub_one_of_pos (div_pos (hv s) (hu s)) hne']

/-- (i) The gradient bound for every `δ > −1`. -/
theorem grad_any (hπ : ∀ s, 0 < π s) (hπ1 : ∑ s, π s = 1) (hδ : -1 < δ)
    (hu : ∀ s, 0 < W R u s) (hv : ∀ s, 0 < W R v s) :
    ∃ g, 0 ≤ g ∧ (g = 0 → ∀ s, W R v s = W R u s) ∧
      Cq π δ R v + g ≤ Cq π δ R u + (∑ s, kw π δ R u s * W R v s) / G π δ R u - 1 := by
  rcases lt_trichotomy δ 0 with h | h | h
  · obtain ⟨ε, rfl⟩ : ∃ ε, δ = -ε := ⟨-δ, by ring⟩
    have h0 : 0 < ε := by linarith
    have h1 : ε < 1 := by linarith
    refine ⟨gapL π ε R u v, Finset.sum_nonneg fun s _ => gap_term hπ hπ1 h0 h1 hu hv s,
      fun hz s => ?_, ?_⟩
    · have hz2 := (Finset.sum_eq_zero_iff_of_nonneg fun s _ =>
        gap_term hπ hπ1 h0 h1 hu hv s).1 hz s (Finset.mem_univ s)
      have hw : π s * pw (-ε) (W R u s) / G π (-ε) R u ≠ 0 :=
        (div_pos (mul_pos (hπ s) (Real.exp_pos _)) (G_pos hπ hπ1 _ R u)).ne'
      exact (div_eq_one_iff_eq (hu s).ne').1 (term_eq h0 h1 (div_pos (hv s) (hu s))
        ((mul_eq_zero.1 hz2).resolve_left hw))
    · rw [cq_ne h.ne, cq_ne h.ne]
      exact grad_low hπ hπ1 h0 hu hv
  · subst h
    refine ⟨gap π 0 R u v, Finset.sum_nonneg fun s _ => gap_term_nonneg hπ hπ1 0 hu hv s,
      fun hz => gap_zero hπ hπ1 hu hv hz, le_of_eq ?_⟩
    rw [cq_zero, cq_zero, G_zero hπ1, div_one]
    unfold gap
    rw [← Finset.sum_add_distrib]
    have e : ∀ s, π s * Real.log (W R v s) + π s * pw 0 (W R u s) / G π 0 R u
        * (W R v s / W R u s - 1 - Real.log (W R v s / W R u s))
        = π s * Real.log (W R u s) + kw π 0 R u s * W R v s - π s := fun s => by
      unfold kw
      rw [pw_zero, G_zero hπ1, Real.log_div (hv s).ne' (hu s).ne']
      ring
    simp only [e, Finset.sum_sub_distrib, Finset.sum_add_distrib, hπ1]
  · refine ⟨gap π δ R u v, Finset.sum_nonneg fun s _ => gap_term_nonneg hπ hπ1 δ hu hv s,
      fun hz => gap_zero hπ hπ1 hu hv hz, ?_⟩
    rw [cq_ne h.ne', cq_ne h.ne']
    exact grad hπ hπ1 h hu hv

/-- The bound in terms of spending, at positive wealth. -/
theorem bound_pos (hπ : ∀ s, 0 < π s) (hπ1 : ∑ s, π s = 1) (hδ : -1 < δ) {S : ℝ} (hS : 0 < S)
    {q : J → ℝ} (hk : Kkt π δ R S q u) (hv : ∀ j, 0 ≤ v j) (hWv : ∀ s, 0 < W R v s) :
    ∃ g, 0 ≤ g ∧ (g = 0 → ∀ s, W R v s = W R u s) ∧
      S * (Val π δ R v + g - Val π δ R u) ≤ ∑ j, q j * v j - S := by
  obtain ⟨g, g0, gz, hg⟩ := grad_any hπ hπ1 hδ hk.wpos hWv
  refine ⟨g, g0, gz, ?_⟩
  rw [val_eq hWv, val_eq hk.wpos]
  have h1 := mul_le_mul_of_nonneg_left hg hS.le
  have h2 : ∑ j, mrs π δ R S u j * v j ≤ ∑ j, q j * v j :=
    Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (hk.foc_le j) (hv j)
  rw [mrs_dot] at h2
  have h3 : S * (Cq π δ R u + (∑ s, kw π δ R u s * W R v s) / G π δ R u - 1)
      = S * Cq π δ R u + S / G π δ R u * (∑ s, kw π δ R u s * W R v s) - S := by ring
  rw [h3] at h1
  linarith

/-- Scaling wealth down by `1 − t` costs at most `log (1 − t)`. -/
theorem shrink (hπ : ∀ s, 0 < π s) (hπ1 : ∑ s, π s = 1) (hu0 : ∀ s, 0 ≤ W R u s)
    (hu : Dom π δ R u) {t : ℝ} (ht1 : 0 < 1 - t) (hv : ∀ s, (1 - t) * W R u s ≤ W R v s) :
    Real.log (1 - t) + Val π δ R u ≤ Val π δ R v := by
  rcases lt_trichotomy δ 0 with h | h | h
  · have he : 0 < -δ := neg_pos.2 h
    have hG := hu.2 h
    rw [val_neg h, val_neg h]
    have a1 : (1 - t) ^ (-δ) * Ge π (-δ) R u ≤ Ge π (-δ) R v := by
      unfold Ge
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun s _ => ?_
      have b1 := Real.rpow_le_rpow (mul_nonneg ht1.le (hu0 s)) (hv s) he.le
      rw [Real.mul_rpow ht1.le (hu0 s)] at b1
      have b2 := mul_le_mul_of_nonneg_left b1 (hπ s).le
      calc (1 - t) ^ (-δ) * (π s * W R u s ^ (-δ))
          = π s * ((1 - t) ^ (-δ) * W R u s ^ (-δ)) := by ring
        _ ≤ _ := b2
    have hp := Real.rpow_pos_of_pos ht1 (-δ)
    have a2 := Real.log_le_log (mul_pos hp hG) a1
    rw [Real.log_mul hp.ne' hG.ne', Real.log_rpow ht1] at a2
    have a3 := mul_le_mul_of_nonneg_left a2 (one_div_pos.2 he).le
    rw [mul_add, ← mul_assoc, one_div_mul_cancel he.ne', one_mul] at a3
    exact a3
  · subst h
    have hu1 := hu.1 le_rfl
    rw [val_nonneg le_rfl, val_nonneg le_rfl, cq_zero, cq_zero]
    have a1 : ∀ s, π s * Real.log (1 - t) + π s * Real.log (W R u s)
        ≤ π s * Real.log (W R v s) := fun s => by
      have b1 := Real.log_le_log (mul_pos ht1 (hu1 s)) (hv s)
      rw [Real.log_mul ht1.ne' (hu1 s).ne'] at b1
      have := mul_le_mul_of_nonneg_left b1 (hπ s).le
      rw [mul_add] at this
      exact this
    have a2 := Finset.sum_le_sum fun s (_ : s ∈ Finset.univ) => a1 s
    rw [Finset.sum_add_distrib, ← Finset.sum_mul, hπ1, one_mul] at a2
    exact a2
  · have hu1 := hu.1 h.le
    rw [val_nonneg h.le, val_nonneg h.le, cq_ne h.ne', cq_ne h.ne']
    have a1 : G π δ R v ≤ Real.exp (-δ * Real.log (1 - t)) * G π δ R u := by
      unfold G
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun s _ => ?_
      have b1 := Real.log_le_log (mul_pos ht1 (hu1 s)) (hv s)
      rw [Real.log_mul ht1.ne' (hu1 s).ne'] at b1
      have b2 : pw δ (W R v s) ≤ Real.exp (-δ * Real.log (1 - t)) * pw δ (W R u s) := by
        unfold pw
        rw [← Real.exp_add]
        refine Real.exp_le_exp.2 ?_
        have := mul_le_mul_of_nonneg_left b1 h.le
        linarith
      have b3 := mul_le_mul_of_nonneg_left b2 (hπ s).le
      calc π s * pw δ (W R v s) ≤ π s * (Real.exp (-δ * Real.log (1 - t)) * pw δ (W R u s)) := b3
        _ = _ := by ring
    have a2 := Real.log_le_log (G_pos hπ hπ1 δ R v) a1
    rw [Real.log_mul (Real.exp_pos _).ne' (G_pos hπ hπ1 δ R u).ne', Real.log_exp] at a2
    have a3 := mul_le_mul_of_nonneg_left a2 (one_div_pos.2 h).le
    have e : 1 / δ * (-δ * Real.log (1 - t) + Real.log (G π δ R u))
        = -Real.log (1 - t) + 1 / δ * Real.log (G π δ R u) := by field_simp
    rw [e] at a3
    unfold logU
    linarith

/-- (ii) The bound in terms of spending, for every admissible portfolio. -/
theorem bound_all (hR : ∀ s j, 0 ≤ R s j) (hπ : ∀ s, 0 < π s) (hπ1 : ∑ s, π s = 1)
    (hδ : -1 < δ) {S : ℝ} (hS : 0 < S) {q : J → ℝ} (hk : Kkt π δ R S q u) (hv : ∀ j, 0 ≤ v j)
    (hd : Dom π δ R v) : S * (Val π δ R v - Val π δ R u) ≤ ∑ j, q j * v j - S := by
  set Z := ∑ j, q j * v j - S with hZ
  by_contra hc
  set x := S * (Val π δ R v - Val π δ R u) - Z with hx
  have hx0 : 0 < x := sub_pos.2 (not_le.1 hc)
  set b := 2 * S + |Z| + 1 with hb
  have hb0 : 0 < b := by have := abs_nonneg Z; linarith
  set t := min (1 / 2) (x / (2 * b)) with ht
  have ht0 : 0 < t := lt_min (by norm_num) (div_pos hx0 (by linarith))
  have ht2 : t ≤ 1 / 2 := min_le_left _ _
  have ht1 : 0 < 1 - t := by linarith
  have htb : t * b < x := by
    have h1 : t * b ≤ x / (2 * b) * b := mul_le_mul_of_nonneg_right (min_le_right _ _) hb0.le
    have h2 : x / (2 * b) * b = x / 2 := by field_simp
    linarith
  set p : J → ℝ := fun j => v j + t * (u j - v j) with hp
  have hWp : ∀ s, W R p s = (1 - t) * W R v s + t * W R u s := fun s => by
    have e : W R p s = W R v s + t * (W R u s - W R v s) := W_seg R v u t s
    rw [e]; ring
  have hv0 : ∀ s, 0 ≤ W R v s := fun s => wealth_nonneg hR hv s
  have hp0 : ∀ j, 0 ≤ p j := fun j => by
    have e : p j = (1 - t) * v j + t * u j := by simp only [hp]; ring
    rw [e]
    exact add_nonneg (mul_nonneg ht1.le (hv j)) (mul_nonneg ht0.le (hk.nonneg j))
  have hpW : ∀ s, 0 < W R p s := fun s => by
    rw [hWp]
    exact add_pos_of_nonneg_of_pos (mul_nonneg ht1.le (hv0 s)) (mul_pos ht0 (hk.wpos s))
  obtain ⟨g, g0, _, hg⟩ := bound_pos hπ hπ1 hδ hS hk hp0 hpW
  have hsh := shrink hπ hπ1 hv0 hd ht1 (v := p) fun s => by
    rw [hWp]; linarith [mul_pos ht0 (hk.wpos s)]
  have hsp : ∑ j, q j * p j = (1 - t) * (Z + S) + t * S := by
    have e : ∀ j, q j * p j = (1 - t) * (q j * v j) + t * (q j * u j) := fun j => by
      simp only [hp]; ring
    simp only [e, Finset.sum_add_distrib, ← Finset.mul_sum, hk.budget]
    rw [hZ]; ring
  rw [hsp] at hg
  have h1 : Val π δ R v - 2 * t - Val π δ R u ≤ Val π δ R p + g - Val π δ R u := by
    linarith [log_half ht0.le ht2]
  have h2 := mul_le_mul_of_nonneg_left h1 hS.le
  have h3 : -Z ≤ |Z| := neg_le_abs Z
  have h4 := mul_le_mul_of_nonneg_left h3 ht0.le
  have h5 : t * b = 2 * t * S + t * |Z| + t := by rw [hb]; ring
  rw [hx] at htb
  linarith

/-- (ii) Optimality. -/
theorem mixed_optimal (hR : ∀ s j, 0 ≤ R s j) (hπ : ∀ s, 0 < π s) (hπ1 : ∑ s, π s = 1)
    (hδ : -1 < δ) {S : ℝ} (hS : 0 < S) {q : J → ℝ} (hk : Kkt π δ R S q u) (hv : ∀ j, 0 ≤ v j)
    (hd : Dom π δ R v) (hb : ∑ j, q j * v j ≤ S) : Val π δ R v ≤ Val π δ R u := by
  have h := bound_all hR hπ hπ1 hδ hS hk hv hd
  by_contra hc
  have := mul_pos hS (sub_pos.2 (not_le.1 hc))
  linarith

theorem val_le (hπ : ∀ s, 0 < π s) (hπ1 : ∑ s, π s = 1) (hu0 : ∀ s, 0 ≤ W R u s)
    (hu : Dom π δ R u) {M : ℝ} (hM0 : 0 < M) (hM : ∀ s, W R u s ≤ M) :
    Val π δ R u ≤ Real.log M := by
  rcases lt_trichotomy δ 0 with h | h | h
  · have he : 0 < -δ := neg_pos.2 h
    rw [val_neg h]
    have a1 : Ge π (-δ) R u ≤ M ^ (-δ) := by
      calc Ge π (-δ) R u ≤ ∑ s, π s * M ^ (-δ) :=
            Finset.sum_le_sum fun s _ => mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow (hu0 s) (hM s) he.le) (hπ s).le
        _ = M ^ (-δ) := by rw [← Finset.sum_mul, hπ1, one_mul]
    have a2 := Real.log_le_log (hu.2 h) a1
    rw [Real.log_rpow hM0] at a2
    rw [one_div, inv_mul_le_iff₀ he]
    exact a2
  · subst h
    rw [val_nonneg le_rfl, cq_zero]
    calc ∑ s, π s * Real.log (W R u s) ≤ ∑ s, π s * Real.log M :=
          Finset.sum_le_sum fun s _ => mul_le_mul_of_nonneg_left
            (Real.log_le_log (hu.1 le_rfl s) (hM s)) (hπ s).le
      _ = Real.log M := by rw [← Finset.sum_mul, hπ1, one_mul]
  · rw [val_nonneg h.le, cq_ne h.ne']
    exact logU_le hπ hπ1 h (hu.1 h.le) hM

/-- Floors from a lower bound on the value. -/
theorem floors (hπ : ∀ s, 0 < π s) (hπ1 : ∑ s, π s = 1) (δ : ℝ) (R : Sx → J → ℝ) (M m : ℝ) :
    ∃ x : Sx → ℝ, ∃ y : ℝ, (∀ s, 0 < x s) ∧ 0 < y ∧ ∀ u : J → ℝ, (∀ s, W R u s ≤ M) →
      Dom π δ R u → m ≤ Val π δ R u →
        (0 ≤ δ → ∀ s, x s ≤ W R u s) ∧ (δ < 0 → y ≤ Ge π (-δ) R u) := by
  rcases lt_trichotomy δ 0 with h | h | h
  · have he : 0 < -δ := neg_pos.2 h
    refine ⟨fun _ => 1, Real.exp (-δ * m), fun _ => one_pos, Real.exp_pos _,
      fun u _ hd hm => ⟨fun h0 => absurd h (not_lt.2 h0), fun _ => ?_⟩⟩
    rw [val_neg h, one_div, le_inv_mul_iff₀ he] at hm
    calc Real.exp (-δ * m) ≤ Real.exp (Real.log (Ge π (-δ) R u)) := Real.exp_le_exp.2 hm
      _ = _ := Real.exp_log (hd.2 h)
  · subst h
    refine ⟨fun s => Real.exp (Real.log M - (Real.log M - m) / π s), 1,
      fun _ => Real.exp_pos _, one_pos,
      fun u hM hd hm => ⟨fun h0 s => ?_, fun h0 => absurd h0 (lt_irrefl _)⟩⟩
    have hu := hd.1 le_rfl
    rw [val_nonneg le_rfl, cq_zero] at hm
    have a1 := Finset.single_le_sum (f := fun s => π s * (Real.log M - Real.log (W R u s)))
      (fun x _ => mul_nonneg (hπ x).le (sub_nonneg.2 (Real.log_le_log (hu x) (hM x))))
      (Finset.mem_univ s)
    have e : ∑ s, π s * (Real.log M - Real.log (W R u s))
        = Real.log M - ∑ s, π s * Real.log (W R u s) := by
      simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hπ1, one_mul]
    rw [e] at a1
    have a2 : Real.log M - Real.log (W R u s) ≤ (Real.log M - m) / π s := by
      rw [le_div_iff₀ (hπ s)]; linarith
    calc Real.exp (Real.log M - (Real.log M - m) / π s) ≤ Real.exp (Real.log (W R u s)) :=
          Real.exp_le_exp.2 (by linarith)
      _ = _ := Real.exp_log (hu s)
  · refine ⟨fun s => Real.exp (m + Real.log (π s) / δ), 1, fun _ => Real.exp_pos _, one_pos,
      fun u _ hd hm => ⟨fun _ s => ?_, fun h0 => absurd h (not_lt.2 h0.le)⟩⟩
    rw [val_nonneg h.le, cq_ne h.ne'] at hm
    have a1 := logU_le_state hπ h R u s
    calc Real.exp (m + Real.log (π s) / δ) ≤ Real.exp (Real.log (W R u s)) :=
          Real.exp_le_exp.2 (by linarith)
      _ = _ := Real.exp_log (hd.1 h.le s)

/-- Derivative of the log certainty equivalent along a segment. -/
theorem cq_deriv (hπ : ∀ s, 0 < π s) (hπ1 : ∑ s, π s = 1) (δ : ℝ) {w : Sx → ℝ}
    (hw : ∀ s, 0 < w s) (d : Sx → ℝ) :
    HasDerivAt (fun t : ℝ => if δ = 0 then ∑ s, π s * Real.log (w s + t * d s)
        else -(1 / δ) * Real.log (∑ s, π s * Real.exp (-δ * Real.log (w s + t * d s))))
      ((∑ s, π s * (pw δ (w s) / w s) * d s) / ∑ s, π s * pw δ (w s)) 0 := by
  have hl : ∀ s, HasDerivAt (fun t : ℝ => Real.log (w s + t * d s)) (d s / w s) 0 := fun s => by
    have h1 : HasDerivAt (fun t : ℝ => w s + t * d s) (d s) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (d s)).const_add (w s)
    have h2 := h1.log (by simp only [zero_mul, add_zero]; exact (hw s).ne')
    simp only [zero_mul, add_zero] at h2
    exact h2
  by_cases h : δ = 0
  · subst h
    have e : (∑ s, π s * (pw 0 (w s) / w s) * d s) / (∑ s, π s * pw 0 (w s))
        = ∑ s, π s * (d s / w s) := by
      simp only [pw_zero, mul_one, hπ1, div_one]
      exact Finset.sum_congr rfl fun s _ => by ring
    rw [e]
    simp only [↓reduceIte]
    exact HasDerivAt.fun_sum fun s _ => (hl s).const_mul (π s)
  · simp only [h, ↓reduceIte]
    have hne : Nonempty Sx := by
      by_contra hc
      rw [not_nonempty_iff] at hc
      simp at hπ1
    have hG : 0 < ∑ s, π s * pw δ (w s) :=
      Finset.sum_pos (fun s _ => mul_pos (hπ s) (Real.exp_pos _)) Finset.univ_nonempty
    have hs : ∀ s, HasDerivAt (fun t : ℝ => π s * Real.exp (-δ * Real.log (w s + t * d s)))
        (π s * (pw δ (w s) * (-δ * (d s / w s)))) 0 := fun s => by
      have h2 := (((hl s).const_mul (-δ)).exp).const_mul (π s)
      simp only [zero_mul, add_zero] at h2
      exact h2
    have h3 := HasDerivAt.fun_sum (u := Finset.univ) fun s _ => hs s
    have e0 : (∑ s, π s * Real.exp (-δ * Real.log (w s + 0 * d s)))
        = ∑ s, π s * pw δ (w s) := by simp only [zero_mul, add_zero, pw]
    have h4 := (h3.log (by rw [e0]; exact hG.ne')).const_mul (-(1 / δ))
    rw [e0] at h4
    have e1 : (∑ s, π s * (pw δ (w s) / w s) * d s) / (∑ s, π s * pw δ (w s))
        = -(1 / δ) * ((∑ s, π s * (pw δ (w s) * (-δ * (d s / w s))))
          / ∑ s, π s * pw δ (w s)) := by
      have e2 : ∀ s, π s * (pw δ (w s) * (-δ * (d s / w s)))
          = -δ * (π s * (pw δ (w s) / w s) * d s) := fun s => by ring
      simp only [e2, ← Finset.mul_sum]
      have := hG.ne'
      field_simp
    rw [e1]
    exact h4

/-- One household: the law of demand and its equality case, for every `δ > −1`. -/
theorem house_any (hπ : ∀ s, 0 < π s) (hπ1 : ∑ s, π s = 1) (hδ : -1 < δ) {S : ℝ} (hS : 0 < S)
    {q q' : J → ℝ} (hk : Kkt π δ R S q u) (hk' : Kkt π δ R S q' v) :
    ∑ j, (u j - v j) * (q j - q' j) ≤ 0 ∧
    (∑ j, (u j - v j) * (q j - q' j) = 0 → ∀ s, W R u s = W R v s) := by
  rcases lt_trichotomy δ 0 with h | h | h
  · obtain ⟨ε, rfl⟩ : ∃ ε, δ = -ε := ⟨-δ, by ring⟩
    exact house_low hπ hπ1 (by linarith) (by linarith) hS hk hk'
  · subst h
    exact house_overlap (kelly_of hπ1 hk) (kelly_of hπ1 hk') hS hπ hπ1
  · exact house hπ hπ1 h hS hk hk'

end defs

/-- Wealth that starts at zero in a state gains a power of `t`. -/
theorem gain {π : Sx → ℝ} (hπ : ∀ s, 0 < π s) {ε : ℝ} (h0 : 0 < ε) {a r : Sx → ℝ}
    (ha : ∀ s, 0 ≤ a s) (hr : ∀ s, 0 < r s) {z : Sx} (hz : a z = 0)
    (hg : 0 < ∑ s, π s * a s ^ ε) {t : ℝ} (ht0 : 0 < t) (ht2 : t ≤ 1 / 2) {k : ℝ}
    (hk : k = π z * r z ^ ε / ∑ s, π s * a s ^ ε) :
    Real.log (1 - t) + 1 / ε * Real.log (∑ s, π s * a s ^ ε) + 1 / ε * (k / (1 + k)) * t ^ ε
      ≤ 1 / ε * Real.log (∑ s, π s * ((1 - t) * a s + t * r s) ^ ε) := by
  set g := ∑ s, π s * a s ^ ε with hgd
  have ht1 : 0 < 1 - t := by linarith
  have hrz : 0 < r z ^ ε := Real.rpow_pos_of_pos (hr z) _
  have hk0 : 0 < k := by rw [hk]; exact div_pos (mul_pos (hπ z) hrz) hg
  have hsh : 0 < (1 - t) ^ ε := Real.rpow_pos_of_pos ht1 _
  have htp : 0 < t ^ ε := Real.rpow_pos_of_pos ht0 _
  have hle1 : (1 - t) ^ ε ≤ 1 := Real.rpow_le_one ht1.le (by linarith) h0.le
  have htle : t ^ ε ≤ 1 := Real.rpow_le_one ht0.le (by linarith) h0.le
  set P := ∑ s, π s * ((1 - t) * a s + t * r s) ^ ε with hP
  have b1 : (1 - t) ^ ε * g + π z * (t * r z) ^ ε ≤ P := by
    have c1 : ∀ x, (1 - t) ^ ε * (π x * a x ^ ε) + (if x = z then π z * (t * r z) ^ ε else 0)
        ≤ π x * ((1 - t) * a x + t * r x) ^ ε := fun x => by
      by_cases hx : x = z
      · subst hx
        simp only [↓reduceIte]
        rw [hz, Real.zero_rpow h0.ne', mul_zero, mul_zero, mul_zero, zero_add, zero_add]
      · simp only [hx, ↓reduceIte, add_zero]
        have d1 := Real.rpow_le_rpow (mul_nonneg ht1.le (ha x))
          (le_add_of_nonneg_right (mul_pos ht0 (hr x)).le : (1 - t) * a x ≤ _) h0.le
        rw [Real.mul_rpow ht1.le (ha x)] at d1
        have d2 := mul_le_mul_of_nonneg_left d1 (hπ x).le
        calc (1 - t) ^ ε * (π x * a x ^ ε) = π x * ((1 - t) ^ ε * a x ^ ε) := by ring
          _ ≤ _ := d2
    have c2 := Finset.sum_le_sum fun x (_ : x ∈ Finset.univ) => c1 x
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_ite_eq' Finset.univ z] at c2
    simpa only [Finset.mem_univ, ↓reduceIte] using c2
  have b2 : (1 - t) ^ ε * (g * (1 + k * t ^ ε)) ≤ P := by
    refine le_trans ?_ b1
    rw [Real.mul_rpow ht0.le (hr z).le]
    have e : g * (1 + k * t ^ ε) = g + π z * r z ^ ε * t ^ ε := by
      rw [hk]; field_simp
    rw [e, mul_add]
    have hnn : 0 ≤ π z * r z ^ ε * t ^ ε := mul_nonneg (mul_nonneg (hπ z).le hrz.le) htp.le
    have := mul_le_mul_of_nonneg_right hle1 hnn
    have e2 : π z * (t ^ ε * r z ^ ε) = 1 * (π z * r z ^ ε * t ^ ε) := by ring
    rw [e2]
    linarith
  have hx0 : 0 < k * t ^ ε := mul_pos hk0 htp
  have hq : 0 < 1 + k * t ^ ε := by linarith
  have b3 := Real.log_le_log (mul_pos hsh (mul_pos hg hq)) b2
  rw [Real.log_mul hsh.ne' (mul_pos hg hq).ne', Real.log_rpow ht1,
    Real.log_mul hg.ne' hq.ne'] at b3
  have b4 : k / (1 + k) * t ^ ε ≤ Real.log (1 + k * t ^ ε) := by
    have d1 := Real.one_sub_inv_le_log_of_pos hq
    have d2 : k / (1 + k) * t ^ ε ≤ 1 - (1 + k * t ^ ε)⁻¹ := by
      have e : 1 - (1 + k * t ^ ε)⁻¹ = k * t ^ ε / (1 + k * t ^ ε) := by
        have := hq.ne'
        field_simp
        ring
      rw [e, div_mul_eq_mul_div]
      refine div_le_div_of_nonneg_left hx0.le hq ?_
      have := mul_le_mul_of_nonneg_left htle hk0.le
      linarith
    linarith
  have b5 := mul_le_mul_of_nonneg_left (show ε * Real.log (1 - t)
    + (Real.log g + k / (1 + k) * t ^ ε) ≤ Real.log P by linarith) (one_div_pos.2 h0).le
  have e : 1 / ε * (ε * Real.log (1 - t) + (Real.log g + k / (1 + k) * t ^ ε))
      = Real.log (1 - t) + 1 / ε * Real.log g + 1 / ε * (k / (1 + k)) * t ^ ε := by
    rw [mul_add, ← mul_assoc, one_div_mul_cancel h0.ne', one_mul]
    ring
  rw [e] at b5
  exact b5

/-- The programme's objective. -/
def Obj (θ c : J → ℝ) (π : Hh → Sx → ℝ) (δ : Hh → ℝ) (R : Sx → J → ℝ) (S : Hh → ℝ)
    (u : Hh → J → ℝ) : ℝ := ∑ h, S h * Val (π h) (δ h) R (u h) - costs θ c u

section programme
variable {θ K c : J → ℝ} {π : Hh → Sx → ℝ} {δ : Hh → ℝ} {R : Sx → J → ℝ} {S : Hh → ℝ}

theorem Mb_pos (hR : ∀ s j, 0 ≤ R s j) (hK : ∀ j, 0 < K j) : 0 < Mb R K := by
  have : 0 ≤ ∑ s, ∑ j, R s j * K j :=
    Finset.sum_nonneg fun s _ => Finset.sum_nonneg fun j _ => mul_nonneg (hR s j) (hK j).le
  unfold Mb; linarith

/-- Lower bound on each value from the objective. -/
theorem val_ge (hθ : ∀ j, 0 < θ j) (hc0 : ∀ j, 0 ≤ c j) (hK : ∀ j, 0 < K j)
    (hS : ∀ h, 0 < S h) (hπ : ∀ h s, 0 < π h s) (hπ1 : ∀ h, ∑ s, π h s = 1)
    (hR : ∀ s j, 0 ≤ R s j) {u : Hh → J → ℝ} (hf : Feas K u)
    (hd : ∀ h, Dom (π h) (δ h) R (u h)) {E : ℝ} (hE : E ≤ Obj θ c π δ R S u) (h : Hh) :
    Real.log (Mb R K) - ((∑ h, S h) * Real.log (Mb R K) - E) / S h
      ≤ Val (π h) (δ h) R (u h) := by
  set L := Real.log (Mb R K) with hL
  have hup : ∀ h, Val (π h) (δ h) R (u h) ≤ L := fun h =>
    val_le (hπ h) (hπ1 h) (fun s => wealth_nonneg hR (hf.1 h) s) (hd h) (Mb_pos hR hK)
      fun s => wealth_le hR hK hf h s
  have hcost := costs_nonneg hθ hc0 hf
  have a1 := Finset.single_le_sum (f := fun h => S h * (L - Val (π h) (δ h) R (u h)))
    (fun k _ => mul_nonneg (hS k).le (sub_nonneg.2 (hup k))) (Finset.mem_univ h)
  have e : ∑ h, S h * (L - Val (π h) (δ h) R (u h))
      = (∑ h, S h) * L - ∑ h, S h * Val (π h) (δ h) R (u h) := by
    simp only [mul_sub, Finset.sum_sub_distrib, Finset.sum_mul]
  rw [e] at a1
  unfold Obj at hE
  have h2 : L - Val (π h) (δ h) R (u h) ≤ ((∑ h, S h) * L - E) / S h := by
    rw [le_div_iff₀ (hS h)]; linarith
  linarith

/-- (iii) The programme has a maximiser. -/
theorem programme [Nonempty Hh] (hθ : ∀ j, 0 < θ j) (hc0 : ∀ j, 0 ≤ c j)
    (hK : ∀ j, 0 < K j) (hS : ∀ h, 0 < S h) (hπ : ∀ h s, 0 < π h s)
    (hπ1 : ∀ h, ∑ s, π h s = 1) (hR : ∀ s j, 0 ≤ R s j) (hcov : ∀ s, ∃ j, 0 < R s j) :
    ∃ u : Hh → J → ℝ, Feas K u ∧ (∀ h, Dom (π h) (δ h) R (u h)) ∧
      ∀ v : Hh → J → ℝ, Feas K v → (∀ h, Dom (π h) (δ h) R (v h)) →
        Obj θ c π δ R S v ≤ Obj θ c π δ R S u := by
  set r : Hh → J → ℝ := even K with hr
  have hrf : Feas K r := even_feas hK
  have hrd : ∀ h, Dom (π h) (δ h) R (r h) := fun h =>
    dom_of_pos (hπ h) (hπ1 h) (even_pos hK hR hcov h)
  set E := Obj θ c π δ R S r with hE
  choose x y hx hy hfl using fun h => floors (hπ h) (hπ1 h) (δ h) R (Mb R K)
    (Real.log (Mb R K) - ((∑ h, S h) * Real.log (Mb R K) - E) / S h)
  have hWc : ∀ h s, Continuous fun u : Hh → J → ℝ => W R (u h) s := fun h s => by
    unfold W; fun_prop
  have hGc : ∀ h, δ h < 0 → Continuous fun u : Hh → J → ℝ => Ge (π h) (-δ h) R (u h) :=
    fun h hn => by
      unfold Ge
      exact continuous_finsetSum _ fun s _ => continuous_const.mul
        ((hWc h s).rpow_const fun _ => Or.inr (neg_pos.2 hn).le)
  set C : Set (Hh → J → ℝ) := {u | Feas K u ∧ (∀ h, 0 ≤ δ h → ∀ s, x h s ≤ W R (u h) s) ∧
    ∀ h, δ h < 0 → y h ≤ Ge (π h) (-δ h) R (u h)} with hC
  have hin : ∀ u, Feas K u → (∀ h, Dom (π h) (δ h) R (u h)) → E ≤ Obj θ c π δ R S u →
      u ∈ C := fun u hf hd hge => by
    have hh := fun h => hfl h (u h) (fun s => wealth_le hR hK hf h s) (hd h)
      (val_ge hθ hc0 hK hS hπ hπ1 hR hf hd hge h)
    exact ⟨hf, fun h => (hh h).1, fun h => (hh h).2⟩
  have hdom : ∀ u ∈ C, ∀ h, Dom (π h) (δ h) R (u h) := fun u hu h =>
    ⟨fun h0 s => lt_of_lt_of_le (hx h s) (hu.2.1 h h0 s),
      fun h0 => lt_of_lt_of_le (hy h) (hu.2.2 h h0)⟩
  have hcl : IsClosed C := by
    have hCeq : C = ((⋂ h, ⋂ j, {u : Hh → J → ℝ | 0 ≤ u h j}) ∩
        ⋂ j, {u : Hh → J → ℝ | ∑ h, u h j ≤ K j}) ∩
        ((⋂ h, ⋂ (_ : 0 ≤ δ h), ⋂ s, {u : Hh → J → ℝ | x h s ≤ W R (u h) s}) ∩
        ⋂ h, ⋂ (_ : δ h < 0), {u : Hh → J → ℝ | y h ≤ Ge (π h) (-δ h) R (u h)}) := by
      ext u
      simp only [hC, Feas, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter]
    rw [hCeq]
    exact ((isClosed_iInter fun h => isClosed_iInter fun j =>
      isClosed_le continuous_const (by fun_prop)).inter
      (isClosed_iInter fun j => isClosed_le (by fun_prop) continuous_const)).inter
      ((isClosed_iInter fun h => isClosed_iInter fun _ => isClosed_iInter fun s =>
        isClosed_le continuous_const (hWc h s)).inter
      (isClosed_iInter fun h => isClosed_iInter fun hn =>
        isClosed_le continuous_const (hGc h hn)))
  have hcpt : IsCompact C := by
    refine (isCompact_univ_pi fun _ : Hh => isCompact_univ_pi fun j : J =>
      isCompact_Icc (a := (0 : ℝ)) (b := K j)).of_isClosed_subset hcl fun u hu => ?_
    exact Set.mem_univ_pi.2 fun h => Set.mem_univ_pi.2 fun j => ⟨hu.1.1 h j, unit_le hu.1 h j⟩
  have hmem : r ∈ C := hin r hrf hrd le_rfl
  have hval : ∀ h, ContinuousOn (fun u : Hh → J → ℝ => Val (π h) (δ h) R (u h)) C := fun h => by
    have hlog : 0 ≤ δ h → ∀ s,
        ContinuousOn (fun u : Hh → J → ℝ => Real.log (W R (u h) s)) C := fun h0 s =>
      (hWc h s).continuousOn.log fun u hu => ((hdom u hu h).1 h0 s).ne'
    rcases lt_trichotomy (δ h) 0 with hn | hn | hn
    · have e : (fun u : Hh → J → ℝ => Val (π h) (δ h) R (u h))
          = fun u => 1 / (-δ h) * Real.log (Ge (π h) (-δ h) R (u h)) :=
        funext fun u => val_neg hn
      rw [e]
      exact continuousOn_const.mul
        ((hGc h hn).continuousOn.log fun u hu => ((hdom u hu h).2 hn).ne')
    · have e : (fun u : Hh → J → ℝ => Val (π h) (δ h) R (u h))
          = fun u => ∑ s, π h s * Real.log (W R (u h) s) :=
        funext fun u => by rw [val_nonneg hn.ge, hn, cq_zero]
      rw [e]
      exact continuousOn_finsetSum _ fun s _ => continuousOn_const.mul (hlog hn.ge s)
    · have e : (fun u : Hh → J → ℝ => Val (π h) (δ h) R (u h))
          = fun u => -(1 / δ h) * Real.log (G (π h) (δ h) R (u h)) :=
        funext fun u => by rw [val_nonneg hn.le, cq_ne hn.ne']; rfl
      rw [e]
      have hG : ContinuousOn (fun u : Hh → J → ℝ => G (π h) (δ h) R (u h)) C := by
        unfold G pw
        exact continuousOn_finsetSum _ fun s _ => continuousOn_const.mul
          (Real.continuous_exp.comp_continuousOn (continuousOn_const.mul (hlog hn.le s)))
      exact continuousOn_const.mul
        (hG.log fun u _ => (G_pos (hπ h) (hπ1 h) _ _ _).ne')
  have hcont : ContinuousOn (Obj θ c π δ R S) C := by
    have h1 : ContinuousOn (fun u : Hh → J → ℝ => ∑ h, S h * Val (π h) (δ h) R (u h)) C :=
      continuousOn_finsetSum _ fun h _ => continuousOn_const.mul (hval h)
    have h2 : Continuous (fun u : Hh → J → ℝ => ∑ j, (c j * (∑ h, u h j) +
        (∑ h, u h j) ^ 2 / (2 * θ j))) := by
      fun_prop
    exact h1.sub h2.continuousOn
  obtain ⟨u, huC, hmax⟩ := hcpt.exists_isMaxOn ⟨r, hmem⟩ hcont
  refine ⟨u, huC.1, hdom u huC, fun v hv hd => ?_⟩
  by_cases hge : E ≤ Obj θ c π δ R S v
  · exact hmax (hin v hv hd hge)
  · push Not at hge
    exact le_trans hge.le (hmax hmem)

/-- (iii) At a maximiser state wealth is positive. -/
theorem interior [Nonempty Hh] (hθ : ∀ j, 0 < θ j) (hc0 : ∀ j, 0 ≤ c j) (hK : ∀ j, 0 < K j)
    (hS : ∀ h, 0 < S h) (hπ : ∀ h s, 0 < π h s) (hπ1 : ∀ h, ∑ s, π h s = 1)
    (hδ : ∀ h, -1 < δ h) (hR : ∀ s j, 0 ≤ R s j) (hcov : ∀ s, ∃ j, 0 < R s j)
    {u : Hh → J → ℝ} (hf : Feas K u) (hd : ∀ h, Dom (π h) (δ h) R (u h))
    (hopt : ∀ v : Hh → J → ℝ, Feas K v → (∀ h, Dom (π h) (δ h) R (v h)) →
      Obj θ c π δ R S v ≤ Obj θ c π δ R S u) (h : Hh) (z : Sx) : 0 < W R (u h) z := by
  rcases lt_or_ge (δ h) 0 with hn | hn
  swap
  · exact (hd h).1 hn z
  by_contra hcon
  have hu0 : ∀ m x, 0 ≤ W R (u m) x := fun m x => wealth_nonneg hR (hf.1 m) x
  have hW0 : W R (u h) z = 0 := le_antisymm (not_lt.1 hcon) (hu0 h z)
  set r : Hh → J → ℝ := even K with hr
  have hrf : Feas K r := even_feas hK
  have hrW : ∀ m x, 0 < W R (r m) x := even_pos hK hR hcov
  have he0 : 0 < -δ h := neg_pos.2 hn
  have he1 : -δ h < 1 := by have := hδ h; linarith
  have hg0 : 0 < ∑ s, π h s * W R (u h) s ^ (-δ h) := (hd h).2 hn
  set k := π h z * W R (r h) z ^ (-δ h) / ∑ s, π h s * W R (u h) s ^ (-δ h) with hk
  have hk0 : 0 < k :=
    div_pos (mul_pos (hπ h z) (Real.rpow_pos_of_pos (hrW h z) _)) hg0
  set a := S h * (1 / (-δ h) * (k / (1 + k))) with ha
  have ha0 : 0 < a := mul_pos (hS h) (mul_pos (one_div_pos.2 he0) (div_pos hk0 (by linarith)))
  set b := 2 * (∑ h, S h) + costs θ c r with hb
  have hb0 : 0 ≤ b := add_nonneg (mul_nonneg two_pos.le (Finset.sum_nonneg fun h _ => (hS h).le))
    (costs_nonneg hθ hc0 hrf)
  obtain ⟨t, ht0, ht2, hlt⟩ := small_step ha0 hb0 he0 he1
  have ht1 : 0 < 1 - t := by linarith
  have hlh := log_half ht0.le ht2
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
    exact add_pos_of_nonneg_of_pos (mul_nonneg ht1.le (hu0 m x)) (mul_pos ht0 (hrW m x))
  have hpd : ∀ m, Dom (π m) (δ m) R (p m) := fun m => dom_of_pos (hπ m) (hπ1 m) (hpW m)
  have hlogm : ∀ m, Real.log (1 - t) + Val (π m) (δ m) R (u m) ≤ Val (π m) (δ m) R (p m) :=
    fun m => shrink (hπ m) (hπ1 m) (hu0 m) (hd m) ht1 fun x => by
      rw [hWp]; linarith [mul_pos ht0 (hrW m x)]
  have hgain : Real.log (1 - t) + Val (π h) (δ h) R (u h)
      + 1 / (-δ h) * (k / (1 + k)) * t ^ (-δ h) ≤ Val (π h) (δ h) R (p h) := by
    have h1 := gain (hπ h) he0 (hu0 h) (hrW h) hW0 hg0 ht0 ht2 hk
    rw [val_neg hn, val_neg hn]
    unfold Ge
    simp only [hWp]
    exact h1
  have hm : ∀ m, S m * Val (π m) (δ m) R (u m) - 2 * t * S m
      + (if m = h then a * t ^ (-δ h) else 0) ≤ S m * Val (π m) (δ m) R (p m) := fun m => by
    by_cases hmh : m = h
    · subst hmh
      simp only [↓reduceIte]
      have := mul_le_mul_of_nonneg_left hgain (hS m).le
      have h2 := mul_le_mul_of_nonneg_left hlh (hS m).le
      rw [ha]
      linarith
    · simp only [hmh, ↓reduceIte, add_zero]
      have := mul_le_mul_of_nonneg_left (hlogm m) (hS m).le
      have h2 := mul_le_mul_of_nonneg_left hlh (hS m).le
      linarith
  have hsum := Finset.sum_le_sum fun m (_ : m ∈ Finset.univ) => hm m
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    Finset.sum_ite_eq' Finset.univ h] at hsum
  simp only [Finset.mem_univ, ↓reduceIte] at hsum
  have hcm : costs θ c p ≤ costs θ c u + t * costs θ c r :=
    costs_move hθ hc0 hf ht0.le (by linarith)
  have hfin := hopt p hpf hpd
  unfold Obj at hfin
  have e : b * t = 2 * t * (∑ m, S m) + t * costs θ c r := by rw [hb]; ring
  linarith

/-- The variational inequality at an interior maximiser. -/
theorem mixed_vi (hθ : ∀ j, 0 < θ j) (hπ : ∀ h s, 0 < π h s) (hπ1 : ∀ h, ∑ s, π h s = 1)
    (hR : ∀ s j, 0 ≤ R s j) {u : Hh → J → ℝ} (hf : Feas K u) (hW : ∀ h s, 0 < W R (u h) s)
    (hopt : ∀ v : Hh → J → ℝ, Feas K v → (∀ h s, 0 < W R (v h) s) →
      ∑ h, S h * Cq (π h) (δ h) R (v h) - costs θ c v
        ≤ ∑ h, S h * Cq (π h) (δ h) R (u h) - costs θ c u)
    {v : Hh → J → ℝ} (hv : Feas K v) :
    ∑ j, ∑ h, (mrs (π h) (δ h) R (S h) (u h) j - (c j + (∑ k, u k j) / θ j))
      * (v h j - u h j) ≤ 0 := by
  set X : J → ℝ := fun j => ∑ h, u h j with hX
  set D : J → ℝ := fun j => ∑ h, (v h j - u h j) with hD
  set d : Hh → Sx → ℝ := fun h s => W R (v h) s - W R (u h) s with hdd
  set p : ℝ → Hh → J → ℝ := fun t h j => u h j + t * (v h j - u h j) with hp
  have hWp : ∀ t h s, W R (p t h) s = W R (u h) s + t * d h s := fun t h s =>
    W_seg R (u h) (v h) t s
  have hXp : ∀ t j, ∑ h, p t h j = X j + t * D j := fun t j => by
    simp only [hp, hX, hD, Finset.sum_add_distrib, ← Finset.mul_sum]
  set g : ℝ → ℝ := fun t => (∑ h, S h * (if δ h = 0
      then ∑ s, π h s * Real.log (W R (u h) s + t * d h s)
      else -(1 / δ h) * Real.log (∑ s, π h s *
        Real.exp (-δ h * Real.log (W R (u h) s + t * d h s)))))
    - ∑ j, (c j * (X j + t * D j) + (X j + t * D j) ^ 2 / (2 * θ j)) with hgdef
  have hg : ∀ t, ∑ h, S h * Cq (π h) (δ h) R (p t h) - costs θ c (p t) = g t := fun t => by
    simp only [Cq, logU, G, pw, costs, hWp, hXp, hgdef]
  have hg0 : g 0 = ∑ h, S h * Cq (π h) (δ h) R (u h) - costs θ c u := by
    simp only [hgdef, zero_mul, add_zero, Cq, logU, G, pw, costs, hX]
  have hder : HasDerivAt g ((∑ h, S h * ((∑ s, kw (π h) (δ h) R (u h) s * d h s)
      / G (π h) (δ h) R (u h))) - ∑ j, (c j * D j + X j * D j / θ j)) 0 := by
    refine HasDerivAt.sub (HasDerivAt.fun_sum fun h _ => HasDerivAt.const_mul _
      (cq_deriv (hπ h) (hπ1 h) (δ h) (hW h) (d h))) (HasDerivAt.fun_sum fun j _ => ?_)
    have h1 : HasDerivAt (fun t : ℝ => X j + t * D j) (D j) 0 := by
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
        rw [hWp]; simp only [hdd]; ring
      rw [e]
      exact add_pos_of_pos_of_nonneg (mul_pos ht1 (hW h s))
        (mul_nonneg ht0 (wealth_nonneg hR (hv.1 h) s))
  have hD0 := IncompleteMarketsExistence.deriv_nonpos g _ hder hle
  have e1 : ∀ h, S h * ((∑ s, kw (π h) (δ h) R (u h) s * d h s) / G (π h) (δ h) R (u h))
      = ∑ j, mrs (π h) (δ h) R (S h) (u h) j * (v h j - u h j) := fun h => by
    rw [mrs_dot]
    have e3 : ∀ s, W R (fun j => v h j - u h j) s = d h s := fun s => by
      simp only [hdd, W, mul_sub, Finset.sum_sub_distrib]
    simp only [e3]
    ring
  have e4 : ∑ j, ∑ h, (mrs (π h) (δ h) R (S h) (u h) j - (c j + X j / θ j)) * (v h j - u h j)
      = (∑ h, S h * ((∑ s, kw (π h) (δ h) R (u h) s * d h s) / G (π h) (δ h) R (u h)))
        - ∑ j, (c j * D j + X j * D j / θ j) := by
    simp only [e1]
    rw [Finset.sum_comm (s := (Finset.univ : Finset Hh)), ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [sub_mul, Finset.sum_sub_distrib, hD, ← Finset.mul_sum]
    ring
  rw [e4]; exact hD0

/-- (iv) Existence. -/
theorem mixed_exists [Nonempty Hh] (hθ : ∀ j, 0 < θ j) (hc0 : ∀ j, 0 ≤ c j)
    (hK : ∀ j, 0 < K j) (hS : ∀ h, 0 < S h) (hπ : ∀ h s, 0 < π h s)
    (hπ1 : ∀ h, ∑ s, π h s = 1) (hδ : ∀ h, -1 < δ h) (hR : ∀ s j, 0 ≤ R s j)
    (hcov : ∀ s, ∃ j, 0 < R s j) (hpay : ∀ j, ∃ s, 0 < R s j) :
    ∃ q u, CEq θ K c π δ R S q u := by
  obtain ⟨u, hf, hd, hopt⟩ :=
    programme (θ := θ) (c := c) (δ := δ) hθ hc0 hK hS hπ hπ1 hR hcov
  have hW := interior hθ hc0 hK hS hπ hπ1 hδ hR hcov hf hd hopt
  obtain ⟨q, e⟩ := of_vi (δ := δ) hθ hK hS hπ hπ1 hR hpay hf hW fun v hv =>
    mixed_vi hθ hπ hπ1 hR hf hW (fun w hw hWw => by
      have h1 := hopt w hw fun h => dom_of_pos (hπ h) (hπ1 h) (hWw h)
      unfold Obj at h1
      simp only [val_eq (hWw _), val_eq (hW _)] at h1
      exact h1) hv
  exact ⟨q, u, e⟩

/-- (v) Uniqueness. -/
theorem mixed_unique (hθ : ∀ j, 0 < θ j) (hS : ∀ h, 0 < S h) (hπ : ∀ h s, 0 < π h s)
    (hπ1 : ∀ h, ∑ s, π h s = 1) (hδ : ∀ h, -1 < δ h) {q q' : J → ℝ} {u u' : Hh → J → ℝ}
    (e1 : CEq θ K c π δ R S q u) (e2 : CEq θ K c π δ R S q' u') :
    (∀ h s, W R (u h) s = W R (u' h) s) ∧ (∀ j, ∑ h, u h j = ∑ h, u' h j) ∧
      ∀ j, 0 < ∑ h, u h j → q j = q' j :=
  unique_of_house hθ e1 e2 fun h =>
    house_any (hπ h) (hπ1 h) (hδ h) (hS h) (e1.kkt h) (e2.kkt h)

end programme

end MixedCrra

end

#print axioms MixedCrra.grad_any
#print axioms MixedCrra.bound_all
#print axioms MixedCrra.mixed_optimal
#print axioms MixedCrra.house_any
#print axioms MixedCrra.gain
#print axioms MixedCrra.programme
#print axioms MixedCrra.interior
#print axioms MixedCrra.mixed_vi
#print axioms MixedCrra.mixed_exists
#print axioms MixedCrra.mixed_unique
