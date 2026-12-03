import OverlapHeteroExistence

/-! Stage 492 (draft): protection funding determined inside the ownership equilibrium.

A mutual protection pool is one of the issues `p` of the stage-490 equilibrium. A member's
contribution is `q_p u_hp`, the pool's capital is its financed capacity `X_p = Σ_h u_hp`, its price
is `q_p`, and it pays `R s p` per unit in state `s`. Existence, uniqueness of pool capital, and the
price of cover when the pool is financed are therefore stage 490. This stage says when the pool
is financed and how much it protects.

(i) `issue_covers_cost`: the proceeds of every issue, the pool included, cover its real cost.
(ii) `wealth_lower`: `S_h π_hs R_sj ≤ q_j W_hs` for every household, state and issue, so the price of
     cover bounds from below the wealth of every household in every state the pool covers.
(iii) `interior_price`: a financed issue below capacity is priced at marginal cost `c_j + X_j/θ_j`.
(iv) `pool_financed`: if in one covered state the other issues at full capacity pay in total less
     than `Σ_h S_h π_hs R_sp / c_p`, the pool is financed.
(v) `pool_threshold`: exact case. A productive issue pays `1` in the normal state and `ℓ` in the loss
    state and has no start-up cost; the pool pays `1` in the loss state only. With a common loss
    probability `p`, the pool is financed exactly when `θ (ℓ c)² < p² Σ_h S_h`.

Limits: the pool covers shared states, not one household's private loss; its cover is fully
funded capacity, so there is no promise beyond the capital raised; moral hazard, adverse selection
and claim verification are not in this stage. Households may choose to contribute nothing. -/
noncomputable section
open scoped BigOperators
open scoped Classical

namespace ProtectionFunding
open OverlapUniqueness OverlapHeteroExistence

variable {Sx J Hh : Type*} [Fintype Sx] [Fintype J] [Fintype Hh]

/-- (i) Proceeds cover real cost. -/
theorem issue_covers_cost {θ K c : J → ℝ} (hθ : ∀ j, 0 < θ j) (hK : ∀ j, 0 < K j)
    {π : Hh → Sx → ℝ} {R : Sx → J → ℝ} {S : Hh → ℝ} {q : J → ℝ} {u : Hh → J → ℝ}
    (e : SelEq θ K c π R S q u) (j : J) :
    c j * (∑ h, u h j) + (∑ h, u h j) ^ 2 / (2 * θ j) ≤ q j * ∑ h, u h j := by
  have h := supplyC_optimal (c := c j) (q := q j) (hθ j) (hK j) le_rfl (hK j).le
  rw [← e.clears j] at h
  simp only [mul_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div,
    add_zero, sub_zero] at h
  linarith

/-- (ii) The price of an issue bounds wealth from below in the states it pays in. -/
theorem wealth_lower {θ K c : J → ℝ} {π : Hh → Sx → ℝ} {R : Sx → J → ℝ} {S : Hh → ℝ}
    (hS : ∀ h, 0 < S h) (hπ : ∀ h s, 0 < π h s) (hR : ∀ s j, 0 ≤ R s j)
    {q : J → ℝ} {u : Hh → J → ℝ} (e : SelEq θ K c π R S q u) (h : Hh) (s : Sx) (j : J) :
    S h * (π h s * R s j) ≤ q j * W R (u h) s := by
  have h1 : S h * (π h s * R s j / W R (u h) s) ≤ resv (π h) R (S h) (u h) j :=
    mul_le_mul_of_nonneg_left (Finset.single_le_sum
      (f := fun s => π h s * R s j / W R (u h) s)
      (fun t _ => div_nonneg (mul_nonneg (hπ h t).le (hR t j)) ((e.kelly h).wpos t).le)
      (Finset.mem_univ s)) (hS h).le
  have h2 := le_trans h1 ((e.kelly h).foc_le j)
  rw [← mul_div_assoc, div_le_iff₀ ((e.kelly h).wpos s)] at h2
  exact h2

/-- (iii) A financed issue below capacity is priced at marginal cost. -/
theorem interior_price {θ K c : J → ℝ} (hθ : ∀ j, 0 < θ j) (hK : ∀ j, 0 < K j)
    {π : Hh → Sx → ℝ} {R : Sx → J → ℝ} {S : Hh → ℝ} {q : J → ℝ} {u : Hh → J → ℝ}
    (e : SelEq θ K c π R S q u) {j : J} (h0 : 0 < ∑ h, u h j) (h1 : ∑ h, u h j < K j) :
    q j = c j + (∑ h, u h j) / θ j := by
  have hq := (funded_iff hθ hK e j).1 h0
  have hx : ∑ h, u h j = min (θ j * (q j - c j)) (K j) := by
    rw [e.clears j]; unfold supplyC; rw [max_eq_left (by linarith)]
  have hx' : ∑ h, u h j = θ j * (q j - c j) := by
    rcases min_choice (θ j * (q j - c j)) (K j) with h | h
    · rw [hx, h]
    · rw [h] at hx; linarith
  rw [hx', mul_div_cancel_left₀ _ (hθ j).ne']
  ring

omit [Fintype Sx] in
/-- Total wealth in a state is total output. -/
theorem wealth_sum (R : Sx → J → ℝ) (u : Hh → J → ℝ) (s : Sx) :
    ∑ h, W R (u h) s = ∑ j, R s j * ∑ h, u h j := by
  unfold W
  rw [Finset.sum_comm]
  simp only [Finset.mul_sum]

/-- (iv) Severe enough losses make members finance the pool. -/
theorem pool_financed {θ K c : J → ℝ} (hθ : ∀ j, 0 < θ j) (hK : ∀ j, 0 < K j)
    {π : Hh → Sx → ℝ} {R : Sx → J → ℝ} {S : Hh → ℝ}
    (hS : ∀ h, 0 < S h) (hπ : ∀ h s, 0 < π h s) (hR : ∀ s j, 0 ≤ R s j)
    {q : J → ℝ} {u : Hh → J → ℝ} (e : SelEq θ K c π R S q u) (p : J) (s : Sx)
    (hsev : c p * ∑ j ∈ Finset.univ.erase p, R s j * K j < ∑ h, S h * (π h s * R s p)) :
    0 < ∑ h, u h p := by
  by_contra hn
  have hz : ∑ h, u h p = 0 := le_antisymm (not_lt.1 hn)
    (Finset.sum_nonneg fun h _ => (e.kelly h).nonneg p)
  have hq : q p ≤ c p := by
    by_contra h2
    exact hn ((funded_iff hθ hK e p).2 (not_le.1 h2))
  have h1 : ∑ h, S h * (π h s * R s p) ≤ c p * ∑ h, W R (u h) s := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun h _ => le_trans (wealth_lower hS hπ hR e h s p)
      (mul_le_mul_of_nonneg_right hq ((e.kelly h).wpos s).le)
  have h2 : ∑ h, W R (u h) s ≤ ∑ j ∈ Finset.univ.erase p, R s j * K j := by
    rw [wealth_sum, ← Finset.add_sum_erase _ _ (Finset.mem_univ p), hz, mul_zero, zero_add]
    exact Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left
      (by rw [e.clears j]; exact min_le_right _ _) (hR s j)
  have hc : 0 ≤ c p := le_trans (e.price_pos p).le hq
  linarith [mul_le_mul_of_nonneg_left h2 hc]

/-- (v) Exact threshold for one productive issue and one pool. -/
theorem pool_threshold [Nonempty Hh] {θ K c : Fin 2 → ℝ} (hθ : ∀ j, 0 < θ j)
    (hK : ∀ j, 0 < K j) (hc0 : c 0 = 0) (hc1 : 0 < c 1) {ℓ p : ℝ} (hℓ : 0 ≤ ℓ) (hp : 0 < p)
    {π : Hh → Fin 2 → ℝ} (hπ0 : ∀ h, 0 < π h 0) (hπp : ∀ h, π h 1 = p)
    (hπ1 : ∀ h, ∑ s, π h s = 1) (hbig : θ 0 * (ℓ * c 1) ≤ K 0 * p)
    {R : Fin 2 → Fin 2 → ℝ} (h00 : R 0 0 = 1) (h10 : R 1 0 = ℓ) (h01 : R 0 1 = 0)
    (h11 : R 1 1 = 1) {S : Hh → ℝ} (hS : ∀ h, 0 < S h)
    {q : Fin 2 → ℝ} {u : Hh → Fin 2 → ℝ} (e : SelEq θ K c π R S q u) :
    0 < ∑ h, u h 1 ↔ θ 0 * (ℓ * c 1) ^ 2 < p ^ 2 * ∑ h, S h := by
  have hW0 : ∀ h, W R (u h) 0 = u h 0 := fun h => by
    unfold W; rw [Fin.sum_univ_two, h00, h01]; ring
  have hW1 : ∀ h, W R (u h) 1 = ℓ * u h 0 + u h 1 := fun h => by
    unfold W; rw [Fin.sum_univ_two, h10, h11]; ring
  have hu0 : ∀ h, 0 < u h 0 := fun h => hW0 h ▸ (e.kelly h).wpos 0
  have hq0 := e.price_pos 0
  have hX0 : ∑ h, u h 0 = min (θ 0 * q 0) (K 0) := by
    rw [e.clears 0]; unfold supplyC; rw [hc0, sub_zero, max_eq_left hq0.le]
  have hf0 : 0 < ∑ h, u h 0 := Finset.sum_pos (fun h _ => hu0 h) Finset.univ_nonempty
  have hsp : q 0 * (∑ h, u h 0) + q 1 * (∑ h, u h 1) = ∑ h, S h := by
    rw [← Fin.sum_univ_two fun j => q j * ∑ h, u h j]
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun h _ => (e.kelly h).budget
  have hr1 : ∀ h, resv (π h) R (S h) (u h) 1 = S h * (p / W R (u h) 1) := fun h => by
    unfold resv; rw [Fin.sum_univ_two, h01, h11, hπp]; ring
  constructor
  · intro h1
    have hq1 := (funded_iff hθ hK e 1).1 h1
    obtain ⟨h, hh⟩ : ∃ h, 0 < u h 1 := by
      by_contra hc
      push Not at hc
      exact absurd (Finset.sum_nonpos fun h _ => hc h) (not_le.2 h1)
    have hw1 := (e.kelly h).wpos 1
    have a1 : S h * p = q 1 * W R (u h) 1 := by
      have := (e.kelly h).foc_eq 1 hh
      rw [hr1, ← mul_div_assoc, div_eq_iff hw1.ne'] at this
      exact this
    have a2 : q 0 * u h 0 = S h * π h 0 + ℓ * q 1 * u h 0 := by
      have h2 := (e.kelly h).foc_eq 0 (hu0 h)
      unfold resv at h2
      rw [Fin.sum_univ_two, h00, h10, hπp, hW0] at h2
      have h3 : S h * (p * ℓ / W R (u h) 1) = ℓ * q 1 := by
        rw [show S h * (p * ℓ / W R (u h) 1) = ℓ * (S h * p) / W R (u h) 1 by ring, a1]
        field_simp
      have hne := (hu0 h).ne'
      rw [← h2, mul_add, h3]
      field_simp
    have hsum : π h 0 + p = 1 := by
      have := hπ1 h; rw [Fin.sum_univ_two, hπp] at this; exact this
    have hb : ℓ * c 1 ≤ q 0 * p := by
      have h2 : ℓ * q 1 * u h 0 ≤ q 0 * p * u h 0 := by
        have e1 : q 0 * p * u h 0 = (S h * p) * π h 0 + ℓ * q 1 * u h 0 * p := by
          linear_combination p * a2
        rw [e1, a1, hW1]
        have e2 : q 1 * (ℓ * u h 0 + u h 1) * π h 0 + ℓ * q 1 * u h 0 * p
            = ℓ * q 1 * u h 0 * (π h 0 + p) + q 1 * u h 1 * π h 0 := by ring
        rw [e2, hsum]
        have := mul_pos (mul_pos (e.price_pos 1) hh) (hπ0 h)
        linarith
      have h3 := le_of_mul_le_mul_right h2 (hu0 h)
      exact le_trans (mul_le_mul_of_nonneg_left hq1.le hℓ) h3
    have hx : θ 0 * (ℓ * c 1) ≤ (∑ h, u h 0) * p := by
      rw [hX0]
      rcases min_choice (θ 0 * q 0) (K 0) with h2 | h2
      · rw [h2, mul_assoc]; exact mul_le_mul_of_nonneg_left hb (hθ 0).le
      · rw [h2]; exact hbig
    have h2 : (ℓ * c 1) * (θ 0 * (ℓ * c 1)) ≤ (q 0 * p) * ((∑ h, u h 0) * p) :=
      mul_le_mul hb hx (mul_nonneg (hθ 0).le (mul_nonneg hℓ hc1.le)) (mul_pos hq0 hp).le
    have h3 : 0 < p ^ 2 * (q 1 * ∑ h, u h 1) :=
      mul_pos (pow_pos hp 2) (mul_pos (e.price_pos 1) h1)
    rw [← hsp]
    nlinarith
  · intro h1
    by_contra hn
    have hz : ∑ h, u h 1 = 0 := le_antisymm (not_lt.1 hn)
      (Finset.sum_nonneg fun h _ => (e.kelly h).nonneg 1)
    have hzh : ∀ h, u h 1 = 0 := fun h =>
      (Finset.sum_eq_zero_iff_of_nonneg fun k _ => (e.kelly k).nonneg 1).1 hz h (Finset.mem_univ h)
    have hq1 : q 1 ≤ c 1 := by
      by_contra h2
      exact hn ((funded_iff hθ hK e 1).2 (not_le.1 h2))
    have a : ∀ h, S h * p ≤ c 1 * ℓ * u h 0 := fun h => by
      have h2 := le_trans ((e.kelly h).foc_le 1) hq1
      rw [hr1, ← mul_div_assoc, div_le_iff₀ ((e.kelly h).wpos 1), hW1, hzh, add_zero] at h2
      linarith
    have h2 : (∑ h, S h) * p ≤ c 1 * ℓ * ∑ h, u h 0 := by
      rw [Finset.sum_mul, Finset.mul_sum]; exact Finset.sum_le_sum fun h _ => a h
    rw [hz, mul_zero, add_zero] at hsp
    have hx : ∑ h, u h 0 ≤ θ 0 * q 0 := by rw [hX0]; exact min_le_left _ _
    have h3 : (∑ h, u h 0) * (∑ h, u h 0) ≤ θ 0 * ∑ h, S h := by
      rw [← hsp, ← mul_assoc]; exact mul_le_mul_of_nonneg_right hx hf0.le
    set T := ∑ h, S h with hT
    have hTpos : 0 < T := Finset.sum_pos (fun h _ => hS h) Finset.univ_nonempty
    have h4 : (T * p) ^ 2 ≤ (c 1 * ℓ * ∑ h, u h 0) ^ 2 :=
      pow_le_pow_left₀ (mul_pos hTpos hp).le h2 2
    have h5 : (c 1 * ℓ) ^ 2 * ((∑ h, u h 0) * (∑ h, u h 0)) ≤ (c 1 * ℓ) ^ 2 * (θ 0 * T) :=
      mul_le_mul_of_nonneg_left h3 (sq_nonneg _)
    have h6 : T * (p ^ 2 * T) ≤ T * (θ 0 * (ℓ * c 1) ^ 2) := by nlinarith
    exact absurd (le_of_mul_le_mul_left h6 hTpos) (not_le.2 h1)

end ProtectionFunding

end

#print axioms ProtectionFunding.issue_covers_cost
#print axioms ProtectionFunding.wealth_lower
#print axioms ProtectionFunding.interior_price
#print axioms ProtectionFunding.pool_financed
#print axioms ProtectionFunding.pool_threshold
