import ExactClaims

/-! Stage 519 (draft): claiming too little, damage done on purpose, and side deals.

Same claims pool as stages 502, 513 and 518.

(i) `underclaim`: a larger claim never lowers the member's resources before fines, so claiming less than the loss
    never pays.
(ii) `res_fund_mono`: a smaller fund never helps.
(iii) `damage_never`: destroying income `x`, which lowers own resources by `(1−τ) x` and the fund by `τ x` and allows
      a claim `cov x`, never pays if `cov + τ ≤ 1`.
(iv) `damage_iff`: where the fund still covers all claims, it pays exactly when `(cov + τ)(1 − 1/N) > 1`.
(v) `coalition_sum`: the members of a coalition together face the same problem as one member with the total loss and
    a refund share `n/N`.
(vi) `coalition_truthful`: if `1 ≤ a F` and the fine is on the coalition's whole false claim, the coalition's total
     is best when it is honest.
(vii) `no_side_deal`: then no division of the proceeds, with transfers that may depend on the audit, makes every
      member of the coalition better off than any division of the honest total.

Limits: one state, known when filing; the coalition is audited as a whole; damage is to income, and whoever does it
is not identified or punished; bribes to auditors are not covered. -/
noncomputable section
open scoped BigOperators
open scoped Classical

namespace FalseLosses
open ClaimsCycle HonestPool HonestClaims ExactClaims

/-- Resources in terms of the amount paid out in total and the payment rate. -/
theorem res_eq {P O m N l d : ℝ} (hP : 0 ≤ P) :
    res P O m N l d = m + P / N + (1 - 1 / N) * min (O + l + d) P
      - frac P (O + l + d) * O := by
  have h1 := frac_mul (L := O + l + d) hP
  have h2 : frac P (O + l + d) * (l + d) = min (O + l + d) P - frac P (O + l + d) * O := by
    rw [← h1]; ring
  unfold res
  rw [h2, h1]
  ring

/-- (i) A larger claim never lowers resources before fines. -/
theorem underclaim {P O m N l d d' : ℝ} (hP : 0 ≤ P) (hO : 0 ≤ O) (hN : 1 ≤ N) (h : d ≤ d') :
    res P O m N l d ≤ res P O m N l d' := by
  have hg : 0 ≤ 1 - 1 / N := sub_nonneg.2 ((div_le_one (by linarith)).2 hN)
  have hL : O + l + d ≤ O + l + d' := by linarith
  have h1 := mul_le_mul_of_nonneg_left (min_le_min_right P hL) hg
  have h2 := mul_le_mul_of_nonneg_right (frac_anti hP hL) hO
  rw [res_eq hP, res_eq hP]
  linarith

theorem frac_fund_mono {P P' L : ℝ} (hP : 0 ≤ P) (h : P ≤ P') : frac P L ≤ frac P' L := by
  rcases le_or_gt L P' with h1 | h1
  · have e : frac P' L = 1 := paid_in_full h1
    rw [e]; exact frac_le_one hP
  · have hP' : 0 ≤ P' := le_trans hP h
    rw [(pro_rata hP (lt_of_le_of_lt h h1)).1, (pro_rata hP' h1).1]
    exact div_le_div_of_nonneg_right h (le_trans hP' h1.le)

/-- (ii) A smaller fund never helps. -/
theorem res_fund_mono {P P' O m N l d : ℝ} (hP : 0 ≤ P) (h : P ≤ P') (hN : 0 ≤ N)
    (hc : 0 ≤ l + d) : res P O m N l d ≤ res P' O m N l d := by
  have hP' : 0 ≤ P' := le_trans hP h
  have h1 := mul_le_mul_of_nonneg_right (frac_fund_mono (L := O + l + d) hP h) hc
  have h2 : (P - frac P (O + l + d) * (O + l + d)) / N
      ≤ (P' - frac P' (O + l + d) * (O + l + d)) / N := by
    refine div_le_div_of_nonneg_right ?_ hN
    rw [frac_mul hP, frac_mul hP']
    rcases le_total (O + l + d) P with a | a
    · rw [min_eq_left a, min_eq_left (le_trans a h)]; linarith
    · rw [min_eq_right a]
      have := min_le_right (O + l + d) P'
      linarith
  unfold res
  linarith

/-- (iii) Damage never pays if coverage and contribution together are at most one. -/
theorem damage_never {P O m N l x cov τ : ℝ} (hN : 0 ≤ N) (hl : 0 ≤ l) (hx : 0 ≤ x)
    (hcov : 0 ≤ cov) (hτ : 0 ≤ τ) (hPx : 0 ≤ P - τ * x) (h : cov + τ ≤ 1) :
    res (P - τ * x) O (m - (1 - τ) * x) N l (cov * x) ≤ res P O m N l 0 := by
  have hcx := mul_nonneg hcov hx
  have hτx := mul_nonneg hτ hx
  have h1 := exaggerate_le (O := O) (m := m - (1 - τ) * x) hPx hN hl hcx
  have h2 : res (P - τ * x) O (m - (1 - τ) * x) N l 0 ≤ res P O (m - (1 - τ) * x) N l 0 :=
    res_fund_mono hPx (by linarith) hN (by linarith)
  have h3 : res P O (m - (1 - τ) * x) N l 0 = res P O m N l 0 - (1 - τ) * x := by
    unfold res; ring
  have h4 : 0 ≤ (1 - (cov + τ)) * x := mul_nonneg (by linarith) hx
  linarith

/-- (iv) Where the fund covers everything, when damage pays. -/
theorem damage_iff {P O m N l x cov τ : ℝ} (hx : 0 < x) (hcov : 0 ≤ cov)
    (hslack : O + l + cov * x ≤ P - τ * x) (hτ : 0 ≤ τ) :
    res P O m N l 0 < res (P - τ * x) O (m - (1 - τ) * x) N l (cov * x)
      ↔ 1 < (cov + τ) * (1 - 1 / N) := by
  have hcx := mul_nonneg hcov hx.le
  have hτx := mul_nonneg hτ hx.le
  rw [res_solvent (by linarith), res_solvent hslack]
  have e : m - (1 - τ) * x + (l + cov * x) + (P - τ * x - (O + l + cov * x)) / N
      = m + (l + 0) + (P - (O + l + 0)) / N + x * ((cov + τ) * (1 - 1 / N) - 1) := by ring
  rw [e]
  constructor
  · intro h
    by_contra hc
    have := mul_nonpos_of_nonneg_of_nonpos hx.le (sub_nonpos.2 (not_lt.1 hc))
    linarith
  · intro h
    have := mul_pos hx (sub_pos.2 h)
    linarith

variable {Hh : Type*}

/-- (v) A coalition's total. `T` is what everyone together files. -/
theorem coalition_sum (G : Finset Hh) {P N T : ℝ} (m l d : Hh → ℝ) :
    ∑ h ∈ G, res P (T - (l h + d h)) (m h) N (l h) (d h)
      = res P (T - ∑ h ∈ G, (l h + d h)) (∑ h ∈ G, m h) (N / G.card) (∑ h ∈ G, l h)
        (∑ h ∈ G, d h) := by
  have e1 : ∀ h, T - (l h + d h) + l h + d h = T := fun h => by ring
  have e2 : T - ∑ h ∈ G, (l h + d h) + ∑ h ∈ G, l h + ∑ h ∈ G, d h = T := by
    rw [Finset.sum_add_distrib]; ring
  unfold res
  simp only [e1, e2, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
  rw [div_div_eq_mul_div]
  ring

/-- (vi) The coalition's total is best when it is honest. -/
theorem coalition_truthful {a F P O N : ℝ} (G : Finset Hh) {m l d : Hh → ℝ} (ha0 : 0 < a)
    (ha1 : a < 1) (hF : 1 ≤ a * F) (hP : 0 ≤ P) (hN : 0 ≤ N) (hl : ∀ h ∈ G, 0 ≤ l h)
    (hd : ∀ h ∈ G, 0 ≤ d h)
    (hx : 0 < res P O (∑ h ∈ G, m h) (N / G.card) (∑ h ∈ G, l h) 0)
    (hp : 0 < res P O (∑ h ∈ G, m h) (N / G.card) (∑ h ∈ G, l h) (∑ h ∈ G, d h)
      - F * ∑ h ∈ G, d h) :
    value a F P O (∑ h ∈ G, m h) (N / G.card) (∑ h ∈ G, l h) (∑ h ∈ G, d h)
      ≤ value a F P O (∑ h ∈ G, m h) (N / G.card) (∑ h ∈ G, l h) 0 :=
  truthful ha0 ha1 hF hP (div_nonneg hN (Nat.cast_nonneg _)) (Finset.sum_nonneg hl)
    (Finset.sum_nonneg hd) hx hp

/-- Weighted logs of a division are at most the log of the total. -/
theorem division_le (G : Finset Hh) {x r : Hh → ℝ} {R : ℝ} (hx : ∀ h ∈ G, 0 < x h)
    (hr : ∀ h ∈ G, 0 < r h) (hT : 0 < ∑ h ∈ G, x h) (hR : ∑ h ∈ G, r h ≤ R) (hR0 : 0 < R) :
    ∑ h ∈ G, x h * (Real.log (r h) - Real.log (x h))
      ≤ (∑ h ∈ G, x h) * (Real.log R - Real.log (∑ h ∈ G, x h)) := by
  set T := ∑ h ∈ G, x h with hTd
  have hterm : ∀ h ∈ G, x h * (Real.log (r h) - Real.log (x h))
      ≤ x h * (Real.log R - Real.log T) + (r h * (T / R) - x h) := fun h hh => by
    have h1 := hx h hh
    have h2 := hr h hh
    have h3 := Real.log_le_sub_one_of_pos (div_pos (mul_pos h2 hT) (mul_pos h1 hR0))
    rw [Real.log_div (mul_pos h2 hT).ne' (mul_pos h1 hR0).ne', Real.log_mul h2.ne' hT.ne',
      Real.log_mul h1.ne' hR0.ne'] at h3
    have h4 := mul_le_mul_of_nonneg_left h3 h1.le
    have h5 : x h * (r h * T / (x h * R) - 1) = r h * (T / R) - x h := by
      have e1 := h1.ne'
      have e2 := hR0.ne'
      field_simp
    rw [h5] at h4
    linarith
  refine le_trans (Finset.sum_le_sum hterm) ?_
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.sum_mul, ← hTd]
  have h6 : (∑ h ∈ G, r h) * (T / R) ≤ R * (T / R) :=
    mul_le_mul_of_nonneg_right hR (div_pos hT hR0).le
  have h7 : R * (T / R) = T := by field_simp
  linarith

/-- (vii) No side deal makes every member better off. -/
theorem no_side_deal {a F P O M N L D : ℝ} {G : Finset Hh} (hG : G.Nonempty) (ha0 : 0 < a)
    (ha1 : a < 1) (hF : 1 ≤ a * F) (hP : 0 ≤ P) (hN : 0 ≤ N) (hL : 0 ≤ L) (hD : 0 ≤ D)
    {x r r' : Hh → ℝ} (hx : ∀ h ∈ G, 0 < x h) (hr : ∀ h ∈ G, 0 < r h) (hr' : ∀ h ∈ G, 0 < r' h)
    (hxs : ∑ h ∈ G, x h = res P O M (N / G.card) L 0)
    (hrs : ∑ h ∈ G, r h ≤ res P O M (N / G.card) L D)
    (hrs' : ∑ h ∈ G, r' h ≤ res P O M (N / G.card) L D - F * D) :
    ∃ h ∈ G, (1 - a) * Real.log (r h) + a * Real.log (r' h) ≤ Real.log (x h) := by
  by_contra hc
  push Not at hc
  have hT : 0 < ∑ h ∈ G, x h := Finset.sum_pos hx hG
  have hR : 0 < res P O M (N / G.card) L D := lt_of_lt_of_le (Finset.sum_pos hr hG) hrs
  have hR' : 0 < res P O M (N / G.card) L D - F * D :=
    lt_of_lt_of_le (Finset.sum_pos hr' hG) hrs'
  have h1 := mul_le_mul_of_nonneg_left (division_le G hx hr hT hrs hR) (sub_pos.2 ha1).le
  have h2 := mul_le_mul_of_nonneg_left (division_le G hx hr' hT hrs' hR') ha0.le
  have h3 := truthful (a := a) (F := F) (O := O) (m := M) (N := N / G.card) ha0 ha1 hF hP
    (div_nonneg hN (Nat.cast_nonneg _)) hL hD (by rw [← hxs]; exact hT) hR'
  rw [value_zero, ← hxs] at h3
  unfold value at h3
  have h4 := mul_le_mul_of_nonneg_left h3 hT.le
  have h5 : 0 < ∑ h ∈ G, x h * ((1 - a) * Real.log (r h) + a * Real.log (r' h)
      - Real.log (x h)) :=
    Finset.sum_pos (fun h hh => mul_pos (hx h hh) (sub_pos.2 (hc h hh))) hG
  have h6 : ∑ h ∈ G, x h * ((1 - a) * Real.log (r h) + a * Real.log (r' h) - Real.log (x h))
      = (1 - a) * (∑ h ∈ G, x h * (Real.log (r h) - Real.log (x h)))
        + a * (∑ h ∈ G, x h * (Real.log (r' h) - Real.log (x h))) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun h _ => by ring
  rw [h6] at h5
  nlinarith

end FalseLosses

end

#print axioms FalseLosses.underclaim
#print axioms FalseLosses.res_fund_mono
#print axioms FalseLosses.damage_never
#print axioms FalseLosses.damage_iff
#print axioms FalseLosses.coalition_sum
#print axioms FalseLosses.coalition_truthful
#print axioms FalseLosses.no_side_deal
