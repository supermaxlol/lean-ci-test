import HonestPool
import ClaimsCycle

/-! Stage 513 (draft): honest claim filing in the cycle with claims.

In stage 502 the pool pays allowed claims in full or pro rata and returns the rest equally. Here a member may file
`d ≥ 0` above the allowed claim. With probability `a ∈ (0,1)` the filing is audited and the member pays a fine `F d`.

(i) `frac_anti`, `paid_total`: filing more lowers the payment rate and never lowers the total paid.
(ii) `exaggerate_le`: exaggerating by `d` raises resources by at most `d`, for any claims filed by others.
(iii) `truthful`: if `1 ≤ a F`, no exaggeration raises expected log resources.
(iv) `cycle_truthful`: in every state of stage 502's cycle, and in expectation with state-contingent filings,
     truthful filing is optimal for each member, whatever exaggerations the others file.
(v) `filed_truthful`: with truthful filing, payments are those of stage 502.

Limits: the fund is taken as given; income reports are stage 500. `1 ≤ a F` is sufficient, not necessary. Fines
leave the economy. Claims below the allowed amount, collusion and false losses created by damage are not covered. -/
noncomputable section
open scoped BigOperators
open scoped Classical

namespace HonestClaims
open OverlapUniqueness OverlapHeteroExistence EndogenousCycle ClaimsCycle HonestPool

/-- (i) The payment rate falls with claims. -/
theorem frac_anti {P L L' : ℝ} (hP : 0 ≤ P) (hL : L ≤ L') : frac P L' ≤ frac P L := by
  by_cases h : L ≤ P
  · have e : frac P L = 1 := paid_in_full h
    rw [e]; exact frac_le_one hP
  · have h1 : P < L := not_le.1 h
    rw [(pro_rata hP h1).1, (pro_rata hP (lt_of_lt_of_le h1 hL)).1]
    exact div_le_div_of_nonneg_left hP (lt_of_le_of_lt hP h1) hL

theorem frac_mul {P L : ℝ} (hP : 0 ≤ P) : frac P L * L = min L P := by
  by_cases h : L ≤ P
  · rw [paid_in_full h, one_mul, min_eq_left h]
  · rw [(pro_rata hP (not_le.1 h)).2, min_eq_right (not_le.1 h).le]

/-- (i) The total paid does not fall. -/
theorem paid_total {P L L' : ℝ} (hP : 0 ≤ P) (hL : L ≤ L') :
    frac P L * L ≤ frac P L' * L' := by
  rw [frac_mul hP, frac_mul hP]
  exact min_le_min hL le_rfl

/-- Resources of a member who files `l + d` when others file `O` and the fund is `P`. -/
def res (P O m N l d : ℝ) : ℝ :=
  m + frac P (O + l + d) * (l + d) + (P - frac P (O + l + d) * (O + l + d)) / N

/-- (ii) Exaggeration by `d` is worth at most `d`. -/
theorem exaggerate_le {P O m N l d : ℝ} (hP : 0 ≤ P) (hN : 0 ≤ N) (hl : 0 ≤ l) (hd : 0 ≤ d) :
    res P O m N l d ≤ res P O m N l 0 + d := by
  have hL : O + l + 0 ≤ O + l + d := by linarith
  have h1 := mul_le_mul_of_nonneg_right (frac_anti hP hL) hl
  have h2 : frac P (O + l + d) * d ≤ d := by
    have := mul_le_mul_of_nonneg_right (frac_le_one (L := O + l + d) hP) hd
    linarith
  have h3 : (P - frac P (O + l + d) * (O + l + d)) / N
      ≤ (P - frac P (O + l + 0) * (O + l + 0)) / N :=
    div_le_div_of_nonneg_right (by linarith [paid_total hP hL]) hN
  unfold res
  rw [add_zero l, mul_add]
  linarith

/-- Expected log resources when filing `d` too much. -/
def value (a F P O m N l d : ℝ) : ℝ :=
  (1 - a) * Real.log (res P O m N l d) + a * Real.log (res P O m N l d - F * d)

theorem value_zero (a F P O m N l : ℝ) :
    value a F P O m N l 0 = Real.log (res P O m N l 0) := by
  unfold value; rw [mul_zero, sub_zero]; ring

/-- (iii) Truthful filing is optimal. -/
theorem truthful {a F P O m N l d : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (hF : 1 ≤ a * F) (hP : 0 ≤ P)
    (hN : 0 ≤ N) (hl : 0 ≤ l) (hd : 0 ≤ d) (hx : 0 < res P O m N l 0)
    (hpos : 0 < res P O m N l d - F * d) :
    value a F P O m N l d ≤ value a F P O m N l 0 := by
  have hF0 : 0 ≤ F := by
    by_contra hc
    have := mul_neg_of_pos_of_neg ha0 (not_le.1 hc)
    linarith
  have h1 := exaggerate_le (O := O) (m := m) hP hN hl hd
  have hFd := mul_nonneg hF0 hd
  set x := res P O m N l 0 with hxd
  have hp2 : 0 < x + 1 * d - F * d := by linarith
  have h2 := (honest_optimal_iff ha0 ha1 hx zero_le_one).2 hF d hd hp2
  have h0 : U a F 1 x 0 = Real.log x := by unfold U; simp; ring
  have h3 : value a F P O m N l d ≤ U a F 1 x d := by
    unfold value U
    have b1 := mul_le_mul_of_nonneg_left
      (Real.log_le_log (by linarith : 0 < res P O m N l d)
        (by linarith : res P O m N l d ≤ x + 1 * d)) (sub_pos.2 ha1).le
    have b2 := mul_le_mul_of_nonneg_left
      (Real.log_le_log hpos (by linarith : res P O m N l d - F * d ≤ x + 1 * d - F * d)) ha0.le
    linarith
  rw [value_zero, ← hxd, ← h0]
  exact le_trans h3 h2

variable {Sx J Hh : Type*} [Fintype Sx] [Fintype J] [Fintype Hh]
variable (E : Economy Sx J Hh) (C : Claims Sx J Hh)

/-- Resources in state `s` when household `k` exaggerates by `e k`. -/
def filed (q : J → ℝ) (u : Hh → J → ℝ) (e : Hh → ℝ) (h : Hh) (s : Sx) : ℝ :=
  res (fund E C q u s) (∑ k ∈ Finset.univ.erase h, (allowed E C u k s + e k))
    ((1 - C.τ) * kinc E C q u h s) (Fintype.card Hh) (allowed E C u h s) (e h)

/-- (v) With truthful filing, payments are those of stage 502. -/
theorem filed_truthful (q : J → ℝ) (u : Hh → J → ℝ) (h : Hh) (s : Sx) :
    filed E C q u (fun _ => 0) h s = settled E C q u h s := by
  have e : ∑ k ∈ Finset.univ.erase h, (allowed E C u k s + 0) + allowed E C u h s + 0
      = ∑ k, allowed E C u k s := by
    simp only [add_zero]
    exact Finset.sum_erase_add _ _ (Finset.mem_univ h)
  unfold filed res settled
  rw [e, add_zero]

variable {E C}

theorem allowed_nonneg {S : Hh → ℝ} {q : J → ℝ} {u : Hh → J → ℝ}
    (e : SelEq E.θ E.K E.c E.π (net C E.R) S q u) (h : Hh) (s : Sx) : 0 ≤ allowed E C u h s :=
  mul_nonneg (C.hd h s) (mul_nonneg (sub_nonneg.2 (C.hz1 h s)) ((e.kelly h).wpos s).le)

/-- Resources net of a member's own exaggeration are positive, whatever the others file. -/
theorem base_pos {S : Hh → ℝ} {q : J → ℝ} {u : Hh → J → ℝ}
    (e : SelEq E.θ E.K E.c E.π (net C E.R) S q u) (O : ℝ) (h : Hh) (s : Sx) :
    0 < res (fund E C q u s) O ((1 - C.τ) * kinc E C q u h s) (Fintype.card Hh)
      (allowed E C u h s) 0 := by
  have hP := fund_nonneg e s
  have h1 := mul_pos (sub_pos.2 C.hτ1) (kinc_pos e h s)
  have h2 := mul_nonneg (frac_nonneg (L := O + allowed E C u h s + 0) hP)
    (add_nonneg (allowed_nonneg e h s) le_rfl)
  have h3 : 0 ≤ (fund E C q u s - frac (fund E C q u s) (O + allowed E C u h s + 0)
      * (O + allowed E C u h s + 0)) / (Fintype.card Hh : ℝ) :=
    div_nonneg (sub_nonneg.2 (pay_le_pool hP)) (Nat.cast_nonneg _)
  unfold res
  linarith

/-- (iv) Truthful filing is optimal, state by state and in expectation. -/
theorem cycle_truthful {S : Hh → ℝ} {q : J → ℝ} {u : Hh → J → ℝ}
    (e : SelEq E.θ E.K E.c E.π (net C E.R) S q u) {a F : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    (hF : 1 ≤ a * F) (h : Hh) (O : Sx → ℝ) {d : Sx → ℝ} (hd : ∀ s, 0 ≤ d s)
    (hpos : ∀ s, 0 < res (fund E C q u s) (O s) ((1 - C.τ) * kinc E C q u h s)
      (Fintype.card Hh) (allowed E C u h s) (d s) - F * d s) :
    ∑ s, E.π h s * value a F (fund E C q u s) (O s) ((1 - C.τ) * kinc E C q u h s)
        (Fintype.card Hh) (allowed E C u h s) (d s)
      ≤ ∑ s, E.π h s * value a F (fund E C q u s) (O s) ((1 - C.τ) * kinc E C q u h s)
        (Fintype.card Hh) (allowed E C u h s) 0 :=
  Finset.sum_le_sum fun s _ => mul_le_mul_of_nonneg_left
    (truthful ha0 ha1 hF (fund_nonneg e s) (Nat.cast_nonneg _) (allowed_nonneg e h s) (hd s)
      (base_pos e (O s) h s) (hpos s)) (E.hπ h s).le

end HonestClaims

end

#print axioms HonestClaims.frac_anti
#print axioms HonestClaims.paid_total
#print axioms HonestClaims.exaggerate_le
#print axioms HonestClaims.truthful
#print axioms HonestClaims.filed_truthful
#print axioms HonestClaims.cycle_truthful
