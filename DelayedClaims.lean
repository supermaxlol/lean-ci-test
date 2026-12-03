import ClaimsCycle

/-! Stage 782 (draft): delayed payment and strategic filing in the claims pool (685's remaining items).

The pool of stage 502 pays allowed claims in full when the fund covers them and pro rata otherwise (`frac`). Here an
unpaid part is not dropped: it is carried as a backlog and claimed again next period, and the unspent fund is carried
as a reserve. `c t ≥ 0` is the inflow to the fund in period `t` (in the loop, the claims-pool contributions) and
`L t h ≥ 0` the new allowed claims.

(i)   `path_nonneg`: backlogs and the reserve stay nonnegative.
(ii)  `net_eq`: backlog minus reserve moves by new claims minus inflow:
      `ΣB_t − r_t = ΣB_0 − r_0 + Σ_{s<t} (ΣL_s − c_s)`.
(iii) `back_eq`, `res_eq`: after each period the backlog is the positive part of that net position and the reserve
      the negative part, so the pool never holds a reserve while owing a backlog.
(iv)  `cleared`, `clear_by`: once cumulative inflow covers cumulative claims, every claim filed so far is paid in full.
      If inflow exceeds new claims by `m > 0` every period, the backlog is gone by any `t + 1` with
      `(t + 1) m ≥ ΣB_0 − r_0`.
(v)   `no_loss`, `fund_accounts`: no claim is lost (paid plus backlog equals claims filed) and nothing leaks from the
      fund (paid plus reserve equals inflow).
(vi)  `pay_mono`, `full_filing_best`: with a dispute cost taking the share `φ ∈ [0, 1]` of what is paid, a claimant's
      net payment rises with the amount filed, for any fund and any claims of others. Filing the full allowed claim is
      a best reply in every state; so it is also optimal under any beliefs, and with state-dependent filing.
      Together with 513 (`truthful`: exaggeration does not pay when `1 ≤ a F`), filing exactly the allowed claim is
      optimal.

Not claimed: strategic timing, i.e. holding a claim back to file it in a later period with a larger fund. The pro-rata
rate changes with everyone's timing, and that game is not solved here (OPEN). The inflow `c` is taken as given. -/
noncomputable section
open scoped BigOperators
open scoped Classical

namespace DelayedClaims
open ClaimsCycle

variable {Hh : Type*} [Fintype Hh]

/-- Claims due: backlog plus new claims. -/
def due (b L : Hh → ℝ) (h : Hh) : ℝ := b h + L h

/-- Paid this period. -/
def paid (F : ℝ) (b L : Hh → ℝ) (h : Hh) : ℝ := frac F (∑ k, due b L k) * due b L h

/-- Backlog carried forward. -/
def stepB (c r : ℝ) (b L : Hh → ℝ) (h : Hh) : ℝ := due b L h - paid (c + r) b L h

/-- Reserve carried forward. -/
def stepR (c r : ℝ) (b L : Hh → ℝ) : ℝ := c + r - ∑ k, paid (c + r) b L k

/-- The path of backlogs and reserves. -/
def path (c : ℕ → ℝ) (L : ℕ → Hh → ℝ) (b0 : Hh → ℝ) (r0 : ℝ) : ℕ → (Hh → ℝ) × ℝ
  | 0 => (b0, r0)
  | t + 1 => (stepB (c t) (path c L b0 r0 t).2 (path c L b0 r0 t).1 (L t),
      stepR (c t) (path c L b0 r0 t).2 (path c L b0 r0 t).1 (L t))

theorem sum_paid (F : ℝ) (b L : Hh → ℝ) :
    ∑ k, paid F b L k = frac F (∑ k, due b L k) * ∑ k, due b L k := by
  unfold paid; rw [Finset.mul_sum]

/-- Total paid is the smaller of the fund and the claims due. -/
theorem sum_paid_cases {F : ℝ} (hF : 0 ≤ F) (b L : Hh → ℝ) :
    (∑ k, due b L k ≤ F ∧ ∑ k, paid F b L k = ∑ k, due b L k) ∨
      (F < ∑ k, due b L k ∧ ∑ k, paid F b L k = F) := by
  rw [sum_paid]
  by_cases h : ∑ k, due b L k ≤ F
  · left; exact ⟨h, by rw [paid_in_full h, one_mul]⟩
  · right; have h1 := not_le.1 h; exact ⟨h1, (pro_rata hF h1).2⟩

theorem step_nonneg {c r : ℝ} (hc : 0 ≤ c) (hr : 0 ≤ r) {b L : Hh → ℝ} (hb : ∀ h, 0 ≤ b h)
    (hL : ∀ h, 0 ≤ L h) : (∀ h, 0 ≤ stepB c r b L h) ∧ 0 ≤ stepR c r b L := by
  have hF : 0 ≤ c + r := add_nonneg hc hr
  constructor
  · intro h
    unfold stepB paid
    have hd : 0 ≤ due b L h := add_nonneg (hb h) (hL h)
    have := mul_le_mul_of_nonneg_right (frac_le_one (L := ∑ k, due b L k) hF) hd
    linarith
  · unfold stepR
    rcases sum_paid_cases hF b L with ⟨h1, h2⟩ | ⟨_, h2⟩ <;> rw [h2] <;> linarith

variable {c : ℕ → ℝ} {L : ℕ → Hh → ℝ} {b0 : Hh → ℝ} {r0 : ℝ}

/-- (i) Backlogs and reserve stay nonnegative. -/
theorem path_nonneg (hc : ∀ t, 0 ≤ c t) (hL : ∀ t h, 0 ≤ L t h) (hb0 : ∀ h, 0 ≤ b0 h) (hr0 : 0 ≤ r0) :
    ∀ t, (∀ h, 0 ≤ (path c L b0 r0 t).1 h) ∧ 0 ≤ (path c L b0 r0 t).2
  | 0 => ⟨hb0, hr0⟩
  | t + 1 => by
    have ih := path_nonneg hc hL hb0 hr0 t
    exact step_nonneg (hc t) ih.2 ih.1 (hL t)

/-- Net position: backlog minus reserve. -/
def net (c : ℕ → ℝ) (L : ℕ → Hh → ℝ) (b0 : Hh → ℝ) (r0 : ℝ) (t : ℕ) : ℝ :=
  ∑ h, (path c L b0 r0 t).1 h - (path c L b0 r0 t).2

theorem net_succ (t : ℕ) :
    net c L b0 r0 (t + 1) = net c L b0 r0 t + ((∑ h, L t h) - c t) := by
  unfold net
  simp only [path, stepB, stepR, Finset.sum_sub_distrib, due, Finset.sum_add_distrib]
  ring

/-- (ii) The net position moves by new claims minus inflow. -/
theorem net_eq (t : ℕ) :
    net c L b0 r0 t = (∑ h, b0 h - r0) + ∑ s ∈ Finset.range t, ((∑ h, L s h) - c s) := by
  induction t with
  | zero => simp [net, path]
  | succ t ih => rw [net_succ, ih, Finset.sum_range_succ]; ring

/-- (iii) After a period, backlog is the positive part of the net position and the reserve the negative part. -/
theorem back_res (hc : ∀ t, 0 ≤ c t) (hL : ∀ t h, 0 ≤ L t h) (hb0 : ∀ h, 0 ≤ b0 h) (hr0 : 0 ≤ r0) (t : ℕ) :
    ∑ h, (path c L b0 r0 (t + 1)).1 h = max (net c L b0 r0 (t + 1)) 0 ∧
      (path c L b0 r0 (t + 1)).2 = max (- net c L b0 r0 (t + 1)) 0 := by
  have ih := path_nonneg hc hL hb0 hr0 t
  have hF : 0 ≤ c t + (path c L b0 r0 t).2 := add_nonneg (hc t) ih.2
  unfold net
  simp only [path, stepB, stepR, Finset.sum_sub_distrib]
  rcases sum_paid_cases hF (path c L b0 r0 t).1 (L t) with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h2]
  · constructor
    · rw [max_eq_right (by linarith)]; ring
    · rw [max_eq_left (by linarith)]; ring
  · constructor
    · rw [max_eq_left (by linarith)]; ring
    · rw [max_eq_right (by linarith)]; ring

theorem back_eq (hc : ∀ t, 0 ≤ c t) (hL : ∀ t h, 0 ≤ L t h) (hb0 : ∀ h, 0 ≤ b0 h) (hr0 : 0 ≤ r0) (t : ℕ) :
    ∑ h, (path c L b0 r0 (t + 1)).1 h = max (net c L b0 r0 (t + 1)) 0 :=
  (back_res hc hL hb0 hr0 t).1

theorem res_eq (hc : ∀ t, 0 ≤ c t) (hL : ∀ t h, 0 ≤ L t h) (hb0 : ∀ h, 0 ≤ b0 h) (hr0 : 0 ≤ r0) (t : ℕ) :
    (path c L b0 r0 (t + 1)).2 = max (- net c L b0 r0 (t + 1)) 0 :=
  (back_res hc hL hb0 hr0 t).2

/-- No reserve is held while a backlog is owed. -/
theorem no_idle (hc : ∀ t, 0 ≤ c t) (hL : ∀ t h, 0 ≤ L t h) (hb0 : ∀ h, 0 ≤ b0 h) (hr0 : 0 ≤ r0) (t : ℕ) :
    (∑ h, (path c L b0 r0 (t + 1)).1 h) * (path c L b0 r0 (t + 1)).2 = 0 := by
  rw [back_eq hc hL hb0 hr0, res_eq hc hL hb0 hr0]
  rcases le_total (net c L b0 r0 (t + 1)) 0 with h | h
  · rw [max_eq_right h, zero_mul]
  · rw [max_eq_right (by linarith : -net c L b0 r0 (t + 1) ≤ 0), mul_zero]

/-- (iv) Once cumulative inflow covers cumulative claims, every claim filed so far is paid in full. -/
theorem cleared (hc : ∀ t, 0 ≤ c t) (hL : ∀ t h, 0 ≤ L t h) (hb0 : ∀ h, 0 ≤ b0 h) (hr0 : 0 ≤ r0) {t : ℕ}
    (hN : (∑ h, b0 h - r0) + ∑ s ∈ Finset.range (t + 1), ((∑ h, L s h) - c s) ≤ 0) (h : Hh) :
    (path c L b0 r0 (t + 1)).1 h = 0 := by
  have hs : ∑ h, (path c L b0 r0 (t + 1)).1 h = 0 := by
    rw [back_eq hc hL hb0 hr0, net_eq, max_eq_right hN]
  exact (Finset.sum_eq_zero_iff_of_nonneg fun k _ => (path_nonneg hc hL hb0 hr0 (t + 1)).1 k).1 hs h
    (Finset.mem_univ h)

/-- (iv) With a margin `m > 0` of inflow over new claims each period, the backlog clears in finite time. -/
theorem clear_by (hc : ∀ t, 0 ≤ c t) (hL : ∀ t h, 0 ≤ L t h) (hb0 : ∀ h, 0 ≤ b0 h) (hr0 : 0 ≤ r0) {m : ℝ}
    (hm : ∀ s, m ≤ c s - ∑ h, L s h) {t : ℕ} (ht : ∑ h, b0 h - r0 ≤ (t + 1 : ℕ) * m) (h : Hh) :
    (path c L b0 r0 (t + 1)).1 h = 0 := by
  refine cleared hc hL hb0 hr0 ?_ h
  have h1 : ∑ s ∈ Finset.range (t + 1), ((∑ h, L s h) - c s) ≤ ∑ _s ∈ Finset.range (t + 1), (-m) :=
    Finset.sum_le_sum fun s _ => by linarith [hm s]
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at h1
  linarith

/-- Total paid in the first `t` periods. -/
def totalPaid (c : ℕ → ℝ) (L : ℕ → Hh → ℝ) (b0 : Hh → ℝ) (r0 : ℝ) (t : ℕ) : ℝ :=
  ∑ s ∈ Finset.range t, ∑ h, paid (c s + (path c L b0 r0 s).2) (path c L b0 r0 s).1 (L s) h

/-- (v) No claim is lost: paid plus backlog equals claims filed. -/
theorem no_loss (t : ℕ) :
    totalPaid c L b0 r0 t + ∑ h, (path c L b0 r0 t).1 h
      = ∑ h, b0 h + ∑ s ∈ Finset.range t, ∑ h, L s h := by
  induction t with
  | zero => simp [totalPaid, path]
  | succ t ih =>
    unfold totalPaid at ih ⊢
    rw [Finset.sum_range_succ, Finset.sum_range_succ]
    simp only [path, stepB, Finset.sum_sub_distrib, due, Finset.sum_add_distrib] at ih ⊢
    linarith

/-- (v) Nothing leaks from the fund: paid plus reserve equals inflow. -/
theorem fund_accounts (t : ℕ) :
    totalPaid c L b0 r0 t + (path c L b0 r0 t).2 = r0 + ∑ s ∈ Finset.range t, c s := by
  induction t with
  | zero => simp [totalPaid, path]
  | succ t ih =>
    unfold totalPaid at ih ⊢
    rw [Finset.sum_range_succ, Finset.sum_range_succ]
    simp only [path, stepR] at ih ⊢
    linarith

/-- (vi) What the pool pays on a filing `x` when others file `O` and the fund is `F`. -/
theorem pay_mono {F O x y : ℝ} (hF : 0 ≤ F) (hO : 0 ≤ O) (hx : 0 ≤ x) (hxy : x ≤ y) :
    frac F (x + O) * x ≤ frac F (y + O) * y := by
  by_cases hy : y + O ≤ F
  · have hx' : x + O ≤ F := by linarith
    rw [paid_in_full hy, paid_in_full hx', one_mul, one_mul]; exact hxy
  · have hy1 : F < y + O := not_le.1 hy
    have hyO : 0 < y + O := lt_of_le_of_lt hF hy1
    rw [(pro_rata hF hy1).1]
    by_cases hx2 : x + O ≤ F
    · rw [paid_in_full hx2, one_mul, div_mul_eq_mul_div, le_div_iff₀ hyO]
      nlinarith
    · have hx1 : F < x + O := not_le.1 hx2
      have hxO : 0 < x + O := lt_of_le_of_lt hF hx1
      rw [(pro_rata hF hx1).1, div_mul_eq_mul_div, div_mul_eq_mul_div, div_le_div_iff₀ hxO hyO]
      have : F * x * O ≤ F * y * O := by
        have := mul_le_mul_of_nonneg_left hxy hF
        exact mul_le_mul_of_nonneg_right this hO
      nlinarith

/-- (vi) With dispute cost share `φ ≤ 1`, filing the full allowed claim `ℓ` is a best reply, whatever the fund and
the others' filings. -/
theorem full_filing_best {F O φ ℓ x : ℝ} (hF : 0 ≤ F) (hO : 0 ≤ O) (hφ : φ ≤ 1) (hx0 : 0 ≤ x) (hx : x ≤ ℓ) :
    (1 - φ) * (frac F (x + O) * x) ≤ (1 - φ) * (frac F (ℓ + O) * ℓ) :=
  mul_le_mul_of_nonneg_left (pay_mono hF hO hx0 hx) (sub_nonneg.2 hφ)

/-- (vi) The same in expectation, for state-dependent funds, filings of others and filings. -/
theorem full_filing_expect {Sx : Type*} [Fintype Sx] {π F O ℓ x : Sx → ℝ} {φ : ℝ} (hπ : ∀ s, 0 ≤ π s)
    (hF : ∀ s, 0 ≤ F s) (hO : ∀ s, 0 ≤ O s) (hφ : φ ≤ 1) (hx0 : ∀ s, 0 ≤ x s) (hx : ∀ s, x s ≤ ℓ s) :
    ∑ s, π s * ((1 - φ) * (frac (F s) (x s + O s) * x s))
      ≤ ∑ s, π s * ((1 - φ) * (frac (F s) (ℓ s + O s) * ℓ s)) :=
  Finset.sum_le_sum fun s _ =>
    mul_le_mul_of_nonneg_left (full_filing_best (hF s) (hO s) hφ (hx0 s) (hx s)) (hπ s)

#print axioms DelayedClaims.path_nonneg
#print axioms DelayedClaims.net_eq
#print axioms DelayedClaims.back_res
#print axioms DelayedClaims.no_idle
#print axioms DelayedClaims.cleared
#print axioms DelayedClaims.clear_by
#print axioms DelayedClaims.no_loss
#print axioms DelayedClaims.fund_accounts
#print axioms DelayedClaims.pay_mono
#print axioms DelayedClaims.full_filing_expect

end DelayedClaims

end
