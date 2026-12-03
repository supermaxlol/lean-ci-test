import VotedCycle

/-! Stage 502 (draft): claims, disputes and insolvency inside the recurring cycle.

Two layers of claims act after the state is known.

*Claims on projects.* Third parties hold claims of `D s j` per unit against project `j`; adjudication
allows the fraction `φ s j`. A project pays allowed claims up to its whole payoff and no more, so a
unit holder receives `net = max (R − φ D) 0` and is never liable for more. Households investing know
`net`. Amounts paid go to claimants, household `h` receiving the share `ρ_h`.

*Claims on the pool.* Household `h` loses the fraction `1 − z h s` of its portfolio payoff and the pool
allows the fraction `d h s` of that loss. Everybody contributes `τ` of income. Allowed claims are paid
in full if the pool can; otherwise all are paid in one proportion. What is left is split equally.

(i) `net_split`: payments on project claims and the owners' receipts exhaust the payoff; neither is negative.
(ii) `frac_le_one`, `pay_le_pool`, `paid_in_full`, `pro_rata`: no claim is overpaid, the pool never pays
     more than it holds, claims are met in full when it is solvent, and it is emptied when it is not.
(iii) `pool_accounts`, `kaccounts`: the pool pays out what it collects, and the period's accounts balance
      with gross payoffs.
(iv) `kstep_exists`, `kstep_pos`, `kstep_unique`, `kpath_exists_unique`: one period and one path.
(v) `ktotal_step`: total savings stay bounded.

Project capacity is paid for out of the issue, so no project owes anything except allowed claims.

Limits: `D`, the adjudication outcomes `φ` and `d`, the shares `ρ` and the rate `τ < 1` are given
functions of the state; filing, evidence, delay and cost of disputes are not modelled. In every
state some project must remain solvent after claims (`hcov`), and every project must pay its owners
in some state (`hpay`). Households do not foresee pool payments or their receipts as claimants. -/
noncomputable section
open scoped BigOperators
open scoped Classical
open Set

namespace ClaimsCycle
open OverlapUniqueness OverlapHeteroExistence EndogenousCycle

variable {Sx J Hh : Type*} [Fintype Sx] [Fintype J] [Fintype Hh]

/-- Claims and adjudication. -/
structure Claims (Sx J Hh : Type*) [Fintype Sx] [Fintype J] [Fintype Hh] where
  D : Sx → J → ℝ
  φ : Sx → J → ℝ
  z : Hh → Sx → ℝ
  d : Hh → Sx → ℝ
  ρ : Hh → ℝ
  τ : ℝ
  hD : ∀ s j, 0 ≤ D s j
  hφ : ∀ s j, 0 ≤ φ s j
  hz : ∀ h s, 0 < z h s
  hz1 : ∀ h s, z h s ≤ 1
  hd : ∀ h s, 0 ≤ d h s
  hρ : ∀ h, 0 ≤ ρ h
  hρ1 : ∑ h, ρ h = 1
  hτ0 : 0 ≤ τ
  hτ1 : τ < 1

/-- Owners' payoff per unit after allowed claims. -/
def net (C : Claims Sx J Hh) (R : Sx → J → ℝ) (s : Sx) (j : J) : ℝ :=
  max (R s j - C.φ s j * C.D s j) 0

/-- Paid to claimants per unit. -/
def paid (C : Claims Sx J Hh) (R : Sx → J → ℝ) (s : Sx) (j : J) : ℝ :=
  min (R s j) (C.φ s j * C.D s j)

/-- (i) Limited liability at the project. -/
theorem net_split (C : Claims Sx J Hh) {R : Sx → J → ℝ} (hR : ∀ s j, 0 ≤ R s j) (s : Sx) (j : J) :
    net C R s j + paid C R s j = R s j ∧ 0 ≤ net C R s j ∧ 0 ≤ paid C R s j ∧
      paid C R s j ≤ C.φ s j * C.D s j := by
  refine ⟨?_, le_max_right _ _, le_min (hR s j) (mul_nonneg (C.hφ s j) (C.hD s j)),
    min_le_right _ _⟩
  unfold net paid
  rcases le_total (R s j) (C.φ s j * C.D s j) with h | h
  · rw [max_eq_right (by linarith), min_eq_left h, zero_add]
  · rw [max_eq_left (by linarith), min_eq_right h]; ring

/-- The economy as its investors see it: payoffs net of allowed claims. -/
def netEcon (E : Economy Sx J Hh) (C : Claims Sx J Hh) (hcov : ∀ s, ∃ j, 0 < net C E.R s j)
    (hpay : ∀ j, ∃ s, 0 < net C E.R s j) : Economy Sx J Hh :=
  { E with
    R := net C E.R
    hR := fun s j => (net_split C E.hR s j).2.1
    hcov := hcov
    hpay := hpay }

variable (E : Economy Sx J Hh) (C : Claims Sx J Hh)

/-- Income after private losses, before the pool. -/
def kinc (q : J → ℝ) (u : Hh → J → ℝ) (h : Hh) (s : Sx) : ℝ :=
  C.z h s * W (net C E.R) (u h) s + E.ς h * surplus E q u
    + C.ρ h * ∑ j, paid C E.R s j * (∑ k, u k j)

/-- Allowed claim on the pool. -/
def allowed (u : Hh → J → ℝ) (h : Hh) (s : Sx) : ℝ :=
  C.d h s * ((1 - C.z h s) * W (net C E.R) (u h) s)

/-- Contributions. -/
def fund (q : J → ℝ) (u : Hh → J → ℝ) (s : Sx) : ℝ := C.τ * ∑ h, kinc E C q u h s

/-- Fraction of allowed claims that a fund of `P` pays when claims are `L`. -/
def frac (P L : ℝ) : ℝ := if L ≤ P then 1 else P / L

/-- Resources after the pool. -/
def settled (q : J → ℝ) (u : Hh → J → ℝ) (h : Hh) (s : Sx) : ℝ :=
  (1 - C.τ) * kinc E C q u h s
    + frac (fund E C q u s) (∑ k, allowed E C u k s) * allowed E C u h s
    + (fund E C q u s - frac (fund E C q u s) (∑ k, allowed E C u k s)
        * ∑ k, allowed E C u k s) / Fintype.card Hh

omit [Fintype Sx] [Fintype J] [Fintype Hh] in
theorem frac_nonneg {P L : ℝ} (hP : 0 ≤ P) : 0 ≤ frac P L := by
  unfold frac
  split_ifs with h
  · exact zero_le_one
  · exact div_nonneg hP (le_trans hP (not_le.1 h).le)

omit [Fintype Sx] [Fintype J] [Fintype Hh] in
/-- (ii) No claim is overpaid. -/
theorem frac_le_one {P L : ℝ} (hP : 0 ≤ P) : frac P L ≤ 1 := by
  unfold frac
  split_ifs with h
  · exact le_rfl
  · have hL := not_le.1 h
    exact (div_le_one (lt_of_le_of_lt hP hL)).2 hL.le

omit [Fintype Sx] [Fintype J] [Fintype Hh] in
/-- (ii) The pool never pays more than it holds. -/
theorem pay_le_pool {P L : ℝ} (hP : 0 ≤ P) : frac P L * L ≤ P := by
  unfold frac
  split_ifs with h
  · rw [one_mul]; exact h
  · rw [div_mul_cancel₀ _ (lt_of_le_of_lt hP (not_le.1 h)).ne']

omit [Fintype Sx] [Fintype J] [Fintype Hh] in
/-- (ii) A solvent pool pays in full. -/
theorem paid_in_full {P L : ℝ} (h : L ≤ P) : frac P L = 1 := ite_eq_left h

omit [Fintype Sx] [Fintype J] [Fintype Hh] in
/-- (ii) An insolvent pool is emptied, each claim paid in the same proportion. -/
theorem pro_rata {P L : ℝ} (hP : 0 ≤ P) (h : P < L) : frac P L = P / L ∧ frac P L * L = P := by
  have e : frac P L = P / L := ite_eq_right (not_le.2 h)
  exact ⟨e, by rw [e, div_mul_cancel₀ _ (lt_of_le_of_lt hP h).ne']⟩

variable {E C}

theorem netW_nonneg {S : Hh → ℝ} {q : J → ℝ} {u : Hh → J → ℝ}
    (e : SelEq E.θ E.K E.c E.π (net C E.R) S q u) (h : Hh) (s : Sx) :
    0 < W (net C E.R) (u h) s := (e.kelly h).wpos s

theorem nsurplus_nonneg {S : Hh → ℝ} {q : J → ℝ} {u : Hh → J → ℝ}
    (e : SelEq E.θ E.K E.c E.π (net C E.R) S q u) : 0 ≤ surplus E q u := by
  refine Finset.sum_nonneg fun j _ => ?_
  have h := supplyC_optimal (c := E.c j) (q := q j) (E.hθ j) (E.hK j) le_rfl (E.hK j).le
  rw [← e.clears j] at h
  unfold realCost
  simp only [mul_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div,
    add_zero, sub_zero] at h
  exact h

theorem kinc_pos {S : Hh → ℝ} {q : J → ℝ} {u : Hh → J → ℝ}
    (e : SelEq E.θ E.K E.c E.π (net C E.R) S q u) (h : Hh) (s : Sx) : 0 < kinc E C q u h s := by
  have h1 := mul_pos (C.hz h s) ((e.kelly h).wpos s)
  have h2 := mul_nonneg (E.hς h) (nsurplus_nonneg e)
  have h3 : 0 ≤ C.ρ h * ∑ j, paid C E.R s j * (∑ k, u k j) :=
    mul_nonneg (C.hρ h) (Finset.sum_nonneg fun j _ =>
      mul_nonneg (net_split C E.hR s j).2.2.1 (Finset.sum_nonneg fun k _ => (e.kelly k).nonneg j))
  unfold kinc
  linarith

theorem fund_nonneg {S : Hh → ℝ} {q : J → ℝ} {u : Hh → J → ℝ}
    (e : SelEq E.θ E.K E.c E.π (net C E.R) S q u) (s : Sx) : 0 ≤ fund E C q u s :=
  mul_nonneg C.hτ0 (Finset.sum_nonneg fun h _ => (kinc_pos e h s).le)

theorem settled_pos {S : Hh → ℝ} {q : J → ℝ} {u : Hh → J → ℝ}
    (e : SelEq E.θ E.K E.c E.π (net C E.R) S q u) (h : Hh) (s : Sx) :
    0 < settled E C q u h s := by
  have h1 := mul_pos (sub_pos.2 C.hτ1) (kinc_pos e h s)
  have hP := fund_nonneg e s
  have h2 : 0 ≤ frac (fund E C q u s) (∑ k, allowed E C u k s) * allowed E C u h s :=
    mul_nonneg (frac_nonneg hP) (mul_nonneg (C.hd h s)
      (mul_nonneg (sub_nonneg.2 (C.hz1 h s)) ((e.kelly h).wpos s).le))
  have h3 : 0 ≤ (fund E C q u s - frac (fund E C q u s) (∑ k, allowed E C u k s)
        * ∑ k, allowed E C u k s) / (Fintype.card Hh : ℝ) :=
    div_nonneg (sub_nonneg.2 (pay_le_pool hP)) (Nat.cast_nonneg _)
  unfold settled
  linarith

variable (E C)

/-- (iii) The pool pays out what it collects. -/
theorem pool_accounts [Nonempty Hh] (q : J → ℝ) (u : Hh → J → ℝ) (s : Sx) :
    ∑ h, settled E C q u h s = ∑ h, kinc E C q u h s := by
  have hN : (Fintype.card Hh : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  unfold settled
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_div_cancel₀ _ hN]
  unfold fund
  ring

variable {E C}

/-- (iii) The period's accounts, with gross payoffs. -/
theorem kaccounts {S : Hh → ℝ} {q : J → ℝ} {u : Hh → J → ℝ}
    (e : SelEq E.θ E.K E.c E.π (net C E.R) S q u) (s : Sx) :
    ∑ h, kinc E C q u h s + ∑ h, (1 - C.z h s) * W (net C E.R) (u h) s + ∑ j, realCost E u j
      = ∑ j, E.R s j * (∑ h, u h j) + ∑ h, S h := by
  have h1 : ∑ h, kinc E C q u h s + ∑ h, (1 - C.z h s) * W (net C E.R) (u h) s
      = ∑ h, W (net C E.R) (u h) s + surplus E q u + ∑ j, paid C E.R s j * (∑ k, u k j) := by
    rw [← Finset.sum_add_distrib]
    have : ∀ h, kinc E C q u h s + (1 - C.z h s) * W (net C E.R) (u h) s
        = W (net C E.R) (u h) s + E.ς h * surplus E q u
          + C.ρ h * ∑ j, paid C E.R s j * (∑ k, u k j) := fun h => by
      unfold kinc; ring
    simp only [this, Finset.sum_add_distrib, ← Finset.sum_mul, E.hς1, C.hρ1, one_mul]
  have h2 : surplus E q u + ∑ j, realCost E u j = ∑ h, S h := by
    have hsp : ∑ j, q j * (∑ h, u h j) = ∑ h, S h := by
      simp only [Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun h _ => (e.kelly h).budget
    rw [← hsp]
    unfold surplus
    rw [Finset.sum_sub_distrib]
    ring
  have h3 : ∑ h, W (net C E.R) (u h) s = ∑ j, net C E.R s j * (∑ h, u h j) := by
    unfold W
    rw [Finset.sum_comm]
    simp only [Finset.mul_sum]
  have h4 : ∑ j, net C E.R s j * (∑ h, u h j) + ∑ j, paid C E.R s j * (∑ h, u h j)
      = ∑ j, E.R s j * (∑ h, u h j) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← add_mul, (net_split C E.hR s j).1]
  rw [h1, h3]
  linarith

/-- One period. -/
def KStep (E : Economy Sx J Hh) (C : Claims Sx J Hh) (γ : Hh → ℝ) (S : Hh → ℝ) (s : Sx)
    (S' : Hh → ℝ) : Prop :=
  ∃ q u, SelEq E.θ E.K E.c E.π (net C E.R) S q u ∧
    ∀ h, S' h = γ h * settled E C q u h s / (1 + γ h)

theorem kstep_exists [Nonempty Hh] (hcov : ∀ s, ∃ j, 0 < net C E.R s j)
    (hpay : ∀ j, ∃ s, 0 < net C E.R s j) (γ : Hh → ℝ) {S : Hh → ℝ} (hS : ∀ h, 0 < S h) (s : Sx) :
    ∃ S', KStep E C γ S s S' := by
  obtain ⟨q, u, e⟩ := sel_exists E.hθ E.hc E.hK hS E.hπ E.hπ1
    (fun s j => (net_split C E.hR s j).2.1) hcov hpay
  exact ⟨_, q, u, e, fun _ => rfl⟩

theorem kstep_pos {γ : Hh → ℝ} (hγ : ∀ h, 0 < γ h) {S S' : Hh → ℝ} {s : Sx}
    (h : KStep E C γ S s S') (k : Hh) : 0 < S' k := by
  obtain ⟨q, u, e, hn⟩ := h
  rw [hn]
  exact div_pos (mul_pos (hγ k) (settled_pos e k s)) (by linarith [hγ k])

/-- (iv) The next state is unique. -/
theorem kstep_unique {γ : Hh → ℝ} {S : Hh → ℝ} (hS : ∀ h, 0 < S h) {s : Sx} {S1 S2 : Hh → ℝ}
    (h1 : KStep E C γ S s S1) (h2 : KStep E C γ S s S2) : S1 = S2 := by
  obtain ⟨q, u, e, hn⟩ := h1
  obtain ⟨q', u', e', hn'⟩ := h2
  obtain ⟨hW, hX, hq⟩ := sel_unique E.hθ hS E.hπ E.hπ1 e e'
  have hsur : surplus E q u = surplus E q' u' := by
    refine Finset.sum_congr rfl fun j _ => ?_
    unfold realCost
    rw [← hX j]
    rcases eq_or_lt_of_le (Finset.sum_nonneg fun h (_ : h ∈ Finset.univ) =>
      (e.kelly h).nonneg j) with h0 | h0
    · rw [← h0]; ring
    · rw [hq j h0]
  have hinc : ∀ h, kinc E C q u h s = kinc E C q' u' h s := fun h => by
    unfold kinc
    simp only [hW h s, hsur, hX]
  have hall : ∀ h, allowed E C u h s = allowed E C u' h s := fun h => by
    unfold allowed; rw [hW h s]
  have hfund : fund E C q u s = fund E C q' u' s := by
    unfold fund; simp only [hinc]
  funext h
  rw [hn h, hn' h]
  unfold settled
  simp only [hinc, hall, hfund]

/-- (iv) Exactly one path for each sequence of states. -/
theorem kpath_exists_unique [Nonempty Hh] (hcov : ∀ s, ∃ j, 0 < net C E.R s j)
    (hpay : ∀ j, ∃ s, 0 < net C E.R s j) {γ : Hh → ℝ} (hγ : ∀ h, 0 < γ h) {S0 : Hh → ℝ}
    (hS0 : ∀ h, 0 < S0 h) (ω : ℕ → Sx) :
    ∃ S : ℕ → Hh → ℝ, (S 0 = S0 ∧ ∀ t, KStep E C γ (S t) (ω t) (S (t + 1))) ∧
      (∀ t h, 0 < S t h) ∧
      ∀ T : ℕ → Hh → ℝ, (T 0 = S0 ∧ ∀ t, KStep E C γ (T t) (ω t) (T (t + 1))) → T = S := by
  choose f hf using fun (S : {S : Hh → ℝ // ∀ h, 0 < S h}) (s : Sx) =>
    kstep_exists (E := E) (C := C) hcov hpay γ S.2 s
  let g : ℕ → {S : Hh → ℝ // ∀ h, 0 < S h} := fun t =>
    Nat.rec ⟨S0, hS0⟩ (fun n S => ⟨f S (ω n), kstep_pos hγ (hf S (ω n))⟩) t
  have hstep : ∀ t, KStep E C γ (g t).1 (ω t) (g (t + 1)).1 := fun t => hf (g t) (ω t)
  refine ⟨fun t => (g t).1, ⟨rfl, hstep⟩, fun t => (g t).2, fun T hT => ?_⟩
  funext t
  induction t with
  | zero => exact hT.1
  | succ n ih =>
      have h1 := hT.2 n
      rw [ih] at h1
      exact kstep_unique (g n).2 h1 (hstep n)

/-- (v) Bound on total savings. -/
theorem ktotal_step [Nonempty Hh] {γ : Hh → ℝ} {b M : ℝ} (hb0 : 0 ≤ b)
    (hb : ∀ h, γ h / (1 + γ h) ≤ b) (hM : ∀ s, ∑ j, E.R s j * E.K j ≤ M) {S S' : Hh → ℝ} {s : Sx}
    (h : KStep E C γ S s S') : ∑ h, S' h ≤ b * (M + ∑ h, S h) := by
  obtain ⟨q, u, e, hn⟩ := h
  simp only [hn]
  have h1 : ∑ h, γ h * settled E C q u h s / (1 + γ h) ≤ b * ∑ h, settled E C q u h s := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun h _ => ?_
    rw [mul_div_right_comm]
    exact mul_le_mul_of_nonneg_right (hb h) (settled_pos e h s).le
  refine le_trans h1 (mul_le_mul_of_nonneg_left ?_ hb0)
  rw [pool_accounts]
  have h2 := kaccounts e s
  have h3 : 0 ≤ ∑ h, (1 - C.z h s) * W (net C E.R) (u h) s := Finset.sum_nonneg fun h _ =>
    mul_nonneg (sub_nonneg.2 (C.hz1 h s)) ((e.kelly h).wpos s).le
  have h4 : 0 ≤ ∑ j, realCost E u j := Finset.sum_nonneg fun j _ => by
    have h5 : 0 ≤ ∑ h, u h j := Finset.sum_nonneg fun h _ => (e.kelly h).nonneg j
    exact add_nonneg (mul_nonneg (E.hc j) h5)
      (div_nonneg (sq_nonneg _) (by have := E.hθ j; linarith))
  have h6 : ∑ j, E.R s j * (∑ h, u h j) ≤ ∑ j, E.R s j * E.K j :=
    Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left
      (by rw [e.clears j]; exact min_le_right _ _) (E.hR s j)
  linarith [hM s]

end ClaimsCycle

end

#print axioms ClaimsCycle.net_split
#print axioms ClaimsCycle.frac_le_one
#print axioms ClaimsCycle.pay_le_pool
#print axioms ClaimsCycle.paid_in_full
#print axioms ClaimsCycle.pro_rata
#print axioms ClaimsCycle.pool_accounts
#print axioms ClaimsCycle.kaccounts
#print axioms ClaimsCycle.kstep_exists
#print axioms ClaimsCycle.kstep_pos
#print axioms ClaimsCycle.kstep_unique
#print axioms ClaimsCycle.kpath_exists_unique
#print axioms ClaimsCycle.ktotal_step
