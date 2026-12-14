import PooledLoop

/-! Stage 689 (draft): protection reserves carried from one period to the next.

In stage 680 the claims fund is the period's contributions `τ · Σ finc2`; what it does not pay out is returned
equally within the same period, so protection has no balance sheet over time. Here the fund keeps a fraction `lam`
of its unspent balance as a reserve `r`, carried into the next period and added to the next fund.

The state is `(S, H, r)`: savings, installed holdings, reserve. In state `s`:
- the fund is `F = τ · Σ finc2 + r`;
- allowed claims `A = Σ fallowed2` are paid at the rate `frac F A` (in full if `A ≤ F`, pro rata otherwise);
- of the unspent balance `F − paid`, the share `lam` becomes next period's reserve, the rest is returned equally;
- then the voted income pool of 680 and saving as before.

(i)   `rstep_exists`, `rstep_pos`, `rstep_unique`, `rpath_exists_unique`: from every state exactly one next state;
      savings stay positive, holdings and the reserve nonnegative; exactly one path for every sequence of states.
(ii)  `balance3`: the accounts close over time: resources after both pools plus the new reserve equal income plus
      the old reserve. Nothing is created or lost; the reserve only moves resources between periods.
(iii) `pay3_le_fund`: the fund never pays out more than it holds (contributions plus reserve).
(iv)  `reserve_covers`: claims are paid in full whenever they do not exceed contributions plus the reserve, so a
      period whose claims exceed its own contributions is still covered in full by an adequate reserve.
(v)   `reserve_le`: the reserve evolves as `r' ≤ lam · (τ Σ finc2 + r)`; with no claims it is exactly that.

`lam = 0` is stage 680 (no reserve carried; `reserve_zero`).
Not claimed: an optimal retention rate `lam` (here a fixed rule; choosing it by vote, as 680's pool rate, is not
done); investing the reserve in projects (it is held, earning nothing); households foreseeing the reserve.
Status: PROVED ON PAPER, Lean draft not yet compiled. -/
noncomputable section
open scoped BigOperators
open scoped Classical
open Set

namespace Reserves
open OverlapUniqueness OverlapHeteroExistence EndogenousCycle ControlCycle ClaimsCycle FullCycle
  InstalledCapital JointLoop PooledLoop

variable {Sx J Hh : Type*} [Fintype Sx] [Fintype J] [Fintype Hh]

/-- The fund: contributions plus the reserve. -/
def fund3 (Q : Setup Sx J Hh) (H : Hh → J → ℝ) (q : J → ℝ) (u : Hh → J → ℝ) (r : ℝ) (s : Sx) : ℝ :=
  Q.C.τ * ∑ h, finc2 Q H q u h s + r

/-- Paid out on allowed claims. -/
def paid3 (Q : Setup Sx J Hh) (H : Hh → J → ℝ) (q : J → ℝ) (u : Hh → J → ℝ) (r : ℝ) (s : Sx) : ℝ :=
  frac (fund3 Q H q u r s) (∑ k, fallowed2 Q H q u k s) * ∑ k, fallowed2 Q H q u k s

/-- Next period's reserve. -/
def rsv3 (lam : ℝ) (Q : Setup Sx J Hh) (H : Hh → J → ℝ) (q : J → ℝ) (u : Hh → J → ℝ) (r : ℝ)
    (s : Sx) : ℝ :=
  lam * (fund3 Q H q u r s - paid3 Q H q u r s)

/-- Resources after the claims fund. -/
def fsettled3 (lam : ℝ) (Q : Setup Sx J Hh) (H : Hh → J → ℝ) (q : J → ℝ) (u : Hh → J → ℝ) (r : ℝ)
    (h : Hh) (s : Sx) : ℝ :=
  (1 - Q.C.τ) * finc2 Q H q u h s
    + frac (fund3 Q H q u r s) (∑ k, fallowed2 Q H q u k s) * fallowed2 Q H q u h s
    + (1 - lam) * (fund3 Q H q u r s - paid3 Q H q u r s) / Fintype.card Hh

/-- Resources after the voted income pool. -/
def final3 (lam : ℝ) (Q : Setup Sx J Hh) (H : Hh → J → ℝ) (q : J → ℝ) (u : Hh → J → ℝ) (r : ℝ)
    (h : Hh) (s : Sx) : ℝ :=
  PoolVote.after (fsettled3 lam Q H q u r h) (PoolVote.mean (fsettled3 lam Q H q u r))
    (VotedCycle.rate (eco Q).π (fsettled3 lam Q H q u r)) s

/-- States: savings, installed holdings, reserve. -/
abbrev St (Hh J : Type*) := (Hh → ℝ) × (Hh → J → ℝ) × ℝ

/-- One period with a carried reserve. -/
def RStep (P : (J → ℝ) → Setup Sx J Hh) (d : J → ℝ) (lam : ℝ) (p : St Hh J) (s : Sx)
    (p' : St Hh J) : Prop :=
  ∃ q u, Eqm (eco (P (Xc p.2.1))) p.1 q u ∧
    (∀ h, p'.1 h = (P (Xc p.2.1)).γ h * final3 lam (P (Xc p.2.1)) p.2.1 q u p.2.2 h s /
      (1 + (P (Xc p.2.1)).γ h)) ∧
    (∀ h j, p'.2.1 h j = (1 - d j) * (p.2.1 h j + u h j)) ∧
    p'.2.2 = rsv3 lam (P (Xc p.2.1)) p.2.1 q u p.2.2 s

section pos
variable {Q : Setup Sx J Hh} {S : Hh → ℝ} {H : Hh → J → ℝ} {q : J → ℝ} {u : Hh → J → ℝ} {r lam : ℝ}

theorem fund3_nonneg (e : Eqm (eco Q) S q u) (hH : ∀ h j, 0 ≤ H h j) (hr : 0 ≤ r) (s : Sx) :
    0 ≤ fund3 Q H q u r s :=
  add_nonneg (ffund2_nonneg e hH s) hr

/-- (iii) The fund never pays more than it holds. -/
theorem pay3_le_fund (e : Eqm (eco Q) S q u) (hH : ∀ h j, 0 ≤ H h j) (hr : 0 ≤ r) (s : Sx) :
    paid3 Q H q u r s ≤ fund3 Q H q u r s :=
  pay_le_pool (fund3_nonneg e hH hr s)

theorem rsv3_nonneg (e : Eqm (eco Q) S q u) (hH : ∀ h j, 0 ≤ H h j) (hr : 0 ≤ r) (hl0 : 0 ≤ lam)
    (s : Sx) : 0 ≤ rsv3 lam Q H q u r s :=
  mul_nonneg hl0 (sub_nonneg.2 (pay3_le_fund e hH hr s))

theorem fsettled3_pos (e : Eqm (eco Q) S q u) (hH : ∀ h j, 0 ≤ H h j) (hr : 0 ≤ r) (hl1 : lam ≤ 1)
    (h : Hh) (s : Sx) : 0 < fsettled3 lam Q H q u r h s := by
  have h1 := mul_pos (sub_pos.2 Q.C.hτ1) (finc2_pos e hH h s)
  have h2 : 0 ≤ frac (fund3 Q H q u r s) (∑ k, fallowed2 Q H q u k s) * fallowed2 Q H q u h s :=
    mul_nonneg (frac_nonneg (fund3_nonneg e hH hr s)) (fallowed2_nonneg e hH h s)
  have h3 : 0 ≤ (1 - lam) * (fund3 Q H q u r s - paid3 Q H q u r s) / (Fintype.card Hh : ℝ) :=
    div_nonneg (mul_nonneg (sub_nonneg.2 hl1) (sub_nonneg.2 (pay3_le_fund e hH hr s)))
      (Nat.cast_nonneg _)
  unfold fsettled3
  linarith

theorem final3_pos [Nonempty Hh] (e : Eqm (eco Q) S q u) (hH : ∀ h j, 0 ≤ H h j) (hr : 0 ≤ r)
    (hl1 : lam ≤ 1) (h : Hh) (s : Sx) : 0 < final3 lam Q H q u r h s :=
  PoolVote.after_pos (fsettled3_pos e hH hr hl1 h) (PoolVote.mean_pos (fsettled3_pos e hH hr hl1))
    (VotedCycle.rate_undefeated (fun h s => ((eco Q).hπ h s).le) (fsettled3_pos e hH hr hl1)).1 s

end pos

omit [Fintype Sx] in
/-- The voted income pool only redistributes. -/
lemma after_sum [Nonempty Hh] (x : Hh → Sx → ℝ) (ρ : ℝ) (s : Sx) :
    ∑ h, PoolVote.after (x h) (PoolVote.mean x) ρ s = ∑ h, x h s := by
  have hN : (Fintype.card Hh : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  unfold PoolVote.after PoolVote.mean
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  field_simp
  ring

/-- (ii) The accounts close over time. -/
theorem balance3 [Nonempty Hh] (lam : ℝ) (Q : Setup Sx J Hh) (H : Hh → J → ℝ) (q : J → ℝ)
    (u : Hh → J → ℝ) (r : ℝ) (s : Sx) :
    ∑ h, final3 lam Q H q u r h s + rsv3 lam Q H q u r s = ∑ h, finc2 Q H q u h s + r := by
  have hN : (Fintype.card Hh : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have h1 : ∑ h, final3 lam Q H q u r h s = ∑ h, fsettled3 lam Q H q u r h s :=
    after_sum (fsettled3 lam Q H q u r) _ s
  rw [h1]
  unfold fsettled3
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_div_cancel₀ _ hN]
  unfold rsv3 paid3 fund3
  ring

/-- (iv) An adequate reserve covers every allowed claim in full. -/
theorem reserve_covers (Q : Setup Sx J Hh) (H : Hh → J → ℝ) (q : J → ℝ) (u : Hh → J → ℝ) (r : ℝ)
    (s : Sx) (hsolv : ∑ k, fallowed2 Q H q u k s ≤ Q.C.τ * ∑ h, finc2 Q H q u h s + r) (h : Hh) :
    frac (fund3 Q H q u r s) (∑ k, fallowed2 Q H q u k s) * fallowed2 Q H q u h s =
      fallowed2 Q H q u h s := by
  unfold frac fund3
  rw [ite_eq_left hsolv, one_mul]

/-- (v) The reserve's law of motion. -/
theorem reserve_le {Q : Setup Sx J Hh} {S : Hh → ℝ} {H : Hh → J → ℝ} {q : J → ℝ} {u : Hh → J → ℝ}
    (e : Eqm (eco Q) S q u) (hH : ∀ h j, 0 ≤ H h j) {r lam : ℝ} (hr : 0 ≤ r) (hl0 : 0 ≤ lam)
    (s : Sx) : rsv3 lam Q H q u r s ≤ lam * (Q.C.τ * ∑ h, finc2 Q H q u h s + r) := by
  have hp : 0 ≤ paid3 Q H q u r s :=
    mul_nonneg (frac_nonneg (fund3_nonneg e hH hr s))
      (Finset.sum_nonneg fun k _ => fallowed2_nonneg e hH k s)
  unfold rsv3
  have : fund3 Q H q u r s - paid3 Q H q u r s ≤ Q.C.τ * ∑ h, finc2 Q H q u h s + r := by
    unfold fund3; linarith
  exact mul_le_mul_of_nonneg_left this hl0

/-- With no reserve retained, the fund is stage 680's. -/
theorem reserve_zero (Q : Setup Sx J Hh) (H : Hh → J → ℝ) (q : J → ℝ) (u : Hh → J → ℝ) (s : Sx) :
    rsv3 0 Q H q u 0 s = 0 := by
  unfold rsv3; ring

/-- (i) A next state exists. -/
theorem rstep_exists [Nonempty Hh] (P : (J → ℝ) → Setup Sx J Hh) (d : J → ℝ) (lam : ℝ)
    {p : St Hh J} (hS : ∀ h, 0 < p.1 h) (s : Sx) : ∃ p', RStep P d lam p s p' := by
  set Q := P (Xc p.2.1)
  obtain ⟨q, u, e⟩ := sel_exists (eco Q).hθ (eco Q).hc (eco Q).hK hS (eco Q).hπ (eco Q).hπ1
    (eco Q).hR (eco Q).hcov (eco Q).hpay
  exact ⟨(fun h => Q.γ h * final3 lam Q p.2.1 q u p.2.2 h s / (1 + Q.γ h),
    fun h j => (1 - d j) * (p.2.1 h j + u h j), rsv3 lam Q p.2.1 q u p.2.2 s),
    q, u, e, fun _ => rfl, fun _ _ => rfl, rfl⟩

/-- Admissible states. -/
def Ok (p : St Hh J) : Prop := (∀ h, 0 < p.1 h) ∧ (∀ h j, 0 ≤ p.2.1 h j) ∧ 0 ≤ p.2.2

/-- (i) Admissibility is preserved. -/
theorem rstep_pos [Nonempty Hh] {P : (J → ℝ) → Setup Sx J Hh} {d : J → ℝ} {lam : ℝ}
    (hd1 : ∀ j, d j ≤ 1) (hl0 : 0 ≤ lam) (hl1 : lam ≤ 1) {p p' : St Hh J} {s : Sx} (hp : Ok p)
    (hs : RStep P d lam p s p') : Ok p' := by
  obtain ⟨q, u, e, hn, hm, hr⟩ := hs
  obtain ⟨_, hH, hr0⟩ := hp
  refine ⟨fun h => ?_, fun h j => ?_, ?_⟩
  · rw [hn h]
    have hγ := (P (Xc p.2.1)).hγ h
    exact div_pos (mul_pos hγ (final3_pos e hH hr0 hl1 h s)) (by linarith)
  · rw [hm h j]
    exact mul_nonneg (by linarith [hd1 j]) (add_nonneg (hH h j) ((e.kelly h).nonneg j))
  · rw [hr]; exact rsv3_nonneg e hH hr0 hl0 s

/-- (i) The next state is unique. -/
theorem rstep_unique {P : (J → ℝ) → Setup Sx J Hh} {d : J → ℝ} {lam : ℝ} {p : St Hh J}
    (hS : ∀ h, 0 < p.1 h) {s : Sx} {p1 p2 : St Hh J} (h1 : RStep P d lam p s p1)
    (h2 : RStep P d lam p s p2) : p1 = p2 := by
  obtain ⟨q, u, e, hn, hm, hr⟩ := h1
  obtain ⟨q', u', e', hn', hm', hr'⟩ := h2
  set Q := P (Xc p.2.1) with hQ
  have hu : u = u' := funext fun h =>
    Q.hinj _ _ ((sel_unique (eco Q).hθ hS (eco Q).hπ (eco Q).hπ1 e e').1 h)
  subst hu
  have hsur := VotedCycle.surplus_unique (eco Q) hS e e'
  have hinc : VotedCycle.inc (eco Q) Q.C.z q u = VotedCycle.inc (eco Q) Q.C.z q' u := by
    funext h t; unfold VotedCycle.inc; rw [hsur]
  have halt : alt (eco Q) (altNet Q) Q.C.z q u = alt (eco Q) (altNet Q) Q.C.z q' u := by
    funext j h t; unfold alt; rw [hsur]
  have hcon : control (eco Q) (altNet Q) Q.C.z q u = control (eco Q) (altNet Q) Q.C.z q' u := by
    funext j; unfold ControlCycle.control; rw [hinc, halt]
  have hv : votes Q q u = votes Q q' u := hcon
  have hf : finc Q q u = finc Q q' u := by
    funext h t; unfold finc cinc paidT; rw [hcon, hsur, hv]
  have ha : fallowed Q q u = fallowed Q q' u := by
    funext h t; unfold fallowed netT; rw [hv]
  have hins : instOut Q p.2.1 q u = instOut Q p.2.1 q' u := by
    funext h t; unfold instOut netT; rw [hv]
  have hf2 : finc2 Q p.2.1 q u = finc2 Q p.2.1 q' u := by
    funext h t; unfold finc2; rw [hf, hins]
  have ha2 : fallowed2 Q p.2.1 q u = fallowed2 Q p.2.1 q' u := by
    funext h t; unfold fallowed2; rw [ha, hins]
  have hF : fund3 Q p.2.1 q u p.2.2 = fund3 Q p.2.1 q' u p.2.2 := by
    funext t; unfold fund3; rw [hf2]
  have hP : paid3 Q p.2.1 q u p.2.2 = paid3 Q p.2.1 q' u p.2.2 := by
    funext t; unfold paid3; rw [hF, ha2]
  have hs3 : fsettled3 lam Q p.2.1 q u p.2.2 = fsettled3 lam Q p.2.1 q' u p.2.2 := by
    funext h t; unfold fsettled3; rw [hf2, ha2, hF, hP]
  have hfin : final3 lam Q p.2.1 q u p.2.2 = final3 lam Q p.2.1 q' u p.2.2 := by
    funext h t; unfold final3; rw [hs3]
  have hrs : rsv3 lam Q p.2.1 q u p.2.2 s = rsv3 lam Q p.2.1 q' u p.2.2 s := by
    unfold rsv3; rw [hF, hP]
  refine Prod.ext (funext fun h => ?_) (Prod.ext (funext fun h => funext fun j => ?_) ?_)
  · rw [hn h, hn' h, hfin]
  · rw [hm h j, hm' h j]
  · rw [hr, hr', hrs]

/-- (i) Exactly one path for every sequence of states. -/
theorem rpath_exists_unique [Nonempty Hh] {P : (J → ℝ) → Setup Sx J Hh} {d : J → ℝ} {lam : ℝ}
    (hd1 : ∀ j, d j ≤ 1) (hl0 : 0 ≤ lam) (hl1 : lam ≤ 1) {p0 : St Hh J} (hp0 : Ok p0)
    (ω : ℕ → Sx) :
    ∃ Pa : ℕ → St Hh J, (Pa 0 = p0 ∧ ∀ t, RStep P d lam (Pa t) (ω t) (Pa (t + 1))) ∧
      (∀ t, Ok (Pa t)) ∧
      ∀ Qa : ℕ → St Hh J, (Qa 0 = p0 ∧ ∀ t, RStep P d lam (Qa t) (ω t) (Qa (t + 1))) → Qa = Pa := by
  choose f hf using fun (p : {p : St Hh J // Ok p}) (s : Sx) => rstep_exists P d lam p.2.1 s
  let g : ℕ → {p : St Hh J // Ok p} := fun t =>
    Nat.rec ⟨p0, hp0⟩ (fun n p => ⟨f p (ω n), rstep_pos hd1 hl0 hl1 p.2 (hf p (ω n))⟩) t
  have hstep : ∀ t, RStep P d lam (g t).1 (ω t) (g (t + 1)).1 := fun t => hf (g t) (ω t)
  refine ⟨fun t => (g t).1, ⟨rfl, hstep⟩, fun t => (g t).2, fun Qa hQ => ?_⟩
  funext t
  induction t with
  | zero => exact hQ.1
  | succ n ih =>
      have h1 := hQ.2 n
      rw [ih] at h1
      exact rstep_unique (g n).2.1 h1 (hstep n)

end Reserves

end

#print axioms Reserves.rpath_exists_unique
#print axioms Reserves.balance3
#print axioms Reserves.reserve_covers
