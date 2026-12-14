import PooledLoop

/-! Stage 779 (draft): the cost of disputes in the claims pool (685's "cost of disputes" item).

685 (and 502) settle disputed claims by an adjudication rule that costs nothing. Here pursuing a claim costs the
claimant the share `φ_hs ∈ [0, 1]` of what the pool pays on it (filing, evidence, lawyers). That cost leaves the
loop. Resources after the claims pool become

  `(1 − τ) finc2_h + (1 − φ_hs) · frac · fallowed2_h + (fund − paid) / N`,

and the voted income pool works on these as in 680.

(i)   `fsettledD_pos`, `costD_nonneg`, `costD_le_fund`: resources stay positive, and the dispute cost is
      nonnegative and never exceeds the claims fund.
(ii)  `accountsD`: resources after both pools plus dispute costs equal income before the pools. So disputes are
      the only thing that leaks.
(iii) `dstep_zero`: with no dispute cost the step is 680's.
(iv)  `dstep_exists`, `dstep_pos`, `dstep_unique`, `dpath_exists_unique`: exactly one path for every sequence of
      states; savings stay positive and holdings nonnegative.

Not claimed: delay of payment beyond the period (689's reserve carries unpaid funds); costs that depend on the
outcome of the vote or are chosen strategically; combining the cost with 685's shocks, menu and failure in one
statement.
Status: draft. -/
noncomputable section
open scoped BigOperators
open scoped Classical
open Set

namespace DisputeCost
open OverlapUniqueness OverlapHeteroExistence EndogenousCycle ControlCycle ClaimsCycle FullCycle
  InstalledCapital JointLoop PooledLoop

variable {Sx J Hh : Type*} [Fintype Sx] [Fintype J] [Fintype Hh]

/-- Resources after the claims pool, net of dispute costs. -/
def fsettledD (Q : Setup Sx J Hh) (φ : Hh → Sx → ℝ) (H : Hh → J → ℝ) (q : J → ℝ) (u : Hh → J → ℝ)
    (h : Hh) (s : Sx) : ℝ :=
  (1 - Q.C.τ) * finc2 Q H q u h s
    + (1 - φ h s) * (frac (ffund2 Q H q u s) (∑ k, fallowed2 Q H q u k s) * fallowed2 Q H q u h s)
    + (ffund2 Q H q u s - frac (ffund2 Q H q u s) (∑ k, fallowed2 Q H q u k s)
        * ∑ k, fallowed2 Q H q u k s) / Fintype.card Hh

/-- Total dispute cost in state `s`. -/
def costD (Q : Setup Sx J Hh) (φ : Hh → Sx → ℝ) (H : Hh → J → ℝ) (q : J → ℝ) (u : Hh → J → ℝ)
    (s : Sx) : ℝ :=
  ∑ h, φ h s * (frac (ffund2 Q H q u s) (∑ k, fallowed2 Q H q u k s) * fallowed2 Q H q u h s)

/-- Resources after both pools. -/
def finalD (Q : Setup Sx J Hh) (φ : Hh → Sx → ℝ) (H : Hh → J → ℝ) (q : J → ℝ) (u : Hh → J → ℝ)
    (h : Hh) (s : Sx) : ℝ :=
  PoolVote.after (fsettledD Q φ H q u h) (PoolVote.mean (fsettledD Q φ H q u))
    (VotedCycle.rate (eco Q).π (fsettledD Q φ H q u)) s

/-- One period. -/
def DStep (P : (J → ℝ) → Setup Sx J Hh) (φ : Hh → Sx → ℝ) (d : J → ℝ)
    (p : (Hh → ℝ) × (Hh → J → ℝ)) (s : Sx) (p' : (Hh → ℝ) × (Hh → J → ℝ)) : Prop :=
  ∃ q u, Eqm (eco (P (Xc p.2))) p.1 q u ∧
    (∀ h, p'.1 h = (P (Xc p.2)).γ h * finalD (P (Xc p.2)) φ p.2 q u h s / (1 + (P (Xc p.2)).γ h)) ∧
    ∀ h j, p'.2 h j = (1 - d j) * (p.2 h j + u h j)

omit [Fintype Sx] in
/-- The income pool only redistributes. -/
theorem sum_after [Nonempty Hh] (y : Hh → Sx → ℝ) (τ : ℝ) (s : Sx) :
    ∑ h, PoolVote.after (y h) (PoolVote.mean y) τ s = ∑ h, y h s := by
  have hN : (Fintype.card Hh : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  unfold PoolVote.after PoolVote.mean
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  field_simp
  ring

section pos
variable {Q : Setup Sx J Hh} {S : Hh → ℝ} {H : Hh → J → ℝ} {q : J → ℝ} {u : Hh → J → ℝ}
  {φ : Hh → Sx → ℝ}

lemma settled_split (h : Hh) (s : Sx) :
    fsettledD Q φ H q u h s = fsettled2 Q H q u h s
      - φ h s * (frac (ffund2 Q H q u s) (∑ k, fallowed2 Q H q u k s) * fallowed2 Q H q u h s) := by
  unfold fsettledD fsettled2
  ring

/-- (i) Resources stay positive. -/
theorem fsettledD_pos (e : Eqm (eco Q) S q u) (hH : ∀ h j, 0 ≤ H h j) (hφ1 : ∀ h s, φ h s ≤ 1)
    (h : Hh) (s : Sx) : 0 < fsettledD Q φ H q u h s := by
  have h1 := mul_pos (sub_pos.2 Q.C.hτ1) (finc2_pos e hH h s)
  have hP := ffund2_nonneg e hH s
  have h2 : 0 ≤ (1 - φ h s) * (frac (ffund2 Q H q u s) (∑ k, fallowed2 Q H q u k s) *
      fallowed2 Q H q u h s) :=
    mul_nonneg (sub_nonneg.2 (hφ1 h s)) (mul_nonneg (frac_nonneg hP) (fallowed2_nonneg e hH h s))
  have h3 : 0 ≤ (ffund2 Q H q u s - frac (ffund2 Q H q u s) (∑ k, fallowed2 Q H q u k s)
        * ∑ k, fallowed2 Q H q u k s) / (Fintype.card Hh : ℝ) :=
    div_nonneg (sub_nonneg.2 (pay_le_pool hP)) (Nat.cast_nonneg _)
  unfold fsettledD
  linarith

theorem finalD_pos [Nonempty Hh] (e : Eqm (eco Q) S q u) (hH : ∀ h j, 0 ≤ H h j)
    (hφ1 : ∀ h s, φ h s ≤ 1) (h : Hh) (s : Sx) : 0 < finalD Q φ H q u h s :=
  PoolVote.after_pos (fsettledD_pos e hH hφ1 h) (PoolVote.mean_pos (fsettledD_pos e hH hφ1))
    (VotedCycle.rate_undefeated (fun h s => ((eco Q).hπ h s).le) (fsettledD_pos e hH hφ1)).1 s

/-- (i) The dispute cost is nonnegative. -/
theorem costD_nonneg (e : Eqm (eco Q) S q u) (hH : ∀ h j, 0 ≤ H h j) (hφ0 : ∀ h s, 0 ≤ φ h s)
    (s : Sx) : 0 ≤ costD Q φ H q u s :=
  Finset.sum_nonneg fun h _ => mul_nonneg (hφ0 h s)
    (mul_nonneg (frac_nonneg (ffund2_nonneg e hH s)) (fallowed2_nonneg e hH h s))

/-- (i) The dispute cost never exceeds the claims fund. -/
theorem costD_le_fund (e : Eqm (eco Q) S q u) (hH : ∀ h j, 0 ≤ H h j) (_hφ0 : ∀ h s, 0 ≤ φ h s)
    (hφ1 : ∀ h s, φ h s ≤ 1) (s : Sx) : costD Q φ H q u s ≤ ffund2 Q H q u s := by
  have hP := ffund2_nonneg e hH s
  calc costD Q φ H q u s
        ≤ ∑ h, frac (ffund2 Q H q u s) (∑ k, fallowed2 Q H q u k s) * fallowed2 Q H q u h s :=
        Finset.sum_le_sum fun h _ => mul_le_of_le_one_left
          (mul_nonneg (frac_nonneg hP) (fallowed2_nonneg e hH h s)) (hφ1 h s)
    _ = frac (ffund2 Q H q u s) (∑ k, fallowed2 Q H q u k s) * ∑ k, fallowed2 Q H q u k s :=
        (Finset.mul_sum _ _ _).symm
    _ ≤ ffund2 Q H q u s := pay_le_pool hP

end pos

/-- (ii) Accounts: resources after both pools plus dispute costs equal income before the pools. -/
theorem accountsD [Nonempty Hh] (Q : Setup Sx J Hh) (φ : Hh → Sx → ℝ) (H : Hh → J → ℝ) (q : J → ℝ)
    (u : Hh → J → ℝ) (s : Sx) :
    ∑ h, finalD Q φ H q u h s + costD Q φ H q u s = ∑ h, finc2 Q H q u h s := by
  have h1 : ∑ h, finalD Q φ H q u h s = ∑ h, fsettledD Q φ H q u h s := sum_after _ _ s
  have h2 : ∑ h, final2 Q H q u h s = ∑ h, fsettled2 Q H q u h s := sum_after _ _ s
  rw [h1, ← pools2_balance Q H q u s, h2]
  unfold costD
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun h _ => by rw [settled_split]; ring

/-- (iii) With no dispute cost the step is 680's. -/
theorem dstep_zero (P : (J → ℝ) → Setup Sx J Hh) (d : J → ℝ) (p : (Hh → ℝ) × (Hh → J → ℝ)) (s : Sx)
    (p' : (Hh → ℝ) × (Hh → J → ℝ)) : DStep P (fun _ _ => 0) d p s p' ↔ PStep P d p s p' := by
  have hz : ∀ (Q : Setup Sx J Hh) (H : Hh → J → ℝ) (q : J → ℝ) (u : Hh → J → ℝ),
      finalD Q (fun _ _ => 0) H q u = final2 Q H q u := fun Q H q u => by
    have : fsettledD Q (fun _ _ => 0) H q u = fsettled2 Q H q u := by
      funext h t; unfold fsettledD fsettled2; ring
    funext h t; unfold finalD final2; rw [this]
  unfold DStep PStep
  simp only [hz]

/-- (iv) A next state exists. -/
theorem dstep_exists [Nonempty Hh] (P : (J → ℝ) → Setup Sx J Hh) (φ : Hh → Sx → ℝ) (d : J → ℝ)
    {p : (Hh → ℝ) × (Hh → J → ℝ)} (hS : ∀ h, 0 < p.1 h) (s : Sx) : ∃ p', DStep P φ d p s p' := by
  set Q := P (Xc p.2)
  obtain ⟨q, u, e⟩ := sel_exists (eco Q).hθ (eco Q).hc (eco Q).hK hS (eco Q).hπ (eco Q).hπ1
    (eco Q).hR (eco Q).hcov (eco Q).hpay
  exact ⟨(fun h => Q.γ h * finalD Q φ p.2 q u h s / (1 + Q.γ h),
    fun h j => (1 - d j) * (p.2 h j + u h j)), q, u, e, fun _ => rfl, fun _ _ => rfl⟩

/-- (iv) Savings stay positive and holdings nonnegative. -/
theorem dstep_pos [Nonempty Hh] {P : (J → ℝ) → Setup Sx J Hh} {φ : Hh → Sx → ℝ} {d : J → ℝ}
    (hφ1 : ∀ h s, φ h s ≤ 1) (hd1 : ∀ j, d j ≤ 1) {p p' : (Hh → ℝ) × (Hh → J → ℝ)} {s : Sx}
    (hH : ∀ h j, 0 ≤ p.2 h j) (hs : DStep P φ d p s p') :
    (∀ h, 0 < p'.1 h) ∧ ∀ h j, 0 ≤ p'.2 h j := by
  obtain ⟨q, u, e, hn, hm⟩ := hs
  refine ⟨fun h => ?_, fun h j => ?_⟩
  · rw [hn h]
    have hγ := (P (Xc p.2)).hγ h
    exact div_pos (mul_pos hγ (finalD_pos e hH hφ1 h s)) (by linarith)
  · rw [hm h j]
    exact mul_nonneg (by linarith [hd1 j]) (add_nonneg (hH h j) ((e.kelly h).nonneg j))

/-- (iv) The next state is unique. -/
theorem dstep_unique {P : (J → ℝ) → Setup Sx J Hh} {φ : Hh → Sx → ℝ} {d : J → ℝ}
    {p : (Hh → ℝ) × (Hh → J → ℝ)} (hS : ∀ h, 0 < p.1 h) {s : Sx}
    {p1 p2 : (Hh → ℝ) × (Hh → J → ℝ)} (h1 : DStep P φ d p s p1) (h2 : DStep P φ d p s p2) :
    p1 = p2 := by
  obtain ⟨q, u, e, hn, hm⟩ := h1
  obtain ⟨q', u', e', hn', hm'⟩ := h2
  set Q := P (Xc p.2) with hQ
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
  have hins : instOut Q p.2 q u = instOut Q p.2 q' u := by
    funext h t; unfold instOut netT; rw [hv]
  have hf2 : finc2 Q p.2 q u = finc2 Q p.2 q' u := by
    funext h t; unfold finc2; rw [hf, hins]
  have ha2 : fallowed2 Q p.2 q u = fallowed2 Q p.2 q' u := by
    funext h t; unfold fallowed2; rw [ha, hins]
  have hsD : fsettledD Q φ p.2 q u = fsettledD Q φ p.2 q' u := by
    funext h t; unfold fsettledD ffund2; rw [hf2, ha2]
  have hfin : finalD Q φ p.2 q u = finalD Q φ p.2 q' u := by
    funext h t; unfold finalD; rw [hsD]
  refine Prod.ext (funext fun h => ?_) (funext fun h => funext fun j => ?_)
  · rw [hn h, hn' h, hfin]
  · rw [hm h j, hm' h j]

/-- (iv) Exactly one path for every sequence of states. -/
theorem dpath_exists_unique [Nonempty Hh] {P : (J → ℝ) → Setup Sx J Hh} {φ : Hh → Sx → ℝ}
    {d : J → ℝ} (hφ1 : ∀ h s, φ h s ≤ 1) (hd1 : ∀ j, d j ≤ 1)
    {p0 : (Hh → ℝ) × (Hh → J → ℝ)} (hp0 : (∀ h, 0 < p0.1 h) ∧ ∀ h j, 0 ≤ p0.2 h j)
    (ω : ℕ → Sx) :
    ∃ Pa : ℕ → (Hh → ℝ) × (Hh → J → ℝ), (Pa 0 = p0 ∧ ∀ t, DStep P φ d (Pa t) (ω t) (Pa (t + 1))) ∧
      (∀ t, (∀ h, 0 < (Pa t).1 h) ∧ ∀ h j, 0 ≤ (Pa t).2 h j) ∧
      ∀ Qa : ℕ → (Hh → ℝ) × (Hh → J → ℝ),
        (Qa 0 = p0 ∧ ∀ t, DStep P φ d (Qa t) (ω t) (Qa (t + 1))) → Qa = Pa := by
  choose f hf using fun (p : Adm Hh J) (s : Sx) => dstep_exists P φ d p.2.1 s
  let g : ℕ → Adm Hh J := fun t =>
    Nat.rec ⟨p0, hp0⟩ (fun n p => ⟨f p (ω n), dstep_pos hφ1 hd1 p.2.2 (hf p (ω n))⟩) t
  have hstep : ∀ t, DStep P φ d (g t).1 (ω t) (g (t + 1)).1 := fun t => hf (g t) (ω t)
  refine ⟨fun t => (g t).1, ⟨rfl, hstep⟩, fun t => (g t).2, fun Qa hQ => ?_⟩
  funext t
  induction t with
  | zero => exact hQ.1
  | succ n ih =>
    have h1 := hQ.2 n
    rw [ih] at h1
    exact dstep_unique (g n).2.1 h1 (hstep n)

end DisputeCost

end

#print axioms DisputeCost.costD_le_fund
#print axioms DisputeCost.accountsD
#print axioms DisputeCost.dstep_zero
#print axioms DisputeCost.dpath_exists_unique
