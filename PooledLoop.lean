import JointLoop

/-! Stage 680 (draft): installed capacity inside protection (679's open item).

In stage 679 installed units pay their owners after the claims pool and the income pool, so protection and pooling
cover only the period's new units. Here installed output passes through the same steps as everything else:
- private losses: the owner keeps the fraction `z h s` of installed output and loses `1 − z h s` (507's loss share);
- the claims pool: the allowed claim on that loss, `d h s · (1 − z h s) · installed output`, joins the claims on
  the pool, and the kept installed output is part of the income the pool levies;
- the voted income pool: its base is resources after the claims pool, installed output included.

(i)   `finc2_pos`, `fsettled2_pos`, `final2_pos`: every household's resources stay positive at each step.
(ii)  `pstep_exists`, `pstep_pos`, `pstep_unique`, `ppath_exists_unique`: exactly one path of savings and installed
      holdings for every sequence of states (under 507's `hinj`).
(iii) `pools2_balance`: the two pools only redistribute: total resources after both pools equal total income before
      them, installed output included. Protection is fully funded from members' own income: nothing is promised
      beyond what is collected.
(iv)  `installed_claims_covered`: when the claims fund covers allowed claims (`Σ allowed ≤ fund`), every household
      receives its allowed claim in full, installed losses included.

Not claimed: claims by outside claimants on installed units' payoff (507's `paidT` covers new units; installed
units pay owners' net payoff after them); the voting weight of installed units in control votes (votes are by new
units, as in 679); a resale market; forward-looking saving.
Status: PROVED ON PAPER, Lean draft not yet compiled. -/
noncomputable section
open scoped BigOperators
open scoped Classical
open Set

namespace PooledLoop
open OverlapUniqueness OverlapHeteroExistence EndogenousCycle EffortCycle ControlCycle ClaimsCycle
  FullCycle InstalledCapital JointLoop

variable {Sx J Hh : Type*} [Fintype Sx] [Fintype J] [Fintype Hh]

/-- Income before the pools, installed output kept after private losses included. -/
def finc2 (Q : Setup Sx J Hh) (H : Hh → J → ℝ) (q : J → ℝ) (u : Hh → J → ℝ) (h : Hh) (s : Sx) : ℝ :=
  finc Q q u h s + Q.C.z h s * instOut Q H q u h s

/-- Allowed claims, installed losses included. -/
def fallowed2 (Q : Setup Sx J Hh) (H : Hh → J → ℝ) (q : J → ℝ) (u : Hh → J → ℝ) (h : Hh)
    (s : Sx) : ℝ :=
  fallowed Q q u h s + Q.C.d h s * ((1 - Q.C.z h s) * instOut Q H q u h s)

/-- The claims fund. -/
def ffund2 (Q : Setup Sx J Hh) (H : Hh → J → ℝ) (q : J → ℝ) (u : Hh → J → ℝ) (s : Sx) : ℝ :=
  Q.C.τ * ∑ h, finc2 Q H q u h s

/-- Resources after the claims pool. -/
def fsettled2 (Q : Setup Sx J Hh) (H : Hh → J → ℝ) (q : J → ℝ) (u : Hh → J → ℝ) (h : Hh)
    (s : Sx) : ℝ :=
  (1 - Q.C.τ) * finc2 Q H q u h s
    + frac (ffund2 Q H q u s) (∑ k, fallowed2 Q H q u k s) * fallowed2 Q H q u h s
    + (ffund2 Q H q u s - frac (ffund2 Q H q u s) (∑ k, fallowed2 Q H q u k s)
        * ∑ k, fallowed2 Q H q u k s) / Fintype.card Hh

/-- Resources after the voted income pool. -/
def final2 (Q : Setup Sx J Hh) (H : Hh → J → ℝ) (q : J → ℝ) (u : Hh → J → ℝ) (h : Hh) (s : Sx) : ℝ :=
  PoolVote.after (fsettled2 Q H q u h) (PoolVote.mean (fsettled2 Q H q u))
    (VotedCycle.rate (eco Q).π (fsettled2 Q H q u)) s

/-- One period. -/
def PStep (P : (J → ℝ) → Setup Sx J Hh) (d : J → ℝ) (p : (Hh → ℝ) × (Hh → J → ℝ)) (s : Sx)
    (p' : (Hh → ℝ) × (Hh → J → ℝ)) : Prop :=
  ∃ q u, Eqm (eco (P (Xc p.2))) p.1 q u ∧
    (∀ h, p'.1 h = (P (Xc p.2)).γ h * final2 (P (Xc p.2)) p.2 q u h s / (1 + (P (Xc p.2)).γ h)) ∧
    ∀ h j, p'.2 h j = (1 - d j) * (p.2 h j + u h j)

section pos
variable {Q : Setup Sx J Hh} {S : Hh → ℝ} {H : Hh → J → ℝ} {q : J → ℝ} {u : Hh → J → ℝ}

theorem finc2_pos (e : Eqm (eco Q) S q u) (hH : ∀ h j, 0 ≤ H h j) (h : Hh) (s : Sx) :
    0 < finc2 Q H q u h s :=
  add_pos_of_pos_of_nonneg (finc_pos (P := Q) e h s)
    (mul_nonneg (Q.C.hz h s).le (instOut_nonneg Q hH q u h s))

theorem fallowed2_nonneg (e : Eqm (eco Q) S q u) (hH : ∀ h j, 0 ≤ H h j) (h : Hh) (s : Sx) :
    0 ≤ fallowed2 Q H q u h s :=
  add_nonneg
    (mul_nonneg (Q.C.hd h s) (mul_nonneg (sub_nonneg.2 (Q.C.hz1 h s)) (netW_pos (P := Q) e h s).le))
    (mul_nonneg (Q.C.hd h s) (mul_nonneg (sub_nonneg.2 (Q.C.hz1 h s))
      (instOut_nonneg Q hH q u h s)))

theorem ffund2_nonneg (e : Eqm (eco Q) S q u) (hH : ∀ h j, 0 ≤ H h j) (s : Sx) :
    0 ≤ ffund2 Q H q u s :=
  mul_nonneg Q.C.hτ0 (Finset.sum_nonneg fun h _ => (finc2_pos e hH h s).le)

theorem fsettled2_pos (e : Eqm (eco Q) S q u) (hH : ∀ h j, 0 ≤ H h j) (h : Hh) (s : Sx) :
    0 < fsettled2 Q H q u h s := by
  have h1 := mul_pos (sub_pos.2 Q.C.hτ1) (finc2_pos e hH h s)
  have hP := ffund2_nonneg e hH s
  have h2 : 0 ≤ frac (ffund2 Q H q u s) (∑ k, fallowed2 Q H q u k s) * fallowed2 Q H q u h s :=
    mul_nonneg (frac_nonneg hP) (fallowed2_nonneg e hH h s)
  have h3 : 0 ≤ (ffund2 Q H q u s - frac (ffund2 Q H q u s) (∑ k, fallowed2 Q H q u k s)
        * ∑ k, fallowed2 Q H q u k s) / (Fintype.card Hh : ℝ) :=
    div_nonneg (sub_nonneg.2 (pay_le_pool hP)) (Nat.cast_nonneg _)
  unfold fsettled2
  linarith

theorem final2_pos [Nonempty Hh] (e : Eqm (eco Q) S q u) (hH : ∀ h j, 0 ≤ H h j) (h : Hh)
    (s : Sx) : 0 < final2 Q H q u h s :=
  PoolVote.after_pos (fsettled2_pos e hH h) (PoolVote.mean_pos (fsettled2_pos e hH))
    (VotedCycle.rate_undefeated (fun h s => ((eco Q).hπ h s).le) (fsettled2_pos e hH)).1 s

end pos

/-- (ii) A next state exists. -/
theorem pstep_exists [Nonempty Hh] (P : (J → ℝ) → Setup Sx J Hh) (d : J → ℝ)
    {p : (Hh → ℝ) × (Hh → J → ℝ)} (hS : ∀ h, 0 < p.1 h) (s : Sx) : ∃ p', PStep P d p s p' := by
  set Q := P (Xc p.2)
  obtain ⟨q, u, e⟩ := sel_exists (eco Q).hθ (eco Q).hc (eco Q).hK hS (eco Q).hπ (eco Q).hπ1
    (eco Q).hR (eco Q).hcov (eco Q).hpay
  exact ⟨(fun h => Q.γ h * final2 Q p.2 q u h s / (1 + Q.γ h),
    fun h j => (1 - d j) * (p.2 h j + u h j)), q, u, e, fun _ => rfl, fun _ _ => rfl⟩

/-- (ii) Savings stay positive and holdings nonnegative. -/
theorem pstep_pos [Nonempty Hh] {P : (J → ℝ) → Setup Sx J Hh} {d : J → ℝ} (hd1 : ∀ j, d j ≤ 1)
    {p p' : (Hh → ℝ) × (Hh → J → ℝ)} {s : Sx} (hH : ∀ h j, 0 ≤ p.2 h j) (hs : PStep P d p s p') :
    (∀ h, 0 < p'.1 h) ∧ ∀ h j, 0 ≤ p'.2 h j := by
  obtain ⟨q, u, e, hn, hm⟩ := hs
  refine ⟨fun h => ?_, fun h j => ?_⟩
  · rw [hn h]
    have hγ := (P (Xc p.2)).hγ h
    exact div_pos (mul_pos hγ (final2_pos e hH h s)) (by linarith)
  · rw [hm h j]
    exact mul_nonneg (by linarith [hd1 j]) (add_nonneg (hH h j) ((e.kelly h).nonneg j))

/-- (ii) The next state is unique. -/
theorem pstep_unique {P : (J → ℝ) → Setup Sx J Hh} {d : J → ℝ}
    {p : (Hh → ℝ) × (Hh → J → ℝ)} (hS : ∀ h, 0 < p.1 h) {s : Sx}
    {p1 p2 : (Hh → ℝ) × (Hh → J → ℝ)} (h1 : PStep P d p s p1) (h2 : PStep P d p s p2) :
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
  have hs2 : fsettled2 Q p.2 q u = fsettled2 Q p.2 q' u := by
    funext h t; unfold fsettled2 ffund2; rw [hf2, ha2]
  have hfin : final2 Q p.2 q u = final2 Q p.2 q' u := by
    funext h t; unfold final2; rw [hs2]
  refine Prod.ext (funext fun h => ?_) (funext fun h => funext fun j => ?_)
  · rw [hn h, hn' h, hfin]
  · rw [hm h j, hm' h j]

/-- (ii) Exactly one path for every sequence of states. -/
theorem ppath_exists_unique [Nonempty Hh] {P : (J → ℝ) → Setup Sx J Hh} {d : J → ℝ}
    (hd1 : ∀ j, d j ≤ 1)
    {p0 : (Hh → ℝ) × (Hh → J → ℝ)} (hp0 : (∀ h, 0 < p0.1 h) ∧ ∀ h j, 0 ≤ p0.2 h j)
    (ω : ℕ → Sx) :
    ∃ Pa : ℕ → (Hh → ℝ) × (Hh → J → ℝ), (Pa 0 = p0 ∧ ∀ t, PStep P d (Pa t) (ω t) (Pa (t + 1))) ∧
      (∀ t, (∀ h, 0 < (Pa t).1 h) ∧ ∀ h j, 0 ≤ (Pa t).2 h j) ∧
      ∀ Qa : ℕ → (Hh → ℝ) × (Hh → J → ℝ),
        (Qa 0 = p0 ∧ ∀ t, PStep P d (Qa t) (ω t) (Qa (t + 1))) → Qa = Pa := by
  choose f hf using fun (p : Adm Hh J) (s : Sx) => pstep_exists P d p.2.1 s
  let g : ℕ → Adm Hh J := fun t =>
    Nat.rec ⟨p0, hp0⟩ (fun n p => ⟨f p (ω n), pstep_pos hd1 p.2.2 (hf p (ω n))⟩) t
  have hstep : ∀ t, PStep P d (g t).1 (ω t) (g (t + 1)).1 := fun t => hf (g t) (ω t)
  refine ⟨fun t => (g t).1, ⟨rfl, hstep⟩, fun t => (g t).2, fun Qa hQ => ?_⟩
  funext t
  induction t with
  | zero => exact hQ.1
  | succ n ih =>
      have h1 := hQ.2 n
      rw [ih] at h1
      exact pstep_unique (g n).2.1 h1 (hstep n)

/-- (iii) The two pools only redistribute, installed output included. -/
theorem pools2_balance [Nonempty Hh] (Q : Setup Sx J Hh) (H : Hh → J → ℝ) (q : J → ℝ)
    (u : Hh → J → ℝ) (s : Sx) :
    ∑ h, final2 Q H q u h s = ∑ h, finc2 Q H q u h s := by
  have hN : (Fintype.card Hh : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have h1 : ∑ h, final2 Q H q u h s = ∑ h, fsettled2 Q H q u h s := by
    unfold final2 PoolVote.after PoolVote.mean
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul]
    field_simp
    ring
  rw [h1]
  unfold fsettled2
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_div_cancel₀ _ hN]
  unfold ffund2
  ring

/-- (iv) A solvent claims fund pays every allowed claim in full, installed losses included. -/
theorem installed_claims_covered (Q : Setup Sx J Hh) (H : Hh → J → ℝ) (q : J → ℝ)
    (u : Hh → J → ℝ) (s : Sx) (hsolv : ∑ k, fallowed2 Q H q u k s ≤ ffund2 Q H q u s) (h : Hh) :
    frac (ffund2 Q H q u s) (∑ k, fallowed2 Q H q u k s) * fallowed2 Q H q u h s =
      fallowed2 Q H q u h s := by
  unfold frac
  rw [ite_eq_left hsolv, one_mul]

end PooledLoop

end

#print axioms PooledLoop.ppath_exists_unique
#print axioms PooledLoop.pools2_balance
#print axioms PooledLoop.installed_claims_covered
