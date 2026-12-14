import OperatingCost

/-! Stage 700 (draft): outside claims on installed output (680/690 open item).

In 680–690 installed units pay their whole operating cash flow to their owners. 507's outside claimants (`paidT`)
are paid on NEW units only. Here each project `j` also owes outside claimants the share `ω_j ∈ [0,1]` of its
installed operating cash flow (licence holders, landowners, the protection fund of an earlier round). Owners keep
`1 − ω_j`. In the loop, owners' income, the claims on the fund, and the pools all use the owners' share; holdings
still evolve with the full units.

(i)   `outside_accounts`: owners' installed cash flow + outside claimants' receipts = the full installed operating
      cash flow (690). The claim only redistributes.
(ii)  `owners_le`: outside claims never raise owners' income; `zero_claims`: with `ω = 0` the loop is 690's.
(iii) `cstep_exists`, `cstep_pos`, `cstep_unique`, `cpath_exists_unique`: exactly one path for every sequence of
      states; savings positive, holdings and reserve nonnegative.
(iv)  `balanceC`: over time, owners' accounts close net of operating costs AND outside claims.

The outside claimants are outside the household sector (as in 507). Their receipts leave the loop.
Status: PROVED ON PAPER, Lean draft not yet compiled. -/
noncomputable section
open scoped BigOperators
open scoped Classical
open Set

namespace OutsideClaims
open OverlapUniqueness OverlapHeteroExistence EndogenousCycle ControlCycle ClaimsCycle FullCycle
  InstalledCapital JointLoop PooledLoop Reserves OperatingCost

variable {Sx J Hh : Type*} [Fintype Sx] [Fintype J] [Fintype Hh]

/-- Owners' share of installed units for income purposes. -/
def cut (ω : J → Icc (0 : ℝ) 1) (H : Hh → J → ℝ) : Hh → J → ℝ := fun h j => (1 - (ω j : ℝ)) * H h j

/-- Outside claimants' receipts from household `h`'s installed units. -/
def outR (Q : Setup Sx J Hh) (oc : Sx → J → ℝ) (ω : J → Icc (0 : ℝ) 1) (H : Hh → J → ℝ) (q : J → ℝ)
    (u : Hh → J → ℝ) (h : Hh) (s : Sx) : ℝ :=
  ∑ j, max (netT Q q u s j - oc s j) 0 * ((ω j : ℝ) * H h j)

omit [Fintype J] [Fintype Hh] in
lemma cut_nonneg (ω : J → Icc (0 : ℝ) 1) {H : Hh → J → ℝ} (hH : ∀ h j, 0 ≤ H h j) (h : Hh) (j : J) :
    0 ≤ cut ω H h j :=
  mul_nonneg (sub_nonneg.2 (ω j).2.2) (hH h j)

/-- (i) Owners + outside claimants = full installed operating cash flow. -/
theorem outside_accounts (Q : Setup Sx J Hh) (oc : Sx → J → ℝ) (ω : J → Icc (0 : ℝ) 1)
    (H : Hh → J → ℝ) (q : J → ℝ) (u : Hh → J → ℝ) (h : Hh) (s : Sx) :
    instOp Q oc (cut ω H) q u h s + outR Q oc ω H q u h s = instOp Q oc H q u h s := by
  unfold instOp outR cut
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j _ => by ring

/-- (ii) Outside claims never raise owners' income. -/
theorem owners_le (Q : Setup Sx J Hh) (oc : Sx → J → ℝ) (ω : J → Icc (0 : ℝ) 1) {H : Hh → J → ℝ}
    (hH : ∀ h j, 0 ≤ H h j) (q : J → ℝ) (u : Hh → J → ℝ) (h : Hh) (s : Sx) :
    instOp Q oc (cut ω H) q u h s ≤ instOp Q oc H q u h s := by
  rw [← outside_accounts Q oc ω H q u h s]
  have : 0 ≤ outR Q oc ω H q u h s :=
    Finset.sum_nonneg fun j _ => mul_nonneg (le_max_right _ _) (mul_nonneg (ω j).2.1 (hH h j))
  linarith

omit [Fintype J] [Fintype Hh] in
/-- (ii) With no outside claims owners keep everything. -/
theorem zero_claims (H : Hh → J → ℝ) : cut (fun _ : J => (⟨0, le_rfl, zero_le_one⟩ : Icc (0 : ℝ) 1)) H = H := by
  funext h j; simp [cut]

/-- One period with outside claims on installed output. -/
def CStep (P : (J → ℝ) → Setup Sx J Hh) (oc : (J → ℝ) → Sx → J → ℝ) (ω : J → Icc (0 : ℝ) 1)
    (d : J → ℝ) (lam : ℝ) (p : St Hh J) (s : Sx) (p' : St Hh J) : Prop :=
  ∃ q u, Eqm (eco (P (Xc p.2.1))) p.1 q u ∧
    (∀ h, p'.1 h = (P (Xc p.2.1)).γ h *
      finalO (P (Xc p.2.1)) (oc (Xc p.2.1)) (cut ω p.2.1) q u lam p.2.2 h s / (1 + (P (Xc p.2.1)).γ h)) ∧
    (∀ h j, p'.2.1 h j = (1 - d j) * (p.2.1 h j + u h j)) ∧
    p'.2.2 = rsvO (P (Xc p.2.1)) (oc (Xc p.2.1)) (cut ω p.2.1) q u lam p.2.2 s

/-- (iv) The accounts close over time, net of operating costs and outside claims. -/
theorem balanceC [Nonempty Hh] (Q : Setup Sx J Hh) (oc : Sx → J → ℝ) (ω : J → Icc (0 : ℝ) 1)
    (H : Hh → J → ℝ) (q : J → ℝ) (u : Hh → J → ℝ) (lam r : ℝ) (s : Sx) :
    ∑ h, finalO Q oc (cut ω H) q u lam r h s + rsvO Q oc (cut ω H) q u lam r s =
      ∑ h, fincO Q oc (cut ω H) q u h s + r :=
  balanceO Q oc (cut ω H) q u lam r s

/-- (iii) A next state exists. -/
theorem cstep_exists [Nonempty Hh] (P : (J → ℝ) → Setup Sx J Hh) (oc : (J → ℝ) → Sx → J → ℝ)
    (ω : J → Icc (0 : ℝ) 1) (d : J → ℝ) (lam : ℝ) {p : St Hh J} (hS : ∀ h, 0 < p.1 h) (s : Sx) :
    ∃ p', CStep P oc ω d lam p s p' := by
  set Q := P (Xc p.2.1)
  obtain ⟨q, u, e⟩ := sel_exists (eco Q).hθ (eco Q).hc (eco Q).hK hS (eco Q).hπ (eco Q).hπ1
    (eco Q).hR (eco Q).hcov (eco Q).hpay
  exact ⟨(fun h => Q.γ h * finalO Q (oc (Xc p.2.1)) (cut ω p.2.1) q u lam p.2.2 h s / (1 + Q.γ h),
    fun h j => (1 - d j) * (p.2.1 h j + u h j), rsvO Q (oc (Xc p.2.1)) (cut ω p.2.1) q u lam p.2.2 s),
    q, u, e, fun _ => rfl, fun _ _ => rfl, rfl⟩

/-- (iii) Admissibility is preserved. -/
theorem cstep_pos [Nonempty Hh] {P : (J → ℝ) → Setup Sx J Hh} {oc : (J → ℝ) → Sx → J → ℝ}
    {ω : J → Icc (0 : ℝ) 1} {d : J → ℝ} {lam : ℝ} (hd1 : ∀ j, d j ≤ 1) (hl0 : 0 ≤ lam) (hl1 : lam ≤ 1)
    {p p' : St Hh J} {s : Sx} (hp : Ok p) (hs : CStep P oc ω d lam p s p') : Ok p' := by
  obtain ⟨q, u, e, hn, hm, hr⟩ := hs
  obtain ⟨_, hH, hr0⟩ := hp
  have hH' := cut_nonneg ω hH
  refine ⟨fun h => ?_, fun h j => ?_, ?_⟩
  · rw [hn h]
    have hγ := (P (Xc p.2.1)).hγ h
    exact div_pos (mul_pos hγ (finalO_pos e hH' hr0 hl1 h s)) (by linarith)
  · rw [hm h j]
    exact mul_nonneg (by linarith [hd1 j]) (add_nonneg (hH h j) ((e.kelly h).nonneg j))
  · rw [hr]; exact rsvO_nonneg e hH' hr0 hl0 s

/-- (iii) The next state is unique. -/
theorem cstep_unique {P : (J → ℝ) → Setup Sx J Hh} {oc : (J → ℝ) → Sx → J → ℝ}
    {ω : J → Icc (0 : ℝ) 1} {d : J → ℝ} {lam : ℝ} {p : St Hh J} (hS : ∀ h, 0 < p.1 h) {s : Sx}
    {p1 p2 : St Hh J} (h1 : CStep P oc ω d lam p s p1) (h2 : CStep P oc ω d lam p s p2) : p1 = p2 := by
  obtain ⟨q, u, e, hn, hm, hr⟩ := h1
  obtain ⟨q', u', e', hn', hm', hr'⟩ := h2
  set Q := P (Xc p.2.1) with hQ
  set c := oc (Xc p.2.1) with hc
  set H := cut ω p.2.1 with hHdef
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
  have hop : instOp Q c H q u = instOp Q c H q' u := by
    funext h t; unfold instOp netT; rw [hv]
  have hfO : fincO Q c H q u = fincO Q c H q' u := by
    funext h t; unfold fincO; rw [hf, hop]
  have haO : fallowedO Q c H q u = fallowedO Q c H q' u := by
    funext h t; unfold fallowedO; rw [ha, hop]
  have hF : fundO Q c H q u p.2.2 = fundO Q c H q' u p.2.2 := by
    funext t; unfold fundO; rw [hfO]
  have hP : paidO Q c H q u p.2.2 = paidO Q c H q' u p.2.2 := by
    funext t; unfold paidO; rw [hF, haO]
  have hs3 : fsettledO Q c H q u lam p.2.2 = fsettledO Q c H q' u lam p.2.2 := by
    funext h t; unfold fsettledO; rw [hfO, haO, hF, hP]
  have hfin : finalO Q c H q u lam p.2.2 = finalO Q c H q' u lam p.2.2 := by
    funext h t; unfold finalO; rw [hs3]
  have hrs : rsvO Q c H q u lam p.2.2 s = rsvO Q c H q' u lam p.2.2 s := by
    unfold rsvO; rw [hF, hP]
  refine Prod.ext (funext fun h => ?_) (Prod.ext (funext fun h => funext fun j => ?_) ?_)
  · rw [hn h, hn' h, hfin]
  · rw [hm h j, hm' h j]
  · rw [hr, hr', hrs]

/-- (iii) Exactly one path for every sequence of states. -/
theorem cpath_exists_unique [Nonempty Hh] {P : (J → ℝ) → Setup Sx J Hh}
    {oc : (J → ℝ) → Sx → J → ℝ} {ω : J → Icc (0 : ℝ) 1} {d : J → ℝ} {lam : ℝ}
    (hd1 : ∀ j, d j ≤ 1) (hl0 : 0 ≤ lam) (hl1 : lam ≤ 1) {p0 : St Hh J} (hp0 : Ok p0)
    (ω' : ℕ → Sx) :
    ∃ Pa : ℕ → St Hh J, (Pa 0 = p0 ∧ ∀ t, CStep P oc ω d lam (Pa t) (ω' t) (Pa (t + 1))) ∧
      (∀ t, Ok (Pa t)) ∧
      ∀ Qa : ℕ → St Hh J, (Qa 0 = p0 ∧ ∀ t, CStep P oc ω d lam (Qa t) (ω' t) (Qa (t + 1))) →
        Qa = Pa := by
  choose f hf using fun (p : {p : St Hh J // Ok p}) (s : Sx) => cstep_exists P oc ω d lam p.2.1 s
  let g : ℕ → {p : St Hh J // Ok p} := fun t =>
    Nat.rec ⟨p0, hp0⟩ (fun n p => ⟨f p (ω' n), cstep_pos hd1 hl0 hl1 p.2 (hf p (ω' n))⟩) t
  have hstep : ∀ t, CStep P oc ω d lam (g t).1 (ω' t) (g (t + 1)).1 := fun t => hf (g t) (ω' t)
  refine ⟨fun t => (g t).1, ⟨rfl, hstep⟩, fun t => (g t).2, fun Qa hQ => ?_⟩
  funext t
  induction t with
  | zero => exact hQ.1
  | succ n ih =>
    have h1 := hQ.2 n
    rw [ih] at h1
    exact cstep_unique (g n).2.1 h1 (hstep n)

end OutsideClaims

end

#print axioms OutsideClaims.outside_accounts
#print axioms OutsideClaims.cpath_exists_unique
