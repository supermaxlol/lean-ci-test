import OutsideClaims

/-! Stage 776 (draft): outside claimants as households inside the loop (closes 700's open item).

In 700 each project `j` pays the share `ω_j` of its installed operating cash flow to outside claimants who sit
outside the household sector, so their receipts leave the loop. Here the claimants are households: claim `j` is
held by the households in proportions `σ_j h ≥ 0` with `Σ_h σ_j h = 1`. Household `h`'s income-bearing stake in
project `j` is then

  `withClaims ω σ H h j = (1 − ω_j) H h j + ω_j σ_j h Σ_k H k j`.

(i)   `withClaims_nonneg`, `col_sum`: stakes are nonnegative and each project's stakes add up to its installed
      units. The claims only move income between households.
(ii)  `income_kept`: total installed operating income of households equals 690's full installed operating cash
      flow. Nothing leaves the loop (compare 700 `outside_accounts`, where `outR` leaves).
(iii) `TStep`, `tstep_exists`, `tstep_pos`, `tstep_unique`, `tpath_exists_unique`: 700's loop with any reallocation
      `T` of income stakes that keeps them nonnegative has exactly one path for every sequence of states. 700 is
      `T = cut ω` (`cstep_iff`); claimant households are `T = withClaims ω σ` (`claims_path`).
(iv)  `balanceT`: accounts close each period.
Status: draft. -/
noncomputable section
open scoped BigOperators
open scoped Classical
open Set

namespace ClaimantHouseholds
open OverlapUniqueness OverlapHeteroExistence EndogenousCycle ControlCycle ClaimsCycle FullCycle
  InstalledCapital JointLoop PooledLoop Reserves OperatingCost OutsideClaims

variable {Sx J Hh : Type*} [Fintype Sx] [Fintype J] [Fintype Hh]

/-- Income stakes when outside claims are held by households in proportions `σ`. -/
def withClaims (ω : J → Icc (0 : ℝ) 1) (σ : J → Hh → ℝ) (H : Hh → J → ℝ) : Hh → J → ℝ :=
  fun h j => (1 - (ω j : ℝ)) * H h j + (ω j : ℝ) * σ j h * ∑ k, H k j

omit [Fintype J] in
/-- (i) Stakes are nonnegative. -/
theorem withClaims_nonneg (ω : J → Icc (0 : ℝ) 1) {σ : J → Hh → ℝ} (hσ : ∀ j h, 0 ≤ σ j h)
    {H : Hh → J → ℝ} (hH : ∀ h j, 0 ≤ H h j) (h : Hh) (j : J) : 0 ≤ withClaims ω σ H h j := by
  unfold withClaims
  have h1 : 0 ≤ 1 - (ω j : ℝ) := sub_nonneg.2 (ω j).2.2
  have h2 : 0 ≤ ∑ k, H k j := Finset.sum_nonneg fun k _ => hH k j
  have h3 := mul_nonneg (mul_nonneg (ω j).2.1 (hσ j h)) h2
  have h4 := mul_nonneg h1 (hH h j)
  linarith

omit [Fintype J] in
/-- (i) Each project's stakes add up to its installed units. -/
theorem col_sum (ω : J → Icc (0 : ℝ) 1) {σ : J → Hh → ℝ} (hσ1 : ∀ j, ∑ h, σ j h = 1)
    (H : Hh → J → ℝ) (j : J) : ∑ h, withClaims ω σ H h j = ∑ h, H h j := by
  unfold withClaims
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul, ← Finset.mul_sum, hσ1 j]
  ring

/-- (ii) Nothing leaves the loop: households receive the full installed operating cash flow. -/
theorem income_kept (Q : Setup Sx J Hh) (oc : Sx → J → ℝ) (ω : J → Icc (0 : ℝ) 1) {σ : J → Hh → ℝ}
    (hσ1 : ∀ j, ∑ h, σ j h = 1) (H : Hh → J → ℝ) (q : J → ℝ) (u : Hh → J → ℝ) (s : Sx) :
    ∑ h, instOp Q oc (withClaims ω σ H) q u h s = ∑ h, instOp Q oc H q u h s := by
  have key : ∀ W : Hh → J → ℝ, ∑ h, instOp Q oc W q u h s =
      ∑ j, max (netT Q q u s j - oc s j) 0 * ∑ h, W h j := fun W => by
    unfold instOp
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ => (Finset.mul_sum _ _ _).symm
  rw [key, key]
  exact Finset.sum_congr rfl fun j _ => by rw [col_sum ω hσ1 H j]

/-- One period of 700's loop with a general reallocation `T` of income stakes. -/
def TStep (P : (J → ℝ) → Setup Sx J Hh) (oc : (J → ℝ) → Sx → J → ℝ)
    (T : (Hh → J → ℝ) → Hh → J → ℝ) (d : J → ℝ) (lam : ℝ) (p : St Hh J) (s : Sx) (p' : St Hh J) : Prop :=
  ∃ q u, Eqm (eco (P (Xc p.2.1))) p.1 q u ∧
    (∀ h, p'.1 h = (P (Xc p.2.1)).γ h *
      finalO (P (Xc p.2.1)) (oc (Xc p.2.1)) (T p.2.1) q u lam p.2.2 h s / (1 + (P (Xc p.2.1)).γ h)) ∧
    (∀ h j, p'.2.1 h j = (1 - d j) * (p.2.1 h j + u h j)) ∧
    p'.2.2 = rsvO (P (Xc p.2.1)) (oc (Xc p.2.1)) (T p.2.1) q u lam p.2.2 s

/-- (iii) 700's step is the case `T = cut ω`. -/
theorem cstep_iff (P : (J → ℝ) → Setup Sx J Hh) (oc : (J → ℝ) → Sx → J → ℝ) (ω : J → Icc (0 : ℝ) 1)
    (d : J → ℝ) (lam : ℝ) (p : St Hh J) (s : Sx) (p' : St Hh J) :
    CStep P oc ω d lam p s p' ↔ TStep P oc (cut ω) d lam p s p' := Iff.rfl

/-- (iv) Accounts close each period. -/
theorem balanceT [Nonempty Hh] (Q : Setup Sx J Hh) (oc : Sx → J → ℝ) (T : (Hh → J → ℝ) → Hh → J → ℝ)
    (H : Hh → J → ℝ) (q : J → ℝ) (u : Hh → J → ℝ) (lam r : ℝ) (s : Sx) :
    ∑ h, finalO Q oc (T H) q u lam r h s + rsvO Q oc (T H) q u lam r s =
      ∑ h, fincO Q oc (T H) q u h s + r :=
  balanceO Q oc (T H) q u lam r s

/-- (iii) A next state exists. -/
theorem tstep_exists [Nonempty Hh] (P : (J → ℝ) → Setup Sx J Hh) (oc : (J → ℝ) → Sx → J → ℝ)
    (T : (Hh → J → ℝ) → Hh → J → ℝ) (d : J → ℝ) (lam : ℝ) {p : St Hh J} (hS : ∀ h, 0 < p.1 h)
    (s : Sx) : ∃ p', TStep P oc T d lam p s p' := by
  set Q := P (Xc p.2.1)
  obtain ⟨q, u, e⟩ := sel_exists (eco Q).hθ (eco Q).hc (eco Q).hK hS (eco Q).hπ (eco Q).hπ1
    (eco Q).hR (eco Q).hcov (eco Q).hpay
  exact ⟨(fun h => Q.γ h * finalO Q (oc (Xc p.2.1)) (T p.2.1) q u lam p.2.2 h s / (1 + Q.γ h),
    fun h j => (1 - d j) * (p.2.1 h j + u h j), rsvO Q (oc (Xc p.2.1)) (T p.2.1) q u lam p.2.2 s),
    q, u, e, fun _ => rfl, fun _ _ => rfl, rfl⟩

/-- (iii) The next state is admissible. -/
theorem tstep_pos [Nonempty Hh] {P : (J → ℝ) → Setup Sx J Hh} {oc : (J → ℝ) → Sx → J → ℝ}
    {T : (Hh → J → ℝ) → Hh → J → ℝ}
    (hT : ∀ H : Hh → J → ℝ, (∀ h j, 0 ≤ H h j) → ∀ h j, 0 ≤ T H h j)
    {d : J → ℝ} {lam : ℝ} (hd1 : ∀ j, d j ≤ 1) (hl0 : 0 ≤ lam) (hl1 : lam ≤ 1)
    {p p' : St Hh J} {s : Sx} (hp : Ok p) (hs : TStep P oc T d lam p s p') : Ok p' := by
  obtain ⟨q, u, e, hn, hm, hr⟩ := hs
  obtain ⟨_, hH, hr0⟩ := hp
  have hH' := hT _ hH
  refine ⟨fun h => ?_, fun h j => ?_, ?_⟩
  · rw [hn h]
    have hγ := (P (Xc p.2.1)).hγ h
    exact div_pos (mul_pos hγ (finalO_pos e hH' hr0 hl1 h s)) (by linarith)
  · rw [hm h j]
    exact mul_nonneg (by linarith [hd1 j]) (add_nonneg (hH h j) ((e.kelly h).nonneg j))
  · rw [hr]; exact rsvO_nonneg e hH' hr0 hl0 s

/-- (iii) The next state is unique. -/
theorem tstep_unique {P : (J → ℝ) → Setup Sx J Hh} {oc : (J → ℝ) → Sx → J → ℝ}
    {T : (Hh → J → ℝ) → Hh → J → ℝ} {d : J → ℝ} {lam : ℝ} {p : St Hh J} (hS : ∀ h, 0 < p.1 h) {s : Sx}
    {p1 p2 : St Hh J} (h1 : TStep P oc T d lam p s p1) (h2 : TStep P oc T d lam p s p2) : p1 = p2 := by
  obtain ⟨q, u, e, hn, hm, hr⟩ := h1
  obtain ⟨q', u', e', hn', hm', hr'⟩ := h2
  set Q := P (Xc p.2.1) with hQ
  set c := oc (Xc p.2.1) with hc
  set H := T p.2.1 with hHdef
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
theorem tpath_exists_unique [Nonempty Hh] {P : (J → ℝ) → Setup Sx J Hh}
    {oc : (J → ℝ) → Sx → J → ℝ} {T : (Hh → J → ℝ) → Hh → J → ℝ}
    (hT : ∀ H : Hh → J → ℝ, (∀ h j, 0 ≤ H h j) → ∀ h j, 0 ≤ T H h j) {d : J → ℝ} {lam : ℝ}
    (hd1 : ∀ j, d j ≤ 1) (hl0 : 0 ≤ lam) (hl1 : lam ≤ 1) {p0 : St Hh J} (hp0 : Ok p0)
    (ω' : ℕ → Sx) :
    ∃ Pa : ℕ → St Hh J, (Pa 0 = p0 ∧ ∀ t, TStep P oc T d lam (Pa t) (ω' t) (Pa (t + 1))) ∧
      (∀ t, Ok (Pa t)) ∧
      ∀ Qa : ℕ → St Hh J, (Qa 0 = p0 ∧ ∀ t, TStep P oc T d lam (Qa t) (ω' t) (Qa (t + 1))) →
        Qa = Pa := by
  choose f hf using fun (p : {p : St Hh J // Ok p}) (s : Sx) => tstep_exists P oc T d lam p.2.1 s
  let g : ℕ → {p : St Hh J // Ok p} := fun t =>
    Nat.rec ⟨p0, hp0⟩ (fun n p => ⟨f p (ω' n), tstep_pos hT hd1 hl0 hl1 p.2 (hf p (ω' n))⟩) t
  have hstep : ∀ t, TStep P oc T d lam (g t).1 (ω' t) (g (t + 1)).1 := fun t => hf (g t) (ω' t)
  refine ⟨fun t => (g t).1, ⟨rfl, hstep⟩, fun t => (g t).2, fun Qa hQ => ?_⟩
  funext t
  induction t with
  | zero => exact hQ.1
  | succ n ih =>
    have h1 := hQ.2 n
    rw [ih] at h1
    exact tstep_unique (g n).2.1 h1 (hstep n)

/-- (iii) Claimant households: exactly one path, and nothing leaves the loop. -/
theorem claims_path [Nonempty Hh] {P : (J → ℝ) → Setup Sx J Hh} {oc : (J → ℝ) → Sx → J → ℝ}
    (ω : J → Icc (0 : ℝ) 1) {σ : J → Hh → ℝ} (hσ : ∀ j h, 0 ≤ σ j h) {d : J → ℝ} {lam : ℝ}
    (hd1 : ∀ j, d j ≤ 1) (hl0 : 0 ≤ lam) (hl1 : lam ≤ 1) {p0 : St Hh J} (hp0 : Ok p0) (ω' : ℕ → Sx) :
    ∃ Pa : ℕ → St Hh J,
      (Pa 0 = p0 ∧ ∀ t, TStep P oc (withClaims ω σ) d lam (Pa t) (ω' t) (Pa (t + 1))) ∧
      (∀ t, Ok (Pa t)) ∧
      ∀ Qa : ℕ → St Hh J,
        (Qa 0 = p0 ∧ ∀ t, TStep P oc (withClaims ω σ) d lam (Qa t) (ω' t) (Qa (t + 1))) → Qa = Pa :=
  tpath_exists_unique (fun _ hH h j => withClaims_nonneg ω hσ hH h j) hd1 hl0 hl1 hp0 ω'

end ClaimantHouseholds

end

#print axioms ClaimantHouseholds.col_sum
#print axioms ClaimantHouseholds.income_kept
#print axioms ClaimantHouseholds.tpath_exists_unique
#print axioms ClaimantHouseholds.claims_path
