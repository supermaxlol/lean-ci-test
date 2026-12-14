import OperatingCost

/-! Stage 777 (draft): scrapping idle units (closes 690's scrapping item).

In 690 a unit that stands idle in the realised state (its payoff does not cover its operating cost) still only
depreciates at `d_j` and may run again later. Here a share `ρ_j ∈ [0, 1]` of the units of project `j` that stand
idle is scrapped at the end of the period: installed holdings carry forward as

  `(1 − d_j) · keep_j · (H_hj + u_hj)`,   `keep_j = 1` if `oc_sj ≤ netT_sj` (the unit runs), else `1 − ρ_j`.

`ρ = 0` is 690 (`sstep_zero`); `ρ = 1` scraps every idle unit.

(i)   `keep_mem`: the kept share lies in `[0, 1]`; `scrap_le`: scrapping never carries more units forward than 690.
(ii)  `idle_scrapped`: with `ρ_j = 1`, a project idle in the realised state carries no units forward.
(iii) `sstep_exists`, `sstep_pos`, `sstep_unique`, `spath_exists_unique`: exactly one path for every sequence of
      states; savings positive, holdings and reserve nonnegative. The running decision is the same in every
      equilibrium of a period because the control votes are.
Status: draft. -/
noncomputable section
open scoped BigOperators
open scoped Classical
open Set

namespace ScrapIdle
open OverlapUniqueness OverlapHeteroExistence EndogenousCycle ControlCycle ClaimsCycle FullCycle
  InstalledCapital JointLoop PooledLoop Reserves OperatingCost

variable {Sx J Hh : Type*} [Fintype Sx] [Fintype J] [Fintype Hh]

/-- Share of units kept: all if the unit runs, `1 − ρ` if it stands idle. -/
def keep (ρ : J → ℝ) (m c : ℝ) (j : J) : ℝ := if c ≤ m then 1 else 1 - ρ j

omit [Fintype J] in
/-- (i) The kept share lies in `[0, 1]`. -/
theorem keep_mem {ρ : J → ℝ} (hρ0 : ∀ j, 0 ≤ ρ j) (hρ1 : ∀ j, ρ j ≤ 1) (m c : ℝ) (j : J) :
    0 ≤ keep ρ m c j ∧ keep ρ m c j ≤ 1 := by
  unfold keep
  split_ifs
  · exact ⟨zero_le_one, le_rfl⟩
  · exact ⟨by linarith [hρ1 j], by linarith [hρ0 j]⟩

/-- One period of 690's loop with scrapping of idle units. -/
def SStep (P : (J → ℝ) → Setup Sx J Hh) (oc : (J → ℝ) → Sx → J → ℝ) (ρ d : J → ℝ) (lam : ℝ)
    (p : St Hh J) (s : Sx) (p' : St Hh J) : Prop :=
  ∃ q u, Eqm (eco (P (Xc p.2.1))) p.1 q u ∧
    (∀ h, p'.1 h = (P (Xc p.2.1)).γ h *
      finalO (P (Xc p.2.1)) (oc (Xc p.2.1)) p.2.1 q u lam p.2.2 h s / (1 + (P (Xc p.2.1)).γ h)) ∧
    (∀ h j, p'.2.1 h j = (1 - d j) * keep ρ (netT (P (Xc p.2.1)) q u s j) (oc (Xc p.2.1) s j) j *
      (p.2.1 h j + u h j)) ∧
    p'.2.2 = rsvO (P (Xc p.2.1)) (oc (Xc p.2.1)) p.2.1 q u lam p.2.2 s

/-- (i) With `ρ = 0` the step is 690's. -/
theorem sstep_zero (P : (J → ℝ) → Setup Sx J Hh) (oc : (J → ℝ) → Sx → J → ℝ) (d : J → ℝ) (lam : ℝ)
    (p : St Hh J) (s : Sx) (p' : St Hh J) :
    SStep P oc (fun _ => 0) d lam p s p' ↔ OStep P oc d lam p s p' := by
  have hk : ∀ m c (j : J), keep (fun _ => (0 : ℝ)) m c j = 1 := fun m c j => by
    unfold keep; split_ifs <;> simp
  unfold SStep OStep
  simp only [hk, mul_one]

omit [Fintype J] in
/-- (i) Scrapping never carries more units forward than 690. -/
theorem scrap_le {ρ d : J → ℝ} (hρ0 : ∀ j, 0 ≤ ρ j) (hρ1 : ∀ j, ρ j ≤ 1) (hd1 : ∀ j, d j ≤ 1)
    {x : ℝ} (hx : 0 ≤ x) (m c : ℝ) (j : J) : (1 - d j) * keep ρ m c j * x ≤ (1 - d j) * x := by
  have hk := keep_mem hρ0 hρ1 m c j
  have h1 : 0 ≤ 1 - d j := by linarith [hd1 j]
  have : (1 - d j) * keep ρ m c j ≤ (1 - d j) * 1 := mul_le_mul_of_nonneg_left hk.2 h1
  nlinarith

omit [Fintype J] in
/-- (ii) With full scrapping an idle project carries nothing forward. -/
theorem idle_scrapped {d : J → ℝ} {m c : ℝ} (hidle : m < c) (j : J) (x : ℝ) :
    (1 - d j) * keep (fun _ => (1 : ℝ)) m c j * x = 0 := by
  unfold keep
  rw [ite_eq_right (not_le.2 hidle)]
  ring

/-- (iii) A next state exists. -/
theorem sstep_exists [Nonempty Hh] (P : (J → ℝ) → Setup Sx J Hh) (oc : (J → ℝ) → Sx → J → ℝ)
    (ρ d : J → ℝ) (lam : ℝ) {p : St Hh J} (hS : ∀ h, 0 < p.1 h) (s : Sx) :
    ∃ p', SStep P oc ρ d lam p s p' := by
  set Q := P (Xc p.2.1)
  obtain ⟨q, u, e⟩ := sel_exists (eco Q).hθ (eco Q).hc (eco Q).hK hS (eco Q).hπ (eco Q).hπ1
    (eco Q).hR (eco Q).hcov (eco Q).hpay
  exact ⟨(fun h => Q.γ h * finalO Q (oc (Xc p.2.1)) p.2.1 q u lam p.2.2 h s / (1 + Q.γ h),
    fun h j => (1 - d j) * keep ρ (netT Q q u s j) (oc (Xc p.2.1) s j) j * (p.2.1 h j + u h j),
    rsvO Q (oc (Xc p.2.1)) p.2.1 q u lam p.2.2 s), q, u, e, fun _ => rfl, fun _ _ => rfl, rfl⟩

/-- (iii) The next state is admissible. -/
theorem sstep_pos [Nonempty Hh] {P : (J → ℝ) → Setup Sx J Hh} {oc : (J → ℝ) → Sx → J → ℝ}
    {ρ d : J → ℝ} {lam : ℝ} (hρ0 : ∀ j, 0 ≤ ρ j) (hρ1 : ∀ j, ρ j ≤ 1) (hd1 : ∀ j, d j ≤ 1)
    (hl0 : 0 ≤ lam) (hl1 : lam ≤ 1) {p p' : St Hh J} {s : Sx} (hp : Ok p)
    (hs : SStep P oc ρ d lam p s p') : Ok p' := by
  obtain ⟨q, u, e, hn, hm, hr⟩ := hs
  obtain ⟨_, hH, hr0⟩ := hp
  refine ⟨fun h => ?_, fun h j => ?_, ?_⟩
  · rw [hn h]
    have hγ := (P (Xc p.2.1)).hγ h
    exact div_pos (mul_pos hγ (finalO_pos e hH hr0 hl1 h s)) (by linarith)
  · rw [hm h j]
    exact mul_nonneg (mul_nonneg (by linarith [hd1 j]) (keep_mem hρ0 hρ1 _ _ j).1)
      (add_nonneg (hH h j) ((e.kelly h).nonneg j))
  · rw [hr]; exact rsvO_nonneg e hH hr0 hl0 s

/-- (iii) The next state is unique. -/
theorem sstep_unique {P : (J → ℝ) → Setup Sx J Hh} {oc : (J → ℝ) → Sx → J → ℝ} {ρ d : J → ℝ}
    {lam : ℝ} {p : St Hh J} (hS : ∀ h, 0 < p.1 h) {s : Sx} {p1 p2 : St Hh J}
    (h1 : SStep P oc ρ d lam p s p1) (h2 : SStep P oc ρ d lam p s p2) : p1 = p2 := by
  obtain ⟨q, u, e, hn, hm, hr⟩ := h1
  obtain ⟨q', u', e', hn', hm', hr'⟩ := h2
  set Q := P (Xc p.2.1) with hQ
  set c := oc (Xc p.2.1) with hc
  set H := p.2.1 with hHdef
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
  have hnet : netT Q q u = netT Q q' u := by
    funext t j; unfold netT; rw [hv]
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
  · rw [hm h j, hm' h j, hnet]
  · rw [hr, hr', hrs]

/-- (iii) Exactly one path for every sequence of states. -/
theorem spath_exists_unique [Nonempty Hh] {P : (J → ℝ) → Setup Sx J Hh}
    {oc : (J → ℝ) → Sx → J → ℝ} {ρ d : J → ℝ} {lam : ℝ} (hρ0 : ∀ j, 0 ≤ ρ j) (hρ1 : ∀ j, ρ j ≤ 1)
    (hd1 : ∀ j, d j ≤ 1) (hl0 : 0 ≤ lam) (hl1 : lam ≤ 1) {p0 : St Hh J} (hp0 : Ok p0)
    (ω' : ℕ → Sx) :
    ∃ Pa : ℕ → St Hh J, (Pa 0 = p0 ∧ ∀ t, SStep P oc ρ d lam (Pa t) (ω' t) (Pa (t + 1))) ∧
      (∀ t, Ok (Pa t)) ∧
      ∀ Qa : ℕ → St Hh J, (Qa 0 = p0 ∧ ∀ t, SStep P oc ρ d lam (Qa t) (ω' t) (Qa (t + 1))) →
        Qa = Pa := by
  choose f hf using fun (p : {p : St Hh J // Ok p}) (s : Sx) => sstep_exists P oc ρ d lam p.2.1 s
  let g : ℕ → {p : St Hh J // Ok p} := fun t =>
    Nat.rec ⟨p0, hp0⟩
      (fun n p => ⟨f p (ω' n), sstep_pos hρ0 hρ1 hd1 hl0 hl1 p.2 (hf p (ω' n))⟩) t
  have hstep : ∀ t, SStep P oc ρ d lam (g t).1 (ω' t) (g (t + 1)).1 := fun t => hf (g t) (ω' t)
  refine ⟨fun t => (g t).1, ⟨rfl, hstep⟩, fun t => (g t).2, fun Qa hQ => ?_⟩
  funext t
  induction t with
  | zero => exact hQ.1
  | succ n ih =>
    have h1 := hQ.2 n
    rw [ih] at h1
    exact sstep_unique (g n).2.1 h1 (hstep n)

end ScrapIdle

end

#print axioms ScrapIdle.sstep_zero
#print axioms ScrapIdle.scrap_le
#print axioms ScrapIdle.idle_scrapped
#print axioms ScrapIdle.spath_exists_unique
