import FundedReturn

/-! Stage 790 (draft): claims go through the dispute process across dates, inside the funded cycle.

In 787/788 the admitted claims were a rule `adm` given from outside. Here they are produced by a claims register
carried in the state. Each household's claim has a status, an outstanding amount and an "ever attested" flag:

  none → filed (amount reported) → attested (independent attestation) → paid,
  attested → disputed → upheld → paid,  disputed → rejected (absorbing).

At each date the evidence (new filings, attestations, disputes, rulings) is external and comes with the shock `ξ`.
A claim is admitted at the date when it is attested and not disputed at that date, or upheld. The fund pays the
admitted claims pro rata up to its cap (787). Any unpaid remainder stays outstanding and is paid at later dates;
the claim is closed (`paid`) when nothing is left.

(i)   `cstep_exists`, `cstep_pos`, `cstep_unique`: one date of the whole system (fund cycle of 788 + register) exists,
      keeps every invariant (788's, amounts ≥ 0, every claim past `filed` was attested) and is unique.
(ii)  `paid_due_process`: a claim paid at a date was attested and, at that date, either undisputed or upheld.
      `disputed_unpaid`: a claim under open dispute is not paid.
(iii) `no_overpay`: for every filed claim, payment at the date plus what remains outstanding is at most what was
      outstanding before. Summed over dates, a claim is never paid more than its filed amount.
(iv)  `rejected_stays`, `rejected_never_paid`: along the gated path, a rejected claim stays rejected and is never
      paid again.
(v)   `cpath_exists_unique`: exactly one gated path of the whole system; log and replay from `GatedPath`.

Not claimed: that the attestations and rulings are true (532); deadlines for filing or disputes; appeals; strategic
filing (685). Amounts filed are taken as reported (`max L 0`). -/
noncomputable section
open scoped BigOperators
open Set Finset
open scoped Classical

namespace DisputedFund
open OverlapUniqueness OverlapHeteroExistence IncomeMultiplier ReserveLoop ReserveMaster ReserveNetMaster
  FundedCycle FundedReturn

/-- Claim status. -/
inductive Cs
  | none | filed | attested | disputed | upheld | rejected | paid
  deriving DecidableEq

/-- One claim: status, outstanding amount, ever attested. -/
structure Claim where
  st : Cs
  amt : ℝ
  att : Bool

/-- The date's external evidence. -/
structure Ev (Hh : Type*) where
  file : Hh → Option ℝ
  attest : Hh → Prop
  dispute : Hh → Prop
  ruling : Hh → Option Bool

/-- Admitted amount of one claim at a date. -/
def adm1 (c : Claim) (dis : Prop) : ℝ :=
  if (c.st = Cs.attested ∧ ¬ dis) ∨ c.st = Cs.upheld then c.amt else 0

/-- Close a claim after a payment `π`. -/
def settle (c : Claim) (π : ℝ) : Claim :=
  if c.amt - π ≤ 0 then ⟨Cs.paid, 0, c.att⟩ else ⟨c.st, c.amt - π, c.att⟩

/-- One claim's update at a date, given the evidence and the payment `π`. -/
def upd1 (c : Claim) (f : Option ℝ) (at' dis : Prop) (ru : Option Bool) (π : ℝ) : Claim :=
  match c.st with
  | Cs.none => match f with
    | some L => ⟨Cs.filed, max L 0, false⟩
    | Option.none => c
  | Cs.filed => if at' then ⟨Cs.attested, c.amt, true⟩ else c
  | Cs.attested => if dis then ⟨Cs.disputed, c.amt, c.att⟩ else settle c π
  | Cs.disputed => match ru with
    | some true => ⟨Cs.upheld, c.amt, c.att⟩
    | some false => ⟨Cs.rejected, c.amt, c.att⟩
    | Option.none => c
  | Cs.upheld => settle c π
  | Cs.rejected => c
  | Cs.paid => c

/-- Invariant of one claim: nonnegative amount; past `filed` only if attested. -/
def COk1 (c : Claim) : Prop := 0 ≤ c.amt ∧ (c.st ≠ Cs.none → c.st ≠ Cs.filed → c.att = true)

theorem adm1_nonneg {c : Claim} (hc : COk1 c) (dis : Prop) : 0 ≤ adm1 c dis := by
  unfold adm1; split_ifs
  · exact hc.1
  · exact le_rfl

theorem adm1_le {c : Claim} (hc : COk1 c) (dis : Prop) : adm1 c dis ≤ c.amt := by
  unfold adm1; split_ifs
  · exact le_rfl
  · exact hc.1

theorem settle_ok {c : Claim} (_hc : COk1 c) {π : ℝ} (hatt : c.att = true) : COk1 (settle c π) := by
  unfold settle; split_ifs with h
  · exact ⟨le_rfl, fun _ _ => hatt⟩
  · exact ⟨by linarith, fun _ _ => hatt⟩

theorem settle_amt (c : Claim) {π : ℝ} (hπ : π ≤ c.amt) : π + (settle c π).amt ≤ c.amt := by
  unfold settle; split_ifs with h
  · show π + 0 ≤ c.amt; linarith
  · show π + (c.amt - π) ≤ c.amt; linarith

/-- The update keeps the invariant. -/
theorem upd1_ok {c : Claim} (hc : COk1 c) (f : Option ℝ) (at' dis : Prop) (ru : Option Bool) (π : ℝ) :
    COk1 (upd1 c f at' dis ru π) := by
  obtain ⟨st, amt, att⟩ := c
  obtain ⟨h0, h1⟩ := hc
  simp only at h0 h1
  cases st with
  | none =>
      cases f with
      | none => exact ⟨h0, h1⟩
      | some L => exact ⟨le_max_right L 0, fun _ h => absurd rfl h⟩
  | filed =>
      show COk1 (if at' then ⟨Cs.attested, amt, true⟩ else ⟨Cs.filed, amt, att⟩)
      split_ifs
      · exact ⟨h0, fun _ _ => rfl⟩
      · exact ⟨h0, h1⟩
  | attested =>
      have ha := h1 (by decide) (by decide)
      show COk1 (if dis then ⟨Cs.disputed, amt, att⟩ else settle ⟨Cs.attested, amt, att⟩ π)
      split_ifs
      · exact ⟨h0, fun _ _ => ha⟩
      · exact settle_ok ⟨h0, h1⟩ ha
  | disputed =>
      have ha := h1 (by decide) (by decide)
      rcases ru with _ | b
      · exact ⟨h0, h1⟩
      · cases b
        · exact ⟨h0, fun _ _ => ha⟩
        · exact ⟨h0, fun _ _ => ha⟩
  | upheld =>
      exact settle_ok ⟨h0, h1⟩ (h1 (by decide) (by decide))
  | rejected => exact ⟨h0, h1⟩
  | paid => exact ⟨h0, h1⟩

/-- (iii) Payment plus what remains never exceeds what was outstanding (for a filed claim, any `0 ≤ π ≤ adm`). -/
theorem no_overpay1 {c : Claim} (hc : COk1 c) (hne : c.st ≠ Cs.none) (f : Option ℝ) (at' dis : Prop)
    (ru : Option Bool) {π : ℝ} (hπ0 : 0 ≤ π) (hπ : π ≤ adm1 c dis) :
    π + (upd1 c f at' dis ru π).amt ≤ c.amt := by
  obtain ⟨st, amt, att⟩ := c
  have hle := adm1_le hc dis
  simp only at hle hne
  -- when nothing is admitted, π = 0
  have hz : adm1 ⟨st, amt, att⟩ dis = 0 → π = 0 := fun h => le_antisymm (h ▸ hπ) hπ0
  cases st with
  | none => exact absurd rfl hne
  | filed =>
      have : π = 0 := hz (by unfold adm1; simp)
      subst this
      show 0 + (if at' then (⟨Cs.attested, amt, true⟩ : Claim) else ⟨Cs.filed, amt, att⟩).amt ≤ amt
      split_ifs <;> simp
  | attested =>
      show π + (if dis then (⟨Cs.disputed, amt, att⟩ : Claim) else settle ⟨Cs.attested, amt, att⟩ π).amt ≤ amt
      split_ifs with hd
      · have : π = 0 := hz (by unfold adm1; simp [hd])
        subst this; simp
      · exact settle_amt _ (hπ.trans hle)
  | disputed =>
      have : π = 0 := hz (by unfold adm1; simp)
      subst this
      rcases ru with _ | b
      · show 0 + amt ≤ amt; simp
      · cases b
        · show 0 + amt ≤ amt; simp
        · show 0 + amt ≤ amt; simp
  | upheld => exact settle_amt _ (hπ.trans hle)
  | rejected =>
      have : π = 0 := hz (by unfold adm1; simp)
      subst this; show 0 + amt ≤ amt; simp
  | paid =>
      have : π = 0 := hz (by unfold adm1; simp)
      subst this; show 0 + amt ≤ amt; simp

variable {Sx J Hh Ξ : Type*} [Fintype Sx] [Fintype J] [Fintype Hh]

/-- Admitted claims of the register. -/
def admitted (C : Hh → Claim) (e : Ev Hh) (h : Hh) : ℝ := adm1 (C h) (e.dispute h)

/-- The rules with admitted claims supplied by the register. -/
def rAdm (r : Rules Sx J Hh Ξ) (a : Hh → ℝ) : Rules Sx J Hh Ξ := { r with adm := fun _ _ _ _ _ => a }

omit [Fintype Sx] [Fintype J] in
theorem ok_rAdm {r : Rules Sx J Hh Ξ} (hr : Ok r) {a : Hh → ℝ} (ha : ∀ h, 0 ≤ a h) : Ok (rAdm r a) :=
  ⟨hr.hρ0, hr.hρ1, hr.hκ0, hr.hκ1, hr.hτ0, hr.hτ1, hr.hω, hr.hω1, hr.hL0, hr.hL1, hr.hI,
    fun _ _ _ _ _ h => ha h, hr.hd1, hr.hr0, hr.hr1⟩

/-- Whole state: the fund cycle state and the claims register. -/
abbrev CSt (Hh J : Type*) := FSt Hh J × (Hh → Claim)

def COk (q : CSt Hh J) : Prop := FOk q.1 ∧ ∀ h, COk1 (q.2 h)

/-- Claims paid at the date. -/
def paidC (r : Rules Sx J Hh Ξ) (q : CSt Hh J) (e : Ev Hh) : Hh → ℝ := pay (admitted q.2 e) (cap r q.1.2)

/-- One date of the whole system. -/
def CStep (Av : (J → ℝ) → Finset J) (P : ∀ X : J → ℝ, Ξ → (J → ℝ) → RSetup Sx (Av X) Hh)
    (r : Rules Sx J Hh Ξ) (g : FSt Hh J → Ξ → J → ℝ) (ev : Ξ → Ev Hh) (q : CSt Hh J) (ξ : Ξ) (s : Sx)
    (q' : CSt Hh J) : Prop :=
  RStep Av P (rAdm r (admitted q.2 (ev ξ))) g q.1 ξ s q'.1 ∧
    q'.2 = fun h => upd1 (q.2 h) ((ev ξ).file h) ((ev ξ).attest h) ((ev ξ).dispute h) ((ev ξ).ruling h)
      (paidC r q (ev ξ) h)

variable {r : Rules Sx J Hh Ξ} {g : FSt Hh J → Ξ → J → ℝ} {Av : (J → ℝ) → Finset J} {ev : Ξ → Ev Hh}

omit [Fintype Hh] in
theorem admitted_nonneg {C : Hh → Claim} (hC : ∀ h, COk1 (C h)) (e : Ev Hh) (h : Hh) : 0 ≤ admitted C e h :=
  adm1_nonneg (hC h) _

omit [Fintype J] in
/-- (i) A next state exists. -/
theorem cstep_exists [Nonempty Hh] (hAv : ∀ X, (Av X).Nonempty)
    (P : ∀ X : J → ℝ, Ξ → (J → ℝ) → RSetup Sx (Av X) Hh) (hr : Ok r) {q : CSt Hh J} (hq : COk q)
    (ξ : Ξ) (s : Sx) : ∃ q', CStep Av P r g ev q ξ s q' := by
  obtain ⟨p', hp'⟩ := rstep_exists (g := g) hAv P (ok_rAdm hr (admitted_nonneg hq.2 (ev ξ))) hq.1 ξ s
  exact ⟨(p', _), hp', rfl⟩

omit [Fintype J] in
/-- (i) Every invariant is preserved. -/
theorem cstep_pos {P : ∀ X : J → ℝ, Ξ → (J → ℝ) → RSetup Sx (Av X) Hh} (hr : Ok r)
    (hg : ∀ p ξ j, 0 ≤ g p ξ j) {q q' : CSt Hh J} {ξ : Ξ} {s : Sx} (hq : COk q)
    (hs : CStep Av P r g ev q ξ s q') : COk q' := by
  obtain ⟨h1, h2⟩ := hs
  refine ⟨rstep_pos (ok_rAdm hr (admitted_nonneg hq.2 (ev ξ))) hg hq.1 h1, fun h => ?_⟩
  rw [h2]; exact upd1_ok (hq.2 h) _ _ _ _ _

omit [Fintype J] in
/-- (i) The next state is unique. -/
theorem cstep_unique {P : ∀ X : J → ℝ, Ξ → (J → ℝ) → RSetup Sx (Av X) Hh} (hr : Ok r) {q q1 q2 : CSt Hh J}
    {ξ : Ξ} {s : Sx} (hq : COk q) (h1 : CStep Av P r g ev q ξ s q1) (h2 : CStep Av P r g ev q ξ s q2) :
    q1 = q2 :=
  Prod.ext (rstep_unique (ok_rAdm hr (admitted_nonneg hq.2 (ev ξ))) hq.1 h1.1 h2.1) (h1.2.trans h2.2.symm)

omit [Fintype Sx] [Fintype J] in
/-- (ii) A paid claim was attested and, at that date, undisputed or upheld. -/
theorem paid_due_process {q : CSt Hh J} (hq : COk q) {e : Ev Hh} {h : Hh} (hp : 0 < paidC r q e h) :
    (q.2 h).att = true ∧ (((q.2 h).st = Cs.attested ∧ ¬ e.dispute h) ∨ (q.2 h).st = Cs.upheld) := by
  have hne := pay_ne hp
  unfold admitted adm1 at hne
  split_ifs at hne with hc
  · refine ⟨(hq.2 h).2 ?_ ?_, hc⟩ <;> rcases hc with ⟨hc, -⟩ | hc <;> rw [hc] <;> decide
  · exact absurd rfl hne

omit [Fintype Sx] [Fintype J] in
/-- (ii) A claim under open dispute is not paid. -/
theorem disputed_unpaid {q : CSt Hh J} {e : Ev Hh} {h : Hh} (hd : (q.2 h).st = Cs.disputed) :
    paidC r q e h = 0 := by
  unfold paidC pay admitted adm1
  rw [ite_eq_right (by rintro (⟨hc, -⟩ | hc) <;> rw [hd] at hc <;> exact absurd hc (by decide)), zero_mul]

omit [Fintype Sx] [Fintype J] in
/-- (iii) No overpayment at any date, for every filed claim. -/
theorem no_overpay {q : CSt Hh J} (hq : COk q) (hB : 0 < q.1.2) (hr : Ok r) (e : Ev Hh) {h : Hh}
    (hne : (q.2 h).st ≠ Cs.none) :
    paidC r q e h + (upd1 (q.2 h) (e.file h) (e.attest h) (e.dispute h) (e.ruling h) (paidC r q e h)).amt
      ≤ (q.2 h).amt :=
  no_overpay1 (hq.2 h) hne _ _ _ _ (pay_nonneg (admitted_nonneg hq.2 e) (cap_nonneg hr hB) h)
    (paid_le_admitted (admitted_nonneg hq.2 e) _ h)

omit [Fintype J] in
/-- (v) Exactly one gated path of the whole system; every invariant at every date. -/
theorem cpath_exists_unique [Nonempty Hh] (hAv : ∀ X, (Av X).Nonempty)
    (P : ∀ X : J → ℝ, Ξ → (J → ℝ) → RSetup Sx (Av X) Hh) (hr : Ok r) (hg : ∀ p ξ j, 0 ≤ g p ξ j)
    (cert : CSt Hh J → Ξ → Sx → Prop) {q0 : CSt Hh J} (hq0 : COk q0) (ξ : ℕ → Ξ) (σ : ℕ → Sx) :
    (∀ t, COk (GatedPath.gpath (CStep Av P r g ev) cert q0 ξ σ t)) ∧
    (∀ t, GatedPath.Gated (CStep Av P r g ev) cert (GatedPath.gpath (CStep Av P r g ev) cert q0 ξ σ t) (ξ t)
      (σ t) (GatedPath.gpath (CStep Av P r g ev) cert q0 ξ σ (t + 1))) ∧
    ∀ Qa : ℕ → CSt Hh J, Qa 0 = q0 →
      (∀ t, GatedPath.Gated (CStep Av P r g ev) cert (Qa t) (ξ t) (σ t) (Qa (t + 1))) →
      Qa = GatedPath.gpath (CStep Av P r g ev) cert q0 ξ σ :=
  GatedPath.gated_path COk (fun _ hq a b => cstep_exists hAv P hr hq a b)
    (fun _ _ _ _ hq hs => cstep_pos hr hg hq hs) (fun _ _ _ _ _ hq h1 h2 => cstep_unique hr hq h1 h2) hq0

omit [Fintype J] in
/-- (iv) Along the gated path a rejected claim stays rejected. -/
theorem rejected_stays [Nonempty Hh] (hAv : ∀ X, (Av X).Nonempty)
    (P : ∀ X : J → ℝ, Ξ → (J → ℝ) → RSetup Sx (Av X) Hh) (hr : Ok r) (hg : ∀ p ξ j, 0 ≤ g p ξ j)
    (cert : CSt Hh J → Ξ → Sx → Prop) {q0 : CSt Hh J} (hq0 : COk q0) (ξ : ℕ → Ξ) (σ : ℕ → Sx) {t : ℕ}
    {h : Hh} (hrej : ((GatedPath.gpath (CStep Av P r g ev) cert q0 ξ σ t).2 h).st = Cs.rejected) (k : ℕ) :
    ((GatedPath.gpath (CStep Av P r g ev) cert q0 ξ σ (t + k)).2 h).st = Cs.rejected := by
  obtain ⟨-, hst, -⟩ := cpath_exists_unique (ev := ev) hAv P hr hg cert hq0 ξ σ
  induction k with
  | zero => exact hrej
  | succ k ih =>
      rcases hst (t + k) with ⟨-, -, he⟩ | ⟨-, he⟩
      · rw [show t + (k + 1) = t + k + 1 by omega, he]
        show (upd1 _ _ _ _ _ _).st = Cs.rejected
        unfold upd1; rw [ih]; exact ih
      · rw [show t + (k + 1) = t + k + 1 by omega, he]; exact ih

omit [Fintype J] in
/-- (iv) ... and is never paid again. -/
theorem rejected_never_paid [Nonempty Hh] (hAv : ∀ X, (Av X).Nonempty)
    (P : ∀ X : J → ℝ, Ξ → (J → ℝ) → RSetup Sx (Av X) Hh) (hr : Ok r) (hg : ∀ p ξ j, 0 ≤ g p ξ j)
    (cert : CSt Hh J → Ξ → Sx → Prop) {q0 : CSt Hh J} (hq0 : COk q0) (ξ : ℕ → Ξ) (σ : ℕ → Sx) {t : ℕ}
    {h : Hh} (hrej : ((GatedPath.gpath (CStep Av P r g ev) cert q0 ξ σ t).2 h).st = Cs.rejected) (k : ℕ)
    (e : Ev Hh) : paidC r (GatedPath.gpath (CStep Av P r g ev) cert q0 ξ σ (t + k)) e h = 0 := by
  have hs := rejected_stays hAv P hr hg cert hq0 ξ σ hrej k
  unfold paidC pay admitted adm1
  rw [ite_eq_right (by rintro (⟨hc, -⟩ | hc) <;> rw [hs] at hc <;> exact absurd hc (by decide)), zero_mul]

#print axioms DisputedFund.upd1_ok
#print axioms DisputedFund.no_overpay1
#print axioms DisputedFund.cstep_exists
#print axioms DisputedFund.cstep_pos
#print axioms DisputedFund.cstep_unique
#print axioms DisputedFund.paid_due_process
#print axioms DisputedFund.disputed_unpaid
#print axioms DisputedFund.no_overpay
#print axioms DisputedFund.cpath_exists_unique
#print axioms DisputedFund.rejected_stays
#print axioms DisputedFund.rejected_never_paid

end DisputedFund

end
