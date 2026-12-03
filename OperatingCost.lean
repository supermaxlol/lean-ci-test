import Reserves

/-! Stage 690 (draft): operating costs on installed units.

In stages 678–689 an installed unit pays its full payoff `netT s j` every period at no running cost; it only
depreciates. Here every installed unit of project `j` that runs in state `s` uses up the operating cost `oc s j ≥ 0`
(labour, materials, maintenance). Running is decided after the state is known (a variable cost): a unit runs iff its
payoff covers its operating cost, otherwise it stands idle and costs nothing. So the installed cash flow per unit is
`max(netT s j − oc s j, 0)`.

The loop is stage 689's (reserve carried) with installed output replaced by installed OPERATING cash flow, in
households' income, in the private losses that are claimed on the fund, and in the pools.

(i)   `shutdown_best`: the per-unit cash flow is the better of running and idling, and equals running's iff the
      payoff covers the cost (`runs_iff`).
(ii)  `cost_accounts`: gross output of the running units = operating cash flow + operating cost incurred.
(iii) `op_le_out`: operating costs never raise cash flow; `zero_cost`: with no operating cost the cash flow is 689's
      installed output (so 689 is the case `oc = 0`).
(iv)  `ostep_exists`, `ostep_pos`, `ostep_unique`, `opath_exists_unique`: exactly one path for every sequence of
      states; savings positive, holdings and reserve nonnegative.
(v)   `balanceO`: the accounts close over time, net of operating costs: resources after both pools plus the new
      reserve = income (net of operating costs) plus the old reserve.

Not claimed: costs that must be committed before the state is known (then income can fall below zero in bad states
and a limited-liability rule is needed); costs on NEW units beyond 495's real cost (unchanged); scrapping a unit
permanently when it is idle (it still depreciates at `d`, and may run again later).
Status: PROVED ON PAPER, Lean draft not yet compiled. -/
noncomputable section
open scoped BigOperators
open scoped Classical
open Set

namespace OperatingCost
open OverlapUniqueness OverlapHeteroExistence EndogenousCycle ControlCycle ClaimsCycle FullCycle
  InstalledCapital JointLoop PooledLoop Reserves

variable {Sx J Hh : Type*} [Fintype Sx] [Fintype J] [Fintype Hh]

/-- A unit of project `j` runs in state `s` iff its payoff covers its operating cost. -/
def Runs (Q : Setup Sx J Hh) (oc : Sx → J → ℝ) (q : J → ℝ) (u : Hh → J → ℝ) (s : Sx) (j : J) : Prop :=
  oc s j ≤ netT Q q u s j

/-- Installed operating cash flow of household `h`. -/
def instOp (Q : Setup Sx J Hh) (oc : Sx → J → ℝ) (H : Hh → J → ℝ) (q : J → ℝ) (u : Hh → J → ℝ)
    (h : Hh) (s : Sx) : ℝ :=
  ∑ j, max (netT Q q u s j - oc s j) 0 * H h j

section defs
variable (Q : Setup Sx J Hh) (oc : Sx → J → ℝ) (H : Hh → J → ℝ) (q : J → ℝ) (u : Hh → J → ℝ)

def fincO (h : Hh) (s : Sx) : ℝ := finc Q q u h s + Q.C.z h s * instOp Q oc H q u h s

def fallowedO (h : Hh) (s : Sx) : ℝ :=
  fallowed Q q u h s + Q.C.d h s * ((1 - Q.C.z h s) * instOp Q oc H q u h s)

def fundO (r : ℝ) (s : Sx) : ℝ := Q.C.τ * ∑ h, fincO Q oc H q u h s + r

def paidO (r : ℝ) (s : Sx) : ℝ :=
  frac (fundO Q oc H q u r s) (∑ k, fallowedO Q oc H q u k s) * ∑ k, fallowedO Q oc H q u k s

def rsvO (lam r : ℝ) (s : Sx) : ℝ := lam * (fundO Q oc H q u r s - paidO Q oc H q u r s)

def fsettledO (lam r : ℝ) (h : Hh) (s : Sx) : ℝ :=
  (1 - Q.C.τ) * fincO Q oc H q u h s
    + frac (fundO Q oc H q u r s) (∑ k, fallowedO Q oc H q u k s) * fallowedO Q oc H q u h s
    + (1 - lam) * (fundO Q oc H q u r s - paidO Q oc H q u r s) / Fintype.card Hh

def finalO (lam r : ℝ) (h : Hh) (s : Sx) : ℝ :=
  PoolVote.after (fsettledO Q oc H q u lam r h) (PoolVote.mean (fsettledO Q oc H q u lam r))
    (VotedCycle.rate (eco Q).π (fsettledO Q oc H q u lam r)) s

end defs

/-- One period with operating costs and a carried reserve. -/
def OStep (P : (J → ℝ) → Setup Sx J Hh) (oc : (J → ℝ) → Sx → J → ℝ) (d : J → ℝ) (lam : ℝ)
    (p : St Hh J) (s : Sx) (p' : St Hh J) : Prop :=
  ∃ q u, Eqm (eco (P (Xc p.2.1))) p.1 q u ∧
    (∀ h, p'.1 h = (P (Xc p.2.1)).γ h *
      finalO (P (Xc p.2.1)) (oc (Xc p.2.1)) p.2.1 q u lam p.2.2 h s / (1 + (P (Xc p.2.1)).γ h)) ∧
    (∀ h j, p'.2.1 h j = (1 - d j) * (p.2.1 h j + u h j)) ∧
    p'.2.2 = rsvO (P (Xc p.2.1)) (oc (Xc p.2.1)) p.2.1 q u lam p.2.2 s

/-- (i) Running or idling, whichever pays more. -/
theorem shutdown_best (x c : ℝ) : x - c ≤ max (x - c) 0 ∧ 0 ≤ max (x - c) 0 ∧
    (max (x - c) 0 = x - c ∨ max (x - c) 0 = 0) :=
  ⟨le_max_left _ _, le_max_right _ _, by
    rcases le_total 0 (x - c) with h | h
    · exact Or.inl (max_eq_left h)
    · exact Or.inr (max_eq_right h)⟩

/-- (i) The cash flow is running's exactly when the payoff covers the cost. -/
theorem runs_iff {x c : ℝ} : max (x - c) 0 = (if c ≤ x then x - c else 0) := by
  split_ifs with h
  · exact max_eq_left (by linarith)
  · exact max_eq_right (by linarith)

/-- (ii) Gross output of running units = operating cash flow + operating cost incurred. -/
theorem cost_accounts (Q : Setup Sx J Hh) (oc : Sx → J → ℝ) (H : Hh → J → ℝ) (q : J → ℝ)
    (u : Hh → J → ℝ) (h : Hh) (s : Sx) :
    ∑ j, (if Runs Q oc q u s j then netT Q q u s j else 0) * H h j =
      instOp Q oc H q u h s + ∑ j, (if Runs Q oc q u s j then oc s j else 0) * H h j := by
  unfold instOp
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [runs_iff]
  unfold Runs
  split_ifs <;> ring

/-- (iii) Operating costs never raise cash flow. -/
theorem op_le_out (Q : Setup Sx J Hh) {oc : Sx → J → ℝ} (hoc : ∀ s j, 0 ≤ oc s j) {H : Hh → J → ℝ}
    (hH : ∀ h j, 0 ≤ H h j) (q : J → ℝ) (u : Hh → J → ℝ) (h : Hh) (s : Sx) :
    instOp Q oc H q u h s ≤ instOut Q H q u h s := by
  unfold instOp instOut
  refine Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_right ?_ (hH h j)
  have hn : 0 ≤ netT Q q u s j :=
    tilt_nonneg (eco Q).hR (altNet_nonneg Q) (votes_mem Q q u) s j
  exact max_le (by linarith [hoc s j]) hn

/-- (iii) With no operating cost, installed cash flow is 689's installed output. -/
theorem zero_cost (Q : Setup Sx J Hh) (H : Hh → J → ℝ) (q : J → ℝ) (u : Hh → J → ℝ) (h : Hh)
    (s : Sx) : instOp Q (fun _ _ => 0) H q u h s = instOut Q H q u h s := by
  unfold instOp instOut
  refine Finset.sum_congr rfl fun j _ => ?_
  have hn : 0 ≤ netT Q q u s j :=
    tilt_nonneg (eco Q).hR (altNet_nonneg Q) (votes_mem Q q u) s j
  rw [sub_zero, max_eq_left hn]

section pos
variable {Q : Setup Sx J Hh} {oc : Sx → J → ℝ} {S : Hh → ℝ} {H : Hh → J → ℝ} {q : J → ℝ}
  {u : Hh → J → ℝ} {r lam : ℝ}

theorem instOp_nonneg (hH : ∀ h j, 0 ≤ H h j) (h : Hh) (s : Sx) : 0 ≤ instOp Q oc H q u h s :=
  Finset.sum_nonneg fun j _ => mul_nonneg (le_max_right _ _) (hH h j)

theorem fincO_pos (e : Eqm (eco Q) S q u) (hH : ∀ h j, 0 ≤ H h j) (h : Hh) (s : Sx) :
    0 < fincO Q oc H q u h s :=
  add_pos_of_pos_of_nonneg (finc_pos (P := Q) e h s)
    (mul_nonneg (Q.C.hz h s).le (instOp_nonneg hH h s))

theorem fallowedO_nonneg (e : Eqm (eco Q) S q u) (hH : ∀ h j, 0 ≤ H h j) (h : Hh) (s : Sx) :
    0 ≤ fallowedO Q oc H q u h s :=
  add_nonneg
    (mul_nonneg (Q.C.hd h s) (mul_nonneg (sub_nonneg.2 (Q.C.hz1 h s)) (netW_pos (P := Q) e h s).le))
    (mul_nonneg (Q.C.hd h s) (mul_nonneg (sub_nonneg.2 (Q.C.hz1 h s)) (instOp_nonneg hH h s)))

theorem fundO_nonneg (e : Eqm (eco Q) S q u) (hH : ∀ h j, 0 ≤ H h j) (hr : 0 ≤ r) (s : Sx) :
    0 ≤ fundO Q oc H q u r s :=
  add_nonneg (mul_nonneg Q.C.hτ0 (Finset.sum_nonneg fun h _ => (fincO_pos e hH h s).le)) hr

theorem payO_le_fund (e : Eqm (eco Q) S q u) (hH : ∀ h j, 0 ≤ H h j) (hr : 0 ≤ r) (s : Sx) :
    paidO Q oc H q u r s ≤ fundO Q oc H q u r s :=
  pay_le_pool (fundO_nonneg e hH hr s)

theorem rsvO_nonneg (e : Eqm (eco Q) S q u) (hH : ∀ h j, 0 ≤ H h j) (hr : 0 ≤ r) (hl0 : 0 ≤ lam)
    (s : Sx) : 0 ≤ rsvO Q oc H q u lam r s :=
  mul_nonneg hl0 (sub_nonneg.2 (payO_le_fund e hH hr s))

theorem fsettledO_pos (e : Eqm (eco Q) S q u) (hH : ∀ h j, 0 ≤ H h j) (hr : 0 ≤ r) (hl1 : lam ≤ 1)
    (h : Hh) (s : Sx) : 0 < fsettledO Q oc H q u lam r h s := by
  have h1 := mul_pos (sub_pos.2 Q.C.hτ1) (fincO_pos (oc := oc) e hH h s)
  have h2 : 0 ≤ frac (fundO Q oc H q u r s) (∑ k, fallowedO Q oc H q u k s) *
      fallowedO Q oc H q u h s :=
    mul_nonneg (frac_nonneg (fundO_nonneg e hH hr s)) (fallowedO_nonneg e hH h s)
  have h3 : 0 ≤ (1 - lam) * (fundO Q oc H q u r s - paidO Q oc H q u r s) / (Fintype.card Hh : ℝ) :=
    div_nonneg (mul_nonneg (sub_nonneg.2 hl1) (sub_nonneg.2 (payO_le_fund e hH hr s)))
      (Nat.cast_nonneg _)
  unfold fsettledO
  linarith

theorem finalO_pos [Nonempty Hh] (e : Eqm (eco Q) S q u) (hH : ∀ h j, 0 ≤ H h j) (hr : 0 ≤ r)
    (hl1 : lam ≤ 1) (h : Hh) (s : Sx) : 0 < finalO Q oc H q u lam r h s :=
  PoolVote.after_pos (fsettledO_pos e hH hr hl1 h) (PoolVote.mean_pos (fsettledO_pos e hH hr hl1))
    (VotedCycle.rate_undefeated (fun h s => ((eco Q).hπ h s).le) (fsettledO_pos e hH hr hl1)).1 s

end pos

/-- (v) The accounts close over time, net of operating costs. -/
theorem balanceO [Nonempty Hh] (Q : Setup Sx J Hh) (oc : Sx → J → ℝ) (H : Hh → J → ℝ) (q : J → ℝ)
    (u : Hh → J → ℝ) (lam r : ℝ) (s : Sx) :
    ∑ h, finalO Q oc H q u lam r h s + rsvO Q oc H q u lam r s = ∑ h, fincO Q oc H q u h s + r := by
  have hN : (Fintype.card Hh : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have h1 : ∑ h, finalO Q oc H q u lam r h s = ∑ h, fsettledO Q oc H q u lam r h s :=
    after_sum (fsettledO Q oc H q u lam r) _ s
  rw [h1]
  unfold fsettledO
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_div_cancel₀ _ hN]
  unfold rsvO paidO fundO
  ring

/-- (iv) A next state exists. -/
theorem ostep_exists [Nonempty Hh] (P : (J → ℝ) → Setup Sx J Hh) (oc : (J → ℝ) → Sx → J → ℝ)
    (d : J → ℝ) (lam : ℝ) {p : St Hh J} (hS : ∀ h, 0 < p.1 h) (s : Sx) :
    ∃ p', OStep P oc d lam p s p' := by
  set Q := P (Xc p.2.1)
  obtain ⟨q, u, e⟩ := sel_exists (eco Q).hθ (eco Q).hc (eco Q).hK hS (eco Q).hπ (eco Q).hπ1
    (eco Q).hR (eco Q).hcov (eco Q).hpay
  exact ⟨(fun h => Q.γ h * finalO Q (oc (Xc p.2.1)) p.2.1 q u lam p.2.2 h s / (1 + Q.γ h),
    fun h j => (1 - d j) * (p.2.1 h j + u h j), rsvO Q (oc (Xc p.2.1)) p.2.1 q u lam p.2.2 s),
    q, u, e, fun _ => rfl, fun _ _ => rfl, rfl⟩

/-- (iv) Admissibility is preserved. -/
theorem ostep_pos [Nonempty Hh] {P : (J → ℝ) → Setup Sx J Hh} {oc : (J → ℝ) → Sx → J → ℝ}
    {d : J → ℝ} {lam : ℝ} (hd1 : ∀ j, d j ≤ 1) (hl0 : 0 ≤ lam) (hl1 : lam ≤ 1) {p p' : St Hh J}
    {s : Sx} (hp : Ok p) (hs : OStep P oc d lam p s p') : Ok p' := by
  obtain ⟨q, u, e, hn, hm, hr⟩ := hs
  obtain ⟨_, hH, hr0⟩ := hp
  refine ⟨fun h => ?_, fun h j => ?_, ?_⟩
  · rw [hn h]
    have hγ := (P (Xc p.2.1)).hγ h
    exact div_pos (mul_pos hγ (finalO_pos e hH hr0 hl1 h s)) (by linarith)
  · rw [hm h j]
    exact mul_nonneg (by linarith [hd1 j]) (add_nonneg (hH h j) ((e.kelly h).nonneg j))
  · rw [hr]; exact rsvO_nonneg e hH hr0 hl0 s

/-- (iv) The next state is unique. -/
theorem ostep_unique {P : (J → ℝ) → Setup Sx J Hh} {oc : (J → ℝ) → Sx → J → ℝ} {d : J → ℝ}
    {lam : ℝ} {p : St Hh J} (hS : ∀ h, 0 < p.1 h) {s : Sx} {p1 p2 : St Hh J}
    (h1 : OStep P oc d lam p s p1) (h2 : OStep P oc d lam p s p2) : p1 = p2 := by
  obtain ⟨q, u, e, hn, hm, hr⟩ := h1
  obtain ⟨q', u', e', hn', hm', hr'⟩ := h2
  set Q := P (Xc p.2.1) with hQ
  set c := oc (Xc p.2.1) with hc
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
  have hop : instOp Q c p.2.1 q u = instOp Q c p.2.1 q' u := by
    funext h t; unfold instOp netT; rw [hv]
  have hfO : fincO Q c p.2.1 q u = fincO Q c p.2.1 q' u := by
    funext h t; unfold fincO; rw [hf, hop]
  have haO : fallowedO Q c p.2.1 q u = fallowedO Q c p.2.1 q' u := by
    funext h t; unfold fallowedO; rw [ha, hop]
  have hF : fundO Q c p.2.1 q u p.2.2 = fundO Q c p.2.1 q' u p.2.2 := by
    funext t; unfold fundO; rw [hfO]
  have hP : paidO Q c p.2.1 q u p.2.2 = paidO Q c p.2.1 q' u p.2.2 := by
    funext t; unfold paidO; rw [hF, haO]
  have hs3 : fsettledO Q c p.2.1 q u lam p.2.2 = fsettledO Q c p.2.1 q' u lam p.2.2 := by
    funext h t; unfold fsettledO; rw [hfO, haO, hF, hP]
  have hfin : finalO Q c p.2.1 q u lam p.2.2 = finalO Q c p.2.1 q' u lam p.2.2 := by
    funext h t; unfold finalO; rw [hs3]
  have hrs : rsvO Q c p.2.1 q u lam p.2.2 s = rsvO Q c p.2.1 q' u lam p.2.2 s := by
    unfold rsvO; rw [hF, hP]
  refine Prod.ext (funext fun h => ?_) (Prod.ext (funext fun h => funext fun j => ?_) ?_)
  · rw [hn h, hn' h, hfin]
  · rw [hm h j, hm' h j]
  · rw [hr, hr', hrs]

/-- (iv) Exactly one path for every sequence of states. -/
theorem opath_exists_unique [Nonempty Hh] {P : (J → ℝ) → Setup Sx J Hh}
    {oc : (J → ℝ) → Sx → J → ℝ} {d : J → ℝ} {lam : ℝ}
    (hd1 : ∀ j, d j ≤ 1) (hl0 : 0 ≤ lam) (hl1 : lam ≤ 1) {p0 : St Hh J} (hp0 : Ok p0)
    (ω : ℕ → Sx) :
    ∃ Pa : ℕ → St Hh J, (Pa 0 = p0 ∧ ∀ t, OStep P oc d lam (Pa t) (ω t) (Pa (t + 1))) ∧
      (∀ t, Ok (Pa t)) ∧
      ∀ Qa : ℕ → St Hh J, (Qa 0 = p0 ∧ ∀ t, OStep P oc d lam (Qa t) (ω t) (Qa (t + 1))) →
        Qa = Pa := by
  choose f hf using fun (p : {p : St Hh J // Ok p}) (s : Sx) => ostep_exists P oc d lam p.2.1 s
  let g : ℕ → {p : St Hh J // Ok p} := fun t =>
    Nat.rec ⟨p0, hp0⟩ (fun n p => ⟨f p (ω n), ostep_pos hd1 hl0 hl1 p.2 (hf p (ω n))⟩) t
  have hstep : ∀ t, OStep P oc d lam (g t).1 (ω t) (g (t + 1)).1 := fun t => hf (g t) (ω t)
  refine ⟨fun t => (g t).1, ⟨rfl, hstep⟩, fun t => (g t).2, fun Qa hQ => ?_⟩
  funext t
  induction t with
  | zero => exact hQ.1
  | succ n ih =>
      have h1 := hQ.2 n
      rw [ih] at h1
      exact ostep_unique (g n).2.1 h1 (hstep n)

end OperatingCost

end

#print axioms OperatingCost.cost_accounts
#print axioms OperatingCost.balanceO
#print axioms OperatingCost.opath_exists_unique
