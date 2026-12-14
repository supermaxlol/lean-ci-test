import CombinedLoop

/-! Stage 705 (draft): votes on net-of-cost incomes (702's open item).

In 691/702 the incomes compared in each project's control vote count installed payoff GROSS of operating cost and of
outside claims. Owners actually receive `max(payoff − oc, 0) · (1 − ω_j) · H h j` (690/700). Here the vote compares
those NET incomes:
- `ncash R h s = Σ_j max(R s j − oc s j, 0) · cut ω H h j`: owners' installed cash flow at payoffs `R`;
- `incN`: status-quo income + `z · ncash R`;
- `altN j`: income if project `j` alone switches design (its new units AND its installed units), net cash flow
  recomputed with `j`'s alternative payoff;
- `nvotes j = sel π incN (altN j) (H · j + u · j)`: every unit votes, on net incomes;
- all pools, the reserve and saving as in 702, under the net vote.

(i)   `nvotes_undefeated`: each net vote ends at an undefeated design (net incomes are positive, so 497's
      single-peaked existence applies).
(ii)  `nfinal_pos`, `nstep_exists`, `nstep_pos`, `nstep_unique`, `npath_exists_unique`: exactly one path of savings,
      holdings and reserve for every sequence of states.
(iii) `balanceN`: the accounts close over time, as in 702.

Not claimed: the net vote composed with the menu, failure and shock features of 703 in one Lean statement (703's
step is built on 702's `KStep`; replacing it by `NStep` is the same wrapping, done on paper).
Status: PROVED ON PAPER, Lean draft not yet compiled. -/
noncomputable section
open scoped BigOperators
open scoped Classical
open Set

namespace NetVote
open OverlapUniqueness OverlapHeteroExistence EndogenousCycle EffortCycle ControlCycle ClaimsCycle
  FullCycle InstalledCapital JointLoop PooledLoop Reserves InstalledVote OutsideClaims

variable {Sx J Hh : Type*} [Fintype Sx] [Fintype J] [Fintype Hh]

section votes
variable (Q : Setup Sx J Hh) (oc : Sx → J → ℝ) (ω : J → Icc (0 : ℝ) 1) (H : Hh → J → ℝ) (q : J → ℝ)
  (u : Hh → J → ℝ)

/-- Owners' installed cash flow at payoffs `R`, net of operating cost and outside claims. -/
def ncash (R : Sx → J → ℝ) (h : Hh) (s : Sx) : ℝ := ∑ j, max (R s j - oc s j) 0 * cut ω H h j

/-- Status-quo income, installed cash flow net. -/
def incN (h : Hh) (s : Sx) : ℝ :=
  VotedCycle.inc (eco Q) Q.C.z q u h s + Q.C.z h s * ncash oc ω H (eco Q).R h s

/-- Income if project `j` alone switches design, installed cash flow net. -/
def altN (j : J) (h : Hh) (s : Sx) : ℝ :=
  alt (eco Q) (altNet Q) Q.C.z q u j h s +
    Q.C.z h s * ncash oc ω H (fun t k => if k = j then altNet Q t k else (eco Q).R t k) h s

/-- Design weights voted by all units on net incomes. -/
def nvotes (j : J) : ℝ :=
  sel (eco Q).π (incN Q oc ω H q u) (altN Q oc ω H q u j) (fun h => H h j + u h j)

def netN : Sx → J → ℝ := tilt (eco Q).R (altNet Q) (nvotes Q oc ω H q u)

def paidN : Sx → J → ℝ :=
  tilt (paid Q.C (owners Q.κ Q.m Q.E.R)) (paid Q.C (owners Q.κ Q.m Q.B)) (nvotes Q oc ω H q u)

end votes

section npos
variable {Q : Setup Sx J Hh} {oc : Sx → J → ℝ} {ω : J → Icc (0 : ℝ) 1} {S : Hh → ℝ}
  {H : Hh → J → ℝ} {q : J → ℝ} {u : Hh → J → ℝ}

theorem nvotes_mem (j : J) : nvotes Q oc ω H q u j ∈ Icc (0 : ℝ) 1 := sel_mem _ _ _ _

theorem netN_nonneg (s : Sx) (j : J) : 0 ≤ netN Q oc ω H q u s j :=
  tilt_nonneg (eco Q).hR (altNet_nonneg Q) nvotes_mem s j

theorem paidN_nonneg (s : Sx) (j : J) : 0 ≤ paidN Q oc ω H q u s j :=
  tilt_nonneg (fun s j => (net_split Q.C (owners_nonneg Q.hκ Q.hm Q.E.hR) s j).2.2.1)
    (fun s j => (net_split Q.C (owners_nonneg Q.hκ Q.hm Q.hB) s j).2.2.1) nvotes_mem s j

theorem netNW_pos (e : Eqm (eco Q) S q u) (h : Hh) (s : Sx) : 0 < W (netN Q oc ω H q u) (u h) s :=
  tilt_wealth_pos (eco Q).hR (altNet_nonneg Q) (altNet_pos Q) nvotes_mem
    (e.kelly h).nonneg ((e.kelly h).wpos s)

omit [Fintype Sx] [Fintype Hh] in
theorem ncash_nonneg (hH : ∀ h j, 0 ≤ H h j) (R : Sx → J → ℝ) (h : Hh) (s : Sx) :
    0 ≤ ncash oc ω H R h s :=
  Finset.sum_nonneg fun j _ => mul_nonneg (le_max_right _ _) (cut_nonneg ω hH h j)

/-- (i) Each net vote ends at an undefeated design. -/
theorem nvotes_undefeated [Nonempty Hh] (e : Eqm (eco Q) S q u) (hH : ∀ h j, 0 ≤ H h j) (j : J) :
    WUndef (eco Q).π (incN Q oc ω H q u) (altN Q oc ω H q u j) (fun h => H h j + u h j)
      (nvotes Q oc ω H q u j) := by
  unfold nvotes
  refine sel_spec (wundef_exists (fun h s => ((eco Q).hπ h s).le) (fun h s => ?_) (fun h s => ?_)
    (fun h => add_nonneg (hH h j) ((e.kelly h).nonneg j)))
  · exact add_pos_of_pos_of_nonneg (VotedCycle.inc_pos (eco Q) Q.C.hz e h s)
      (mul_nonneg (Q.C.hz h s).le (ncash_nonneg hH _ h s))
  · exact add_pos_of_pos_of_nonneg (alt_pos (eco Q) (altNet_nonneg Q) (altNet_pos Q) Q.C.hz e j h s)
      (mul_nonneg (Q.C.hz h s).le (ncash_nonneg hH _ h s))

end npos


section defs
variable (Q : Setup Sx J Hh) (oc : Sx → J → ℝ) (ω : J → Icc (0 : ℝ) 1) (H : Hh → J → ℝ) (q : J → ℝ)
  (u : Hh → J → ℝ)

/-- Owners' installed cash flow: voted design, net of operating cost and outside claims. -/
def instN (h : Hh) (s : Sx) : ℝ := ∑ j, max (netN Q oc ω H q u s j - oc s j) 0 * cut ω H h j

def fincN (h : Hh) (s : Sx) : ℝ :=
  Q.C.z h s * W (netN Q oc ω H q u) (u h) s + (eco Q).ς h * surplus (eco Q) q u
    + Q.C.ρ h * ∑ j, paidN Q oc ω H q u s j * (∑ k, u k j) + Q.C.z h s * instN Q oc ω H q u h s

def fallowedN (h : Hh) (s : Sx) : ℝ :=
  Q.C.d h s * ((1 - Q.C.z h s) * (W (netN Q oc ω H q u) (u h) s + instN Q oc ω H q u h s))

def fundN (r : ℝ) (s : Sx) : ℝ := Q.C.τ * ∑ h, fincN Q oc ω H q u h s + r

def payN (r : ℝ) (s : Sx) : ℝ :=
  frac (fundN Q oc ω H q u r s) (∑ k, fallowedN Q oc ω H q u k s) * ∑ k, fallowedN Q oc ω H q u k s

def rsvN (lam r : ℝ) (s : Sx) : ℝ := lam * (fundN Q oc ω H q u r s - payN Q oc ω H q u r s)

def fsettledN (lam r : ℝ) (h : Hh) (s : Sx) : ℝ :=
  (1 - Q.C.τ) * fincN Q oc ω H q u h s
    + frac (fundN Q oc ω H q u r s) (∑ k, fallowedN Q oc ω H q u k s) * fallowedN Q oc ω H q u h s
    + (1 - lam) * (fundN Q oc ω H q u r s - payN Q oc ω H q u r s) / Fintype.card Hh

def finalN (lam r : ℝ) (h : Hh) (s : Sx) : ℝ :=
  PoolVote.after (fsettledN Q oc ω H q u lam r h) (PoolVote.mean (fsettledN Q oc ω H q u lam r))
    (VotedCycle.rate (eco Q).π (fsettledN Q oc ω H q u lam r)) s

end defs

/-- One period of the combined loop. -/
def NStep (P : (J → ℝ) → Setup Sx J Hh) (oc : (J → ℝ) → Sx → J → ℝ) (ω : J → Icc (0 : ℝ) 1)
    (d : J → ℝ) (lam : ℝ) (p : St Hh J) (s : Sx) (p' : St Hh J) : Prop :=
  ∃ q u, Eqm (eco (P (Xc p.2.1))) p.1 q u ∧
    (∀ h, p'.1 h = (P (Xc p.2.1)).γ h *
      finalN (P (Xc p.2.1)) (oc (Xc p.2.1)) ω p.2.1 q u lam p.2.2 h s / (1 + (P (Xc p.2.1)).γ h)) ∧
    (∀ h j, p'.2.1 h j = (1 - d j) * (p.2.1 h j + u h j)) ∧
    p'.2.2 = rsvN (P (Xc p.2.1)) (oc (Xc p.2.1)) ω p.2.1 q u lam p.2.2 s

section pos
variable {Q : Setup Sx J Hh} {oc : Sx → J → ℝ} {ω : J → Icc (0 : ℝ) 1} {S : Hh → ℝ}
  {H : Hh → J → ℝ} {q : J → ℝ} {u : Hh → J → ℝ} {r lam : ℝ}

theorem instN_nonneg (hH : ∀ h j, 0 ≤ H h j) (h : Hh) (s : Sx) : 0 ≤ instN Q oc ω H q u h s :=
  Finset.sum_nonneg fun j _ => mul_nonneg (le_max_right _ _) (cut_nonneg ω hH h j)

theorem fincN_pos (e : Eqm (eco Q) S q u) (hH : ∀ h j, 0 ≤ H h j) (h : Hh) (s : Sx) :
    0 < fincN Q oc ω H q u h s := by
  have h1 := mul_pos (Q.C.hz h s) (netNW_pos (oc := oc) (ω := ω) (H := H) e h s)
  have h2 := mul_nonneg ((eco Q).hς h) (surplus_nonneg (eco Q) e)
  have h3 : 0 ≤ Q.C.ρ h * ∑ j, paidN Q oc ω H q u s j * (∑ k, u k j) :=
    mul_nonneg (Q.C.hρ h) (Finset.sum_nonneg fun j _ => mul_nonneg (paidN_nonneg s j)
      (Finset.sum_nonneg fun k _ => (e.kelly k).nonneg j))
  have h4 := mul_nonneg (Q.C.hz h s).le (instN_nonneg (Q := Q) (oc := oc) (ω := ω) (q := q) (u := u) hH h s)
  unfold fincN
  linarith

theorem fallowedN_nonneg (e : Eqm (eco Q) S q u) (hH : ∀ h j, 0 ≤ H h j) (h : Hh) (s : Sx) :
    0 ≤ fallowedN Q oc ω H q u h s :=
  mul_nonneg (Q.C.hd h s) (mul_nonneg (sub_nonneg.2 (Q.C.hz1 h s))
    (add_nonneg (netNW_pos e h s).le (instN_nonneg hH h s)))

theorem fundN_nonneg (e : Eqm (eco Q) S q u) (hH : ∀ h j, 0 ≤ H h j) (hr : 0 ≤ r) (s : Sx) :
    0 ≤ fundN Q oc ω H q u r s :=
  add_nonneg (mul_nonneg Q.C.hτ0 (Finset.sum_nonneg fun h _ => (fincN_pos e hH h s).le)) hr

theorem payN_le_fund (e : Eqm (eco Q) S q u) (hH : ∀ h j, 0 ≤ H h j) (hr : 0 ≤ r) (s : Sx) :
    payN Q oc ω H q u r s ≤ fundN Q oc ω H q u r s :=
  pay_le_pool (fundN_nonneg e hH hr s)

theorem rsvN_nonneg (e : Eqm (eco Q) S q u) (hH : ∀ h j, 0 ≤ H h j) (hr : 0 ≤ r) (hl0 : 0 ≤ lam)
    (s : Sx) : 0 ≤ rsvN Q oc ω H q u lam r s :=
  mul_nonneg hl0 (sub_nonneg.2 (payN_le_fund e hH hr s))

theorem fsettledN_pos (e : Eqm (eco Q) S q u) (hH : ∀ h j, 0 ≤ H h j) (hr : 0 ≤ r) (hl1 : lam ≤ 1)
    (h : Hh) (s : Sx) : 0 < fsettledN Q oc ω H q u lam r h s := by
  have h1 := mul_pos (sub_pos.2 Q.C.hτ1) (fincN_pos (oc := oc) (ω := ω) e hH h s)
  have h2 : 0 ≤ frac (fundN Q oc ω H q u r s) (∑ k, fallowedN Q oc ω H q u k s) *
      fallowedN Q oc ω H q u h s :=
    mul_nonneg (frac_nonneg (fundN_nonneg e hH hr s)) (fallowedN_nonneg e hH h s)
  have h3 : 0 ≤ (1 - lam) * (fundN Q oc ω H q u r s - payN Q oc ω H q u r s) /
      (Fintype.card Hh : ℝ) :=
    div_nonneg (mul_nonneg (sub_nonneg.2 hl1) (sub_nonneg.2 (payN_le_fund e hH hr s)))
      (Nat.cast_nonneg _)
  unfold fsettledN
  linarith

/-- (i) Resources stay positive. -/
theorem nfinal_pos [Nonempty Hh] (e : Eqm (eco Q) S q u) (hH : ∀ h j, 0 ≤ H h j) (hr : 0 ≤ r)
    (hl1 : lam ≤ 1) (h : Hh) (s : Sx) : 0 < finalN Q oc ω H q u lam r h s :=
  PoolVote.after_pos (fsettledN_pos e hH hr hl1 h) (PoolVote.mean_pos (fsettledN_pos e hH hr hl1))
    (VotedCycle.rate_undefeated (fun h s => ((eco Q).hπ h s).le) (fsettledN_pos e hH hr hl1)).1 s

end pos

/-- (iii) The accounts close over time. -/
theorem balanceN [Nonempty Hh] (Q : Setup Sx J Hh) (oc : Sx → J → ℝ) (ω : J → Icc (0 : ℝ) 1)
    (H : Hh → J → ℝ) (q : J → ℝ) (u : Hh → J → ℝ) (lam r : ℝ) (s : Sx) :
    ∑ h, finalN Q oc ω H q u lam r h s + rsvN Q oc ω H q u lam r s =
      ∑ h, fincN Q oc ω H q u h s + r := by
  have hN : (Fintype.card Hh : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have h1 : ∑ h, finalN Q oc ω H q u lam r h s = ∑ h, fsettledN Q oc ω H q u lam r h s :=
    after_sum (fsettledN Q oc ω H q u lam r) _ s
  rw [h1]
  unfold fsettledN
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_div_cancel₀ _ hN]
  unfold rsvN payN fundN
  ring

/-- (ii) A next state exists. -/
theorem nstep_exists [Nonempty Hh] (P : (J → ℝ) → Setup Sx J Hh) (oc : (J → ℝ) → Sx → J → ℝ)
    (ω : J → Icc (0 : ℝ) 1) (d : J → ℝ) (lam : ℝ) {p : St Hh J} (hS : ∀ h, 0 < p.1 h) (s : Sx) :
    ∃ p', NStep P oc ω d lam p s p' := by
  set Q := P (Xc p.2.1)
  obtain ⟨q, u, e⟩ := sel_exists (eco Q).hθ (eco Q).hc (eco Q).hK hS (eco Q).hπ (eco Q).hπ1
    (eco Q).hR (eco Q).hcov (eco Q).hpay
  exact ⟨(fun h => Q.γ h * finalN Q (oc (Xc p.2.1)) ω p.2.1 q u lam p.2.2 h s / (1 + Q.γ h),
    fun h j => (1 - d j) * (p.2.1 h j + u h j), rsvN Q (oc (Xc p.2.1)) ω p.2.1 q u lam p.2.2 s),
    q, u, e, fun _ => rfl, fun _ _ => rfl, rfl⟩

/-- (ii) Admissibility is preserved. -/
theorem nstep_pos [Nonempty Hh] {P : (J → ℝ) → Setup Sx J Hh} {oc : (J → ℝ) → Sx → J → ℝ}
    {ω : J → Icc (0 : ℝ) 1} {d : J → ℝ} {lam : ℝ} (hd1 : ∀ j, d j ≤ 1) (hl0 : 0 ≤ lam) (hl1 : lam ≤ 1)
    {p p' : St Hh J} {s : Sx} (hp : Ok p) (hs : NStep P oc ω d lam p s p') : Ok p' := by
  obtain ⟨q, u, e, hn, hm, hr⟩ := hs
  obtain ⟨_, hH, hr0⟩ := hp
  refine ⟨fun h => ?_, fun h j => ?_, ?_⟩
  · rw [hn h]
    have hγ := (P (Xc p.2.1)).hγ h
    exact div_pos (mul_pos hγ (nfinal_pos e hH hr0 hl1 h s)) (by linarith)
  · rw [hm h j]
    exact mul_nonneg (by linarith [hd1 j]) (add_nonneg (hH h j) ((e.kelly h).nonneg j))
  · rw [hr]; exact rsvN_nonneg e hH hr0 hl0 s

/-- (ii) The next state is unique. -/
theorem nstep_unique {P : (J → ℝ) → Setup Sx J Hh} {oc : (J → ℝ) → Sx → J → ℝ}
    {ω : J → Icc (0 : ℝ) 1} {d : J → ℝ} {lam : ℝ} {p : St Hh J} (hS : ∀ h, 0 < p.1 h) {s : Sx}
    {p1 p2 : St Hh J} (h1 : NStep P oc ω d lam p s p1) (h2 : NStep P oc ω d lam p s p2) : p1 = p2 := by
  obtain ⟨q, u, e, hn, hm, hr⟩ := h1
  obtain ⟨q', u', e', hn', hm', hr'⟩ := h2
  set Q := P (Xc p.2.1) with hQ
  set c := oc (Xc p.2.1) with hc
  set H := p.2.1 with hHdef
  have hu : u = u' := funext fun h =>
    Q.hinj _ _ ((sel_unique (eco Q).hθ hS (eco Q).hπ (eco Q).hπ1 e e').1 h)
  subst hu
  have hsur := VotedCycle.surplus_unique (eco Q) hS e e'
  have hinc : incN Q c ω H q u = incN Q c ω H q' u := by
    funext h t; unfold incN VotedCycle.inc; rw [hsur]
  have halt : altN Q c ω H q u = altN Q c ω H q' u := by
    funext j h t; unfold altN alt; rw [hsur]
  have hv : nvotes Q c ω H q u = nvotes Q c ω H q' u := by
    funext j; unfold nvotes; rw [hinc, halt]
  have hnet : netN Q c ω H q u = netN Q c ω H q' u := by unfold netN; rw [hv]
  have hpd : paidN Q c ω H q u = paidN Q c ω H q' u := by unfold paidN; rw [hv]
  have hins : instN Q c ω H q u = instN Q c ω H q' u := by
    funext h t; unfold instN; rw [hnet]
  have hf : fincN Q c ω H q u = fincN Q c ω H q' u := by
    funext h t; unfold fincN; rw [hnet, hpd, hins, hsur]
  have ha : fallowedN Q c ω H q u = fallowedN Q c ω H q' u := by
    funext h t; unfold fallowedN; rw [hnet, hins]
  have hF : fundN Q c ω H q u p.2.2 = fundN Q c ω H q' u p.2.2 := by
    funext t; unfold fundN; rw [hf]
  have hP : payN Q c ω H q u p.2.2 = payN Q c ω H q' u p.2.2 := by
    funext t; unfold payN; rw [hF, ha]
  have hs3 : fsettledN Q c ω H q u lam p.2.2 = fsettledN Q c ω H q' u lam p.2.2 := by
    funext h t; unfold fsettledN; rw [hf, ha, hF, hP]
  have hfin : finalN Q c ω H q u lam p.2.2 = finalN Q c ω H q' u lam p.2.2 := by
    funext h t; unfold finalN; rw [hs3]
  have hrs : rsvN Q c ω H q u lam p.2.2 s = rsvN Q c ω H q' u lam p.2.2 s := by
    unfold rsvN; rw [hF, hP]
  refine Prod.ext (funext fun h => ?_) (Prod.ext (funext fun h => funext fun j => ?_) ?_)
  · rw [hn h, hn' h, hfin]
  · rw [hm h j, hm' h j]
  · rw [hr, hr', hrs]

/-- (ii) Exactly one path for every sequence of states. -/
theorem npath_exists_unique [Nonempty Hh] {P : (J → ℝ) → Setup Sx J Hh}
    {oc : (J → ℝ) → Sx → J → ℝ} {ω : J → Icc (0 : ℝ) 1} {d : J → ℝ} {lam : ℝ}
    (hd1 : ∀ j, d j ≤ 1) (hl0 : 0 ≤ lam) (hl1 : lam ≤ 1) {p0 : St Hh J} (hp0 : Ok p0)
    (σ : ℕ → Sx) :
    ∃ Pa : ℕ → St Hh J, (Pa 0 = p0 ∧ ∀ t, NStep P oc ω d lam (Pa t) (σ t) (Pa (t + 1))) ∧
      (∀ t, Ok (Pa t)) ∧
      ∀ Qa : ℕ → St Hh J, (Qa 0 = p0 ∧ ∀ t, NStep P oc ω d lam (Qa t) (σ t) (Qa (t + 1))) →
        Qa = Pa := by
  choose f hf using fun (p : {p : St Hh J // Ok p}) (s : Sx) => nstep_exists P oc ω d lam p.2.1 s
  let g : ℕ → {p : St Hh J // Ok p} := fun t =>
    Nat.rec ⟨p0, hp0⟩ (fun n p => ⟨f p (σ n), nstep_pos hd1 hl0 hl1 p.2 (hf p (σ n))⟩) t
  have hstep : ∀ t, NStep P oc ω d lam (g t).1 (σ t) (g (t + 1)).1 := fun t => hf (g t) (σ t)
  refine ⟨fun t => (g t).1, ⟨rfl, hstep⟩, fun t => (g t).2, fun Qa hQ => ?_⟩
  funext t
  induction t with
  | zero => exact hQ.1
  | succ n ih =>
      have h1 := hQ.2 n
      rw [ih] at h1
      exact nstep_unique (g n).2.1 h1 (hstep n)

end NetVote

end

#print axioms NetVote.nvotes_undefeated
#print axioms NetVote.balanceN
#print axioms NetVote.npath_exists_unique
