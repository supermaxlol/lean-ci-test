import InstalledVote
import OutsideClaims

/-! Stage 702 (draft): reserve, operating costs, installed votes and outside claims in ONE loop (691's open item).

689 (carried reserve), 690 (operating costs on installed units), 691 (installed units vote) and 700 (outside claims on
installed output) were separate loops. Here they run together in a single step relation `KStep`:
- votes: every unit, new or installed, votes on its project's design, as in 691 (`ivotes`);
- installed cash flow: under the voted design, net of operating cost (shutdown when not covered, 690) and of the
  outside claimants' share `ω_j` (700): `Σ_j max(netV − oc, 0) · (1 − ω_j) · H h j`;
- claims pool funded by the levy plus the carried reserve, unspent fund split between reserve (`λ`) and members
  (689);
- voted income pool and saving as before.

(i)   `kfinal_pos`: every household's resources stay positive.
(ii)  `kstep_exists`, `kstep_pos`, `kstep_unique`, `kpath_exists_unique`: exactly one path of savings, holdings and
      reserve for every sequence of states.
(iii) `balanceK`: the accounts close over time: resources after both pools plus the new reserve = income
      (net of operating costs and outside claims) plus the old reserve.
With `oc = f X` a committed fee, owners' cash flow is 699's limited-liability payoff, so 699 is included.

Not claimed: the incomes compared in the vote count installed payoff GROSS of operating cost and outside claims
(as 691). A vote on net-of-cost incomes is a different selection and is not re-proved here. Joint failure (698)
needs the storage-augmented asset set and is not wired in.
Status: PROVED ON PAPER, Lean draft not yet compiled. -/
noncomputable section
open scoped BigOperators
open scoped Classical
open Set

namespace CombinedLoop
open OverlapUniqueness OverlapHeteroExistence EndogenousCycle EffortCycle ControlCycle ClaimsCycle
  FullCycle InstalledCapital JointLoop PooledLoop Reserves InstalledVote OutsideClaims

variable {Sx J Hh : Type*} [Fintype Sx] [Fintype J] [Fintype Hh]

section defs
variable (Q : Setup Sx J Hh) (oc : Sx → J → ℝ) (ω : J → Icc (0 : ℝ) 1) (H : Hh → J → ℝ) (q : J → ℝ)
  (u : Hh → J → ℝ)

/-- Owners' installed cash flow: voted design, net of operating cost and outside claims. -/
def instK (h : Hh) (s : Sx) : ℝ := ∑ j, max (netV Q H q u s j - oc s j) 0 * cut ω H h j

def fincK (h : Hh) (s : Sx) : ℝ :=
  Q.C.z h s * W (netV Q H q u) (u h) s + (eco Q).ς h * surplus (eco Q) q u
    + Q.C.ρ h * ∑ j, paidV Q H q u s j * (∑ k, u k j) + Q.C.z h s * instK Q oc ω H q u h s

def fallowedK (h : Hh) (s : Sx) : ℝ :=
  Q.C.d h s * ((1 - Q.C.z h s) * (W (netV Q H q u) (u h) s + instK Q oc ω H q u h s))

def fundK (r : ℝ) (s : Sx) : ℝ := Q.C.τ * ∑ h, fincK Q oc ω H q u h s + r

def paidK (r : ℝ) (s : Sx) : ℝ :=
  frac (fundK Q oc ω H q u r s) (∑ k, fallowedK Q oc ω H q u k s) * ∑ k, fallowedK Q oc ω H q u k s

def rsvK (lam r : ℝ) (s : Sx) : ℝ := lam * (fundK Q oc ω H q u r s - paidK Q oc ω H q u r s)

def fsettledK (lam r : ℝ) (h : Hh) (s : Sx) : ℝ :=
  (1 - Q.C.τ) * fincK Q oc ω H q u h s
    + frac (fundK Q oc ω H q u r s) (∑ k, fallowedK Q oc ω H q u k s) * fallowedK Q oc ω H q u h s
    + (1 - lam) * (fundK Q oc ω H q u r s - paidK Q oc ω H q u r s) / Fintype.card Hh

def finalK (lam r : ℝ) (h : Hh) (s : Sx) : ℝ :=
  PoolVote.after (fsettledK Q oc ω H q u lam r h) (PoolVote.mean (fsettledK Q oc ω H q u lam r))
    (VotedCycle.rate (eco Q).π (fsettledK Q oc ω H q u lam r)) s

end defs

/-- One period of the combined loop. -/
def KStep (P : (J → ℝ) → Setup Sx J Hh) (oc : (J → ℝ) → Sx → J → ℝ) (ω : J → Icc (0 : ℝ) 1)
    (d : J → ℝ) (lam : ℝ) (p : St Hh J) (s : Sx) (p' : St Hh J) : Prop :=
  ∃ q u, Eqm (eco (P (Xc p.2.1))) p.1 q u ∧
    (∀ h, p'.1 h = (P (Xc p.2.1)).γ h *
      finalK (P (Xc p.2.1)) (oc (Xc p.2.1)) ω p.2.1 q u lam p.2.2 h s / (1 + (P (Xc p.2.1)).γ h)) ∧
    (∀ h j, p'.2.1 h j = (1 - d j) * (p.2.1 h j + u h j)) ∧
    p'.2.2 = rsvK (P (Xc p.2.1)) (oc (Xc p.2.1)) ω p.2.1 q u lam p.2.2 s

section pos
variable {Q : Setup Sx J Hh} {oc : Sx → J → ℝ} {ω : J → Icc (0 : ℝ) 1} {S : Hh → ℝ}
  {H : Hh → J → ℝ} {q : J → ℝ} {u : Hh → J → ℝ} {r lam : ℝ}

theorem instK_nonneg (hH : ∀ h j, 0 ≤ H h j) (h : Hh) (s : Sx) : 0 ≤ instK Q oc ω H q u h s :=
  Finset.sum_nonneg fun j _ => mul_nonneg (le_max_right _ _) (cut_nonneg ω hH h j)

theorem fincK_pos (e : Eqm (eco Q) S q u) (hH : ∀ h j, 0 ≤ H h j) (h : Hh) (s : Sx) :
    0 < fincK Q oc ω H q u h s := by
  have h1 := mul_pos (Q.C.hz h s) (netVW_pos (H := H) e h s)
  have h2 := mul_nonneg ((eco Q).hς h) (surplus_nonneg (eco Q) e)
  have h3 : 0 ≤ Q.C.ρ h * ∑ j, paidV Q H q u s j * (∑ k, u k j) :=
    mul_nonneg (Q.C.hρ h) (Finset.sum_nonneg fun j _ => mul_nonneg (paidV_nonneg s j)
      (Finset.sum_nonneg fun k _ => (e.kelly k).nonneg j))
  have h4 := mul_nonneg (Q.C.hz h s).le (instK_nonneg (Q := Q) (oc := oc) (ω := ω) (q := q) (u := u) hH h s)
  unfold fincK
  linarith

theorem fallowedK_nonneg (e : Eqm (eco Q) S q u) (hH : ∀ h j, 0 ≤ H h j) (h : Hh) (s : Sx) :
    0 ≤ fallowedK Q oc ω H q u h s :=
  mul_nonneg (Q.C.hd h s) (mul_nonneg (sub_nonneg.2 (Q.C.hz1 h s))
    (add_nonneg (netVW_pos e h s).le (instK_nonneg hH h s)))

theorem fundK_nonneg (e : Eqm (eco Q) S q u) (hH : ∀ h j, 0 ≤ H h j) (hr : 0 ≤ r) (s : Sx) :
    0 ≤ fundK Q oc ω H q u r s :=
  add_nonneg (mul_nonneg Q.C.hτ0 (Finset.sum_nonneg fun h _ => (fincK_pos e hH h s).le)) hr

theorem payK_le_fund (e : Eqm (eco Q) S q u) (hH : ∀ h j, 0 ≤ H h j) (hr : 0 ≤ r) (s : Sx) :
    paidK Q oc ω H q u r s ≤ fundK Q oc ω H q u r s :=
  pay_le_pool (fundK_nonneg e hH hr s)

theorem rsvK_nonneg (e : Eqm (eco Q) S q u) (hH : ∀ h j, 0 ≤ H h j) (hr : 0 ≤ r) (hl0 : 0 ≤ lam)
    (s : Sx) : 0 ≤ rsvK Q oc ω H q u lam r s :=
  mul_nonneg hl0 (sub_nonneg.2 (payK_le_fund e hH hr s))

theorem fsettledK_pos (e : Eqm (eco Q) S q u) (hH : ∀ h j, 0 ≤ H h j) (hr : 0 ≤ r) (hl1 : lam ≤ 1)
    (h : Hh) (s : Sx) : 0 < fsettledK Q oc ω H q u lam r h s := by
  have h1 := mul_pos (sub_pos.2 Q.C.hτ1) (fincK_pos (oc := oc) (ω := ω) e hH h s)
  have h2 : 0 ≤ frac (fundK Q oc ω H q u r s) (∑ k, fallowedK Q oc ω H q u k s) *
      fallowedK Q oc ω H q u h s :=
    mul_nonneg (frac_nonneg (fundK_nonneg e hH hr s)) (fallowedK_nonneg e hH h s)
  have h3 : 0 ≤ (1 - lam) * (fundK Q oc ω H q u r s - paidK Q oc ω H q u r s) /
      (Fintype.card Hh : ℝ) :=
    div_nonneg (mul_nonneg (sub_nonneg.2 hl1) (sub_nonneg.2 (payK_le_fund e hH hr s)))
      (Nat.cast_nonneg _)
  unfold fsettledK
  linarith

/-- (i) Resources stay positive. -/
theorem kfinal_pos [Nonempty Hh] (e : Eqm (eco Q) S q u) (hH : ∀ h j, 0 ≤ H h j) (hr : 0 ≤ r)
    (hl1 : lam ≤ 1) (h : Hh) (s : Sx) : 0 < finalK Q oc ω H q u lam r h s :=
  PoolVote.after_pos (fsettledK_pos e hH hr hl1 h) (PoolVote.mean_pos (fsettledK_pos e hH hr hl1))
    (VotedCycle.rate_undefeated (fun h s => ((eco Q).hπ h s).le) (fsettledK_pos e hH hr hl1)).1 s

end pos

/-- (iii) The accounts close over time. -/
theorem balanceK [Nonempty Hh] (Q : Setup Sx J Hh) (oc : Sx → J → ℝ) (ω : J → Icc (0 : ℝ) 1)
    (H : Hh → J → ℝ) (q : J → ℝ) (u : Hh → J → ℝ) (lam r : ℝ) (s : Sx) :
    ∑ h, finalK Q oc ω H q u lam r h s + rsvK Q oc ω H q u lam r s =
      ∑ h, fincK Q oc ω H q u h s + r := by
  have hN : (Fintype.card Hh : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have h1 : ∑ h, finalK Q oc ω H q u lam r h s = ∑ h, fsettledK Q oc ω H q u lam r h s :=
    after_sum (fsettledK Q oc ω H q u lam r) _ s
  rw [h1]
  unfold fsettledK
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_div_cancel₀ _ hN]
  unfold rsvK paidK fundK
  ring

/-- (ii) A next state exists. -/
theorem kstep_exists [Nonempty Hh] (P : (J → ℝ) → Setup Sx J Hh) (oc : (J → ℝ) → Sx → J → ℝ)
    (ω : J → Icc (0 : ℝ) 1) (d : J → ℝ) (lam : ℝ) {p : St Hh J} (hS : ∀ h, 0 < p.1 h) (s : Sx) :
    ∃ p', KStep P oc ω d lam p s p' := by
  set Q := P (Xc p.2.1)
  obtain ⟨q, u, e⟩ := sel_exists (eco Q).hθ (eco Q).hc (eco Q).hK hS (eco Q).hπ (eco Q).hπ1
    (eco Q).hR (eco Q).hcov (eco Q).hpay
  exact ⟨(fun h => Q.γ h * finalK Q (oc (Xc p.2.1)) ω p.2.1 q u lam p.2.2 h s / (1 + Q.γ h),
    fun h j => (1 - d j) * (p.2.1 h j + u h j), rsvK Q (oc (Xc p.2.1)) ω p.2.1 q u lam p.2.2 s),
    q, u, e, fun _ => rfl, fun _ _ => rfl, rfl⟩

/-- (ii) Admissibility is preserved. -/
theorem kstep_pos [Nonempty Hh] {P : (J → ℝ) → Setup Sx J Hh} {oc : (J → ℝ) → Sx → J → ℝ}
    {ω : J → Icc (0 : ℝ) 1} {d : J → ℝ} {lam : ℝ} (hd1 : ∀ j, d j ≤ 1) (hl0 : 0 ≤ lam) (hl1 : lam ≤ 1)
    {p p' : St Hh J} {s : Sx} (hp : Ok p) (hs : KStep P oc ω d lam p s p') : Ok p' := by
  obtain ⟨q, u, e, hn, hm, hr⟩ := hs
  obtain ⟨_, hH, hr0⟩ := hp
  refine ⟨fun h => ?_, fun h j => ?_, ?_⟩
  · rw [hn h]
    have hγ := (P (Xc p.2.1)).hγ h
    exact div_pos (mul_pos hγ (kfinal_pos e hH hr0 hl1 h s)) (by linarith)
  · rw [hm h j]
    exact mul_nonneg (by linarith [hd1 j]) (add_nonneg (hH h j) ((e.kelly h).nonneg j))
  · rw [hr]; exact rsvK_nonneg e hH hr0 hl0 s

/-- (ii) The next state is unique. -/
theorem kstep_unique {P : (J → ℝ) → Setup Sx J Hh} {oc : (J → ℝ) → Sx → J → ℝ}
    {ω : J → Icc (0 : ℝ) 1} {d : J → ℝ} {lam : ℝ} {p : St Hh J} (hS : ∀ h, 0 < p.1 h) {s : Sx}
    {p1 p2 : St Hh J} (h1 : KStep P oc ω d lam p s p1) (h2 : KStep P oc ω d lam p s p2) : p1 = p2 := by
  obtain ⟨q, u, e, hn, hm, hr⟩ := h1
  obtain ⟨q', u', e', hn', hm', hr'⟩ := h2
  set Q := P (Xc p.2.1) with hQ
  set c := oc (Xc p.2.1) with hc
  set H := p.2.1 with hHdef
  have hu : u = u' := funext fun h =>
    Q.hinj _ _ ((sel_unique (eco Q).hθ hS (eco Q).hπ (eco Q).hπ1 e e').1 h)
  subst hu
  have hsur := VotedCycle.surplus_unique (eco Q) hS e e'
  have hinc : incV Q H q u = incV Q H q' u := by
    funext h t; unfold incV VotedCycle.inc; rw [hsur]
  have halt : altV Q H q u = altV Q H q' u := by
    funext j h t; unfold altV alt; rw [hsur]
  have hv : ivotes Q H q u = ivotes Q H q' u := by
    funext j; unfold ivotes; rw [hinc, halt]
  have hnet : netV Q H q u = netV Q H q' u := by unfold netV; rw [hv]
  have hpd : paidV Q H q u = paidV Q H q' u := by unfold paidV; rw [hv]
  have hins : instK Q c ω H q u = instK Q c ω H q' u := by
    funext h t; unfold instK; rw [hnet]
  have hf : fincK Q c ω H q u = fincK Q c ω H q' u := by
    funext h t; unfold fincK; rw [hnet, hpd, hins, hsur]
  have ha : fallowedK Q c ω H q u = fallowedK Q c ω H q' u := by
    funext h t; unfold fallowedK; rw [hnet, hins]
  have hF : fundK Q c ω H q u p.2.2 = fundK Q c ω H q' u p.2.2 := by
    funext t; unfold fundK; rw [hf]
  have hP : paidK Q c ω H q u p.2.2 = paidK Q c ω H q' u p.2.2 := by
    funext t; unfold paidK; rw [hF, ha]
  have hs3 : fsettledK Q c ω H q u lam p.2.2 = fsettledK Q c ω H q' u lam p.2.2 := by
    funext h t; unfold fsettledK; rw [hf, ha, hF, hP]
  have hfin : finalK Q c ω H q u lam p.2.2 = finalK Q c ω H q' u lam p.2.2 := by
    funext h t; unfold finalK; rw [hs3]
  have hrs : rsvK Q c ω H q u lam p.2.2 s = rsvK Q c ω H q' u lam p.2.2 s := by
    unfold rsvK; rw [hF, hP]
  refine Prod.ext (funext fun h => ?_) (Prod.ext (funext fun h => funext fun j => ?_) ?_)
  · rw [hn h, hn' h, hfin]
  · rw [hm h j, hm' h j]
  · rw [hr, hr', hrs]

/-- (ii) Exactly one path for every sequence of states. -/
theorem kpath_exists_unique [Nonempty Hh] {P : (J → ℝ) → Setup Sx J Hh}
    {oc : (J → ℝ) → Sx → J → ℝ} {ω : J → Icc (0 : ℝ) 1} {d : J → ℝ} {lam : ℝ}
    (hd1 : ∀ j, d j ≤ 1) (hl0 : 0 ≤ lam) (hl1 : lam ≤ 1) {p0 : St Hh J} (hp0 : Ok p0)
    (σ : ℕ → Sx) :
    ∃ Pa : ℕ → St Hh J, (Pa 0 = p0 ∧ ∀ t, KStep P oc ω d lam (Pa t) (σ t) (Pa (t + 1))) ∧
      (∀ t, Ok (Pa t)) ∧
      ∀ Qa : ℕ → St Hh J, (Qa 0 = p0 ∧ ∀ t, KStep P oc ω d lam (Qa t) (σ t) (Qa (t + 1))) →
        Qa = Pa := by
  choose f hf using fun (p : {p : St Hh J // Ok p}) (s : Sx) => kstep_exists P oc ω d lam p.2.1 s
  let g : ℕ → {p : St Hh J // Ok p} := fun t =>
    Nat.rec ⟨p0, hp0⟩ (fun n p => ⟨f p (σ n), kstep_pos hd1 hl0 hl1 p.2 (hf p (σ n))⟩) t
  have hstep : ∀ t, KStep P oc ω d lam (g t).1 (σ t) (g (t + 1)).1 := fun t => hf (g t) (σ t)
  refine ⟨fun t => (g t).1, ⟨rfl, hstep⟩, fun t => (g t).2, fun Qa hQ => ?_⟩
  funext t
  induction t with
  | zero => exact hQ.1
  | succ n ih =>
      have h1 := hQ.2 n
      rw [ih] at h1
      exact kstep_unique (g n).2.1 h1 (hstep n)

end CombinedLoop

end

#print axioms CombinedLoop.balanceK
#print axioms CombinedLoop.kpath_exists_unique
