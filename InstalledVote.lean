import Reserves

/-! Stage 691 (draft): installed units carry control rights.

In stages 678–690 the control vote on project `j`'s design (497/500) is cast by NEW unit holders only, with weight
`u h j`; a household holding installed units of `j` has no say, although the vote changes its installed payoff
`netT s j · H h j`. Here every unit votes, new or installed: household `h`'s weight on project `j` is its total
holding `H h j + u h j`, and the incomes it compares include its installed payoff under each design.

- `incV`: status-quo income, installed payoff included: `inc + z · W R (H h)`.
- `altV j`: income if project `j` alone switches design, installed units of `j` switching too.
- `ivotes j = sel π incV (altV j) (H · j + u · j)`: the undefeated design weight, now with installed votes.
- Payoffs, claims, pools and saving as in 680, under the new votes.

(i)   `ivotes_mem`: the voted weight is a design mix in `[0,1]`.
(ii)  `installed_votes`: a household with installed units of `j` has positive weight in `j`'s vote even when it buys
      no new units; `ivotes_zero`: with no installed units the vote is 680's.
(iii) `vstep_exists`, `vstep_pos`, `vstep_unique`, `vpath_exists_unique`: exactly one path of savings and holdings for
      every sequence of states.
(iv)  `balanceV`: the pools only redistribute (income after both pools sums to income before).

Not claimed: a resale market for installed units (holdings move only by purchase and depreciation); outside
claimants on installed output; composition with 689's reserve and 690's operating cost in one Lean statement (the
proofs are the same chain of rewrites; done on paper).
Status: PROVED ON PAPER, Lean draft not yet compiled. -/
noncomputable section
open scoped BigOperators
open scoped Classical
open Set

namespace InstalledVote
open OverlapUniqueness OverlapHeteroExistence EndogenousCycle EffortCycle ControlCycle ClaimsCycle
  FullCycle InstalledCapital JointLoop PooledLoop

variable {Sx J Hh : Type*} [Fintype Sx] [Fintype J] [Fintype Hh]

section defs
variable (Q : Setup Sx J Hh) (H : Hh → J → ℝ) (q : J → ℝ) (u : Hh → J → ℝ)

/-- Status-quo income, installed payoff included. -/
def incV (h : Hh) (s : Sx) : ℝ :=
  VotedCycle.inc (eco Q) Q.C.z q u h s + Q.C.z h s * W (eco Q).R (H h) s

/-- Income if project `j` alone switches design, installed units included. -/
def altV (j : J) (h : Hh) (s : Sx) : ℝ :=
  alt (eco Q) (altNet Q) Q.C.z q u j h s +
    Q.C.z h s * (W (eco Q).R (H h) s + H h j * (altNet Q s j - (eco Q).R s j))

/-- Design weights voted by all unit holders, installed units included. -/
def ivotes (j : J) : ℝ := sel (eco Q).π (incV Q H q u) (altV Q H q u j) (fun h => H h j + u h j)

/-- Payoffs per unit under the new votes. -/
def netV : Sx → J → ℝ := tilt (eco Q).R (altNet Q) (ivotes Q H q u)

/-- Payments to claimants per unit under the new votes. -/
def paidV : Sx → J → ℝ :=
  tilt (paid Q.C (owners Q.κ Q.m Q.E.R)) (paid Q.C (owners Q.κ Q.m Q.B)) (ivotes Q H q u)

/-- Installed output under the new votes. -/
def instV (h : Hh) (s : Sx) : ℝ := ∑ j, netV Q H q u s j * H h j

/-- Income before the pools. -/
def fincV (h : Hh) (s : Sx) : ℝ :=
  Q.C.z h s * W (netV Q H q u) (u h) s + (eco Q).ς h * surplus (eco Q) q u
    + Q.C.ρ h * ∑ j, paidV Q H q u s j * (∑ k, u k j) + Q.C.z h s * instV Q H q u h s

/-- Allowed claims. -/
def fallowedV (h : Hh) (s : Sx) : ℝ :=
  Q.C.d h s * ((1 - Q.C.z h s) * (W (netV Q H q u) (u h) s + instV Q H q u h s))

def ffundV (s : Sx) : ℝ := Q.C.τ * ∑ h, fincV Q H q u h s

def fsettledV (h : Hh) (s : Sx) : ℝ :=
  (1 - Q.C.τ) * fincV Q H q u h s
    + frac (ffundV Q H q u s) (∑ k, fallowedV Q H q u k s) * fallowedV Q H q u h s
    + (ffundV Q H q u s - frac (ffundV Q H q u s) (∑ k, fallowedV Q H q u k s)
        * ∑ k, fallowedV Q H q u k s) / Fintype.card Hh

def finalV (h : Hh) (s : Sx) : ℝ :=
  PoolVote.after (fsettledV Q H q u h) (PoolVote.mean (fsettledV Q H q u))
    (VotedCycle.rate (eco Q).π (fsettledV Q H q u)) s

end defs

/-- One period with installed votes. -/
def VStep (P : (J → ℝ) → Setup Sx J Hh) (d : J → ℝ) (p : (Hh → ℝ) × (Hh → J → ℝ)) (s : Sx)
    (p' : (Hh → ℝ) × (Hh → J → ℝ)) : Prop :=
  ∃ q u, Eqm (eco (P (Xc p.2))) p.1 q u ∧
    (∀ h, p'.1 h = (P (Xc p.2)).γ h * finalV (P (Xc p.2)) p.2 q u h s / (1 + (P (Xc p.2)).γ h)) ∧
    ∀ h j, p'.2 h j = (1 - d j) * (p.2 h j + u h j)

/-- (i) The voted weight is a design mix. -/
theorem ivotes_mem (Q : Setup Sx J Hh) (H : Hh → J → ℝ) (q : J → ℝ) (u : Hh → J → ℝ) (j : J) :
    ivotes Q H q u j ∈ Icc (0 : ℝ) 1 :=
  sel_mem _ _ _ _

omit [Fintype J] [Fintype Hh] in
/-- (ii) Installed holders vote even when they buy no new units. -/
theorem installed_votes {H : Hh → J → ℝ} {u : Hh → J → ℝ} {h : Hh} {j : J} (hH : 0 < H h j)
    (hu : 0 ≤ u h j) : 0 < H h j + u h j := by linarith

/-- (ii) With no installed units the vote is 680's. -/
theorem ivotes_zero (Q : Setup Sx J Hh) (q : J → ℝ) (u : Hh → J → ℝ) :
    ivotes Q 0 q u = votes Q q u := by
  funext j
  unfold ivotes votes ControlCycle.control incV altV
  simp [W]

section pos
variable {Q : Setup Sx J Hh} {S : Hh → ℝ} {H : Hh → J → ℝ} {q : J → ℝ} {u : Hh → J → ℝ}

theorem netV_nonneg (s : Sx) (j : J) : 0 ≤ netV Q H q u s j :=
  tilt_nonneg (eco Q).hR (altNet_nonneg Q) (ivotes_mem Q H q u) s j

theorem paidV_nonneg (s : Sx) (j : J) : 0 ≤ paidV Q H q u s j :=
  tilt_nonneg (fun s j => (net_split Q.C (owners_nonneg Q.hκ Q.hm Q.E.hR) s j).2.2.1)
    (fun s j => (net_split Q.C (owners_nonneg Q.hκ Q.hm Q.hB) s j).2.2.1) (ivotes_mem Q H q u) s j

theorem instV_nonneg (hH : ∀ h j, 0 ≤ H h j) (h : Hh) (s : Sx) : 0 ≤ instV Q H q u h s :=
  Finset.sum_nonneg fun j _ => mul_nonneg (netV_nonneg s j) (hH h j)

theorem netVW_pos (e : Eqm (eco Q) S q u) (h : Hh) (s : Sx) : 0 < W (netV Q H q u) (u h) s :=
  tilt_wealth_pos (eco Q).hR (altNet_nonneg Q) (altNet_pos Q) (ivotes_mem Q H q u)
    (e.kelly h).nonneg ((e.kelly h).wpos s)

theorem fincV_pos (e : Eqm (eco Q) S q u) (hH : ∀ h j, 0 ≤ H h j) (h : Hh) (s : Sx) :
    0 < fincV Q H q u h s := by
  have h1 := mul_pos (Q.C.hz h s) (netVW_pos (H := H) e h s)
  have h2 := mul_nonneg ((eco Q).hς h) (surplus_nonneg (eco Q) e)
  have h3 : 0 ≤ Q.C.ρ h * ∑ j, paidV Q H q u s j * (∑ k, u k j) :=
    mul_nonneg (Q.C.hρ h) (Finset.sum_nonneg fun j _ => mul_nonneg (paidV_nonneg s j)
      (Finset.sum_nonneg fun k _ => (e.kelly k).nonneg j))
  have h4 := mul_nonneg (Q.C.hz h s).le (instV_nonneg (Q := Q) (q := q) (u := u) hH h s)
  unfold fincV
  linarith

theorem fallowedV_nonneg (e : Eqm (eco Q) S q u) (hH : ∀ h j, 0 ≤ H h j) (h : Hh) (s : Sx) :
    0 ≤ fallowedV Q H q u h s :=
  mul_nonneg (Q.C.hd h s) (mul_nonneg (sub_nonneg.2 (Q.C.hz1 h s))
    (add_nonneg (netVW_pos e h s).le (instV_nonneg hH h s)))

theorem ffundV_nonneg (e : Eqm (eco Q) S q u) (hH : ∀ h j, 0 ≤ H h j) (s : Sx) :
    0 ≤ ffundV Q H q u s :=
  mul_nonneg Q.C.hτ0 (Finset.sum_nonneg fun h _ => (fincV_pos e hH h s).le)

theorem fsettledV_pos (e : Eqm (eco Q) S q u) (hH : ∀ h j, 0 ≤ H h j) (h : Hh) (s : Sx) :
    0 < fsettledV Q H q u h s := by
  have h1 := mul_pos (sub_pos.2 Q.C.hτ1) (fincV_pos e hH h s)
  have h2 : 0 ≤ frac (ffundV Q H q u s) (∑ k, fallowedV Q H q u k s) * fallowedV Q H q u h s :=
    mul_nonneg (frac_nonneg (ffundV_nonneg e hH s)) (fallowedV_nonneg e hH h s)
  have h3 : 0 ≤ (ffundV Q H q u s - frac (ffundV Q H q u s) (∑ k, fallowedV Q H q u k s)
      * ∑ k, fallowedV Q H q u k s) / (Fintype.card Hh : ℝ) :=
    div_nonneg (sub_nonneg.2 (pay_le_pool (ffundV_nonneg e hH s))) (Nat.cast_nonneg _)
  unfold fsettledV
  linarith

theorem finalV_pos [Nonempty Hh] (e : Eqm (eco Q) S q u) (hH : ∀ h j, 0 ≤ H h j) (h : Hh)
    (s : Sx) : 0 < finalV Q H q u h s :=
  PoolVote.after_pos (fsettledV_pos e hH h) (PoolVote.mean_pos (fsettledV_pos e hH))
    (VotedCycle.rate_undefeated (fun h s => ((eco Q).hπ h s).le) (fsettledV_pos e hH)).1 s

end pos

/-- (iv) The pools only redistribute. -/
theorem balanceV [Nonempty Hh] (Q : Setup Sx J Hh) (H : Hh → J → ℝ) (q : J → ℝ) (u : Hh → J → ℝ)
    (s : Sx) : ∑ h, finalV Q H q u h s = ∑ h, fincV Q H q u h s := by
  have hN : (Fintype.card Hh : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  rw [show ∑ h, finalV Q H q u h s = ∑ h, fsettledV Q H q u h s from
    Reserves.after_sum (fsettledV Q H q u) _ s]
  unfold fsettledV
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_div_cancel₀ _ hN]
  unfold ffundV
  ring

/-- (iii) A next state exists. -/
theorem vstep_exists [Nonempty Hh] (P : (J → ℝ) → Setup Sx J Hh) (d : J → ℝ) {p : (Hh → ℝ) × (Hh → J → ℝ)}
    (hS : ∀ h, 0 < p.1 h) (s : Sx) : ∃ p', VStep P d p s p' := by
  set Q := P (Xc p.2)
  obtain ⟨q, u, e⟩ := sel_exists (eco Q).hθ (eco Q).hc (eco Q).hK hS (eco Q).hπ (eco Q).hπ1
    (eco Q).hR (eco Q).hcov (eco Q).hpay
  exact ⟨(fun h => Q.γ h * finalV Q p.2 q u h s / (1 + Q.γ h),
    fun h j => (1 - d j) * (p.2 h j + u h j)), q, u, e, fun _ => rfl, fun _ _ => rfl⟩

/-- (iii) Admissibility is preserved. -/
theorem vstep_pos [Nonempty Hh] {P : (J → ℝ) → Setup Sx J Hh} {d : J → ℝ} (hd1 : ∀ j, d j ≤ 1)
    {p p' : (Hh → ℝ) × (Hh → J → ℝ)} {s : Sx} (hp : (∀ h, 0 < p.1 h) ∧ ∀ h j, 0 ≤ p.2 h j)
    (hs : VStep P d p s p') : (∀ h, 0 < p'.1 h) ∧ ∀ h j, 0 ≤ p'.2 h j := by
  obtain ⟨q, u, e, hn, hm⟩ := hs
  refine ⟨fun h => ?_, fun h j => ?_⟩
  · rw [hn h]
    have hγ := (P (Xc p.2)).hγ h
    exact div_pos (mul_pos hγ (finalV_pos e hp.2 h s)) (by linarith)
  · rw [hm h j]
    exact mul_nonneg (by linarith [hd1 j]) (add_nonneg (hp.2 h j) ((e.kelly h).nonneg j))

/-- (iii) The next state is unique. -/
theorem vstep_unique {P : (J → ℝ) → Setup Sx J Hh} {d : J → ℝ} {p : (Hh → ℝ) × (Hh → J → ℝ)}
    (hS : ∀ h, 0 < p.1 h) {s : Sx} {p1 p2 : (Hh → ℝ) × (Hh → J → ℝ)} (h1 : VStep P d p s p1)
    (h2 : VStep P d p s p2) : p1 = p2 := by
  obtain ⟨q, u, e, hn, hm⟩ := h1
  obtain ⟨q', u', e', hn', hm'⟩ := h2
  set Q := P (Xc p.2) with hQ
  have hu : u = u' := funext fun h =>
    Q.hinj _ _ ((sel_unique (eco Q).hθ hS (eco Q).hπ (eco Q).hπ1 e e').1 h)
  subst hu
  have hsur := VotedCycle.surplus_unique (eco Q) hS e e'
  have hinc : incV Q p.2 q u = incV Q p.2 q' u := by
    funext h t; unfold incV VotedCycle.inc; rw [hsur]
  have halt : altV Q p.2 q u = altV Q p.2 q' u := by
    funext j h t; unfold altV alt; rw [hsur]
  have hv : ivotes Q p.2 q u = ivotes Q p.2 q' u := by
    funext j; unfold ivotes; rw [hinc, halt]
  have hnet : netV Q p.2 q u = netV Q p.2 q' u := by unfold netV; rw [hv]
  have hpd : paidV Q p.2 q u = paidV Q p.2 q' u := by unfold paidV; rw [hv]
  have hins : instV Q p.2 q u = instV Q p.2 q' u := by
    funext h t; unfold instV; rw [hnet]
  have hf : fincV Q p.2 q u = fincV Q p.2 q' u := by
    funext h t; unfold fincV; rw [hnet, hpd, hins, hsur]
  have ha : fallowedV Q p.2 q u = fallowedV Q p.2 q' u := by
    funext h t; unfold fallowedV; rw [hnet, hins]
  have hF : ffundV Q p.2 q u = ffundV Q p.2 q' u := by
    funext t; unfold ffundV; rw [hf]
  have hs3 : fsettledV Q p.2 q u = fsettledV Q p.2 q' u := by
    funext h t; unfold fsettledV; rw [hf, ha, hF]
  have hfin : finalV Q p.2 q u = finalV Q p.2 q' u := by
    funext h t; unfold finalV; rw [hs3]
  refine Prod.ext (funext fun h => ?_) (funext fun h => funext fun j => ?_)
  · rw [hn h, hn' h, hfin]
  · rw [hm h j, hm' h j]

/-- (iii) Exactly one path for every sequence of states. -/
theorem vpath_exists_unique [Nonempty Hh] {P : (J → ℝ) → Setup Sx J Hh} {d : J → ℝ}
    (hd1 : ∀ j, d j ≤ 1) {p0 : (Hh → ℝ) × (Hh → J → ℝ)}
    (hp0 : (∀ h, 0 < p0.1 h) ∧ ∀ h j, 0 ≤ p0.2 h j) (ω : ℕ → Sx) :
    ∃ Pa : ℕ → (Hh → ℝ) × (Hh → J → ℝ), (Pa 0 = p0 ∧ ∀ t, VStep P d (Pa t) (ω t) (Pa (t + 1))) ∧
      (∀ t, (∀ h, 0 < (Pa t).1 h) ∧ ∀ h j, 0 ≤ (Pa t).2 h j) ∧
      ∀ Qa : ℕ → (Hh → ℝ) × (Hh → J → ℝ),
        (Qa 0 = p0 ∧ ∀ t, VStep P d (Qa t) (ω t) (Qa (t + 1))) → Qa = Pa := by
  choose f hf using fun (p : Adm Hh J) (s : Sx) => vstep_exists P d p.2.1 s
  let g : ℕ → Adm Hh J := fun t =>
    Nat.rec ⟨p0, hp0⟩ (fun n p => ⟨f p (ω n), vstep_pos hd1 p.2 (hf p (ω n))⟩) t
  have hstep : ∀ t, VStep P d (g t).1 (ω t) (g (t + 1)).1 := fun t => hf (g t) (ω t)
  refine ⟨fun t => (g t).1, ⟨rfl, hstep⟩, fun t => (g t).2, fun Qa hQ => ?_⟩
  funext t
  induction t with
  | zero => exact hQ.1
  | succ n ih =>
      have h1 := hQ.2 n
      rw [ih] at h1
      exact vstep_unique (g n).2.1 h1 (hstep n)

end InstalledVote

end

#print axioms InstalledVote.vpath_exists_unique
#print axioms InstalledVote.ivotes_zero
#print axioms InstalledVote.balanceV
