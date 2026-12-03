import ControlCycle
import ClaimsCycle
import EffortCycle

/-! Stage 507 (draft): one recurring period with all the events of stages 490–502.

Order of events: managers choose effort under the contract owners prefer (495, 499); investors know
the adjudicated claims on each project and buy units at equilibrium prices, with start-up costs,
capacity, overlapping payoffs and different beliefs (490); unit holders vote on control, project by
project (501); the state is drawn; households bear private losses; claimants are paid by projects up to
the whole payoff and no more; a claims pool pays allowed losses, pro rata when it is insolvent (502);
households vote on an income pool (494); they consume and save (493).

(i) `votes_undefeated`: every control vote and the pool vote end at undefeated choices.
(ii) `fstep_exists`, `fstep_pos`, `fstep_unique`, `fpath_exists_unique`: one period and exactly one path.
(iii) `full_accounts`: consumption, next savings, private losses, managers' pay and real costs exhaust
      output under chosen effort and control plus the savings spent, in every state.
(iv) `ftotal_step`: total savings stay bounded.
(v) `fsaving_optimal`: the saving and portfolio chosen are jointly optimal at next period's prices, for
    a household that counts on its payoff alone.

Non-vacuity: `setup_exists`, every economy with independent payoffs supports a setup with positive
claims, losses, a claims pool and an alternative design.

Limits: a project under a partial tilt is treated as two divisions with separate liability, each owing
the claims of its own design up to its own payoff; effort does not change with the design; each
control vote takes the other projects at their issued designs. Households, when they buy and save, foresee the claims on projects but not the control votes,
private losses, founders' surplus, receipts as claimants or either pool (stage 503 treats a foreseen
pool separately); log utility; `m`, claims, adjudication, the claims-pool rate and the alternative
designs are given; managers' effort takes `m` as fixed and managers consume outside the household
sector. Uniqueness is given the rules selecting among undefeated choices and needs holdings to be
recoverable from wealth (`hinj`). -/
noncomputable section
open scoped BigOperators
open scoped Classical
open Set

namespace FullCycle
open OverlapUniqueness OverlapHeteroExistence EndogenousCycle EffortCycle ControlCycle ClaimsCycle

variable {Sx J Hh : Type*} [Fintype Sx] [Fintype J] [Fintype Hh]

/-- Owners' payoff per unit under the preferred contract. -/
def owners (κ m : J → ℝ) (r : Sx → J → ℝ) : Sx → J → ℝ := EffortContract.pay κ m r fun _ => 1 / 2

/-- Everything given to the cycle. -/
structure Setup (Sx J Hh : Type*) [Fintype Sx] [Fintype J] [Fintype Hh] where
  E : Economy Sx J Hh
  κ : J → ℝ
  m : J → ℝ
  C : Claims Sx J Hh
  B : Sx → J → ℝ
  γ : Hh → ℝ
  hκ : ∀ j, 0 < κ j
  hm : ∀ j, 0 < m j
  hB : ∀ s j, 0 ≤ B s j
  hγ : ∀ h, 0 < γ h
  hcov : ∀ s, ∃ j, 0 < net C (owners κ m E.R) s j
  hpay : ∀ j, ∃ s, 0 < net C (owners κ m E.R) s j
  hnet : ∀ s j, 0 < net C (owners κ m E.R) s j → 0 < net C (owners κ m B) s j
  hinj : ∀ x y : J → ℝ, (∀ s, W (net C (owners κ m E.R)) x s = W (net C (owners κ m E.R)) y s) →
    x = y

/-- Every economy with independent payoffs supports a setup with positive claims and losses. -/
theorem setup_exists (E : Economy Sx J Hh)
    (hinj : ∀ x y : J → ℝ, (∀ s, W E.R x s = W E.R y s) → x = y) :
    ∃ P : Setup Sx J Hh, P.E = E ∧ (∀ s j, P.C.φ s j * P.C.D s j = E.R s j) ∧
      (∀ h s, P.C.z h s = 1 / 2) ∧ 0 < P.C.τ ∧ ∀ s j, P.B s j = 2 * E.R s j := by
  let C : Claims Sx J Hh :=
    { D := E.R, φ := fun _ _ => 1, z := fun _ _ => 1 / 2, d := fun _ _ => 1, ρ := E.ς, τ := 1 / 10
      hD := E.hR
      hφ := fun _ _ => zero_le_one
      hz := fun _ _ => by norm_num
      hz1 := fun _ _ => by norm_num
      hd := fun _ _ => zero_le_one
      hρ := E.hς
      hρ1 := E.hς1
      hτ0 := by norm_num
      hτ1 := by norm_num }
  have ho : ∀ (r : Sx → J → ℝ) s j,
      owners (fun _ : J => (1 : ℝ)) (fun _ => 8) r s j = 2 * r s j := fun r s j => by
    unfold owners
    rw [EffortContract.pay_half (fun _ => one_pos)]
    norm_num
  have hn : net C (owners (fun _ => (1 : ℝ)) (fun _ => 8) E.R) = E.R := by
    funext s j
    change max (owners (fun _ => (1 : ℝ)) (fun _ => 8) E.R s j - 1 * E.R s j) 0 = E.R s j
    rw [ho, max_eq_left (by linarith [E.hR s j])]
    ring
  have hnB : ∀ s j, net C (owners (fun _ => (1 : ℝ)) (fun _ => 8) fun s j => 2 * E.R s j) s j
      = 3 * E.R s j := fun s j => by
    change max (owners (fun _ => (1 : ℝ)) (fun _ => 8) (fun s j => 2 * E.R s j) s j
      - 1 * E.R s j) 0 = 3 * E.R s j
    rw [ho, max_eq_left (by linarith [E.hR s j])]
    ring
  let P : Setup Sx J Hh :=
    { E := E, κ := fun _ => 1, m := fun _ => 8, C := C, B := fun s j => 2 * E.R s j
      γ := fun _ => 1
      hκ := fun _ => one_pos
      hm := fun _ => by norm_num
      hB := fun s j => mul_nonneg zero_le_two (E.hR s j)
      hγ := fun _ => one_pos
      hcov := fun s => by rw [hn]; exact E.hcov s
      hpay := fun j => by rw [hn]; exact E.hpay j
      hnet := fun s j h => by
        rw [hn] at h
        rw [hnB]
        linarith
      hinj := by rw [hn]; exact hinj }
  exact ⟨P, rfl, fun s j => one_mul _, fun _ _ => rfl,
    by change (0 : ℝ) < 1 / 10; norm_num, fun _ _ => rfl⟩

variable (P : Setup Sx J Hh)

/-- The economy as investors see it. -/
def eco : Economy Sx J Hh := netEcon (withEffort P.E P.κ P.m P.hκ P.hm) P.C P.hcov P.hpay

/-- Alternative designs, net of claims. -/
def altNet : Sx → J → ℝ := net P.C (owners P.κ P.m P.B)

/-- Voted tilts. -/
def votes (q : J → ℝ) (u : Hh → J → ℝ) : J → ℝ := control (eco P) (altNet P) P.C.z q u

/-- Owners' gross payoffs after the control votes. -/
def gross (q : J → ℝ) (u : Hh → J → ℝ) : Sx → J → ℝ :=
  tilt (owners P.κ P.m P.E.R) (owners P.κ P.m P.B) (votes P q u)

/-- Owners' net payoffs after the control votes. -/
def netT (q : J → ℝ) (u : Hh → J → ℝ) : Sx → J → ℝ := tilt (eco P).R (altNet P) (votes P q u)

/-- Payments to claimants on projects, per unit. -/
def paidT (q : J → ℝ) (u : Hh → J → ℝ) : Sx → J → ℝ :=
  tilt (paid P.C (owners P.κ P.m P.E.R)) (paid P.C (owners P.κ P.m P.B)) (votes P q u)

/-- Output per unit after effort and control. -/
def outputT (q : J → ℝ) (u : Hh → J → ℝ) (s : Sx) (j : J) : ℝ :=
  EffortContract.effort (P.κ j) (P.m j) (1 / 2) * tilt P.E.R P.B (votes P q u) s j

/-- Income after losses and receipts as claimant, before the pools. -/
def finc (q : J → ℝ) (u : Hh → J → ℝ) (h : Hh) (s : Sx) : ℝ :=
  cinc (eco P) (altNet P) P.C.z q u h s + P.C.ρ h * ∑ j, paidT P q u s j * (∑ k, u k j)

/-- Allowed claims on the pool. -/
def fallowed (q : J → ℝ) (u : Hh → J → ℝ) (h : Hh) (s : Sx) : ℝ :=
  P.C.d h s * ((1 - P.C.z h s) * W (netT P q u) (u h) s)

/-- The claims pool. -/
def ffund (q : J → ℝ) (u : Hh → J → ℝ) (s : Sx) : ℝ := P.C.τ * ∑ h, finc P q u h s

/-- Resources after the claims pool. -/
def fsettled (q : J → ℝ) (u : Hh → J → ℝ) (h : Hh) (s : Sx) : ℝ :=
  (1 - P.C.τ) * finc P q u h s
    + frac (ffund P q u s) (∑ k, fallowed P q u k s) * fallowed P q u h s
    + (ffund P q u s - frac (ffund P q u s) (∑ k, fallowed P q u k s)
        * ∑ k, fallowed P q u k s) / Fintype.card Hh

/-- Resources after the voted income pool. -/
def final (q : J → ℝ) (u : Hh → J → ℝ) (h : Hh) (s : Sx) : ℝ :=
  PoolVote.after (fsettled P q u h) (PoolVote.mean (fsettled P q u))
    (VotedCycle.rate (eco P).π (fsettled P q u)) s

/-- One period. -/
def FStep (S : Hh → ℝ) (s : Sx) (S' : Hh → ℝ) : Prop :=
  ∃ q u, Eqm (eco P) S q u ∧ ∀ h, S' h = P.γ h * final P q u h s / (1 + P.γ h)

omit [Fintype Sx] [Fintype J] in
theorem owners_nonneg {κ m : J → ℝ} (hκ : ∀ j, 0 < κ j) (hm : ∀ j, 0 < m j) {r : Sx → J → ℝ}
    (hr : ∀ s j, 0 ≤ r s j) (s : Sx) (j : J) : 0 ≤ owners κ m r s j := by
  unfold owners
  rw [EffortContract.pay_half hκ]
  exact mul_nonneg (div_pos (hm j) (by have := hκ j; linarith)).le (hr s j)

theorem altNet_nonneg (s : Sx) (j : J) : 0 ≤ altNet P s j := le_max_right _ _

theorem altNet_pos (s : Sx) (j : J) (h : 0 < (eco P).R s j) : 0 < altNet P s j := P.hnet s j h

theorem votes_mem (q : J → ℝ) (u : Hh → J → ℝ) (j : J) : votes P q u j ∈ Icc (0 : ℝ) 1 :=
  control_mem _ _ _ _ _ j

theorem paidT_nonneg (q : J → ℝ) (u : Hh → J → ℝ) (s : Sx) (j : J) : 0 ≤ paidT P q u s j :=
  tilt_nonneg (fun s j => (net_split P.C (owners_nonneg P.hκ P.hm P.E.hR) s j).2.2.1)
    (fun s j => (net_split P.C (owners_nonneg P.hκ P.hm P.hB) s j).2.2.1) (votes_mem P q u) s j

/-- Net payoffs and payments to claimants exhaust the gross payoff. -/
theorem split (q : J → ℝ) (u : Hh → J → ℝ) (s : Sx) (j : J) :
    netT P q u s j + paidT P q u s j = gross P q u s j := by
  have h1 := (net_split P.C (owners_nonneg P.hκ P.hm P.E.hR) s j).1
  have h2 := (net_split P.C (owners_nonneg P.hκ P.hm P.hB) s j).1
  have e : (eco P).R s j = net P.C (owners P.κ P.m P.E.R) s j := rfl
  unfold netT paidT gross tilt altNet
  rw [e, ← h1, ← h2]
  ring

omit [Fintype Sx] [Fintype J] in
/-- Owners receive half of output. -/
theorem owners_half {κ m : J → ℝ} (r : Sx → J → ℝ) (s : Sx) (j : J) :
    owners κ m r s j = 1 / 2 * (EffortContract.effort (κ j) (m j) (1 / 2) * r s j) := by
  unfold owners EffortContract.pay EffortContract.ownerPay
  ring

/-- Owners and managers share output equally after the control votes. -/
theorem gross_half (q : J → ℝ) (u : Hh → J → ℝ) (s : Sx) (j : J) :
    gross P q u s j = 1 / 2 * outputT P q u s j := by
  unfold gross outputT tilt
  rw [owners_half, owners_half]
  ring

variable {P}

theorem netW_pos {S : Hh → ℝ} {q : J → ℝ} {u : Hh → J → ℝ} (e : Eqm (eco P) S q u) (h : Hh)
    (s : Sx) : 0 < W (netT P q u) (u h) s :=
  tilt_wealth_pos (eco P).hR (altNet_nonneg P) (altNet_pos P) (votes_mem P q u)
    (e.kelly h).nonneg ((e.kelly h).wpos s)

theorem finc_pos {S : Hh → ℝ} {q : J → ℝ} {u : Hh → J → ℝ} (e : Eqm (eco P) S q u) (h : Hh)
    (s : Sx) : 0 < finc P q u h s :=
  add_pos_of_pos_of_nonneg
    (cinc_pos (eco P) (altNet_nonneg P) (altNet_pos P) P.C.hz e h s)
    (mul_nonneg (P.C.hρ h) (Finset.sum_nonneg fun j _ => mul_nonneg (paidT_nonneg P q u s j)
      (Finset.sum_nonneg fun k _ => (e.kelly k).nonneg j)))

theorem ffund_nonneg {S : Hh → ℝ} {q : J → ℝ} {u : Hh → J → ℝ} (e : Eqm (eco P) S q u) (s : Sx) :
    0 ≤ ffund P q u s :=
  mul_nonneg P.C.hτ0 (Finset.sum_nonneg fun h _ => (finc_pos e h s).le)

theorem fsettled_pos {S : Hh → ℝ} {q : J → ℝ} {u : Hh → J → ℝ} (e : Eqm (eco P) S q u) (h : Hh)
    (s : Sx) : 0 < fsettled P q u h s := by
  have h1 := mul_pos (sub_pos.2 P.C.hτ1) (finc_pos e h s)
  have hP := ffund_nonneg e s
  have h2 : 0 ≤ frac (ffund P q u s) (∑ k, fallowed P q u k s) * fallowed P q u h s :=
    mul_nonneg (frac_nonneg hP) (mul_nonneg (P.C.hd h s)
      (mul_nonneg (sub_nonneg.2 (P.C.hz1 h s)) (netW_pos e h s).le))
  have h3 : 0 ≤ (ffund P q u s - frac (ffund P q u s) (∑ k, fallowed P q u k s)
        * ∑ k, fallowed P q u k s) / (Fintype.card Hh : ℝ) :=
    div_nonneg (sub_nonneg.2 (pay_le_pool hP)) (Nat.cast_nonneg _)
  unfold fsettled
  linarith

theorem final_pos [Nonempty Hh] {S : Hh → ℝ} {q : J → ℝ} {u : Hh → J → ℝ}
    (e : Eqm (eco P) S q u) (h : Hh) (s : Sx) : 0 < final P q u h s :=
  PoolVote.after_pos (fsettled_pos e h) (PoolVote.mean_pos (fsettled_pos e))
    (VotedCycle.rate_undefeated (fun h s => ((eco P).hπ h s).le) (fsettled_pos e)).1 s

/-- (i) The votes of a period end at undefeated choices. -/
theorem votes_undefeated [Nonempty Hh] {S : Hh → ℝ} {q : J → ℝ} {u : Hh → J → ℝ}
    (e : Eqm (eco P) S q u) :
    (∀ j, WUndef (eco P).π (VotedCycle.inc (eco P) P.C.z q u)
      (alt (eco P) (altNet P) P.C.z q u j) (fun h => u h j) (votes P q u j)) ∧
    VotedCycle.Undefeated (eco P).π (fsettled P q u)
      (VotedCycle.rate (eco P).π (fsettled P q u)) :=
  ⟨fun j => control_undefeated (eco P) (altNet_nonneg P) (altNet_pos P) P.C.hz e j,
    VotedCycle.rate_undefeated (fun h s => ((eco P).hπ h s).le) (fsettled_pos e)⟩

variable (P)

/-- (ii) A next state exists. -/
theorem fstep_exists [Nonempty Hh] {S : Hh → ℝ} (hS : ∀ h, 0 < S h) (s : Sx) :
    ∃ S', FStep P S s S' := by
  obtain ⟨q, u, e⟩ := sel_exists (eco P).hθ (eco P).hc (eco P).hK hS (eco P).hπ (eco P).hπ1
    (eco P).hR (eco P).hcov (eco P).hpay
  exact ⟨_, q, u, e, fun _ => rfl⟩

variable {P}

theorem fstep_pos [Nonempty Hh] {S S' : Hh → ℝ} {s : Sx} (h : FStep P S s S') (k : Hh) :
    0 < S' k := by
  obtain ⟨q, u, e, hn⟩ := h
  rw [hn]
  exact div_pos (mul_pos (P.hγ k) (final_pos e k s)) (by linarith [P.hγ k])

/-- (ii) The next state is unique. -/
theorem fstep_unique {S : Hh → ℝ} (hS : ∀ h, 0 < S h) {s : Sx} {S1 S2 : Hh → ℝ}
    (h1 : FStep P S s S1) (h2 : FStep P S s S2) : S1 = S2 := by
  obtain ⟨q, u, e, hn⟩ := h1
  obtain ⟨q', u', e', hn'⟩ := h2
  have hu : u = u' := funext fun h =>
    P.hinj _ _ ((sel_unique (eco P).hθ hS (eco P).hπ (eco P).hπ1 e e').1 h)
  subst hu
  have hsur := VotedCycle.surplus_unique (eco P) hS e e'
  have hinc : VotedCycle.inc (eco P) P.C.z q u = VotedCycle.inc (eco P) P.C.z q' u := by
    funext h t; unfold VotedCycle.inc; rw [hsur]
  have halt : alt (eco P) (altNet P) P.C.z q u = alt (eco P) (altNet P) P.C.z q' u := by
    funext j h t; unfold alt; rw [hsur]
  have hcon : control (eco P) (altNet P) P.C.z q u = control (eco P) (altNet P) P.C.z q' u := by
    funext j; unfold ControlCycle.control; rw [hinc, halt]
  have hv : votes P q u = votes P q' u := hcon
  have hf : finc P q u = finc P q' u := by
    funext h t; unfold finc cinc paidT; rw [hcon, hsur, hv]
  have ha : fallowed P q u = fallowed P q' u := by
    funext h t; unfold fallowed netT; rw [hv]
  have hs : fsettled P q u = fsettled P q' u := by
    funext h t; unfold fsettled ffund; rw [hf, ha]
  funext h
  rw [hn h, hn' h]
  unfold final
  rw [hs]

variable (P)

/-- (ii) Exactly one path for each sequence of states. -/
theorem fpath_exists_unique [Nonempty Hh] {S0 : Hh → ℝ} (hS0 : ∀ h, 0 < S0 h) (ω : ℕ → Sx) :
    ∃ S : ℕ → Hh → ℝ, (S 0 = S0 ∧ ∀ t, FStep P (S t) (ω t) (S (t + 1))) ∧
      (∀ t h, 0 < S t h) ∧
      ∀ T : ℕ → Hh → ℝ, (T 0 = S0 ∧ ∀ t, FStep P (T t) (ω t) (T (t + 1))) → T = S := by
  choose f hf using fun (S : {S : Hh → ℝ // ∀ h, 0 < S h}) (s : Sx) => fstep_exists P S.2 s
  let g : ℕ → {S : Hh → ℝ // ∀ h, 0 < S h} := fun t =>
    Nat.rec ⟨S0, hS0⟩ (fun n S => ⟨f S (ω n), fstep_pos (hf S (ω n))⟩) t
  have hstep : ∀ t, FStep P (g t).1 (ω t) (g (t + 1)).1 := fun t => hf (g t) (ω t)
  refine ⟨fun t => (g t).1, ⟨rfl, hstep⟩, fun t => (g t).2, fun T hT => ?_⟩
  funext t
  induction t with
  | zero => exact hT.1
  | succ n ih =>
      have h1 := hT.2 n
      rw [ih] at h1
      exact fstep_unique (g n).2 h1 (hstep n)

/-- Both pools pay out what they collect. -/
theorem pools_balance [Nonempty Hh] (q : J → ℝ) (u : Hh → J → ℝ) (s : Sx) :
    ∑ h, final P q u h s = ∑ h, finc P q u h s := by
  have hN : (Fintype.card Hh : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have h1 : ∑ h, final P q u h s = ∑ h, fsettled P q u h s := by
    unfold final PoolVote.after PoolVote.mean
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul]
    field_simp
    ring
  rw [h1]
  unfold fsettled
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_div_cancel₀ _ hN]
  unfold ffund
  ring

variable {P}

/-- Accounts before the pools, with owners' gross payoffs. -/
theorem owners_accounts {S : Hh → ℝ} {q : J → ℝ} {u : Hh → J → ℝ} (e : Eqm (eco P) S q u)
    (s : Sx) :
    ∑ h, finc P q u h s + ∑ h, (1 - P.C.z h s) * W (netT P q u) (u h) s
        + ∑ j, realCost (eco P) u j
      = ∑ j, gross P q u s j * (∑ h, u h j) + ∑ h, S h := by
  have h1 : ∑ h, cinc (eco P) (altNet P) P.C.z q u h s
        + ∑ h, (1 - P.C.z h s) * W (netT P q u) (u h) s + ∑ j, realCost (eco P) u j
      = ∑ j, netT P q u s j * (∑ h, u h j) + ∑ h, S h :=
    caccounts (eco P) (altNet P) P.C.z e s
  have h2 : ∑ h, finc P q u h s = ∑ h, cinc (eco P) (altNet P) P.C.z q u h s
      + ∑ j, paidT P q u s j * (∑ k, u k j) := by
    unfold finc
    rw [Finset.sum_add_distrib, ← Finset.sum_mul, P.C.hρ1, one_mul]
  have h3 : ∑ j, gross P q u s j * (∑ h, u h j)
      = ∑ j, netT P q u s j * (∑ h, u h j) + ∑ j, paidT P q u s j * (∑ k, u k j) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← split P q u s j, add_mul]
  linarith

/-- (iii) The accounts of a period: uses on the left, output and savings on the right. -/
theorem full_accounts [Nonempty Hh] {S : Hh → ℝ} {q : J → ℝ} {u : Hh → J → ℝ}
    (e : Eqm (eco P) S q u) {S' : Hh → ℝ} {s : Sx}
    (hS' : ∀ h, S' h = P.γ h * final P q u h s / (1 + P.γ h)) :
    ∑ h, final P q u h s / (1 + P.γ h) + ∑ h, S' h
        + ∑ h, (1 - P.C.z h s) * W (netT P q u) (u h) s
        + ∑ j, 1 / 2 * outputT P q u s j * (∑ h, u h j) + ∑ j, realCost (eco P) u j
      = ∑ j, outputT P q u s j * (∑ h, u h j) + ∑ h, S h := by
  have h1 := owners_accounts e s
  have h2 := pools_balance P q u s
  have h3 : ∑ h, final P q u h s / (1 + P.γ h) + ∑ h, S' h = ∑ h, final P q u h s := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun h _ => ?_
    have : 1 + P.γ h ≠ 0 := by have := P.hγ h; linarith
    rw [hS']; field_simp
  have h4 : ∑ j, gross P q u s j * (∑ h, u h j)
      = ∑ j, 1 / 2 * outputT P q u s j * (∑ h, u h j) :=
    Finset.sum_congr rfl fun j _ => by rw [gross_half]
  have h5 : ∑ j, outputT P q u s j * (∑ h, u h j)
      = ∑ j, 1 / 2 * outputT P q u s j * (∑ h, u h j)
        + ∑ j, 1 / 2 * outputT P q u s j * (∑ h, u h j) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => by ring
  linarith

/-- (iv) Bound on total savings. -/
theorem ftotal_step [Nonempty Hh] {b M : ℝ} (hb0 : 0 ≤ b) (hb : ∀ h, P.γ h / (1 + P.γ h) ≤ b)
    (hM : ∀ s, ∑ j, max (owners P.κ P.m P.E.R s j) (owners P.κ P.m P.B s j) * P.E.K j ≤ M)
    {S S' : Hh → ℝ} {s : Sx} (h : FStep P S s S') : ∑ h, S' h ≤ b * (M + ∑ h, S h) := by
  obtain ⟨q, u, e, hn⟩ := h
  simp only [hn]
  have h1 : ∑ h, P.γ h * final P q u h s / (1 + P.γ h) ≤ b * ∑ h, final P q u h s := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun h _ => ?_
    rw [mul_div_right_comm]
    exact mul_le_mul_of_nonneg_right (hb h) (final_pos e h s).le
  refine le_trans h1 (mul_le_mul_of_nonneg_left ?_ hb0)
  rw [pools_balance]
  have h2 := owners_accounts e s
  have h3 : 0 ≤ ∑ h, (1 - P.C.z h s) * W (netT P q u) (u h) s := Finset.sum_nonneg fun h _ =>
    mul_nonneg (sub_nonneg.2 (P.C.hz1 h s)) (netW_pos e h s).le
  have h4 : 0 ≤ ∑ j, realCost (eco P) u j := Finset.sum_nonneg fun j _ => by
    have h5 : 0 ≤ ∑ h, u h j := Finset.sum_nonneg fun h _ => (e.kelly h).nonneg j
    exact add_nonneg (mul_nonneg ((eco P).hc j) h5)
      (div_nonneg (sq_nonneg _) (by have := (eco P).hθ j; linarith))
  have h6 : ∑ j, gross P q u s j * (∑ h, u h j)
      ≤ ∑ j, max (owners P.κ P.m P.E.R s j) (owners P.κ P.m P.B s j) * P.E.K j := by
    refine Finset.sum_le_sum fun j _ => ?_
    have hX : ∑ h, u h j ≤ P.E.K j := by rw [e.clears j]; exact min_le_right _ _
    have hX0 : 0 ≤ ∑ h, u h j := Finset.sum_nonneg fun h _ => (e.kelly h).nonneg j
    have hmem := votes_mem P q u j
    have ht : gross P q u s j
        ≤ max (owners P.κ P.m P.E.R s j) (owners P.κ P.m P.B s j) := by
      unfold gross tilt
      have a1 := mul_le_mul_of_nonneg_left
        (le_max_left (owners P.κ P.m P.E.R s j) (owners P.κ P.m P.B s j)) (sub_nonneg.2 hmem.2)
      have a2 := mul_le_mul_of_nonneg_left
        (le_max_right (owners P.κ P.m P.E.R s j) (owners P.κ P.m P.B s j)) hmem.1
      linarith
    exact mul_le_mul ht hX hX0
      (le_trans (owners_nonneg P.hκ P.hm P.E.hR s j) (le_max_left _ _))
  linarith [hM s]

/-- (v) Saving and portfolio are jointly optimal at next period's prices. -/
theorem fsaving_optimal [Nonempty Hh] {S S' : Hh → ℝ} {s : Sx} {q : J → ℝ} {u : Hh → J → ℝ}
    (e : Eqm (eco P) S q u) (hS' : ∀ h, S' h = P.γ h * final P q u h s / (1 + P.γ h))
    {q' : J → ℝ} {u' : Hh → J → ℝ} (e' : Eqm (eco P) S' q' u') (h : Hh) {c : ℝ} {v : J → ℝ}
    (hc : 0 < c) (hv : ∀ j, 0 ≤ v j) (hWv : ∀ t, 0 < W (eco P).R v t)
    (hb : c + ∑ j, q' j * v j ≤ final P q u h s) :
    SavingChoice.U (P.γ h) ((eco P).π h) (eco P).R c v
      ≤ SavingChoice.U (P.γ h) ((eco P).π h) (eco P).R (final P q u h s / (1 + P.γ h)) (u' h) :=
  SavingChoice.joint_optimal (P.hγ h) (final_pos e h s) (hS' h ▸ e'.kelly h)
    (fun t => ((eco P).hπ h t).le) ((eco P).hπ1 h) hc hv hWv hb

end FullCycle

end

#print axioms FullCycle.setup_exists
#print axioms FullCycle.split
#print axioms FullCycle.gross_half
#print axioms FullCycle.votes_undefeated
#print axioms FullCycle.fstep_exists
#print axioms FullCycle.fstep_pos
#print axioms FullCycle.fstep_unique
#print axioms FullCycle.fpath_exists_unique
#print axioms FullCycle.pools_balance
#print axioms FullCycle.owners_accounts
#print axioms FullCycle.full_accounts
#print axioms FullCycle.ftotal_step
#print axioms FullCycle.fsaving_optimal
