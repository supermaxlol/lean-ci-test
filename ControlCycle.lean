import VotedCycle

/-! Stage 501 (draft): owners' control decisions inside the recurring cycle.

After issue and before the state is known, the owners of each project `j` vote, one unit one vote,
on a tilt `a_j ∈ [0,1]` from the issued payoffs `R` to an alternative design with payoffs `B`. The
pool is then voted on (equal votes) given the tilts, and the period ends as in stage 497.

(i) `control_undefeated`: the tilt used is in `[0,1]` and undefeated among the project's units.
(ii) `cstep_exists`, `cstep_pos`, `cstep_unique`, `cpath_exists_unique`: one period and one path;
     uniqueness needs payoffs from which holdings can be recovered (`hinj`), because votes are
     counted by units, and it is given the rules selecting among undefeated choices.
(iii) `caccounts`, `ctotal_step`: accounts and the bound on total savings with control decisions.
(iv) `majority_rules`: an owner with more than half of the units is never worse off than under any rival tilt.
(v) `control_anticipated`: when the alternative design is itself an issue `k` of the same market and
     `q_k ≤ q_j`, every owner weakly opposes any tilt of `j` towards `k`, whatever its beliefs. Then
     issue prices already anticipate the unanimous outcome, no tilt.

Limits: in (i)–(iv) each vote takes the other projects at their issued designs and issue prices do
not anticipate it; (v) covers anticipated prices only for designs that are themselves issued and
not dearer, and for private losses proportional to payoffs, without the additive founders' surplus. -/
noncomputable section
open scoped BigOperators
open scoped Classical
open Set

namespace ControlCycle
open OverlapUniqueness OverlapHeteroExistence EndogenousCycle

variable {Sx J Hh : Type*} [Fintype Sx] [Fintype J] [Fintype Hh]

/-- A choice that no rival defeats under weights `w`. -/
def WUndef (π y y' : Hh → Sx → ℝ) (w : Hh → ℝ) (m : ℝ) : Prop :=
  m ∈ Icc (0 : ℝ) 1 ∧ ∀ x ∈ Icc (0 : ℝ) 1, ∑ k, w k ≤ 2 * ∑ k ∈ Finset.univ.filter
    (fun k => PoolVote.V (π k) (y k) (y' k) x ≤ PoolVote.V (π k) (y k) (y' k) m), w k

theorem wundef_exists [Nonempty Hh] {π y y' : Hh → Sx → ℝ} (hπ : ∀ h s, 0 ≤ π h s)
    (hy : ∀ h s, 0 < y h s) (hy' : ∀ h s, 0 < y' h s) {w : Hh → ℝ} (hw : ∀ h, 0 ≤ w h) :
    ∃ m, WUndef π y y' w m := by
  choose t ht hpk using fun h => PoolVote.peak_exists (p := π h) (hy h) (hy' h)
  obtain ⟨m, hm, hc, _⟩ := PoolVote.condorcet w t hw (fun h => PoolVote.V (π h) (y h) (y' h))
    (fun h => PoolVote.V_concave (hπ h) (hy h) (hy' h)) ht hpk
  exact ⟨m, hm, hc⟩

/-- A fixed selection of an undefeated choice. -/
def sel (π y y' : Hh → Sx → ℝ) (w : Hh → ℝ) : ℝ :=
  if h : ∃ m, WUndef π y y' w m then h.choose else 0

theorem sel_spec {π y y' : Hh → Sx → ℝ} {w : Hh → ℝ} (h : ∃ m, WUndef π y y' w m) :
    WUndef π y y' w (sel π y y' w) := by
  unfold sel
  rw [dite_eq_left h]
  exact h.choose_spec

theorem sel_mem (π y y' : Hh → Sx → ℝ) (w : Hh → ℝ) : sel π y y' w ∈ Icc (0 : ℝ) 1 := by
  by_cases h : ∃ m, WUndef π y y' w m
  · exact (sel_spec h).1
  · unfold sel; rw [dite_eq_right h]; simp

/-- Payoffs after the tilts. -/
def tilt (R B : Sx → J → ℝ) (a : J → ℝ) (s : Sx) (j : J) : ℝ := (1 - a j) * R s j + a j * B s j

/-- Income if project `j` alone adopts the alternative design. -/
def alt (E : Economy Sx J Hh) (B : Sx → J → ℝ) (z : Hh → Sx → ℝ) (q : J → ℝ) (u : Hh → J → ℝ)
    (j : J) (h : Hh) (s : Sx) : ℝ :=
  z h s * (W E.R (u h) s + u h j * (B s j - E.R s j)) + E.ς h * surplus E q u

/-- The tilts voted by unit holders. -/
def control (E : Economy Sx J Hh) (B : Sx → J → ℝ) (z : Hh → Sx → ℝ) (q : J → ℝ)
    (u : Hh → J → ℝ) (j : J) : ℝ :=
  sel E.π (VotedCycle.inc E z q u) (alt E B z q u j) (fun h => u h j)

/-- Income after the control votes. -/
def cinc (E : Economy Sx J Hh) (B : Sx → J → ℝ) (z : Hh → Sx → ℝ) (q : J → ℝ) (u : Hh → J → ℝ)
    (h : Hh) (s : Sx) : ℝ :=
  z h s * W (tilt E.R B (control E B z q u)) (u h) s + E.ς h * surplus E q u

/-- Resources after the pool. -/
def cpooled (E : Economy Sx J Hh) (B : Sx → J → ℝ) (z : Hh → Sx → ℝ) (q : J → ℝ)
    (u : Hh → J → ℝ) (h : Hh) (s : Sx) : ℝ :=
  PoolVote.after (cinc E B z q u h) (PoolVote.mean (cinc E B z q u))
    (VotedCycle.rate E.π (cinc E B z q u)) s

/-- One period. -/
def CStep (E : Economy Sx J Hh) (B : Sx → J → ℝ) (z : Hh → Sx → ℝ) (γ : Hh → ℝ) (S : Hh → ℝ)
    (s : Sx) (S' : Hh → ℝ) : Prop :=
  ∃ q u, Eqm E S q u ∧ ∀ h, S' h = γ h * cpooled E B z q u h s / (1 + γ h)

section positivity

omit [Fintype Sx] [Fintype J] in
theorem tilt_nonneg {R B : Sx → J → ℝ} (hR : ∀ s j, 0 ≤ R s j) (hB : ∀ s j, 0 ≤ B s j) {a : J → ℝ}
    (ha : ∀ j, a j ∈ Icc (0 : ℝ) 1) (s : Sx) (j : J) : 0 ≤ tilt R B a s j :=
  add_nonneg (mul_nonneg (sub_nonneg.2 (ha j).2) (hR s j)) (mul_nonneg (ha j).1 (hB s j))

omit [Fintype Sx] [Fintype J] in
/-- A unit that pays under the issued design pays under every tilt. -/
theorem tilt_pos {R B : Sx → J → ℝ} (hB : ∀ s j, 0 < R s j → 0 < B s j) {a : J → ℝ}
    (ha : ∀ j, a j ∈ Icc (0 : ℝ) 1) {s : Sx} {j : J} (hj : 0 < R s j) : 0 < tilt R B a s j := by
  unfold tilt
  rcases eq_or_lt_of_le (ha j).2 with h | h
  · rw [h]; simpa using hB s j hj
  · exact add_pos_of_pos_of_nonneg (mul_pos (sub_pos.2 h) hj)
      (mul_nonneg (ha j).1 (hB s j hj).le)

omit [Fintype Sx] in
theorem tilt_wealth_pos {R B : Sx → J → ℝ} (hR : ∀ s j, 0 ≤ R s j) (hB0 : ∀ s j, 0 ≤ B s j)
    (hB : ∀ s j, 0 < R s j → 0 < B s j) {a : J → ℝ} (ha : ∀ j, a j ∈ Icc (0 : ℝ) 1) {u : J → ℝ}
    (hu : ∀ j, 0 ≤ u j) {s : Sx} (hW : 0 < W R u s) : 0 < W (tilt R B a) u s := by
  obtain ⟨j, _, hj⟩ := Finset.exists_lt_of_sum_lt (s := Finset.univ) (f := fun _ : J => (0 : ℝ))
    (g := fun j => R s j * u j) (by simpa [W] using hW)
  have hRj : 0 < R s j := by
    rcases eq_or_lt_of_le (hR s j) with h | h
    · rw [← h, zero_mul] at hj; exact absurd hj (lt_irrefl _)
    · exact h
  have huj : 0 < u j := by
    rcases eq_or_lt_of_le (hu j) with h | h
    · rw [← h, mul_zero] at hj; exact absurd hj (lt_irrefl _)
    · exact h
  exact Finset.sum_pos' (fun k _ => mul_nonneg (tilt_nonneg hR hB0 ha s k) (hu k))
    ⟨j, Finset.mem_univ j, mul_pos (tilt_pos hB ha hRj) huj⟩

omit [Fintype Sx] in
/-- Tilting one project only. -/
theorem single_tilt (R B : Sx → J → ℝ) (u : J → ℝ) (j : J) (x : ℝ) (s : Sx) :
    W (tilt R B fun k => if k = j then x else 0) u s
      = W R u s + x * (u j * (B s j - R s j)) := by
  have e : ∀ k, tilt R B (fun k => if k = j then x else 0) s k * u k
      = R s k * u k + if k = j then x * (u j * (B s j - R s j)) else 0 := fun k => by
    unfold tilt
    by_cases hk : k = j
    · subst hk; simp only [ite_true]; ring
    · simp only [hk, ite_false]; ring
  unfold W
  simp only [e, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

end positivity

theorem alt_pos (E : Economy Sx J Hh) {B : Sx → J → ℝ} (hB0 : ∀ s j, 0 ≤ B s j)
    (hB : ∀ s j, 0 < E.R s j → 0 < B s j) {z : Hh → Sx → ℝ} (hz : ∀ h s, 0 < z h s) {S : Hh → ℝ}
    {q : J → ℝ} {u : Hh → J → ℝ} (e : Eqm E S q u) (j : J) (h : Hh) (s : Sx) :
    0 < alt E B z q u j h s := by
  have h1 := tilt_wealth_pos (a := fun k => if k = j then 1 else 0) E.hR hB0 hB
    (fun k => by by_cases hk : k = j <;> simp [hk]) (e.kelly h).nonneg ((e.kelly h).wpos s)
  rw [single_tilt, one_mul] at h1
  exact add_pos_of_pos_of_nonneg (mul_pos (hz h s) h1)
    (mul_nonneg (E.hς h) (surplus_nonneg E e))

/-- (i) The tilt used is undefeated among the project's units. -/
theorem control_undefeated [Nonempty Hh] (E : Economy Sx J Hh) {B : Sx → J → ℝ}
    (hB0 : ∀ s j, 0 ≤ B s j) (hB : ∀ s j, 0 < E.R s j → 0 < B s j) {z : Hh → Sx → ℝ}
    (hz : ∀ h s, 0 < z h s) {S : Hh → ℝ} {q : J → ℝ} {u : Hh → J → ℝ} (e : Eqm E S q u) (j : J) :
    WUndef E.π (VotedCycle.inc E z q u) (alt E B z q u j) (fun h => u h j)
      (control E B z q u j) :=
  sel_spec (wundef_exists (fun h s => (E.hπ h s).le) (VotedCycle.inc_pos E hz e)
    (alt_pos E hB0 hB hz e j) fun h => (e.kelly h).nonneg j)

theorem control_mem (E : Economy Sx J Hh) (B : Sx → J → ℝ) (z : Hh → Sx → ℝ) (q : J → ℝ)
    (u : Hh → J → ℝ) (j : J) : control E B z q u j ∈ Icc (0 : ℝ) 1 := sel_mem _ _ _ _

theorem cinc_pos (E : Economy Sx J Hh) {B : Sx → J → ℝ} (hB0 : ∀ s j, 0 ≤ B s j)
    (hB : ∀ s j, 0 < E.R s j → 0 < B s j) {z : Hh → Sx → ℝ} (hz : ∀ h s, 0 < z h s) {S : Hh → ℝ}
    {q : J → ℝ} {u : Hh → J → ℝ} (e : Eqm E S q u) (h : Hh) (s : Sx) : 0 < cinc E B z q u h s :=
  add_pos_of_pos_of_nonneg
    (mul_pos (hz h s) (tilt_wealth_pos E.hR hB0 hB (control_mem E B z q u) (e.kelly h).nonneg
      ((e.kelly h).wpos s)))
    (mul_nonneg (E.hς h) (surplus_nonneg E e))

theorem cpooled_pos [Nonempty Hh] (E : Economy Sx J Hh) {B : Sx → J → ℝ} (hB0 : ∀ s j, 0 ≤ B s j)
    (hB : ∀ s j, 0 < E.R s j → 0 < B s j) {z : Hh → Sx → ℝ} (hz : ∀ h s, 0 < z h s) {S : Hh → ℝ}
    {q : J → ℝ} {u : Hh → J → ℝ} (e : Eqm E S q u) (h : Hh) (s : Sx) :
    0 < cpooled E B z q u h s :=
  PoolVote.after_pos (cinc_pos E hB0 hB hz e h) (PoolVote.mean_pos (cinc_pos E hB0 hB hz e))
    (VotedCycle.rate_undefeated (fun h s => (E.hπ h s).le) (cinc_pos E hB0 hB hz e)).1 s

/-- (ii) A next state exists. -/
theorem cstep_exists [Nonempty Hh] (E : Economy Sx J Hh) (B : Sx → J → ℝ) (z : Hh → Sx → ℝ)
    (γ : Hh → ℝ) {S : Hh → ℝ} (hS : ∀ h, 0 < S h) (s : Sx) : ∃ S', CStep E B z γ S s S' := by
  obtain ⟨q, u, e⟩ := sel_exists E.hθ E.hc E.hK hS E.hπ E.hπ1 E.hR E.hcov E.hpay
  exact ⟨_, q, u, e, fun _ => rfl⟩

theorem cstep_pos [Nonempty Hh] (E : Economy Sx J Hh) {B : Sx → J → ℝ} (hB0 : ∀ s j, 0 ≤ B s j)
    (hB : ∀ s j, 0 < E.R s j → 0 < B s j) {z : Hh → Sx → ℝ} (hz : ∀ h s, 0 < z h s) {γ : Hh → ℝ}
    (hγ : ∀ h, 0 < γ h) {S S' : Hh → ℝ} {s : Sx} (h : CStep E B z γ S s S') (k : Hh) :
    0 < S' k := by
  obtain ⟨q, u, e, hn⟩ := h
  rw [hn]
  exact div_pos (mul_pos (hγ k) (cpooled_pos E hB0 hB hz e k s)) (by linarith [hγ k])

/-- (ii) The next state is unique when holdings can be recovered from wealth. -/
theorem cstep_unique (E : Economy Sx J Hh)
    (hinj : ∀ x y : J → ℝ, (∀ s, W E.R x s = W E.R y s) → x = y) (B : Sx → J → ℝ)
    (z : Hh → Sx → ℝ) (γ : Hh → ℝ) {S : Hh → ℝ} (hS : ∀ h, 0 < S h) {s : Sx} {S1 S2 : Hh → ℝ}
    (h1 : CStep E B z γ S s S1) (h2 : CStep E B z γ S s S2) : S1 = S2 := by
  obtain ⟨q, u, e, hn⟩ := h1
  obtain ⟨q', u', e', hn'⟩ := h2
  have hu : u = u' := funext fun h =>
    hinj _ _ ((sel_unique E.hθ hS E.hπ E.hπ1 e e').1 h)
  subst hu
  have hsur := VotedCycle.surplus_unique E hS e e'
  have hinc : VotedCycle.inc E z q u = VotedCycle.inc E z q' u := by
    funext h t; unfold VotedCycle.inc; rw [hsur]
  have halt : alt E B z q u = alt E B z q' u := by
    funext j h t; unfold alt; rw [hsur]
  have hcon : control E B z q u = control E B z q' u := by
    funext j; unfold control; rw [hinc, halt]
  have hc : cinc E B z q u = cinc E B z q' u := by
    funext h t; unfold cinc; rw [hcon, hsur]
  funext h
  rw [hn h, hn' h]
  unfold cpooled
  rw [hc]

/-- (ii) Exactly one path for each sequence of states. -/
theorem cpath_exists_unique [Nonempty Hh] (E : Economy Sx J Hh)
    (hinj : ∀ x y : J → ℝ, (∀ s, W E.R x s = W E.R y s) → x = y) {B : Sx → J → ℝ}
    (hB0 : ∀ s j, 0 ≤ B s j) (hB : ∀ s j, 0 < E.R s j → 0 < B s j) {z : Hh → Sx → ℝ}
    (hz : ∀ h s, 0 < z h s) {γ : Hh → ℝ} (hγ : ∀ h, 0 < γ h) {S0 : Hh → ℝ}
    (hS0 : ∀ h, 0 < S0 h) (ω : ℕ → Sx) :
    ∃ S : ℕ → Hh → ℝ, (S 0 = S0 ∧ ∀ t, CStep E B z γ (S t) (ω t) (S (t + 1))) ∧
      (∀ t h, 0 < S t h) ∧
      ∀ T : ℕ → Hh → ℝ, (T 0 = S0 ∧ ∀ t, CStep E B z γ (T t) (ω t) (T (t + 1))) → T = S := by
  choose f hf using fun (S : {S : Hh → ℝ // ∀ h, 0 < S h}) (s : Sx) => cstep_exists E B z γ S.2 s
  let g : ℕ → {S : Hh → ℝ // ∀ h, 0 < S h} := fun t =>
    Nat.rec ⟨S0, hS0⟩ (fun n S => ⟨f S (ω n), cstep_pos E hB0 hB hz hγ (hf S (ω n))⟩) t
  have hstep : ∀ t, CStep E B z γ (g t).1 (ω t) (g (t + 1)).1 := fun t => hf (g t) (ω t)
  refine ⟨fun t => (g t).1, ⟨rfl, hstep⟩, fun t => (g t).2, fun T hT => ?_⟩
  funext t
  induction t with
  | zero => exact hT.1
  | succ n ih =>
      have h1 := hT.2 n
      rw [ih] at h1
      exact cstep_unique E hinj B z γ (g n).2 h1 (hstep n)

omit [Fintype Sx] in
theorem wealth_sum (R : Sx → J → ℝ) (u : Hh → J → ℝ) (s : Sx) :
    ∑ h, W R (u h) s = ∑ j, R s j * (∑ h, u h j) := by
  unfold W
  rw [Finset.sum_comm]
  simp only [Finset.mul_sum]

/-- (iii) Accounts with control decisions. -/
theorem caccounts (E : Economy Sx J Hh) (B : Sx → J → ℝ) (z : Hh → Sx → ℝ) {S : Hh → ℝ}
    {q : J → ℝ} {u : Hh → J → ℝ} (e : Eqm E S q u) (s : Sx) :
    ∑ h, cinc E B z q u h s
        + ∑ h, (1 - z h s) * W (tilt E.R B (control E B z q u)) (u h) s + ∑ j, realCost E u j
      = ∑ j, tilt E.R B (control E B z q u) s j * (∑ h, u h j) + ∑ h, S h := by
  set R' := tilt E.R B (control E B z q u) with hR'
  have h1 : ∑ h, cinc E B z q u h s + ∑ h, (1 - z h s) * W R' (u h) s
      = ∑ h, W R' (u h) s + surplus E q u := by
    rw [← Finset.sum_add_distrib]
    have : ∀ h, cinc E B z q u h s + (1 - z h s) * W R' (u h) s
        = W R' (u h) s + E.ς h * surplus E q u := fun h => by
      unfold cinc; rw [← hR']; ring
    simp only [this, Finset.sum_add_distrib, ← Finset.sum_mul, E.hς1, one_mul]
  have h2 : surplus E q u + ∑ j, realCost E u j = ∑ h, S h := by
    rw [← spending E e]
    unfold surplus
    rw [Finset.sum_sub_distrib]
    ring
  rw [h1, wealth_sum]
  linarith

/-- The pool pays out what it collects. -/
theorem cpool_balances [Nonempty Hh] (E : Economy Sx J Hh) (B : Sx → J → ℝ) (z : Hh → Sx → ℝ)
    (q : J → ℝ) (u : Hh → J → ℝ) (s : Sx) :
    ∑ h, cpooled E B z q u h s = ∑ h, cinc E B z q u h s := by
  have hN : (Fintype.card Hh : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  unfold cpooled PoolVote.after PoolVote.mean
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  field_simp
  ring

/-- (iii) Bound on total savings. -/
theorem ctotal_step [Nonempty Hh] (E : Economy Sx J Hh) {B : Sx → J → ℝ} (hB0 : ∀ s j, 0 ≤ B s j)
    (hB : ∀ s j, 0 < E.R s j → 0 < B s j) {z : Hh → Sx → ℝ} (hz : ∀ h s, 0 < z h s)
    (hz1 : ∀ h s, z h s ≤ 1) {γ : Hh → ℝ} {b M : ℝ} (hb0 : 0 ≤ b) (hb : ∀ h, γ h / (1 + γ h) ≤ b)
    (hM : ∀ s, ∑ j, max (E.R s j) (B s j) * E.K j ≤ M) {S S' : Hh → ℝ} {s : Sx}
    (h : CStep E B z γ S s S') : ∑ h, S' h ≤ b * (M + ∑ h, S h) := by
  obtain ⟨q, u, e, hn⟩ := h
  simp only [hn]
  have h1 : ∑ h, γ h * cpooled E B z q u h s / (1 + γ h) ≤ b * ∑ h, cpooled E B z q u h s := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun h _ => ?_
    rw [mul_div_right_comm]
    exact mul_le_mul_of_nonneg_right (hb h) (cpooled_pos E hB0 hB hz e h s).le
  refine le_trans h1 (mul_le_mul_of_nonneg_left ?_ hb0)
  rw [cpool_balances]
  have h2 := caccounts E B z e s
  have hmem := control_mem E B z q u
  set R' := tilt E.R B (control E B z q u) with hR'
  have h3 : 0 ≤ ∑ h, (1 - z h s) * W R' (u h) s := Finset.sum_nonneg fun h _ =>
    mul_nonneg (sub_nonneg.2 (hz1 h s)) (tilt_wealth_pos E.hR hB0 hB hmem (e.kelly h).nonneg
      ((e.kelly h).wpos s)).le
  have h4 : 0 ≤ ∑ j, realCost E u j := Finset.sum_nonneg fun j _ => by
    have h5 : 0 ≤ ∑ h, u h j := Finset.sum_nonneg fun h _ => (e.kelly h).nonneg j
    exact add_nonneg (mul_nonneg (E.hc j) h5)
      (div_nonneg (sq_nonneg _) (by have := E.hθ j; linarith))
  have h6 : ∑ j, R' s j * (∑ h, u h j) ≤ ∑ j, max (E.R s j) (B s j) * E.K j := by
    refine Finset.sum_le_sum fun j _ => ?_
    have hX : ∑ h, u h j ≤ E.K j := by rw [e.clears j]; exact min_le_right _ _
    have hX0 : 0 ≤ ∑ h, u h j := Finset.sum_nonneg fun h _ => (e.kelly h).nonneg j
    have ht : R' s j ≤ max (E.R s j) (B s j) := by
      rw [hR']; unfold tilt
      have a1 := mul_le_mul_of_nonneg_left (le_max_left (E.R s j) (B s j))
        (sub_nonneg.2 (hmem j).2)
      have a2 := mul_le_mul_of_nonneg_left (le_max_right (E.R s j) (B s j)) (hmem j).1
      linarith
    exact mul_le_mul ht hX hX0 (le_trans (E.hR s j) (le_max_left _ _))
  linarith [hM s]

/-- (iv) A majority holder is never worse off under the tilt used. -/
theorem majority_rules {π y y' : Hh → Sx → ℝ} {w : Hh → ℝ} (hw : ∀ h, 0 ≤ w h) {m x : ℝ}
    (hm : WUndef π y y' w m) (hx : x ∈ Icc (0 : ℝ) 1) {h : Hh} (hmaj : ∑ k, w k < 2 * w h) :
    PoolVote.V (π h) (y h) (y' h) x ≤ PoolVote.V (π h) (y h) (y' h) m := by
  by_contra hc
  have hsub : Finset.univ.filter
      (fun k => PoolVote.V (π k) (y k) (y' k) x ≤ PoolVote.V (π k) (y k) (y' k) m)
      ⊆ Finset.univ.erase h := fun k hk => by
    refine Finset.mem_erase.2 ⟨fun hkh => hc ?_, Finset.mem_univ k⟩
    rw [← hkh]; exact (Finset.mem_filter.1 hk).2
  have h1 := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun k _ _ => hw k)
  have h2 := Finset.add_sum_erase Finset.univ w (Finset.mem_univ h)
  have h3 := hm.2 x hx
  linarith

/-- (v) Owners of `j` oppose a tilt towards an issued design that is not dearer. -/
theorem control_anticipated {π z : Sx → ℝ} {R : Sx → J → ℝ} {S : ℝ} {q u : J → ℝ}
    (hk : Kelly π R S q u) (hS : 0 < S) (hπ : ∀ s, 0 ≤ π s) (hz : ∀ s, 0 < z s) {j k : J}
    (hq : q k ≤ q j) {a : ℝ} (ha : a ∈ Icc (0 : ℝ) 1)
    (hpos : ∀ s, 0 < W R u s + a * (u j * (R s k - R s j))) :
    ∑ s, π s * Real.log (z s * (W R u s + a * (u j * (R s k - R s j))))
      ≤ ∑ s, π s * Real.log (z s * W R u s) := by
  rcases eq_or_lt_of_le (hk.nonneg j) with h0 | h0
  · simp [← h0]
  have hterm : ∀ s, π s * Real.log (z s * (W R u s + a * (u j * (R s k - R s j))))
      ≤ π s * Real.log (z s * W R u s)
        + a * u j * (π s * R s k / W R u s - π s * R s j / W R u s) := fun s => by
    have hw := hk.wpos s
    have hl := Real.log_le_sub_one_of_pos (div_pos (hpos s) hw)
    rw [Real.log_div (hpos s).ne' hw.ne'] at hl
    have e : (W R u s + a * (u j * (R s k - R s j))) / W R u s - 1
        = a * u j * (R s k / W R u s - R s j / W R u s) := by
      have := hw.ne'
      field_simp; ring
    rw [e] at hl
    rw [Real.log_mul (hz s).ne' (hpos s).ne', Real.log_mul (hz s).ne' hw.ne']
    have := mul_le_mul_of_nonneg_left hl (hπ s)
    have e2 : a * u j * (π s * R s k / W R u s - π s * R s j / W R u s)
        = π s * (a * u j * (R s k / W R u s - R s j / W R u s)) := by ring
    rw [e2]; linarith
  have hs := Finset.sum_le_sum fun s (_ : s ∈ Finset.univ) => hterm s
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib] at hs
  have h1 := hk.foc_le k
  have h2 := hk.foc_eq j h0
  unfold resv at h1 h2
  have h3 : S * (∑ s, π s * R s k / W R u s - ∑ s, π s * R s j / W R u s) ≤ 0 := by
    rw [mul_sub]; linarith
  have h4 : ∑ s, π s * R s k / W R u s - ∑ s, π s * R s j / W R u s ≤ 0 :=
    nonpos_of_mul_nonpos_right h3 hS
  have h5 := mul_nonpos_of_nonneg_of_nonpos (mul_nonneg ha.1 h0.le) h4
  linarith

end ControlCycle

end

#print axioms ControlCycle.wundef_exists
#print axioms ControlCycle.control_undefeated
#print axioms ControlCycle.cstep_exists
#print axioms ControlCycle.cstep_pos
#print axioms ControlCycle.cstep_unique
#print axioms ControlCycle.cpath_exists_unique
#print axioms ControlCycle.caccounts
#print axioms ControlCycle.cpool_balances
#print axioms ControlCycle.ctotal_step
#print axioms ControlCycle.majority_rules
#print axioms ControlCycle.control_anticipated
