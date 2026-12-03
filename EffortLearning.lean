import PooledLoop

/-! Stage 681 (draft): the managers' contract value is determined by the loop.

In stages 507–680 the managers' contract value `m_j` (expected unit payoff at unit effort, which sets effort
`m_j / (2 κ_j)` and pay under the preferred contract, 495) is part of the date's setup and supplied from outside.
Here it is a state variable, learned from the economy's own realised output:

  `m'_j = (1 − λ_j) m_j + λ_j R_s j`,   `0 ≤ λ_j < 1`,

where `R_s j` is the realised unit payoff at unit effort of project `j` in the date's setup (the manager knows its own
effort, so it reads the unit payoff off realised output). The date's setup is `P X m`, any family of 507 setups
indexed by installed capacity `X` and contract values `m` (consistent families have `(P X m).m = m`, `Consistent`).
One period is stage 680's (effort, financing, votes, claims and income pools with installed output, saving) at that
setup, followed by the update.

(i)   `mstep_exists`, `mstep_pos`, `mstep_unique`, `mpath_exists_unique`: exactly one path of savings, installed
      holdings and contract values for every sequence of states; contract values stay positive.
(ii)  `upd_mem`, `learn_bounded`: if realised unit payoffs of `j` stay in `[lo, hi]` and `m_j` starts there, it stays
      there for ever: contract values never run away from what projects actually pay.
(iii) `learn_geometric`: when project `j`'s unit payoff is the same in every state and setup (`r_j`), the contract
      value converges to it geometrically: `m_t − r = (1 − λ)^t (m_0 − r)`, so effort converges to the effort the
      true payoff warrants.

Not claimed: a within-period fixed point where `m` equals an equilibrium valuation of the unit (OPEN; it needs a
fixed-point argument through the stage-490 price map); convergence under random payoffs (on paper: with i.i.d.
states and constant λ, `m_t` is an exponentially weighted average and its mean converges to the expected payoff;
not formalised); learning rules other than this one.
Status: PROVED ON PAPER, Lean draft not yet compiled. -/
noncomputable section
open scoped BigOperators
open scoped Classical
open Set

namespace EffortLearning
open OverlapUniqueness OverlapHeteroExistence EndogenousCycle FullCycle InstalledCapital JointLoop
  PooledLoop

variable {Sx J Hh : Type*} [Fintype Sx] [Fintype J] [Fintype Hh]

/-- State: savings, installed holdings, contract values. -/
abbrev St (Hh J : Type*) := (Hh → ℝ) × (Hh → J → ℝ) × (J → ℝ)

/-- A family of setups that uses the state's contract values. -/
def Consistent (P : (J → ℝ) → (J → ℝ) → Setup Sx J Hh) : Prop :=
  ∀ X m, (∀ j, 0 < m j) → (P X m).m = m

/-- The learning update. -/
def upd (lr m r : J → ℝ) (j : J) : ℝ := (1 - lr j) * m j + lr j * r j

/-- One period. -/
def MStep (P : (J → ℝ) → (J → ℝ) → Setup Sx J Hh) (d lr : J → ℝ) (p : St Hh J) (s : Sx)
    (p' : St Hh J) : Prop :=
  PStep (fun X => P X p.2.2) d (p.1, p.2.1) s (p'.1, p'.2.1) ∧
    ∀ j, p'.2.2 j = upd lr p.2.2 (fun i => (P (Xc p.2.1) p.2.2).E.R s i) j

/-- (i) A next state exists. -/
theorem mstep_exists [Nonempty Hh] (P : (J → ℝ) → (J → ℝ) → Setup Sx J Hh) (d lr : J → ℝ)
    {p : St Hh J} (hS : ∀ h, 0 < p.1 h) (s : Sx) : ∃ p', MStep P d lr p s p' := by
  obtain ⟨⟨a, b⟩, hab⟩ := pstep_exists (fun X => P X p.2.2) d (p := (p.1, p.2.1)) hS s
  exact ⟨(a, b, fun j => upd lr p.2.2 (fun i => (P (Xc p.2.1) p.2.2).E.R s i) j), hab,
    fun _ => rfl⟩

/-- (i) Positivity is preserved. -/
theorem mstep_pos [Nonempty Hh] {P : (J → ℝ) → (J → ℝ) → Setup Sx J Hh} {d lr : J → ℝ}
    (hd1 : ∀ j, d j ≤ 1) (hl0 : ∀ j, 0 ≤ lr j) (hl1 : ∀ j, lr j < 1) {p p' : St Hh J} {s : Sx}
    (hH : ∀ h j, 0 ≤ p.2.1 h j) (hm : ∀ j, 0 < p.2.2 j) (hs : MStep P d lr p s p') :
    (∀ h, 0 < p'.1 h) ∧ (∀ h j, 0 ≤ p'.2.1 h j) ∧ ∀ j, 0 < p'.2.2 j := by
  obtain ⟨h1, h2⟩ := hs
  obtain ⟨a, b⟩ := pstep_pos (P := fun X => P X p.2.2) hd1 (p := (p.1, p.2.1))
    (p' := (p'.1, p'.2.1)) hH h1
  refine ⟨a, b, fun j => ?_⟩
  rw [h2 j]
  unfold upd
  have h3 := (P (Xc p.2.1) p.2.2).E.hR s j
  have h4 := mul_pos (sub_pos.2 (hl1 j)) (hm j)
  have h5 := mul_nonneg (hl0 j) h3
  linarith

/-- (i) The next state is unique. -/
theorem mstep_unique {P : (J → ℝ) → (J → ℝ) → Setup Sx J Hh} {d lr : J → ℝ} {p : St Hh J}
    (hS : ∀ h, 0 < p.1 h) {s : Sx} {p1 p2 : St Hh J} (h1 : MStep P d lr p s p1)
    (h2 : MStep P d lr p s p2) : p1 = p2 := by
  rcases p1 with ⟨x1, y1, z1⟩
  rcases p2 with ⟨x2, y2, z2⟩
  obtain ⟨a1, b1⟩ := h1
  obtain ⟨a2, b2⟩ := h2
  have h := pstep_unique (P := fun X => P X p.2.2) (p := (p.1, p.2.1)) hS a1 a2
  simp only [Prod.mk.injEq] at h
  have hz : z1 = z2 := funext fun j => (b1 j).trans (b2 j).symm
  simp only [Prod.mk.injEq]
  exact ⟨h.1, h.2, hz⟩

/-- Admissible states. -/
abbrev AdmM (Hh J : Type*) :=
  {p : St Hh J // (∀ h, 0 < p.1 h) ∧ (∀ h j, 0 ≤ p.2.1 h j) ∧ ∀ j, 0 < p.2.2 j}

/-- (i) Exactly one path for every sequence of states. -/
theorem mpath_exists_unique [Nonempty Hh] {P : (J → ℝ) → (J → ℝ) → Setup Sx J Hh}
    {d lr : J → ℝ} (hd1 : ∀ j, d j ≤ 1) (hl0 : ∀ j, 0 ≤ lr j) (hl1 : ∀ j, lr j < 1)
    {p0 : St Hh J} (hp0 : (∀ h, 0 < p0.1 h) ∧ (∀ h j, 0 ≤ p0.2.1 h j) ∧ ∀ j, 0 < p0.2.2 j)
    (ω : ℕ → Sx) :
    ∃ Pa : ℕ → St Hh J, (Pa 0 = p0 ∧ ∀ t, MStep P d lr (Pa t) (ω t) (Pa (t + 1))) ∧
      (∀ t, (∀ h, 0 < (Pa t).1 h) ∧ (∀ h j, 0 ≤ (Pa t).2.1 h j) ∧ ∀ j, 0 < (Pa t).2.2 j) ∧
      ∀ Qa : ℕ → St Hh J,
        (Qa 0 = p0 ∧ ∀ t, MStep P d lr (Qa t) (ω t) (Qa (t + 1))) → Qa = Pa := by
  choose f hf using fun (p : AdmM Hh J) (s : Sx) => mstep_exists P d lr p.2.1 s
  let g : ℕ → AdmM Hh J := fun t =>
    Nat.rec ⟨p0, hp0⟩
      (fun n p => ⟨f p (ω n), mstep_pos hd1 hl0 hl1 p.2.2.1 p.2.2.2 (hf p (ω n))⟩) t
  have hstep : ∀ t, MStep P d lr (g t).1 (ω t) (g (t + 1)).1 := fun t => hf (g t) (ω t)
  refine ⟨fun t => (g t).1, ⟨rfl, hstep⟩, fun t => (g t).2, fun Qa hQ => ?_⟩
  funext t
  induction t with
  | zero => exact hQ.1
  | succ n ih =>
      have h1 := hQ.2 n
      rw [ih] at h1
      exact mstep_unique (g n).2.1 h1 (hstep n)

/-- (ii) The update stays between bounds that contain both the old value and the observation. -/
theorem upd_mem {lr m r lo hi : ℝ} (hl0 : 0 ≤ lr) (hl1 : lr ≤ 1) (hm : lo ≤ m ∧ m ≤ hi)
    (hr : lo ≤ r ∧ r ≤ hi) : lo ≤ (1 - lr) * m + lr * r ∧ (1 - lr) * m + lr * r ≤ hi := by
  constructor
  · nlinarith [mul_nonneg (sub_nonneg.2 hl1) (sub_nonneg.2 hm.1), mul_nonneg hl0 (sub_nonneg.2 hr.1)]
  · nlinarith [mul_nonneg (sub_nonneg.2 hl1) (sub_nonneg.2 hm.2), mul_nonneg hl0 (sub_nonneg.2 hr.2)]

/-- (ii) Contract values stay within the range of realised unit payoffs. -/
theorem learn_bounded {P : (J → ℝ) → (J → ℝ) → Setup Sx J Hh} {d lr : J → ℝ}
    (hl0 : ∀ j, 0 ≤ lr j) (hl1 : ∀ j, lr j < 1) {ω : ℕ → Sx} {Pa : ℕ → St Hh J}
    (hstep : ∀ t, MStep P d lr (Pa t) (ω t) (Pa (t + 1))) {j : J} {lo hi : ℝ}
    (hR : ∀ X m s, lo ≤ (P X m).E.R s j ∧ (P X m).E.R s j ≤ hi)
    (h0 : lo ≤ (Pa 0).2.2 j ∧ (Pa 0).2.2 j ≤ hi) (t : ℕ) :
    lo ≤ (Pa t).2.2 j ∧ (Pa t).2.2 j ≤ hi := by
  induction t with
  | zero => exact h0
  | succ n ih =>
      rw [(hstep n).2 j]
      exact upd_mem (hl0 j) (hl1 j).le ih (hR _ _ _)

/-- (iii) With a state-independent unit payoff, the contract value converges geometrically. -/
theorem learn_geometric {P : (J → ℝ) → (J → ℝ) → Setup Sx J Hh} {d lr : J → ℝ}
    {ω : ℕ → Sx} {Pa : ℕ → St Hh J} (hstep : ∀ t, MStep P d lr (Pa t) (ω t) (Pa (t + 1)))
    {j : J} {r : ℝ} (hR : ∀ X m s, (P X m).E.R s j = r) (t : ℕ) :
    (Pa t).2.2 j - r = (1 - lr j) ^ t * ((Pa 0).2.2 j - r) := by
  induction t with
  | zero => simp
  | succ n ih =>
      rw [(hstep n).2 j]
      simp only [upd, hR]
      rw [pow_succ]
      linear_combination (1 - lr j) * ih

end EffortLearning

end

#print axioms EffortLearning.mpath_exists_unique
#print axioms EffortLearning.learn_bounded
#print axioms EffortLearning.learn_geometric
