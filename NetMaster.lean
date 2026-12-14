import MasterLoop
import NetVote

/-! Stage 711 (draft): the master loop with net-income votes and a chosen retention rate (A1 + A2 of CLOSE_PLAN).

703 built the master loop on 702's `KStep`, whose control votes compare incomes GROSS of operating cost and outside
claims. 705 built `NStep`, whose votes compare NET incomes, but outside the master loop. Here `NMStep` is 703's step
with `NStep` in place of `KStep`: menu from installed capacity, shocks, failure write-offs, learned contract values,
operating costs, outside claims, reserve, both pools, and control votes on net incomes, in one relation.

The retention rate is no longer a constant: `Lam p ξ s ∈ [0, 1]` may depend on the state (savings, holdings,
reserve, contract values), the shock and the realised state. Any rule of that form fits: a vote (712), a
policy rule, or an optimising choice that depends only on the state.

(i)   `nmstep_exists`, `nmstep_pos`, `nmstep_unique`, `nmpath_exists_unique`: exactly ONE path for every sequence of
      shocks and states.
(ii)  `net_master_accounts`: resources after both pools plus the new reserve = net income plus the old reserve.
(iii) `net_master_failed`, `net_master_closed`: failed and off-menu projects carry no units forward.

Not claimed: retention rules that depend on the CURRENT period's prices or allocation (those are determined inside
the step; a rule `Λ(p, ξ, s)` is fixed before them).
Status: PROVED ON PAPER, Lean draft not yet compiled. 
Update 2026-12-02: partly closed by later stages: ideal retention points (one-period affine payouts; continuation-value concavity still OPEN) (723, 745). The rest stays OPEN.
-/
noncomputable section
open scoped BigOperators
open scoped Classical
open Set

namespace NetMaster
open OverlapUniqueness OverlapHeteroExistence EndogenousCycle InstalledCapital JointLoop PooledLoop
  Reserves OperatingCost OutsideClaims CombinedLoop EndogenousMenu FailureLoop FullCycle NetVote MasterLoop

variable {Sx J Hh Ξ : Type*} [Fintype Sx] [Fintype J] [Fintype Hh]

/-- One date of the master loop with net-income votes and a retention rule. -/
def NMStep (Av : (J → ℝ) → Finset J) (P : ∀ X : J → ℝ, Ξ → (J → ℝ) → Setup Sx (Av X) Hh)
    (oc : ∀ X : J → ℝ, Ξ → Sx → Av X → ℝ) (ω : J → Icc (0 : ℝ) 1) (F : Sx → J → Prop)
    (dS : Sx → J → ℝ) (lr : J → ℝ) (Lam : MSt Hh J → Ξ → Sx → ℝ) (p : MSt Hh J) (ξ : Ξ) (s : Sx)
    (p' : MSt Hh J) : Prop :=
  ∃ HA : Hh → Av (Xc p.2.1) → ℝ,
    NStep (fun _ => P (Xc p.2.1) ξ p.2.2.2) (fun _ => oc (Xc p.2.1) ξ) (fun i => ω i.1)
      (fun i => Dd F dS s i.1) (Lam p ξ s) (p.1, res (Av (Xc p.2.1)) p.2.1, p.2.2.1) s (p'.1, HA, p'.2.2.1) ∧
    p'.2.1 = (fun h => ext (Av (Xc p.2.1)) (HA h)) ∧
    ∀ j, p'.2.2.2 j = EffortLearning.upd lr p.2.2.2 (obs (P (Xc p.2.1) ξ p.2.2.2).E.R p.2.2.2 s) j

variable {Av : (J → ℝ) → Finset J}

omit [Fintype J] in
/-- (i) A next state exists. -/
theorem nmstep_exists [Nonempty Hh] (P : ∀ X : J → ℝ, Ξ → (J → ℝ) → Setup Sx (Av X) Hh)
    (oc : ∀ X : J → ℝ, Ξ → Sx → Av X → ℝ) (ω : J → Icc (0 : ℝ) 1) (F : Sx → J → Prop)
    (dS : Sx → J → ℝ) (lr : J → ℝ) (Lam : MSt Hh J → Ξ → Sx → ℝ) {p : MSt Hh J} (hS : ∀ h, 0 < p.1 h) (ξ : Ξ) (s : Sx) :
    ∃ p', NMStep Av P oc ω F dS lr Lam p ξ s p' := by
  obtain ⟨⟨a, b, c⟩, hk⟩ := nstep_exists (fun _ => P (Xc p.2.1) ξ p.2.2.2) (fun _ => oc (Xc p.2.1) ξ)
    (fun i => ω i.1) (fun i => Dd F dS s i.1) (Lam p ξ s) (p := (p.1, res (Av (Xc p.2.1)) p.2.1, p.2.2.1)) hS s
  exact ⟨(a, fun h => ext (Av (Xc p.2.1)) (b h), c,
    fun j => EffortLearning.upd lr p.2.2.2 (obs (P (Xc p.2.1) ξ p.2.2.2).E.R p.2.2.2 s) j),
    b, hk, rfl, fun _ => rfl⟩

omit [Fintype J] in
/-- (i) Admissibility is preserved. -/
theorem nmstep_pos [Nonempty Hh] {P : ∀ X : J → ℝ, Ξ → (J → ℝ) → Setup Sx (Av X) Hh}
    {oc : ∀ X : J → ℝ, Ξ → Sx → Av X → ℝ} {ω : J → Icc (0 : ℝ) 1} {F : Sx → J → Prop}
    {dS : Sx → J → ℝ} {lr : J → ℝ} {Lam : MSt Hh J → Ξ → Sx → ℝ} (hd1 : ∀ s j, dS s j ≤ 1) (hl0 : ∀ p ξ s, 0 ≤ Lam p ξ s)
    (hl1 : ∀ p ξ s, Lam p ξ s ≤ 1) (hr0 : ∀ j, 0 ≤ lr j) (hr1 : ∀ j, lr j < 1) {p p' : MSt Hh J} {ξ : Ξ} {s : Sx}
    (hp : MOk p) (hs : NMStep Av P oc ω F dS lr Lam p ξ s p') : MOk p' := by
  obtain ⟨HA, hk, hH, hm⟩ := hs
  obtain ⟨hS, hH0, hr, hm0⟩ := hp
  obtain ⟨a, b, c⟩ := nstep_pos (fun i => Dd_le hd1 s i.1) (hl0 p ξ s) (hl1 p ξ s)
    (p := (p.1, res (Av (Xc p.2.1)) p.2.1, p.2.2.1)) ⟨hS, fun h i => hH0 h i.1, hr⟩ hk
  refine ⟨a, fun h j => ?_, c, fun j => ?_⟩
  · rw [hH]; simp only [EndogenousMenu.ext]
    split_ifs with hj
    · exact b h ⟨j, hj⟩
    · exact le_rfl
  · rw [hm j]; unfold EffortLearning.upd
    have h3 := obs_nonneg (P (Xc p.2.1) ξ p.2.2.2).E.hR hm0 s j
    have h4 := mul_pos (sub_pos.2 (hr1 j)) (hm0 j)
    have h5 := mul_nonneg (hr0 j) h3
    linarith

omit [Fintype J] in
/-- (i) The next state is unique. -/
theorem nmstep_unique {P : ∀ X : J → ℝ, Ξ → (J → ℝ) → Setup Sx (Av X) Hh}
    {oc : ∀ X : J → ℝ, Ξ → Sx → Av X → ℝ} {ω : J → Icc (0 : ℝ) 1} {F : Sx → J → Prop}
    {dS : Sx → J → ℝ} {lr : J → ℝ} {Lam : MSt Hh J → Ξ → Sx → ℝ} {p : MSt Hh J} (hS : ∀ h, 0 < p.1 h) {ξ : Ξ} {s : Sx}
    {p1 p2 : MSt Hh J} (h1 : NMStep Av P oc ω F dS lr Lam p ξ s p1)
    (h2 : NMStep Av P oc ω F dS lr Lam p ξ s p2) : p1 = p2 := by
  rcases p1 with ⟨x1, y1, r1, m1⟩
  rcases p2 with ⟨x2, y2, r2, m2⟩
  obtain ⟨HA1, k1, e1, l1⟩ := h1
  obtain ⟨HA2, k2, e2, l2⟩ := h2
  have h := nstep_unique (p := (p.1, res (Av (Xc p.2.1)) p.2.1, p.2.2.1)) hS k1 k2
  simp only [Prod.mk.injEq] at h
  obtain ⟨hx, hHA, hr⟩ := h
  have hy : y1 = y2 := by simp only at e1 e2; rw [e1, e2, hHA]
  have hm : m1 = m2 := funext fun j => (l1 j).trans (l2 j).symm
  simp only [Prod.mk.injEq]
  exact ⟨hx, hy, hr, hm⟩

omit [Fintype J] in
/-- (i) Exactly one path for every sequence of shocks and states. -/
theorem nmpath_exists_unique [Nonempty Hh] {P : ∀ X : J → ℝ, Ξ → (J → ℝ) → Setup Sx (Av X) Hh}
    {oc : ∀ X : J → ℝ, Ξ → Sx → Av X → ℝ} {ω : J → Icc (0 : ℝ) 1} {F : Sx → J → Prop}
    {dS : Sx → J → ℝ} {lr : J → ℝ} {Lam : MSt Hh J → Ξ → Sx → ℝ} (hd1 : ∀ s j, dS s j ≤ 1) (hl0 : ∀ p ξ s, 0 ≤ Lam p ξ s)
    (hl1 : ∀ p ξ s, Lam p ξ s ≤ 1) (hr0 : ∀ j, 0 ≤ lr j) (hr1 : ∀ j, lr j < 1) {p0 : MSt Hh J} (hp0 : MOk p0)
    (ξ : ℕ → Ξ) (σ : ℕ → Sx) :
    ∃ Pa : ℕ → MSt Hh J, (Pa 0 = p0 ∧ ∀ t, NMStep Av P oc ω F dS lr Lam (Pa t) (ξ t) (σ t) (Pa (t + 1))) ∧
      (∀ t, MOk (Pa t)) ∧
      ∀ Qa : ℕ → MSt Hh J,
        (Qa 0 = p0 ∧ ∀ t, NMStep Av P oc ω F dS lr Lam (Qa t) (ξ t) (σ t) (Qa (t + 1))) → Qa = Pa := by
  choose f hf using fun (p : {p : MSt Hh J // MOk p}) (n : ℕ) =>
    nmstep_exists P oc ω F dS lr Lam p.2.1 (ξ n) (σ n)
  let g : ℕ → {p : MSt Hh J // MOk p} := fun t =>
    Nat.rec ⟨p0, hp0⟩ (fun n p => ⟨f p n, nmstep_pos hd1 hl0 hl1 hr0 hr1 p.2 (hf p n)⟩) t
  have hstep : ∀ t, NMStep Av P oc ω F dS lr Lam (g t).1 (ξ t) (σ t) (g (t + 1)).1 := fun t => hf (g t) t
  refine ⟨fun t => (g t).1, ⟨rfl, hstep⟩, fun t => (g t).2, fun Qa hQ => ?_⟩
  funext t
  induction t with
  | zero => exact hQ.1
  | succ n ih =>
      have h1 := hQ.2 n
      rw [ih] at h1
      exact nmstep_unique (g n).2.1 h1 (hstep n)

/-- (ii) The accounts close in every branch. -/
theorem net_master_accounts [Nonempty Hh] {K : Type*} [Fintype K] (Q : Setup Sx K Hh) (c : Sx → K → ℝ)
    (ω : K → Icc (0 : ℝ) 1) (H : Hh → K → ℝ) (q : K → ℝ) (u : Hh → K → ℝ) (lam r : ℝ) (s : Sx) :
    ∑ h, finalN Q c ω H q u lam r h s + rsvN Q c ω H q u lam r s = ∑ h, fincN Q c ω H q u h s + r :=
  balanceN Q c ω H q u lam r s

omit [Fintype J] in
/-- (iii) A failed project carries no units forward. -/
theorem net_master_failed {P : ∀ X : J → ℝ, Ξ → (J → ℝ) → Setup Sx (Av X) Hh}
    {oc : ∀ X : J → ℝ, Ξ → Sx → Av X → ℝ} {ω : J → Icc (0 : ℝ) 1} {F : Sx → J → Prop}
    {dS : Sx → J → ℝ} {lr : J → ℝ} {Lam : MSt Hh J → Ξ → Sx → ℝ} {p p' : MSt Hh J} {ξ : Ξ} {s : Sx}
    (hs : NMStep Av P oc ω F dS lr Lam p ξ s p') {j : J} (hF : F s j) (h : Hh) : p'.2.1 h j = 0 := by
  obtain ⟨HA, ⟨q, u, e, hn, hm, hr⟩, hH, _⟩ := hs
  rw [hH]; simp only [EndogenousMenu.ext]
  split_ifs with hj
  · have hmj := hm h ⟨j, hj⟩; simp only at hmj; rw [hmj]; simp [Dd, hF]
  · rfl

omit [Fintype J] in
/-- (iii) A project off the menu carries no units forward. -/
theorem net_master_closed {P : ∀ X : J → ℝ, Ξ → (J → ℝ) → Setup Sx (Av X) Hh}
    {oc : ∀ X : J → ℝ, Ξ → Sx → Av X → ℝ} {ω : J → Icc (0 : ℝ) 1} {F : Sx → J → Prop}
    {dS : Sx → J → ℝ} {lr : J → ℝ} {Lam : MSt Hh J → Ξ → Sx → ℝ} {p p' : MSt Hh J} {ξ : Ξ} {s : Sx}
    (hs : NMStep Av P oc ω F dS lr Lam p ξ s p') {j : J} (hj : j ∉ Av (Xc p.2.1)) (h : Hh) :
    p'.2.1 h j = 0 := by
  obtain ⟨HA, _, hH, _⟩ := hs
  rw [hH]; simp [EndogenousMenu.ext, hj]

end NetMaster

end

#print axioms NetMaster.nmpath_exists_unique
#print axioms NetMaster.net_master_accounts
#print axioms NetMaster.net_master_failed
