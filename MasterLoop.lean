import CombinedLoop
import RobustLoop
import EffortLearning

/-! Stage 703 (draft): ONE master loop for the productive economy.

702 put the reserve (689), operating costs (690), installed votes (691) and outside claims (700) into one step.
Here the remaining features join it, so a single step relation `MStep` determines, date by date:

1. which projects are available: the menu `Av X` depends on installed capacity (682; exit writes off, spillover
   entry);
2. which investments households finance: the period equilibrium on that menu (490/680), at prices it determines;
3. capacity and effort: capacity = installed holdings; effort from the contract values `m`, which are a STATE
   variable learned from realised unit payoffs (681);
4. output, revenue and operating costs: installed cash flow under the voted design, net of operating cost with
   shutdown when not covered (690; committed fees = 699 by `oc := f`), and of outside claims `ω` (700);
5. protection contributions and the carried reserve (689);
6. realised losses, payouts and control: claims pool, voted income pool, all units vote (691); failed projects are
   wound down entirely (683), others depreciate;
7. reinvestment: savings and the surviving holdings are the next date's endowment.
A shock `ξ_t` known before trading may change any primitive (685).

State: savings `S`, installed holdings `H`, reserve `r`, contract values `m`. The date's setup is `P X ξ m` on the
menu `Av X`, where `X = Xc H` is installed capacity.

(i)   `mstep_exists`, `mstep_pos`, `mstep_unique`, `mpath_exists_unique`: exactly ONE path of savings, holdings,
      reserve and contract values for every sequence of shocks and states; savings and contract values positive,
      holdings and reserve nonnegative.
(ii)  `master_accounts`: in every branch, resources after both pools plus the new reserve = income (net of
      operating costs and outside claims) plus the old reserve.
(iii) `master_failed`: a failed project carries no units forward; `master_closed`: nor does a project off the
      menu.
(iv)  Joint failure (698): `hcov` is a field of every setup. It is satisfied whenever the menu contains a storage
      asset (`storage_cov`), so every PROJECT may fail in the same state; without storage, by 698 no period
      equilibrium exists, so storage (or some asset paying in every state) is necessary, not a convenience.

Not claimed: the within-period effort fixed point (681; see 704); votes on net-of-cost incomes (705); non-log
households in the master loop (696/706); a selection-free anticipated vote profile (697/707).
Status: PROVED ON PAPER, Lean draft not yet compiled. -/
noncomputable section
open scoped BigOperators
open scoped Classical
open Set

namespace MasterLoop
open OverlapUniqueness OverlapHeteroExistence EndogenousCycle InstalledCapital JointLoop PooledLoop
  Reserves OperatingCost OutsideClaims CombinedLoop EndogenousMenu FailureLoop FullCycle

variable {Sx J Hh Ξ : Type*} [Fintype Sx] [Fintype J] [Fintype Hh]

/-- State: savings, installed holdings, reserve, contract values. -/
abbrev MSt (Hh J : Type*) := (Hh → ℝ) × (Hh → J → ℝ) × ℝ × (J → ℝ)

/-- Realised unit payoff used for learning: the setup's payoff on the menu, the old value off it. -/
def obs {A : Finset J} (R : Sx → A → ℝ) (m : J → ℝ) (s : Sx) (j : J) : ℝ :=
  if hj : j ∈ A then R s ⟨j, hj⟩ else m j

/-- One date of the master loop. -/
def MStep (Av : (J → ℝ) → Finset J) (P : ∀ X : J → ℝ, Ξ → (J → ℝ) → Setup Sx (Av X) Hh)
    (oc : ∀ X : J → ℝ, Ξ → Sx → Av X → ℝ) (ω : J → Icc (0 : ℝ) 1) (F : Sx → J → Prop)
    (dS : Sx → J → ℝ) (lr : J → ℝ) (lam : ℝ) (p : MSt Hh J) (ξ : Ξ) (s : Sx) (p' : MSt Hh J) : Prop :=
  ∃ HA : Hh → Av (Xc p.2.1) → ℝ,
    KStep (fun _ => P (Xc p.2.1) ξ p.2.2.2) (fun _ => oc (Xc p.2.1) ξ) (fun i => ω i.1)
      (fun i => Dd F dS s i.1) lam (p.1, res (Av (Xc p.2.1)) p.2.1, p.2.2.1) s (p'.1, HA, p'.2.2.1) ∧
    p'.2.1 = (fun h => ext (Av (Xc p.2.1)) (HA h)) ∧
    ∀ j, p'.2.2.2 j = EffortLearning.upd lr p.2.2.2 (obs (P (Xc p.2.1) ξ p.2.2.2).E.R p.2.2.2 s) j

/-- Admissible states. -/
def MOk (p : MSt Hh J) : Prop :=
  (∀ h, 0 < p.1 h) ∧ (∀ h j, 0 ≤ p.2.1 h j) ∧ 0 ≤ p.2.2.1 ∧ ∀ j, 0 < p.2.2.2 j

variable {Av : (J → ℝ) → Finset J}

omit [Fintype J] in
/-- (i) A next state exists. -/
theorem mstep_exists [Nonempty Hh] (P : ∀ X : J → ℝ, Ξ → (J → ℝ) → Setup Sx (Av X) Hh)
    (oc : ∀ X : J → ℝ, Ξ → Sx → Av X → ℝ) (ω : J → Icc (0 : ℝ) 1) (F : Sx → J → Prop)
    (dS : Sx → J → ℝ) (lr : J → ℝ) (lam : ℝ) {p : MSt Hh J} (hS : ∀ h, 0 < p.1 h) (ξ : Ξ) (s : Sx) :
    ∃ p', MStep Av P oc ω F dS lr lam p ξ s p' := by
  obtain ⟨⟨a, b, c⟩, hk⟩ := kstep_exists (fun _ => P (Xc p.2.1) ξ p.2.2.2) (fun _ => oc (Xc p.2.1) ξ)
    (fun i => ω i.1) (fun i => Dd F dS s i.1) lam (p := (p.1, res (Av (Xc p.2.1)) p.2.1, p.2.2.1)) hS s
  exact ⟨(a, fun h => ext (Av (Xc p.2.1)) (b h), c,
    fun j => EffortLearning.upd lr p.2.2.2 (obs (P (Xc p.2.1) ξ p.2.2.2).E.R p.2.2.2 s) j),
    b, hk, rfl, fun _ => rfl⟩

omit [Fintype Sx] [Fintype J] in
lemma obs_nonneg {A : Finset J} {R : Sx → A → ℝ} (hR : ∀ s i, 0 ≤ R s i) {m : J → ℝ}
    (hm : ∀ j, 0 < m j) (s : Sx) (j : J) : 0 ≤ obs R m s j := by
  unfold obs; split_ifs
  · exact hR s _
  · exact (hm j).le

omit [Fintype J] in
/-- (i) Admissibility is preserved. -/
theorem mstep_pos [Nonempty Hh] {P : ∀ X : J → ℝ, Ξ → (J → ℝ) → Setup Sx (Av X) Hh}
    {oc : ∀ X : J → ℝ, Ξ → Sx → Av X → ℝ} {ω : J → Icc (0 : ℝ) 1} {F : Sx → J → Prop}
    {dS : Sx → J → ℝ} {lr : J → ℝ} {lam : ℝ} (hd1 : ∀ s j, dS s j ≤ 1) (hl0 : 0 ≤ lam)
    (hl1 : lam ≤ 1) (hr0 : ∀ j, 0 ≤ lr j) (hr1 : ∀ j, lr j < 1) {p p' : MSt Hh J} {ξ : Ξ} {s : Sx}
    (hp : MOk p) (hs : MStep Av P oc ω F dS lr lam p ξ s p') : MOk p' := by
  obtain ⟨HA, hk, hH, hm⟩ := hs
  obtain ⟨hS, hH0, hr, hm0⟩ := hp
  obtain ⟨a, b, c⟩ := kstep_pos (fun i => Dd_le hd1 s i.1) hl0 hl1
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
theorem mstep_unique {P : ∀ X : J → ℝ, Ξ → (J → ℝ) → Setup Sx (Av X) Hh}
    {oc : ∀ X : J → ℝ, Ξ → Sx → Av X → ℝ} {ω : J → Icc (0 : ℝ) 1} {F : Sx → J → Prop}
    {dS : Sx → J → ℝ} {lr : J → ℝ} {lam : ℝ} {p : MSt Hh J} (hS : ∀ h, 0 < p.1 h) {ξ : Ξ} {s : Sx}
    {p1 p2 : MSt Hh J} (h1 : MStep Av P oc ω F dS lr lam p ξ s p1)
    (h2 : MStep Av P oc ω F dS lr lam p ξ s p2) : p1 = p2 := by
  rcases p1 with ⟨x1, y1, r1, m1⟩
  rcases p2 with ⟨x2, y2, r2, m2⟩
  obtain ⟨HA1, k1, e1, l1⟩ := h1
  obtain ⟨HA2, k2, e2, l2⟩ := h2
  have h := kstep_unique (p := (p.1, res (Av (Xc p.2.1)) p.2.1, p.2.2.1)) hS k1 k2
  simp only [Prod.mk.injEq] at h
  obtain ⟨hx, hHA, hr⟩ := h
  have hy : y1 = y2 := by simp only at e1 e2; rw [e1, e2, hHA]
  have hm : m1 = m2 := funext fun j => (l1 j).trans (l2 j).symm
  simp only [Prod.mk.injEq]
  exact ⟨hx, hy, hr, hm⟩

omit [Fintype J] in
/-- (i) Exactly one path for every sequence of shocks and states. -/
theorem mpath_exists_unique [Nonempty Hh] {P : ∀ X : J → ℝ, Ξ → (J → ℝ) → Setup Sx (Av X) Hh}
    {oc : ∀ X : J → ℝ, Ξ → Sx → Av X → ℝ} {ω : J → Icc (0 : ℝ) 1} {F : Sx → J → Prop}
    {dS : Sx → J → ℝ} {lr : J → ℝ} {lam : ℝ} (hd1 : ∀ s j, dS s j ≤ 1) (hl0 : 0 ≤ lam)
    (hl1 : lam ≤ 1) (hr0 : ∀ j, 0 ≤ lr j) (hr1 : ∀ j, lr j < 1) {p0 : MSt Hh J} (hp0 : MOk p0)
    (ξ : ℕ → Ξ) (σ : ℕ → Sx) :
    ∃ Pa : ℕ → MSt Hh J, (Pa 0 = p0 ∧ ∀ t, MStep Av P oc ω F dS lr lam (Pa t) (ξ t) (σ t) (Pa (t + 1))) ∧
      (∀ t, MOk (Pa t)) ∧
      ∀ Qa : ℕ → MSt Hh J,
        (Qa 0 = p0 ∧ ∀ t, MStep Av P oc ω F dS lr lam (Qa t) (ξ t) (σ t) (Qa (t + 1))) → Qa = Pa := by
  choose f hf using fun (p : {p : MSt Hh J // MOk p}) (n : ℕ) =>
    mstep_exists P oc ω F dS lr lam p.2.1 (ξ n) (σ n)
  let g : ℕ → {p : MSt Hh J // MOk p} := fun t =>
    Nat.rec ⟨p0, hp0⟩ (fun n p => ⟨f p n, mstep_pos hd1 hl0 hl1 hr0 hr1 p.2 (hf p n)⟩) t
  have hstep : ∀ t, MStep Av P oc ω F dS lr lam (g t).1 (ξ t) (σ t) (g (t + 1)).1 := fun t => hf (g t) t
  refine ⟨fun t => (g t).1, ⟨rfl, hstep⟩, fun t => (g t).2, fun Qa hQ => ?_⟩
  funext t
  induction t with
  | zero => exact hQ.1
  | succ n ih =>
      have h1 := hQ.2 n
      rw [ih] at h1
      exact mstep_unique (g n).2.1 h1 (hstep n)

/-- (ii) The accounts close in every branch. -/
theorem master_accounts [Nonempty Hh] {K : Type*} [Fintype K] (Q : Setup Sx K Hh) (c : Sx → K → ℝ)
    (ω : K → Icc (0 : ℝ) 1) (H : Hh → K → ℝ) (q : K → ℝ) (u : Hh → K → ℝ) (lam r : ℝ) (s : Sx) :
    ∑ h, finalK Q c ω H q u lam r h s + rsvK Q c ω H q u lam r s = ∑ h, fincK Q c ω H q u h s + r :=
  balanceK Q c ω H q u lam r s

omit [Fintype J] in
/-- (iii) A failed project carries no units forward. -/
theorem master_failed {P : ∀ X : J → ℝ, Ξ → (J → ℝ) → Setup Sx (Av X) Hh}
    {oc : ∀ X : J → ℝ, Ξ → Sx → Av X → ℝ} {ω : J → Icc (0 : ℝ) 1} {F : Sx → J → Prop}
    {dS : Sx → J → ℝ} {lr : J → ℝ} {lam : ℝ} {p p' : MSt Hh J} {ξ : Ξ} {s : Sx}
    (hs : MStep Av P oc ω F dS lr lam p ξ s p') {j : J} (hF : F s j) (h : Hh) : p'.2.1 h j = 0 := by
  obtain ⟨HA, ⟨q, u, e, hn, hm, hr⟩, hH, _⟩ := hs
  rw [hH]; simp only [EndogenousMenu.ext]
  split_ifs with hj
  · have hmj := hm h ⟨j, hj⟩; simp only at hmj; rw [hmj]; simp [Dd, hF]
  · rfl

omit [Fintype J] in
/-- (iii) A project off the menu carries no units forward. -/
theorem master_closed {P : ∀ X : J → ℝ, Ξ → (J → ℝ) → Setup Sx (Av X) Hh}
    {oc : ∀ X : J → ℝ, Ξ → Sx → Av X → ℝ} {ω : J → Icc (0 : ℝ) 1} {F : Sx → J → Prop}
    {dS : Sx → J → ℝ} {lr : J → ℝ} {lam : ℝ} {p p' : MSt Hh J} {ξ : Ξ} {s : Sx}
    (hs : MStep Av P oc ω F dS lr lam p ξ s p') {j : J} (hj : j ∉ Av (Xc p.2.1)) (h : Hh) :
    p'.2.1 h j = 0 := by
  obtain ⟨HA, _, hH, _⟩ := hs
  rw [hH]; simp [EndogenousMenu.ext, hj]

omit [Fintype Sx] in
/-- (iv) A storage asset on the menu gives the covering condition, whatever the projects do. -/
theorem storage_cov {K : Type*} {R : Sx → K → ℝ} (k : K) (hk : ∀ s, R s k = 1) :
    ∀ s, ∃ i, 0 < R s i :=
  fun s => ⟨k, by rw [hk s]; exact one_pos⟩

end MasterLoop

end

#print axioms MasterLoop.mpath_exists_unique
#print axioms MasterLoop.master_accounts
#print axioms MasterLoop.master_failed
