import PooledLoop

/-! Stage 682 (draft): the menu of projects is determined by the loop.

In stages 507–681 the set of projects `J` is fixed. Here the projects open at a date are a function of installed
capacity: `Av X ⊆ J`. The date's setup is `P X`, a stage-507 setup on the projects in `Av X` only. The period is
stage 680's (effort, financing, votes, claims and income pools with installed output, saving) on that menu, with
installed holdings of open projects carried in.

- Entry: a project opens when installed capacity makes it available (any rule `Av`; the spillover rule `spill`
  opens `j` once know-how `Σ_i w i j X_i` reaches the threshold `thr j`, and a base menu `B0` is always open).
- Exit: a project that is not open at the date earns nothing in it and its installed units are written off
  (`H' h j = 0`). Open projects follow `H' = (1 − d)(H + u)`.

(i)   `estep_exists`, `estep_pos`, `estep_unique`, `epath_exists_unique`: exactly one path of savings and installed
      holdings for every sequence of states, the menu changing along it.
(ii)  `exit_writeoff`: closed projects carry no installed units into the next date.
(iii) `spill_base`, `spill_mono`, `spill_entry`: under the spillover rule the base menu is always open, the menu
      grows when capacity grows, and a project opens as soon as know-how reaches its threshold.

So which projects exist next date is decided by this date's financing (through installed capacity), not supplied
from outside.
Not claimed: resale or salvage of written-off units (failure-priced wind-down with recovery is 683); projects
opening because of prices rather than capacity; a menu that never shrinks (capacity can fall through depreciation,
and then projects can close).
Status: PROVED ON PAPER, Lean draft not yet compiled. -/
noncomputable section
open scoped BigOperators
open scoped Classical
open Set

namespace EndogenousMenu
open OverlapUniqueness OverlapHeteroExistence EndogenousCycle FullCycle InstalledCapital JointLoop
  PooledLoop

variable {Sx J Hh : Type*} [Fintype Sx] [Fintype J] [Fintype Hh]

/-- Holdings restricted to a menu. -/
def res (A : Finset J) (H : Hh → J → ℝ) : Hh → A → ℝ := fun h i => H h i.1

/-- Extension by zero off the menu. -/
def ext (A : Finset J) (v : A → ℝ) (j : J) : ℝ := if hj : j ∈ A then v ⟨j, hj⟩ else 0

/-- One period. -/
def EStep (Av : (J → ℝ) → Finset J) (P : ∀ X : J → ℝ, Setup Sx (Av X) Hh) (d : J → ℝ)
    (p : (Hh → ℝ) × (Hh → J → ℝ)) (s : Sx) (p' : (Hh → ℝ) × (Hh → J → ℝ)) : Prop :=
  ∃ HA : Hh → Av (Xc p.2) → ℝ,
    PStep (fun _ => P (Xc p.2)) (fun i => d i.1) (p.1, res (Av (Xc p.2)) p.2) s (p'.1, HA) ∧
      p'.2 = fun h => ext (Av (Xc p.2)) (HA h)

variable {Av : (J → ℝ) → Finset J}

omit [Fintype J] in
/-- (i) A next state exists. -/
theorem estep_exists [Nonempty Hh] (P : ∀ X : J → ℝ, Setup Sx (Av X) Hh) (d : J → ℝ)
    {p : (Hh → ℝ) × (Hh → J → ℝ)} (hS : ∀ h, 0 < p.1 h) (s : Sx) :
    ∃ p', EStep Av P d p s p' := by
  obtain ⟨⟨a, b⟩, hab⟩ := pstep_exists (fun _ => P (Xc p.2)) (fun i => d i.1)
    (p := (p.1, res (Av (Xc p.2)) p.2)) hS s
  exact ⟨(a, fun h => ext (Av (Xc p.2)) (b h)), b, hab, rfl⟩

omit [Fintype J] in
/-- (i) Positivity is preserved. -/
theorem estep_pos [Nonempty Hh] {P : ∀ X : J → ℝ, Setup Sx (Av X) Hh} {d : J → ℝ}
    (hd1 : ∀ j, d j ≤ 1) {p p' : (Hh → ℝ) × (Hh → J → ℝ)} {s : Sx} (hH : ∀ h j, 0 ≤ p.2 h j)
    (hs : EStep Av P d p s p') : (∀ h, 0 < p'.1 h) ∧ ∀ h j, 0 ≤ p'.2 h j := by
  obtain ⟨HA, h1, h2⟩ := hs
  obtain ⟨a, b⟩ := pstep_pos (P := fun _ => P (Xc p.2)) (d := fun i => d i.1)
    (fun i => hd1 i.1) (p := (p.1, res (Av (Xc p.2)) p.2)) (p' := (p'.1, HA))
    (fun h i => hH h i.1) h1
  refine ⟨a, fun h j => ?_⟩
  simp only [h2, ext]
  split_ifs with hj
  · exact b h ⟨j, hj⟩
  · exact le_rfl

omit [Fintype J] in
/-- (i) The next state is unique. -/
theorem estep_unique {P : ∀ X : J → ℝ, Setup Sx (Av X) Hh} {d : J → ℝ}
    {p : (Hh → ℝ) × (Hh → J → ℝ)} (hS : ∀ h, 0 < p.1 h) {s : Sx}
    {p1 p2 : (Hh → ℝ) × (Hh → J → ℝ)} (h1 : EStep Av P d p s p1) (h2 : EStep Av P d p s p2) :
    p1 = p2 := by
  obtain ⟨HA1, a1, b1⟩ := h1
  obtain ⟨HA2, a2, b2⟩ := h2
  have h := pstep_unique (P := fun _ => P (Xc p.2)) (p := (p.1, res (Av (Xc p.2)) p.2)) hS a1 a2
  simp only [Prod.mk.injEq] at h
  exact Prod.ext h.1 (by rw [b1, b2, h.2])

omit [Fintype J] in
/-- (i) Exactly one path for every sequence of states. -/
theorem epath_exists_unique [Nonempty Hh] {P : ∀ X : J → ℝ, Setup Sx (Av X) Hh} {d : J → ℝ}
    (hd1 : ∀ j, d j ≤ 1)
    {p0 : (Hh → ℝ) × (Hh → J → ℝ)} (hp0 : (∀ h, 0 < p0.1 h) ∧ ∀ h j, 0 ≤ p0.2 h j)
    (ω : ℕ → Sx) :
    ∃ Pa : ℕ → (Hh → ℝ) × (Hh → J → ℝ), (Pa 0 = p0 ∧ ∀ t, EStep Av P d (Pa t) (ω t) (Pa (t + 1))) ∧
      (∀ t, (∀ h, 0 < (Pa t).1 h) ∧ ∀ h j, 0 ≤ (Pa t).2 h j) ∧
      ∀ Qa : ℕ → (Hh → ℝ) × (Hh → J → ℝ),
        (Qa 0 = p0 ∧ ∀ t, EStep Av P d (Qa t) (ω t) (Qa (t + 1))) → Qa = Pa := by
  choose f hf using fun (p : Adm Hh J) (s : Sx) => estep_exists P d p.2.1 s
  let g : ℕ → Adm Hh J := fun t =>
    Nat.rec ⟨p0, hp0⟩ (fun n p => ⟨f p (ω n), estep_pos hd1 p.2.2 (hf p (ω n))⟩) t
  have hstep : ∀ t, EStep Av P d (g t).1 (ω t) (g (t + 1)).1 := fun t => hf (g t) (ω t)
  refine ⟨fun t => (g t).1, ⟨rfl, hstep⟩, fun t => (g t).2, fun Qa hQ => ?_⟩
  funext t
  induction t with
  | zero => exact hQ.1
  | succ n ih =>
      have h1 := hQ.2 n
      rw [ih] at h1
      exact estep_unique (g n).2.1 h1 (hstep n)

omit [Fintype J] in
/-- (ii) Closed projects carry no installed units forward. -/
theorem exit_writeoff {P : ∀ X : J → ℝ, Setup Sx (Av X) Hh} {d : J → ℝ}
    {p p' : (Hh → ℝ) × (Hh → J → ℝ)} {s : Sx} (hs : EStep Av P d p s p') {j : J}
    (hj : j ∉ Av (Xc p.2)) (h : Hh) : p'.2 h j = 0 := by
  obtain ⟨HA, _, h2⟩ := hs
  simp [h2, ext, hj]

/-- The spillover menu. -/
def spill (B0 : Finset J) (w : J → J → ℝ) (thr : J → ℝ) (X : J → ℝ) : Finset J :=
  B0 ∪ Finset.univ.filter fun j => thr j ≤ ∑ i, w i j * X i

/-- (iii) The base menu is always open. -/
theorem spill_base (B0 : Finset J) (w : J → J → ℝ) (thr X : J → ℝ) : B0 ⊆ spill B0 w thr X :=
  Finset.subset_union_left

/-- (iii) More capacity never closes a project. -/
theorem spill_mono {B0 : Finset J} {w : J → J → ℝ} (hw : ∀ i j, 0 ≤ w i j) (thr : J → ℝ)
    {X X' : J → ℝ} (hX : ∀ i, X i ≤ X' i) : spill B0 w thr X ⊆ spill B0 w thr X' := by
  intro j hj
  simp only [spill, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
  rcases hj with h | h
  · exact Or.inl h
  · exact Or.inr (le_trans h (Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hX i) (hw i j)))

/-- (iii) A project opens once know-how reaches its threshold. -/
theorem spill_entry (B0 : Finset J) (w : J → J → ℝ) {thr X : J → ℝ} {j : J}
    (h : thr j ≤ ∑ i, w i j * X i) : j ∈ spill B0 w thr X := by
  simp only [spill, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
  exact Or.inr h

end EndogenousMenu

end

#print axioms EndogenousMenu.epath_exists_unique
#print axioms EndogenousMenu.exit_writeoff
#print axioms EndogenousMenu.spill_mono
