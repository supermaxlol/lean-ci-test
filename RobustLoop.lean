import EndogenousMenu
import FailureLoop

/-! Stage 685 (draft): shocks, disputed claims and failure together in the loop.

Stages 680–683 each add one feature. Here they run together, and the accounts are checked in every branch.

At date `t` an aggregate shock `ξ_t` is known before trading (technology, contract values, claims and adjudication
rules, alternative designs and patience may all change with it: the setup is `P X ξ`), then the state `s_t` is
realised. In state `s`:
- the menu is `Av X` (682); the period is 680's on that menu: effort, financing, control votes, owners' payoffs net
  of ADJUDICATED project claims (disputes are settled by the setup's `φ`, which may depend on `ξ` and `s`), private
  losses with ADJUDICATED pool claims (`d`), the claims pool and the voted income pool, installed output included;
- failed projects (`F s j`) are wound down entirely (683), others depreciate at `dS s j`.

(i)   `rpath_exists_unique`: exactly one path of savings and installed holdings for every sequence of shocks and
      states.
(ii)  `branch_accounts`: in every branch (any shock, state, failure pattern and adjudication outcome) resources
      after both pools are positive, the pools only redistribute (total after = total before), no allowed claim is
      overpaid, and the claims pool never pays out more than it collected.
(iii) `rfailed_removed`: a failed project carries no installed units forward, open or not.
(iv)  `rexit`: a closed project carries no installed units forward.

So the loop stays well defined and its accounts balance under shocks, disputes and failure at once.
Not claimed: joint failure of every project in a state (excluded by `hcov`, as in 683); filing, delay and cost of
disputes (as in 502); shocks that are not known before trading other than through the state `s`.
Status: PROVED ON PAPER, Lean draft not yet compiled. -/
noncomputable section
open scoped BigOperators
open scoped Classical
open Set

namespace RobustLoop
open OverlapUniqueness OverlapHeteroExistence EndogenousCycle ClaimsCycle FullCycle InstalledCapital
  JointLoop PooledLoop EndogenousMenu FailureLoop

variable {Sx J Hh Ξ : Type*} [Fintype Sx] [Fintype J] [Fintype Hh]

variable {Av : (J → ℝ) → Finset J}

/-- One period under shock `ξ` and state `s`. -/
def RStep (Av : (J → ℝ) → Finset J) (P : ∀ X : J → ℝ, Ξ → Setup Sx (Av X) Hh)
    (F : Sx → J → Prop) (dS : Sx → J → ℝ) (p : (Hh → ℝ) × (Hh → J → ℝ)) (ξ : Ξ) (s : Sx)
    (p' : (Hh → ℝ) × (Hh → J → ℝ)) : Prop :=
  EStep Av (fun X => P X ξ) (Dd F dS s) p s p'

omit [Fintype J] in
/-- (i) Exactly one path for every sequence of shocks and states. -/
theorem rpath_exists_unique [Nonempty Hh] {P : ∀ X : J → ℝ, Ξ → Setup Sx (Av X) Hh}
    {F : Sx → J → Prop} {dS : Sx → J → ℝ} (hd1 : ∀ s j, dS s j ≤ 1)
    {p0 : (Hh → ℝ) × (Hh → J → ℝ)} (hp0 : (∀ h, 0 < p0.1 h) ∧ ∀ h j, 0 ≤ p0.2 h j)
    (ξ : ℕ → Ξ) (ω : ℕ → Sx) :
    ∃ Pa : ℕ → (Hh → ℝ) × (Hh → J → ℝ),
      (Pa 0 = p0 ∧ ∀ t, RStep Av P F dS (Pa t) (ξ t) (ω t) (Pa (t + 1))) ∧
      (∀ t, (∀ h, 0 < (Pa t).1 h) ∧ ∀ h j, 0 ≤ (Pa t).2 h j) ∧
      ∀ Qa : ℕ → (Hh → ℝ) × (Hh → J → ℝ),
        (Qa 0 = p0 ∧ ∀ t, RStep Av P F dS (Qa t) (ξ t) (ω t) (Qa (t + 1))) → Qa = Pa := by
  choose f hf using fun (p : Adm Hh J) (n : ℕ) =>
    estep_exists (fun X => P X (ξ n)) (Dd F dS (ω n)) p.2.1 (ω n)
  let g : ℕ → Adm Hh J := fun t =>
    Nat.rec ⟨p0, hp0⟩ (fun n p => ⟨f p n, estep_pos (Dd_le hd1 (ω n)) p.2.2 (hf p n)⟩) t
  have hstep : ∀ t, RStep Av P F dS (g t).1 (ξ t) (ω t) (g (t + 1)).1 := fun t => hf (g t) t
  refine ⟨fun t => (g t).1, ⟨rfl, hstep⟩, fun t => (g t).2, fun Qa hQ => ?_⟩
  funext t
  induction t with
  | zero => exact hQ.1
  | succ n ih =>
      have h1 := hQ.2 n
      rw [ih] at h1
      exact estep_unique (g n).2.1 h1 (hstep n)

/-- (ii) The accounts in every branch. -/
theorem branch_accounts {K : Type*} [Fintype K] [Nonempty Hh] {Q : Setup Sx K Hh} {S : Hh → ℝ}
    {H : Hh → K → ℝ} {q : K → ℝ} {u : Hh → K → ℝ} (e : Eqm (eco Q) S q u) (hH : ∀ h k, 0 ≤ H h k)
    (s : Sx) :
    (∀ h, 0 < final2 Q H q u h s) ∧
      ∑ h, final2 Q H q u h s = ∑ h, finc2 Q H q u h s ∧
      (∀ h, frac (ffund2 Q H q u s) (∑ k, fallowed2 Q H q u k s) * fallowed2 Q H q u h s ≤
        fallowed2 Q H q u h s) ∧
      frac (ffund2 Q H q u s) (∑ k, fallowed2 Q H q u k s) * ∑ k, fallowed2 Q H q u k s ≤
        ffund2 Q H q u s :=
  ⟨fun h => final2_pos e hH h s, pools2_balance Q H q u s,
    fun h => mul_le_of_le_one_left (fallowed2_nonneg e hH h s) (frac_le_one (ffund2_nonneg e hH s)),
    pay_le_pool (ffund2_nonneg e hH s)⟩

omit [Fintype J] in
/-- (iii) A failed project carries no installed units forward. -/
theorem rfailed_removed {P : ∀ X : J → ℝ, Ξ → Setup Sx (Av X) Hh} {F : Sx → J → Prop}
    {dS : Sx → J → ℝ} {p p' : (Hh → ℝ) × (Hh → J → ℝ)} {ξ : Ξ} {s : Sx}
    (hs : RStep Av P F dS p ξ s p') {j : J} (hF : F s j) (h : Hh) : p'.2 h j = 0 := by
  obtain ⟨HA, ⟨q, u, e, _, hm⟩, h2⟩ := hs
  simp only [h2, EndogenousMenu.ext]
  split_ifs with hj
  · exact (hm h ⟨j, hj⟩).trans (by simp [Dd, hF])
  · rfl

omit [Fintype J] in
/-- (iv) A closed project carries no installed units forward. -/
theorem rexit {P : ∀ X : J → ℝ, Ξ → Setup Sx (Av X) Hh} {F : Sx → J → Prop}
    {dS : Sx → J → ℝ} {p p' : (Hh → ℝ) × (Hh → J → ℝ)} {ξ : Ξ} {s : Sx}
    (hs : RStep Av P F dS p ξ s p') {j : J} (hj : j ∉ Av (Xc p.2)) (h : Hh) : p'.2 h j = 0 :=
  exit_writeoff hs hj h

end RobustLoop

end

#print axioms RobustLoop.rpath_exists_unique
#print axioms RobustLoop.branch_accounts
#print axioms RobustLoop.rfailed_removed
