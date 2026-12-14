import PooledLoop
import WindDownEmbed

/-! Stage 683 (draft): project failure and wind-down inside the loop, reducing installed capacity.

Stages 649/650 put failure and wind-down inside a single period: a failed project's owners receive its salvage net
of outside claims (`WindDownEmbed.Rf`), claims first, owners last, and stage 602 shows every holder prices failure
states at a premium. But capacity did not fall: in 678–682 installed units only depreciate at a fixed rate. Here a
failure removes the project's capacity from the economy.

Failure is an event `F s j` of the realised state. In state `s`:
- the period runs as in stage 680 (installed output through private losses, claims pool and voted income pool); a
  failed project's units, new and installed, pay the setup's payoff in that state, which with 649's technology
  (`Rf`, `Rf_fail`) is the wind-down value, salvage net of outside claims;
- then every unit of a failed project is wound down: depreciation is `1` for failed projects and `dS s j` otherwise
  (`Dd`).

(i)   `fpath_exists_unique`: exactly one path of savings and installed holdings for every sequence of states, with
      failure in it.
(ii)  `failed_removed`, `failed_capacity_zero`: after a failure the project has no installed units and no capacity.
(iii) `rebuild`: a project with no installed capacity (after failure) is rebuilt only by new financing:
      `X'_j = (1 − d) · (new units)`. So capacity after failure is decided by the next equilibrium, not supplied.
(iv)  `Rf_fail`: with 649's failure technology, the payoff a failed project's units carry into the period's income
      is the wind-down value `windR` (salvage after claims; zero when claims exceed salvage).

Not claimed: what the stage-507 layers (effort scaling, claims net, tilt) do to the wind-down value is 507's own
transform, not re-derived here; joint failure of every project in a state is excluded by `hcov` (storage, 600/601,
is not in this loop); the probability of failure responding to effort or capacity.
Status: PROVED ON PAPER, Lean draft not yet compiled. -/
noncomputable section
open scoped BigOperators
open scoped Classical
open Set

namespace FailureLoop
open OverlapUniqueness OverlapHeteroExistence EndogenousCycle FullCycle InstalledCapital JointLoop
  PooledLoop

variable {Sx J Hh : Type*} [Fintype Sx] [Fintype J] [Fintype Hh]

/-- Depreciation in state `s`: failed projects are wound down entirely. -/
def Dd (F : Sx → J → Prop) (dS : Sx → J → ℝ) (s : Sx) (j : J) : ℝ := if F s j then 1 else dS s j

omit [Fintype Sx] [Fintype J] in
lemma Dd_le {F : Sx → J → Prop} {dS : Sx → J → ℝ} (hd1 : ∀ s j, dS s j ≤ 1) (s : Sx) (j : J) :
    Dd F dS s j ≤ 1 := by
  unfold Dd
  split_ifs
  · exact le_rfl
  · exact hd1 s j

/-- One period with failure. -/
def FStep (P : (J → ℝ) → Setup Sx J Hh) (F : Sx → J → Prop) (dS : Sx → J → ℝ)
    (p : (Hh → ℝ) × (Hh → J → ℝ)) (s : Sx) (p' : (Hh → ℝ) × (Hh → J → ℝ)) : Prop :=
  PStep P (Dd F dS s) p s p'

/-- (i) Exactly one path for every sequence of states. -/
theorem fpath_exists_unique [Nonempty Hh] {P : (J → ℝ) → Setup Sx J Hh} {F : Sx → J → Prop}
    {dS : Sx → J → ℝ} (hd1 : ∀ s j, dS s j ≤ 1)
    {p0 : (Hh → ℝ) × (Hh → J → ℝ)} (hp0 : (∀ h, 0 < p0.1 h) ∧ ∀ h j, 0 ≤ p0.2 h j)
    (ω : ℕ → Sx) :
    ∃ Pa : ℕ → (Hh → ℝ) × (Hh → J → ℝ), (Pa 0 = p0 ∧ ∀ t, FStep P F dS (Pa t) (ω t) (Pa (t + 1))) ∧
      (∀ t, (∀ h, 0 < (Pa t).1 h) ∧ ∀ h j, 0 ≤ (Pa t).2 h j) ∧
      ∀ Qa : ℕ → (Hh → ℝ) × (Hh → J → ℝ),
        (Qa 0 = p0 ∧ ∀ t, FStep P F dS (Qa t) (ω t) (Qa (t + 1))) → Qa = Pa := by
  choose f hf using fun (p : Adm Hh J) (s : Sx) => pstep_exists P (Dd F dS s) p.2.1 s
  let g : ℕ → Adm Hh J := fun t =>
    Nat.rec ⟨p0, hp0⟩
      (fun n p => ⟨f p (ω n), pstep_pos (Dd_le hd1 (ω n)) p.2.2 (hf p (ω n))⟩) t
  have hstep : ∀ t, FStep P F dS (g t).1 (ω t) (g (t + 1)).1 := fun t => hf (g t) (ω t)
  refine ⟨fun t => (g t).1, ⟨rfl, hstep⟩, fun t => (g t).2, fun Qa hQ => ?_⟩
  funext t
  induction t with
  | zero => exact hQ.1
  | succ n ih =>
      have h1 := hQ.2 n
      rw [ih] at h1
      exact pstep_unique (g n).2.1 h1 (hstep n)

/-- (ii) A failed project carries no installed units forward. -/
theorem failed_removed {P : (J → ℝ) → Setup Sx J Hh} {F : Sx → J → Prop} {dS : Sx → J → ℝ}
    {p p' : (Hh → ℝ) × (Hh → J → ℝ)} {s : Sx} (hs : FStep P F dS p s p') {j : J} (hF : F s j)
    (h : Hh) : p'.2 h j = 0 := by
  obtain ⟨q, u, e, _, hm⟩ := hs
  rw [hm h j]
  simp [Dd, hF]

/-- (ii) Its capacity is zero. -/
theorem failed_capacity_zero {P : (J → ℝ) → Setup Sx J Hh} {F : Sx → J → Prop}
    {dS : Sx → J → ℝ} {p p' : (Hh → ℝ) × (Hh → J → ℝ)} {s : Sx} (hs : FStep P F dS p s p')
    {j : J} (hF : F s j) : Xc p'.2 j = 0 :=
  Finset.sum_eq_zero fun h _ => failed_removed hs hF h

/-- (iii) Capacity after failure is rebuilt only by new financing. -/
theorem rebuild {P : (J → ℝ) → Setup Sx J Hh} {F : Sx → J → Prop} {dS : Sx → J → ℝ}
    {p p' : (Hh → ℝ) × (Hh → J → ℝ)} {s : Sx} (hs : FStep P F dS p s p') {j : J}
    (h0 : Xc p.2 j = 0) :
    ∃ q u, Eqm (eco (P (Xc p.2))) p.1 q u ∧ Xc p'.2 j = (1 - Dd F dS s j) * ∑ h, u h j := by
  obtain ⟨q, u, e, _, hm⟩ := hs
  refine ⟨q, u, e, ?_⟩
  rw [capacity_law hm j, h0, zero_add]

omit [Fintype Sx] [Fintype J] in
/-- (iv) With 649's failure technology, a failed project's per-unit payoff is its wind-down value. -/
theorem Rf_fail {I : Type*} [Fintype I] {F : Sx → J → Prop} {ρ a : Sx → J → ℝ}
    {c : Sx → J → I → ℝ} {s : Sx} {j : J} (hF : F s j) :
    WindDownEmbed.Rf F ρ a c s j = WindDownEmbed.windR (a s j) (c s j) := by
  unfold WindDownEmbed.Rf
  rw [ite_eq_left hF]

end FailureLoop

end

#print axioms FailureLoop.fpath_exists_unique
#print axioms FailureLoop.failed_capacity_zero
#print axioms FailureLoop.rebuild
