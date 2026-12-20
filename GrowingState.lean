import OwnershipComposition
import UncertainRun

/-! Stage 439: new issuance as a transition of the canonical state, deriving the
stage-435 share law.

Stage 409 fixes the units outstanding `N` in the type of `State`. Here the economy carries its
current units with it (`GState`: units `N`, their positivity and a `State H J N`). This adds a
second transition, `issue`. New units `γ N_j` of each enterprise are allocated: a fraction `lam`
pro rata to current shares and `1 − lam` equally. Units become `(1 + γ) N`. Resources, reserves
and the pool are unchanged, because the cash side of reinvestment is not modeled in this
transition.

(i) `issue` is a valid canonical state: holdings are non-negative, units clear and resources are
    positive.
(ii) `issue_share`: every household's share after issuance is exactly the stage-435 law
     `ShareConvergence.step γ lam n` applied to its share before. The 435 law is thus DERIVED
     from a state transition, not assumed.
(iii) `grow`: alternate the stage-409 market step (with any inputs) and issuance (any rate path
      `γ t ≥ 0`). At every date the 409 equilibrium holds, shares form a distribution and
      resources are positive (`grow_equilibrium`, `grow_invariants`). The share after date `t`
      is the 435 law applied to the post-market share (`grow_share`).
(iv) `grow_path`, `grow_converges`: if the market step leaves holdings unchanged (no secondary
     trade), shares follow the 435 path exactly. With `lam < 1` and `γ t ≥ g0 > 0` they
     converge to `1/n`.

Not proved: the convergence when secondary trading changes holdings each date, and the cash
cost of reinvestment inside this transition. -/
noncomputable section
open scoped BigOperators
open Filter Topology

namespace GrowingState
open CanonicalState

variable {H J S : Type*} [Fintype H] [Fintype J] [Fintype S] [Nonempty H]

structure GState (H J : Type*) [Fintype H] [Fintype J] where
  N : J → ℝ
  hN : ∀ j, 0 < N j
  s : State H J N

def sh (g : GState H J) (j : J) (i : H) : ℝ :=
  CycleGovernance.share (g.N j) (fun i => g.s.ownership i j) i

def alloc (γ lam : ℝ) (g : GState H J) (i : H) (j : J) : ℝ :=
  γ * g.N j * (lam * sh g j i + (1 - lam) / Fintype.card H)

theorem alloc_nonneg {γ lam : ℝ} (hγ : 0 ≤ γ) (hl0 : 0 ≤ lam) (hl1 : lam ≤ 1)
    (g : GState H J) (i : H) (j : J) : 0 ≤ alloc γ lam g i j := by
  have hs := (shares_distribution g.hN g.s j).1 i
  have hn : (0 : ℝ) < Fintype.card H := Nat.cast_pos.2 Fintype.card_pos
  unfold alloc sh
  have : 0 ≤ (1 - lam) / (Fintype.card H : ℝ) := div_nonneg (by linarith) hn.le
  have := mul_nonneg hγ (g.hN j).le
  positivity

theorem alloc_sum (γ lam : ℝ) (g : GState H J) (j : J) :
    ∑ i, alloc γ lam g i j = γ * g.N j := by
  have hs := (shares_distribution g.hN g.s j).2
  have hn : (0 : ℝ) < Fintype.card H := Nat.cast_pos.2 Fintype.card_pos
  unfold alloc
  rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum]
  simp only [sh] at *
  rw [hs, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  field_simp
  ring

/-- New issuance as a canonical-state transition. -/
def issue (γ lam : ℝ) (hγ : 0 ≤ γ) (hl0 : 0 ≤ lam) (hl1 : lam ≤ 1) (g : GState H J) :
    GState H J where
  N := fun j => (1 + γ) * g.N j
  hN := fun j => mul_pos (by linarith) (g.hN j)
  s :=
    { resources := g.s.resources
      ownership := fun i j => g.s.ownership i j + alloc γ lam g i j
      admissible :=
        ⟨g.s.admissible.e_pos,
          fun i j => add_nonneg (g.s.admissible.a0_nonneg i j) (alloc_nonneg hγ hl0 hl1 g i j),
          fun j => by
            rw [Finset.sum_add_distrib, g.s.admissible.clears j, alloc_sum]
            ring⟩
      reserve := g.s.reserve
      reserve_nonneg := g.s.reserve_nonneg
      pool := g.s.pool
      pool_nonneg := g.s.pool_nonneg }

/-- (ii) Issuance produces exactly the stage-435 share law. -/
theorem issue_share {γ lam : ℝ} (hγ : 0 ≤ γ) (hl0 : 0 ≤ lam) (hl1 : lam ≤ 1)
    (g : GState H J) (j : J) (i : H) :
    sh (issue γ lam hγ hl0 hl1 g) j i
      = ShareConvergence.step γ lam (Fintype.card H) (sh g j i) := by
  have hn : (Fintype.card H : ℝ) ≠ 0 := (Nat.cast_pos.2 Fintype.card_pos).ne'
  have hN := (g.hN j).ne'
  have h1 : (1 + γ) ≠ 0 := by linarith
  simp only [sh, issue, alloc, CycleGovernance.share, ShareConvergence.step]
  field_simp

/-- The stage-409 market step on a growing state. -/
def mstep (x : Inputs H J S) (g : GState H J) : GState H J := ⟨g.N, g.hN, step g.hN x g.s⟩

/-- Alternate market step and issuance. -/
def grow (γ : ℕ → ℝ) (hγ : ∀ t, 0 ≤ γ t) (lam : ℝ) (hl0 : 0 ≤ lam) (hl1 : lam ≤ 1)
    (x : ℕ → Inputs H J S) (g0 : GState H J) : ℕ → GState H J
  | 0 => g0
  | t + 1 => issue (γ t) lam (hγ t) hl0 hl1 (mstep (x t) (grow γ hγ lam hl0 hl1 x g0 t))

variable (γ : ℕ → ℝ) (hγ : ∀ t, 0 ≤ γ t) (lam : ℝ) (hl0 : 0 ≤ lam) (hl1 : lam ≤ 1)
  (x : ℕ → Inputs H J S) (g0 : GState H J)

theorem grow_equilibrium (t : ℕ) :
    let g := grow γ hγ lam hl0 hl1 x g0 t
    OwnershipPositive.IsEquilibrium (x t).data g.s.resources g.s.ownership g.N
      (market g.hN (x t) g.s).1 (market g.hN (x t) g.s).2.1 (market g.hN (x t) g.s).2.2 :=
  step_equilibrium _ (x t) _

theorem grow_invariants (t : ℕ) :
    (∀ j, ∑ i, sh (grow γ hγ lam hl0 hl1 x g0 t) j i = 1) ∧
      ∀ i, 0 < (grow γ hγ lam hl0 hl1 x g0 t).s.resources i :=
  ⟨fun j => (shares_distribution (grow γ hγ lam hl0 hl1 x g0 t).hN _ j).2,
    (grow γ hγ lam hl0 hl1 x g0 t).s.admissible.e_pos⟩

theorem grow_units (t : ℕ) (j : J) :
    (grow γ hγ lam hl0 hl1 x g0 (t + 1)).N j = (1 + γ t) * (grow γ hγ lam hl0 hl1 x g0 t).N j :=
  rfl

theorem grow_share (t : ℕ) (j : J) (i : H) :
    sh (grow γ hγ lam hl0 hl1 x g0 (t + 1)) j i
      = ShareConvergence.step (γ t) lam (Fintype.card H)
          (sh (mstep (x t) (grow γ hγ lam hl0 hl1 x g0 t)) j i) :=
  issue_share (hγ t) hl0 hl1 _ j i

/-- (iv) Without secondary trade, shares follow the stage-435 path exactly. -/
theorem grow_path (j : J) (i : H)
    (hnt : ∀ t, (market (grow γ hγ lam hl0 hl1 x g0 t).hN (x t)
      (grow γ hγ lam hl0 hl1 x g0 t).s).2.2 = (grow γ hγ lam hl0 hl1 x g0 t).s.ownership) :
    ∀ t, sh (grow γ hγ lam hl0 hl1 x g0 t) j i
      = ShareConvergence.path γ lam (Fintype.card H) (sh g0 j i) t
  | 0 => rfl
  | t + 1 => by
    rw [grow_share]
    show _ = ShareConvergence.step (γ t) lam (Fintype.card H)
      (ShareConvergence.path γ lam (Fintype.card H) (sh g0 j i) t)
    rw [← grow_path j i hnt t]
    congr 1
    simp only [sh, mstep, step_ownership, hnt t]

theorem grow_converges (j : J) (i : H)
    (hnt : ∀ t, (market (grow γ hγ lam hl0 hl1 x g0 t).hN (x t)
      (grow γ hγ lam hl0 hl1 x g0 t).s).2.2 = (grow γ hγ lam hl0 hl1 x g0 t).s.ownership)
    {g0' : ℝ} (hg0 : 0 < g0') (hg : ∀ t, g0' ≤ γ t) (hlt : lam < 1) :
    Tendsto (fun t => sh (grow γ hγ lam hl0 hl1 x g0 t) j i) atTop
      (𝓝 (1 / Fintype.card H)) := by
  have hn : (Fintype.card H : ℝ) ≠ 0 := (Nat.cast_pos.2 Fintype.card_pos).ne'
  have e : (fun t => sh (grow γ hγ lam hl0 hl1 x g0 t) j i)
      = ShareConvergence.path γ lam (Fintype.card H) (sh g0 j i) :=
    funext (grow_path γ hγ lam hl0 hl1 x g0 j i hnt)
  rw [e]
  exact ShareConvergence.converges γ hg0 hg hl0 hlt hn


/-- Shared concrete growing state for Stages 439--449: the Stage 427 model
carrying its `6` units. -/
def stage439GState : GState (Fin 2) Unit where
  N := fun _ : Unit => (6 : ℝ)
  hN := fun _ : Unit => by norm_num
  s := UncertainRun.stage427State

/-- Witness (Stage 439): `issue_share` on the shared model with issuance
rate `γ = 1` and mixed rule `lam = 1 / 2`: household `0`'s share after
issuance is the Stage 435 law applied to its initial share `1 / 2`. -/
theorem stage439_witness_issue_share :
    sh (issue (1 : ℝ) ((1 : ℝ) / 2) (by norm_num) (by norm_num) (by norm_num)
        stage439GState) () 0 =
      ShareConvergence.step (1 : ℝ) ((1 : ℝ) / 2) (Fintype.card (Fin 2))
        (sh stage439GState () 0) ∧
      sh stage439GState () 0 = 1 / 2 := by
  refine ⟨issue_share (by norm_num) (by norm_num) (by norm_num) stage439GState () 0,
    ?_⟩
  norm_num [sh, stage439GState, UncertainRun.stage427State, CycleGovernance.share]

/-- NEGATIVE (Stage 439): dropping the named hypothesis `hγ` (`0 ≤ γ`) of
`alloc_nonneg` in the same model: with `γ = -2` and `lam = 1 / 2`
household `0`'s allocation is `-6`, not nonnegative. -/
theorem stage439_negative_drop_gamma_nonneg :
    ¬ (0 : ℝ) ≤ alloc (-2 : ℝ) ((1 : ℝ) / 2) stage439GState 0 () := by
  norm_num [alloc, sh, stage439GState, UncertainRun.stage427State,
    CycleGovernance.share]

end GrowingState

#print axioms GrowingState.alloc_sum
#print axioms GrowingState.issue_share
#print axioms GrowingState.grow_equilibrium
#print axioms GrowingState.grow_invariants
#print axioms GrowingState.grow_units
#print axioms GrowingState.grow_share
#print axioms GrowingState.grow_path
#print axioms GrowingState.grow_converges
#print axioms GrowingState.stage439_witness_issue_share
#print axioms GrowingState.stage439_negative_drop_gamma_nonneg
