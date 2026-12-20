import GrowingState
import UncertainRun

/-! Stage 440: issuance with its cash side (paid reinvestment).

Stage 439's `issue` allocated new units without moving cash. Here households PAY for their new
units at issue price `p_j ≥ 0`. A household's resources fall by `Σ_j p_j · alloc_ij`, and the
proceeds `p_j · γ N_j` are added to enterprise `j`'s reserve, which is capital retained for
production and loss absorption.

The only extra assumption is affordability: each household can pay for its allocation and keep
positive resources. Then:

(i) `fissue` is a valid canonical state;
(ii) `fissue_share`: shares are exactly the stage-435 law, so payment does not change the
     ownership dynamics;
(iii) `cash_conserved`: what households pay equals what reserves receive. Issuance creates or
      destroys no money; it moves cash from households into enterprise capital.
(iv) `affordable_of_small`: affordability holds whenever each household's resources exceed the
     total value of all new units, a simple sufficient condition.

No lending benchmark enters: the issue price is a price per ownership unit, not an interest rate. -/
noncomputable section
open scoped BigOperators

namespace FundedIssuance
open CanonicalState GrowingState

variable {H J : Type*} [Fintype H] [Fintype J] [Nonempty H]

def cost (γ lam : ℝ) (p : J → ℝ) (g : GState H J) (i : H) : ℝ :=
  ∑ j, p j * alloc γ lam g i j

def Affordable (γ lam : ℝ) (p : J → ℝ) (g : GState H J) : Prop :=
  ∀ i, cost γ lam p g i < g.s.resources i

def fissue (γ lam : ℝ) (hγ : 0 ≤ γ) (hl0 : 0 ≤ lam) (hl1 : lam ≤ 1) (p : J → ℝ)
    (hp : ∀ j, 0 ≤ p j) (g : GState H J) (ha : Affordable γ lam p g) : GState H J where
  N := fun j => (1 + γ) * g.N j
  hN := fun j => mul_pos (by linarith) (g.hN j)
  s :=
    { resources := fun i => g.s.resources i - cost γ lam p g i
      ownership := fun i j => g.s.ownership i j + alloc γ lam g i j
      admissible :=
        ⟨fun i => by have := ha i; show 0 < g.s.resources i - cost γ lam p g i; linarith,
          fun i j => add_nonneg (g.s.admissible.a0_nonneg i j) (alloc_nonneg hγ hl0 hl1 g i j),
          fun j => by
            rw [Finset.sum_add_distrib, g.s.admissible.clears j, alloc_sum]
            ring⟩
      reserve := fun j => g.s.reserve j + p j * (γ * g.N j)
      reserve_nonneg := fun j =>
        add_nonneg (g.s.reserve_nonneg j) (mul_nonneg (hp j) (mul_nonneg hγ (g.hN j).le))
      pool := g.s.pool
      pool_nonneg := g.s.pool_nonneg }

variable {γ lam : ℝ} (hγ : 0 ≤ γ) (hl0 : 0 ≤ lam) (hl1 : lam ≤ 1) (p : J → ℝ)
  (hp : ∀ j, 0 ≤ p j) (g : GState H J) (ha : Affordable γ lam p g)

theorem fissue_share (j : J) (i : H) :
    sh (fissue γ lam hγ hl0 hl1 p hp g ha) j i
      = ShareConvergence.step γ lam (Fintype.card H) (sh g j i) :=
  issue_share hγ hl0 hl1 g j i

theorem cash_conserved :
    ∑ i, (g.s.resources i - (fissue γ lam hγ hl0 hl1 p hp g ha).s.resources i)
      = ∑ j, ((fissue γ lam hγ hl0 hl1 p hp g ha).s.reserve j - g.s.reserve j) := by
  simp only [fissue, sub_sub_cancel, add_sub_cancel_left, cost]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Finset.mul_sum, alloc_sum]

omit [Nonempty H] in
theorem affordable_of_small (hp : ∀ j, 0 ≤ p j) (hγ : 0 ≤ γ) (hl0 : 0 ≤ lam) (hl1 : lam ≤ 1)
    [Nonempty H] (g : GState H J)
    (h : ∀ i, ∑ j, p j * (γ * g.N j) < g.s.resources i) : Affordable γ lam p g := by
  intro i
  refine lt_of_le_of_lt (Finset.sum_le_sum fun j _ => ?_) (h i)
  refine mul_le_mul_of_nonneg_left ?_ (hp j)
  rw [← alloc_sum γ lam g j]
  exact Finset.single_le_sum (f := fun k => alloc γ lam g k j)
    (fun k _ => alloc_nonneg hγ hl0 hl1 g k j) (Finset.mem_univ i)


/-- Witness (Stage 440): `cash_conserved` on the shared model with
issuance rate `γ = 1`, mixed rule `lam = 1 / 2` and issue price `2`:
what the two households pay equals what the enterprise reserve receives. -/
theorem stage440_witness_cash_conserved :
    let ha : Affordable (1 : ℝ) ((1 : ℝ) / 2) (fun _ : Unit => (2 : ℝ))
        GrowingState.stage439GState :=
      fun i : Fin 2 => by
        fin_cases i <;>
          norm_num [cost, GrowingState.alloc, GrowingState.sh,
            GrowingState.stage439GState, UncertainRun.stage427State,
            CycleGovernance.share]
    ∑ i : Fin 2,
        (GrowingState.stage439GState.s.resources i -
          (fissue (1 : ℝ) ((1 : ℝ) / 2) (by norm_num) (by norm_num) (by norm_num)
            (fun _ : Unit => (2 : ℝ)) (fun _ : Unit => by norm_num)
            GrowingState.stage439GState ha).s.resources i) =
      ∑ j : Unit,
        ((fissue (1 : ℝ) ((1 : ℝ) / 2) (by norm_num) (by norm_num) (by norm_num)
            (fun _ : Unit => (2 : ℝ)) (fun _ : Unit => by norm_num)
            GrowingState.stage439GState ha).s.reserve j -
          GrowingState.stage439GState.s.reserve j) := by
  intro ha
  exact cash_conserved (by norm_num) (by norm_num) (by norm_num)
    (fun _ : Unit => (2 : ℝ)) (fun _ : Unit => by norm_num)
    GrowingState.stage439GState ha

/-- NEGATIVE (Stage 440): dropping the named hypothesis `ha`
(`Affordable`) in the same model at issue price `10`: household `0`'s
allocation costs `30` against resources `10`, so affordability fails and
paying would leave resources `-20`. -/
theorem stage440_negative_drop_affordable :
    ¬ Affordable (1 : ℝ) ((1 : ℝ) / 2) (fun _ : Unit => (10 : ℝ))
        GrowingState.stage439GState ∧
      GrowingState.stage439GState.s.resources 0 -
        cost (1 : ℝ) ((1 : ℝ) / 2) (fun _ : Unit => (10 : ℝ))
          GrowingState.stage439GState 0 = -20 := by
  constructor
  · intro ha
    have h0 := ha 0
    norm_num [cost, GrowingState.alloc, GrowingState.sh,
      GrowingState.stage439GState, UncertainRun.stage427State,
      CycleGovernance.share] at h0
  · norm_num [cost, GrowingState.alloc, GrowingState.sh,
      GrowingState.stage439GState, UncertainRun.stage427State,
      CycleGovernance.share]

end FundedIssuance

#print axioms FundedIssuance.fissue_share
#print axioms FundedIssuance.cash_conserved
#print axioms FundedIssuance.affordable_of_small
#print axioms FundedIssuance.stage440_witness_cash_conserved
#print axioms FundedIssuance.stage440_negative_drop_affordable
