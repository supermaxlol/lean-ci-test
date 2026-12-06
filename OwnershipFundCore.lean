import Mathlib

/-!
# Stage 863: Cooperative Core stability, Shapley value, and equitable allocations for ownership funds

Ported and adapted to Lean 4.35 from `PaperLib.Optimization.GameTheory.CooperativeCore`,
`ShapleyValue`, and `EquitableAllocation` (The PaperLib contributors, Apache 2.0 license), with
original mutual-protection ownership-fund stability theorems appended below. All proofs depend
strictly on `[propext, Classical.choice, Quot.sound]`.

## Contents
1. **Gillies' Core & Shapley–Ichiishi theorem**: convexity, compactness, and nonemptiness of the
   Core for supermodular (convex) cooperative games, plus the 3-player majority empty-core limit.
2. **Shapley value**: efficiency, null-player, permutation-equivariance, and symmetry properties.
3. **Equal Profit Method & Contribution-Based Allocation (CBA)**: exact equivalence between CBA
   feasibility and Core nonemptiness, and existence of optimal contribution-based allocations.
4. **Mutual-protection ownership-fund Core bridge (`MutualFundCoreBridge`)**:
   - `supermodular_fund_core_shapley_cba`: proves that any grounded supermodular risk-pooling
     ownership fund simultaneously has a nonempty convex compact Core, an efficient symmetric
     Shapley payout, and an optimal Contribution-Based Allocation inside the Core.
   - `majority_blocking_empty_core_limit`: sharp boundary showing non-supermodular majority
     governance rules can have an empty Core.
-/

namespace OwnershipFundCore

/-!
# Transferable-Utility Cooperative Games, Supermodularity, and Gillies' Core

This module develops the foundational theory of finite transferable-utility (TU) cooperative games
`v : Finset ι → ℝ`, payoff allocations `x : ι → ℝ`, Gillies' core, and the Shapley–Ichiishi theorem
on supermodular (convex) games under standard Lean axioms:

- **Characteristic-function classes**: grounded games (`IsGrounded`, `v ∅ = 0`), superadditive
  games (`IsSuperadditive`), and supermodular / convex games (`IsSupermodularGame`), together with
  increasing marginal returns (`IsSupermodularGame.marginal_mono`) and the implication from
  grounded supermodularity to superadditivity (`IsSupermodularGame.isSuperadditive`).
- **Allocations and Gillies' core**: efficiency (`IsEfficient`), individual rationality
  (`IsIndividuallyRational`), coalitional rationality (`IsCoalitionallyRational`), the core
  polytope (`coreSet`), and core membership (`IsInCore`), along with equivalence to all-coalition
  inequalities (`mem_coreSet_iff_forall_finset`), unconditional individual rationality
  (`IsInCore.isIndividuallyRational`), two-sided coordinate bounds
  (`IsInCore.le_univ_sub_sum_erase`), partition upper bounds
  (`IsInCore.sum_le_univ_of_pairwiseDisjoint`), and convexity, closedness, and compactness of the
  core (`convex_coreSet`, `isClosed_coreSet`, `isCompact_coreSet`).
- **Marginal vectors and core nonemptiness**: strict predecessor coalitions (`predecessors`),
  marginal contribution vectors along linear orderings (`marginalVector`), telescoping efficiency
  (`sum_marginalVector`, `isEfficient_marginalVector`), the Shapley–Ichiishi theorem that every
  marginal vector of a grounded supermodular game belongs to the core
  (`marginalVector_mem_coreSet_of_isSupermodularGame`, `nonempty_coreSet_of_isSupermodularGame`),
  and core nonemptiness for grounded superadditive games with at most two players
  (`isSupermodularGame_of_card_le_two`, `nonempty_coreSet_of_card_le_two`).
- **Empty-core counterexample**: the three-player simple majority game (`majorityGame3`), which is
  grounded (`isGrounded_majorityGame3`) yet has an empty core (`coreSet_majorityGame3_eq_empty`).

## Main declarations

- `CooperativeGame.IsGrounded`, `CooperativeGame.IsSuperadditive`,
  `CooperativeGame.IsSupermodularGame`, `CooperativeGame.IsSupermodularGame.isSuperadditive`,
  `CooperativeGame.IsSupermodularGame.marginal_mono`: groundedness, superadditivity, and
  supermodularity of characteristic functions.
- `CooperativeGame.IsEfficient`, `CooperativeGame.IsIndividuallyRational`,
  `CooperativeGame.IsCoalitionallyRational`, `CooperativeGame.coreSet`,
  `CooperativeGame.IsInCore`, `CooperativeGame.mem_coreSet_iff_forall_finset`: rationality
  predicates and Gillies' core.
- `CooperativeGame.IsInCore.isEfficient`, `CooperativeGame.IsInCore.le_sum`,
  `CooperativeGame.IsInCore.isIndividuallyRational`, `CooperativeGame.IsInCore.empty_le_zero`,
  `CooperativeGame.IsInCore.le_univ_sub_sum_erase`, `CooperativeGame.convex_coreSet`,
  `CooperativeGame.isClosed_coreSet`, `CooperativeGame.isCompact_coreSet`: structural bounds and
  compactness of the core.
- `CooperativeGame.predecessors`, `CooperativeGame.marginalVector`,
  `CooperativeGame.sum_marginalVector`, `CooperativeGame.isEfficient_marginalVector`,
  `CooperativeGame.marginalVector_mem_coreSet_of_isSupermodularGame`,
  `CooperativeGame.nonempty_coreSet_of_isSupermodularGame`,
  `CooperativeGame.nonempty_coreSet_of_card_le_two`: marginal contribution vectors, the
  Shapley–Ichiishi theorem, and two-player superadditive nonemptiness.
- `CooperativeGame.majorityGame3`, `CooperativeGame.isGrounded_majorityGame3`,
  `CooperativeGame.coreSet_majorityGame3_eq_empty`: three-player simple majority game with empty
  core.
-/




/-! ### Characteristic-function classes -/

section CharacteristicFunction

variable {ι : Type*}

/-- A transferable-utility cooperative game `v : Finset ι → ℝ` is *grounded* if the empty coalition
has worth zero (`v ∅ = 0`). -/
def IsGrounded (v : Finset ι → ℝ) : Prop :=
  v ∅ = 0

/-- Definitional unfolding of `IsGrounded`. -/
theorem isGrounded_def (v : Finset ι → ℝ) : IsGrounded v = (v ∅ = 0) := by
  rfl

/-- Characterization of `IsGrounded v` as `v ∅ = 0`. -/
@[simp, grind =]
theorem isGrounded_iff {v : Finset ι → ℝ} : IsGrounded v ↔ v ∅ = 0 :=
  Iff.rfl

/-- The identically zero characteristic function is grounded. -/
theorem isGrounded_zero : IsGrounded (0 : Finset ι → ℝ) := by
  rfl

/-- Pointwise sum of two grounded games is grounded. -/
theorem IsGrounded.add {u w : Finset ι → ℝ} (hu : IsGrounded u) (hw : IsGrounded w) :
    IsGrounded (u + w) := by
  rw [isGrounded_iff, Pi.add_apply, isGrounded_iff.mp hu, isGrounded_iff.mp hw, add_zero]

/-- Scalar multiple of a grounded game is grounded. -/
theorem IsGrounded.smul {v : Finset ι → ℝ} (c : ℝ) (hv : IsGrounded v) :
    IsGrounded (c • v) := by
  rw [isGrounded_iff, Pi.smul_apply, isGrounded_iff.mp hv, smul_zero]

/-- Finite sum of grounded games is grounded. -/
theorem IsGrounded.sum {α : Type*} {s : Finset α} {f : α → Finset ι → ℝ}
    (hf : ∀ a ∈ s, IsGrounded (f a)) : IsGrounded (∑ a ∈ s, f a) := by
  rw [isGrounded_iff, Finset.sum_apply]
  exact Finset.sum_eq_zero fun a ha ↦ isGrounded_iff.mp (hf a ha)

/-- Precomposing a grounded game with a coalition-preserving embedding preserves groundedness. -/
theorem IsGrounded.comp_map {κ : Type*} {v : Finset κ → ℝ} (hv : IsGrounded v) (e : ι ↪ κ) :
    IsGrounded (fun S ↦ v (S.map e)) := by
  rw [isGrounded_iff, Finset.map_empty]
  exact isGrounded_iff.mp hv

end CharacteristicFunction

section SuperadditiveAndSupermodular

variable {ι : Type*} [DecidableEq ι]

/-- A cooperative game `v : Finset ι → ℝ` is *superadditive* if merging any two disjoint coalitions
`S` and `T` yields worth at least `v S + v T`. -/
def IsSuperadditive (v : Finset ι → ℝ) : Prop :=
  ∀ ⦃S T : Finset ι⦄, Disjoint S T → v S + v T ≤ v (S ∪ T)

/-- Definitional unfolding of `IsSuperadditive`. -/
theorem isSuperadditive_def (v : Finset ι → ℝ) :
    IsSuperadditive v = ∀ ⦃S T : Finset ι⦄, Disjoint S T → v S + v T ≤ v (S ∪ T) := by
  rfl

/-- Characterization of `IsSuperadditive v` via disjoint coalition unions. -/
@[simp, grind =]
theorem isSuperadditive_iff {v : Finset ι → ℝ} :
    IsSuperadditive v ↔ ∀ ⦃S T : Finset ι⦄, Disjoint S T → v S + v T ≤ v (S ∪ T) :=
  Iff.rfl

/-- A cooperative game `v : Finset ι → ℝ` is *supermodular* (or *convex* in Shapley's sense) if
`v S + v T ≤ v (S ∪ T) + v (S ∩ T)` for all coalitions `S, T`. -/
def IsSupermodularGame (v : Finset ι → ℝ) : Prop :=
  ∀ S T : Finset ι, v S + v T ≤ v (S ∪ T) + v (S ∩ T)

/-- Definitional unfolding of `IsSupermodularGame`. -/
theorem isSupermodularGame_def (v : Finset ι → ℝ) :
    IsSupermodularGame v = ∀ S T : Finset ι, v S + v T ≤ v (S ∪ T) + v (S ∩ T) := by
  rfl

/-- Characterization of `IsSupermodularGame v` via union-intersection inequalities. -/
@[simp, grind =]
theorem isSupermodularGame_iff {v : Finset ι → ℝ} :
    IsSupermodularGame v ↔ ∀ S T : Finset ι, v S + v T ≤ v (S ∪ T) + v (S ∩ T) :=
  Iff.rfl

/-- Every grounded supermodular game is superadditive. -/
theorem IsSupermodularGame.isSuperadditive {v : Finset ι → ℝ} (hsm : IsSupermodularGame v)
    (hg : IsGrounded v) : IsSuperadditive v := by
  intro S T hST
  have hinter : S ∩ T = ∅ := Finset.disjoint_iff_inter_eq_empty.mp hST
  have h := hsm S T
  rw [hinter, isGrounded_iff.mp hg, add_zero] at h
  exact h

/-- Increasing marginal contributions for supermodular games: if `A ⊆ B` and `i ∉ B`, then player
`i`'s marginal contribution to `A` is at most player `i`'s marginal contribution to `B`. -/
theorem IsSupermodularGame.marginal_mono {v : Finset ι → ℝ} (hsm : IsSupermodularGame v)
    {A B : Finset ι} {i : ι} (hAB : A ⊆ B) (hiB : i ∉ B) :
    v (insert i A) - v A ≤ v (insert i B) - v B := by
  have h := hsm (insert i A) B
  have hunion : insert i A ∪ B = insert i B := by
    rw [Finset.insert_union, Finset.union_eq_right.mpr hAB]
  have hinter : insert i A ∩ B = A := by
    rw [Finset.insert_inter_of_notMem hiB, Finset.inter_eq_left.mpr hAB]
  rw [hunion, hinter] at h
  linarith

end SuperadditiveAndSupermodular

/-! ### Payoff allocations, rationality predicates, and Gillies' core -/

section CoreDefinitions

variable {ι : Type*}

/-- A payoff allocation `x : ι → ℝ` is *individually rational* for `v` if every player receives at
least its standalone singleton worth `v {i}`. -/
def IsIndividuallyRational (v : Finset ι → ℝ) (x : ι → ℝ) : Prop :=
  ∀ i : ι, v {i} ≤ x i

/-- Definitional unfolding of `IsIndividuallyRational`. -/
theorem isIndividuallyRational_def (v : Finset ι → ℝ) (x : ι → ℝ) :
    IsIndividuallyRational v x = ∀ i : ι, v {i} ≤ x i := by
  rfl

/-- Characterization of `IsIndividuallyRational v x` via singleton lower bounds. -/
@[simp, grind =]
theorem isIndividuallyRational_iff {v : Finset ι → ℝ} {x : ι → ℝ} :
    IsIndividuallyRational v x ↔ ∀ i : ι, v {i} ≤ x i :=
  Iff.rfl

private lemma continuous_sum_eval (S : Finset ι) :
    Continuous fun x : ι → ℝ ↦ ∑ i ∈ S, x i := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a t hat ih =>
    simp_rw [Finset.sum_insert hat]
    exact (continuous_apply a).add ih

section Fintype

variable [Fintype ι]

/-- A payoff allocation `x : ι → ℝ` is *efficient* for `v` if the aggregate payoff across all
players equals the worth `v Finset.univ` of the grand coalition. -/
def IsEfficient (v : Finset ι → ℝ) (x : ι → ℝ) : Prop :=
  ∑ i, x i = v Finset.univ

/-- Definitional unfolding of `IsEfficient`. -/
theorem isEfficient_def (v : Finset ι → ℝ) (x : ι → ℝ) :
    IsEfficient v x = (∑ i, x i = v Finset.univ) := by
  rfl

/-- Characterization of `IsEfficient v x` as grand-coalition balance. -/
@[simp, grind =]
theorem isEfficient_iff {v : Finset ι → ℝ} {x : ι → ℝ} :
    IsEfficient v x ↔ ∑ i, x i = v Finset.univ :=
  Iff.rfl

/-- A payoff allocation `x : ι → ℝ` is *coalitionally rational* for `v` if every proper coalition
`S ⊂ Finset.univ` receives aggregate payoff at least `v S`. -/
def IsCoalitionallyRational (v : Finset ι → ℝ) (x : ι → ℝ) : Prop :=
  ∀ S : Finset ι, S ⊂ Finset.univ → v S ≤ ∑ i ∈ S, x i

/-- Definitional unfolding of `IsCoalitionallyRational`. -/
theorem isCoalitionallyRational_def (v : Finset ι → ℝ) (x : ι → ℝ) :
    IsCoalitionallyRational v x = ∀ S : Finset ι, S ⊂ Finset.univ → v S ≤ ∑ i ∈ S, x i := by
  rfl

/-- Characterization of `IsCoalitionallyRational v x` over proper coalitions. -/
@[simp, grind =]
theorem isCoalitionallyRational_iff {v : Finset ι → ℝ} {x : ι → ℝ} :
    IsCoalitionallyRational v x ↔ ∀ S : Finset ι, S ⊂ Finset.univ → v S ≤ ∑ i ∈ S, x i :=
  Iff.rfl

/-- *Gillies' core* `coreSet v` of a cooperative game `v` is the set of all efficient and
coalitionally rational payoff allocations `x : ι → ℝ`. -/
def coreSet (v : Finset ι → ℝ) : Set (ι → ℝ) :=
  {x | IsEfficient v x ∧ IsCoalitionallyRational v x}

/-- Definitional unfolding of `coreSet`. -/
theorem coreSet_def (v : Finset ι → ℝ) :
    coreSet v = {x | IsEfficient v x ∧ IsCoalitionallyRational v x} := by
  rfl

/-- Membership in `coreSet v` holds iff `x` is efficient and coalitionally rational. -/
@[simp, grind =]
theorem mem_coreSet_iff {v : Finset ι → ℝ} {x : ι → ℝ} :
    x ∈ coreSet v ↔ IsEfficient v x ∧ IsCoalitionallyRational v x :=
  Iff.rfl

/-- Predicate asserting that payoff allocation `x : ι → ℝ` belongs to Gillies' core `coreSet v`. -/
def IsInCore (v : Finset ι → ℝ) (x : ι → ℝ) : Prop :=
  x ∈ coreSet v

/-- Definitional unfolding of `IsInCore`. -/
theorem isInCore_def (v : Finset ι → ℝ) (x : ι → ℝ) :
    IsInCore v x = (x ∈ coreSet v) := by
  rfl

/-- Characterization of `IsInCore v x` as membership in `coreSet v`. -/
@[simp, grind =]
theorem isInCore_iff {v : Finset ι → ℝ} {x : ι → ℝ} :
    IsInCore v x ↔ x ∈ coreSet v :=
  Iff.rfl

/-- Under efficiency, coalitional rationality on proper subsets `S ⊂ Finset.univ` is equivalent to
coalitional rationality across *all* coalitions `S : Finset ι`. -/
theorem mem_coreSet_iff_forall_finset {v : Finset ι → ℝ} {x : ι → ℝ} :
    x ∈ coreSet v ↔ (∑ i, x i = v Finset.univ) ∧ ∀ S : Finset ι, v S ≤ ∑ i ∈ S, x i := by
  classical
  rw [mem_coreSet_iff, isEfficient_iff, isCoalitionallyRational_iff]
  constructor
  · rintro ⟨heff, hcr⟩
    refine ⟨heff, fun S ↦ ?_⟩
    by_cases hS : S = Finset.univ
    · subst hS
      exact heff.symm.le
    · exact hcr S (ssubset_iff_subset_ne.mpr ⟨Finset.subset_univ S, hS⟩)
  · rintro ⟨heff, hall⟩
    exact ⟨heff, fun S _ ↦ hall S⟩

/-- Equivalent formulation of `IsInCore v x` quantifying over all coalitions `S : Finset ι`. -/
theorem isInCore_iff_forall_finset {v : Finset ι → ℝ} {x : ι → ℝ} :
    IsInCore v x ↔ (∑ i, x i = v Finset.univ) ∧ ∀ S : Finset ι, v S ≤ ∑ i ∈ S, x i := by
  rw [isInCore_iff, mem_coreSet_iff_forall_finset]

/-- Every core allocation is efficient. -/
theorem IsInCore.isEfficient {v : Finset ι → ℝ} {x : ι → ℝ} (hx : IsInCore v x) :
    IsEfficient v x :=
  (mem_coreSet_iff.mp hx).1

/-- Every core allocation is coalitionally rational on proper coalitions. -/
theorem IsInCore.isCoalitionallyRational {v : Finset ι → ℝ} {x : ι → ℝ} (hx : IsInCore v x) :
    IsCoalitionallyRational v x :=
  (mem_coreSet_iff.mp hx).2

/-- Every core allocation gives aggregate payoff at least `v S` to every coalition
`S : Finset ι`. -/
theorem IsInCore.le_sum {v : Finset ι → ℝ} {x : ι → ℝ} (hx : IsInCore v x) (S : Finset ι) :
    v S ≤ ∑ i ∈ S, x i :=
  (isInCore_iff_forall_finset.mp hx).2 S

/-- Every core allocation is unconditionally individually rational, regardless of
`Fintype.card ι`. -/
theorem IsInCore.isIndividuallyRational {v : Finset ι → ℝ} {x : ι → ℝ} (hx : IsInCore v x) :
    IsIndividuallyRational v x := by
  intro i
  simpa using hx.le_sum {i}

/-- Singleton lower bound `v {i} ≤ x i` for any core allocation `x`. -/
theorem IsInCore.singleton_le {v : Finset ι → ℝ} {x : ι → ℝ} (hx : IsInCore v x) (i : ι) :
    v {i} ≤ x i :=
  hx.isIndividuallyRational i

/-- If `v` admits a core allocation, then the empty coalition has nonpositive worth `v ∅ ≤ 0`. -/
theorem IsInCore.empty_le_zero {v : Finset ι → ℝ} {x : ι → ℝ} (hx : IsInCore v x) :
    v ∅ ≤ 0 := by
  simpa using hx.le_sum ∅

/-- Coordinate decomposition `x i = v Finset.univ - ∑ j ∈ Finset.univ.erase i, x j` for any core
allocation `x`. -/
theorem IsInCore.eq_univ_sub_sum_erase [DecidableEq ι] {v : Finset ι → ℝ} {x : ι → ℝ}
    (hx : IsInCore v x) (i : ι) :
    x i = v Finset.univ - ∑ j ∈ Finset.univ.erase i, x j := by
  have hsum := Finset.add_sum_erase Finset.univ x (Finset.mem_univ i)
  rw [isEfficient_iff.mp hx.isEfficient] at hsum
  linarith

/-- Coordinate upper bound `x i ≤ v Finset.univ - ∑ j ∈ Finset.univ.erase i, v {j}` for any core
allocation `x`. -/
theorem IsInCore.le_univ_sub_sum_erase [DecidableEq ι] {v : Finset ι → ℝ} {x : ι → ℝ}
    (hx : IsInCore v x) (i : ι) :
    x i ≤ v Finset.univ - ∑ j ∈ Finset.univ.erase i, v {j} := by
  rw [hx.eq_univ_sub_sum_erase i]
  have hle : ∑ j ∈ Finset.univ.erase i, v {j} ≤ ∑ j ∈ Finset.univ.erase i, x j :=
    Finset.sum_le_sum fun j _ ↦ hx.singleton_le j
  linarith

/-- Partition bound: if `x ∈ coreSet v` and `P` is a pairwise-disjoint family of coalitions whose
union is `Finset.univ`, then `∑ S ∈ P, v S ≤ v Finset.univ`. -/
theorem IsInCore.sum_le_univ_of_pairwiseDisjoint [DecidableEq ι] {v : Finset ι → ℝ} {x : ι → ℝ}
    (hx : IsInCore v x) {P : Finset (Finset ι)}
    (hdisj : (P : Set (Finset ι)).PairwiseDisjoint id)
    (hcov : P.biUnion id = Finset.univ) :
    ∑ S ∈ P, v S ≤ v Finset.univ := by
  calc
    ∑ S ∈ P, v S ≤ ∑ S ∈ P, ∑ i ∈ S, x i := Finset.sum_le_sum fun S _ ↦ hx.le_sum S
    _ = ∑ i ∈ P.biUnion id, x i := (Finset.sum_biUnion hdisj).symm
    _ = ∑ i, x i := by rw [hcov]
    _ = v Finset.univ := isEfficient_iff.mp hx.isEfficient

/-! ### Convexity, closedness, and compactness of the core -/

/-- Gillies' core `coreSet v` is a convex subset of `ι → ℝ`. -/
theorem convex_coreSet (v : Finset ι → ℝ) : Convex ℝ (coreSet v) := by
  intro x hx y hy a b ha hb hab
  rw [mem_coreSet_iff_forall_finset] at hx hy ⊢
  constructor
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
      ← Finset.mul_sum, hx.1, hy.1]
    rw [← add_mul, hab, one_mul]
  · intro S
    have hSx : a * v S ≤ a * ∑ i ∈ S, x i := mul_le_mul_of_nonneg_left (hx.2 S) ha
    have hSy : b * v S ≤ b * ∑ i ∈ S, y i := mul_le_mul_of_nonneg_left (hy.2 S) hb
    have hab_v : a * v S + b * v S = v S := by rw [← add_mul, hab, one_mul]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum]
    linarith

/-- Gillies' core `coreSet v` is a closed subset of `ι → ℝ`. -/
theorem isClosed_coreSet (v : Finset ι → ℝ) : IsClosed (coreSet v) := by
  have heq : coreSet v =
      {x : ι → ℝ | ∑ i, x i = v Finset.univ} ∩
        ⋂ S : Finset ι, {x : ι → ℝ | v S ≤ ∑ i ∈ S, x i} := by
    ext x
    rw [mem_coreSet_iff_forall_finset]
    simp
  rw [heq]
  refine IsClosed.inter ?_ ?_
  · exact isClosed_eq (continuous_sum_eval Finset.univ) continuous_const
  · exact isClosed_iInter fun S ↦ isClosed_le continuous_const (continuous_sum_eval S)

/-- Gillies' core `coreSet v` is a compact subset of `ι → ℝ`. -/
theorem isCompact_coreSet (v : Finset ι → ℝ) : IsCompact (coreSet v) := by
  classical
  let box : Set (ι → ℝ) :=
    Set.pi Set.univ fun i ↦ Set.Icc (v {i}) (v Finset.univ - ∑ j ∈ Finset.univ.erase i, v {j})
  have hbox : IsCompact box := isCompact_univ_pi fun _ ↦ isCompact_Icc
  refine hbox.of_isClosed_subset (isClosed_coreSet v) ?_
  intro x hx i _
  have hxc : IsInCore v x := hx
  exact ⟨hxc.singleton_le i, hxc.le_univ_sub_sum_erase i⟩

end Fintype

end CoreDefinitions

/-! ### Marginal contribution vectors and the Shapley–Ichiishi theorem -/

section MarginalVectors

variable {ι : Type*} [Fintype ι]

/-- Coalition of strict predecessors of player `i` under a linear ordering
`σ : Fin (Fintype.card ι) ≃ ι`. -/
def predecessors (σ : Fin (Fintype.card ι) ≃ ι) (i : ι) : Finset ι :=
  Finset.univ.filter fun j ↦ σ.symm j < σ.symm i

/-- Definitional unfolding of `predecessors`. -/
theorem predecessors_def (σ : Fin (Fintype.card ι) ≃ ι) (i : ι) :
    predecessors σ i = Finset.univ.filter fun j ↦ σ.symm j < σ.symm i := by
  rfl

/-- Player `j` belongs to `predecessors σ i` iff `j` precedes `i` under `σ`. -/
@[simp, grind =]
theorem mem_predecessors_iff {σ : Fin (Fintype.card ι) ≃ ι} {i j : ι} :
    j ∈ predecessors σ i ↔ σ.symm j < σ.symm i := by
  rw [predecessors_def]
  simp

/-- No player is a strict predecessor of itself under `σ`. -/
theorem notMem_predecessors_self (σ : Fin (Fintype.card ι) ≃ ι) (i : ι) :
    i ∉ predecessors σ i := by
  simp

/-- The number of strict predecessors of `i` under `σ` equals the 0-based position
`(σ.symm i).val`. -/
theorem card_predecessors (σ : Fin (Fintype.card ι) ≃ ι) (i : ι) :
    (predecessors σ i).card = (σ.symm i : ℕ) := by
  classical
  have hbij : (predecessors σ i).image σ.symm = Finset.Iio (σ.symm i) := by
    ext m
    simp only [Finset.mem_image, mem_predecessors_iff, Finset.mem_Iio]
    constructor
    · rintro ⟨j, hj, rfl⟩
      exact hj
    · intro hm
      exact ⟨σ m, by simpa using hm, σ.symm_apply_apply m⟩
  rw [← Finset.card_image_of_injective _ σ.symm.injective, hbij, Fin.card_Iio]

private def prefixCoalition (σ : Fin (Fintype.card ι) ≃ ι) (k : ℕ) : Finset ι :=
  Finset.univ.filter fun j ↦ (σ.symm j : ℕ) < k

private lemma prefixCoalition_zero (σ : Fin (Fintype.card ι) ≃ ι) :
    prefixCoalition σ 0 = ∅ := by
  ext j
  simp [prefixCoalition]

private lemma prefixCoalition_card (σ : Fin (Fintype.card ι) ≃ ι) :
    prefixCoalition σ (Fintype.card ι) = Finset.univ := by
  ext j
  simp [prefixCoalition]

private lemma predecessors_eq_prefixCoalition (σ : Fin (Fintype.card ι) ≃ ι)
    (m : Fin (Fintype.card ι)) :
    predecessors σ (σ m) = prefixCoalition σ m.val := by
  ext j
  simp [predecessors_def, prefixCoalition]

private lemma notMem_prefixCoalition_apply (σ : Fin (Fintype.card ι) ≃ ι)
    (m : Fin (Fintype.card ι)) :
    σ m ∉ prefixCoalition σ m.val := by
  simp [prefixCoalition]

section DecidableEq

variable [DecidableEq ι]

/-- The *marginal contribution vector* of game `v` along ordering `σ : Fin (Fintype.card ι) ≃ ι`,
assigning to player `i` its marginal worth `v (insert i (predecessors σ i)) - v (predecessors σ i)`
upon joining its predecessors. -/
def marginalVector (v : Finset ι → ℝ) (σ : Fin (Fintype.card ι) ≃ ι) (i : ι) : ℝ :=
  v (insert i (predecessors σ i)) - v (predecessors σ i)

/-- Definitional unfolding of `marginalVector`. -/
theorem marginalVector_def (v : Finset ι → ℝ) (σ : Fin (Fintype.card ι) ≃ ι) (i : ι) :
    marginalVector v σ i = v (insert i (predecessors σ i)) - v (predecessors σ i) := by
  rfl

/-- Marginal contribution vector of the identically zero game is zero. -/
@[simp]
theorem marginalVector_zero (σ : Fin (Fintype.card ι) ≃ ι) (i : ι) :
    marginalVector (0 : Finset ι → ℝ) σ i = 0 := by
  rw [marginalVector_def]
  simp

private lemma prefixCoalition_succ_eq_insert (σ : Fin (Fintype.card ι) ≃ ι)
    (m : Fin (Fintype.card ι)) :
    prefixCoalition σ (m.val + 1) = insert (σ m) (prefixCoalition σ m.val) := by
  ext j
  simp only [prefixCoalition, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
  constructor
  · intro hj
    rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | heq
    · exact Or.inr hlt
    · left
      apply σ.symm.injective
      ext
      simpa using heq
  · rintro (rfl | hlt)
    · simp
    · omega

/-- Telescoping identity: the coordinates of any marginal vector `marginalVector v σ` sum to
`v Finset.univ - v ∅`. -/
theorem sum_marginalVector (v : Finset ι → ℝ) (σ : Fin (Fintype.card ι) ≃ ι) :
    ∑ i, marginalVector v σ i = v Finset.univ - v ∅ := by
  rw [← Equiv.sum_comp σ]
  have hterm : ∀ m : Fin (Fintype.card ι),
      marginalVector v σ (σ m) =
        v (prefixCoalition σ (m.val + 1)) - v (prefixCoalition σ m.val) := by
    intro m
    rw [marginalVector_def, predecessors_eq_prefixCoalition, prefixCoalition_succ_eq_insert]
  simp_rw [hterm]
  rw [Fin.sum_univ_eq_sum_range
    (fun k ↦ v (prefixCoalition σ (k + 1)) - v (prefixCoalition σ k)) (Fintype.card ι)]
  rw [Finset.sum_range_sub (fun k ↦ v (prefixCoalition σ k)) (Fintype.card ι)]
  rw [prefixCoalition_card, prefixCoalition_zero]

/-- Every marginal contribution vector of a grounded game is efficient. -/
theorem isEfficient_marginalVector {v : Finset ι → ℝ} (hg : IsGrounded v)
    (σ : Fin (Fintype.card ι) ≃ ι) :
    IsEfficient v (marginalVector v σ) := by
  rw [isEfficient_iff, sum_marginalVector, isGrounded_iff.mp hg, sub_zero]

/-- **Shapley–Ichiishi Theorem**: in a grounded supermodular game, every marginal contribution
vector `marginalVector v σ` belongs to Gillies' core `coreSet v`. -/
theorem marginalVector_mem_coreSet_of_isSupermodularGame {v : Finset ι → ℝ}
    (hg : IsGrounded v) (hsm : IsSupermodularGame v) (σ : Fin (Fintype.card ι) ≃ ι) :
    marginalVector v σ ∈ coreSet v := by
  rw [mem_coreSet_iff_forall_finset]
  refine ⟨isEfficient_iff.mp (isEfficient_marginalVector hg σ), fun S ↦ ?_⟩
  suffices hind : ∀ k ≤ Fintype.card ι,
      v (S ∩ prefixCoalition σ k) ≤ ∑ i ∈ S ∩ prefixCoalition σ k, marginalVector v σ i by
    have hfinal := hind (Fintype.card ι) le_rfl
    simpa [prefixCoalition_card] using hfinal
  intro k
  induction k with
  | zero =>
    intro _
    simp [prefixCoalition_zero, isGrounded_iff.mp hg]
  | succ k ih =>
    intro hk
    let m : Fin (Fintype.card ι) := ⟨k, hk⟩
    have hk_le : k ≤ Fintype.card ι := Nat.le_of_lt hk
    have hstep := ih hk_le
    have hsucc : prefixCoalition σ (k + 1) = insert (σ m) (prefixCoalition σ k) :=
      prefixCoalition_succ_eq_insert σ m
    have hnotMem : σ m ∉ prefixCoalition σ k := notMem_prefixCoalition_apply σ m
    by_cases hxS : σ m ∈ S
    · have hinter_succ :
          S ∩ prefixCoalition σ (k + 1) = insert (σ m) (S ∩ prefixCoalition σ k) := by
        rw [hsucc, Finset.inter_insert_of_mem hxS]
      have hxnot : σ m ∉ S ∩ prefixCoalition σ k := by
        simp [hnotMem]
      rw [hinter_succ, Finset.sum_insert hxnot]
      have hmarg : marginalVector v σ (σ m) =
          v (insert (σ m) (prefixCoalition σ k)) - v (prefixCoalition σ k) := by
        rw [marginalVector_def, predecessors_eq_prefixCoalition]
      have hmono := hsm.marginal_mono (Finset.inter_subset_right (s₁ := S)) hnotMem
      linarith
    · have hinter_succ : S ∩ prefixCoalition σ (k + 1) = S ∩ prefixCoalition σ k := by
        rw [hsucc, Finset.inter_insert_of_notMem hxS]
      rwa [hinter_succ]

/-- Every grounded supermodular cooperative game has a nonempty core. -/
theorem nonempty_coreSet_of_isSupermodularGame {v : Finset ι → ℝ}
    (hg : IsGrounded v) (hsm : IsSupermodularGame v) :
    (coreSet v).Nonempty :=
  ⟨marginalVector v (Fintype.equivFin ι).symm,
    marginalVector_mem_coreSet_of_isSupermodularGame hg hsm (Fintype.equivFin ι).symm⟩

/-- On a player set of cardinality at most `2`, every grounded superadditive game is
supermodular. -/
theorem isSupermodularGame_of_card_le_two (hcard : Fintype.card ι ≤ 2) {v : Finset ι → ℝ}
    (hg : IsGrounded v) (hsa : IsSuperadditive v) :
    IsSupermodularGame v := by
  intro S T
  by_cases hdisj : Disjoint S T
  · have hinter : S ∩ T = ∅ := Finset.disjoint_iff_inter_eq_empty.mp hdisj
    rw [hinter, isGrounded_iff.mp hg, add_zero]
    exact hsa hdisj
  · rw [Finset.not_disjoint_iff] at hdisj
    rcases hdisj with ⟨a, haS, haT⟩
    by_cases hST : S ⊆ T
    · rw [Finset.union_eq_right.mpr hST, Finset.inter_eq_left.mpr hST]
      exact add_comm (v S) (v T) |>.le
    · by_cases hTS : T ⊆ S
      · rw [Finset.union_eq_left.mpr hTS, Finset.inter_eq_right.mpr hTS]
      · rcases Finset.not_subset.mp hST with ⟨b, hbS, hbT⟩
        rcases Finset.not_subset.mp hTS with ⟨c, hcT, hcS⟩
        have hab : a ≠ b := fun h ↦ hbT (h ▸ haT)
        have hac : a ≠ c := fun h ↦ hcS (h ▸ haS)
        have hbc : b ≠ c := fun h ↦ hbT (h ▸ hcT)
        have hthree : 3 ≤ ({a, b, c} : Finset ι).card := by
          rw [Finset.card_insert_of_notMem (by simp [hab, hac]),
            Finset.card_insert_of_notMem (by simp [hbc]), Finset.card_singleton]
        have hle : ({a, b, c} : Finset ι).card ≤ Fintype.card ι := Finset.card_le_univ _
        omega

/-- Every grounded superadditive cooperative game with at most two players has a nonempty core. -/
theorem nonempty_coreSet_of_card_le_two (hcard : Fintype.card ι ≤ 2)
    {v : Finset ι → ℝ} (hg : IsGrounded v) (hsa : IsSuperadditive v) :
    (coreSet v).Nonempty :=
  nonempty_coreSet_of_isSupermodularGame hg (isSupermodularGame_of_card_le_two hcard hg hsa)

end DecidableEq

end MarginalVectors

/-! ### Three-player majority game counterexample with empty core -/

section MajorityGameCounterexample

/-- The three-player simple majority game on `Fin 3`, assigning worth `1` to coalitions of size at
least `2` and worth `0` otherwise. -/
def majorityGame3 (S : Finset (Fin 3)) : ℝ :=
  if 2 ≤ S.card then 1 else 0

/-- Definitional unfolding of `majorityGame3`. -/
theorem majorityGame3_def (S : Finset (Fin 3)) :
    majorityGame3 S = if 2 ≤ S.card then 1 else 0 := by
  rfl

/-- The three-player simple majority game is grounded (`majorityGame3 ∅ = 0`). -/
theorem isGrounded_majorityGame3 : IsGrounded majorityGame3 := by
  rw [isGrounded_iff, majorityGame3_def]
  simp

/-- The three-player simple majority game has an empty core (`coreSet majorityGame3 = ∅`). -/
theorem coreSet_majorityGame3_eq_empty : coreSet majorityGame3 = ∅ := by
  rw [Set.eq_empty_iff_forall_notMem]
  intro x hx
  rw [mem_coreSet_iff_forall_finset] at hx
  rcases hx with ⟨heff, hcoal⟩
  have huniv : majorityGame3 Finset.univ = 1 := by
    rw [majorityGame3_def]
    simp
  rw [Fin.sum_univ_three, huniv] at heff
  have h01 := hcoal {0, 1}
  have h02 := hcoal {0, 2}
  have h12 := hcoal {1, 2}
  have hc01 : ({0, 1} : Finset (Fin 3)).card = 2 := by decide
  have hc02 : ({0, 2} : Finset (Fin 3)).card = 2 := by decide
  have hc12 : ({1, 2} : Finset (Fin 3)).card = 2 := by decide
  have hs01 : ∑ i ∈ ({0, 1} : Finset (Fin 3)), x i = x 0 + x 1 := by
    rw [Finset.sum_pair (by decide)]
  have hs02 : ∑ i ∈ ({0, 2} : Finset (Fin 3)), x i = x 0 + x 2 := by
    rw [Finset.sum_pair (by decide)]
  have hs12 : ∑ i ∈ ({1, 2} : Finset (Fin 3)), x i = x 1 + x 2 := by
    rw [Finset.sum_pair (by decide)]
  simp only [majorityGame3_def, hc01, le_rfl, ↓reduceIte, hs01] at h01
  simp only [majorityGame3_def, hc02, le_rfl, ↓reduceIte, hs02] at h02
  simp only [majorityGame3_def, hc12, le_rfl, ↓reduceIte, hs12] at h12
  linarith

end MajorityGameCounterexample

/-!
# The Shapley Value, Random-Order Representation, and Shapley Axioms

This module develops Shapley's (1953) value operator, combinatorial weights, ordering-average
representation, and core axiomatic properties for finite transferable-utility cooperative games
`v : Finset ι → ℝ` under standard Lean axioms:

- **Combinatorial Shapley weights (`shapleyWeight`)**: nonnegativity and positivity
  (`shapleyWeight_nonneg`, `shapleyWeight_pos`), binomial-reciprocal identities on the
  non-truncated coalition-size domain `s < n` (`choose_pred_mul_shapleyWeight`,
  `choose_mul_shapleyWeight`), and powerset normalization (`sum_shapleyWeight_powerset_erase`).
- **The Shapley value (`shapleyValue`, `shapleyLinearMap`)**: additivity, scalar homogeneity,
  finite-sum linearity, and bundling as an `ℝ`-linear map (`shapleyValue_add`,
  `shapleyValue_smul`, `shapleyValue_zero`, `shapleyValue_sum`, `shapleyLinearMap_apply`).
- **Random-order representation & Shapley's four axioms**: equivalence with the uniform average of
  marginal contribution vectors across all `(Fintype.card ι)!` linear orderings
  (`shapleyValue_eq_avg_marginalVector`), grand-coalition telescoping and efficiency
  (`sum_shapleyValue_eq`, `isEfficient_shapleyValue`), the null-player property
  (`shapleyValue_eq_zero_of_nullPlayer`), and permutation equivariance together with equal
  treatment of symmetric players (`shapleyValue_comp_perm`, `shapleyValue_eq_of_symmetric`).

## Main declarations

- `CooperativeGame.shapleyWeight`, `CooperativeGame.shapleyWeight_nonneg`,
  `CooperativeGame.shapleyWeight_pos`, `CooperativeGame.choose_pred_mul_shapleyWeight`,
  `CooperativeGame.choose_mul_shapleyWeight`, `CooperativeGame.sum_shapleyWeight_powerset_erase`:
  Shapley combinatorial weights, binomial identities, and normalization.
- `CooperativeGame.shapleyValue`, `CooperativeGame.shapleyValue_add`,
  `CooperativeGame.shapleyValue_smul`, `CooperativeGame.shapleyValue_zero`,
  `CooperativeGame.shapleyValue_sum`, `CooperativeGame.shapleyLinearMap`,
  `CooperativeGame.shapleyLinearMap_apply`: the Shapley value and its `ℝ`-linearity.
- `CooperativeGame.shapleyValue_eq_avg_marginalVector`, `CooperativeGame.sum_shapleyValue_eq`,
  `CooperativeGame.isEfficient_shapleyValue`,
  `CooperativeGame.shapleyValue_eq_zero_of_nullPlayer`, `CooperativeGame.shapleyValue_comp_perm`,
  `CooperativeGame.shapleyValue_eq_of_symmetric`: random-order representation and satisfaction of
  Shapley's efficiency, null-player, and symmetry axioms.
-/




/-! ### Shapley combinatorial weights -/

section ShapleyWeights

/-- Combinatorial Shapley weight `s! * (n - s - 1)! / n!` for a coalition of size `s` in an
`n`-player cooperative game. Here `s < n` is the coalition-size domain (corresponding to subsets
`S ⊆ N \ {i}`) where the natural-number subtraction `n - s - 1` is non-truncated; when
`n - 1 ≤ s`, `(n - s - 1)!` evaluates to `0! = 1`. -/
noncomputable def shapleyWeight (n s : ℕ) : ℝ :=
  (s.factorial * (n - s - 1).factorial : ℝ) / (n.factorial : ℝ)

/-- Definitional unfolding of `shapleyWeight`. -/
theorem shapleyWeight_def (n s : ℕ) :
    shapleyWeight n s = (s.factorial * (n - s - 1).factorial : ℝ) / (n.factorial : ℝ) := by
  rfl

/-- Every Shapley weight is nonnegative. -/
theorem shapleyWeight_nonneg (n s : ℕ) : 0 ≤ shapleyWeight n s := by
  rw [shapleyWeight_def]
  positivity

/-- Every Shapley weight is strictly positive. -/
theorem shapleyWeight_pos (n s : ℕ) : 0 < shapleyWeight n s := by
  rw [shapleyWeight_def]
  have hs : (0 : ℝ) < (s.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos s)
  have hns : (0 : ℝ) < ((n - s - 1).factorial : ℝ) :=
    Nat.cast_pos.mpr (Nat.factorial_pos (n - s - 1))
  have hn : (0 : ℝ) < (n.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos n)
  positivity

/-- For `s < n`, multiplying `shapleyWeight n s` by the number `(n - 1).choose s` of coalitions of
size `s` in `N \ {i}` yields `1 / n`. -/
theorem choose_pred_mul_shapleyWeight {n s : ℕ} (hs : s < n) :
    ((n - 1).choose s : ℝ) * shapleyWeight n s = 1 / (n : ℝ) := by
  rcases n with _ | m
  · omega
  · have hsm : s ≤ m := Nat.lt_succ_iff.mp hs
    have hsub : m + 1 - s - 1 = m - s := by omega
    have hchoose : (m.choose s : ℝ) * (s.factorial : ℝ) * ((m - s).factorial : ℝ) =
        (m.factorial : ℝ) := by
      exact_mod_cast Nat.choose_mul_factorial_mul_factorial hsm
    have hfac : ((m + 1).factorial : ℝ) = ((m + 1 : ℕ) : ℝ) * (m.factorial : ℝ) := by
      exact_mod_cast Nat.factorial_succ m
    have hm_ne : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
    have hn_ne : ((m + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)
    rw [shapleyWeight_def, Nat.add_sub_cancel, hsub, hfac, ← mul_div_assoc]
    rw [div_eq_div_iff (mul_ne_zero hn_ne hm_ne) hn_ne]
    calc
      (m.choose s : ℝ) * ((s.factorial : ℝ) * ((m - s).factorial : ℝ)) * ((m + 1 : ℕ) : ℝ)
          = ((m.choose s : ℝ) * (s.factorial : ℝ) * ((m - s).factorial : ℝ)) *
              ((m + 1 : ℕ) : ℝ) := by ring
      _ = (m.factorial : ℝ) * ((m + 1 : ℕ) : ℝ) := by rw [hchoose]
      _ = 1 * (((m + 1 : ℕ) : ℝ) * (m.factorial : ℝ)) := by ring

/-- For `s < n`, `(n.choose s : ℝ) * shapleyWeight n s = 1 / ((n - s : ℕ) : ℝ)`. -/
theorem choose_mul_shapleyWeight {n s : ℕ} (hs : s < n) :
    (n.choose s : ℝ) * shapleyWeight n s = 1 / ((n - s : ℕ) : ℝ) := by
  have hle : s ≤ n := hs.le
  have hns_pos : 0 < n - s := Nat.sub_pos_of_lt hs
  have hsucc : n - s = (n - s - 1) + 1 := by omega
  have hchoose : (n.choose s : ℝ) * (s.factorial : ℝ) * ((n - s).factorial : ℝ) =
      (n.factorial : ℝ) := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hle
  have hfac : ((n - s).factorial : ℝ) = ((n - s : ℕ) : ℝ) * ((n - s - 1).factorial : ℝ) := by
    have hnat : (n - s).factorial = (n - s) * (n - s - 1).factorial := by
      conv_lhs => rw [hsucc]
      rw [Nat.factorial_succ, ← hsucc]
    exact_mod_cast hnat
  have hn_ne : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have hns_ne : ((n - s : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hns_pos.ne'
  rw [shapleyWeight_def, ← mul_div_assoc, div_eq_div_iff hn_ne hns_ne]
  calc
    (n.choose s : ℝ) * ((s.factorial : ℝ) * ((n - s - 1).factorial : ℝ)) * ((n - s : ℕ) : ℝ)
        = (n.choose s : ℝ) * (s.factorial : ℝ) *
            (((n - s : ℕ) : ℝ) * ((n - s - 1).factorial : ℝ)) := by ring
    _ = (n.choose s : ℝ) * (s.factorial : ℝ) * ((n - s).factorial : ℝ) := by rw [← hfac]
    _ = 1 * (n.factorial : ℝ) := by rw [hchoose, one_mul]

end ShapleyWeights

/-! ### The Shapley value and linearity -/

section ShapleyValue

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The *Shapley value* `shapleyValue v i` assigned to player `i` in cooperative game `v`, given by
the weighted sum of marginal contributions `v (insert i S) - v S` over all coalitions
`S ⊆ Finset.univ.erase i`. -/
noncomputable def shapleyValue (v : Finset ι → ℝ) (i : ι) : ℝ :=
  ∑ S ∈ (Finset.univ.erase i).powerset,
    shapleyWeight (Fintype.card ι) S.card * (v (insert i S) - v S)

/-- Definitional unfolding of `shapleyValue`. -/
theorem shapleyValue_def (v : Finset ι → ℝ) (i : ι) :
    shapleyValue v i =
      ∑ S ∈ (Finset.univ.erase i).powerset,
        shapleyWeight (Fintype.card ι) S.card * (v (insert i S) - v S) := by
  rfl

/-- The Shapley weights over all subsets `S ⊆ Finset.univ.erase i` sum to `1`. -/
theorem sum_shapleyWeight_powerset_erase (i : ι) :
    ∑ S ∈ (Finset.univ.erase i).powerset, shapleyWeight (Fintype.card ι) S.card = 1 := by
  have hcard_pos : 0 < Fintype.card ι := Fintype.card_pos_iff.mpr ⟨i⟩
  have herase : (Finset.univ.erase i).card = Fintype.card ι - 1 :=
    Finset.card_erase_of_mem (Finset.mem_univ i)
  rw [Finset.sum_powerset_apply_card, herase]
  have hterm : ∀ s ∈ Finset.range (Fintype.card ι - 1 + 1),
      (Fintype.card ι - 1).choose s • shapleyWeight (Fintype.card ι) s =
        1 / (Fintype.card ι : ℝ) := by
    intro s hs
    rw [Finset.mem_range] at hs
    rw [nsmul_eq_mul]
    exact choose_pred_mul_shapleyWeight (by omega)
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hsub : ((Fintype.card ι - 1 + 1 : ℕ) : ℝ) = (Fintype.card ι : ℝ) := by
    exact_mod_cast Nat.sub_add_cancel hcard_pos
  have hne : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hcard_pos.ne'
  rw [hsub, mul_one_div_cancel hne]

/-- The Shapley value of the identically zero game is zero. -/
@[simp, grind =]
theorem shapleyValue_zero : shapleyValue (0 : Finset ι → ℝ) = 0 := by
  ext i
  rw [Pi.zero_apply, shapleyValue_def]
  simp

/-- Additivity of the Shapley value: `shapleyValue (u + w) = shapleyValue u + shapleyValue w`. -/
@[simp, grind =]
theorem shapleyValue_add (u w : Finset ι → ℝ) :
    shapleyValue (u + w) = shapleyValue u + shapleyValue w := by
  ext i
  simp only [Pi.add_apply, shapleyValue_def, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  ring

/-- Scalar homogeneity of the Shapley value: `shapleyValue (c • v) = c • shapleyValue v`. -/
@[simp, grind =]
theorem shapleyValue_smul (c : ℝ) (v : Finset ι → ℝ) :
    shapleyValue (c • v) = c • shapleyValue v := by
  ext i
  simp only [Pi.smul_apply, smul_eq_mul, shapleyValue_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  ring

/-- Finite-sum linearity of `shapleyValue`. -/
theorem shapleyValue_sum {α : Type*} (s : Finset α) (f : α → Finset ι → ℝ) :
    shapleyValue (∑ a ∈ s, f a) = ∑ a ∈ s, shapleyValue (f a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t hat ih =>
    rw [Finset.sum_insert hat, shapleyValue_add, ih, Finset.sum_insert hat]

/-- The Shapley value bundled as an `ℝ`-linear map `(Finset ι → ℝ) →ₗ[ℝ] (ι → ℝ)`. -/
noncomputable def shapleyLinearMap : (Finset ι → ℝ) →ₗ[ℝ] (ι → ℝ) where
  toFun := shapleyValue
  map_add' := shapleyValue_add
  map_smul' := shapleyValue_smul

/-- Evaluating `shapleyLinearMap` at `v` yields `shapleyValue v`. -/
@[simp, grind =]
theorem shapleyLinearMap_apply (v : Finset ι → ℝ) :
    shapleyLinearMap v = shapleyValue v := by
  rfl

/-! ### Average over linear orderings and Shapley axioms -/

/-- Bijection between orderings `σ : Fin (Fintype.card ι) ≃ ι` whose predecessor set for `i` equals
`S` (`i ∉ S`) and pairs of bijections onto `S` and onto `(Finset.univ.erase i) \ S`. -/
private noncomputable def predecessorFiberEquiv (i : ι) {S : Finset ι} (hiS : i ∉ S) :
    {σ : Fin (Fintype.card ι) ≃ ι // predecessors σ i = S} ≃
      (Fin S.card ≃ S) ×
        (Fin (Fintype.card ι - S.card - 1) ≃ ↑((Finset.univ.erase i) \ S)) := by
  let n := Fintype.card ι
  let R : Finset ι := (Finset.univ.erase i) \ S
  have hsub : S ⊆ Finset.univ.erase i :=
    Finset.subset_erase.mpr ⟨Finset.subset_univ S, hiS⟩
  have hn_pos : 0 < n := Fintype.card_pos_iff.mpr ⟨i⟩
  have herase_card : (Finset.univ.erase i).card = n - 1 :=
    Finset.card_erase_of_mem (Finset.mem_univ i)
  have hs_lt : S.card < n := by
    have hle := Finset.card_le_card hsub
    omega
  refine
    { toFun := fun ⟨σ, hσ⟩ ↦
        have hpos : (σ.symm i : ℕ) = S.card := by
          rw [← card_predecessors σ i, hσ]
        ({ toFun := fun a ↦
              ⟨σ ⟨a.val, by omega⟩, by
                have hmem : σ ⟨a.val, by omega⟩ ∈ predecessors σ i := by
                  rw [mem_predecessors_iff, Fin.lt_def, hpos]
                  simp
                exact hσ ▸ hmem⟩
           invFun := fun x ↦
              ⟨(σ.symm x.1 : ℕ), by
                have hx : x.1 ∈ predecessors σ i := hσ ▸ x.2
                rw [mem_predecessors_iff, Fin.lt_def, hpos] at hx
                exact hx⟩
           left_inv := fun a ↦ by ext; simp
           right_inv := fun x ↦ by ext; simp },
         { toFun := fun b ↦
              ⟨σ ⟨S.card + 1 + b.val, by omega⟩, by
                rw [Finset.mem_sdiff, Finset.mem_erase]
                refine ⟨⟨?_, Finset.mem_univ _⟩, ?_⟩
                · intro heq
                  have hv := congrArg (fun j ↦ (σ.symm j : ℕ)) heq
                  simp only [Equiv.symm_apply_apply, hpos] at hv
                  omega
                · intro hmemS
                  have hmemP : σ ⟨S.card + 1 + b.val, by omega⟩ ∈ predecessors σ i :=
                    hσ.symm ▸ hmemS
                  rw [mem_predecessors_iff, Fin.lt_def, hpos] at hmemP
                  simp only [Equiv.symm_apply_apply] at hmemP
                  omega⟩
           invFun := fun y ↦
              ⟨(σ.symm y.1 : ℕ) - S.card - 1, by
                have hyR := y.2
                rw [Finset.mem_sdiff, Finset.mem_erase] at hyR
                have hne_pos : (σ.symm y.1 : ℕ) ≠ S.card := by
                  intro heq
                  apply hyR.1.1
                  apply σ.symm.injective
                  ext
                  omega
                have hnlt : ¬ (σ.symm y.1 : ℕ) < S.card := by
                  rw [← hpos, ← Fin.lt_def, ← mem_predecessors_iff, hσ]
                  exact hyR.2
                have hlt_n : (σ.symm y.1 : ℕ) < n := (σ.symm y.1).isLt
                omega⟩
           left_inv := fun b ↦ by
              ext
              simp only [Equiv.symm_apply_apply]
              omega
           right_inv := fun y ↦ by
              have hyR := y.2
              rw [Finset.mem_sdiff, Finset.mem_erase] at hyR
              have hne_pos : (σ.symm y.1 : ℕ) ≠ S.card := by
                intro heq
                apply hyR.1.1
                apply σ.symm.injective
                ext
                omega
              have hnlt : ¬ (σ.symm y.1 : ℕ) < S.card := by
                have hpos' : (σ.symm i : ℕ) = S.card := by
                  rw [← card_predecessors σ i, hσ]
                rw [← hpos', ← Fin.lt_def, ← mem_predecessors_iff, hσ]
                exact hyR.2
              ext
              dsimp only
              have hidx : (⟨S.card + 1 + ((σ.symm y.1 : ℕ) - S.card - 1), by omega⟩ : Fin n) =
                  σ.symm y.1 := by
                ext
                dsimp
                omega
              rw [hidx, σ.apply_symm_apply] })
      invFun := fun ⟨e₁, e₂⟩ ↦
        let fwd : Fin n → ι := fun m ↦
          if hm : m.val < S.card then (e₁ ⟨m.val, hm⟩).1
          else if hm2 : m.val = S.card then i
          else (e₂ ⟨m.val - S.card - 1, by omega⟩).1
        let bwd : ι → Fin n := fun j ↦
          if hjS : j ∈ S then ⟨(e₁.symm ⟨j, hjS⟩).val, by omega⟩
          else if hji : j = i then ⟨S.card, hs_lt⟩
          else
            ⟨S.card + 1 +
                (e₂.symm ⟨j, Finset.mem_sdiff.mpr
                  ⟨Finset.mem_erase.mpr ⟨hji, Finset.mem_univ j⟩, hjS⟩⟩).val,
              by
                have hlt := (e₂.symm ⟨j, Finset.mem_sdiff.mpr
                  ⟨Finset.mem_erase.mpr ⟨hji, Finset.mem_univ j⟩, hjS⟩⟩).isLt
                omega⟩
        have hleft : Function.LeftInverse bwd fwd := by
          intro m
          ext
          dsimp only [fwd, bwd]
          by_cases hm : m.val < S.card
          · have hmS : (e₁ ⟨m.val, hm⟩).1 ∈ S := (e₁ ⟨m.val, hm⟩).2
            simp [hm, hmS]
          · by_cases hm2 : m.val = S.card
            · simp [hm2, hiS]
            · have hmemR := (e₂ ⟨m.val - S.card - 1, by omega⟩).2
              have hnS : (e₂ ⟨m.val - S.card - 1, by omega⟩).1 ∉ S :=
                (Finset.mem_sdiff.mp hmemR).2
              have hni : (e₂ ⟨m.val - S.card - 1, by omega⟩).1 ≠ i :=
                (Finset.mem_erase.mp (Finset.mem_sdiff.mp hmemR).1).1
              simp only [hm, hm2, hnS, hni, ↓reduceDIte, Subtype.coe_eta, Equiv.symm_apply_apply]
              omega
        have hright : Function.RightInverse bwd fwd := by
          intro j
          dsimp only [fwd, bwd]
          by_cases hjS : j ∈ S
          · simp [hjS, (e₁.symm ⟨j, hjS⟩).isLt]
          · by_cases hji : j = i
            · subst hji
              simp [hiS]
            · have hnlt : ¬ S.card + 1 +
                  (e₂.symm ⟨j, Finset.mem_sdiff.mpr
                    ⟨Finset.mem_erase.mpr ⟨hji, Finset.mem_univ j⟩, hjS⟩⟩).val < S.card := by omega
              have hneq : S.card + 1 +
                  (e₂.symm ⟨j, Finset.mem_sdiff.mpr
                    ⟨Finset.mem_erase.mpr ⟨hji, Finset.mem_univ j⟩, hjS⟩⟩).val ≠ S.card := by omega
              simp only [hjS, hji, ↓reduceDIte, hnlt, hneq]
              have hsub_eq :
                  (⟨S.card + 1 +
                      (e₂.symm ⟨j, Finset.mem_sdiff.mpr
                        ⟨Finset.mem_erase.mpr ⟨hji, Finset.mem_univ j⟩, hjS⟩⟩).val - S.card - 1,
                    by omega⟩ : Fin (n - S.card - 1)) =
                    e₂.symm ⟨j, Finset.mem_sdiff.mpr
                      ⟨Finset.mem_erase.mpr ⟨hji, Finset.mem_univ j⟩, hjS⟩⟩ := by
                ext
                dsimp
                omega
              rw [hsub_eq, Equiv.apply_symm_apply]
        ⟨⟨fwd, bwd, hleft, hright⟩, by
          ext j
          rw [mem_predecessors_iff]
          change bwd j < bwd i ↔ j ∈ S
          have hbwd_i : bwd i = ⟨S.card, hs_lt⟩ := by simp [bwd, hiS]
          rw [hbwd_i, Fin.lt_def]
          dsimp only [bwd]
          by_cases hjS : j ∈ S
          · simp [hjS, (e₁.symm ⟨j, hjS⟩).isLt]
          · by_cases hji : j = i
            · subst hji
              simp [hiS]
            · simp only [hjS, hji, ↓reduceDIte, iff_false]
              exact Nat.not_lt.mpr (Nat.le_trans (Nat.le_succ _) (Nat.le_add_right _ _))⟩
      left_inv := fun ⟨σ, hσ⟩ ↦ by
        have hpos : (σ.symm i : ℕ) = S.card := by
          rw [← card_predecessors σ i, hσ]
        ext m
        dsimp only [Equiv.coe_fn_mk]
        split_ifs with hm hm2
        · rfl
        · apply σ.symm.injective
          ext
          simp [hm2, hpos]
        · congr 1
          ext
          dsimp
          omega
      right_inv := fun ⟨e₁, e₂⟩ ↦ by
        refine Prod.ext ?_ ?_
        · ext a
          dsimp only [Equiv.coe_fn_mk]
          simp [a.isLt]
        · ext b
          dsimp only [Equiv.coe_fn_mk]
          have hnlt : ¬ S.card + 1 + b.val < S.card := by omega
          have hneq : S.card + 1 + b.val ≠ S.card := by omega
          simp only [hnlt, hneq, ↓reduceDIte]
          congr 2
          ext
          dsimp
          omega }

private lemma card_filter_predecessors_eq (i : ι) {S : Finset ι} (hiS : i ∉ S) :
    (Finset.univ.filter fun σ : Fin (Fintype.card ι) ≃ ι ↦ predecessors σ i = S).card =
      S.card.factorial * (Fintype.card ι - S.card - 1).factorial := by
  rw [← Fintype.card_subtype]
  rw [Fintype.card_congr (predecessorFiberEquiv i hiS), Fintype.card_prod]
  let R : Finset ι := (Finset.univ.erase i) \ S
  have hsub : S ⊆ Finset.univ.erase i :=
    Finset.subset_erase.mpr ⟨Finset.subset_univ S, hiS⟩
  have hn_pos : 0 < Fintype.card ι := Fintype.card_pos_iff.mpr ⟨i⟩
  have herase_card : (Finset.univ.erase i).card = Fintype.card ι - 1 :=
    Finset.card_erase_of_mem (Finset.mem_univ i)
  have hR_card : R.card = Fintype.card ι - S.card - 1 := by
    have hsdiff : R.card + S.card = (Finset.univ.erase i).card :=
      Finset.card_sdiff_add_card_eq_card hsub
    rw [herase_card] at hsdiff
    omega
  have hcardS : Fintype.card (Fin S.card ≃ S) = S.card.factorial := by
    have eS : Fin S.card ≃ S := (Fintype.equivFinOfCardEq (Fintype.card_coe S)).symm
    rw [Fintype.card_equiv eS, Fintype.card_fin]
  have hcardR : Fintype.card (Fin (Fintype.card ι - S.card - 1) ≃ R) =
      (Fintype.card ι - S.card - 1).factorial := by
    have hcard_eq : Fintype.card R = Fintype.card ι - S.card - 1 := by
      rw [Fintype.card_coe, hR_card]
    have eR : Fin (Fintype.card ι - S.card - 1) ≃ R :=
      (Fintype.equivFinOfCardEq hcard_eq).symm
    rw [Fintype.card_equiv eR, Fintype.card_fin]
  rw [hcardS, hcardR]

/-- **Random-Order Representation of the Shapley Value**: `shapleyValue v i` equals the uniform
average of player `i`'s marginal contributions across all `(Fintype.card ι)!` linear orderings
`σ : Fin (Fintype.card ι) ≃ ι`. -/
theorem shapleyValue_eq_avg_marginalVector (v : Finset ι → ℝ) (i : ι) :
    shapleyValue v i =
      (1 / ((Fintype.card ι).factorial : ℝ)) *
        ∑ σ : Fin (Fintype.card ι) ≃ ι, marginalVector v σ i := by
  have hmaps : ∀ σ ∈ (Finset.univ : Finset (Fin (Fintype.card ι) ≃ ι)),
      predecessors σ i ∈ (Finset.univ.erase i).powerset := by
    intro σ _
    rw [Finset.mem_powerset, Finset.subset_erase]
    exact ⟨Finset.subset_univ _, notMem_predecessors_self σ i⟩
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  rw [shapleyValue_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun S hS ↦ ?_
  rw [Finset.mem_powerset, Finset.subset_erase] at hS
  have hterm : ∀ σ ∈ Finset.univ.filter
      (fun σ : Fin (Fintype.card ι) ≃ ι ↦ predecessors σ i = S),
      marginalVector v σ i = v (insert i S) - v S := by
    intro σ hσ
    rw [Finset.mem_filter] at hσ
    rw [marginalVector_def, hσ.2]
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, card_filter_predecessors_eq i hS.2,
    nsmul_eq_mul, shapleyWeight_def]
  push_cast
  ring

/-- The sum of the Shapley values across all players equals `v Finset.univ - v ∅`. -/
theorem sum_shapleyValue_eq (v : Finset ι → ℝ) :
    ∑ i : ι, shapleyValue v i = v Finset.univ - v ∅ := by
  simp_rw [shapleyValue_eq_avg_marginalVector, ← Finset.mul_sum]
  rw [Finset.sum_comm]
  simp_rw [sum_marginalVector]
  rw [Finset.sum_const, Finset.card_univ,
    Fintype.card_equiv (Fintype.equivFin ι).symm, Fintype.card_fin, nsmul_eq_mul]
  have hne : ((Fintype.card ι).factorial : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  field_simp

/-- **Efficiency of the Shapley Value**: for every grounded cooperative game `v`, `shapleyValue v`
is efficient (`∑ i, shapleyValue v i = v Finset.univ`). -/
theorem isEfficient_shapleyValue {v : Finset ι → ℝ} (hg : IsGrounded v) :
    IsEfficient v (shapleyValue v) := by
  rw [isEfficient_iff, sum_shapleyValue_eq, isGrounded_iff.mp hg, sub_zero]

/-- **Null-Player Property**: if player `i` contributes zero marginal worth to every coalition not
containing `i`, then `shapleyValue v i = 0`. -/
theorem shapleyValue_eq_zero_of_nullPlayer {v : Finset ι → ℝ} {i : ι}
    (hnull : ∀ S : Finset ι, i ∉ S → v (insert i S) = v S) :
    shapleyValue v i = 0 := by
  rw [shapleyValue_def]
  refine Finset.sum_eq_zero fun S hS ↦ ?_
  rw [Finset.mem_powerset, Finset.subset_erase] at hS
  rw [hnull S hS.2, sub_self, mul_zero]

/-- **Permutation Equivariance (Symmetry)**: permuting players by `π : Equiv.Perm ι` permutes their
Shapley values accordingly. -/
theorem shapleyValue_comp_perm (v : Finset ι → ℝ) (π : Equiv.Perm ι) (i : ι) :
    shapleyValue (fun S ↦ v (S.map π.toEmbedding)) i = shapleyValue v (π i) := by
  rw [shapleyValue_def, shapleyValue_def]
  refine Finset.sum_bij (fun S _ ↦ S.map π.toEmbedding) ?_ ?_ ?_ ?_
  · intro S hS
    rw [Finset.mem_powerset, Finset.subset_erase] at hS ⊢
    refine ⟨Finset.subset_univ _, ?_⟩
    rw [Finset.mem_map_equiv]
    simpa using hS.2
  · intro S₁ _ S₂ _ h12
    ext x
    have hmem := Finset.ext_iff.mp h12 (π x)
    simpa using hmem
  · intro T hT
    rw [Finset.mem_powerset, Finset.subset_erase] at hT
    refine ⟨T.map π.symm.toEmbedding, ?_, ?_⟩
    · rw [Finset.mem_powerset, Finset.subset_erase]
      refine ⟨Finset.subset_univ _, ?_⟩
      rw [Finset.mem_map_equiv]
      simpa using hT.2
    · ext x
      simp
  · intro S _
    simp only [Finset.card_map, Finset.map_insert, Equiv.coe_toEmbedding]

end ShapleyValue

private lemma map_swap_eq_self {ι : Type*} [DecidableEq ι] {S : Finset ι} {i j : ι}
    (hij : i ∈ S ↔ j ∈ S) :
    S.map (Equiv.swap i j).toEmbedding = S := by
  ext x
  rw [Finset.mem_map_equiv, Equiv.symm_swap]
  by_cases hxi : x = i
  · subst hxi; simpa using hij.symm
  · by_cases hxj : x = j
    · subst hxj; simpa using hij
    · rw [Equiv.swap_apply_of_ne_of_ne hxi hxj]

private lemma map_swap_eq_of_symmetric {ι : Type*} [DecidableEq ι] {v : Finset ι → ℝ} {i j : ι}
    (hsym : ∀ S : Finset ι, i ∉ S → j ∉ S → v (insert i S) = v (insert j S))
    (S : Finset ι) :
    v (S.map (Equiv.swap i j).toEmbedding) = v S := by
  by_cases hi : i ∈ S <;> by_cases hj : j ∈ S
  · rw [map_swap_eq_self (iff_of_true hi hj)]
  · let R : Finset ι := S.erase i
    have hiR : i ∉ R := Finset.notMem_erase i S
    have hjR : j ∉ R := fun h ↦ hj (Finset.mem_of_mem_erase h)
    rw [← Finset.insert_erase hi, Finset.map_insert, Equiv.coe_toEmbedding,
      Equiv.swap_apply_left, map_swap_eq_self (iff_of_false hiR hjR)]
    exact (hsym R hiR hjR).symm
  · let R : Finset ι := S.erase j
    have hjR : j ∉ R := Finset.notMem_erase j S
    have hiR : i ∉ R := fun h ↦ hi (Finset.mem_of_mem_erase h)
    rw [← Finset.insert_erase hj, Finset.map_insert, Equiv.coe_toEmbedding,
      Equiv.swap_apply_right, map_swap_eq_self (iff_of_false hiR hjR)]
    exact hsym R hiR hjR
  · rw [map_swap_eq_self (iff_of_false hi hj)]

/-- **Equal Treatment of Symmetric Players**: if players `i` and `j` make identical marginal
contributions to every coalition containing neither `i` nor `j`, then
`shapleyValue v i = shapleyValue v j`. -/
theorem shapleyValue_eq_of_symmetric {ι : Type*} [Fintype ι] [DecidableEq ι]
    {v : Finset ι → ℝ} {i j : ι}
    (hsym : ∀ S : Finset ι, i ∉ S → j ∉ S → v (insert i S) = v (insert j S)) :
    shapleyValue v i = shapleyValue v j := by
  have hinv : (fun S ↦ v (S.map (Equiv.swap i j).toEmbedding)) = v := by
    ext S
    exact map_swap_eq_of_symmetric hsym S
  calc
    shapleyValue v i
        = shapleyValue (fun S ↦ v (S.map (Equiv.swap i j).toEmbedding)) i := by rw [hinv]
    _ = shapleyValue v (Equiv.swap i j i) := shapleyValue_comp_perm v (Equiv.swap i j) i
    _ = shapleyValue v j := by rw [Equiv.swap_apply_left]

/-!
# Equitable Core Allocations: Equal Profit Method and Contribution-Based Allocation

This module develops two minimax linear-programming core-selection mechanisms for
transferable-utility cooperative games under standard Lean axioms:

- **Equal Profit Method (`IsEPMFeasible`, `IsEPMOptimal`, Frisk et al. 2010)**: relative profit
  gains (`relProfitGain`), pairwise relative profit differences (`relProfitDiff`), EPM feasibility
  with strictly positive standalone singleton worths (`IsEPMFeasible.singleton_pos`) and minimax
  optimality, spread nonnegativity (`IsEPMFeasible.alpha_nonneg`), feasibility equivalence with
  core nonemptiness under positive singleton worths (`exists_isEPMFeasible_iff_coreSet_nonempty`),
  Weierstrass compactness attainment of optimal EPM allocations (`exists_isEPMOptimal`), and
  zero-spread proportional-worth characterizations (`isEPMFeasible_zero_iff`,
  `eq_of_isEPMFeasible_zero`).
- **Contribution-Based Allocation (`contribWeight`, `IsCBAFeasible`, `IsCBAOptimal`, Dai & Chen
  2012)**: two-parameter normalized contribution weights (`contribWeight`, `contribWeight_pos`,
  `sum_contribWeight_eq_one`), CBA feasibility with strictly positive weights
  (`IsCBAFeasible.weight_pos`) and minimax optimality, spread nonnegativity
  (`IsCBAFeasible.beta_nonneg`), feasibility equivalence with the nonnegative core under positive
  weights (`exists_isCBAFeasible_iff`, `exists_isCBAFeasible_iff_coreSet_nonempty`), Weierstrass
  compactness attainment (`exists_isCBAOptimal`, `exists_isCBAOptimal_of_singleton_nonneg`), and
  zero-spread closed-form surplus sharing (`isCBAFeasible_zero_iff`,
  `eq_surplusShare_of_isCBAFeasible_zero`).

## Main declarations

- `CooperativeGame.relProfitGain`, `CooperativeGame.relProfitDiff`,
  `CooperativeGame.relProfitGain_eq_div_sub_one`,
  `CooperativeGame.relProfitGain_sub_eq_relProfitDiff`: relative profit gains and pairwise relative
  profit differences.
- `CooperativeGame.IsEPMFeasible`, `CooperativeGame.IsEPMOptimal`,
  `CooperativeGame.IsEPMFeasible.singleton_pos`, `CooperativeGame.IsEPMFeasible.alpha_nonneg`,
  `CooperativeGame.exists_isEPMFeasible_iff_coreSet_nonempty`,
  `CooperativeGame.not_exists_isEPMFeasible_of_coreSet_eq_empty`,
  `CooperativeGame.exists_isEPMOptimal`, `CooperativeGame.isEPMFeasible_zero_iff`,
  `CooperativeGame.eq_of_isEPMFeasible_zero`: Equal Profit Method feasibility, compactness
  attainment, and zero-spread characterization.
- `CooperativeGame.contribWeight`, `CooperativeGame.contribWeight_pos`,
  `CooperativeGame.contribWeight_pos_of_forall_pos`, `CooperativeGame.sum_contribWeight_eq_one`:
  two-parameter normalized contribution weights.
- `CooperativeGame.IsCBAFeasible`, `CooperativeGame.IsCBAOptimal`,
  `CooperativeGame.IsCBAFeasible.weight_pos`, `CooperativeGame.IsCBAFeasible.beta_nonneg`,
  `CooperativeGame.exists_isCBAFeasible_iff`,
  `CooperativeGame.exists_isCBAFeasible_iff_coreSet_nonempty`,
  `CooperativeGame.not_exists_isCBAFeasible_of_coreSet_eq_empty`,
  `CooperativeGame.exists_isCBAOptimal`,
  `CooperativeGame.exists_isCBAOptimal_of_singleton_nonneg`,
  `CooperativeGame.isCBAFeasible_zero_iff`,
  `CooperativeGame.eq_surplusShare_of_isCBAFeasible_zero`: Contribution-Based Allocation
  feasibility, compactness attainment, and closed-form zero-spread surplus sharing.
-/




/-! ### Private topological and pairwise-difference helpers -/

private lemma continuous_finset_sup' {α X : Type*} [TopologicalSpace X] {s : Finset α}
    (hs : s.Nonempty) {f : α → X → ℝ} (hf : ∀ a ∈ s, Continuous (f a)) :
    Continuous fun x ↦ s.sup' hs (fun a ↦ f a x) := by
  classical
  induction hs using Finset.Nonempty.cons_induction with
  | singleton a =>
    simpa using hf a (Finset.mem_singleton_self a)
  | cons a t hat ht ih =>
    simp_rw [Finset.sup'_cons ht]
    exact (hf a (Finset.mem_cons_self a t)).max
      (ih fun b hb ↦ hf b (Finset.mem_cons_of_mem hb))

private lemma pairwise_sub_le_two_mul_sum_abs {ι : Type*} [Fintype ι] (u : ι → ℝ) (i j : ι) :
    u i - u j ≤ 2 * ∑ k : ι, |u k| := by
  have hi : |u i| ≤ ∑ k : ι, |u k| :=
    Finset.single_le_sum (fun k _ ↦ abs_nonneg (u k)) (Finset.mem_univ i)
  have hj : |u j| ≤ ∑ k : ι, |u k| :=
    Finset.single_le_sum (fun k _ ↦ abs_nonneg (u k)) (Finset.mem_univ j)
  have h1 : u i ≤ |u i| := le_abs_self (u i)
  have h2 : -u j ≤ |u j| := neg_le_abs (u j)
  linarith

private lemma forall_sub_le_zero_iff_eq {ι : Type*} (u : ι → ℝ) :
    (∀ i j : ι, u i - u j ≤ 0) ↔ ∀ i j : ι, u i = u j := by
  constructor
  · intro h i j
    exact le_antisymm (sub_nonpos.mp (h i j)) (sub_nonpos.mp (h j i))
  · intro h i j
    rw [h i j, sub_self]

/-! ### Equal Profit Method (Frisk et al. 2010) -/

section EqualProfitMethod

variable {ι : Type*}

/-- Relative profit gain `(x i - v {i}) / v {i}` of player `i` above its standalone worth
`v {i}`. -/
noncomputable def relProfitGain (v : Finset ι → ℝ) (x : ι → ℝ) (i : ι) : ℝ :=
  (x i - v {i}) / v {i}

/-- Definitional unfolding of `relProfitGain`. -/
theorem relProfitGain_def (v : Finset ι → ℝ) (x : ι → ℝ) (i : ι) :
    relProfitGain v x i = (x i - v {i}) / v {i} := by
  rfl

/-- At the standalone payoff profile `k ↦ v {k}`, every player's relative profit gain vanishes. -/
@[simp]
theorem relProfitGain_singleton_self (v : Finset ι → ℝ) (i : ι) :
    relProfitGain v (fun k ↦ v {k}) i = 0 := by
  rw [relProfitGain_def]
  simp

/-- Pairwise relative profit difference `x i / v {i} - x j / v {j}` between players `i` and `j`. -/
noncomputable def relProfitDiff (v : Finset ι → ℝ) (x : ι → ℝ) (i j : ι) : ℝ :=
  x i / v {i} - x j / v {j}

/-- Definitional unfolding of `relProfitDiff`. -/
theorem relProfitDiff_def (v : Finset ι → ℝ) (x : ι → ℝ) (i j : ι) :
    relProfitDiff v x i j = x i / v {i} - x j / v {j} := by
  rfl

/-- Diagonal pairwise relative profit difference vanishes. -/
@[simp, grind =]
theorem relProfitDiff_self (v : Finset ι → ℝ) (x : ι → ℝ) (i : ι) :
    relProfitDiff v x i i = 0 := by
  rw [relProfitDiff_def]
  simp

/-- Antisymmetry of `relProfitDiff` upon swapping players `i` and `j`. -/
theorem relProfitDiff_antisymm (v : Finset ι → ℝ) (x : ι → ℝ) (i j : ι) :
    relProfitDiff v x i j = -relProfitDiff v x j i := by
  rw [relProfitDiff_def, relProfitDiff_def]
  ring

/-- When `v {i} ≠ 0`, `relProfitGain v x i` equals `x i / v {i} - 1`. -/
theorem relProfitGain_eq_div_sub_one {v : Finset ι → ℝ} {x : ι → ℝ} {i : ι}
    (hv : v {i} ≠ 0) :
    relProfitGain v x i = x i / v {i} - 1 := by
  rw [relProfitGain_def, sub_div, div_self hv]

/-- When `v {i} ≠ 0` and `v {j} ≠ 0`, the difference of relative profit gains equals
`relProfitDiff v x i j`. -/
theorem relProfitGain_sub_eq_relProfitDiff {v : Finset ι → ℝ} {x : ι → ℝ} {i j : ι}
    (hvi : v {i} ≠ 0) (hvj : v {j} ≠ 0) :
    relProfitGain v x i - relProfitGain v x j = relProfitDiff v x i j := by
  rw [relProfitGain_eq_div_sub_one hvi, relProfitGain_eq_div_sub_one hvj, relProfitDiff_def]
  ring

section Fintype

variable [Fintype ι]

/-- Feasibility predicate for the Frisk et al. (2010) *Equal Profit Method* (EPM) minimax linear
program: every player has strictly positive standalone worth `0 < v {i}`, and `(α, x)` satisfies
`x i / v {i} - x j / v {j} ≤ α` for all `i, j`, `x ∈ coreSet v`, and `0 ≤ x i` for all `i`. -/
def IsEPMFeasible (v : Finset ι → ℝ) (α : ℝ) (x : ι → ℝ) : Prop :=
  (∀ i : ι, 0 < v {i}) ∧ (∀ i j : ι, x i / v {i} - x j / v {j} ≤ α) ∧
    IsInCore v x ∧ ∀ i : ι, 0 ≤ x i

/-- Definitional unfolding of `IsEPMFeasible`. -/
theorem isEPMFeasible_def (v : Finset ι → ℝ) (α : ℝ) (x : ι → ℝ) :
    IsEPMFeasible v α x =
      ((∀ i : ι, 0 < v {i}) ∧ (∀ i j : ι, x i / v {i} - x j / v {j} ≤ α) ∧
        IsInCore v x ∧ ∀ i : ι, 0 ≤ x i) := by
  rfl

/-- Characterization of `IsEPMFeasible` via positive singleton worths, spread bounds, core
membership, and coordinate nonnegativity. -/
@[simp, grind =]
theorem isEPMFeasible_iff {v : Finset ι → ℝ} {α : ℝ} {x : ι → ℝ} :
    IsEPMFeasible v α x ↔
      (∀ i : ι, 0 < v {i}) ∧ (∀ i j : ι, x i / v {i} - x j / v {j} ≤ α) ∧
        IsInCore v x ∧ ∀ i : ι, 0 ≤ x i :=
  Iff.rfl

/-- Optimality predicate for the Equal Profit Method: `(α, x)` is EPM-feasible and achieves the
minimum spread `α ≤ α'` among all EPM-feasible pairs `(α', x')`. -/
def IsEPMOptimal (v : Finset ι → ℝ) (α : ℝ) (x : ι → ℝ) : Prop :=
  IsEPMFeasible v α x ∧ ∀ α' x', IsEPMFeasible v α' x' → α ≤ α'

/-- Definitional unfolding of `IsEPMOptimal`. -/
theorem isEPMOptimal_def (v : Finset ι → ℝ) (α : ℝ) (x : ι → ℝ) :
    IsEPMOptimal v α x = (IsEPMFeasible v α x ∧ ∀ α' x', IsEPMFeasible v α' x' → α ≤ α') := by
  rfl

/-- Characterization of `IsEPMOptimal` via feasibility and minimum spread. -/
@[simp, grind =]
theorem isEPMOptimal_iff {v : Finset ι → ℝ} {α : ℝ} {x : ι → ℝ} :
    IsEPMOptimal v α x ↔ IsEPMFeasible v α x ∧ ∀ α' x', IsEPMFeasible v α' x' → α ≤ α' :=
  Iff.rfl

/-- Strict positivity of standalone singleton worths from `IsEPMFeasible`. -/
theorem IsEPMFeasible.singleton_pos {v : Finset ι → ℝ} {α : ℝ} {x : ι → ℝ}
    (h : IsEPMFeasible v α x) (i : ι) :
    0 < v {i} :=
  (isEPMFeasible_iff.mp h).1 i

/-- Pairwise relative profit bound from `IsEPMFeasible`. -/
theorem IsEPMFeasible.spread_le {v : Finset ι → ℝ} {α : ℝ} {x : ι → ℝ}
    (h : IsEPMFeasible v α x) (i j : ι) :
    x i / v {i} - x j / v {j} ≤ α :=
  (isEPMFeasible_iff.mp h).2.1 i j

/-- Core membership from `IsEPMFeasible`. -/
theorem IsEPMFeasible.isInCore {v : Finset ι → ℝ} {α : ℝ} {x : ι → ℝ}
    (h : IsEPMFeasible v α x) :
    IsInCore v x :=
  (isEPMFeasible_iff.mp h).2.2.1

/-- Coordinate nonnegativity from `IsEPMFeasible`. -/
theorem IsEPMFeasible.nonneg {v : Finset ι → ℝ} {α : ℝ} {x : ι → ℝ}
    (h : IsEPMFeasible v α x) (i : ι) :
    0 ≤ x i :=
  (isEPMFeasible_iff.mp h).2.2.2 i

/-- Over a nonempty player set, any EPM-feasible spread bound `α` is nonnegative. -/
theorem IsEPMFeasible.alpha_nonneg [Nonempty ι] {v : Finset ι → ℝ} {α : ℝ} {x : ι → ℝ}
    (h : IsEPMFeasible v α x) :
    0 ≤ α := by
  obtain ⟨i⟩ := ‹Nonempty ι›
  have hself := h.spread_le i i
  linarith

/-- If Gillies' core is empty, no EPM-feasible pair exists. -/
theorem not_exists_isEPMFeasible_of_coreSet_eq_empty {v : Finset ι → ℝ}
    (hempty : coreSet v = ∅) :
    ¬ ∃ α x, IsEPMFeasible v α x := by
  rintro ⟨α, x, h⟩
  have hmem : x ∈ coreSet v := isInCore_iff.mp h.isInCore
  rw [hempty] at hmem
  exact Set.notMem_empty x hmem

/-- When every player has strictly positive standalone worth `0 < v {i}`, an EPM-feasible pair
exists if and only if Gillies' core `coreSet v` is nonempty. -/
theorem exists_isEPMFeasible_iff_coreSet_nonempty {v : Finset ι → ℝ}
    (hv : ∀ i : ι, 0 < v {i}) :
    (∃ α x, IsEPMFeasible v α x) ↔ (coreSet v).Nonempty := by
  constructor
  · rintro ⟨α, x, h⟩
    exact ⟨x, isInCore_iff.mp h.isInCore⟩
  · rintro ⟨x, hx⟩
    have hxc : IsInCore v x := isInCore_iff.mpr hx
    refine ⟨2 * ∑ k : ι, |x k / v {k}|, x,
      isEPMFeasible_iff.mpr ⟨hv, ?_, hxc, fun i ↦ (hv i).le.trans (hxc.singleton_le i)⟩⟩
    intro i j
    exact pairwise_sub_le_two_mul_sum_abs (fun k ↦ x k / v {k}) i j

/-- **Weierstrass Compactness Attainment for EPM**: over a nonempty player set with positive
singleton worths `0 < v {i}`, if `coreSet v` is nonempty, then an EPM-optimal core allocation
exists. -/
theorem exists_isEPMOptimal [Nonempty ι] {v : Finset ι → ℝ} (hv : ∀ i : ι, 0 < v {i})
    (hne : (coreSet v).Nonempty) :
    ∃ α x, IsEPMOptimal v α x := by
  have hp_ne : (Finset.univ ×ˢ Finset.univ : Finset (ι × ι)).Nonempty :=
    Finset.univ_nonempty.product Finset.univ_nonempty
  let spread : (ι → ℝ) → ℝ := fun x ↦
    (Finset.univ ×ˢ Finset.univ).sup' hp_ne fun p ↦ x p.1 / v {p.1} - x p.2 / v {p.2}
  have hcont : Continuous spread := by
    refine continuous_finset_sup' hp_ne fun p _ ↦ ?_
    have h1 : Continuous fun x : ι → ℝ ↦ x p.1 := continuous_apply p.1
    have h2 : Continuous fun x : ι → ℝ ↦ x p.2 := continuous_apply p.2
    exact (h1.div_const (v {p.1})).sub (h2.div_const (v {p.2}))
  obtain ⟨x, hx_mem, hx_min⟩ := (isCompact_coreSet v).exists_isMinOn hne hcont.continuousOn
  have hxc : IsInCore v x := isInCore_iff.mpr hx_mem
  refine ⟨spread x, x, isEPMOptimal_iff.mpr
    ⟨isEPMFeasible_iff.mpr ⟨hv, ?_, hxc, fun i ↦ (hv i).le.trans (hxc.singleton_le i)⟩, ?_⟩⟩
  · intro i j
    exact Finset.le_sup' (f := fun p : ι × ι ↦ x p.1 / v {p.1} - x p.2 / v {p.2}) (b := (i, j))
      (Finset.mem_product.mpr ⟨Finset.mem_univ i, Finset.mem_univ j⟩)
  · intro α' x' h'
    have hx'_le : spread x ≤ spread x' := hx_min (isInCore_iff.mp h'.isInCore)
    have hα' : spread x' ≤ α' :=
      Finset.sup'_le hp_ne _ fun p _ ↦ h'.spread_le p.1 p.2
    exact hx'_le.trans hα'

/-- Zero-spread EPM feasibility holds if and only if standalone worths are strictly positive and
`x` is a nonnegative core allocation whose relative payoffs `x i / v {i}` are equal across all
players. -/
theorem isEPMFeasible_zero_iff {v : Finset ι → ℝ} {x : ι → ℝ} :
    IsEPMFeasible v 0 x ↔
      (∀ i : ι, 0 < v {i}) ∧ (∀ i j : ι, x i / v {i} = x j / v {j}) ∧
        IsInCore v x ∧ ∀ i : ι, 0 ≤ x i := by
  rw [isEPMFeasible_iff, forall_sub_le_zero_iff_eq (fun i ↦ x i / v {i})]

/-- Closed-form proportional-worth formula for any zero-spread EPM-feasible allocation. -/
theorem eq_of_isEPMFeasible_zero {v : Finset ι → ℝ} {x : ι → ℝ}
    (h0 : IsEPMFeasible v 0 x) (i : ι) :
    x i = v {i} * (v Finset.univ / ∑ k : ι, v {k}) := by
  have hvk : ∀ k : ι, v {k} ≠ 0 := fun k ↦ (h0.singleton_pos k).ne'
  have hsum_pos : 0 < ∑ k : ι, v {k} :=
    Finset.sum_pos (fun k _ ↦ h0.singleton_pos k) ⟨i, Finset.mem_univ i⟩
  have hsum : ∑ k : ι, v {k} ≠ 0 := hsum_pos.ne'
  rcases isEPMFeasible_zero_iff.mp h0 with ⟨_, heq, hcore, _⟩
  have hxk : ∀ k : ι, x k = v {k} * (x i / v {i}) := by
    intro k
    have hk := heq k i
    rw [div_eq_iff (hvk k)] at hk
    linarith
  have heff : ∑ k : ι, x k = v Finset.univ := isEfficient_iff.mp hcore.isEfficient
  have htot : (∑ k : ι, v {k}) * (x i / v {i}) = v Finset.univ := by
    rw [Finset.sum_mul, ← Finset.sum_congr rfl fun k _ ↦ hxk k, heff]
  have hratio : x i / v {i} = v Finset.univ / ∑ k : ι, v {k} := by
    rw [eq_div_iff hsum]
    linarith
  rw [← hratio]
  exact (mul_div_cancel₀ (x i) (hvk i)).symm

end Fintype

end EqualProfitMethod

/-! ### Contribution-Based Allocation (Dai & Chen 2012) -/

section ContributionBasedAllocation

variable {ι : Type*} [Fintype ι]

/-- Dai–Chen (2012) two-parameter normalized contribution weight
`(θ₁ * c i + θ₂ * R i) / (θ₁ * ∑ k, c k + θ₂ * ∑ k, R k)` for player `i`. -/
noncomputable def contribWeight (θ₁ θ₂ : ℝ) (c R : ι → ℝ) (i : ι) : ℝ :=
  (θ₁ * c i + θ₂ * R i) / (θ₁ * ∑ k, c k + θ₂ * ∑ k, R k)

/-- Definitional unfolding of `contribWeight`. -/
theorem contribWeight_def (θ₁ θ₂ : ℝ) (c R : ι → ℝ) (i : ι) :
    contribWeight θ₁ θ₂ c R i =
      (θ₁ * c i + θ₂ * R i) / (θ₁ * ∑ k, c k + θ₂ * ∑ k, R k) := by
  rfl

/-- Strict positivity of `contribWeight θ₁ θ₂ c R i` under positive numerator and denominator. -/
theorem contribWeight_pos {θ₁ θ₂ : ℝ} {c R : ι → ℝ} {i : ι}
    (hnum : 0 < θ₁ * c i + θ₂ * R i)
    (hden : 0 < θ₁ * ∑ k, c k + θ₂ * ∑ k, R k) :
    0 < contribWeight θ₁ θ₂ c R i := by
  rw [contribWeight_def]
  exact div_pos hnum hden

/-- Strict positivity of `contribWeight θ₁ θ₂ c R i` whenever `0 < θ₁ * c k + θ₂ * R k` for every
player `k`. -/
theorem contribWeight_pos_of_forall_pos {θ₁ θ₂ : ℝ} {c R : ι → ℝ}
    (hpos : ∀ k : ι, 0 < θ₁ * c k + θ₂ * R k) (i : ι) :
    0 < contribWeight θ₁ θ₂ c R i := by
  have hne : (Finset.univ : Finset ι).Nonempty := ⟨i, Finset.mem_univ i⟩
  have hsum : 0 < ∑ k : ι, (θ₁ * c k + θ₂ * R k) :=
    Finset.sum_pos (fun k _ ↦ hpos k) hne
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at hsum
  exact contribWeight_pos (hpos i) hsum

/-- Whenever the aggregate denominator `θ₁ * ∑ k, c k + θ₂ * ∑ k, R k` is nonzero, the contribution
weights sum to `1`. -/
theorem sum_contribWeight_eq_one {θ₁ θ₂ : ℝ} {c R : ι → ℝ}
    (hden : θ₁ * ∑ k, c k + θ₂ * ∑ k, R k ≠ 0) :
    ∑ i : ι, contribWeight θ₁ θ₂ c R i = 1 := by
  simp_rw [contribWeight_def, div_eq_mul_inv, ← Finset.sum_mul, Finset.sum_add_distrib,
    ← Finset.mul_sum]
  exact mul_inv_cancel₀ hden

/-- Feasibility predicate for the Dai–Chen (2012) *Contribution-Based Allocation* (CBA) minimax
linear program with weight vector `w : ι → ℝ`: every player has strictly positive contribution
weight `0 < w i`, and `(β, x)` satisfies `(x i - v {i}) / w i - (x j - v {j}) / w j ≤ β` for all
`i, j`, `x ∈ coreSet v`, and `0 ≤ x i` for all `i`. -/
def IsCBAFeasible (v : Finset ι → ℝ) (w : ι → ℝ) (β : ℝ) (x : ι → ℝ) : Prop :=
  (∀ i : ι, 0 < w i) ∧
    (∀ i j : ι, (x i - v {i}) / w i - (x j - v {j}) / w j ≤ β) ∧
    IsInCore v x ∧ ∀ i : ι, 0 ≤ x i

/-- Definitional unfolding of `IsCBAFeasible`. -/
theorem isCBAFeasible_def (v : Finset ι → ℝ) (w : ι → ℝ) (β : ℝ) (x : ι → ℝ) :
    IsCBAFeasible v w β x =
      ((∀ i : ι, 0 < w i) ∧
        (∀ i j : ι, (x i - v {i}) / w i - (x j - v {j}) / w j ≤ β) ∧
        IsInCore v x ∧ ∀ i : ι, 0 ≤ x i) := by
  rfl

/-- Characterization of `IsCBAFeasible` via positive weights, weighted-surplus bounds, core
membership, and coordinate nonnegativity. -/
@[simp, grind =]
theorem isCBAFeasible_iff {v : Finset ι → ℝ} {w : ι → ℝ} {β : ℝ} {x : ι → ℝ} :
    IsCBAFeasible v w β x ↔
      (∀ i : ι, 0 < w i) ∧
        (∀ i j : ι, (x i - v {i}) / w i - (x j - v {j}) / w j ≤ β) ∧
        IsInCore v x ∧ ∀ i : ι, 0 ≤ x i :=
  Iff.rfl

/-- Optimality predicate for Contribution-Based Allocation: `(β, x)` is CBA-feasible for `(v, w)`
and achieves the minimum spread `β ≤ β'` among all CBA-feasible pairs `(β', x')`. -/
def IsCBAOptimal (v : Finset ι → ℝ) (w : ι → ℝ) (β : ℝ) (x : ι → ℝ) : Prop :=
  IsCBAFeasible v w β x ∧ ∀ β' x', IsCBAFeasible v w β' x' → β ≤ β'

/-- Definitional unfolding of `IsCBAOptimal`. -/
theorem isCBAOptimal_def (v : Finset ι → ℝ) (w : ι → ℝ) (β : ℝ) (x : ι → ℝ) :
    IsCBAOptimal v w β x =
      (IsCBAFeasible v w β x ∧ ∀ β' x', IsCBAFeasible v w β' x' → β ≤ β') := by
  rfl

/-- Characterization of `IsCBAOptimal` via feasibility and minimum spread. -/
@[simp, grind =]
theorem isCBAOptimal_iff {v : Finset ι → ℝ} {w : ι → ℝ} {β : ℝ} {x : ι → ℝ} :
    IsCBAOptimal v w β x ↔
      IsCBAFeasible v w β x ∧ ∀ β' x', IsCBAFeasible v w β' x' → β ≤ β' :=
  Iff.rfl

/-- Strict positivity of contribution weights from `IsCBAFeasible`. -/
theorem IsCBAFeasible.weight_pos {v : Finset ι → ℝ} {w : ι → ℝ} {β : ℝ} {x : ι → ℝ}
    (h : IsCBAFeasible v w β x) (i : ι) :
    0 < w i :=
  (isCBAFeasible_iff.mp h).1 i

/-- Pairwise weighted-surplus bound from `IsCBAFeasible`. -/
theorem IsCBAFeasible.spread_le {v : Finset ι → ℝ} {w : ι → ℝ} {β : ℝ} {x : ι → ℝ}
    (h : IsCBAFeasible v w β x) (i j : ι) :
    (x i - v {i}) / w i - (x j - v {j}) / w j ≤ β :=
  (isCBAFeasible_iff.mp h).2.1 i j

/-- Core membership from `IsCBAFeasible`. -/
theorem IsCBAFeasible.isInCore {v : Finset ι → ℝ} {w : ι → ℝ} {β : ℝ} {x : ι → ℝ}
    (h : IsCBAFeasible v w β x) :
    IsInCore v x :=
  (isCBAFeasible_iff.mp h).2.2.1

/-- Coordinate nonnegativity from `IsCBAFeasible`. -/
theorem IsCBAFeasible.nonneg {v : Finset ι → ℝ} {w : ι → ℝ} {β : ℝ} {x : ι → ℝ}
    (h : IsCBAFeasible v w β x) (i : ι) :
    0 ≤ x i :=
  (isCBAFeasible_iff.mp h).2.2.2 i

/-- Over a nonempty player set, any CBA-feasible spread bound `β` is nonnegative. -/
theorem IsCBAFeasible.beta_nonneg [Nonempty ι] {v : Finset ι → ℝ} {w : ι → ℝ} {β : ℝ} {x : ι → ℝ}
    (h : IsCBAFeasible v w β x) :
    0 ≤ β := by
  obtain ⟨i⟩ := ‹Nonempty ι›
  have hself := h.spread_le i i
  linarith

/-- If Gillies' core is empty, no CBA-feasible pair exists. -/
theorem not_exists_isCBAFeasible_of_coreSet_eq_empty {v : Finset ι → ℝ} {w : ι → ℝ}
    (hempty : coreSet v = ∅) :
    ¬ ∃ β x, IsCBAFeasible v w β x := by
  rintro ⟨β, x, h⟩
  have hmem : x ∈ coreSet v := isInCore_iff.mp h.isInCore
  rw [hempty] at hmem
  exact Set.notMem_empty x hmem

/-- Under strictly positive contribution weights `0 < w i`, a CBA-feasible pair `(β, x)` exists if
and only if the nonnegative core `coreSet v ∩ {x | ∀ i, 0 ≤ x i}` is nonempty. -/
theorem exists_isCBAFeasible_iff {v : Finset ι → ℝ} {w : ι → ℝ} (hw : ∀ i : ι, 0 < w i) :
    (∃ β x, IsCBAFeasible v w β x) ↔ (coreSet v ∩ {x | ∀ i, 0 ≤ x i}).Nonempty := by
  constructor
  · rintro ⟨β, x, h⟩
    exact ⟨x, isInCore_iff.mp h.isInCore, h.nonneg⟩
  · rintro ⟨x, hx_core, hx_nonneg⟩
    refine ⟨2 * ∑ k : ι, |(x k - v {k}) / w k|, x,
      isCBAFeasible_iff.mpr ⟨hw, ?_, isInCore_iff.mpr hx_core, hx_nonneg⟩⟩
    intro i j
    exact pairwise_sub_le_two_mul_sum_abs (fun k ↦ (x k - v {k}) / w k) i j

/-- Under strictly positive contribution weights `0 < w i` and nonnegative standalone worths
`0 ≤ v {i}`, a CBA-feasible pair exists if and only if `coreSet v` is nonempty. -/
theorem exists_isCBAFeasible_iff_coreSet_nonempty {v : Finset ι → ℝ} {w : ι → ℝ}
    (hw : ∀ i : ι, 0 < w i) (hv : ∀ i : ι, 0 ≤ v {i}) :
    (∃ β x, IsCBAFeasible v w β x) ↔ (coreSet v).Nonempty := by
  rw [exists_isCBAFeasible_iff hw]
  constructor
  · rintro ⟨x, hx, _⟩
    exact ⟨x, hx⟩
  · rintro ⟨x, hx⟩
    have hxc : IsInCore v x := isInCore_iff.mpr hx
    exact ⟨x, hx, fun i ↦ (hv i).trans (hxc.singleton_le i)⟩

/-- **Weierstrass Compactness Attainment for CBA**: over a nonempty player set with strictly
positive weights `0 < w i`, whenever the nonnegative core `coreSet v ∩ {x | ∀ i, 0 ≤ x i}` is
nonempty, a CBA-optimal pair `(β, x)` exists. -/
theorem exists_isCBAOptimal [Nonempty ι] {v : Finset ι → ℝ} {w : ι → ℝ}
    (hw : ∀ i : ι, 0 < w i)
    (hne : (coreSet v ∩ {x | ∀ i, 0 ≤ x i}).Nonempty) :
    ∃ β x, IsCBAOptimal v w β x := by
  have hp_ne : (Finset.univ ×ˢ Finset.univ : Finset (ι × ι)).Nonempty :=
    Finset.univ_nonempty.product Finset.univ_nonempty
  let spread : (ι → ℝ) → ℝ := fun x ↦
    (Finset.univ ×ˢ Finset.univ).sup' hp_ne fun p ↦
      (x p.1 - v {p.1}) / w p.1 - (x p.2 - v {p.2}) / w p.2
  have hcont : Continuous spread := by
    refine continuous_finset_sup' hp_ne fun p _ ↦ ?_
    have h1 : Continuous fun x : ι → ℝ ↦ x p.1 := continuous_apply p.1
    have h2 : Continuous fun x : ι → ℝ ↦ x p.2 := continuous_apply p.2
    exact ((h1.sub continuous_const).div_const (w p.1)).sub
      ((h2.sub continuous_const).div_const (w p.2))
  have hclosed_nonneg : IsClosed {x : ι → ℝ | ∀ i : ι, 0 ≤ x i} := by
    have heq : {x : ι → ℝ | ∀ i : ι, 0 ≤ x i} = ⋂ i : ι, {x : ι → ℝ | 0 ≤ x i} := by
      ext x
      simp
    rw [heq]
    exact isClosed_iInter fun i ↦ isClosed_le continuous_const (continuous_apply i)
  have hcomp : IsCompact (coreSet v ∩ {x | ∀ i, 0 ≤ x i}) :=
    (isCompact_coreSet v).inter_right hclosed_nonneg
  obtain ⟨x, ⟨hx_core, hx_nonneg⟩, hx_min⟩ := hcomp.exists_isMinOn hne hcont.continuousOn
  refine ⟨spread x, x, isCBAOptimal_iff.mpr
    ⟨isCBAFeasible_iff.mpr ⟨hw, ?_, isInCore_iff.mpr hx_core, hx_nonneg⟩, ?_⟩⟩
  · intro i j
    exact Finset.le_sup'
      (f := fun p : ι × ι ↦ (x p.1 - v {p.1}) / w p.1 - (x p.2 - v {p.2}) / w p.2) (b := (i, j))
      (Finset.mem_product.mpr ⟨Finset.mem_univ i, Finset.mem_univ j⟩)
  · intro β' x' h'
    have hx'_le : spread x ≤ spread x' :=
      hx_min ⟨isInCore_iff.mp h'.isInCore, h'.nonneg⟩
    have hβ' : spread x' ≤ β' :=
      Finset.sup'_le hp_ne _ fun p _ ↦ h'.spread_le p.1 p.2
    exact hx'_le.trans hβ'

/-- Specialization of `exists_isCBAOptimal`: when `0 < w i` and `0 ≤ v {i}` for all `i` and
`coreSet v` is nonempty over a nonempty player set, a CBA-optimal core allocation exists. -/
theorem exists_isCBAOptimal_of_singleton_nonneg [Nonempty ι] {v : Finset ι → ℝ} {w : ι → ℝ}
    (hw : ∀ i : ι, 0 < w i) (hv : ∀ i : ι, 0 ≤ v {i}) (hne : (coreSet v).Nonempty) :
    ∃ β x, IsCBAOptimal v w β x := by
  rcases hne with ⟨x, hx⟩
  have hxc : IsInCore v x := isInCore_iff.mpr hx
  exact exists_isCBAOptimal hw ⟨x, hx, fun i ↦ (hv i).trans (hxc.singleton_le i)⟩

/-- Zero-spread CBA feasibility holds if and only if weights are strictly positive and `x` is a
nonnegative core allocation whose weighted surpluses `(x i - v {i}) / w i` are equal across all
players. -/
theorem isCBAFeasible_zero_iff {v : Finset ι → ℝ} {w : ι → ℝ} {x : ι → ℝ} :
    IsCBAFeasible v w 0 x ↔
      (∀ i : ι, 0 < w i) ∧
        (∀ i j : ι, (x i - v {i}) / w i = (x j - v {j}) / w j) ∧
        IsInCore v x ∧ ∀ i : ι, 0 ≤ x i := by
  rw [isCBAFeasible_iff, forall_sub_le_zero_iff_eq (fun i ↦ (x i - v {i}) / w i)]

/-- **Proportional Surplus-Sharing Formula**: when `∑ k, w k = 1`, any zero-spread CBA-feasible
core allocation `x` is uniquely given by `x i = v {i} + w i * (v Finset.univ - ∑ k, v {k})`. -/
theorem eq_surplusShare_of_isCBAFeasible_zero {v : Finset ι → ℝ} {w : ι → ℝ} {x : ι → ℝ}
    (hw_sum : ∑ k : ι, w k = 1) (h0 : IsCBAFeasible v w 0 x) (i : ι) :
    x i = v {i} + w i * (v Finset.univ - ∑ k : ι, v {k}) := by
  have hw_ne : ∀ k : ι, w k ≠ 0 := fun k ↦ (h0.weight_pos k).ne'
  rcases isCBAFeasible_zero_iff.mp h0 with ⟨_, heq, hcore, _⟩
  have hxk : ∀ k : ι, x k - v {k} = w k * ((x i - v {i}) / w i) := by
    intro k
    have hk := heq k i
    rw [div_eq_iff (hw_ne k)] at hk
    linarith
  have heff : ∑ k : ι, x k = v Finset.univ := isEfficient_iff.mp hcore.isEfficient
  have htot : v Finset.univ - ∑ k : ι, v {k} = (x i - v {i}) / w i := by
    calc
      v Finset.univ - ∑ k : ι, v {k}
          = ∑ k : ι, x k - ∑ k : ι, v {k} := by rw [heff]
      _ = ∑ k : ι, (x k - v {k}) := (Finset.sum_sub_distrib x fun k ↦ v {k}).symm
      _ = ∑ k : ι, w k * ((x i - v {i}) / w i) := Finset.sum_congr rfl fun k _ ↦ hxk k
      _ = (∑ k : ι, w k) * ((x i - v {i}) / w i) := (Finset.sum_mul _ _ _).symm
      _ = (x i - v {i}) / w i := by rw [hw_sum, one_mul]
  have hmul : x i - v {i} = w i * (v Finset.univ - ∑ k : ι, v {k}) := by
    rw [htot, mul_div_cancel₀ _ (hw_ne i)]
  linarith

end ContributionBasedAllocation

/-! ### Mutual-Protection Ownership-Fund Core Bridge -/

section MutualFundCoreBridge

/-- **Core stability, Shapley payout, and optimal Contribution-Based Allocation for supermodular
ownership funds:**
Whenever a mutual-protection ownership fund's coalition surplus `v : Finset ι → ℝ` is grounded
(`v ∅ = 0`) and supermodular (`v(S ∪ T) + v(S ∩ T) ≥ v(S) + v(T)` — capturing increasing returns
to reserve diversification), simultaneously:
1. Gillies' Core `coreSet v` is convex, compact, and **nonempty** (coalition-proof against every
   seceding sub-coalition `S ⊆ ι`);
2. the Shapley value `shapleyValue v` is efficient (`∑ i, shapleyValue v i = v univ`);
3. an optimal Contribution-Based Allocation (`IsCBAOptimal v`) exists whenever `v` has nonnegative
   standalone values (`∀ i, 0 ≤ v {i}`). -/
theorem supermodular_fund_core_shapley_cba {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    {v : Finset ι → ℝ} {w : ι → ℝ} (hg : IsGrounded v) (hsm : IsSupermodularGame v)
    (hw : ∀ i : ι, 0 < w i) (hsingle : ∀ i : ι, 0 ≤ v {i}) :
    Convex ℝ (coreSet v) ∧
    IsCompact (coreSet v) ∧
    (coreSet v).Nonempty ∧
    IsEfficient v (shapleyValue v) ∧
    (∃ β : ℝ, ∃ x : ι → ℝ, IsCBAOptimal v w β x) := by
  have hne : (coreSet v).Nonempty := nonempty_coreSet_of_isSupermodularGame hg hsm
  have hcba : ∃ β : ℝ, ∃ x : ι → ℝ, IsCBAOptimal v w β x :=
    exists_isCBAOptimal_of_singleton_nonneg hw hsingle hne
  exact ⟨convex_coreSet v, isCompact_coreSet v, hne, isEfficient_shapleyValue hg, hcba⟩

/-- **Sharp governance boundary (empty Core under 3-member majority blocking):**
Without supermodularity, a grounded 3-member simple majority game has `coreSet majorityGame3 = ∅`:
every allocation is blocked by some 2-member sub-coalition. -/
theorem majority_blocking_empty_core_limit :
    IsGrounded majorityGame3 ∧ coreSet majorityGame3 = ∅ :=
  ⟨isGrounded_majorityGame3, coreSet_majorityGame3_eq_empty⟩

end MutualFundCoreBridge

end OwnershipFundCore

#print axioms OwnershipFundCore.nonempty_coreSet_of_isSupermodularGame
#print axioms OwnershipFundCore.isEfficient_shapleyValue
#print axioms OwnershipFundCore.shapleyValue_eq_of_symmetric
#print axioms OwnershipFundCore.exists_isCBAFeasible_iff_coreSet_nonempty
#print axioms OwnershipFundCore.exists_isCBAOptimal_of_singleton_nonneg
#print axioms OwnershipFundCore.supermodular_fund_core_shapley_cba
#print axioms OwnershipFundCore.majority_blocking_empty_core_limit
