import Mathlib

/-!
# Stage 860: Supermodular competing-fund equilibria, Topkis comparative statics, and potential games

Ported and adapted to Lean 4.35 from `PaperLib.Optimization.GameTheory.Basic`,
`SupermodularGame`, `Topkis`, and `PotentialGame` (The PaperLib contributors, Apache 2.0 license),
with original competing-ownership-fund bridge theorems appended below. All proofs depend strictly
on the three standard axioms `[propext, Classical.choice, Quot.sound]`.

## Contents
1. **Strategic-form games, supermodularity, and Topkis–Tarski equilibria**: Topkis's monotonicity
   theorem, Knaster–Tarski existence of least and greatest pure Nash equilibria `x_* ≤ x^*` on
   compact real strategy boxes (without concavity), and monotone convergence of simultaneous and
   alternating best-response dynamics.
2. **Monderer–Shapley exact, weighted, and ordinal potential games**: potential maximization yields
   pure Nash equilibria; exact vs. weighted potential separation witness.
3. **Competing ownership-fund bridge (`CompetingOwnershipFunds`)**:
   - `competing_funds_extremal_equilibria`: least and greatest pure Nash equilibria `x_* ≤ x^*`
     sandwiching every equilibrium of a supermodular competing-fund game on `[a_f, b_f]`.
   - `competing_funds_global_br_sandwich`: simultaneous best-response trajectories from bottom `a`
     and top `b` converge monotonically to Nash equilibria `x_lo ≤ x_hi`, and coincide globally
     whenever the equilibrium is unique.
   - `co_investment_funds_supermodular_and_potential`: symmetric co-investment ownership funds with
     positive cross-fund spillover `u_i(x) = g_i(x_i) + ∑_(j ≠ i) c x_i x_j` (`c ≥ 0`) form BOTH a
     supermodular game AND an exact potential game with a guaranteed pure Nash equilibrium.
-/

namespace SupermodularFundCompetition

/-! ### Ported core: Optimization/GameTheory/Basic.lean -/

/-!
# Strategic-Form Games, Best Responses, Dominance, and Nikaido–Isoda Regret

This module develops foundational concepts for strategic-form games over arbitrary player index
types `ι`, player strategy types `X : ι → Type*`, feasible strategy sets `S : ∀ i, Set (X i)`, and
utility profiles `u : ι → (∀ j, X j) → β`:

- **Best responses and equilibria**: constrained and unconstrained best responses
  (`IsBestResponseOn`, `IsBestResponse`), $\varepsilon$-Nash equilibria (`IsEpsNashEquilibriumOn`),
  and pure Nash equilibria (`IsNashEquilibriumOn`, `IsNashEquilibrium`), together with
  characterizations via simultaneous best responses and unilateral deviations
  (`isNashEquilibriumOn_iff_forall_isBestResponseOn`,
  `isNashEquilibrium_iff_forall_isBestResponse`, `isNashEquilibriumOn_iff_forall_unilateral`).
- **Strict dominance**: strict dominance over `Set.pi Set.univ S` (`StrictlyDominatesOn`) and
  elimination of strictly dominated strategies from best responses and Nash equilibria
  (`not_isBestResponseOn_of_strictlyDominatesOn`,
  `ne_of_isNashEquilibriumOn_of_strictlyDominatesOn`).
- **Nikaido–Isoda bifunction and regret**: the Nikaido–Isoda bifunction (`nikaidoIsoda`),
  per-player unilateral regret (`playerRegretOn`), aggregate Nikaido–Isoda regret
  (`nikaidoIsodaRegretOn`), boundedness above and additive regret decomposition
  (`bddAbove_sub_self_image_iff`, `bddAbove_nikaidoIsoda`,
  `nikaidoIsodaRegretOn_eq_sum_playerRegretOn`), zero-regret Nash equilibrium characterization
  (`isNashEquilibriumOn_iff_nikaidoIsodaRegretOn_eq_zero`), individual and aggregate quantitative
  $\varepsilon$-equilibrium regret bounds (`playerRegretOn_le_of_isEpsNashEquilibriumOn`,
  `isEpsNashEquilibriumOn_iff_forall_playerRegretOn_le`,
  `isEpsNashEquilibriumOn_of_nikaidoIsodaRegretOn_le`,
  `nikaidoIsodaRegretOn_le_card_mul_of_isEpsNashEquilibriumOn`), joint continuity of aggregate
  regret (`continuousOn_nikaidoIsodaRegretOn`), and compactness of the Nash equilibrium set on
  compact strategy spaces without Hausdorff separation (`isCompact_setOf_isNashEquilibriumOn`).
- **Canonical game witnesses**: the Prisoner's Dilemma (`prisonersDilemmaPayoff`) and Matching
  Pennies (`matchingPenniesPayoff`), demonstrating strict dominance, unique pure Nash equilibrium,
  absence of pure Nash equilibria, and nontrivial separation witnesses for `IsNashEquilibriumOn`
  and `StrictlyDominatesOn`.

## Main declarations

- `GameTheory.IsBestResponseOn`, `GameTheory.IsBestResponse`,
  `GameTheory.IsEpsNashEquilibriumOn`, `GameTheory.IsNashEquilibriumOn`,
  `GameTheory.IsNashEquilibrium`: constrained and unconstrained best-response and Nash equilibrium
  predicates.
- `GameTheory.isNashEquilibriumOn_iff_forall_isBestResponseOn`,
  `GameTheory.isNashEquilibrium_iff_forall_isBestResponse`,
  `GameTheory.isNashEquilibriumOn_iff_forall_unilateral`: fixed-point best-response and unilateral
  deviation characterizations of Nash equilibria.
- `GameTheory.StrictlyDominatesOn`, `GameTheory.not_isBestResponseOn_of_strictlyDominatesOn`,
  `GameTheory.ne_of_isNashEquilibriumOn_of_strictlyDominatesOn`: strict dominance and elimination
  from best responses and Nash equilibria.
- `GameTheory.nikaidoIsoda`, `GameTheory.playerRegretOn`, `GameTheory.nikaidoIsodaRegretOn`,
  `GameTheory.bddAbove_sub_self_image_iff`, `GameTheory.bddAbove_nikaidoIsoda`,
  `GameTheory.nikaidoIsodaRegretOn_eq_sum_playerRegretOn`,
  `GameTheory.isNashEquilibriumOn_iff_nikaidoIsodaRegretOn_eq_zero`,
  `GameTheory.playerRegretOn_le_of_isEpsNashEquilibriumOn`,
  `GameTheory.isEpsNashEquilibriumOn_iff_forall_playerRegretOn_le`,
  `GameTheory.continuousOn_nikaidoIsodaRegretOn`,
  `GameTheory.isCompact_setOf_isNashEquilibriumOn`: Nikaido–Isoda regret theory, continuity, and
  compactness of Nash equilibria.
- `GameTheory.prisonersDilemmaPayoff`, `GameTheory.matchingPenniesPayoff`,
  `GameTheory.strictlyDominatesOn_prisonersDilemma`,
  `GameTheory.isNashEquilibrium_prisonersDilemma_iff`,
  `GameTheory.not_exists_isNashEquilibrium_matchingPennies`: concrete two-player game witnesses.
-/




section BestResponseAndEquilibrium

variable {ι : Type*} {X : ι → Type*} {β : Type*}

/-- Strategy $y \in S_i$ is a constrained best response for player $i$ against profile $x$ on
feasible sets $S$ if $y \in S_i$ and no unilateral replacement $z \in S_i$ strictly improves
player $i$'s utility in the preorder $\beta$ (requiring `u i (update x i z) ≤ u i (update x i y)`
for all $z \in S_i$). -/
def IsBestResponseOn [DecidableEq ι] [Preorder β] (S : ∀ i, Set (X i))
    (u : ι → (∀ j, X j) → β) (i : ι) (x : ∀ j, X j) (y : X i) : Prop :=
  y ∈ S i ∧ ∀ z ∈ S i, u i (Function.update x i z) ≤ u i (Function.update x i y)

/-- Definitional equality for `IsBestResponseOn`. -/
theorem isBestResponseOn_def [DecidableEq ι] [Preorder β] (S : ∀ i, Set (X i))
    (u : ι → (∀ j, X j) → β) (i : ι) (x : ∀ j, X j) (y : X i) :
    IsBestResponseOn S u i x y =
      (y ∈ S i ∧ ∀ z ∈ S i, u i (Function.update x i z) ≤ u i (Function.update x i y)) :=
  rfl

/-- Logical characterization of `IsBestResponseOn` via feasibility and optimality on $S_i$. -/
@[grind =]
theorem isBestResponseOn_iff [DecidableEq ι] [Preorder β] {S : ∀ i, Set (X i)}
    {u : ι → (∀ j, X j) → β} {i : ι} {x : ∀ j, X j} {y : X i} :
    IsBestResponseOn S u i x y ↔
      y ∈ S i ∧ ∀ z ∈ S i, u i (Function.update x i z) ≤ u i (Function.update x i y) :=
  Iff.rfl

/-- A constrained best response for player $i$ belongs to $S_i$. -/
theorem IsBestResponseOn.mem [DecidableEq ι] [Preorder β] {S : ∀ i, Set (X i)}
    {u : ι → (∀ j, X j) → β} {i : ι} {x : ∀ j, X j} {y : X i}
    (h : IsBestResponseOn S u i x y) : y ∈ S i :=
  h.1

/-- Optimality inequality for a constrained best response against an alternative $z \in S_i$. -/
theorem IsBestResponseOn.le [DecidableEq ι] [Preorder β] {S : ∀ i, Set (X i)}
    {u : ι → (∀ j, X j) → β} {i : ι} {x : ∀ j, X j} {y z : X i}
    (h : IsBestResponseOn S u i x y) (hz : z ∈ S i) :
    u i (Function.update x i z) ≤ u i (Function.update x i y) :=
  h.2 z hz

/-- Unconstrained best response for player $i$ against profile $x$ across the full action type
$X_i$. -/
def IsBestResponse [DecidableEq ι] [Preorder β]
    (u : ι → (∀ j, X j) → β) (i : ι) (x : ∀ j, X j) (y : X i) : Prop :=
  ∀ z : X i, u i (Function.update x i z) ≤ u i (Function.update x i y)

/-- Definitional equality for `IsBestResponse`. -/
theorem isBestResponse_def [DecidableEq ι] [Preorder β]
    (u : ι → (∀ j, X j) → β) (i : ι) (x : ∀ j, X j) (y : X i) :
    IsBestResponse u i x y =
      (∀ z : X i, u i (Function.update x i z) ≤ u i (Function.update x i y)) :=
  rfl

/-- Logical characterization of `IsBestResponse` across all actions $z : X_i$. -/
@[simp, grind =]
theorem isBestResponse_iff [DecidableEq ι] [Preorder β]
    {u : ι → (∀ j, X j) → β} {i : ι} {x : ∀ j, X j} {y : X i} :
    IsBestResponse u i x y ↔
      ∀ z : X i, u i (Function.update x i z) ≤ u i (Function.update x i y) :=
  Iff.rfl

/-- Constrained best response on `Set.univ` coincides with `IsBestResponse`. -/
@[simp]
theorem isBestResponseOn_univ_iff [DecidableEq ι] [Preorder β]
    {u : ι → (∀ j, X j) → β} {i : ι} {x : ∀ j, X j} {y : X i} :
    IsBestResponseOn (fun _ ↦ Set.univ) u i x y ↔ IsBestResponse u i x y := by
  simp only [isBestResponseOn_iff, Set.mem_univ, forall_const, true_and, isBestResponse_iff]

/-- Profile $x$ is a constrained $\varepsilon$-Nash equilibrium on $S$ if $x_i \in S_i$ for every
player $i$ and every unilateral deviation $y \in S_i$ satisfies
$u_i(x_{-i}, y) \le u_i(x) + \varepsilon$. -/
def IsEpsNashEquilibriumOn [DecidableEq ι] [Add β] [Preorder β] (S : ∀ i, Set (X i))
    (u : ι → (∀ j, X j) → β) (ε : β) (x : ∀ j, X j) : Prop :=
  (∀ i, x i ∈ S i) ∧ ∀ i, ∀ y ∈ S i, u i (Function.update x i y) ≤ u i x + ε

/-- Definitional equality for `IsEpsNashEquilibriumOn`. -/
theorem isEpsNashEquilibriumOn_def [DecidableEq ι] [Add β] [Preorder β] (S : ∀ i, Set (X i))
    (u : ι → (∀ j, X j) → β) (ε : β) (x : ∀ j, X j) :
    IsEpsNashEquilibriumOn S u ε x =
      ((∀ i, x i ∈ S i) ∧ ∀ i, ∀ y ∈ S i, u i (Function.update x i y) ≤ u i x + ε) :=
  rfl

/-- Logical characterization of `IsEpsNashEquilibriumOn`. -/
@[grind =]
theorem isEpsNashEquilibriumOn_iff [DecidableEq ι] [Add β] [Preorder β] {S : ∀ i, Set (X i)}
    {u : ι → (∀ j, X j) → β} {ε : β} {x : ∀ j, X j} :
    IsEpsNashEquilibriumOn S u ε x ↔
      (∀ i, x i ∈ S i) ∧ ∀ i, ∀ y ∈ S i, u i (Function.update x i y) ≤ u i x + ε :=
  Iff.rfl

/-- Monotonicity of `IsEpsNashEquilibriumOn` in the tolerance $\varepsilon$ when left addition
preserves order. -/
theorem IsEpsNashEquilibriumOn.mono_eps [DecidableEq ι] [Add β] [Preorder β] [AddLeftMono β]
    {S : ∀ i, Set (X i)} {u : ι → (∀ j, X j) → β} {ε₁ ε₂ : β} {x : ∀ j, X j}
    (h : IsEpsNashEquilibriumOn S u ε₁ x) (hε : ε₁ ≤ ε₂) :
    IsEpsNashEquilibriumOn S u ε₂ x :=
  ⟨h.1, fun i y hy ↦ (h.2 i y hy).trans (add_le_add_right hε (u i x))⟩

/-- Profile $x$ is a constrained pure Nash equilibrium on $S$ if $x_i \in S_i$ for every player $i$
and every unilateral deviation $y \in S_i$ satisfies $u_i(x_{-i}, y) \le u_i(x)$. -/
def IsNashEquilibriumOn [DecidableEq ι] [Preorder β] (S : ∀ i, Set (X i))
    (u : ι → (∀ j, X j) → β) (x : ∀ j, X j) : Prop :=
  (∀ i, x i ∈ S i) ∧ ∀ i, ∀ y ∈ S i, u i (Function.update x i y) ≤ u i x

/-- Definitional equality for `IsNashEquilibriumOn`. -/
theorem isNashEquilibriumOn_def [DecidableEq ι] [Preorder β] (S : ∀ i, Set (X i))
    (u : ι → (∀ j, X j) → β) (x : ∀ j, X j) :
    IsNashEquilibriumOn S u x =
      ((∀ i, x i ∈ S i) ∧ ∀ i, ∀ y ∈ S i, u i (Function.update x i y) ≤ u i x) :=
  rfl

/-- Logical characterization of `IsNashEquilibriumOn`. -/
@[grind =]
theorem isNashEquilibriumOn_iff [DecidableEq ι] [Preorder β] {S : ∀ i, Set (X i)}
    {u : ι → (∀ j, X j) → β} {x : ∀ j, X j} :
    IsNashEquilibriumOn S u x ↔
      (∀ i, x i ∈ S i) ∧ ∀ i, ∀ y ∈ S i, u i (Function.update x i y) ≤ u i x :=
  Iff.rfl

/-- Every coordinate of a constrained Nash equilibrium $x$ on $S$ belongs to $S_i$. -/
theorem IsNashEquilibriumOn.mem [DecidableEq ι] [Preorder β] {S : ∀ i, Set (X i)}
    {u : ι → (∀ j, X j) → β} {x : ∀ j, X j} (h : IsNashEquilibriumOn S u x) :
    ∀ i, x i ∈ S i :=
  h.1

/-- Unilateral no-improvement inequality for a constrained Nash equilibrium $x$ on $S$. -/
theorem IsNashEquilibriumOn.le [DecidableEq ι] [Preorder β] {S : ∀ i, Set (X i)}
    {u : ι → (∀ j, X j) → β} {x : ∀ j, X j} (h : IsNashEquilibriumOn S u x) {i : ι} {y : X i}
    (hy : y ∈ S i) :
    u i (Function.update x i y) ≤ u i x :=
  h.2 i y hy

/-- Profile $x$ is an unconstrained pure Nash equilibrium if no unilateral deviation across $X_i$
improves any player $i$'s utility. -/
def IsNashEquilibrium [DecidableEq ι] [Preorder β]
    (u : ι → (∀ j, X j) → β) (x : ∀ j, X j) : Prop :=
  ∀ i (y : X i), u i (Function.update x i y) ≤ u i x

/-- Definitional equality for `IsNashEquilibrium`. -/
theorem isNashEquilibrium_def [DecidableEq ι] [Preorder β]
    (u : ι → (∀ j, X j) → β) (x : ∀ j, X j) :
    IsNashEquilibrium u x = (∀ i (y : X i), u i (Function.update x i y) ≤ u i x) :=
  rfl

/-- Logical characterization of `IsNashEquilibrium`. -/
@[simp, grind =]
theorem isNashEquilibrium_iff [DecidableEq ι] [Preorder β]
    {u : ι → (∀ j, X j) → β} {x : ∀ j, X j} :
    IsNashEquilibrium u x ↔ ∀ i (y : X i), u i (Function.update x i y) ≤ u i x :=
  Iff.rfl

/-- Constrained Nash equilibrium on `Set.univ` coincides with `IsNashEquilibrium`. -/
@[simp]
theorem isNashEquilibriumOn_univ_iff [DecidableEq ι] [Preorder β]
    {u : ι → (∀ j, X j) → β} {x : ∀ j, X j} :
    IsNashEquilibriumOn (fun _ ↦ Set.univ) u x ↔ IsNashEquilibrium u x := by
  simp only [isNashEquilibriumOn_iff, Set.mem_univ, implies_true, forall_const, true_and,
    isNashEquilibrium_iff]

/-- A profile $x$ is a constrained Nash equilibrium on $S$ if and only if each player's strategy
$x_i$ is a constrained best response to $x$ on $S_i$. -/
theorem isNashEquilibriumOn_iff_forall_isBestResponseOn [DecidableEq ι] [Preorder β]
    {S : ∀ i, Set (X i)} {u : ι → (∀ j, X j) → β} {x : ∀ j, X j} :
    IsNashEquilibriumOn S u x ↔ ∀ i, IsBestResponseOn S u i x (x i) := by
  simp only [isNashEquilibriumOn_iff, isBestResponseOn_iff, Function.update_eq_self, forall_and]

/-- A profile $x$ is an unconstrained Nash equilibrium if and only if each player's strategy $x_i$
is a best response to $x$. -/
theorem isNashEquilibrium_iff_forall_isBestResponse [DecidableEq ι] [Preorder β]
    {u : ι → (∀ j, X j) → β} {x : ∀ j, X j} :
    IsNashEquilibrium u x ↔ ∀ i, IsBestResponse u i x (x i) := by
  simp only [isNashEquilibrium_iff, isBestResponse_iff, Function.update_eq_self]

/-- Unilateral-profile characterization of `IsNashEquilibriumOn`: $x$ is a Nash equilibrium on $S$
if and only if $x \in \prod_i S_i$ and $u_i(y) \le u_i(x)$ for every profile $y$ agreeing with $x$
outside $i$ and satisfying $y_i \in S_i$. -/
theorem isNashEquilibriumOn_iff_forall_unilateral [DecidableEq ι] [Preorder β]
    {S : ∀ i, Set (X i)} {u : ι → (∀ j, X j) → β} {x : ∀ j, X j} :
    IsNashEquilibriumOn S u x ↔
      (∀ i, x i ∈ S i) ∧
        ∀ i (y : ∀ j, X j), y i ∈ S i → (∀ j, j ≠ i → y j = x j) → u i y ≤ u i x := by
  rw [isNashEquilibriumOn_iff]
  refine and_congr_right fun _ ↦ ⟨fun h i y hy hagree ↦ ?_, fun h i z hz ↦ ?_⟩
  · have hupd : Function.update x i (y i) = y := by
      ext j
      by_cases hji : j = i
      · subst hji
        simp only [Function.update_self]
      · simp only [Function.update_of_ne hji, hagree j hji]
    rw [← hupd]
    exact h i (y i) hy
  · refine h i (Function.update x i z) ?_ fun j hji ↦ by simp only [Function.update_of_ne hji]
    simpa only [Function.update_self] using hz

/-- A $0$-Nash equilibrium on $S$ in an additive zero class coincides with a pure Nash equilibrium
on $S$. -/
@[simp]
theorem isEpsNashEquilibriumOn_zero_iff [DecidableEq ι] [AddZeroClass β] [Preorder β]
    {S : ∀ i, Set (X i)} {u : ι → (∀ j, X j) → β} {x : ∀ j, X j} :
    IsEpsNashEquilibriumOn S u 0 x ↔ IsNashEquilibriumOn S u x := by
  simp only [isEpsNashEquilibriumOn_iff, add_zero, isNashEquilibriumOn_iff]

end BestResponseAndEquilibrium

section StrictDominance

variable {ι : Type*} {X : ι → Type*} {β : Type*}

/-- Strategy $y \in S_i$ strictly dominates strategy $z \in S_i$ for player $i$ on $S$ if both lie
in $S_i$ and $u_i(x_{-i}, z) < u_i(x_{-i}, y)$ for every feasible profile
$x \in \prod_j S_j$. -/
def StrictlyDominatesOn [DecidableEq ι] [Preorder β] (S : ∀ i, Set (X i))
    (u : ι → (∀ j, X j) → β) (i : ι) (y z : X i) : Prop :=
  y ∈ S i ∧ z ∈ S i ∧
    ∀ x ∈ Set.pi Set.univ S, u i (Function.update x i z) < u i (Function.update x i y)

/-- Definitional equality for `StrictlyDominatesOn`. -/
theorem strictlyDominatesOn_def [DecidableEq ι] [Preorder β] (S : ∀ i, Set (X i))
    (u : ι → (∀ j, X j) → β) (i : ι) (y z : X i) :
    StrictlyDominatesOn S u i y z =
      (y ∈ S i ∧ z ∈ S i ∧
        ∀ x ∈ Set.pi Set.univ S, u i (Function.update x i z) < u i (Function.update x i y)) :=
  rfl

/-- Logical characterization of `StrictlyDominatesOn`. -/
@[simp, grind =]
theorem strictlyDominatesOn_iff [DecidableEq ι] [Preorder β] {S : ∀ i, Set (X i)}
    {u : ι → (∀ j, X j) → β} {i : ι} {y z : X i} :
    StrictlyDominatesOn S u i y z ↔
      y ∈ S i ∧ z ∈ S i ∧
        ∀ x ∈ Set.pi Set.univ S, u i (Function.update x i z) < u i (Function.update x i y) :=
  Iff.rfl

/-- A strictly dominated strategy $z$ is never a constrained best response to any feasible profile
$x \in \prod_j S_j$. -/
theorem not_isBestResponseOn_of_strictlyDominatesOn [DecidableEq ι] [Preorder β]
    {S : ∀ i, Set (X i)} {u : ι → (∀ j, X j) → β} {i : ι} {x : ∀ j, X j} {y z : X i}
    (hx : x ∈ Set.pi Set.univ S) (hdom : StrictlyDominatesOn S u i y z) :
    ¬ IsBestResponseOn S u i x z := by
  intro hbr
  exact not_lt_of_ge (hbr.le hdom.1) (hdom.2.2 x hx)

/-- No constrained Nash equilibrium on $S$ plays a strictly dominated strategy. -/
theorem ne_of_isNashEquilibriumOn_of_strictlyDominatesOn [DecidableEq ι] [Preorder β]
    {S : ∀ i, Set (X i)} {u : ι → (∀ j, X j) → β} {i : ι} {x : ∀ j, X j} {y z : X i}
    (hne : IsNashEquilibriumOn S u x) (hdom : StrictlyDominatesOn S u i y z) :
    x i ≠ z := by
  intro hxz
  have hx : x ∈ Set.pi Set.univ S := fun j _ ↦ hne.mem j
  have hbr : IsBestResponseOn S u i x z :=
    hxz ▸ (isNashEquilibriumOn_iff_forall_isBestResponseOn.mp hne i)
  exact not_isBestResponseOn_of_strictlyDominatesOn hx hdom hbr

end StrictDominance

section NikaidoIsoda

variable {ι : Type*} {X : ι → Type*} {β : Type*}

/-- The Nikaido–Isoda bifunction $\Psi(x, y) = \sum_{i \in \iota} (u_i(x_{-i}, y_i) - u_i(x))$
aggregating unilateral utility gains from $x$ toward $y$ in an additive commutative group. -/
def nikaidoIsoda [Fintype ι] [DecidableEq ι] [AddCommGroup β]
    (u : ι → (∀ j, X j) → β) (x y : ∀ j, X j) : β :=
  ∑ i, (u i (Function.update x i (y i)) - u i x)

/-- Definitional equality for `nikaidoIsoda`. -/
theorem nikaidoIsoda_def [Fintype ι] [DecidableEq ι] [AddCommGroup β]
    (u : ι → (∀ j, X j) → β) (x y : ∀ j, X j) :
    nikaidoIsoda u x y = ∑ i, (u i (Function.update x i (y i)) - u i x) :=
  rfl

/-- Pointwise evaluation of `nikaidoIsoda`. -/
@[grind =]
theorem nikaidoIsoda_apply [Fintype ι] [DecidableEq ι] [AddCommGroup β]
    {u : ι → (∀ j, X j) → β} {x y : ∀ j, X j} :
    nikaidoIsoda u x y = ∑ i, (u i (Function.update x i (y i)) - u i x) :=
  rfl

/-- The Nikaido–Isoda bifunction vanishes along the diagonal $y = x$. -/
@[simp]
theorem nikaidoIsoda_self [Fintype ι] [DecidableEq ι] [AddCommGroup β]
    (u : ι → (∀ j, X j) → β) (x : ∀ j, X j) :
    nikaidoIsoda u x x = 0 := by
  simp only [nikaidoIsoda_apply, Function.update_eq_self, sub_self, Finset.sum_const_zero]

/-- Player $i$'s unilateral regret $\sup_{y \in S_i} (u_i(x_{-i}, y) - u_i(x))$ on $S_i$. -/
noncomputable def playerRegretOn [DecidableEq ι] (S : ∀ i, Set (X i))
    (u : ι → (∀ j, X j) → ℝ) (i : ι) (x : ∀ j, X j) : ℝ :=
  sSup ((fun y ↦ u i (Function.update x i y) - u i x) '' S i)

/-- Definitional equality for `playerRegretOn`. -/
theorem playerRegretOn_def [DecidableEq ι] (S : ∀ i, Set (X i))
    (u : ι → (∀ j, X j) → ℝ) (i : ι) (x : ∀ j, X j) :
    playerRegretOn S u i x = sSup ((fun y ↦ u i (Function.update x i y) - u i x) '' S i) :=
  rfl

/-- Aggregate Nikaido–Isoda regret $\sup_{y \in \prod_j S_j} \Psi(x, y)$ on $\prod_j S_j$. -/
noncomputable def nikaidoIsodaRegretOn [Fintype ι] [DecidableEq ι] (S : ∀ i, Set (X i))
    (u : ι → (∀ j, X j) → ℝ) (x : ∀ j, X j) : ℝ :=
  sSup ((fun y ↦ nikaidoIsoda u x y) '' Set.pi Set.univ S)

/-- Definitional equality for `nikaidoIsodaRegretOn`. -/
theorem nikaidoIsodaRegretOn_def [Fintype ι] [DecidableEq ι] (S : ∀ i, Set (X i))
    (u : ι → (∀ j, X j) → ℝ) (x : ∀ j, X j) :
    nikaidoIsodaRegretOn S u x = sSup ((fun y ↦ nikaidoIsoda u x y) '' Set.pi Set.univ S) :=
  rfl

/-- Shifting player $i$'s unilateral payoff section on $S_i$ by $-u_i(x)$ preserves
`BddAbove`. -/
@[simp]
theorem bddAbove_sub_self_image_iff [DecidableEq ι] {S : ∀ i, Set (X i)}
    {u : ι → (∀ j, X j) → ℝ} {i : ι} {x : ∀ j, X j} :
    BddAbove ((fun y ↦ u i (Function.update x i y) - u i x) '' S i) ↔
      BddAbove ((fun y ↦ u i (Function.update x i y)) '' S i) := by
  constructor
  · rintro ⟨B, hB⟩
    refine ⟨B + u i x, ?_⟩
    rintro _ ⟨y, hy, rfl⟩
    have hyB : u i (Function.update x i y) - u i x ≤ B := hB (Set.mem_image_of_mem _ hy)
    linarith
  · rintro ⟨B, hB⟩
    refine ⟨B - u i x, ?_⟩
    rintro _ ⟨y, hy, rfl⟩
    have hyB : u i (Function.update x i y) ≤ B := hB (Set.mem_image_of_mem _ hy)
    linarith

/-- When every player's unilateral payoff section on $S_i$ is bounded above, the Nikaido–Isoda
bifunction $y \mapsto \Psi_u(x, y)$ is bounded above on $\prod_i S_i$. -/
theorem bddAbove_nikaidoIsoda [Fintype ι] [DecidableEq ι] {S : ∀ i, Set (X i)}
    {u : ι → (∀ j, X j) → ℝ} {x : ∀ j, X j}
    (hbdd : ∀ i, BddAbove ((fun y ↦ u i (Function.update x i y)) '' S i)) :
    BddAbove ((fun y ↦ nikaidoIsoda u x y) '' Set.pi Set.univ S) := by
  refine ⟨∑ i, ((hbdd i).some - u i x), ?_⟩
  rintro _ ⟨y, hy, rfl⟩
  simp only [nikaidoIsoda_apply]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have hyi : u i (Function.update x i (y i)) ≤ (hbdd i).some :=
    (hbdd i).some_mem (Set.mem_image_of_mem _ (hy i trivial))
  linarith

/-- Variant of `bddAbove_nikaidoIsoda` under boundedness above of shifted unilateral gains
$y_i \mapsto u_i(x_{-i}, y_i) - u_i(x)$ on $S_i$. -/
theorem bddAbove_nikaidoIsoda_of_sub [Fintype ι] [DecidableEq ι] {S : ∀ i, Set (X i)}
    {u : ι → (∀ j, X j) → ℝ} {x : ∀ j, X j}
    (hbdd : ∀ i, BddAbove ((fun y ↦ u i (Function.update x i y) - u i x) '' S i)) :
    BddAbove ((fun y ↦ nikaidoIsoda u x y) '' Set.pi Set.univ S) :=
  bddAbove_nikaidoIsoda fun i ↦ bddAbove_sub_self_image_iff.mp (hbdd i)

/-- Player $i$'s unilateral regret is nonnegative whenever $x_i \in S_i$ and the unilateral gain
image on $S_i$ is bounded above. -/
theorem playerRegretOn_nonneg [DecidableEq ι] {S : ∀ i, Set (X i)}
    {u : ι → (∀ j, X j) → ℝ} {i : ι} {x : ∀ j, X j} (hxi : x i ∈ S i)
    (hbdd : BddAbove ((fun y ↦ u i (Function.update x i y) - u i x) '' S i)) :
    0 ≤ playerRegretOn S u i x := by
  rw [playerRegretOn_def]
  refine le_csSup hbdd ⟨x i, hxi, ?_⟩
  simp only [Function.update_eq_self, sub_self]

/-- When $x_i \in S_i$ and player $i$'s unilateral gains on $S_i$ are bounded above, player $i$'s
regret vanishes if and only if $x_i$ is a constrained best response to $x$ on $S_i$. -/
theorem playerRegretOn_eq_zero_iff [DecidableEq ι] {S : ∀ i, Set (X i)}
    {u : ι → (∀ j, X j) → ℝ} {i : ι} {x : ∀ j, X j} (hxi : x i ∈ S i)
    (hbdd : BddAbove ((fun y ↦ u i (Function.update x i y) - u i x) '' S i)) :
    playerRegretOn S u i x = 0 ↔ IsBestResponseOn S u i x (x i) := by
  constructor
  · intro h0
    refine ⟨hxi, fun z hz ↦ ?_⟩
    have hle : u i (Function.update x i z) - u i x ≤ 0 := by
      rw [← h0, playerRegretOn_def]
      exact le_csSup hbdd (Set.mem_image_of_mem _ hz)
    simpa only [Function.update_eq_self, sub_nonpos] using hle
  · intro hbr
    refine le_antisymm ?_ (playerRegretOn_nonneg hxi hbdd)
    rw [playerRegretOn_def]
    refine csSup_le (Set.Nonempty.image _ ⟨x i, hxi⟩) ?_
    rintro _ ⟨z, hz, rfl⟩
    have hle := hbr.le hz
    rwa [Function.update_eq_self, ← sub_nonpos] at hle

/-- Separable supremum identity: when every $S_i$ is nonempty and every player's unilateral gains
on $S_i$ are bounded above, aggregate Nikaido–Isoda regret equals the sum of individual player
regrets. -/
theorem nikaidoIsodaRegretOn_eq_sum_playerRegretOn [Fintype ι] [DecidableEq ι]
    {S : ∀ i, Set (X i)} {u : ι → (∀ j, X j) → ℝ} {x : ∀ j, X j}
    (hS : ∀ i, (S i).Nonempty)
    (hbdd : ∀ i, BddAbove ((fun y ↦ u i (Function.update x i y) - u i x) '' S i)) :
    nikaidoIsodaRegretOn S u x = ∑ i, playerRegretOn S u i x := by
  rw [nikaidoIsodaRegretOn_def]
  let A : Set ℝ := (fun y ↦ nikaidoIsoda u x y) '' Set.pi Set.univ S
  have hpi_ne : (Set.pi Set.univ S).Nonempty :=
    ⟨fun i ↦ (hS i).choose, fun i _ ↦ (hS i).choose_spec⟩
  have hA_ne : A.Nonempty := hpi_ne.image _
  have hupper : ∀ r ∈ A, r ≤ ∑ i, playerRegretOn S u i x := by
    rintro _ ⟨y, hy, rfl⟩
    simp only [nikaidoIsoda_apply]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [playerRegretOn_def]
    exact le_csSup (hbdd i) (Set.mem_image_of_mem _ (hy i trivial))
  have hA_bdd : BddAbove A := ⟨∑ i, playerRegretOn S u i x, hupper⟩
  refine le_antisymm (csSup_le hA_ne hupper) ?_
  have heps_bound : ∀ ε > 0, ∑ i, playerRegretOn S u i x ≤ sSup A + (Fintype.card ι : ℝ) * ε := by
    intro ε hε
    have hex : ∀ i, ∃ z ∈ S i,
        playerRegretOn S u i x - ε < u i (Function.update x i z) - u i x := by
      intro i
      have hlt : playerRegretOn S u i x - ε <
          sSup ((fun z ↦ u i (Function.update x i z) - u i x) '' S i) := by
        rw [← playerRegretOn_def]
        linarith
      obtain ⟨_, ⟨z, hz, rfl⟩, hzlt⟩ := exists_lt_of_lt_csSup ((hS i).image _) hlt
      exact ⟨z, hz, hzlt⟩
    let z : ∀ i, X i := fun i ↦ (hex i).choose
    have hz_mem : z ∈ Set.pi Set.univ S := fun i _ ↦ (hex i).choose_spec.1
    have hsum_le : ∑ i, (playerRegretOn S u i x - ε) ≤ nikaidoIsoda u x z := by
      rw [nikaidoIsoda_apply]
      exact Finset.sum_le_sum fun i _ ↦ (hex i).choose_spec.2.le
    have hni_le : nikaidoIsoda u x z ≤ sSup A :=
      le_csSup hA_bdd (Set.mem_image_of_mem _ hz_mem)
    have hsum_sub : ∑ i, (playerRegretOn S u i x - ε) =
        (∑ i, playerRegretOn S u i x) - (Fintype.card ι : ℝ) * ε := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    linarith
  by_cases hcard : Fintype.card ι = 0
  · have h1 := heps_bound 1 one_pos
    simpa only [hcard, Nat.cast_zero, zero_mul, add_zero] using h1
  · refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
    have hcpos : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hcard)
    have h1 := heps_bound (δ / Fintype.card ι) (div_pos hδ hcpos)
    rwa [mul_div_cancel₀ δ hcpos.ne'] at h1

/-- Unshifted-section form of `nikaidoIsodaRegretOn_eq_sum_playerRegretOn`: when every $S_i$ is
nonempty and every player's unilateral payoff section $y_i \mapsto u_i(x_{-i}, y_i)$ on $S_i$ is
bounded above, aggregate Nikaido–Isoda regret equals the sum of individual player regrets. -/
theorem nikaidoIsodaRegretOn_eq_sum_playerRegretOn_of_bddAbove [Fintype ι] [DecidableEq ι]
    {S : ∀ i, Set (X i)} {u : ι → (∀ j, X j) → ℝ} {x : ∀ j, X j}
    (hS : ∀ i, (S i).Nonempty)
    (hbdd : ∀ i, BddAbove ((fun y ↦ u i (Function.update x i y)) '' S i)) :
    nikaidoIsodaRegretOn S u x = ∑ i, playerRegretOn S u i x :=
  nikaidoIsodaRegretOn_eq_sum_playerRegretOn hS fun i ↦ bddAbove_sub_self_image_iff.mpr (hbdd i)

/-- Aggregate Nikaido–Isoda regret is nonnegative at any feasible profile $x \in \prod_i S_i$
when unilateral gains are bounded above. -/
theorem nikaidoIsodaRegretOn_nonneg [Fintype ι] [DecidableEq ι] {S : ∀ i, Set (X i)}
    {u : ι → (∀ j, X j) → ℝ} {x : ∀ j, X j} (hx : x ∈ Set.pi Set.univ S)
    (hbdd : ∀ i, BddAbove ((fun y ↦ u i (Function.update x i y) - u i x) '' S i)) :
    0 ≤ nikaidoIsodaRegretOn S u x := by
  rw [nikaidoIsodaRegretOn_eq_sum_playerRegretOn (fun i ↦ ⟨x i, hx i trivial⟩) hbdd]
  exact Finset.sum_nonneg fun i _ ↦ playerRegretOn_nonneg (hx i trivial) (hbdd i)

/-- Zero-regret characterization of Nash equilibrium: for $x \in \prod_i S_i$ with bounded-above
unilateral gains, $x$ is a constrained Nash equilibrium on $S$ if and only if its Nikaido–Isoda
regret vanishes. -/
theorem isNashEquilibriumOn_iff_nikaidoIsodaRegretOn_eq_zero [Fintype ι] [DecidableEq ι]
    {S : ∀ i, Set (X i)} {u : ι → (∀ j, X j) → ℝ} {x : ∀ j, X j}
    (hx : x ∈ Set.pi Set.univ S)
    (hbdd : ∀ i, BddAbove ((fun y ↦ u i (Function.update x i y) - u i x) '' S i)) :
    IsNashEquilibriumOn S u x ↔ nikaidoIsodaRegretOn S u x = 0 := by
  rw [isNashEquilibriumOn_iff_forall_isBestResponseOn,
    nikaidoIsodaRegretOn_eq_sum_playerRegretOn (fun i ↦ ⟨x i, hx i trivial⟩) hbdd,
    Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ playerRegretOn_nonneg (hx i trivial) (hbdd i)]
  exact ⟨fun h i _ ↦ (playerRegretOn_eq_zero_iff (hx i trivial) (hbdd i)).mpr (h i),
    fun h i ↦ (playerRegretOn_eq_zero_iff (hx i trivial) (hbdd i)).mp (h i (Finset.mem_univ i))⟩

/-- Any feasible profile $x \in \prod_i S_i$ with bounded-above unilateral gains and aggregate
Nikaido–Isoda regret at most $\varepsilon$ is an $\varepsilon$-Nash equilibrium on $S$. -/
theorem isEpsNashEquilibriumOn_of_nikaidoIsodaRegretOn_le [Fintype ι] [DecidableEq ι]
    {S : ∀ i, Set (X i)} {u : ι → (∀ j, X j) → ℝ} {ε : ℝ} {x : ∀ j, X j}
    (hx : x ∈ Set.pi Set.univ S)
    (hbdd : ∀ i, BddAbove ((fun y ↦ u i (Function.update x i y) - u i x) '' S i))
    (hle : nikaidoIsodaRegretOn S u x ≤ ε) :
    IsEpsNashEquilibriumOn S u ε x := by
  refine ⟨fun i ↦ hx i trivial, fun i y hy ↦ ?_⟩
  have hy_le : u i (Function.update x i y) - u i x ≤ playerRegretOn S u i x := by
    rw [playerRegretOn_def]
    exact le_csSup (hbdd i) (Set.mem_image_of_mem _ hy)
  have hreg_le : playerRegretOn S u i x ≤ nikaidoIsodaRegretOn S u x := by
    rw [nikaidoIsodaRegretOn_eq_sum_playerRegretOn (fun j ↦ ⟨x j, hx j trivial⟩) hbdd]
    exact Finset.single_le_sum (fun j _ ↦ playerRegretOn_nonneg (hx j trivial) (hbdd j))
      (Finset.mem_univ i)
  linarith

/-- Every constrained $\varepsilon$-Nash equilibrium $x$ on $S$ has individual unilateral regret
at most $\varepsilon$ for each player $i$. -/
theorem playerRegretOn_le_of_isEpsNashEquilibriumOn [DecidableEq ι] {S : ∀ i, Set (X i)}
    {u : ι → (∀ j, X j) → ℝ} {ε : ℝ} {x : ∀ j, X j}
    (heps : IsEpsNashEquilibriumOn S u ε x) (i : ι) :
    playerRegretOn S u i x ≤ ε := by
  rw [playerRegretOn_def]
  refine csSup_le (Set.Nonempty.image _ ⟨x i, heps.1 i⟩) ?_
  rintro _ ⟨y, hy, rfl⟩
  linarith [heps.2 i y hy]

/-- For a feasible profile $x \in \prod_i S_i$ whose unilateral payoff sections on $S_i$ are
bounded above, $x$ is an $\varepsilon$-Nash equilibrium on $S$ if and only if every player's
individual unilateral regret on $S_i$ is at most $\varepsilon$. -/
theorem isEpsNashEquilibriumOn_iff_forall_playerRegretOn_le [DecidableEq ι] {S : ∀ i, Set (X i)}
    {u : ι → (∀ j, X j) → ℝ} {ε : ℝ} {x : ∀ j, X j} (hx : x ∈ Set.pi Set.univ S)
    (hbdd : ∀ i, BddAbove ((fun y ↦ u i (Function.update x i y)) '' S i)) :
    IsEpsNashEquilibriumOn S u ε x ↔ ∀ i, playerRegretOn S u i x ≤ ε := by
  refine ⟨playerRegretOn_le_of_isEpsNashEquilibriumOn,
    fun hle ↦ ⟨fun i ↦ hx i trivial, fun i y hy ↦ ?_⟩⟩
  have hy_le : u i (Function.update x i y) - u i x ≤ playerRegretOn S u i x := by
    rw [playerRegretOn_def]
    exact le_csSup (bddAbove_sub_self_image_iff.mpr (hbdd i)) (Set.mem_image_of_mem _ hy)
  linarith [hle i]

/-- Converse quantitative bound: every constrained $\varepsilon$-Nash equilibrium $x$ on $S$ has
aggregate Nikaido–Isoda regret at most $|\iota| \cdot \varepsilon$. -/
theorem nikaidoIsodaRegretOn_le_card_mul_of_isEpsNashEquilibriumOn [Fintype ι] [DecidableEq ι]
    {S : ∀ i, Set (X i)} {u : ι → (∀ j, X j) → ℝ} {ε : ℝ} {x : ∀ j, X j}
    (heps : IsEpsNashEquilibriumOn S u ε x) :
    nikaidoIsodaRegretOn S u x ≤ (Fintype.card ι : ℝ) * ε := by
  rw [nikaidoIsodaRegretOn_def]
  refine csSup_le ⟨nikaidoIsoda u x x, x, fun i _ ↦ heps.1 i, rfl⟩ ?_
  rintro _ ⟨y, hy, rfl⟩
  simp only [nikaidoIsoda_apply]
  calc
    ∑ i, (u i (Function.update x i (y i)) - u i x) ≤ ∑ _i : ι, ε := by
      refine Finset.sum_le_sum fun i _ ↦ ?_
      linarith [heps.2 i (y i) (hy i trivial)]
    _ = (Fintype.card ι : ℝ) * ε := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

/-- Parametric supremum continuity over a nonempty compact fiber without Hausdorff separation. -/
private lemma continuousOn_sSup_image {α γ : Type*} [TopologicalSpace α] [TopologicalSpace γ]
    {s : Set α} {t : Set γ} {F : α × γ → ℝ} (ht_ne : t.Nonempty) (ht_comp : IsCompact t)
    (hF : ContinuousOn F (s ×ˢ t)) :
    ContinuousOn (fun x ↦ sSup ((fun y ↦ F (x, y)) '' t)) s := by
  rw [continuousOn_iff_continuous_domRestrict]
  have : CompactSpace ↥t := isCompact_iff_compactSpace.mp ht_comp
  let f : ↥s × ↥t → ℝ := fun q ↦ F (q.1.1, q.2.1)
  have hf_cont : Continuous f := by
    have hmap : Continuous (fun q : ↥s × ↥t ↦ (q.1.1, q.2.1)) :=
      (continuous_subtype_val.comp continuous_fst).prodMk
        (continuous_subtype_val.comp continuous_snd)
    exact hF.comp_continuous hmap fun q ↦ ⟨q.1.2, q.2.2⟩
  have hslice_bdd : ∀ q : ↥s, BddAbove ((fun y ↦ F (q.1, y)) '' t) := by
    intro q
    refine (ht_comp.image_of_continuousOn ?_).bddAbove
    exact hF.comp (continuous_const.prodMk continuous_id).continuousOn fun y hy ↦ ⟨q.2, hy⟩
  rw [continuous_iff_continuousAt]
  intro q₀
  rw [ContinuousAt, Metric.tendsto_nhds]
  intro ε hε
  have hε2 : 0 < ε / 2 := half_pos hε
  let U : Set (↥s × ↥t) := {q | |f q - f (q₀, q.2)| < ε / 2}
  have hU_open : IsOpen U := by
    refine isOpen_lt ?_ continuous_const
    exact (hf_cont.sub (hf_cont.comp (continuous_const.prodMk continuous_snd))).abs
  have h_sub : ({q₀} : Set ↥s) ×ˢ (Set.univ : Set ↥t) ⊆ U := by
    rintro ⟨q, r⟩ ⟨hq, _⟩
    have hq_eq : q = q₀ := Set.mem_singleton_iff.mp hq
    subst hq_eq
    simp only [U, Set.mem_ofPred_eq, sub_self, abs_zero, hε2]
  obtain ⟨V, W, hV_open, _, hq₀V, hW_univ, hVW⟩ :=
    generalized_tube_lemma isCompact_singleton isCompact_univ hU_open h_sub
  filter_upwards [hV_open.mem_nhds (hq₀V (Set.mem_singleton q₀))] with q hq
  simp only [Set.domRestrict_apply]
  rw [Real.dist_eq]
  have h_le1 : sSup ((fun y ↦ F (q.1, y)) '' t) ≤ sSup ((fun y ↦ F (q₀.1, y)) '' t) + ε / 2 := by
    refine csSup_le (ht_ne.image _) ?_
    rintro _ ⟨y, hy, rfl⟩
    have habs : (q, (⟨y, hy⟩ : ↥t)) ∈ U := hVW ⟨hq, hW_univ (Set.mem_univ (⟨y, hy⟩ : ↥t))⟩
    simp only [U, f, Set.mem_ofPred_eq] at habs
    have h1 : F (q.1, y) ≤ F (q₀.1, y) + ε / 2 := by linarith [(abs_lt.mp habs).2]
    have h2 : F (q₀.1, y) ≤ sSup ((fun z ↦ F (q₀.1, z)) '' t) :=
      le_csSup (hslice_bdd q₀) (Set.mem_image_of_mem _ hy)
    linarith
  have h_le2 : sSup ((fun y ↦ F (q₀.1, y)) '' t) ≤ sSup ((fun y ↦ F (q.1, y)) '' t) + ε / 2 := by
    refine csSup_le (ht_ne.image _) ?_
    rintro _ ⟨y, hy, rfl⟩
    have habs : (q, (⟨y, hy⟩ : ↥t)) ∈ U := hVW ⟨hq, hW_univ (Set.mem_univ (⟨y, hy⟩ : ↥t))⟩
    simp only [U, f, Set.mem_ofPred_eq] at habs
    have h1 : F (q₀.1, y) ≤ F (q.1, y) + ε / 2 := by linarith [(abs_lt.mp habs).1]
    have h2 : F (q.1, y) ≤ sSup ((fun z ↦ F (q.1, z)) '' t) :=
      le_csSup (hslice_bdd q) (Set.mem_image_of_mem _ hy)
    linarith
  rw [abs_lt]
  exact ⟨by linarith, by linarith⟩

/-- Continuity of the coordinate-update map $(x, y) \mapsto (x_{-i}, y_i)$ on product spaces. -/
private lemma continuous_update_snd [DecidableEq ι] [∀ j, TopologicalSpace (X j)] (i : ι) :
    Continuous (fun p : (∀ j, X j) × (∀ j, X j) ↦ Function.update p.1 i (p.2 i)) := by
  refine continuous_pi fun j ↦ ?_
  by_cases hji : j = i
  · subst hji
    simp_rw [Function.update_self]
    exact (continuous_apply j).comp continuous_snd
  · simp_rw [Function.update_of_ne hji]
    exact (continuous_apply j).comp continuous_fst

/-- Joint continuity of the Nikaido–Isoda regret function on $\prod_i S_i$ when each $S_i$ is
nonempty and compact and each payoff $u_i$ is continuous on $\prod_j S_j$. -/
theorem continuousOn_nikaidoIsodaRegretOn [Fintype ι] [DecidableEq ι]
    [∀ i, TopologicalSpace (X i)] {S : ∀ i, Set (X i)} {u : ι → (∀ j, X j) → ℝ}
    (hne : ∀ i, (S i).Nonempty) (hcomp : ∀ i, IsCompact (S i))
    (hcont : ∀ i, ContinuousOn (u i) (Set.pi Set.univ S)) :
    ContinuousOn (nikaidoIsodaRegretOn S u) (Set.pi Set.univ S) := by
  have hpi_ne : (Set.pi Set.univ S).Nonempty :=
    ⟨fun i ↦ (hne i).choose, fun i _ ↦ (hne i).choose_spec⟩
  have hpi_comp : IsCompact (Set.pi Set.univ S) := isCompact_univ_pi hcomp
  have hterm_cont : ∀ i : ι,
      ContinuousOn (fun p : (∀ j, X j) × (∀ j, X j) ↦
        u i (Function.update p.1 i (p.2 i)) - u i p.1)
        (Set.pi Set.univ S ×ˢ Set.pi Set.univ S) := by
    intro i
    refine ContinuousOn.sub ?_ ?_
    · refine (hcont i).comp (continuous_update_snd i).continuousOn ?_
      rintro ⟨x, y⟩ ⟨hx, hy⟩ j -
      by_cases hji : j = i
      · subst hji
        simpa only [Function.update_self] using hy j trivial
      · simpa only [Function.update_of_ne hji] using hx j trivial
    · exact (hcont i).comp continuous_fst.continuousOn fun p hp ↦ hp.1
  have hsum_cont : ∀ s : Finset ι,
      ContinuousOn (fun p : (∀ j, X j) × (∀ j, X j) ↦
        ∑ i ∈ s, (u i (Function.update p.1 i (p.2 i)) - u i p.1))
        (Set.pi Set.univ S ×ˢ Set.pi Set.univ S) := by
    intro s
    induction s using Finset.cons_induction with
    | empty =>
      simp_rw [Finset.sum_empty]
      exact continuousOn_const
    | cons i s his ih =>
      simp_rw [Finset.sum_cons]
      exact (hterm_cont i).add ih
  have hF_cont : ContinuousOn (fun p : (∀ j, X j) × (∀ j, X j) ↦ nikaidoIsoda u p.1 p.2)
      (Set.pi Set.univ S ×ˢ Set.pi Set.univ S) := hsum_cont Finset.univ
  exact continuousOn_sSup_image hpi_ne hpi_comp hF_cont

/-- Compactness of the set of constrained pure Nash equilibria when each strategy set $S_i$ is
compact and each payoff $u_i$ is continuous on $\prod_j S_j$ (requiring no Hausdorff assumption on
the strategy spaces). -/
theorem isCompact_setOf_isNashEquilibriumOn [Finite ι] [DecidableEq ι]
    [∀ i, TopologicalSpace (X i)] {S : ∀ i, Set (X i)} {u : ι → (∀ j, X j) → ℝ}
    (hcomp : ∀ i, IsCompact (S i))
    (hcont : ∀ i, ContinuousOn (u i) (Set.pi Set.univ S)) :
    IsCompact {x : ∀ i, X i | IsNashEquilibriumOn S u x} := by
  let _ : Fintype ι := Fintype.ofFinite ι
  by_cases hne : ∀ i, (S i).Nonempty
  · let K : Set (∀ i, X i) := Set.pi Set.univ S
    have hK_comp : IsCompact K := isCompact_univ_pi hcomp
    have : CompactSpace ↥K := isCompact_iff_compactSpace.mp hK_comp
    have hr_cont : Continuous (K.domRestrict (nikaidoIsodaRegretOn S u)) :=
      continuousOn_iff_continuous_domRestrict.mp (continuousOn_nikaidoIsodaRegretOn hne hcomp hcont)
    have hZ_closed : IsClosed ((K.domRestrict (nikaidoIsodaRegretOn S u)) ⁻¹' {0}) :=
      isClosed_singleton.preimage hr_cont
    have hZ_comp : IsCompact ((K.domRestrict (nikaidoIsodaRegretOn S u)) ⁻¹' {0}) :=
      hZ_closed.isCompact
    have hboun : ∀ x ∈ K, ∀ i,
        BddAbove ((fun y ↦ u i (Function.update x i y) - u i x) '' S i) := by
      intro x hx i
      refine ((hcomp i).image_of_continuousOn ?_).bddAbove
      refine ContinuousOn.sub ?_ continuousOn_const
      have hupd_cont : Continuous (fun y : X i ↦ Function.update x i y) := by
        refine continuous_pi fun j ↦ ?_
        by_cases hji : j = i
        · subst hji
          simp_rw [Function.update_self]
          exact continuous_id'
        · simp_rw [Function.update_of_ne hji]
          exact continuous_const
      refine (hcont i).comp hupd_cont.continuousOn fun y hy j _ ↦ ?_
      by_cases hji : j = i
      · subst hji
        simpa only [Function.update_self] using hy
      · simpa only [Function.update_of_ne hji] using hx j trivial
    have heq : {x : ∀ i, X i | IsNashEquilibriumOn S u x} =
        Subtype.val '' ((K.domRestrict (nikaidoIsodaRegretOn S u)) ⁻¹' {0}) := by
      ext x
      constructor
      · intro hx
        have hxK : x ∈ K := fun i _ ↦ hx.mem i
        refine ⟨⟨x, hxK⟩, ?_, rfl⟩
        exact (isNashEquilibriumOn_iff_nikaidoIsodaRegretOn_eq_zero hxK (hboun x hxK)).mp hx
      · rintro ⟨⟨x, hxK⟩, hx0, rfl⟩
        exact (isNashEquilibriumOn_iff_nikaidoIsodaRegretOn_eq_zero hxK (hboun x hxK)).mpr hx0
    rw [heq]
    exact hZ_comp.image continuous_subtype_val
  · have hemp : {x : ∀ i, X i | IsNashEquilibriumOn S u x} = ∅ := by
      refine Set.eq_empty_iff_forall_notMem.mpr fun x hx ↦ hne ?_
      exact fun i ↦ ⟨x i, hx.mem i⟩
    rw [hemp]
    exact isCompact_empty

end NikaidoIsoda

section StrategicGameWitnesses

/-- Two-player Prisoner's Dilemma payoff profile on `Fin 2 → Fin 2` (`0` = cooperate,
`1` = defect), with mutual cooperation payoff $2$, unilateral defection temptation $3$, sucker's
payoff $0$, and mutual defection punishment $1$. -/
def prisonersDilemmaPayoff (i : Fin 2) (x : Fin 2 → Fin 2) : ℝ :=
  if i = 0 then
    (if x 0 = 1 then 1 else 0) + (if x 1 = 0 then 2 else 0)
  else
    (if x 1 = 1 then 1 else 0) + (if x 0 = 0 then 2 else 0)

/-- Definitional equality for `prisonersDilemmaPayoff`. -/
theorem prisonersDilemmaPayoff_def (i : Fin 2) (x : Fin 2 → Fin 2) :
    prisonersDilemmaPayoff i x =
      if i = 0 then
        (if x 0 = 1 then 1 else 0) + (if x 1 = 0 then 2 else 0)
      else
        (if x 1 = 1 then 1 else 0) + (if x 0 = 0 then 2 else 0) :=
  rfl

/-- Player $0$'s payoff evaluation in `prisonersDilemmaPayoff`. -/
@[simp, grind =]
theorem prisonersDilemmaPayoff_zero (x : Fin 2 → Fin 2) :
    prisonersDilemmaPayoff 0 x = (if x 0 = 1 then 1 else 0) + (if x 1 = 0 then 2 else 0) :=
  rfl

/-- Player $1$'s payoff evaluation in `prisonersDilemmaPayoff`. -/
@[simp, grind =]
theorem prisonersDilemmaPayoff_one (x : Fin 2 → Fin 2) :
    prisonersDilemmaPayoff 1 x = (if x 1 = 1 then 1 else 0) + (if x 0 = 0 then 2 else 0) :=
  rfl

/-- Two-player zero-sum Matching Pennies payoff profile on `Fin 2 → Fin 2`: player $0$ wins $+1$
on matching actions and $-1$ on mismatching actions, while player $1$ receives the opposite. -/
def matchingPenniesPayoff (i : Fin 2) (x : Fin 2 → Fin 2) : ℝ :=
  if i = 0 then
    if x 0 = x 1 then 1 else -1
  else
    if x 0 = x 1 then -1 else 1

/-- Definitional equality for `matchingPenniesPayoff`. -/
theorem matchingPenniesPayoff_def (i : Fin 2) (x : Fin 2 → Fin 2) :
    matchingPenniesPayoff i x =
      if i = 0 then
        if x 0 = x 1 then 1 else -1
      else
        if x 0 = x 1 then -1 else 1 :=
  rfl

/-- Player $0$'s payoff evaluation in `matchingPenniesPayoff`. -/
@[simp, grind =]
theorem matchingPenniesPayoff_zero (x : Fin 2 → Fin 2) :
    matchingPenniesPayoff 0 x = if x 0 = x 1 then 1 else -1 :=
  rfl

/-- Player $1$'s payoff evaluation in `matchingPenniesPayoff`. -/
@[simp, grind =]
theorem matchingPenniesPayoff_one (x : Fin 2 → Fin 2) :
    matchingPenniesPayoff 1 x = if x 0 = x 1 then -1 else 1 := by
  rfl

/-- In the Prisoner's Dilemma, action $1$ (defect) strictly dominates action $0$ (cooperate) for
each player $i \in \mathrm{Fin}\, 2$. -/
theorem strictlyDominatesOn_prisonersDilemma (i : Fin 2) :
    StrictlyDominatesOn (fun _ ↦ Set.univ) prisonersDilemmaPayoff i 1 0 := by
  refine ⟨trivial, trivial, fun x _ ↦ ?_⟩
  fin_cases i <;> simp

/-- In the Prisoner's Dilemma, action $0$ (cooperate) does not strictly dominate action $1$
(defect) for either player. -/
theorem not_strictlyDominatesOn_zero_one_prisonersDilemma (i : Fin 2) :
    ¬ StrictlyDominatesOn (fun _ ↦ Set.univ) prisonersDilemmaPayoff i 0 1 := by
  intro hdom
  have hlt := hdom.2.2 (fun _ ↦ 1) (fun _ _ ↦ trivial)
  fin_cases i
  · simp only [Fin.zero_eta, prisonersDilemmaPayoff_zero, Function.update_self,
      Function.update_of_ne (by decide : (1 : Fin 2) ≠ 0), one_ne_zero, zero_ne_one, ↓reduceIte,
      add_zero] at hlt
    linarith
  · simp only [Fin.mk_one, prisonersDilemmaPayoff_one, Function.update_self,
      Function.update_of_ne (by decide : (0 : Fin 2) ≠ 1), one_ne_zero, zero_ne_one, ↓reduceIte,
      add_zero] at hlt
    linarith

/-- In the Prisoner's Dilemma, action $1$ (defect) is a best response for player $i$ against every
strategy profile $x$. -/
theorem isBestResponse_prisonersDilemma (i : Fin 2) (x : Fin 2 → Fin 2) :
    IsBestResponse prisonersDilemmaPayoff i x 1 := by
  intro z
  fin_cases i <;> fin_cases z <;> simp

/-- In the Prisoner's Dilemma, action $0$ (cooperate) is never a best response for player $i$
against any strategy profile $x$. -/
theorem not_isBestResponse_prisonersDilemma (i : Fin 2) (x : Fin 2 → Fin 2) :
    ¬ IsBestResponse prisonersDilemmaPayoff i x 0 :=
  fun h ↦ not_isBestResponseOn_of_strictlyDominatesOn (S := fun _ ↦ Set.univ) (fun _ _ ↦ trivial)
    (strictlyDominatesOn_prisonersDilemma i) (isBestResponseOn_univ_iff.mpr h)

/-- In the Prisoner's Dilemma, action $1$ (defect) is a constrained best response on `Set.univ`
for player $i$ against every strategy profile $x$. -/
theorem isBestResponseOn_prisonersDilemma (i : Fin 2) (x : Fin 2 → Fin 2) :
    IsBestResponseOn (fun _ ↦ Set.univ) prisonersDilemmaPayoff i x 1 :=
  isBestResponseOn_univ_iff.mpr (isBestResponse_prisonersDilemma i x)

/-- In the Prisoner's Dilemma, action $0$ (cooperate) is never a constrained best response on
`Set.univ` for player $i$ against any strategy profile $x$. -/
theorem not_isBestResponseOn_prisonersDilemma (i : Fin 2) (x : Fin 2 → Fin 2) :
    ¬ IsBestResponseOn (fun _ ↦ Set.univ) prisonersDilemmaPayoff i x 0 :=
  not_isBestResponseOn_of_strictlyDominatesOn (fun _ _ ↦ trivial)
    (strictlyDominatesOn_prisonersDilemma i)

/-- Mutual defection `(fun _ ↦ 1)` is a pure Nash equilibrium of the Prisoner's Dilemma. -/
theorem isNashEquilibrium_const_one_prisonersDilemma :
    IsNashEquilibrium prisonersDilemmaPayoff (fun _ ↦ 1) := by
  intro i y
  fin_cases i <;> fin_cases y <;> simp

/-- Mutual defection `(fun _ ↦ 1)` is the unique pure Nash equilibrium of the Prisoner's
Dilemma. -/
theorem isNashEquilibrium_prisonersDilemma_iff (x : Fin 2 → Fin 2) :
    IsNashEquilibrium prisonersDilemmaPayoff x ↔ x = fun _ ↦ 1 := by
  constructor
  · intro hx
    have hx_on : IsNashEquilibriumOn (fun _ ↦ Set.univ) prisonersDilemmaPayoff x :=
      isNashEquilibriumOn_univ_iff.mpr hx
    ext i
    have hne0 : x i ≠ 0 :=
      ne_of_isNashEquilibriumOn_of_strictlyDominatesOn hx_on
        (strictlyDominatesOn_prisonersDilemma i)
    have hlt2 := (x i).isLt
    omega
  · rintro rfl
    exact isNashEquilibrium_const_one_prisonersDilemma

/-- Existence and uniqueness of a pure Nash equilibrium in the Prisoner's Dilemma. -/
theorem existsUnique_isNashEquilibrium_prisonersDilemma :
    ∃! x : Fin 2 → Fin 2, IsNashEquilibrium prisonersDilemmaPayoff x :=
  ⟨fun _ ↦ 1, isNashEquilibrium_const_one_prisonersDilemma,
    fun _ hx ↦ (isNashEquilibrium_prisonersDilemma_iff _).mp hx⟩

/-- Mutual cooperation `(fun _ ↦ 0)` is not a pure Nash equilibrium of the Prisoner's Dilemma. -/
theorem not_isNashEquilibrium_const_zero_prisonersDilemma :
    ¬ IsNashEquilibrium prisonersDilemmaPayoff (fun _ ↦ 0) := by
  rw [isNashEquilibrium_prisonersDilemma_iff]
  intro h
  have h0 : (0 : Fin 2) = 1 := congr_fun h 0
  omega

/-- Matching Pennies admits no pure Nash equilibrium. -/
theorem not_exists_isNashEquilibrium_matchingPennies :
    ¬ ∃ x, IsNashEquilibrium matchingPenniesPayoff x := by
  rintro ⟨x, hx⟩
  have h0 := hx 0 (x 1)
  have hmatch : x 0 = x 1 := by
    by_contra hne
    simp only [matchingPenniesPayoff_zero, Function.update_self,
      Function.update_of_ne (by decide : (1 : Fin 2) ≠ 0), ↓reduceIte, hne] at h0
    linarith
  have h1 := hx 1 (x 1 + 1)
  have hmismatch : ∀ a : Fin 2, a ≠ a + 1 := by decide
  have hne1 : x 1 ≠ x 1 + 1 := hmismatch (x 1)
  simp only [matchingPenniesPayoff_one,
    Function.update_of_ne (by decide : (0 : Fin 2) ≠ 1),
    Function.update_self, hmatch, hne1, ↓reduceIte] at h1
  linarith

/-- Every pure strategy profile in Matching Pennies is a constrained $2$-Nash equilibrium on
`Set.univ`. -/
theorem isEpsNashEquilibriumOn_matchingPennies (x : Fin 2 → Fin 2) :
    IsEpsNashEquilibriumOn (fun _ ↦ Set.univ) matchingPenniesPayoff 2 x := by
  refine ⟨fun _ ↦ trivial, fun i y _ ↦ ?_⟩
  fin_cases i
  · simp only [Fin.zero_eta, matchingPenniesPayoff_zero]
    split_ifs <;> norm_num
  · simp only [Fin.mk_one, matchingPenniesPayoff_one]
    split_ifs <;> norm_num

/-- No pure strategy profile in Matching Pennies is a constrained $\varepsilon$-Nash equilibrium on
`Set.univ` for any $\varepsilon < 2$. -/
theorem not_isEpsNashEquilibriumOn_matchingPennies {ε : ℝ} (hε : ε < 2) (x : Fin 2 → Fin 2) :
    ¬ IsEpsNashEquilibriumOn (fun _ ↦ Set.univ) matchingPenniesPayoff ε x := by
  intro h
  by_cases hmatch : x 0 = x 1
  · have h1 := h.2 1 (x 1 + 1) trivial
    have hne1 : x 1 ≠ x 1 + 1 := by
      have : ∀ a : Fin 2, a ≠ a + 1 := by decide
      exact this (x 1)
    simp only [matchingPenniesPayoff_one,
      Function.update_of_ne (by decide : (0 : Fin 2) ≠ 1),
      Function.update_self, hmatch, hne1, ↓reduceIte] at h1
    linarith
  · have h0 := h.2 0 (x 1) trivial
    simp only [matchingPenniesPayoff_zero, Function.update_self,
      Function.update_of_ne (by decide : (1 : Fin 2) ≠ 0), hmatch, ↓reduceIte] at h0
    linarith

/-- Nontrivial positive witness for `IsBestResponseOn` on a two-player game with two actions per
player. -/
theorem exists_nontrivial_isBestResponseOn :
    ∃ (n m : ℕ) (S : Fin n → Set (Fin m)) (u : Fin n → (Fin n → Fin m) → ℝ)
      (i : Fin n) (x : Fin n → Fin m) (y : Fin m),
      Nontrivial (Fin n) ∧ Nontrivial (Fin m) ∧ IsBestResponseOn S u i x y :=
  ⟨2, 2, fun _ ↦ Set.univ, prisonersDilemmaPayoff, 0, fun _ ↦ 0, 1, inferInstance, inferInstance,
    isBestResponseOn_prisonersDilemma 0 (fun _ ↦ 0)⟩

/-- Nontrivial negative witness for `IsBestResponseOn`: a feasible action on nontrivial player and
action spaces that is not a constrained best response. -/
theorem exists_nontrivial_not_isBestResponseOn :
    ∃ (n m : ℕ) (S : Fin n → Set (Fin m)) (u : Fin n → (Fin n → Fin m) → ℝ)
      (i : Fin n) (x : Fin n → Fin m) (y : Fin m),
      Nontrivial (Fin n) ∧ Nontrivial (Fin m) ∧ y ∈ S i ∧ ¬ IsBestResponseOn S u i x y :=
  ⟨2, 2, fun _ ↦ Set.univ, prisonersDilemmaPayoff, 0, fun _ ↦ 0, 0, inferInstance, inferInstance,
    trivial, not_isBestResponseOn_prisonersDilemma 0 (fun _ ↦ 0)⟩

/-- Nontrivial positive witness for `IsBestResponse` on a two-player game with two actions per
player. -/
theorem exists_nontrivial_isBestResponse :
    ∃ (n m : ℕ) (u : Fin n → (Fin n → Fin m) → ℝ) (i : Fin n) (x : Fin n → Fin m) (y : Fin m),
      Nontrivial (Fin n) ∧ Nontrivial (Fin m) ∧ IsBestResponse u i x y :=
  ⟨2, 2, prisonersDilemmaPayoff, 0, fun _ ↦ 0, 1, inferInstance, inferInstance,
    isBestResponse_prisonersDilemma 0 (fun _ ↦ 0)⟩

/-- Nontrivial negative witness for `IsBestResponse` on a two-player game with two actions per
player. -/
theorem exists_nontrivial_not_isBestResponse :
    ∃ (n m : ℕ) (u : Fin n → (Fin n → Fin m) → ℝ) (i : Fin n) (x : Fin n → Fin m) (y : Fin m),
      Nontrivial (Fin n) ∧ Nontrivial (Fin m) ∧ ¬ IsBestResponse u i x y :=
  ⟨2, 2, prisonersDilemmaPayoff, 0, fun _ ↦ 0, 0, inferInstance, inferInstance,
    not_isBestResponse_prisonersDilemma 0 (fun _ ↦ 0)⟩

/-- Nontrivial positive witness for `IsEpsNashEquilibriumOn` exhibiting a strictly approximate
equilibrium ($0 < \varepsilon$) that is not an exact pure Nash equilibrium. -/
theorem exists_nontrivial_isEpsNashEquilibriumOn :
    ∃ (n m : ℕ) (S : Fin n → Set (Fin m)) (u : Fin n → (Fin n → Fin m) → ℝ)
      (ε : ℝ) (x : Fin n → Fin m),
      Nontrivial (Fin n) ∧ Nontrivial (Fin m) ∧ 0 < ε ∧
        IsEpsNashEquilibriumOn S u ε x ∧ ¬ IsNashEquilibriumOn S u x :=
  ⟨2, 2, fun _ ↦ Set.univ, matchingPenniesPayoff, 2, fun _ ↦ 0, inferInstance, inferInstance,
    by norm_num, isEpsNashEquilibriumOn_matchingPennies (fun _ ↦ 0),
    fun h ↦ not_exists_isNashEquilibrium_matchingPennies
      ⟨fun _ ↦ 0, isNashEquilibriumOn_univ_iff.mp h⟩⟩

/-- Nontrivial negative witness for `IsEpsNashEquilibriumOn` with strictly positive tolerance
$\varepsilon > 0$ on a feasible profile. -/
theorem exists_nontrivial_not_isEpsNashEquilibriumOn :
    ∃ (n m : ℕ) (S : Fin n → Set (Fin m)) (u : Fin n → (Fin n → Fin m) → ℝ)
      (ε : ℝ) (x : Fin n → Fin m),
      Nontrivial (Fin n) ∧ Nontrivial (Fin m) ∧ 0 < ε ∧ (∀ i, x i ∈ S i) ∧
        ¬ IsEpsNashEquilibriumOn S u ε x :=
  ⟨2, 2, fun _ ↦ Set.univ, matchingPenniesPayoff, 1, fun _ ↦ 0, inferInstance, inferInstance,
    one_pos, fun _ ↦ trivial,
    not_isEpsNashEquilibriumOn_matchingPennies (by norm_num) (fun _ ↦ 0)⟩

/-- Nontrivial positive witness for `IsNashEquilibriumOn` on a two-player game with two actions per
player. -/
theorem exists_nontrivial_isNashEquilibriumOn :
    ∃ (n m : ℕ) (S : Fin n → Set (Fin m)) (u : Fin n → (Fin n → Fin m) → ℝ)
      (x : Fin n → Fin m),
      Nontrivial (Fin n) ∧ Nontrivial (Fin m) ∧ IsNashEquilibriumOn S u x :=
  ⟨2, 2, fun _ ↦ Set.univ, prisonersDilemmaPayoff, fun _ ↦ 1, inferInstance, inferInstance,
    isNashEquilibriumOn_univ_iff.mpr isNashEquilibrium_const_one_prisonersDilemma⟩

/-- Nontrivial negative witness for `IsNashEquilibriumOn`: a feasible profile on nontrivial player
and action spaces that is not a constrained Nash equilibrium. -/
theorem exists_nontrivial_not_isNashEquilibriumOn :
    ∃ (n m : ℕ) (S : Fin n → Set (Fin m)) (u : Fin n → (Fin n → Fin m) → ℝ)
      (x : Fin n → Fin m),
      Nontrivial (Fin n) ∧ Nontrivial (Fin m) ∧ (∀ i, x i ∈ S i) ∧ ¬ IsNashEquilibriumOn S u x :=
  ⟨2, 2, fun _ ↦ Set.univ, prisonersDilemmaPayoff, fun _ ↦ 0, inferInstance, inferInstance,
    fun _ ↦ trivial,
    fun h ↦ not_isNashEquilibrium_const_zero_prisonersDilemma (isNashEquilibriumOn_univ_iff.mp h)⟩

/-- Nontrivial positive witness for `StrictlyDominatesOn` on a two-player game with two actions per
player. -/
theorem exists_nontrivial_strictlyDominatesOn :
    ∃ (n m : ℕ) (S : Fin n → Set (Fin m)) (u : Fin n → (Fin n → Fin m) → ℝ)
      (i : Fin n) (y z : Fin m),
      Nontrivial (Fin n) ∧ Nontrivial (Fin m) ∧ StrictlyDominatesOn S u i y z :=
  ⟨2, 2, fun _ ↦ Set.univ, prisonersDilemmaPayoff, 0, 1, 0, inferInstance, inferInstance,
    strictlyDominatesOn_prisonersDilemma 0⟩

/-- Nontrivial negative witness for `StrictlyDominatesOn`: distinct feasible strategies on
nontrivial player and action spaces where the first does not strictly dominate the second. -/
theorem exists_nontrivial_not_strictlyDominatesOn :
    ∃ (n m : ℕ) (S : Fin n → Set (Fin m)) (u : Fin n → (Fin n → Fin m) → ℝ)
      (i : Fin n) (y z : Fin m),
      Nontrivial (Fin n) ∧ Nontrivial (Fin m) ∧ y ∈ S i ∧ z ∈ S i ∧ y ≠ z ∧
        ¬ StrictlyDominatesOn S u i y z :=
  ⟨2, 2, fun _ ↦ Set.univ, prisonersDilemmaPayoff, 0, 0, 1, inferInstance, inferInstance,
    trivial, trivial, by decide, not_strictlyDominatesOn_zero_one_prisonersDilemma 0⟩

end StrategicGameWitnesses



/-! ### Ported core: Optimization/GameTheory/SupermodularGame.lean -/

/-!
# Supermodular Games, Increasing Differences, and Sublattices

This module develops order-theoretic and differential foundations for supermodular strategic-form
games over preordered and lattice-ordered strategy spaces:

- **Increasing differences**: `HasIncreasingDifferencesOn f S T` for $f : X \to Y \to \beta$ on
  $S \times T$, together with definitional and difference characterizations
  (`hasIncreasingDifferencesOn_def`, `hasIncreasingDifferencesOn_iff`,
  `hasIncreasingDifferencesOn_iff_sub`), algebraic closure properties
  (`HasIncreasingDifferencesOn.swap`, `HasIncreasingDifferencesOn.add`,
  `HasIncreasingDifferencesOn.smul_of_nonneg`, `HasIncreasingDifferencesOn.mono`), and first- and
  second-order calculus criteria on compact real boxes
  (`hasIncreasingDifferencesOn_Icc_of_monotoneOn_deriv`,
  `hasIncreasingDifferencesOn_Icc_of_deriv2_nonneg`).
- **Sublattices and supermodular functions**: `IsSublatticeOn` and `IsSupermodularOn` on
  lattice-ordered spaces, closedness of intervals (`isSublatticeOn_Icc`), algebraic closure rules,
  and automatic supermodularity on linear orders (`isSupermodularOn_of_linearOrder`).
- **Supermodular games and coordinate interpolation**: `IsSupermodularGameOn S u` requiring each
  strategy set $S_i$ to be a sublattice, each unilateral payoff $y \mapsto u_i(y, x_{-i})$ to be
  supermodular on $S_i$, and every distinct player pair $i \ne j$ to satisfy increasing differences
  on $S_i \times S_j$, together with the finite-player profile interpolation inequality
  (`IsSupermodularGameOn.increasingDifferences_profile`).
- **Coordination and anti-coordination witnesses**: a concrete two-player continuous coordination
  game on $[0, 1]^2$ (`bilinearCoordinationPayoff`,
  `isSupermodularGameOn_bilinearCoordinationPayoff`) contrasted with bilinear anti-coordination
  (`bilinearAntiCoordinationPayoff`, `exists_not_hasIncreasingDifferencesOn`,
  `not_isSupermodularGameOn_bilinearAntiCoordinationPayoff`).

## Main declarations

- `GameTheory.HasIncreasingDifferencesOn`, `GameTheory.hasIncreasingDifferencesOn_def`,
  `GameTheory.hasIncreasingDifferencesOn_iff`, `GameTheory.hasIncreasingDifferencesOn_iff_sub`,
  `GameTheory.HasIncreasingDifferencesOn.swap`, `GameTheory.HasIncreasingDifferencesOn.add`,
  `GameTheory.HasIncreasingDifferencesOn.smul_of_nonneg`,
  `GameTheory.hasIncreasingDifferencesOn_Icc_of_monotoneOn_deriv`,
  `GameTheory.hasIncreasingDifferencesOn_Icc_of_deriv2_nonneg`: increasing differences and smooth
  partial-derivative criteria.
- `GameTheory.IsSublatticeOn`, `GameTheory.isSublatticeOn_Icc`, `GameTheory.IsSupermodularOn`,
  `GameTheory.isSupermodularOn_of_linearOrder`: sublattices and supermodular functions.
- `GameTheory.IsSupermodularGameOn`, `GameTheory.isSupermodularGameOn_def`,
  `GameTheory.isSupermodularGameOn_iff`,
  `GameTheory.IsSupermodularGameOn.increasingDifferences_profile`: supermodular games and
  profile-level increasing differences.
- `GameTheory.bilinearCoordinationPayoff`,
  `GameTheory.isSupermodularGameOn_bilinearCoordinationPayoff`,
  `GameTheory.exists_not_hasIncreasingDifferencesOn`: two-player coordination and anti-coordination
  witnesses.
-/




section IncreasingDifferences

variable {X Y β : Type*}

/-- A bivariate function $f : X \to Y \to \beta$ has *increasing differences* on $S \times T$ if
for all $x_1 \le x_2$ in $S$ and $y_1 \le y_2$ in $T$,
$f(x_2, y_1) + f(x_1, y_2) \le f(x_1, y_1) + f(x_2, y_2)$. -/

def HasIncreasingDifferencesOn [Preorder X] [Preorder Y] [Add β] [Preorder β]
    (f : X → Y → β) (S : Set X) (T : Set Y) : Prop :=
  ∀ x₁ ∈ S, ∀ x₂ ∈ S, x₁ ≤ x₂ → ∀ y₁ ∈ T, ∀ y₂ ∈ T, y₁ ≤ y₂ →
    f x₂ y₁ + f x₁ y₂ ≤ f x₁ y₁ + f x₂ y₂

/-- Definitional equality for `HasIncreasingDifferencesOn`. -/
theorem hasIncreasingDifferencesOn_def [Preorder X] [Preorder Y] [Add β] [Preorder β]
    (f : X → Y → β) (S : Set X) (T : Set Y) :
    HasIncreasingDifferencesOn f S T =
      (∀ x₁ ∈ S, ∀ x₂ ∈ S, x₁ ≤ x₂ → ∀ y₁ ∈ T, ∀ y₂ ∈ T, y₁ ≤ y₂ →
        f x₂ y₁ + f x₁ y₂ ≤ f x₁ y₁ + f x₂ y₂) :=
  rfl

/-- Logical characterization of `HasIncreasingDifferencesOn` on $S \times T$. -/
@[grind =]
theorem hasIncreasingDifferencesOn_iff [Preorder X] [Preorder Y] [Add β] [Preorder β]
    {f : X → Y → β} {S : Set X} {T : Set Y} :
    HasIncreasingDifferencesOn f S T ↔
      ∀ x₁ ∈ S, ∀ x₂ ∈ S, x₁ ≤ x₂ → ∀ y₁ ∈ T, ∀ y₂ ∈ T, y₁ ≤ y₂ →
        f x₂ y₁ + f x₁ y₂ ≤ f x₁ y₁ + f x₂ y₂ :=
  Iff.rfl

/-- Difference characterization of `HasIncreasingDifferencesOn` in an ordered commutative group:
$f(x_1, y_2) - f(x_1, y_1) \le f(x_2, y_2) - f(x_2, y_1)$ for $x_1 \le x_2$ in $S$ and
$y_1 \le y_2$ in $T$. -/
theorem hasIncreasingDifferencesOn_iff_sub [Preorder X] [Preorder Y]
    [AddCommGroup β] [Preorder β] [IsOrderedAddMonoid β]
    {f : X → Y → β} {S : Set X} {T : Set Y} :
    HasIncreasingDifferencesOn f S T ↔
      ∀ x₁ ∈ S, ∀ x₂ ∈ S, x₁ ≤ x₂ → ∀ y₁ ∈ T, ∀ y₂ ∈ T, y₁ ≤ y₂ →
        f x₁ y₂ - f x₁ y₁ ≤ f x₂ y₂ - f x₂ y₁ := by
  simp only [hasIncreasingDifferencesOn_iff, sub_le_sub_iff, add_comm]

/-- Symmetry of increasing differences: if $f$ has increasing differences on $S \times T$, then
$(y, x) \mapsto f(x, y)$ has increasing differences on $T \times S$. -/
theorem HasIncreasingDifferencesOn.swap [Preorder X] [Preorder Y]
    [AddCommSemigroup β] [Preorder β] {f : X → Y → β} {S : Set X} {T : Set Y}
    (hf : HasIncreasingDifferencesOn f S T) :
    HasIncreasingDifferencesOn (fun y x ↦ f x y) T S := by
  intro y₁ hy₁ y₂ hy₂ hy x₁ hx₁ x₂ hx₂ hx
  dsimp only
  rw [add_comm (f x₁ y₂) (f x₂ y₁)]
  exact hf x₁ hx₁ x₂ hx₂ hx y₁ hy₁ y₂ hy₂ hy

/-- Pointwise sum of two functions with increasing differences on $S \times T$ again has
increasing differences on $S \times T$. -/
theorem HasIncreasingDifferencesOn.add [Preorder X] [Preorder Y]
    [AddCommMonoid β] [Preorder β] [IsOrderedAddMonoid β]
    {f g : X → Y → β} {S : Set X} {T : Set Y}
    (hf : HasIncreasingDifferencesOn f S T) (hg : HasIncreasingDifferencesOn g S T) :
    HasIncreasingDifferencesOn (fun x y ↦ f x y + g x y) S T := by
  intro x₁ hx₁ x₂ hx₂ hx y₁ hy₁ y₂ hy₂ hy
  dsimp only
  rw [add_add_add_comm (f x₂ y₁) (g x₂ y₁), add_add_add_comm (f x₁ y₁) (g x₁ y₁)]
  exact add_le_add (hf x₁ hx₁ x₂ hx₂ hx y₁ hy₁ y₂ hy₂ hy) (hg x₁ hx₁ x₂ hx₂ hx y₁ hy₁ y₂ hy₂ hy)

/-- Nonnegative scalar multiplication preserves increasing differences on $S \times T$. -/
theorem HasIncreasingDifferencesOn.smul_of_nonneg [Preorder X] [Preorder Y]
    {R : Type*} [Zero R] [Preorder R] [AddCommMonoid β] [Preorder β]
    [DistribSMul R β] [PosSMulMono R β]
    {c : R} (hc : 0 ≤ c) {f : X → Y → β} {S : Set X} {T : Set Y}
    (hf : HasIncreasingDifferencesOn f S T) :
    HasIncreasingDifferencesOn (fun x y ↦ c • f x y) S T := by
  intro x₁ hx₁ x₂ hx₂ hx y₁ hy₁ y₂ hy₂ hy
  dsimp only
  rw [← smul_add, ← smul_add]
  exact smul_le_smul_of_nonneg_left (hf x₁ hx₁ x₂ hx₂ hx y₁ hy₁ y₂ hy₂ hy) hc

/-- Increasing differences is preserved under restriction to smaller subsets. -/
theorem HasIncreasingDifferencesOn.mono [Preorder X] [Preorder Y] [Add β] [Preorder β]
    {f : X → Y → β} {S S' : Set X} {T T' : Set Y}
    (hf : HasIncreasingDifferencesOn f S T) (hS : S' ⊆ S) (hT : T' ⊆ T) :
    HasIncreasingDifferencesOn f S' T' :=
  fun _ hx₁ _ hx₂ hx _ hy₁ _ hy₂ hy ↦ hf _ (hS hx₁) _ (hS hx₂) hx _ (hT hy₁) _ (hT hy₂) hy

/-- First-order partial-derivative criterion for increasing differences on a real rectangle
$[a_1, b_1] \times [a_2, b_2]$: if $x \mapsto f(x, y)$ is continuous on $[a_1, b_1]$ for each
$y \in [a_2, b_2]$, differentiable at every $x \in \mathrm{interior}([a_1, b_1])$, and the partial
derivative $y \mapsto \frac{\partial f}{\partial x}(x, y)$ is monotone nondecreasing on
$[a_2, b_2]$ for each $x \in \mathrm{interior}([a_1, b_1])$, then $f$ has increasing differences on
$[a_1, b_1] \times [a_2, b_2]$. -/
theorem hasIncreasingDifferencesOn_Icc_of_monotoneOn_deriv
    {f : ℝ → ℝ → ℝ} {a₁ b₁ a₂ b₂ : ℝ}
    (hcont : ∀ y ∈ Set.Icc a₂ b₂, ContinuousOn (fun x ↦ f x y) (Set.Icc a₁ b₁))
    (hdiff : ∀ x ∈ interior (Set.Icc a₁ b₁), ∀ y ∈ Set.Icc a₂ b₂,
      DifferentiableAt ℝ (fun t ↦ f t y) x)
    (hmono : ∀ x ∈ interior (Set.Icc a₁ b₁),
      MonotoneOn (fun y ↦ deriv (fun t ↦ f t y) x) (Set.Icc a₂ b₂)) :
    HasIncreasingDifferencesOn f (Set.Icc a₁ b₁) (Set.Icc a₂ b₂) := by
  intro x₁ hx₁ x₂ hx₂ hx y₁ hy₁ y₂ hy₂ hy
  have hg_mono : MonotoneOn (fun x ↦ f x y₂ - f x y₁) (Set.Icc a₁ b₁) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc a₁ b₁)
      ((hcont y₂ hy₂).sub (hcont y₁ hy₁)) ?_ fun x hx_int ↦ ?_
    · exact fun x hx_int ↦
        ((hdiff x hx_int y₂ hy₂).sub (hdiff x hx_int y₁ hy₁)).differentiableWithinAt
    · change 0 ≤ deriv ((fun t ↦ f t y₂) - fun t ↦ f t y₁) x
      rw [deriv_sub (hdiff x hx_int y₂ hy₂) (hdiff x hx_int y₁ hy₁)]
      exact sub_nonneg.mpr (hmono x hx_int hy₁ hy₂ hy)
  have hdiff_le := hg_mono hx₁ hx₂ hx
  linarith

/-- Second-order mixed-partial criterion for increasing differences on a real rectangle
$[a_1, b_1] \times [a_2, b_2]$: if $f$ has continuous sections in $x$ on $[a_1, b_1]$, partial
derivative $\frac{\partial f}{\partial x}(x, \cdot)$ continuous on $[a_2, b_2]$, and nonnegative
mixed second partial derivative $\frac{\partial^2 f}{\partial y \partial x}(x, y) \ge 0$ on the
interior of $[a_1, b_1] \times [a_2, b_2]$, then $f$ has increasing differences on
$[a_1, b_1] \times [a_2, b_2]$. -/
theorem hasIncreasingDifferencesOn_Icc_of_deriv2_nonneg
    {f : ℝ → ℝ → ℝ} {a₁ b₁ a₂ b₂ : ℝ}
    (hcont : ∀ y ∈ Set.Icc a₂ b₂, ContinuousOn (fun x ↦ f x y) (Set.Icc a₁ b₁))
    (hdiff₁ : ∀ x ∈ interior (Set.Icc a₁ b₁), ∀ y ∈ Set.Icc a₂ b₂,
      DifferentiableAt ℝ (fun t ↦ f t y) x)
    (hcont₁ : ∀ x ∈ interior (Set.Icc a₁ b₁),
      ContinuousOn (fun y ↦ deriv (fun t ↦ f t y) x) (Set.Icc a₂ b₂))
    (hdiff₂ : ∀ x ∈ interior (Set.Icc a₁ b₁), ∀ y ∈ interior (Set.Icc a₂ b₂),
      DifferentiableAt ℝ (fun s ↦ deriv (fun t ↦ f t s) x) y)
    (hnonneg : ∀ x ∈ interior (Set.Icc a₁ b₁), ∀ y ∈ interior (Set.Icc a₂ b₂),
      0 ≤ deriv (fun s ↦ deriv (fun t ↦ f t s) x) y) :
    HasIncreasingDifferencesOn f (Set.Icc a₁ b₁) (Set.Icc a₂ b₂) := by
  refine hasIncreasingDifferencesOn_Icc_of_monotoneOn_deriv hcont hdiff₁ fun x hx ↦ ?_
  exact monotoneOn_of_deriv_nonneg (convex_Icc a₂ b₂) (hcont₁ x hx)
    (fun y hy ↦ (hdiff₂ x hx y hy).differentiableWithinAt) (hnonneg x hx)

end IncreasingDifferences

section SublatticeAndSupermodularity

variable {X β : Type*}

/-- A subset $S \subseteq X$ of a lattice is a *sublattice* if it is closed under pairwise joins
$x \sqcup y$ and meets $x \sqcap y$. -/

def IsSublatticeOn [Lattice X] (S : Set X) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, x ⊔ y ∈ S ∧ x ⊓ y ∈ S

/-- Definitional equality for `IsSublatticeOn`. -/
theorem isSublatticeOn_def [Lattice X] (S : Set X) :
    IsSublatticeOn S = (∀ x ∈ S, ∀ y ∈ S, x ⊔ y ∈ S ∧ x ⊓ y ∈ S) :=
  rfl

/-- Logical characterization of `IsSublatticeOn`. -/
@[grind =]
theorem isSublatticeOn_iff [Lattice X] {S : Set X} :
    IsSublatticeOn S ↔ ∀ x ∈ S, ∀ y ∈ S, x ⊔ y ∈ S ∧ x ⊓ y ∈ S :=
  Iff.rfl

/-- Sublattice closure under pairwise joins. -/
theorem IsSublatticeOn.sup_mem [Lattice X] {S : Set X} (hS : IsSublatticeOn S)
    {x y : X} (hx : x ∈ S) (hy : y ∈ S) : x ⊔ y ∈ S :=
  (hS x hx y hy).1

/-- Sublattice closure under pairwise meets. -/
theorem IsSublatticeOn.inf_mem [Lattice X] {S : Set X} (hS : IsSublatticeOn S)
    {x y : X} (hx : x ∈ S) (hy : y ∈ S) : x ⊓ y ∈ S :=
  (hS x hx y hy).2

/-- The full ambient lattice is a sublattice. -/
theorem isSublatticeOn_univ [Lattice X] : IsSublatticeOn (Set.univ : Set X) :=
  fun _ _ _ _ ↦ ⟨trivial, trivial⟩

/-- Every closed order interval $[a, b]$ in a lattice is a sublattice. -/
theorem isSublatticeOn_Icc [Lattice X] (a b : X) : IsSublatticeOn (Set.Icc a b) := by
  intro x hx y hy
  exact ⟨⟨le_sup_of_le_left hx.1, sup_le hx.2 hy.2⟩, ⟨le_inf hx.1 hy.1, inf_le_of_left_le hx.2⟩⟩

/-- A function $f : X \to \beta$ on a lattice is *supermodular* on $S \subseteq X$ if
$f(x) + f(y) \le f(x \sqcup y) + f(x \sqcap y)$ for all $x, y \in S$. -/

def IsSupermodularOn [Lattice X] [Add β] [Preorder β] (f : X → β) (S : Set X) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, f x + f y ≤ f (x ⊔ y) + f (x ⊓ y)

/-- Definitional equality for `IsSupermodularOn`. -/
theorem isSupermodularOn_def [Lattice X] [Add β] [Preorder β] (f : X → β) (S : Set X) :
    IsSupermodularOn f S = (∀ x ∈ S, ∀ y ∈ S, f x + f y ≤ f (x ⊔ y) + f (x ⊓ y)) :=
  rfl

/-- Logical characterization of `IsSupermodularOn`. -/
@[grind =]
theorem isSupermodularOn_iff [Lattice X] [Add β] [Preorder β] {f : X → β} {S : Set X} :
    IsSupermodularOn f S ↔ ∀ x ∈ S, ∀ y ∈ S, f x + f y ≤ f (x ⊔ y) + f (x ⊓ y) :=
  Iff.rfl

/-- Pointwise sum of two supermodular functions on $S$ is supermodular on $S$. -/
theorem IsSupermodularOn.add [Lattice X]
    [AddCommMonoid β] [Preorder β] [IsOrderedAddMonoid β]
    {f g : X → β} {S : Set X} (hf : IsSupermodularOn f S) (hg : IsSupermodularOn g S) :
    IsSupermodularOn (fun x ↦ f x + g x) S := by
  intro x hx y hy
  dsimp only
  rw [add_add_add_comm (f x) (g x), add_add_add_comm (f (x ⊔ y)) (g (x ⊔ y))]
  exact add_le_add (hf x hx y hy) (hg x hx y hy)

/-- Nonnegative scalar multiplication preserves supermodularity on $S$. -/
theorem IsSupermodularOn.smul_of_nonneg [Lattice X]
    {R : Type*} [Zero R] [Preorder R] [AddCommMonoid β] [Preorder β]
    [DistribSMul R β] [PosSMulMono R β]
    {c : R} (hc : 0 ≤ c) {f : X → β} {S : Set X} (hf : IsSupermodularOn f S) :
    IsSupermodularOn (fun x ↦ c • f x) S := by
  intro x hx y hy
  dsimp only
  rw [← smul_add, ← smul_add]
  exact smul_le_smul_of_nonneg_left (hf x hx y hy) hc

/-- Every function on a linear order is automatically supermodular on any subset $S$, since
$\{x \sqcup y, x \sqcap y\} = \{x, y\}$. -/
theorem isSupermodularOn_of_linearOrder [LinearOrder X] [AddCommMonoid β] [Preorder β]
    (f : X → β) (S : Set X) : IsSupermodularOn f S := by
  intro x _ y _
  rcases le_total x y with hxy | hyx
  · rw [sup_eq_right.mpr hxy, inf_eq_left.mpr hxy, add_comm (f y)]
  · rw [sup_eq_left.mpr hyx, inf_eq_right.mpr hyx]

end SublatticeAndSupermodularity

section SupermodularGames

variable {ι : Type*} {X : ι → Type*} {β : Type*}

/-- A strategic-form game $(S, u)$ is a *supermodular game* on $S$ if each feasible strategy set
$S_i$ is a sublattice of $X_i$, each player's payoff is supermodular in her own strategy on $S_i$
for every feasible opponent profile $x \in \prod_k S_k$, and every pair of distinct players
$i \ne j$ exhibits increasing differences on $S_i \times S_j$. -/

def IsSupermodularGameOn [DecidableEq ι] [∀ i, Lattice (X i)] [Add β] [Preorder β]
    (S : ∀ i, Set (X i)) (u : ι → (∀ j, X j) → β) : Prop :=
  (∀ i, IsSublatticeOn (S i)) ∧
    (∀ i, ∀ x ∈ Set.pi Set.univ S, IsSupermodularOn (fun y ↦ u i (Function.update x i y)) (S i)) ∧
    (∀ i j, i ≠ j → ∀ x ∈ Set.pi Set.univ S,
      HasIncreasingDifferencesOn
        (fun yᵢ yⱼ ↦ u i (Function.update (Function.update x j yⱼ) i yᵢ)) (S i) (S j))

/-- Definitional equality for `IsSupermodularGameOn`. -/
theorem isSupermodularGameOn_def [DecidableEq ι] [∀ i, Lattice (X i)] [Add β] [Preorder β]
    (S : ∀ i, Set (X i)) (u : ι → (∀ j, X j) → β) :
    IsSupermodularGameOn S u =
      ((∀ i, IsSublatticeOn (S i)) ∧
        (∀ i, ∀ x ∈ Set.pi Set.univ S,
          IsSupermodularOn (fun y ↦ u i (Function.update x i y)) (S i)) ∧
        (∀ i j, i ≠ j → ∀ x ∈ Set.pi Set.univ S,
          HasIncreasingDifferencesOn
            (fun yᵢ yⱼ ↦ u i (Function.update (Function.update x j yⱼ) i yᵢ)) (S i) (S j))) :=
  rfl

/-- Logical characterization of `IsSupermodularGameOn`. -/
@[grind =]
theorem isSupermodularGameOn_iff [DecidableEq ι] [∀ i, Lattice (X i)] [Add β] [Preorder β]
    {S : ∀ i, Set (X i)} {u : ι → (∀ j, X j) → β} :
    IsSupermodularGameOn S u ↔
      (∀ i, IsSublatticeOn (S i)) ∧
        (∀ i, ∀ x ∈ Set.pi Set.univ S,
          IsSupermodularOn (fun y ↦ u i (Function.update x i y)) (S i)) ∧
        (∀ i j, i ≠ j → ∀ x ∈ Set.pi Set.univ S,
          HasIncreasingDifferencesOn
            (fun yᵢ yⱼ ↦ u i (Function.update (Function.update x j yⱼ) i yᵢ)) (S i) (S j)) :=
  Iff.rfl

/-- Each player's feasible strategy set $S_i$ in a supermodular game is a sublattice. -/
theorem IsSupermodularGameOn.sublattice [DecidableEq ι] [∀ i, Lattice (X i)] [Add β] [Preorder β]
    {S : ∀ i, Set (X i)} {u : ι → (∀ j, X j) → β}
    (hgame : IsSupermodularGameOn S u) (i : ι) : IsSublatticeOn (S i) :=
  hgame.1 i

/-- Each player's unilateral payoff section on $S_i$ in a supermodular game is supermodular. -/
theorem IsSupermodularGameOn.supermodular [DecidableEq ι] [∀ i, Lattice (X i)] [Add β] [Preorder β]
    {S : ∀ i, Set (X i)} {u : ι → (∀ j, X j) → β}
    (hgame : IsSupermodularGameOn S u) {i : ι} {x : ∀ j, X j} (hx : x ∈ Set.pi Set.univ S) :
    IsSupermodularOn (fun y ↦ u i (Function.update x i y)) (S i) :=
  hgame.2.1 i x hx

/-- Distinct players $i \ne j$ in a supermodular game have increasing differences on
$S_i \times S_j$. -/
theorem IsSupermodularGameOn.increasingDifferences [DecidableEq ι] [∀ i, Lattice (X i)]
    [Add β] [Preorder β] {S : ∀ i, Set (X i)} {u : ι → (∀ j, X j) → β}
    (hgame : IsSupermodularGameOn S u) {i j : ι} (hij : i ≠ j) {x : ∀ k, X k}
    (hx : x ∈ Set.pi Set.univ S) :
    HasIncreasingDifferencesOn
      (fun yᵢ yⱼ ↦ u i (Function.update (Function.update x j yⱼ) i yᵢ)) (S i) (S j) :=
  hgame.2.2 i j hij x hx

/-- Swapped-argument increasing differences on $S_j \times S_i$ for distinct players $i \ne j$ in
a supermodular game over a commutative semigroup. -/
theorem IsSupermodularGameOn.increasingDifferences_comm [DecidableEq ι] [∀ i, Lattice (X i)]
    [AddCommSemigroup β] [Preorder β] {S : ∀ i, Set (X i)} {u : ι → (∀ j, X j) → β}
    (hgame : IsSupermodularGameOn S u) {i j : ι} (hij : i ≠ j) {x : ∀ k, X k}
    (hx : x ∈ Set.pi Set.univ S) :
    HasIncreasingDifferencesOn
      (fun yⱼ yᵢ ↦ u i (Function.update (Function.update x j yⱼ) i yᵢ)) (S j) (S i) :=
  (hgame.increasingDifferences hij hx).swap

/-- Coordinate-interpolation lemma for finite-player supermodular games: for feasible profiles
$x \le x'$ in $\prod_j S_j$ and feasible actions $y_1 \le y_2$ in $S_i$, player $i$'s payoff
satisfies $u_i(y_1, x'_{-i}) + u_i(y_2, x_{-i}) \le u_i(y_1, x_{-i}) + u_i(y_2, x'_{-i})$. -/
theorem IsSupermodularGameOn.increasingDifferences_profile [Finite ι] [DecidableEq ι]
    [∀ i, Lattice (X i)] [AddCommGroup β] [PartialOrder β] [IsOrderedAddMonoid β]
    {S : ∀ i, Set (X i)} {u : ι → (∀ j, X j) → β}
    (hgame : IsSupermodularGameOn S u)
    {x x' : ∀ j, X j} (hx : x ∈ Set.pi Set.univ S) (hx' : x' ∈ Set.pi Set.univ S)
    (hxx' : x ≤ x') {i : ι} {y₁ y₂ : X i} (hy₁ : y₁ ∈ S i) (hy₂ : y₂ ∈ S i)
    (hyy : y₁ ≤ y₂) :
    u i (Function.update x' i y₁) + u i (Function.update x i y₂) ≤
      u i (Function.update x i y₁) + u i (Function.update x' i y₂) := by
  let _ : Fintype ι := Fintype.ofFinite ι
  let patch : Finset ι → ∀ k, X k := fun s k ↦ if k ∈ s then x' k else x k
  have hpatch_mem : ∀ s : Finset ι, patch s ∈ Set.pi Set.univ S := by
    intro s k _
    by_cases hk : k ∈ s
    · simp only [patch, hk, ↓reduceIte]
      exact hx' k trivial
    · simp only [patch, hk, ↓reduceIte]
      exact hx k trivial
  have hind : ∀ s : Finset ι, i ∉ s →
      u i (Function.update (patch s) i y₁) + u i (Function.update x i y₂) ≤
        u i (Function.update x i y₁) + u i (Function.update (patch s) i y₂) := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      intro _
      have h0 : patch ∅ = x := by
        ext k
        simp only [patch, Finset.notMem_empty, ↓reduceIte]
      rw [h0]
    | insert j s hj ih =>
      intro hij_ins
      have hij : i ≠ j := fun h ↦ hij_ins (h ▸ Finset.mem_insert_self i s)
      have his : i ∉ s := fun h ↦ hij_ins (Finset.mem_insert_of_mem h)
      have hIH := ih his
      let w : ∀ k, X k := patch s
      have hw_mem : w ∈ Set.pi Set.univ S := hpatch_mem s
      have hstep_eq : patch (insert j s) = Function.update w j (x' j) := by
        ext k
        by_cases hkj : k = j
        · subst hkj
          simp only [patch, Finset.mem_insert_self, ↓reduceIte, Function.update_self]
        · simp only [patch, Finset.mem_insert, hkj, false_or, Function.update_of_ne hkj, w]
      have hw_eq : w = Function.update w j (x j) := by
        ext k
        by_cases hkj : k = j
        · subst hkj
          simp only [w, patch, hj, ↓reduceIte, Function.update_self]
        · simp only [Function.update_of_ne hkj, w]
      have hid := hgame.increasingDifferences hij hw_mem y₁ hy₁ y₂ hy₂ hyy
        (x j) (hx j trivial) (x' j) (hx' j trivial) (hxx' j)
      dsimp only at hid
      rw [← hstep_eq, ← hw_eq] at hid
      have hid_sub :
          u i (Function.update (patch (insert j s)) i y₁) - u i (Function.update w i y₁) ≤
            u i (Function.update (patch (insert j s)) i y₂) - u i (Function.update w i y₂) :=
        sub_le_sub_iff.mpr (by rw [add_comm (u i (Function.update (patch (insert j s)) i y₁)),
          add_comm (u i (Function.update (patch (insert j s)) i y₂))]; exact hid)
      have hIH_sub :
          u i (Function.update w i y₁) - u i (Function.update x i y₁) ≤
            u i (Function.update w i y₂) - u i (Function.update x i y₂) :=
        sub_le_sub_iff.mpr <| by
          rw [add_comm (u i (Function.update w i y₂)) (u i (Function.update x i y₁))]
          exact hIH
      have hsum_sub := add_le_add hid_sub hIH_sub
      rw [sub_add_sub_cancel, sub_add_sub_cancel, sub_le_sub_iff,
        add_comm (u i (Function.update (patch (insert j s)) i y₂))
          (u i (Function.update x i y₁))] at hsum_sub
      exact hsum_sub
  have hfinal := hind (Finset.univ.erase i) (Finset.notMem_erase i Finset.univ)
  have hupd_eq : ∀ y : X i,
      Function.update (patch (Finset.univ.erase i)) i y = Function.update x' i y := by
    intro y
    ext k
    by_cases hki : k = i
    · subst hki
      simp only [Function.update_self]
    · simp only [Function.update_of_ne hki, patch, Finset.mem_erase, Finset.mem_univ, and_true]
      split_ifs with hne
      · rfl
      · exact absurd hki hne
  simpa only [hupd_eq] using hfinal

/-- Bundled increasing-differences form of `IsSupermodularGameOn.increasingDifferences_profile`:
for each player $i$, $(x, y) \mapsto u_i(y, x_{-i})$ has increasing differences on
$(\prod_j S_j) \times S_i$. -/
theorem IsSupermodularGameOn.hasIncreasingDifferencesOn_update [Finite ι] [DecidableEq ι]
    [∀ i, Lattice (X i)] [AddCommGroup β] [PartialOrder β] [IsOrderedAddMonoid β]
    {S : ∀ i, Set (X i)} {u : ι → (∀ j, X j) → β}
    (hgame : IsSupermodularGameOn S u) (i : ι) :
    HasIncreasingDifferencesOn (fun x y ↦ u i (Function.update x i y))
      (Set.pi Set.univ S) (S i) :=
  fun _ hx _ hx' hxx' _ hy₁ _ hy₂ hyy ↦
    hgame.increasingDifferences_profile hx hx' hxx' hy₁ hy₂ hyy

end SupermodularGames

section SupermodularGameWitnesses

/-- Two-player continuous coordination game payoff on $[0, 1]^2$: player $i \in \mathrm{Fin}\, 2$
receives $u_i(x) = x_i x_{1 - i}$. -/

def bilinearCoordinationPayoff (i : Fin 2) (x : Fin 2 → ℝ) : ℝ :=
  x i * x (1 - i)

/-- Definitional equality for `bilinearCoordinationPayoff`. -/
theorem bilinearCoordinationPayoff_def (i : Fin 2) (x : Fin 2 → ℝ) :
    bilinearCoordinationPayoff i x = x i * x (1 - i) :=
  rfl

/-- Pointwise evaluation of `bilinearCoordinationPayoff`. -/
@[simp, grind =]
theorem bilinearCoordinationPayoff_apply (i : Fin 2) (x : Fin 2 → ℝ) :
    bilinearCoordinationPayoff i x = x i * x (1 - i) :=
  rfl

/-- Real multiplication $(x, y) \mapsto x y$ has increasing differences on any pair of subsets
$S, T \subseteq \mathbb{R}$. -/
theorem hasIncreasingDifferencesOn_mul (S T : Set ℝ) :
    HasIncreasingDifferencesOn (fun x y : ℝ ↦ x * y) S T := by
  intro x₁ _ x₂ _ hx y₁ _ y₂ _ hy
  nlinarith

/-- The two-player continuous coordination game `bilinearCoordinationPayoff` on $[0, 1]^2$ is a
supermodular game. -/
theorem isSupermodularGameOn_bilinearCoordinationPayoff :
    IsSupermodularGameOn (fun _ : Fin 2 ↦ Set.Icc (0 : ℝ) 1) bilinearCoordinationPayoff := by
  refine ⟨fun _ ↦ isSublatticeOn_Icc 0 1,
    fun i _ _ ↦ isSupermodularOn_of_linearOrder _ _, ?_⟩
  rw [Fin.forall_fin_two]
  refine ⟨?_, ?_⟩ <;> rw [Fin.forall_fin_two] <;> refine ⟨?_, ?_⟩
  · intro hij
    exact absurd rfl hij
  · intro _ x _ y₁ _ y₂ _ hy z₁ _ z₂ _ hz
    have h10 : (1 - 0 : Fin 2) = 1 := rfl
    simp only [bilinearCoordinationPayoff_apply, h10, Function.update_self,
      Function.update_of_ne (by decide : (1 : Fin 2) ≠ 0)]
    nlinarith
  · intro _ x _ y₁ _ y₂ _ hy z₁ _ z₂ _ hz
    have h11 : (1 - 1 : Fin 2) = 0 := rfl
    simp only [bilinearCoordinationPayoff_apply, h11, Function.update_self,
      Function.update_of_ne (by decide : (0 : Fin 2) ≠ 1)]
    nlinarith
  · intro hij
    exact absurd rfl hij

/-- Two-player continuous bilinear anti-coordination payoff on $[0, 1]^2$: player
$i \in \mathrm{Fin}\, 2$ receives $u_i(x) = -x_i x_{1 - i}$. -/

def bilinearAntiCoordinationPayoff (i : Fin 2) (x : Fin 2 → ℝ) : ℝ :=
  -(x i * x (1 - i))

/-- Definitional equality for `bilinearAntiCoordinationPayoff`. -/
theorem bilinearAntiCoordinationPayoff_def (i : Fin 2) (x : Fin 2 → ℝ) :
    bilinearAntiCoordinationPayoff i x = -(x i * x (1 - i)) :=
  rfl

/-- Pointwise evaluation of `bilinearAntiCoordinationPayoff`. -/
@[simp, grind =]
theorem bilinearAntiCoordinationPayoff_apply (i : Fin 2) (x : Fin 2 → ℝ) :
    bilinearAntiCoordinationPayoff i x = -(x i * x (1 - i)) :=
  rfl

/-- Bilinear anti-coordination $(x, y) \mapsto -x y$ fails increasing differences on
$[0, 1] \times [0, 1]$. -/
theorem not_hasIncreasingDifferencesOn_neg_mul_Icc :
    ¬ HasIncreasingDifferencesOn (fun x y : ℝ ↦ -(x * y))
      (Set.Icc (0 : ℝ) 1) (Set.Icc (0 : ℝ) 1) := by
  intro hid
  have h := hid 0 ⟨le_rfl, zero_le_one⟩ 1 ⟨zero_le_one, le_rfl⟩ zero_le_one
    0 ⟨le_rfl, zero_le_one⟩ 1 ⟨zero_le_one, le_rfl⟩ zero_le_one
  linarith

/-- The two-player continuous anti-coordination game `bilinearAntiCoordinationPayoff` on $[0, 1]^2$
is not a supermodular game. -/
theorem not_isSupermodularGameOn_bilinearAntiCoordinationPayoff :
    ¬ IsSupermodularGameOn (fun _ : Fin 2 ↦ Set.Icc (0 : ℝ) 1) bilinearAntiCoordinationPayoff := by
  intro hgame
  have hid := hgame.increasingDifferences (by decide : (0 : Fin 2) ≠ 1)
    (fun _ _ ↦ ⟨le_rfl, zero_le_one⟩)
  have h := hid 0 ⟨le_rfl, zero_le_one⟩ 1 ⟨zero_le_one, le_rfl⟩ zero_le_one
    0 ⟨le_rfl, zero_le_one⟩ 1 ⟨zero_le_one, le_rfl⟩ zero_le_one
  have h10 : (1 - 0 : Fin 2) = 1 := rfl
  simp only [bilinearAntiCoordinationPayoff_apply, h10, Function.update_self,
    Function.update_of_ne (by decide : (1 : Fin 2) ≠ 0)] at h
  linarith

/-- Negative separation witness for `HasIncreasingDifferencesOn`: bilinear anti-coordination
$(x, y) \mapsto -x y$ fails increasing differences on nonempty compact intervals $[0, 1]$. -/
theorem exists_not_hasIncreasingDifferencesOn :
    ∃ (f : ℝ → ℝ → ℝ) (S T : Set ℝ),
      S.Nonempty ∧ T.Nonempty ∧ ¬ HasIncreasingDifferencesOn f S T :=
  ⟨fun x y ↦ -(x * y), Set.Icc 0 1, Set.Icc 0 1,
    ⟨0, le_rfl, zero_le_one⟩, ⟨0, le_rfl, zero_le_one⟩,
    not_hasIncreasingDifferencesOn_neg_mul_Icc⟩

end SupermodularGameWitnesses



/-! ### Ported core: Optimization/GameTheory/Topkis.lean -/

/-!
# Topkis's Monotonicity Theorem, Extremal Nash Equilibria, and Best-Response Convergence

This module develops the core equilibrium and algorithmic theory of supermodular strategic-form
games under standard Lean axioms:

- **Topkis's monotonicity theorem**: lattice comparative statics for constrained best responses
  (`IsBestResponseOn.inf_mem_and_sup_mem`), sublattice closure of individual best-response sets
  (`IsBestResponseOn.inf_mem_of_same`, `IsBestResponseOn.sup_mem_of_same`), and monotonicity of
  single-valued best-response selections (`IsSupermodularGameOn.le_of_isBestResponseOn_of_unique`,
  `IsSupermodularGameOn.bestResponse_mono_of_unique`).
- **Topkis–Tarski existence and extremal Nash equilibria**: existence, closedness, and extremal
  selections of best responses on compact real boxes (`leastBestResponse`, `greatestBestResponse`,
  `isLeast_leastBestResponse_Icc`, `isGreatest_greatestBestResponse_Icc`,
  `monotoneOn_leastBestResponse_Icc`, `monotoneOn_greatestBestResponse_Icc`), and application of
  Knaster–Tarski's fixed-point theorem (`OrderHom.lfp`, `OrderHom.gfp`) on $\prod_i [a_i, b_i]$ to
  construct the least and greatest pure Nash equilibria $x_* \le x^*$ bounding all pure Nash
  equilibria (`IsSupermodularGameOn.exists_least_greatest_isNashEquilibriumOn_Icc`,
  `IsSupermodularGameOn.exists_isNashEquilibriumOn_Icc`).
- **Monotone convergence of best-response dynamics**: closed-graph continuity of constrained best
  responses (`isBestResponseOn_of_tendsto`) and monotone convergence from the bottom corner $a$ and
  top corner $b$ to pure Nash equilibria for both simultaneous best-response iteration
  (`simultaneousBRSeq`, `IsSupermodularGameOn.tendsto_simultaneousBR_of_unique`,
  `IsSupermodularGameOn.tendsto_simultaneousBR_top_of_unique`) and two-player alternating
  Gauss–Seidel best-response iteration (`alternatingBRStep`, `alternatingBRSeq`,
  `IsSupermodularGameOn.tendsto_alternatingBR_of_unique`,
  `IsSupermodularGameOn.tendsto_alternatingBR_top_of_unique`).
- **Damped coordination witness**: a concrete two-player game on $[0, 1]^2$ with unique best
  responses (`dampedCoordinationPayoff`, `dampedCoordinationBR`) instantiating extremal Nash
  equilibria and monotone best-response convergence.

## Main definitions

- `GameTheory.leastBestResponse`, `GameTheory.greatestBestResponse`: extremal constrained
  best-response selections on real strategy sets.
- `GameTheory.simultaneousBRSeq`, `GameTheory.alternatingBRStep`, `GameTheory.alternatingBRSeq`:
  simultaneous and two-player alternating Gauss–Seidel best-response dynamics.
- `GameTheory.dampedCoordinationPayoff`, `GameTheory.dampedCoordinationBR`: concrete two-player
  damped quadratic coordination game and its unique best-response operator.

## Main results

- `GameTheory.IsBestResponseOn.inf_mem_and_sup_mem`,
  `GameTheory.IsBestResponseOn.inf_mem_of_same`, `GameTheory.IsBestResponseOn.sup_mem_of_same`,
  `GameTheory.IsSupermodularGameOn.le_of_isBestResponseOn_of_unique`,
  `GameTheory.IsSupermodularGameOn.bestResponse_mono_of_unique`: Topkis's monotonicity theorem and
  sublattice structure of best responses.
- `GameTheory.isLeast_leastBestResponse_Icc`, `GameTheory.isGreatest_greatestBestResponse_Icc`,
  `GameTheory.monotoneOn_leastBestResponse_Icc`, `GameTheory.monotoneOn_greatestBestResponse_Icc`:
  extremal best-response selections and monotonicity on compact real boxes.
- `GameTheory.IsSupermodularGameOn.exists_least_greatest_isNashEquilibriumOn_Icc`,
  `GameTheory.IsSupermodularGameOn.exists_isNashEquilibriumOn_Icc`: Topkis–Tarski existence of
  least and greatest pure Nash equilibria.
- `GameTheory.isBestResponseOn_of_tendsto`,
  `GameTheory.IsSupermodularGameOn.tendsto_simultaneousBR_of_unique`,
  `GameTheory.IsSupermodularGameOn.tendsto_simultaneousBR_top_of_unique`,
  `GameTheory.IsSupermodularGameOn.tendsto_alternatingBR_of_unique`,
  `GameTheory.IsSupermodularGameOn.tendsto_alternatingBR_top_of_unique`: closed-graph continuity
  and monotone convergence of simultaneous and alternating best-response dynamics.
- `GameTheory.isSupermodularGameOn_dampedCoordinationPayoff`,
  `GameTheory.isBestResponseOn_dampedCoordinationBR`,
  `GameTheory.eq_dampedCoordinationBR_of_isBestResponseOn`,
  `GameTheory.tendsto_simultaneousBR_dampedCoordinationPayoff`: supermodularity, unique best
  responses, and convergence for the damped coordination game.

## References

* D. M. Topkis, *Equilibrium points in a nonzero-sum $n$-person submodular game*,
  *SIAM J. Control Optim.* **17** (1979), no. 6, 773--787, `doi:10.1137/0317054`.
* D. M. Topkis, *Supermodularity and Complementarity*, Princeton University Press,
  Princeton, NJ, 1998, ISBN 978-0-691-03244-3.
* A. Tarski, *A lattice-theoretical fixpoint theorem and its applications*,
  *Pacific J. Math.* **5** (1955), no. 2, 285--309.
* X. Vives, *Nash equilibrium with strategic complementarities*,
  *J. Math. Econom.* **19** (1990), no. 3, 305--321, `doi:10.1016/0304-4068(90)90005-T`.
* P. Milgrom and J. Roberts, *Rationalizability, learning, and equilibrium in games with
  strategic complementarities*, *Econometrica* **58** (1990), no. 6, 1255--1277,
  `doi:10.2307/2938316`.

## Tags

game theory, supermodular game, Topkis's theorem, Nash equilibrium, best-response dynamics
-/



open scoped Topology


section TopkisMonotonicity

variable {ι : Type*} {X : ι → Type*} {β : Type*}

/-- **Topkis's Monotonicity Theorem** (lattice comparative statics for best responses): in a
finite-player supermodular game on $S$, if $x \le x'$ in $\prod_j S_j$, $y$ is a constrained best
response for player $i$ against $x$, and $y'$ is a constrained best response for player $i$ against
$x'$, then $y \sqcap y'$ is a constrained best response against $x$ and $y \sqcup y'$ is a
constrained best response against $x'$. -/
theorem IsBestResponseOn.inf_mem_and_sup_mem [Finite ι] [DecidableEq ι]
    [∀ j, Lattice (X j)] [AddCommGroup β] [PartialOrder β] [IsOrderedAddMonoid β]
    {S : ∀ j, Set (X j)} {u : ι → (∀ j, X j) → β} {i : ι} {x x' : ∀ j, X j} {y y' : X i}
    (hy : IsBestResponseOn S u i x y) (hgame : IsSupermodularGameOn S u)
    (hx : x ∈ Set.pi Set.univ S) (hx' : x' ∈ Set.pi Set.univ S) (hxx' : x ≤ x')
    (hy' : IsBestResponseOn S u i x' y') :
    IsBestResponseOn S u i x (y ⊓ y') ∧ IsBestResponseOn S u i x' (y ⊔ y') := by
  -- Step 1: Sublattice closure of `S i` keeps both `y ⊓ y'` and `y ⊔ y'` feasible.
  have hinf_mem : y ⊓ y' ∈ S i := (hgame.sublattice i).inf_mem hy.mem hy'.mem
  have hsup_mem : y ⊔ y' ∈ S i := (hgame.sublattice i).sup_mem hy.mem hy'.mem
  -- Step 2: Increasing differences + optimality of `y'` gives `u i (x, y) ≤ u i (x, y ⊓ y')`.
  have hsub_sup : u i (Function.update x i (y ⊔ y')) - u i (Function.update x i y') ≤
      u i (Function.update x' i (y ⊔ y')) - u i (Function.update x' i y') := by
    rw [sub_le_sub_iff, add_comm (u i (Function.update x i (y ⊔ y'))),
      add_comm (u i (Function.update x' i (y ⊔ y')))]
    exact hgame.increasingDifferences_profile hx hx' hxx' hy'.mem hsup_mem le_sup_right
  have hu_sup : u i (Function.update x i (y ⊔ y')) ≤ u i (Function.update x i y') :=
    sub_nonpos.mp (hsub_sup.trans (sub_nonpos.mpr (hy'.le hsup_mem)))
  have hy_le_inf : u i (Function.update x i y) ≤ u i (Function.update x i (y ⊓ y')) := by
    have hsm := (hgame.supermodular hx y hy.mem y' hy'.mem).trans
      (add_le_add_left hu_sup (u i (Function.update x i (y ⊓ y'))))
    rw [add_comm (u i (Function.update x i y')) (u i (Function.update x i (y ⊓ y')))] at hsm
    exact le_of_add_le_add_right hsm
  -- Step 3: Symmetrically, optimality of `y` gives `u i (x', y') ≤ u i (x', y ⊔ y')`.
  have hu_inf : u i (Function.update x' i (y ⊓ y')) ≤ u i (Function.update x' i y) :=
    sub_nonpos.mp ((sub_le_sub_iff.mpr
      (hgame.increasingDifferences_profile hx hx' hxx' hinf_mem hy.mem inf_le_left)).trans
      (sub_nonpos.mpr (hy.le hinf_mem)))
  have hy'_le_sup : u i (Function.update x' i y') ≤ u i (Function.update x' i (y ⊔ y')) := by
    have hsm := (hgame.supermodular hx' y hy.mem y' hy'.mem).trans
      (add_le_add_right hu_inf (u i (Function.update x' i (y ⊔ y'))))
    rw [add_comm (u i (Function.update x' i y)) (u i (Function.update x' i y'))] at hsm
    exact le_of_add_le_add_right hsm
  exact ⟨⟨hinf_mem, fun z hz ↦ (hy.le hz).trans hy_le_inf⟩,
    ⟨hsup_mem, fun z hz ↦ (hy'.le hz).trans hy'_le_sup⟩⟩

/-- At any fixed profile $x \in \prod_j S_j$ in a finite-player supermodular game, player $i$'s
constrained best-response set is closed under pairwise meets. -/
theorem IsBestResponseOn.inf_mem_of_same [Finite ι] [DecidableEq ι]
    [∀ j, Lattice (X j)] [AddCommGroup β] [PartialOrder β] [IsOrderedAddMonoid β]
    {S : ∀ j, Set (X j)} {u : ι → (∀ j, X j) → β} {i : ι} {x : ∀ j, X j} {y y' : X i}
    (hy : IsBestResponseOn S u i x y) (hgame : IsSupermodularGameOn S u)
    (hx : x ∈ Set.pi Set.univ S) (hy' : IsBestResponseOn S u i x y') :
    IsBestResponseOn S u i x (y ⊓ y') :=
  (hy.inf_mem_and_sup_mem hgame hx hx le_rfl hy').1

/-- At any fixed profile $x \in \prod_j S_j$ in a finite-player supermodular game, player $i$'s
constrained best-response set is closed under pairwise joins. -/
theorem IsBestResponseOn.sup_mem_of_same [Finite ι] [DecidableEq ι]
    [∀ j, Lattice (X j)] [AddCommGroup β] [PartialOrder β] [IsOrderedAddMonoid β]
    {S : ∀ j, Set (X j)} {u : ι → (∀ j, X j) → β} {i : ι} {x : ∀ j, X j} {y y' : X i}
    (hy : IsBestResponseOn S u i x y) (hgame : IsSupermodularGameOn S u)
    (hx : x ∈ Set.pi Set.univ S) (hy' : IsBestResponseOn S u i x y') :
    IsBestResponseOn S u i x (y ⊔ y') :=
  (hy.inf_mem_and_sup_mem hgame hx hx le_rfl hy').2

/-- Pairwise monotonicity of best responses when either $x$ or $x'$ has a unique best response. -/
theorem IsSupermodularGameOn.le_of_isBestResponseOn_of_unique [Finite ι] [DecidableEq ι]
    [∀ j, Lattice (X j)] [AddCommGroup β] [PartialOrder β] [IsOrderedAddMonoid β]
    {S : ∀ j, Set (X j)} {u : ι → (∀ j, X j) → β}
    (hgame : IsSupermodularGameOn S u) {i : ι} {x x' : ∀ j, X j} {y y' : X i}
    (hx : x ∈ Set.pi Set.univ S) (hx' : x' ∈ Set.pi Set.univ S) (hxx' : x ≤ x')
    (hy : IsBestResponseOn S u i x y) (hy' : IsBestResponseOn S u i x' y')
    (huniq : (∀ z, IsBestResponseOn S u i x z → z = y) ∨
      (∀ z, IsBestResponseOn S u i x' z → z = y')) :
    y ≤ y' := by
  obtain ⟨hinf, hsup⟩ := hy.inf_mem_and_sup_mem hgame hx hx' hxx' hy'
  rcases huniq with hux | hux'
  · exact inf_eq_left.mp (hux (y ⊓ y') hinf)
  · exact sup_eq_right.mp (hux' (y ⊔ y') hsup)

/-- **Topkis's Monotonicity Theorem (Single-Valued Form)**: when every profile
$x \in \prod_j S_j$ admits a unique constrained best response `br x` for player $i$ in a
finite-player supermodular game, `br` is monotone nondecreasing on $\prod_j S_j$. -/
theorem IsSupermodularGameOn.bestResponse_mono_of_unique [Finite ι] [DecidableEq ι]
    [∀ j, Lattice (X j)] [AddCommGroup β] [PartialOrder β] [IsOrderedAddMonoid β]
    {S : ∀ j, Set (X j)} {u : ι → (∀ j, X j) → β}
    (hgame : IsSupermodularGameOn S u) (i : ι) (br : (∀ j, X j) → X i)
    (hbr : ∀ x ∈ Set.pi Set.univ S, IsBestResponseOn S u i x (br x))
    (huniq : ∀ x ∈ Set.pi Set.univ S, ∀ z, IsBestResponseOn S u i x z → z = br x) :
    MonotoneOn br (Set.pi Set.univ S) :=
  fun x hx x' hx' hxx' ↦
    hgame.le_of_isBestResponseOn_of_unique hx hx' hxx' (hbr x hx) (hbr x' hx')
      (Or.inl (huniq x hx))

end TopkisMonotonicity

section TopkisTarskiExistence

variable {ι : Type*}

/-- Least constrained best response $\inf \{y \in S_i \mid y \in \mathrm{BR}_i(x)\}$ for player $i$
against profile $x$ on real strategy sets $S$. -/
noncomputable def leastBestResponse [DecidableEq ι] (S : ι → Set ℝ)
    (u : ι → (ι → ℝ) → ℝ) (x : ι → ℝ) (i : ι) : ℝ :=
  sInf {y : ℝ | IsBestResponseOn S u i x y}

/-- Definitional equality for `leastBestResponse`. -/
theorem leastBestResponse_def [DecidableEq ι] (S : ι → Set ℝ)
    (u : ι → (ι → ℝ) → ℝ) (x : ι → ℝ) (i : ι) :
    leastBestResponse S u x i = sInf {y : ℝ | IsBestResponseOn S u i x y} :=
  rfl

/-- Greatest constrained best response $\sup \{y \in S_i \mid y \in \mathrm{BR}_i(x)\}$ for player
$i$ against profile $x$ on real strategy sets $S$. -/
noncomputable def greatestBestResponse [DecidableEq ι] (S : ι → Set ℝ)
    (u : ι → (ι → ℝ) → ℝ) (x : ι → ℝ) (i : ι) : ℝ :=
  sSup {y : ℝ | IsBestResponseOn S u i x y}

/-- Definitional equality for `greatestBestResponse`. -/
theorem greatestBestResponse_def [DecidableEq ι] (S : ι → Set ℝ)
    (u : ι → (ι → ℝ) → ℝ) (x : ι → ℝ) (i : ι) :
    greatestBestResponse S u x i = sSup {y : ℝ | IsBestResponseOn S u i x y} :=
  rfl

private lemma continuousOn_update_Icc [DecidableEq ι] (a b : ι → ℝ) {u : ι → (ι → ℝ) → ℝ}
    (hcont : ∀ i, ContinuousOn (u i) ((Set.univ : Set ι).pi fun j ↦ Set.Icc (a j) (b j)))
    {x : ι → ℝ} (hx : x ∈ (Set.univ : Set ι).pi fun j ↦ Set.Icc (a j) (b j)) (i : ι) :
    ContinuousOn (fun y : ℝ ↦ u i (Function.update x i y)) (Set.Icc (a i) (b i)) := by
  have hupd : Continuous (fun y : ℝ ↦ Function.update x i y) := continuous_pi fun j ↦ by
    by_cases hji : j = i
    · subst hji; simp_rw [Function.update_self]; exact continuous_id'
    · simp_rw [Function.update_of_ne hji]; exact continuous_const
  refine (hcont i).comp hupd.continuousOn fun y hy j _ ↦ ?_
  by_cases hji : j = i
  · subst hji; simpa only [Function.update_self] using hy
  · simpa only [Function.update_of_ne hji] using hx j trivial

private lemma nonempty_bestResponseSet_Icc [DecidableEq ι] {a b : ι → ℝ} (hab : ∀ i, a i ≤ b i)
    {u : ι → (ι → ℝ) → ℝ}
    (hcont : ∀ i, ContinuousOn (u i) ((Set.univ : Set ι).pi fun j ↦ Set.Icc (a j) (b j)))
    {x : ι → ℝ} (hx : x ∈ (Set.univ : Set ι).pi fun j ↦ Set.Icc (a j) (b j)) (i : ι) :
    {y : ℝ | IsBestResponseOn (fun j ↦ Set.Icc (a j) (b j)) u i x y}.Nonempty := by
  obtain ⟨y₀, hy₀_mem, hy₀_max⟩ := isCompact_Icc.exists_isMaxOn
    (Set.nonempty_Icc.mpr (hab i)) (continuousOn_update_Icc a b hcont hx i)
  exact ⟨y₀, hy₀_mem, fun z hz ↦ hy₀_max hz⟩

private lemma isClosed_bestResponseSet_Icc [DecidableEq ι] {a b : ι → ℝ} (hab : ∀ i, a i ≤ b i)
    {u : ι → (ι → ℝ) → ℝ}
    (hcont : ∀ i, ContinuousOn (u i) ((Set.univ : Set ι).pi fun j ↦ Set.Icc (a j) (b j)))
    {x : ι → ℝ} (hx : x ∈ (Set.univ : Set ι).pi fun j ↦ Set.Icc (a j) (b j)) (i : ι) :
    IsClosed {y : ℝ | IsBestResponseOn (fun j ↦ Set.Icc (a j) (b j)) u i x y} := by
  obtain ⟨y₀, hy₀⟩ := nonempty_bestResponseSet_Icc hab hcont hx i
  have hy₀_br : IsBestResponseOn (fun j ↦ Set.Icc (a j) (b j)) u i x y₀ := hy₀
  have heq : {y : ℝ | IsBestResponseOn (fun j ↦ Set.Icc (a j) (b j)) u i x y} =
      Set.Icc (a i) (b i) ∩ (fun y : ℝ ↦ u i (Function.update x i y)) ⁻¹'
        Set.Ici (u i (Function.update x i y₀)) := by
    ext y
    simp only [Set.mem_ofPred_eq, isBestResponseOn_iff, Set.mem_inter_iff, Set.mem_preimage,
      Set.mem_Ici]
    exact ⟨fun ⟨hm, ho⟩ ↦ ⟨hm, ho y₀ hy₀_br.mem⟩,
      fun ⟨hm, hl⟩ ↦ ⟨hm, fun z hz ↦ (hy₀_br.le hz).trans hl⟩⟩
  rw [heq]
  exact (continuousOn_update_Icc a b hcont hx i).preimage_isClosed_of_isClosed
    isClosed_Icc isClosed_Ici

/-- On compact real boxes $[a_i, b_i]$ with jointly continuous payoffs, `leastBestResponse` is the
least element of player $i$'s constrained best-response set against $x \in \prod_j [a_j, b_j]$. -/
theorem isLeast_leastBestResponse_Icc [DecidableEq ι] {a b : ι → ℝ} (hab : ∀ i, a i ≤ b i)
    {u : ι → (ι → ℝ) → ℝ}
    (hcont : ∀ i, ContinuousOn (u i) ((Set.univ : Set ι).pi fun j ↦ Set.Icc (a j) (b j)))
    {x : ι → ℝ} (hx : x ∈ (Set.univ : Set ι).pi fun j ↦ Set.Icc (a j) (b j)) (i : ι) :
    IsLeast {y : ℝ | IsBestResponseOn (fun j ↦ Set.Icc (a j) (b j)) u i x y}
      (leastBestResponse (fun j ↦ Set.Icc (a j) (b j)) u x i) := by
  rw [leastBestResponse_def]
  refine (isClosed_bestResponseSet_Icc hab hcont hx i).isLeast_csInf
    (nonempty_bestResponseSet_Icc hab hcont hx i) ⟨a i, fun _ hy ↦ ?_⟩
  rw [Set.mem_ofPred_eq, isBestResponseOn_iff] at hy
  exact hy.1.1

/-- On compact real boxes $[a_i, b_i]$ with jointly continuous payoffs, `greatestBestResponse` is
the greatest element of player $i$'s constrained best-response set against
$x \in \prod_j [a_j, b_j]$. -/
theorem isGreatest_greatestBestResponse_Icc [DecidableEq ι] {a b : ι → ℝ} (hab : ∀ i, a i ≤ b i)
    {u : ι → (ι → ℝ) → ℝ}
    (hcont : ∀ i, ContinuousOn (u i) ((Set.univ : Set ι).pi fun j ↦ Set.Icc (a j) (b j)))
    {x : ι → ℝ} (hx : x ∈ (Set.univ : Set ι).pi fun j ↦ Set.Icc (a j) (b j)) (i : ι) :
    IsGreatest {y : ℝ | IsBestResponseOn (fun j ↦ Set.Icc (a j) (b j)) u i x y}
      (greatestBestResponse (fun j ↦ Set.Icc (a j) (b j)) u x i) := by
  rw [greatestBestResponse_def]
  refine (isClosed_bestResponseSet_Icc hab hcont hx i).isGreatest_csSup
    (nonempty_bestResponseSet_Icc hab hcont hx i) ⟨b i, fun _ hy ↦ ?_⟩
  rw [Set.mem_ofPred_eq, isBestResponseOn_iff] at hy
  exact hy.1.2

/-- Monotonicity of the least best-response selection on $\prod_j [a_j, b_j]$ in a finite-player
supermodular game. -/
theorem monotoneOn_leastBestResponse_Icc [Finite ι] [DecidableEq ι] {a b : ι → ℝ}
    (hab : ∀ i, a i ≤ b i) {u : ι → (ι → ℝ) → ℝ}
    (hgame : IsSupermodularGameOn (fun i ↦ Set.Icc (a i) (b i)) u)
    (hcont : ∀ i, ContinuousOn (u i) ((Set.univ : Set ι).pi fun j ↦ Set.Icc (a j) (b j)))
    (i : ι) :
    MonotoneOn (fun x ↦ leastBestResponse (fun j ↦ Set.Icc (a j) (b j)) u x i)
      ((Set.univ : Set ι).pi fun j ↦ Set.Icc (a j) (b j)) := by
  intro x hx x' hx' hxx'
  have hleast := isLeast_leastBestResponse_Icc hab hcont hx i
  have hleast' := isLeast_leastBestResponse_Icc hab hcont hx' i
  have hl1 : IsBestResponseOn (fun j ↦ Set.Icc (a j) (b j)) u i x
      (leastBestResponse (fun j ↦ Set.Icc (a j) (b j)) u x i) := hleast.1
  have hl2 : IsBestResponseOn (fun j ↦ Set.Icc (a j) (b j)) u i x'
      (leastBestResponse (fun j ↦ Set.Icc (a j) (b j)) u x' i) := hleast'.1
  exact (hleast.2 (hl1.inf_mem_and_sup_mem hgame hx hx' hxx' hl2).1).trans inf_le_right

/-- Monotonicity of the greatest best-response selection on $\prod_j [a_j, b_j]$ in a
finite-player supermodular game. -/
theorem monotoneOn_greatestBestResponse_Icc [Finite ι] [DecidableEq ι] {a b : ι → ℝ}
    (hab : ∀ i, a i ≤ b i) {u : ι → (ι → ℝ) → ℝ}
    (hgame : IsSupermodularGameOn (fun i ↦ Set.Icc (a i) (b i)) u)
    (hcont : ∀ i, ContinuousOn (u i) ((Set.univ : Set ι).pi fun j ↦ Set.Icc (a j) (b j)))
    (i : ι) :
    MonotoneOn (fun x ↦ greatestBestResponse (fun j ↦ Set.Icc (a j) (b j)) u x i)
      ((Set.univ : Set ι).pi fun j ↦ Set.Icc (a j) (b j)) := by
  intro x hx x' hx' hxx'
  have hgreat := isGreatest_greatestBestResponse_Icc hab hcont hx i
  have hgreat' := isGreatest_greatestBestResponse_Icc hab hcont hx' i
  have hg1 : IsBestResponseOn (fun j ↦ Set.Icc (a j) (b j)) u i x
      (greatestBestResponse (fun j ↦ Set.Icc (a j) (b j)) u x i) := hgreat.1
  have hg2 : IsBestResponseOn (fun j ↦ Set.Icc (a j) (b j)) u i x'
      (greatestBestResponse (fun j ↦ Set.Icc (a j) (b j)) u x' i) := hgreat'.1
  exact le_sup_left.trans (hgreat'.2 (hg1.inf_mem_and_sup_mem hgame hx hx' hxx' hg2).2)

/-- **Topkis–Tarski Existence and Extremal Equilibria Theorem**: for a finite-player supermodular
game on nonempty compact real boxes $S_i = [a_i, b_i]$ ($a_i \le b_i$) with jointly continuous
payoffs $u_i$ on $\prod_j [a_j, b_j]$, there exist a least pure Nash equilibrium $x_*$ and a
greatest pure Nash equilibrium $x^*$ satisfying $x_* \le x^*$ and $x_* \le x \le x^*$ for every
constrained pure Nash equilibrium $x$ on $S$. -/
theorem IsSupermodularGameOn.exists_least_greatest_isNashEquilibriumOn_Icc
    [Finite ι] [DecidableEq ι] {a b : ι → ℝ} (hab : ∀ i, a i ≤ b i)
    {u : ι → (ι → ℝ) → ℝ}
    (hgame : IsSupermodularGameOn (fun i ↦ Set.Icc (a i) (b i)) u)
    (hcont : ∀ i, ContinuousOn (u i) ((Set.univ : Set ι).pi fun j ↦ Set.Icc (a j) (b j))) :
    ∃ xLeast xGreatest : ι → ℝ,
      IsNashEquilibriumOn (fun i ↦ Set.Icc (a i) (b i)) u xLeast ∧
      IsNashEquilibriumOn (fun i ↦ Set.Icc (a i) (b i)) u xGreatest ∧
      xLeast ≤ xGreatest ∧
      ∀ x, IsNashEquilibriumOn (fun i ↦ Set.Icc (a i) (b i)) u x →
        xLeast ≤ x ∧ x ≤ xGreatest := by
  let S : ι → Set ℝ := fun i ↦ Set.Icc (a i) (b i)
  let _ : ∀ i, Fact (a i ≤ b i) := fun i ↦ ⟨hab i⟩
  let TInf : (∀ i, Set.Icc (a i) (b i)) →o (∀ i, Set.Icc (a i) (b i)) :=
    { toFun := fun x i ↦ ⟨leastBestResponse S u (fun j ↦ (x j : ℝ)) i,
        IsBestResponseOn.mem (S := S)
          (isLeast_leastBestResponse_Icc hab hcont (fun j _ ↦ (x j).2) i).1⟩
      monotone' := fun x x' hxx' i ↦ monotoneOn_leastBestResponse_Icc hab hgame hcont i
        (fun j _ ↦ (x j).2) (fun j _ ↦ (x' j).2) hxx' }
  let TSup : (∀ i, Set.Icc (a i) (b i)) →o (∀ i, Set.Icc (a i) (b i)) :=
    { toFun := fun x i ↦ ⟨greatestBestResponse S u (fun j ↦ (x j : ℝ)) i,
        IsBestResponseOn.mem (S := S)
          (isGreatest_greatestBestResponse_Icc hab hcont (fun j _ ↦ (x j).2) i).1⟩
      monotone' := fun x x' hxx' i ↦ monotoneOn_greatestBestResponse_Icc hab hgame hcont i
        (fun j _ ↦ (x j).2) (fun j _ ↦ (x' j).2) hxx' }
  let xLeast : ι → ℝ := fun i ↦ (TInf.lfp i : ℝ)
  let xGreatest : ι → ℝ := fun i ↦ (TSup.gfp i : ℝ)
  have hxLeast_ne : IsNashEquilibriumOn S u xLeast := by
    rw [isNashEquilibriumOn_iff_forall_isBestResponseOn]; intro i
    have hfix : (TInf TInf.lfp i : ℝ) = xLeast i :=
      congrArg Subtype.val (congrFun TInf.map_lfp i)
    rw [← hfix]
    exact (isLeast_leastBestResponse_Icc hab hcont (fun j _ ↦ (TInf.lfp j).2) i).1
  have hxGreatest_ne : IsNashEquilibriumOn S u xGreatest := by
    rw [isNashEquilibriumOn_iff_forall_isBestResponseOn]; intro i
    have hfix : (TSup TSup.gfp i : ℝ) = xGreatest i :=
      congrArg Subtype.val (congrFun TSup.map_gfp i)
    rw [← hfix]
    exact (isGreatest_greatestBestResponse_Icc hab hcont (fun j _ ↦ (TSup.gfp j).2) i).1
  have hbound : ∀ x, IsNashEquilibriumOn S u x → xLeast ≤ x ∧ x ≤ xGreatest := by
    intro x hx
    have hx_br := isNashEquilibriumOn_iff_forall_isBestResponseOn.mp hx
    let xBox : ∀ i, Set.Icc (a i) (b i) := fun i ↦ ⟨x i, hx.mem i⟩
    exact ⟨TInf.lfp_le (a := xBox) fun i ↦
        (isLeast_leastBestResponse_Icc hab hcont (fun j _ ↦ hx.mem j) i).2 (hx_br i),
      TSup.le_gfp (a := xBox) fun i ↦
        (isGreatest_greatestBestResponse_Icc hab hcont (fun j _ ↦ hx.mem j) i).2 (hx_br i)⟩
  exact ⟨xLeast, xGreatest, hxLeast_ne, hxGreatest_ne, (hbound xGreatest hxGreatest_ne).1, hbound⟩

/-- Existence of at least one pure Nash equilibrium for a finite-player supermodular game on
nonempty compact real boxes $[a_i, b_i]$ with jointly continuous payoffs. -/
theorem IsSupermodularGameOn.exists_isNashEquilibriumOn_Icc
    [Finite ι] [DecidableEq ι] {a b : ι → ℝ} (hab : ∀ i, a i ≤ b i)
    {u : ι → (ι → ℝ) → ℝ}
    (hgame : IsSupermodularGameOn (fun i ↦ Set.Icc (a i) (b i)) u)
    (hcont : ∀ i, ContinuousOn (u i) ((Set.univ : Set ι).pi fun j ↦ Set.Icc (a j) (b j))) :
    ∃ x : ι → ℝ, IsNashEquilibriumOn (fun i ↦ Set.Icc (a i) (b i)) u x := by
  obtain ⟨xLeast, _, hxLeast, _⟩ :=
    hgame.exists_least_greatest_isNashEquilibriumOn_Icc hab hcont
  exact ⟨xLeast, hxLeast⟩

end TopkisTarskiExistence

section BestResponseConvergence

variable {ι : Type*} {X : ι → Type*}

/-- Simultaneous best-response trajectory $x^{(n+1)}_i = \mathrm{br}_i(x^{(n)})$ starting from
initial profile $x_0$. -/
def simultaneousBRSeq (br : (∀ j, X j) → (∀ j, X j)) (x₀ : ∀ j, X j) (n : ℕ) :
    ∀ j, X j :=
  Nat.iterate br n x₀

/-- Initial state of `simultaneousBRSeq`. -/
@[simp]
theorem simultaneousBRSeq_zero (br : (∀ j, X j) → (∀ j, X j)) (x₀ : ∀ j, X j) :
    simultaneousBRSeq br x₀ 0 = x₀ :=
  rfl

/-- One-step recurrence for `simultaneousBRSeq`. -/
@[simp]
theorem simultaneousBRSeq_succ (br : (∀ j, X j) → (∀ j, X j)) (x₀ : ∀ j, X j) (n : ℕ) :
    simultaneousBRSeq br x₀ (n + 1) = br (simultaneousBRSeq br x₀ n) :=
  Function.iterate_succ_apply' br n x₀

/-- One full two-player Gauss–Seidel alternating best-response sweep: player $0$ updates to
$\mathrm{br}_0(x_0, x_1)$, and then player $1$ updates to
$\mathrm{br}_1(\mathrm{br}_0(x_0, x_1), x_1)$. -/
def alternatingBRStep {Y : Fin 2 → Type*} (br : (∀ j, Y j) → (∀ j, Y j))
    (x : ∀ j, Y j) : ∀ j, Y j :=
  let xMid := Function.update x 0 (br x 0)
  Function.update xMid 1 (br xMid 1)

/-- Definitional equality for `alternatingBRStep`. -/
theorem alternatingBRStep_def {Y : Fin 2 → Type*} (br : (∀ j, Y j) → (∀ j, Y j))
    (x : ∀ j, Y j) :
    alternatingBRStep br x =
      let xMid := Function.update x 0 (br x 0)
      Function.update xMid 1 (br xMid 1) :=
  rfl

/-- Player $0$'s coordinate after one Gauss–Seidel sweep `alternatingBRStep`. -/
@[simp]
theorem alternatingBRStep_zero {Y : Fin 2 → Type*} (br : (∀ j, Y j) → (∀ j, Y j))
    (x : ∀ j, Y j) :
    alternatingBRStep br x 0 = br x 0 := by
  simp only [alternatingBRStep_def, Function.update_of_ne (by decide : (0 : Fin 2) ≠ 1),
    Function.update_self]

/-- Player $1$'s coordinate after one Gauss–Seidel sweep `alternatingBRStep`. -/
@[simp]
theorem alternatingBRStep_one {Y : Fin 2 → Type*} (br : (∀ j, Y j) → (∀ j, Y j))
    (x : ∀ j, Y j) :
    alternatingBRStep br x 1 = br (Function.update x 0 (br x 0)) 1 := by
  simp only [alternatingBRStep_def, Function.update_self]

/-- Two-player alternating Gauss–Seidel best-response trajectory $x^{(n+1)} = G(x^{(n)})$
starting from initial profile $x_0$. -/
def alternatingBRSeq {Y : Fin 2 → Type*} (br : (∀ j, Y j) → (∀ j, Y j))
    (x₀ : ∀ j, Y j) (n : ℕ) : ∀ j, Y j :=
  Nat.iterate (alternatingBRStep br) n x₀

/-- Initial state of `alternatingBRSeq`. -/
@[simp]
theorem alternatingBRSeq_zero {Y : Fin 2 → Type*} (br : (∀ j, Y j) → (∀ j, Y j))
    (x₀ : ∀ j, Y j) :
    alternatingBRSeq br x₀ 0 = x₀ :=
  rfl

/-- One-step recurrence for `alternatingBRSeq`. -/
@[simp]
theorem alternatingBRSeq_succ {Y : Fin 2 → Type*} (br : (∀ j, Y j) → (∀ j, Y j))
    (x₀ : ∀ j, Y j) (n : ℕ) :
    alternatingBRSeq br x₀ (n + 1) = alternatingBRStep br (alternatingBRSeq br x₀ n) :=
  Function.iterate_succ_apply' (alternatingBRStep br) n x₀

private lemma tendsto_update_seq [DecidableEq ι] {xSeq : ℕ → ι → ℝ} {xStar : ι → ℝ}
    (htendX : Filter.Tendsto xSeq Filter.atTop (𝓝 xStar)) {ySeq : ℕ → ℝ} {yStar : ℝ}
    (htendY : Filter.Tendsto ySeq Filter.atTop (𝓝 yStar)) (i : ι) :
    Filter.Tendsto (fun n ↦ Function.update (xSeq n) i (ySeq n))
      Filter.atTop (𝓝 (Function.update xStar i yStar)) := by
  rw [tendsto_pi_nhds]; intro j
  by_cases hji : j = i
  · subst hji; simp only [Function.update_self]; exact htendY
  · simp only [Function.update_of_ne hji]; exact tendsto_pi_nhds.mp htendX j

private lemma update_mem_pi [DecidableEq ι] {S : ι → Set ℝ} {x : ι → ℝ}
    (hx : x ∈ (Set.univ : Set ι).pi S) {i : ι} {y : ℝ} (hy : y ∈ S i) :
    Function.update x i y ∈ (Set.univ : Set ι).pi S := fun j _ ↦ by
  by_cases hji : j = i
  · subst hji; simpa only [Function.update_self] using hy
  · simpa only [Function.update_of_ne hji] using hx j trivial

/-- Closed-graph continuity of constrained best responses on closed strategy sets $S$: if
$x^{(n)} \to x^*$ in $\prod_j S_j$, $y^{(n)} \to y^*$, and $y^{(n)} \in \mathrm{BR}_i(x^{(n)})$
for all $n$, then $y^* \in \mathrm{BR}_i(x^*)$. -/
theorem isBestResponseOn_of_tendsto [DecidableEq ι] {S : ι → Set ℝ}
    (hclosed : ∀ j, IsClosed (S j)) {u : ι → (ι → ℝ) → ℝ} {i : ι}
    (hcont : ContinuousOn (u i) ((Set.univ : Set ι).pi S))
    {xSeq : ℕ → ι → ℝ} (hx : ∀ n, xSeq n ∈ (Set.univ : Set ι).pi S)
    {xStar : ι → ℝ} (htendX : Filter.Tendsto xSeq Filter.atTop (𝓝 xStar))
    {ySeq : ℕ → ℝ} (hy : ∀ n, IsBestResponseOn S u i (xSeq n) (ySeq n))
    {yStar : ℝ} (htendY : Filter.Tendsto ySeq Filter.atTop (𝓝 yStar)) :
    IsBestResponseOn S u i xStar yStar := by
  have hyStar_mem : yStar ∈ S i :=
    (hclosed i).mem_of_tendsto htendY (Filter.Eventually.of_forall fun n ↦ (hy n).mem)
  have hxStar_mem : xStar ∈ (Set.univ : Set ι).pi S := fun j _ ↦
    (hclosed j).mem_of_tendsto (tendsto_pi_nhds.mp htendX j)
      (Filter.Eventually.of_forall fun n ↦ hx n j trivial)
  refine ⟨hyStar_mem, fun z hz ↦ le_of_tendsto_of_tendsto'
    ((hcont.continuousWithinAt (update_mem_pi hxStar_mem hz)).tendsto.comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        (tendsto_update_seq htendX tendsto_const_nhds i)
        (Filter.Eventually.of_forall fun n ↦ update_mem_pi (hx n) hz)))
    ((hcont.continuousWithinAt (update_mem_pi hxStar_mem hyStar_mem)).tendsto.comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        (tendsto_update_seq htendX htendY i)
        (Filter.Eventually.of_forall fun n ↦ update_mem_pi (hx n) (hy n).mem)))
    fun n ↦ (hy n).le hz⟩

private lemma iterate_mem_pi_Icc {a b : ι → ℝ} {step : (ι → ℝ) → (ι → ℝ)}
    (hmem : ∀ x ∈ (Set.univ : Set ι).pi (fun j ↦ Set.Icc (a j) (b j)),
      step x ∈ (Set.univ : Set ι).pi (fun j ↦ Set.Icc (a j) (b j)))
    {x₀ : ι → ℝ} (hx₀ : x₀ ∈ (Set.univ : Set ι).pi (fun j ↦ Set.Icc (a j) (b j))) (n : ℕ) :
    Nat.iterate step n x₀ ∈ (Set.univ : Set ι).pi (fun j ↦ Set.Icc (a j) (b j)) := by
  induction n with
  | zero => exact hx₀
  | succ n ih => rw [Function.iterate_succ_apply']; exact hmem _ ih

private lemma exists_tendsto_iterate_of_monotoneOn {a b : ι → ℝ} {step : (ι → ℝ) → (ι → ℝ)}
    (hmem : ∀ x ∈ (Set.univ : Set ι).pi (fun j ↦ Set.Icc (a j) (b j)),
      step x ∈ (Set.univ : Set ι).pi (fun j ↦ Set.Icc (a j) (b j)))
    (hmono : MonotoneOn step ((Set.univ : Set ι).pi (fun j ↦ Set.Icc (a j) (b j))))
    {x₀ : ι → ℝ} (hx₀ : x₀ ∈ (Set.univ : Set ι).pi (fun j ↦ Set.Icc (a j) (b j)))
    (hinit : x₀ ≤ step x₀) :
    Monotone (fun n ↦ Nat.iterate step n x₀) ∧
      (∀ n, Nat.iterate step n x₀ ∈ (Set.univ : Set ι).pi (fun j ↦ Set.Icc (a j) (b j))) ∧
      ∃ xStar ∈ (Set.univ : Set ι).pi (fun j ↦ Set.Icc (a j) (b j)),
        Filter.Tendsto (fun n ↦ Nat.iterate step n x₀) Filter.atTop (𝓝 xStar) := by
  have hseq_mem := iterate_mem_pi_Icc hmem hx₀
  have hseq_mono : Monotone (fun n ↦ Nat.iterate step n x₀) :=
    monotone_nat_of_le_succ fun n ↦ by
      induction n with
      | zero => exact hinit
      | succ n ih =>
        simpa only [Function.iterate_succ_apply'] using hmono (hseq_mem n) (hseq_mem (n + 1)) ih
  let xStar : ι → ℝ := fun j ↦ ⨆ n, Nat.iterate step n x₀ j
  have htend : Filter.Tendsto (fun n ↦ Nat.iterate step n x₀) Filter.atTop (𝓝 xStar) :=
    tendsto_pi_nhds.mpr fun j ↦ tendsto_atTop_ciSup (fun m n hmn ↦ hseq_mono hmn j)
      ⟨b j, by rintro _ ⟨n, rfl⟩; exact (hseq_mem n j trivial).2⟩
  exact ⟨hseq_mono, hseq_mem, xStar, fun j _ ↦ isClosed_Icc.mem_of_tendsto
    (tendsto_pi_nhds.mp htend j) (Filter.Eventually.of_forall fun n ↦ hseq_mem n j trivial), htend⟩

private lemma exists_tendsto_iterate_of_antitone {a b : ι → ℝ} {step : (ι → ℝ) → (ι → ℝ)}
    (hmem : ∀ x ∈ (Set.univ : Set ι).pi (fun j ↦ Set.Icc (a j) (b j)),
      step x ∈ (Set.univ : Set ι).pi (fun j ↦ Set.Icc (a j) (b j)))
    (hmono : MonotoneOn step ((Set.univ : Set ι).pi (fun j ↦ Set.Icc (a j) (b j))))
    {x₀ : ι → ℝ} (hx₀ : x₀ ∈ (Set.univ : Set ι).pi (fun j ↦ Set.Icc (a j) (b j)))
    (hinit : step x₀ ≤ x₀) :
    Antitone (fun n ↦ Nat.iterate step n x₀) ∧
      (∀ n, Nat.iterate step n x₀ ∈ (Set.univ : Set ι).pi (fun j ↦ Set.Icc (a j) (b j))) ∧
      ∃ xStar ∈ (Set.univ : Set ι).pi (fun j ↦ Set.Icc (a j) (b j)),
        Filter.Tendsto (fun n ↦ Nat.iterate step n x₀) Filter.atTop (𝓝 xStar) := by
  have hseq_mem := iterate_mem_pi_Icc hmem hx₀
  have hseq_anti : Antitone (fun n ↦ Nat.iterate step n x₀) :=
    antitone_nat_of_succ_le fun n ↦ by
      induction n with
      | zero => exact hinit
      | succ n ih =>
        simpa only [Function.iterate_succ_apply'] using hmono (hseq_mem (n + 1)) (hseq_mem n) ih
  let xStar : ι → ℝ := fun j ↦ ⨅ n, Nat.iterate step n x₀ j
  have htend : Filter.Tendsto (fun n ↦ Nat.iterate step n x₀) Filter.atTop (𝓝 xStar) :=
    tendsto_pi_nhds.mpr fun j ↦ tendsto_atTop_ciInf (fun m n hmn ↦ hseq_anti hmn j)
      ⟨a j, by rintro _ ⟨n, rfl⟩; exact (hseq_mem n j trivial).1⟩
  exact ⟨hseq_anti, hseq_mem, xStar, fun j _ ↦ isClosed_Icc.mem_of_tendsto
    (tendsto_pi_nhds.mp htend j) (Filter.Eventually.of_forall fun n ↦ hseq_mem n j trivial), htend⟩

private lemma isNashEquilibriumOn_of_tendsto_simultaneousBR [DecidableEq ι] {a b : ι → ℝ}
    {u : ι → (ι → ℝ) → ℝ}
    (hcont : ∀ i, ContinuousOn (u i) ((Set.univ : Set ι).pi fun j ↦ Set.Icc (a j) (b j)))
    (br : (ι → ℝ) → (ι → ℝ))
    (hbr : ∀ x ∈ (Set.univ : Set ι).pi (fun j ↦ Set.Icc (a j) (b j)),
      ∀ i, IsBestResponseOn (fun j ↦ Set.Icc (a j) (b j)) u i x (br x i))
    {x₀ : ι → ℝ}
    (hseq_mem : ∀ n,
      simultaneousBRSeq br x₀ n ∈ (Set.univ : Set ι).pi (fun j ↦ Set.Icc (a j) (b j)))
    {xStar : ι → ℝ}
    (htend : Filter.Tendsto (simultaneousBRSeq br x₀) Filter.atTop (𝓝 xStar)) :
    IsNashEquilibriumOn (fun i ↦ Set.Icc (a i) (b i)) u xStar := by
  rw [isNashEquilibriumOn_iff_forall_isBestResponseOn]; intro i
  have htend_succ : Filter.Tendsto (fun n ↦ br (simultaneousBRSeq br x₀ n) i)
      Filter.atTop (𝓝 (xStar i)) := by
    simpa only [simultaneousBRSeq_succ] using
      tendsto_pi_nhds.mp ((Filter.tendsto_add_atTop_iff_nat 1).mpr htend) i
  exact isBestResponseOn_of_tendsto (fun _ ↦ isClosed_Icc) (hcont i) hseq_mem htend
    (fun n ↦ hbr _ (hseq_mem n) i) htend_succ

private lemma br_monoOn_Icc [Finite ι] [DecidableEq ι] {a b : ι → ℝ} {u : ι → (ι → ℝ) → ℝ}
    (hgame : IsSupermodularGameOn (fun i ↦ Set.Icc (a i) (b i)) u)
    (br : (ι → ℝ) → (ι → ℝ))
    (hbr : ∀ x ∈ (Set.univ : Set ι).pi (fun j ↦ Set.Icc (a j) (b j)),
      ∀ i, IsBestResponseOn (fun j ↦ Set.Icc (a j) (b j)) u i x (br x i))
    (huniq : ∀ x ∈ (Set.univ : Set ι).pi (fun j ↦ Set.Icc (a j) (b j)),
      ∀ i z, IsBestResponseOn (fun j ↦ Set.Icc (a j) (b j)) u i x z → z = br x i) :
    MonotoneOn br ((Set.univ : Set ι).pi fun i ↦ Set.Icc (a i) (b i)) := by
  intro x hx x' hx' hxx' i
  exact hgame.bestResponse_mono_of_unique i (fun z ↦ br z i)
    (fun z hz ↦ hbr z hz i) (fun z hz ↦ huniq z hz i) hx hx' hxx'

/-- **Monotone Convergence of Simultaneous Best-Response Dynamics (Bottom Corner)**: starting from
the bottom corner $a$, simultaneous best-response iteration in a finite-player supermodular game on
compact real boxes $[a_i, b_i]$ with continuous payoffs and single-valued best responses is monotone
nondecreasing and converges to a pure Nash equilibrium $x^* \in \prod_i [a_i, b_i]$. -/
theorem IsSupermodularGameOn.tendsto_simultaneousBR_of_unique
    [Finite ι] [DecidableEq ι] {a b : ι → ℝ} (hab : ∀ i, a i ≤ b i)
    {u : ι → (ι → ℝ) → ℝ}
    (hgame : IsSupermodularGameOn (fun i ↦ Set.Icc (a i) (b i)) u)
    (hcont : ∀ i, ContinuousOn (u i) ((Set.univ : Set ι).pi fun j ↦ Set.Icc (a j) (b j)))
    (br : (ι → ℝ) → (ι → ℝ))
    (hbr : ∀ x ∈ (Set.univ : Set ι).pi (fun j ↦ Set.Icc (a j) (b j)),
      ∀ i, IsBestResponseOn (fun j ↦ Set.Icc (a j) (b j)) u i x (br x i))
    (huniq : ∀ x ∈ (Set.univ : Set ι).pi (fun j ↦ Set.Icc (a j) (b j)),
      ∀ i z, IsBestResponseOn (fun j ↦ Set.Icc (a j) (b j)) u i x z → z = br x i) :
    Monotone (simultaneousBRSeq br a) ∧
      ∃ xStar ∈ (Set.univ : Set ι).pi (fun i ↦ Set.Icc (a i) (b i)),
        IsNashEquilibriumOn (fun i ↦ Set.Icc (a i) (b i)) u xStar ∧
        Filter.Tendsto (simultaneousBRSeq br a) Filter.atTop (𝓝 xStar) := by
  obtain ⟨hmono, hseq_mem, xStar, hxStar_mem, htend⟩ :=
    exists_tendsto_iterate_of_monotoneOn (fun x hx i _ ↦ (hbr x hx i).mem)
      (br_monoOn_Icc hgame br hbr huniq) (fun i _ ↦ ⟨le_rfl, hab i⟩)
      (fun i ↦ (hbr _ (fun j _ ↦ ⟨le_rfl, hab j⟩) i).mem.1)
  exact ⟨hmono, xStar, hxStar_mem,
    isNashEquilibriumOn_of_tendsto_simultaneousBR hcont br hbr hseq_mem htend, htend⟩

/-- **Monotone Convergence of Simultaneous Best-Response Dynamics (Top Corner)**: starting from
the top corner $b$, simultaneous best-response iteration in a finite-player supermodular game on
compact real boxes $[a_i, b_i]$ with continuous payoffs and single-valued best responses is antitone
nonincreasing and converges to a pure Nash equilibrium $x^* \in \prod_i [a_i, b_i]$. -/
theorem IsSupermodularGameOn.tendsto_simultaneousBR_top_of_unique
    [Finite ι] [DecidableEq ι] {a b : ι → ℝ} (hab : ∀ i, a i ≤ b i)
    {u : ι → (ι → ℝ) → ℝ}
    (hgame : IsSupermodularGameOn (fun i ↦ Set.Icc (a i) (b i)) u)
    (hcont : ∀ i, ContinuousOn (u i) ((Set.univ : Set ι).pi fun j ↦ Set.Icc (a j) (b j)))
    (br : (ι → ℝ) → (ι → ℝ))
    (hbr : ∀ x ∈ (Set.univ : Set ι).pi (fun j ↦ Set.Icc (a j) (b j)),
      ∀ i, IsBestResponseOn (fun j ↦ Set.Icc (a j) (b j)) u i x (br x i))
    (huniq : ∀ x ∈ (Set.univ : Set ι).pi (fun j ↦ Set.Icc (a j) (b j)),
      ∀ i z, IsBestResponseOn (fun j ↦ Set.Icc (a j) (b j)) u i x z → z = br x i) :
    Antitone (simultaneousBRSeq br b) ∧
      ∃ xStar ∈ (Set.univ : Set ι).pi (fun i ↦ Set.Icc (a i) (b i)),
        IsNashEquilibriumOn (fun i ↦ Set.Icc (a i) (b i)) u xStar ∧
        Filter.Tendsto (simultaneousBRSeq br b) Filter.atTop (𝓝 xStar) := by
  obtain ⟨hanti, hseq_mem, xStar, hxStar_mem, htend⟩ :=
    exists_tendsto_iterate_of_antitone (fun x hx i _ ↦ (hbr x hx i).mem)
      (br_monoOn_Icc hgame br hbr huniq) (fun i _ ↦ ⟨hab i, le_rfl⟩)
      (fun i ↦ (hbr _ (fun j _ ↦ ⟨hab j, le_rfl⟩) i).mem.2)
  exact ⟨hanti, xStar, hxStar_mem,
    isNashEquilibriumOn_of_tendsto_simultaneousBR hcont br hbr hseq_mem htend, htend⟩

private lemma fin_two_eq_zero_or_one (i : Fin 2) : i = 0 ∨ i = 1 :=
  Fin.exists_fin_two.mp ⟨i, rfl⟩

private lemma alternatingBRStep_mem_and_mono {a b : Fin 2 → ℝ} {br : (Fin 2 → ℝ) → (Fin 2 → ℝ)}
    (hbr_mem : ∀ x ∈ (Set.univ : Set (Fin 2)).pi (fun i ↦ Set.Icc (a i) (b i)),
      ∀ i, br x i ∈ Set.Icc (a i) (b i))
    (hbr_mono : MonotoneOn br ((Set.univ : Set (Fin 2)).pi (fun i ↦ Set.Icc (a i) (b i)))) :
    (∀ x ∈ (Set.univ : Set (Fin 2)).pi (fun i ↦ Set.Icc (a i) (b i)),
      alternatingBRStep br x ∈ (Set.univ : Set (Fin 2)).pi (fun i ↦ Set.Icc (a i) (b i))) ∧
      MonotoneOn (alternatingBRStep br)
        ((Set.univ : Set (Fin 2)).pi (fun i ↦ Set.Icc (a i) (b i))) := by
  have hmid : ∀ x ∈ (Set.univ : Set (Fin 2)).pi (fun i ↦ Set.Icc (a i) (b i)),
      Function.update x 0 (br x 0) ∈ (Set.univ : Set (Fin 2)).pi (fun i ↦ Set.Icc (a i) (b i)) :=
    fun x hx ↦ update_mem_pi hx (hbr_mem x hx 0)
  refine ⟨fun x hx i _ ↦ ?_, fun x hx x' hx' hxx' i ↦ ?_⟩
  · obtain rfl | rfl := fin_two_eq_zero_or_one i
    · rw [alternatingBRStep_zero]; exact hbr_mem x hx 0
    · rw [alternatingBRStep_one]; exact hbr_mem _ (hmid x hx) 1
  · have hmid_le : Function.update x 0 (br x 0) ≤ Function.update x' 0 (br x' 0) := fun j ↦ by
      obtain rfl | rfl := fin_two_eq_zero_or_one j
      · simp only [Function.update_self]; exact hbr_mono hx hx' hxx' 0
      · simp only [Function.update_of_ne (by decide : (1 : Fin 2) ≠ 0)]; exact hxx' 1
    obtain rfl | rfl := fin_two_eq_zero_or_one i
    · rw [alternatingBRStep_zero, alternatingBRStep_zero]; exact hbr_mono hx hx' hxx' 0
    · rw [alternatingBRStep_one, alternatingBRStep_one]
      exact hbr_mono (hmid x hx) (hmid x' hx') hmid_le 1

private lemma isNashEquilibriumOn_of_tendsto_alternatingBR {a b : Fin 2 → ℝ}
    {u : Fin 2 → (Fin 2 → ℝ) → ℝ}
    (hcont : ∀ i, ContinuousOn (u i) ((Set.univ : Set (Fin 2)).pi fun j ↦ Set.Icc (a j) (b j)))
    (br : (Fin 2 → ℝ) → (Fin 2 → ℝ))
    (hbr : ∀ x ∈ (Set.univ : Set (Fin 2)).pi (fun j ↦ Set.Icc (a j) (b j)),
      ∀ i, IsBestResponseOn (fun j ↦ Set.Icc (a j) (b j)) u i x (br x i))
    {x₀ : Fin 2 → ℝ}
    (hseq_mem : ∀ n,
      alternatingBRSeq br x₀ n ∈ (Set.univ : Set (Fin 2)).pi (fun j ↦ Set.Icc (a j) (b j)))
    {xStar : Fin 2 → ℝ}
    (htend : Filter.Tendsto (alternatingBRSeq br x₀) Filter.atTop (𝓝 xStar)) :
    IsNashEquilibriumOn (fun i ↦ Set.Icc (a i) (b i)) u xStar := by
  let xMidSeq : ℕ → Fin 2 → ℝ := fun n ↦
    Function.update (alternatingBRSeq br x₀ n) 0 (br (alternatingBRSeq br x₀ n) 0)
  have hxMid_mem : ∀ n,
      xMidSeq n ∈ (Set.univ : Set (Fin 2)).pi (fun j ↦ Set.Icc (a j) (b j)) :=
    fun n ↦ update_mem_pi (hseq_mem n) (hbr _ (hseq_mem n) 0).mem
  have htend_succ : Filter.Tendsto (fun n ↦ alternatingBRSeq br x₀ (n + 1))
      Filter.atTop (𝓝 xStar) :=
    (Filter.tendsto_add_atTop_iff_nat 1).mpr htend
  have htend_mid : Filter.Tendsto xMidSeq Filter.atTop (𝓝 xStar) := by
    rw [tendsto_pi_nhds]; intro j
    obtain rfl | rfl := fin_two_eq_zero_or_one j
    · simpa only [xMidSeq, Function.update_self, alternatingBRSeq_succ, alternatingBRStep_zero]
        using tendsto_pi_nhds.mp htend_succ 0
    · simpa only [xMidSeq, Function.update_of_ne (by decide : (1 : Fin 2) ≠ 0)] using
        tendsto_pi_nhds.mp htend 1
  rw [isNashEquilibriumOn_iff_forall_isBestResponseOn]; intro i
  obtain rfl | rfl := fin_two_eq_zero_or_one i
  · exact isBestResponseOn_of_tendsto (fun _ ↦ isClosed_Icc) (hcont 0) hseq_mem htend
      (fun n ↦ hbr _ (hseq_mem n) 0) (by
        simpa only [alternatingBRSeq_succ, alternatingBRStep_zero] using
          tendsto_pi_nhds.mp htend_succ 0)
  · exact isBestResponseOn_of_tendsto (fun _ ↦ isClosed_Icc) (hcont 1) hxMid_mem htend_mid
      (fun n ↦ hbr _ (hxMid_mem n) 1) (by
        simpa only [xMidSeq, alternatingBRSeq_succ, alternatingBRStep_one] using
          tendsto_pi_nhds.mp htend_succ 1)

/-- **Monotone Convergence of Two-Player Alternating Gauss–Seidel Best-Response Dynamics
(Bottom Corner)**: starting from the bottom corner $a$, alternating Gauss–Seidel best-response
iteration in a two-player supermodular game on compact real boxes $[a_i, b_i]$ with continuous
payoffs and single-valued best responses is monotone nondecreasing and converges to a pure Nash
equilibrium $x^* \in \prod_{i \in \mathrm{Fin}\, 2} [a_i, b_i]$. -/
theorem IsSupermodularGameOn.tendsto_alternatingBR_of_unique
    {a b : Fin 2 → ℝ} (hab : ∀ i, a i ≤ b i) {u : Fin 2 → (Fin 2 → ℝ) → ℝ}
    (hgame : IsSupermodularGameOn (fun i ↦ Set.Icc (a i) (b i)) u)
    (hcont : ∀ i, ContinuousOn (u i) ((Set.univ : Set (Fin 2)).pi fun j ↦ Set.Icc (a j) (b j)))
    (br : (Fin 2 → ℝ) → (Fin 2 → ℝ))
    (hbr : ∀ x ∈ (Set.univ : Set (Fin 2)).pi (fun j ↦ Set.Icc (a j) (b j)),
      ∀ i, IsBestResponseOn (fun j ↦ Set.Icc (a j) (b j)) u i x (br x i))
    (huniq : ∀ x ∈ (Set.univ : Set (Fin 2)).pi (fun j ↦ Set.Icc (a j) (b j)),
      ∀ i z, IsBestResponseOn (fun j ↦ Set.Icc (a j) (b j)) u i x z → z = br x i) :
    Monotone (alternatingBRSeq br a) ∧
      ∃ xStar ∈ (Set.univ : Set (Fin 2)).pi (fun i ↦ Set.Icc (a i) (b i)),
        IsNashEquilibriumOn (fun i ↦ Set.Icc (a i) (b i)) u xStar ∧
        Filter.Tendsto (alternatingBRSeq br a) Filter.atTop (𝓝 xStar) := by
  obtain ⟨hstep_mem, hstep_mono⟩ := alternatingBRStep_mem_and_mono
    (fun x hx i ↦ (hbr x hx i).mem) (br_monoOn_Icc hgame br hbr huniq)
  obtain ⟨hmono, hseq_mem, xStar, hxStar_mem, htend⟩ :=
    exists_tendsto_iterate_of_monotoneOn hstep_mem hstep_mono (fun i _ ↦ ⟨le_rfl, hab i⟩)
      (fun i ↦ (hstep_mem a (fun j _ ↦ ⟨le_rfl, hab j⟩) i trivial).1)
  exact ⟨hmono, xStar, hxStar_mem,
    isNashEquilibriumOn_of_tendsto_alternatingBR hcont br hbr hseq_mem htend, htend⟩

/-- **Monotone Convergence of Two-Player Alternating Gauss–Seidel Best-Response Dynamics
(Top Corner)**: starting from the top corner $b$, alternating Gauss–Seidel best-response
iteration in a two-player supermodular game on compact real boxes $[a_i, b_i]$ with continuous
payoffs and single-valued best responses is antitone nonincreasing and converges to a pure Nash
equilibrium $x^* \in \prod_{i \in \mathrm{Fin}\, 2} [a_i, b_i]$. -/
theorem IsSupermodularGameOn.tendsto_alternatingBR_top_of_unique
    {a b : Fin 2 → ℝ} (hab : ∀ i, a i ≤ b i) {u : Fin 2 → (Fin 2 → ℝ) → ℝ}
    (hgame : IsSupermodularGameOn (fun i ↦ Set.Icc (a i) (b i)) u)
    (hcont : ∀ i, ContinuousOn (u i) ((Set.univ : Set (Fin 2)).pi fun j ↦ Set.Icc (a j) (b j)))
    (br : (Fin 2 → ℝ) → (Fin 2 → ℝ))
    (hbr : ∀ x ∈ (Set.univ : Set (Fin 2)).pi (fun j ↦ Set.Icc (a j) (b j)),
      ∀ i, IsBestResponseOn (fun j ↦ Set.Icc (a j) (b j)) u i x (br x i))
    (huniq : ∀ x ∈ (Set.univ : Set (Fin 2)).pi (fun j ↦ Set.Icc (a j) (b j)),
      ∀ i z, IsBestResponseOn (fun j ↦ Set.Icc (a j) (b j)) u i x z → z = br x i) :
    Antitone (alternatingBRSeq br b) ∧
      ∃ xStar ∈ (Set.univ : Set (Fin 2)).pi (fun i ↦ Set.Icc (a i) (b i)),
        IsNashEquilibriumOn (fun i ↦ Set.Icc (a i) (b i)) u xStar ∧
        Filter.Tendsto (alternatingBRSeq br b) Filter.atTop (𝓝 xStar) := by
  obtain ⟨hstep_mem, hstep_mono⟩ := alternatingBRStep_mem_and_mono
    (fun x hx i ↦ (hbr x hx i).mem) (br_monoOn_Icc hgame br hbr huniq)
  obtain ⟨hanti, hseq_mem, xStar, hxStar_mem, htend⟩ :=
    exists_tendsto_iterate_of_antitone hstep_mem hstep_mono (fun i _ ↦ ⟨hab i, le_rfl⟩)
      (fun i ↦ (hstep_mem b (fun j _ ↦ ⟨hab j, le_rfl⟩) i trivial).2)
  exact ⟨hanti, xStar, hxStar_mem,
    isNashEquilibriumOn_of_tendsto_alternatingBR hcont br hbr hseq_mem htend, htend⟩

end BestResponseConvergence

section DampedCoordinationWitness

/-- Two-player damped quadratic coordination payoff on $[0, 1]^2$:
$u_i(x) = x_i x_{1 - i} - x_i^2 + \frac{1}{2} x_i$. -/
noncomputable def dampedCoordinationPayoff (i : Fin 2) (x : Fin 2 → ℝ) : ℝ :=
  x i * x (1 - i) - x i ^ 2 + x i / 2

/-- Pointwise evaluation of `dampedCoordinationPayoff`. -/
@[simp, grind =]
theorem dampedCoordinationPayoff_apply (i : Fin 2) (x : Fin 2 → ℝ) :
    dampedCoordinationPayoff i x = x i * x (1 - i) - x i ^ 2 + x i / 2 :=
  rfl

/-- Unique best-response operator $\mathrm{br}_i(x) = (x_{1 - i} + \frac{1}{2}) / 2$ for
`dampedCoordinationPayoff` on $[0, 1]^2$. -/
noncomputable def dampedCoordinationBR (x : Fin 2 → ℝ) (i : Fin 2) : ℝ :=
  (x (1 - i) + 1 / 2) / 2

/-- Pointwise evaluation of `dampedCoordinationBR`. -/
@[simp, grind =]
theorem dampedCoordinationBR_apply (x : Fin 2 → ℝ) (i : Fin 2) :
    dampedCoordinationBR x i = (x (1 - i) + 1 / 2) / 2 :=
  rfl

/-- `dampedCoordinationPayoff` defines a supermodular game on $[0, 1]^2$. -/
theorem isSupermodularGameOn_dampedCoordinationPayoff :
    IsSupermodularGameOn (fun _ : Fin 2 ↦ Set.Icc (0 : ℝ) 1) dampedCoordinationPayoff := by
  refine ⟨fun _ ↦ isSublatticeOn_Icc 0 1,
    fun i _ _ ↦ isSupermodularOn_of_linearOrder _ _, ?_⟩
  rw [Fin.forall_fin_two]; refine ⟨?_, ?_⟩ <;> rw [Fin.forall_fin_two] <;> refine ⟨?_, ?_⟩
  · intro hij; exact absurd rfl hij
  · intro _ x _ y₁ _ y₂ _ hy z₁ _ z₂ _ hz
    simp only [dampedCoordinationPayoff_apply, show (1 - 0 : Fin 2) = 1 from rfl,
      Function.update_self, Function.update_of_ne (by decide : (1 : Fin 2) ≠ 0)]
    nlinarith
  · intro _ x _ y₁ _ y₂ _ hy z₁ _ z₂ _ hz
    simp only [dampedCoordinationPayoff_apply, show (1 - 1 : Fin 2) = 0 from rfl,
      Function.update_self, Function.update_of_ne (by decide : (0 : Fin 2) ≠ 1)]
    nlinarith
  · intro hij; exact absurd rfl hij

private lemma fin_two_one_sub_ne (i : Fin 2) : 1 - i ≠ i := by fin_cases i <;> decide

/-- `dampedCoordinationBR x i` is a constrained best response on $[0, 1]$ for every profile
$x \in [0, 1]^2$. -/
theorem isBestResponseOn_dampedCoordinationBR
    {x : Fin 2 → ℝ} (hx : x ∈ (Set.univ : Set (Fin 2)).pi (fun _ : Fin 2 ↦ Set.Icc (0 : ℝ) 1))
    (i : Fin 2) :
    IsBestResponseOn (fun _ : Fin 2 ↦ Set.Icc (0 : ℝ) 1) dampedCoordinationPayoff i x
      (dampedCoordinationBR x i) := by
  have hopp : x (1 - i) ∈ Set.Icc (0 : ℝ) 1 := hx (1 - i) trivial
  refine ⟨⟨by rw [dampedCoordinationBR_apply]; linarith [hopp.1],
    by rw [dampedCoordinationBR_apply]; linarith [hopp.2]⟩, fun z _ ↦ ?_⟩
  simp only [dampedCoordinationPayoff_apply, dampedCoordinationBR_apply, Function.update_self,
    Function.update_of_ne (fin_two_one_sub_ne i)]
  nlinarith [sq_nonneg (z - (x (1 - i) + 1 / 2) / 2)]

/-- `dampedCoordinationBR x i` is the unique constrained best response on $[0, 1]$ for every
$x \in [0, 1]^2$. -/
theorem eq_dampedCoordinationBR_of_isBestResponseOn
    {x : Fin 2 → ℝ} (hx : x ∈ (Set.univ : Set (Fin 2)).pi (fun _ : Fin 2 ↦ Set.Icc (0 : ℝ) 1))
    {i : Fin 2} {z : ℝ}
    (hz : IsBestResponseOn (fun _ : Fin 2 ↦ Set.Icc (0 : ℝ) 1) dampedCoordinationPayoff i x z) :
    z = dampedCoordinationBR x i := by
  have hle := hz.le (isBestResponseOn_dampedCoordinationBR hx i).mem
  simp only [dampedCoordinationPayoff_apply, dampedCoordinationBR_apply, Function.update_self,
    Function.update_of_ne (fin_two_one_sub_ne i)] at hle ⊢
  nlinarith [sq_nonneg (z - (x (1 - i) + 1 / 2) / 2)]

/-- Simultaneous best-response iteration from `(0, 0)` in `dampedCoordinationPayoff` is monotone
and converges to a pure Nash equilibrium on $[0, 1]^2$. -/
theorem tendsto_simultaneousBR_dampedCoordinationPayoff :
    Monotone (simultaneousBRSeq dampedCoordinationBR (fun _ ↦ 0)) ∧
      ∃ xStar ∈ (Set.univ : Set (Fin 2)).pi (fun _ : Fin 2 ↦ Set.Icc (0 : ℝ) 1),
        IsNashEquilibriumOn (fun _ : Fin 2 ↦ Set.Icc (0 : ℝ) 1) dampedCoordinationPayoff xStar ∧
        Filter.Tendsto (simultaneousBRSeq dampedCoordinationBR (fun _ ↦ 0))
          Filter.atTop (𝓝 xStar) := by
  refine isSupermodularGameOn_dampedCoordinationPayoff.tendsto_simultaneousBR_of_unique
    (fun _ ↦ zero_le_one) (fun i ↦ ?_) dampedCoordinationBR
    (fun x hx i ↦ isBestResponseOn_dampedCoordinationBR hx i)
    (fun x hx _ z hz ↦ eq_dampedCoordinationBR_of_isBestResponseOn hx hz)
  change ContinuousOn (fun x : Fin 2 → ℝ ↦ x i * x (1 - i) - x i ^ 2 + x i / 2) _
  fun_prop

end DampedCoordinationWitness



/-! ### Ported core: Optimization/GameTheory/PotentialGame.lean -/

/-!
# Monderer–Shapley Potential Games and Finite Improvement Paths

This module develops Monderer and Shapley's theory of exact, weighted, and ordinal potential games
(`IsExactPotentialOn`, `IsExactPotential`, `IsWeightedPotentialOn`, `IsOrdinalPotentialOn`), their
hierarchy and constant-difference uniqueness (`IsExactPotentialOn.sub_eq_sub`), pure equilibrium
attainment at global potential maximizers and on compact strategy spaces
(`exists_isNashEquilibriumOn_of_isWeightedPotentialOn_compact`), strict better-response dynamics and
finite improvement path bounds (`BetterResponseStepOn`, `IsImprovementPathOn`,
`exists_isNashEquilibriumOn_of_isOrdinalPotentialOn_finite`), the Monderer–Shapley four-cycle
characterization (`exists_isExactPotentialOn_iff_fourCycle`), and the Cournot oligopoly potential
game (`cournotPayoff`, `cournotPotential`, `exists_cournot_isNashEquilibriumOn`) contrasted with
Matching Pennies.

## Main declarations

- `GameTheory.IsExactPotentialOn`, `GameTheory.IsExactPotential`,
  `GameTheory.IsWeightedPotentialOn`, `GameTheory.IsOrdinalPotentialOn`: exact, weighted, and
  ordinal potential predicates.
- `GameTheory.isWeightedPotentialOn_one_iff`, `GameTheory.IsExactPotentialOn.isOrdinalPotentialOn`,
  `GameTheory.IsWeightedPotentialOn.isOrdinalPotentialOn`,
  `GameTheory.IsExactPotentialOn.sub_eq_sub`: potential hierarchy and uniqueness up to a constant.
- `GameTheory.IsOrdinalPotentialOn.isNashEquilibriumOn_of_isMaxOn`,
  `GameTheory.IsWeightedPotentialOn.isNashEquilibriumOn_of_isMaxOn`,
  `GameTheory.exists_isNashEquilibriumOn_of_isWeightedPotentialOn_compact`: potential maximizers and
  existence on compact strategy spaces.
- `GameTheory.BetterResponseStepOn`, `GameTheory.IsImprovementPathOn`,
  `GameTheory.IsOrdinalPotentialOn.not_transGen_betterResponseStepOn_self`,
  `GameTheory.IsOrdinalPotentialOn.improvementPath_length_le_pred`,
  `GameTheory.exists_isNashEquilibriumOn_of_isOrdinalPotentialOn_finite`: strict better-response
  dynamics, cycle-freedom, path-length bounds, and finite equilibrium existence.
- `GameTheory.exists_isExactPotentialOn_iff_fourCycle`: Monderer–Shapley four-cycle
  characterization of exact potential games.
- `GameTheory.cournotPayoff`, `GameTheory.cournotPotential`,
  `GameTheory.isExactPotential_cournotPotential`, `GameTheory.exists_cournot_isNashEquilibriumOn`,
  `GameTheory.not_exists_isExactPotential_matchingPennies`,
  `GameTheory.not_exists_isOrdinalPotentialOn_matchingPennies`: Cournot oligopoly potential and
  Matching Pennies non-potentiality witnesses.
-/




section CoordinateInterpolation

variable {ι : Type*} {X : ι → Type*}

/-- Hybrid profile interpolating coordinatewise from anchor `a` to target `x` along an enumeration
`e : ι ≃ Fin n`: coordinates with `e j < m` take `x j` and remaining coordinates take `a j`. -/
private def hybridProfile {n : ℕ} (e : ι ≃ Fin n) (a x : ∀ j, X j) (m : ℕ) : ∀ j, X j :=
  fun j ↦ if (e j : ℕ) < m then x j else a j

private lemma hybridProfile_zero {n : ℕ} (e : ι ≃ Fin n) (a x : ∀ j, X j) :
    hybridProfile e a x 0 = a := by
  ext j; simp [hybridProfile]

private lemma hybridProfile_card {n : ℕ} (e : ι ≃ Fin n) (a x : ∀ j, X j) :
    hybridProfile e a x n = x := by
  ext j; simp [hybridProfile, (e j).isLt]

private lemma hybridProfile_mem {n : ℕ} {S : ∀ i, Set (X i)} (e : ι ≃ Fin n) {a x : ∀ j, X j}
    (ha : a ∈ Set.pi Set.univ S) (hx : x ∈ Set.pi Set.univ S) (m : ℕ) :
    hybridProfile e a x m ∈ Set.pi Set.univ S := by
  intro j _
  simp only [hybridProfile]
  split_ifs
  · exact hx j trivial
  · exact ha j trivial

private lemma hybridProfile_succ [DecidableEq ι] {n : ℕ} (e : ι ≃ Fin n) (a x : ∀ j, X j)
    (m : Fin n) :
    hybridProfile e a x ((m : ℕ) + 1) =
      Function.update (hybridProfile e a x m) (e.symm m) (x (e.symm m)) := by
  ext j
  by_cases hjm : j = e.symm m
  · subst hjm; simp [hybridProfile]
  · have he_ne : (e j : ℕ) ≠ (m : ℕ) := fun heq ↦
      hjm ((e.symm_apply_apply j).symm.trans (congr_arg e.symm (Fin.ext heq)))
    have hlt_iff : (e j : ℕ) < (m : ℕ) + 1 ↔ (e j : ℕ) < (m : ℕ) := by omega
    simp only [Function.update_of_ne hjm, hybridProfile, hlt_iff]

private lemma hybridProfile_update_eq_of_le [DecidableEq ι] {n : ℕ} (e : ι ≃ Fin n)
    (a x : ∀ j, X j) (i : ι) (yi : X i) {k : ℕ} (hk : k ≤ (e i : ℕ)) :
    hybridProfile e a (Function.update x i yi) k = hybridProfile e a x k := by
  ext j
  simp only [hybridProfile]
  split_ifs with hlt
  · exact Function.update_of_ne (fun hEq ↦ by subst hEq; omega) yi x
  · rfl

private lemma hybridProfile_update_eq_of_lt [DecidableEq ι] {n : ℕ} (e : ι ≃ Fin n)
    (a x : ∀ j, X j) (i : ι) (yi : X i) {k : ℕ} (hk : (e i : ℕ) < k) :
    hybridProfile e a (Function.update x i yi) k =
      Function.update (hybridProfile e a x k) i yi := by
  ext j
  by_cases hji : j = i
  · subst hji; simp [hybridProfile, hk]
  · simp [hybridProfile, Function.update_of_ne hji]

private lemma update_mem_univ_pi [DecidableEq ι] {S : ∀ i, Set (X i)} {x : ∀ j, X j}
    (hx : x ∈ Set.pi Set.univ S) {i : ι} {y : X i} (hy : y ∈ S i) :
    Function.update x i y ∈ Set.pi Set.univ S := by
  intro j _
  by_cases hji : j = i
  · subst hji; simpa only [Function.update_self] using hy
  · simpa only [Function.update_of_ne hji] using hx j trivial

end CoordinateInterpolation

section PotentialHierarchy

variable {ι : Type*} {X : ι → Type*} {β γ : Type*} [DecidableEq ι]

/-- Map $\Phi$ is an exact potential for payoff family $u$ on the constrained profile space
$\prod_i S_i$ if every unilateral deviation within $S_i$ changes $u_i$ and $\Phi$ by the same
additive group increment. -/
def IsExactPotentialOn [AddCommGroup β] (S : ∀ i, Set (X i))
    (u : ι → (∀ j, X j) → β) (Φ : (∀ j, X j) → β) : Prop :=
  ∀ x ∈ Set.pi Set.univ S, ∀ i, ∀ y ∈ S i,
    u i (Function.update x i y) - u i x = Φ (Function.update x i y) - Φ x

/-- Definitional equality for `IsExactPotentialOn`. -/
theorem isExactPotentialOn_def [AddCommGroup β] (S : ∀ i, Set (X i))
    (u : ι → (∀ j, X j) → β) (Φ : (∀ j, X j) → β) :
    IsExactPotentialOn S u Φ =
      (∀ x ∈ Set.pi Set.univ S, ∀ i, ∀ y ∈ S i,
        u i (Function.update x i y) - u i x = Φ (Function.update x i y) - Φ x) := rfl

/-- Logical characterization of `IsExactPotentialOn`. -/
@[grind =]
theorem isExactPotentialOn_iff [AddCommGroup β] {S : ∀ i, Set (X i)}
    {u : ι → (∀ j, X j) → β} {Φ : (∀ j, X j) → β} :
    IsExactPotentialOn S u Φ ↔
      ∀ x ∈ Set.pi Set.univ S, ∀ i, ∀ y ∈ S i,
        u i (Function.update x i y) - u i x = Φ (Function.update x i y) - Φ x := Iff.rfl

/-- Map $\Phi$ is an unconstrained exact potential for payoff family $u$ across the full ambient
profile space $\prod_j X_j$. -/
def IsExactPotential [AddCommGroup β] (u : ι → (∀ j, X j) → β) (Φ : (∀ j, X j) → β) : Prop :=
  ∀ (x : ∀ j, X j) (i : ι) (y : X i),
    u i (Function.update x i y) - u i x = Φ (Function.update x i y) - Φ x

/-- Definitional equality for `IsExactPotential`. -/
theorem isExactPotential_def [AddCommGroup β] (u : ι → (∀ j, X j) → β) (Φ : (∀ j, X j) → β) :
    IsExactPotential u Φ =
      (∀ (x : ∀ j, X j) (i : ι) (y : X i),
        u i (Function.update x i y) - u i x = Φ (Function.update x i y) - Φ x) := rfl

/-- Logical characterization of `IsExactPotential`. -/
@[simp, grind =]
theorem isExactPotential_iff [AddCommGroup β] {u : ι → (∀ j, X j) → β} {Φ : (∀ j, X j) → β} :
    IsExactPotential u Φ ↔
      ∀ (x : ∀ j, X j) (i : ι) (y : X i),
        u i (Function.update x i y) - u i x = Φ (Function.update x i y) - Φ x := Iff.rfl

/-- Constrained exact potentiality on `fun _ ↦ Set.univ` coincides with `IsExactPotential`. -/
@[simp]
theorem isExactPotentialOn_univ_iff [AddCommGroup β] {u : ι → (∀ j, X j) → β} {Φ : (∀ j, X j) → β} :
    IsExactPotentialOn (fun _ ↦ Set.univ) u Φ ↔ IsExactPotential u Φ := by
  simp only [isExactPotentialOn_iff, Set.pi_univ, Set.mem_univ, forall_const, isExactPotential_iff]

/-- Every ambient exact potential restricts to an exact potential on any feasible family $S$. -/
theorem IsExactPotential.isExactPotentialOn [AddCommGroup β]
    {u : ι → (∀ j, X j) → β} {Φ : (∀ j, X j) → β} (h : IsExactPotential u Φ)
    (S : ∀ i, Set (X i)) : IsExactPotentialOn S u Φ :=
  fun x _ i y _ ↦ h x i y

/-- Map $\Phi$ is a $w$-weighted potential for payoff family $u$ on $\prod_i S_i$ over a ring
$\beta$ if every unilateral deviation scales the potential increment by weight $w_i$. -/
def IsWeightedPotentialOn [Ring β] (S : ∀ i, Set (X i))
    (u : ι → (∀ j, X j) → β) (w : ι → β) (Φ : (∀ j, X j) → β) : Prop :=
  ∀ x ∈ Set.pi Set.univ S, ∀ i, ∀ y ∈ S i,
    u i (Function.update x i y) - u i x = w i * (Φ (Function.update x i y) - Φ x)

/-- Definitional equality for `IsWeightedPotentialOn`. -/
theorem isWeightedPotentialOn_def [Ring β] (S : ∀ i, Set (X i))
    (u : ι → (∀ j, X j) → β) (w : ι → β) (Φ : (∀ j, X j) → β) :
    IsWeightedPotentialOn S u w Φ =
      (∀ x ∈ Set.pi Set.univ S, ∀ i, ∀ y ∈ S i,
        u i (Function.update x i y) - u i x = w i * (Φ (Function.update x i y) - Φ x)) := rfl

/-- Logical characterization of `IsWeightedPotentialOn`. -/
@[grind =]
theorem isWeightedPotentialOn_iff [Ring β] {S : ∀ i, Set (X i)}
    {u : ι → (∀ j, X j) → β} {w : ι → β} {Φ : (∀ j, X j) → β} :
    IsWeightedPotentialOn S u w Φ ↔
      ∀ x ∈ Set.pi Set.univ S, ∀ i, ∀ y ∈ S i,
        u i (Function.update x i y) - u i x = w i * (Φ (Function.update x i y) - Φ x) := Iff.rfl

/-- Over any ring $\beta$, a map $\Phi$ is a unit-weighted potential (`w = fun _ ↦ 1`) on
$\prod_i S_i$ if and only if $\Phi$ is an exact potential on $\prod_i S_i$. -/
@[simp]
theorem isWeightedPotentialOn_one_iff [Ring β] {S : ∀ i, Set (X i)}
    {u : ι → (∀ j, X j) → β} {Φ : (∀ j, X j) → β} :
    IsWeightedPotentialOn S u (fun _ ↦ 1) Φ ↔ IsExactPotentialOn S u Φ := by
  simp only [isWeightedPotentialOn_iff, one_mul, isExactPotentialOn_iff]

/-- Every exact potential over a ring $\beta$ is a $1$-weighted potential. -/
theorem IsExactPotentialOn.isWeightedPotentialOn_one [Ring β]
    {S : ∀ i, Set (X i)} {u : ι → (∀ j, X j) → β} {Φ : (∀ j, X j) → β}
    (h : IsExactPotentialOn S u Φ) :
    IsWeightedPotentialOn S u (fun _ ↦ 1) Φ :=
  isWeightedPotentialOn_one_iff.mpr h

/-- Map $\Phi$ into a preordered set $\gamma$ is an ordinal potential for preordered payoffs $u$ on
$\prod_i S_i$ if strict unilateral payoff improvements coincide with strict potential increases. -/
def IsOrdinalPotentialOn [Preorder β] [Preorder γ] (S : ∀ i, Set (X i))
    (u : ι → (∀ j, X j) → β) (Φ : (∀ j, X j) → γ) : Prop :=
  ∀ x ∈ Set.pi Set.univ S, ∀ i, ∀ y ∈ S i,
    u i x < u i (Function.update x i y) ↔ Φ x < Φ (Function.update x i y)

/-- Definitional equality for `IsOrdinalPotentialOn`. -/
theorem isOrdinalPotentialOn_def [Preorder β] [Preorder γ]
    (S : ∀ i, Set (X i)) (u : ι → (∀ j, X j) → β) (Φ : (∀ j, X j) → γ) :
    IsOrdinalPotentialOn S u Φ =
      (∀ x ∈ Set.pi Set.univ S, ∀ i, ∀ y ∈ S i,
        u i x < u i (Function.update x i y) ↔ Φ x < Φ (Function.update x i y)) := rfl

/-- Logical characterization of `IsOrdinalPotentialOn`. -/
@[simp, grind =]
theorem isOrdinalPotentialOn_iff [Preorder β] [Preorder γ]
    {S : ∀ i, Set (X i)} {u : ι → (∀ j, X j) → β} {Φ : (∀ j, X j) → γ} :
    IsOrdinalPotentialOn S u Φ ↔
      ∀ x ∈ Set.pi Set.univ S, ∀ i, ∀ y ∈ S i,
        u i x < u i (Function.update x i y) ↔ Φ x < Φ (Function.update x i y) := Iff.rfl

/-- Over any ordered additive abelian group $\beta$, every exact potential on $\prod_i S_i$ is an
ordinal potential on $\prod_i S_i$. -/
theorem IsExactPotentialOn.isOrdinalPotentialOn [AddCommGroup β]
    [PartialOrder β] [IsOrderedAddMonoid β] {S : ∀ i, Set (X i)}
    {u : ι → (∀ j, X j) → β} {Φ : (∀ j, X j) → β} (h : IsExactPotentialOn S u Φ) :
    IsOrdinalPotentialOn S u Φ := by
  intro x hx i y hy
  rw [← sub_pos, h x hx i y hy, sub_pos]

/-- Over an ordered ring $\beta$ in which left multiplication by each weight $w_i$ preserves and
reflects strict positivity, every $w$-weighted potential on $\prod_i S_i$ is an ordinal potential
on $\prod_i S_i$. -/
theorem IsWeightedPotentialOn.isOrdinalPotentialOn_of_mul_pos_iff
    [Ring β] [PartialOrder β] [IsOrderedAddMonoid β] {S : ∀ i, Set (X i)}
    {u : ι → (∀ j, X j) → β} {w : ι → β} {Φ : (∀ j, X j) → β}
    (h : IsWeightedPotentialOn S u w Φ) (hw : ∀ i d, 0 < w i * d ↔ 0 < d) :
    IsOrdinalPotentialOn S u Φ := by
  intro x hx i y hy
  rw [← sub_pos, h x hx i y hy, hw i, sub_pos]

/-- Over a linearly ordered strictly ordered ring $\beta$, every $w$-weighted potential on
$\prod_i S_i$ with strictly positive weights $0 < w_i$ is an ordinal potential on $\prod_i S_i$. -/
theorem IsWeightedPotentialOn.isOrdinalPotentialOn [Ring β]
    [LinearOrder β] [IsStrictOrderedRing β] {S : ∀ i, Set (X i)}
    {u : ι → (∀ j, X j) → β} {w : ι → β} {Φ : (∀ j, X j) → β}
    (h : IsWeightedPotentialOn S u w Φ) (hw : ∀ i, 0 < w i) :
    IsOrdinalPotentialOn S u Φ :=
  h.isOrdinalPotentialOn_of_mul_pos_iff fun i _ ↦ mul_pos_iff_of_pos_left (hw i)

/-- Constant-difference uniqueness of exact potentials: on a finite player set $\iota$, any two
exact potentials $\Phi_1, \Phi_2$ for $u$ on $\prod_i S_i$ satisfy
$\Phi_1(x) - \Phi_2(x) = \Phi_1(y) - \Phi_2(y)$ for all feasible profiles $x, y \in \prod_i S_i$. -/
theorem IsExactPotentialOn.sub_eq_sub [Finite ι] [AddCommGroup β]
    {S : ∀ i, Set (X i)} {u : ι → (∀ j, X j) → β} {Φ₁ Φ₂ : (∀ j, X j) → β}
    (hΦ₁ : IsExactPotentialOn S u Φ₁) (hΦ₂ : IsExactPotentialOn S u Φ₂)
    {x y : ∀ j, X j} (hx : x ∈ Set.pi Set.univ S) (hy : y ∈ Set.pi Set.univ S) :
    Φ₁ x - Φ₂ x = Φ₁ y - Φ₂ y := by
  let _ : Fintype ι := Fintype.ofFinite ι
  let e : ι ≃ Fin (Fintype.card ι) := Fintype.equivFin ι
  have hstep : ∀ k ≤ Fintype.card ι,
      Φ₁ (hybridProfile e x y k) - Φ₂ (hybridProfile e x y k) = Φ₁ x - Φ₂ x := by
    intro k hk
    induction k with
    | zero => rw [hybridProfile_zero]
    | succ k ih =>
      let m : Fin (Fintype.card ι) := ⟨k, hk⟩
      have hz : hybridProfile e x y k ∈ Set.pi Set.univ S := hybridProfile_mem e hx hy k
      have hy_m : y (e.symm m) ∈ S (e.symm m) := hy (e.symm m) trivial
      have h1 := hΦ₁ (hybridProfile e x y k) hz (e.symm m) (y (e.symm m)) hy_m
      have h2 := hΦ₂ (hybridProfile e x y k) hz (e.symm m) (y (e.symm m)) hy_m
      have heq_inc :
          Φ₁ (hybridProfile e x y (k + 1)) - Φ₁ (hybridProfile e x y k) =
            Φ₂ (hybridProfile e x y (k + 1)) - Φ₂ (hybridProfile e x y k) := by
        change Φ₁ (hybridProfile e x y ((m : ℕ) + 1)) - Φ₁ (hybridProfile e x y m) =
          Φ₂ (hybridProfile e x y ((m : ℕ) + 1)) - Φ₂ (hybridProfile e x y m)
        rw [hybridProfile_succ, ← h1, h2]
      exact (sub_eq_sub_iff_sub_eq_sub.mp heq_inc).trans (ih (Nat.le_of_succ_le hk))
  have hcard := hstep (Fintype.card ι) le_rfl
  rw [hybridProfile_card] at hcard
  exact hcard.symm

/-- Unconstrained constant-difference uniqueness of exact potentials over a finite player set. -/
theorem IsExactPotential.sub_eq_sub [Finite ι] [AddCommGroup β]
    {u : ι → (∀ j, X j) → β} {Φ₁ Φ₂ : (∀ j, X j) → β}
    (hΦ₁ : IsExactPotential u Φ₁) (hΦ₂ : IsExactPotential u Φ₂) (x y : ∀ j, X j) :
    Φ₁ x - Φ₂ x = Φ₁ y - Φ₂ y :=
  (hΦ₁.isExactPotentialOn (fun _ ↦ Set.univ)).sub_eq_sub
    (hΦ₂.isExactPotentialOn (fun _ ↦ Set.univ)) (fun _ _ ↦ trivial) (fun _ _ ↦ trivial)

end PotentialHierarchy

section PotentialMaximizers

variable {ι : Type*} {X : ι → Type*} {β γ : Type*} [DecidableEq ι]

/-- Any global maximizer $x$ of an ordinal potential $\Phi$ on $\prod_i S_i$ is a constrained pure
Nash equilibrium when the payoff codomain $\beta$ is linearly ordered. -/
theorem IsOrdinalPotentialOn.isNashEquilibriumOn_of_isMaxOn
    [LinearOrder β] [Preorder γ] {S : ∀ i, Set (X i)} {u : ι → (∀ j, X j) → β}
    {Φ : (∀ j, X j) → γ} (hpot : IsOrdinalPotentialOn S u Φ) {x : ∀ j, X j}
    (hx : x ∈ Set.pi Set.univ S) (hmax : IsMaxOn Φ (Set.pi Set.univ S) x) :
    IsNashEquilibriumOn S u x := by
  rw [isNashEquilibriumOn_iff]
  refine ⟨fun i ↦ hx i trivial, fun i y hy ↦ ?_⟩
  have hle : Φ (Function.update x i y) ≤ Φ x :=
    isMaxOn_iff.mp hmax (Function.update x i y) (update_mem_univ_pi hx hy)
  exact not_lt.mp (mt (hpot x hx i y hy).mp (not_lt_of_ge hle))

/-- Any global maximizer $x$ of a $w$-weighted potential $\Phi$ on $\prod_i S_i$ over a partially
ordered ring $\beta$ with nonnegative weights $0 \le w_i$ is a constrained pure Nash equilibrium. -/
theorem IsWeightedPotentialOn.isNashEquilibriumOn_of_isMaxOn
    [Ring β] [PartialOrder β] [IsOrderedRing β] {S : ∀ i, Set (X i)}
    {u : ι → (∀ j, X j) → β} {w : ι → β} {Φ : (∀ j, X j) → β}
    (hpot : IsWeightedPotentialOn S u w Φ) (hw : ∀ i, 0 ≤ w i) {x : ∀ j, X j}
    (hx : x ∈ Set.pi Set.univ S) (hmax : IsMaxOn Φ (Set.pi Set.univ S) x) :
    IsNashEquilibriumOn S u x := by
  rw [isNashEquilibriumOn_iff]
  refine ⟨fun i ↦ hx i trivial, fun i y hy ↦ ?_⟩
  have hsub_le : Φ (Function.update x i y) - Φ x ≤ 0 :=
    sub_nonpos.mpr (isMaxOn_iff.mp hmax (Function.update x i y) (update_mem_univ_pi hx hy))
  have hu_sub : u i (Function.update x i y) - u i x ≤ 0 := by
    rw [hpot x hx i y hy]
    exact mul_nonpos_of_nonneg_of_nonpos (hw i) hsub_le
  exact sub_nonpos.mp hu_sub

/-- Any global maximizer $x$ of an exact potential $\Phi$ on $\prod_i S_i$ over an ordered additive
abelian group $\beta$ is a constrained pure Nash equilibrium. -/
theorem IsExactPotentialOn.isNashEquilibriumOn_of_isMaxOn
    [AddCommGroup β] [PartialOrder β] [IsOrderedAddMonoid β] {S : ∀ i, Set (X i)}
    {u : ι → (∀ j, X j) → β} {Φ : (∀ j, X j) → β} (hpot : IsExactPotentialOn S u Φ)
    {x : ∀ j, X j} (hx : x ∈ Set.pi Set.univ S) (hmax : IsMaxOn Φ (Set.pi Set.univ S) x) :
    IsNashEquilibriumOn S u x := by
  rw [isNashEquilibriumOn_iff]
  refine ⟨fun i ↦ hx i trivial, fun i y hy ↦ ?_⟩
  have hsub_le : Φ (Function.update x i y) - Φ x ≤ 0 :=
    sub_nonpos.mpr (isMaxOn_iff.mp hmax (Function.update x i y) (update_mem_univ_pi hx hy))
  exact sub_nonpos.mp (by rw [hpot x hx i y hy]; exact hsub_le)

/-- Pure Nash equilibrium existence for continuous weighted real potential games on nonempty compact
strategy spaces: $\Phi$ attains its global maximum on $\prod_i S_i$ at a constrained pure Nash
equilibrium. -/
theorem exists_isNashEquilibriumOn_of_isWeightedPotentialOn_compact
    [∀ i, TopologicalSpace (X i)] {S : ∀ i, Set (X i)} {u : ι → (∀ j, X j) → ℝ}
    {w : ι → ℝ} {Φ : (∀ j, X j) → ℝ} (hne : ∀ i, (S i).Nonempty) (hcomp : ∀ i, IsCompact (S i))
    (hw : ∀ i, 0 ≤ w i) (hpot : IsWeightedPotentialOn S u w Φ)
    (hcont : ContinuousOn Φ (Set.pi Set.univ S)) :
    ∃ x, IsNashEquilibriumOn S u x ∧ IsMaxOn Φ (Set.pi Set.univ S) x := by
  have hpi_ne : (Set.pi Set.univ S).Nonempty :=
    ⟨fun i ↦ (hne i).choose, fun i _ ↦ (hne i).choose_spec⟩
  obtain ⟨x, hx, hmax⟩ := (isCompact_univ_pi hcomp).exists_isMaxOn hpi_ne hcont
  exact ⟨x, hpot.isNashEquilibriumOn_of_isMaxOn hw hx hmax, hmax⟩

end PotentialMaximizers

section ImprovementDynamics

variable {ι : Type*} {X : ι → Type*} {β γ : Type*} [DecidableEq ι]

/-- Unilateral strict better-response step on $\prod_i S_i$: `BetterResponseStepOn S u x y` holds
when $x \in \prod_i S_i$ and some player $i$ switches to $z \in S_i$ so that
$y = (z, x_{-i})$ and $u_i(x) < u_i(y)$. -/
def BetterResponseStepOn [Preorder β] (S : ∀ i, Set (X i))
    (u : ι → (∀ j, X j) → β) (x y : ∀ j, X j) : Prop :=
  x ∈ Set.pi Set.univ S ∧ ∃ i, ∃ z ∈ S i, y = Function.update x i z ∧ u i x < u i y

/-- Definitional equality for `BetterResponseStepOn`. -/
theorem betterResponseStepOn_def [Preorder β] (S : ∀ i, Set (X i))
    (u : ι → (∀ j, X j) → β) (x y : ∀ j, X j) :
    BetterResponseStepOn S u x y =
      (x ∈ Set.pi Set.univ S ∧ ∃ i, ∃ z ∈ S i, y = Function.update x i z ∧ u i x < u i y) := rfl

/-- Logical characterization of `BetterResponseStepOn`. -/
@[simp, grind =]
theorem betterResponseStepOn_iff [Preorder β] {S : ∀ i, Set (X i)}
    {u : ι → (∀ j, X j) → β} {x y : ∀ j, X j} :
    BetterResponseStepOn S u x y ↔
      x ∈ Set.pi Set.univ S ∧ ∃ i, ∃ z ∈ S i, y = Function.update x i z ∧ u i x < u i y := Iff.rfl

/-- Source profile feasibility for `BetterResponseStepOn`. -/
theorem BetterResponseStepOn.left_mem [Preorder β] {S : ∀ i, Set (X i)}
    {u : ι → (∀ j, X j) → β} {x y : ∀ j, X j}
    (h : BetterResponseStepOn S u x y) : x ∈ Set.pi Set.univ S := h.1

/-- Target profile feasibility for `BetterResponseStepOn`. -/
theorem BetterResponseStepOn.right_mem [Preorder β]
    {S : ∀ i, Set (X i)} {u : ι → (∀ j, X j) → β} {x y : ∀ j, X j}
    (h : BetterResponseStepOn S u x y) : y ∈ Set.pi Set.univ S := by
  rcases h with ⟨hx, i, z, hz, rfl, -⟩
  exact update_mem_univ_pi hx hz

/-- When payoffs are linearly ordered, a feasible profile $x \in \prod_i S_i$ is a constrained Nash
equilibrium if and only if it admits no outgoing strict better-response step. -/
theorem isNashEquilibriumOn_iff_not_exists_betterResponseStepOn
    [LinearOrder β] {S : ∀ i, Set (X i)} {u : ι → (∀ j, X j) → β} {x : ∀ j, X j}
    (hx : x ∈ Set.pi Set.univ S) :
    IsNashEquilibriumOn S u x ↔ ¬ ∃ y, BetterResponseStepOn S u x y := by
  rw [isNashEquilibriumOn_iff]
  constructor
  · rintro ⟨-, hle⟩ ⟨_, _, i, z, hz, rfl, hlt⟩
    exact not_lt_of_ge (hle i z hz) hlt
  · intro hno
    refine ⟨fun i ↦ hx i trivial, fun i z hz ↦ le_of_not_gt fun hlt ↦ hno ?_⟩
    exact ⟨Function.update x i z, hx, i, z, hz, rfl, hlt⟩

/-- Finite improvement path $(x^{(0)}, \dots, x^{(m)})$ of length $m$ in $\prod_i S_i$: every
vertex belongs to $\prod_i S_i$ and each consecutive transition is a strict better-response step. -/
def IsImprovementPathOn [Preorder β] (S : ∀ i, Set (X i))
    (u : ι → (∀ j, X j) → β) {m : ℕ} (path : Fin (m + 1) → ∀ j, X j) : Prop :=
  (∀ k : Fin (m + 1), path k ∈ Set.pi Set.univ S) ∧
    ∀ k : Fin m, BetterResponseStepOn S u (path k.castSucc) (path k.succ)

/-- Definitional equality for `IsImprovementPathOn`. -/
theorem isImprovementPathOn_def [Preorder β] (S : ∀ i, Set (X i))
    (u : ι → (∀ j, X j) → β) {m : ℕ} (path : Fin (m + 1) → ∀ j, X j) :
    IsImprovementPathOn S u path =
      ((∀ k : Fin (m + 1), path k ∈ Set.pi Set.univ S) ∧
        ∀ k : Fin m, BetterResponseStepOn S u (path k.castSucc) (path k.succ)) := rfl

/-- Logical characterization of `IsImprovementPathOn`. -/
@[simp, grind =]
theorem isImprovementPathOn_iff [Preorder β] {S : ∀ i, Set (X i)}
    {u : ι → (∀ j, X j) → β} {m : ℕ} {path : Fin (m + 1) → ∀ j, X j} :
    IsImprovementPathOn S u path ↔
      (∀ k : Fin (m + 1), path k ∈ Set.pi Set.univ S) ∧
        ∀ k : Fin m, BetterResponseStepOn S u (path k.castSucc) (path k.succ) := Iff.rfl

/-- An ordinal potential increases strictly across every unilateral strict better-response step. -/
theorem IsOrdinalPotentialOn.lt_of_betterResponseStepOn
    [Preorder β] [Preorder γ] {S : ∀ i, Set (X i)} {u : ι → (∀ j, X j) → β}
    {Φ : (∀ j, X j) → γ} (hpot : IsOrdinalPotentialOn S u Φ) {x y : ∀ j, X j}
    (hstep : BetterResponseStepOn S u x y) : Φ x < Φ y := by
  rcases hstep with ⟨hx, i, z, hz, rfl, hlt⟩
  exact (hpot x hx i z hz).mp hlt

/-- An ordinal potential increases strictly across transitive `BetterResponseStepOn` paths. -/
theorem IsOrdinalPotentialOn.lt_of_transGen_betterResponseStepOn
    [Preorder β] [Preorder γ] {S : ∀ i, Set (X i)} {u : ι → (∀ j, X j) → β}
    {Φ : (∀ j, X j) → γ} (hpot : IsOrdinalPotentialOn S u Φ) {x y : ∀ j, X j}
    (htrans : Relation.TransGen (BetterResponseStepOn S u) x y) : Φ x < Φ y := by
  induction htrans with
  | single h => exact hpot.lt_of_betterResponseStepOn h
  | tail _ h ih => exact ih.trans (hpot.lt_of_betterResponseStepOn h)

/-- Irreflexivity of the transitive closure of `BetterResponseStepOn` in any ordinal potential game:
no nontrivial better-response cycle exists. -/
theorem IsOrdinalPotentialOn.not_transGen_betterResponseStepOn_self
    [Preorder β] [Preorder γ] {S : ∀ i, Set (X i)} {u : ι → (∀ j, X j) → β}
    {Φ : (∀ j, X j) → γ} (hpot : IsOrdinalPotentialOn S u Φ) (x : ∀ j, X j) :
    ¬ Relation.TransGen (BetterResponseStepOn S u) x x :=
  fun hcyc ↦ lt_irrefl (Φ x) (hpot.lt_of_transGen_betterResponseStepOn hcyc)

/-- Along any finite sequence of strict better-response steps, an ordinal potential is strictly
increasing in the step index. -/
theorem IsOrdinalPotentialOn.lt_of_betterResponseStepOn_path
    [Preorder β] [Preorder γ] {S : ∀ i, Set (X i)} {u : ι → (∀ j, X j) → β}
    {Φ : (∀ j, X j) → γ} (hpot : IsOrdinalPotentialOn S u Φ) {m : ℕ}
    {path : Fin (m + 1) → ∀ j, X j}
    (hstep : ∀ k : Fin m, BetterResponseStepOn S u (path k.castSucc) (path k.succ))
    {p q : Fin (m + 1)} (hpq : p < q) :
    Φ (path p) < Φ (path q) := by
  have haux : ∀ d (hq : (p : ℕ) + d + 1 < m + 1),
      Φ (path p) < Φ (path ⟨(p : ℕ) + d + 1, hq⟩) := by
    intro d
    induction d with
    | zero =>
      intro hq
      exact hpot.lt_of_betterResponseStepOn (hstep ⟨p, Nat.lt_of_succ_lt_succ hq⟩)
    | succ d ih =>
      intro hq
      exact (ih (by omega)).trans
        (hpot.lt_of_betterResponseStepOn (hstep ⟨(p : ℕ) + d + 1, Nat.lt_of_succ_lt_succ hq⟩))
  have hlt_nat : (p : ℕ) < (q : ℕ) := hpq
  have heq_q : q = ⟨(p : ℕ) + ((q : ℕ) - (p : ℕ) - 1) + 1, by omega⟩ := by
    ext; dsimp only; omega
  rw [heq_q]
  exact haux ((q : ℕ) - (p : ℕ) - 1) (by omega)

/-- No positive-length sequence of strict better-response steps in an ordinal potential game can
return to its starting profile. -/
theorem IsOrdinalPotentialOn.ne_of_betterResponseStepOn_path
    [Preorder β] [Preorder γ] {S : ∀ i, Set (X i)} {u : ι → (∀ j, X j) → β}
    {Φ : (∀ j, X j) → γ} (hpot : IsOrdinalPotentialOn S u Φ) {m : ℕ} (hm : 0 < m)
    {path : Fin (m + 1) → ∀ j, X j}
    (hstep : ∀ k : Fin m, BetterResponseStepOn S u (path k.castSucc) (path k.succ)) :
    path 0 ≠ path (Fin.last m) := by
  intro heq
  have hlt := hpot.lt_of_betterResponseStepOn_path hstep (p := 0) (q := Fin.last m) hm
  rw [heq] at hlt
  exact lt_irrefl _ hlt

/-- On a finite constrained profile space $\prod_i S_i$, every improvement path of an ordinal
potential game has strictly fewer steps than $|\prod_i S_i|$. -/
theorem IsOrdinalPotentialOn.improvementPath_length_lt
    [Preorder β] [Preorder γ] {S : ∀ i, Set (X i)} {u : ι → (∀ j, X j) → β}
    {Φ : (∀ j, X j) → γ} (hpot : IsOrdinalPotentialOn S u Φ)
    (hfin : (Set.pi Set.univ S).Finite) {m : ℕ} {path : Fin (m + 1) → ∀ j, X j}
    (hpath : IsImprovementPathOn S u path) :
    m < hfin.toFinset.card := by
  classical
  have hinj : Function.Injective path := by
    intro p q hpq
    rcases lt_trichotomy p q with hlt | rfl | hgt
    · exact (lt_irrefl _ (hpq ▸ hpot.lt_of_betterResponseStepOn_path hpath.2 hlt)).elim
    · rfl
    · exact (lt_irrefl _ (hpq ▸ hpot.lt_of_betterResponseStepOn_path hpath.2 hgt)).elim
  have hsub : Finset.univ.image path ⊆ hfin.toFinset := by
    intro z hz
    rcases Finset.mem_image.mp hz with ⟨k, -, rfl⟩
    exact hfin.mem_toFinset.mpr (hpath.1 k)
  have hcard : m + 1 ≤ hfin.toFinset.card := by
    calc
      m + 1 = (Finset.univ : Finset (Fin (m + 1))).card := (Finset.card_fin (m + 1)).symm
      _ = (Finset.univ.image path).card := (Finset.card_image_of_injective _ hinj).symm
      _ ≤ hfin.toFinset.card := Finset.card_le_card hsub
  omega

/-- On a finite constrained profile space $\prod_i S_i$, every improvement path of an ordinal
potential game has length $m \le |\prod_i S_i| - 1$ (with $1 \le |\prod_i S_i|$ witnessed by
`path 0`). -/
theorem IsOrdinalPotentialOn.improvementPath_length_le_pred
    [Preorder β] [Preorder γ] {S : ∀ i, Set (X i)} {u : ι → (∀ j, X j) → β}
    {Φ : (∀ j, X j) → γ} (hpot : IsOrdinalPotentialOn S u Φ)
    (hfin : (Set.pi Set.univ S).Finite) {m : ℕ} {path : Fin (m + 1) → ∀ j, X j}
    (hpath : IsImprovementPathOn S u path) :
    m ≤ hfin.toFinset.card - 1 := by
  have hlt := hpot.improvementPath_length_lt hfin hpath
  omega

/-- Every finite nonempty ordinal potential game with linearly ordered payoff and potential
codomains possesses a pure-strategy Nash equilibrium on $\prod_i S_i$. -/
theorem exists_isNashEquilibriumOn_of_isOrdinalPotentialOn_finite
    [LinearOrder β] [LinearOrder γ] {S : ∀ i, Set (X i)} {u : ι → (∀ j, X j) → β}
    {Φ : (∀ j, X j) → γ} (hfin : (Set.pi Set.univ S).Finite)
    (hne : (Set.pi Set.univ S).Nonempty) (hpot : IsOrdinalPotentialOn S u Φ) :
    ∃ x, IsNashEquilibriumOn S u x := by
  obtain ⟨x, hx_mem, hx_max⟩ :=
    Finset.exists_max_image hfin.toFinset Φ (hfin.toFinset_nonempty.mpr hne)
  exact ⟨x, hpot.isNashEquilibriumOn_of_isMaxOn (hfin.mem_toFinset.mp hx_mem)
    (isMaxOn_iff.mpr fun y hy ↦ hx_max y (hfin.mem_toFinset.mpr hy))⟩

end ImprovementDynamics

section MondererShapleyFourCycle

variable {ι : Type*} {X : ι → Type*} {β : Type*} [DecidableEq ι] [AddCommGroup β]

/-- Necessity of Monderer and Shapley's four-cycle path-independence identity for any exact
potential on $\prod_i S_i$. -/
theorem IsExactPotentialOn.fourCycle {S : ∀ i, Set (X i)}
    {u : ι → (∀ j, X j) → β} {Φ : (∀ j, X j) → β} (hΦ : IsExactPotentialOn S u Φ)
    {x : ∀ j, X j} (hx : x ∈ Set.pi Set.univ S) {i j : ι} (hij : i ≠ j)
    {yi : X i} (hyi : yi ∈ S i) {yj : X j} (hyj : yj ∈ S j) :
    (u i (Function.update x i yi) - u i x) +
        (u j (Function.update (Function.update x i yi) j yj) - u j (Function.update x i yi)) =
      (u j (Function.update x j yj) - u j x) +
        (u i (Function.update (Function.update x i yi) j yj) - u i (Function.update x j yj)) := by
  have h1 := hΦ x hx i yi hyi
  have h2 := hΦ (Function.update x i yi) (update_mem_univ_pi hx hyi) j yj hyj
  have h3 := hΦ x hx j yj hyj
  have h4 := hΦ (Function.update x j yj) (update_mem_univ_pi hx hyj) i yi hyi
  rw [← Function.update_comm hij yi yj x] at h4
  rw [h1, h2, h3, h4]
  abel

/-- Monderer–Shapley four-cycle characterization: over a finite player set $\iota$ with nonempty
feasible strategy sets $S_i$ and additive abelian group payoffs $\beta$, the game $u$ admits an
exact potential on $\prod_i S_i$ if and only if unilateral payoff increments commute around every
two-player four-cycle in $\prod_i S_i$. -/
theorem exists_isExactPotentialOn_iff_fourCycle [Finite ι]
    {S : ∀ i, Set (X i)} {u : ι → (∀ j, X j) → β} (hS : ∀ i, (S i).Nonempty) :
    (∃ Φ : (∀ j, X j) → β, IsExactPotentialOn S u Φ) ↔
      ∀ x ∈ Set.pi Set.univ S, ∀ i j : ι, i ≠ j → ∀ yi ∈ S i, ∀ yj ∈ S j,
        (u i (Function.update x i yi) - u i x) +
            (u j (Function.update (Function.update x i yi) j yj) -
              u j (Function.update x i yi)) =
          (u j (Function.update x j yj) - u j x) +
            (u i (Function.update (Function.update x i yi) j yj) -
              u i (Function.update x j yj)) := by
  constructor
  · rintro ⟨Φ, hΦ⟩ x hx i j hij yi hyi yj hyj
    exact hΦ.fourCycle hx hij hyi hyj
  · intro h4
    let _ : Fintype ι := Fintype.ofFinite ι
    let n := Fintype.card ι
    let e : ι ≃ Fin n := Fintype.equivFin ι
    let a : ∀ k, X k := fun k ↦ (hS k).choose
    have ha : a ∈ Set.pi Set.univ S := fun k _ ↦ (hS k).choose_spec
    let Φ : (∀ k, X k) → β := fun z ↦
      ∑ m : Fin n,
        (u (e.symm m) (hybridProfile e a z ((m : ℕ) + 1)) -
          u (e.symm m) (hybridProfile e a z m))
    refine ⟨Φ, fun x hx i yi hyi ↦ ?_⟩
    let x' := Function.update x i yi
    let h := hybridProfile e a x
    let h' := hybridProfile e a x'
    let p : Fin n := e i
    let Δ : ℕ → β := fun k ↦ u i (h' k) - u i (h k)
    have hΔ_le : ∀ k ≤ (p : ℕ), Δ k = 0 := fun k hk ↦ by
      simp only [Δ, h', h, x', hybridProfile_update_eq_of_le e a x i yi hk, sub_self]
    have hterm : ∀ m : Fin n,
        (u (e.symm m) (h' ((m : ℕ) + 1)) - u (e.symm m) (h' m)) -
          (u (e.symm m) (h ((m : ℕ) + 1)) - u (e.symm m) (h m)) =
          Δ ((m : ℕ) + 1) - Δ m := by
      intro m
      rcases lt_trichotomy (m : ℕ) (p : ℕ) with hlt | heq | hgt
      · have hle1 : (m : ℕ) + 1 ≤ (p : ℕ) := hlt
        have hle0 : (m : ℕ) ≤ (p : ℕ) := Nat.le_of_lt hlt
        rw [hΔ_le ((m : ℕ) + 1) hle1, hΔ_le m hle0]
        simp only [h', h, x', hybridProfile_update_eq_of_le e a x i yi hle1,
          hybridProfile_update_eq_of_le e a x i yi hle0, sub_self]
      · have hm_eq_p : m = p := Fin.ext heq
        subst hm_eq_p
        have hei : e.symm p = i := e.symm_apply_apply i
        have hp_eq : h' p = h p := hybridProfile_update_eq_of_le e a x i yi le_rfl
        rw [hei, hΔ_le p le_rfl, sub_zero, hp_eq]
        dsimp only [Δ]
        abel
      · let jm := e.symm m
        have hij : i ≠ jm := fun hEq ↦ by
          have hp_eq : p = m := (congr_arg e hEq).trans (e.apply_symm_apply m)
          have : (p : ℕ) = (m : ℕ) := congr_arg Fin.val hp_eq
          omega
        have hw : h m ∈ Set.pi Set.univ S := hybridProfile_mem e ha hx m
        have h_wi : Function.update (h m) i yi = h' m :=
          (hybridProfile_update_eq_of_lt e a x i yi hgt).symm
        have h_wj : Function.update (h m) jm (x jm) = h ((m : ℕ) + 1) :=
          (hybridProfile_succ e a x m).symm
        have h_wij : Function.update (Function.update (h m) i yi) jm (x jm) = h' ((m : ℕ) + 1) := by
          rw [h_wi, ← Function.update_of_ne hij.symm yi x]
          exact (hybridProfile_succ e a x' m).symm
        have hcycle := h4 (h m) hw i jm hij yi hyi (x jm) (hx jm trivial)
        rw [h_wij, h_wi, h_wj] at hcycle
        dsimp only [Δ, jm] at hcycle ⊢
        calc
          (u (e.symm m) (h' ((m : ℕ) + 1)) - u (e.symm m) (h' m)) -
              (u (e.symm m) (h ((m : ℕ) + 1)) - u (e.symm m) (h m))
            = ((u i (h' m) - u i (h m)) +
                (u (e.symm m) (h' ((m : ℕ) + 1)) - u (e.symm m) (h' m))) -
              (u i (h' m) - u i (h m)) -
              (u (e.symm m) (h ((m : ℕ) + 1)) - u (e.symm m) (h m)) := by abel
          _ = ((u (e.symm m) (h ((m : ℕ) + 1)) - u (e.symm m) (h m)) +
                (u i (h' ((m : ℕ) + 1)) - u i (h ((m : ℕ) + 1)))) -
              (u i (h' m) - u i (h m)) -
              (u (e.symm m) (h ((m : ℕ) + 1)) - u (e.symm m) (h m)) := by rw [hcycle]
          _ = (u i (h' ((m : ℕ) + 1)) - u i (h ((m : ℕ) + 1))) -
              (u i (h' m) - u i (h m)) := by abel
    have hsum : Φ x' - Φ x = u i x' - u i x := by
      change (∑ m : Fin n, (u (e.symm m) (h' ((m : ℕ) + 1)) - u (e.symm m) (h' m))) -
        (∑ m : Fin n, (u (e.symm m) (h ((m : ℕ) + 1)) - u (e.symm m) (h m))) = u i x' - u i x
      simp only [← Finset.sum_sub_distrib, hterm]
      rw [Fin.sum_univ_eq_sum_range (fun k ↦ Δ (k + 1) - Δ k) n, Finset.sum_range_sub,
        hΔ_le 0 (Nat.zero_le _), sub_zero]
      simp only [Δ, h', h, n, hybridProfile_card]
    exact hsum.symm

/-- Unconstrained Monderer–Shapley four-cycle characterization of exact potential games over finite
player sets with nonempty strategy types. -/
theorem exists_isExactPotential_iff_fourCycle [Finite ι] [∀ i, Nonempty (X i)]
    {u : ι → (∀ j, X j) → β} :
    (∃ Φ : (∀ j, X j) → β, IsExactPotential u Φ) ↔
      ∀ (x : ∀ j, X j) (i j : ι), i ≠ j → ∀ (yi : X i) (yj : X j),
        (u i (Function.update x i yi) - u i x) +
            (u j (Function.update (Function.update x i yi) j yj) -
              u j (Function.update x i yi)) =
          (u j (Function.update x j yj) - u j x) +
            (u i (Function.update (Function.update x i yi) j yj) -
              u i (Function.update x j yj)) := by
  have hS : ∀ i, (Set.univ : Set (X i)).Nonempty := fun _ ↦ Set.univ_nonempty
  have hiff := exists_isExactPotentialOn_iff_fourCycle (S := fun _ ↦ Set.univ) (u := u) hS
  simpa only [isExactPotentialOn_univ_iff, Set.pi_univ, Set.mem_univ, forall_const] using hiff

end MondererShapleyFourCycle

section CournotModel

variable {ι : Type*} [Fintype ι]

/-- Linear-demand Cournot oligopoly payoff for firm $i$:
$u_i(x) = x_i(P_0 - b \sum_j x_j) - c_i(x_i)$. -/
noncomputable def cournotPayoff (P₀ b : ℝ) (c : ι → ℝ → ℝ) (i : ι) (x : ι → ℝ) : ℝ :=
  x i * (P₀ - b * ∑ j, x j) - c i (x i)

/-- Definitional equality for `cournotPayoff`. -/
theorem cournotPayoff_def (P₀ b : ℝ) (c : ι → ℝ → ℝ) :
    cournotPayoff P₀ b c = fun i x ↦ x i * (P₀ - b * ∑ j, x j) - c i (x i) := rfl

/-- Pointwise evaluation of `cournotPayoff`. -/
@[simp, grind =]
theorem cournotPayoff_apply (P₀ b : ℝ) (c : ι → ℝ → ℝ) (i : ι) (x : ι → ℝ) :
    cournotPayoff P₀ b c i x = x i * (P₀ - b * ∑ j, x j) - c i (x i) := rfl

/-- Symmetric Monderer–Shapley exact potential for the linear-demand Cournot oligopoly:
$\Phi_{\mathrm{C}}(x) = P_0 \sum_j x_j - \frac{b}{2}((\sum_j x_j)^2 + \sum_j x_j^2) -
\sum_j c_j(x_j)$. -/
noncomputable def cournotPotential (P₀ b : ℝ) (c : ι → ℝ → ℝ) (x : ι → ℝ) : ℝ :=
  P₀ * (∑ j, x j) - (b / 2) * ((∑ j, x j) ^ 2 + ∑ j, x j ^ 2) - ∑ j, c j (x j)

/-- Definitional equality for `cournotPotential`. -/
theorem cournotPotential_def (P₀ b : ℝ) (c : ι → ℝ → ℝ) : cournotPotential P₀ b c =
      fun x ↦ P₀ * (∑ j, x j) - (b / 2) * ((∑ j, x j) ^ 2 + ∑ j, x j ^ 2) - ∑ j, c j (x j) := rfl

/-- Pointwise evaluation of `cournotPotential`. -/
@[simp, grind =]
theorem cournotPotential_apply (P₀ b : ℝ) (c : ι → ℝ → ℝ) (x : ι → ℝ) : cournotPotential P₀ b c x =
      P₀ * (∑ j, x j) - (b / 2) * ((∑ j, x j) ^ 2 + ∑ j, x j ^ 2) - ∑ j, c j (x j) := rfl

private lemma sum_comp_update_eq_add_erase {α M : Type*} [DecidableEq ι]
    [AddCommMonoid M] (g : ι → α → M) (x : ι → α) (i : ι) (y : α) :
    ∑ j, g j (Function.update x i y j) =
      g i y + ∑ j ∈ Finset.univ.erase i, g j (x j) := by
  rw [← Finset.add_sum_erase Finset.univ (fun j ↦ g j (Function.update x i y j))
    (Finset.mem_univ i)]
  congr 1
  · simp
  · refine Finset.sum_congr rfl fun j hj ↦ ?_
    simp [Function.update_of_ne (Finset.ne_of_mem_erase hj)]

/-- `cournotPotential P₀ b c` is an ambient exact potential for `cournotPayoff P₀ b c` on
$\iota \to \mathbb{R}$ for arbitrary cost functions $c_i : \mathbb{R} \to \mathbb{R}$. -/
theorem isExactPotential_cournotPotential [DecidableEq ι] (P₀ b : ℝ) (c : ι → ℝ → ℝ) :
    IsExactPotential (cournotPayoff P₀ b c) (cournotPotential P₀ b c) := by
  intro x i y
  have hsum_x : ∑ j, x j = x i + ∑ j ∈ Finset.univ.erase i, x j :=
    (Finset.add_sum_erase Finset.univ x (Finset.mem_univ i)).symm
  have hsq_x : ∑ j, x j ^ 2 = x i ^ 2 + ∑ j ∈ Finset.univ.erase i, x j ^ 2 :=
    (Finset.add_sum_erase Finset.univ (fun j ↦ x j ^ 2) (Finset.mem_univ i)).symm
  have hc_x : ∑ j, c j (x j) = c i (x i) + ∑ j ∈ Finset.univ.erase i, c j (x j) :=
    (Finset.add_sum_erase Finset.univ (fun j ↦ c j (x j)) (Finset.mem_univ i)).symm
  simp only [cournotPayoff_apply, cournotPotential_apply, Function.update_self,
    sum_comp_update_eq_add_erase (fun _ q ↦ q) x i y,
    sum_comp_update_eq_add_erase (fun _ q ↦ q ^ 2) x i y,
    sum_comp_update_eq_add_erase c x i y, hsum_x, hsq_x, hc_x]
  ring

/-- `cournotPotential P₀ b c` is a constrained exact potential for `cournotPayoff P₀ b c` on any
feasible strategy family $S$. -/
theorem isExactPotentialOn_cournotPotential [DecidableEq ι] (P₀ b : ℝ) (c : ι → ℝ → ℝ)
    (S : ι → Set ℝ) :
    IsExactPotentialOn S (cournotPayoff P₀ b c) (cournotPotential P₀ b c) :=
  (isExactPotential_cournotPotential P₀ b c).isExactPotentialOn S

/-- Pure Cournot–Nash equilibrium existence: on compact capacity intervals $[0, M_i]$ ($0 \le M_i$),
if each firm's cost function $c_i$ is continuous on $[0, M_i]$, then the linear-demand Cournot
oligopoly possesses at least one pure-strategy Nash equilibrium. -/
theorem exists_cournot_isNashEquilibriumOn [DecidableEq ι] (P₀ b : ℝ)
    {c : ι → ℝ → ℝ} {M : ι → ℝ} (hM : ∀ i, 0 ≤ M i)
    (hc : ∀ i, ContinuousOn (c i) (Set.Icc 0 (M i))) :
    ∃ x, IsNashEquilibriumOn (fun i ↦ Set.Icc 0 (M i)) (cournotPayoff P₀ b c) x := by
  let S : ι → Set ℝ := fun i ↦ Set.Icc 0 (M i)
  have hne : ∀ i, (S i).Nonempty := fun i ↦ Set.nonempty_Icc.mpr (hM i)
  have hcomp : ∀ i, IsCompact (S i) := fun _ ↦ isCompact_Icc
  have hfin_sum (f : ι → (ι → ℝ) → ℝ) (hf : ∀ j, ContinuousOn (f j) (Set.pi Set.univ S)) :
      ContinuousOn (fun x : ι → ℝ ↦ ∑ j, f j x) (Set.pi Set.univ S) := by
    classical
    suffices ∀ t : Finset ι, ContinuousOn (fun x : ι → ℝ ↦ ∑ j ∈ t, f j x) (Set.pi Set.univ S) from
      this Finset.univ
    intro t; induction t using Finset.induction with
    | empty => simpa only [Finset.sum_empty] using continuousOn_const
    | insert j t hjt ih => simp_rw [Finset.sum_insert hjt]; exact (hf j).add ih
  have hsum_cont : ContinuousOn (fun x : ι → ℝ ↦ ∑ j, x j) (Set.pi Set.univ S) :=
    hfin_sum (fun j x ↦ x j) fun j ↦ (continuous_apply j).continuousOn
  have hsq_cont : ContinuousOn (fun x : ι → ℝ ↦ ∑ j, x j ^ 2) (Set.pi Set.univ S) :=
    hfin_sum (fun j x ↦ x j ^ 2) fun j ↦ ((continuous_apply j).pow 2).continuousOn
  have hcost_cont : ContinuousOn (fun x : ι → ℝ ↦ ∑ j, c j (x j)) (Set.pi Set.univ S) :=
    hfin_sum (fun j x ↦ c j (x j)) fun j ↦
      (hc j).comp (continuous_apply j).continuousOn
        (fun x (hx : x ∈ Set.pi Set.univ S) ↦ hx j trivial)
  have hpot_cont : ContinuousOn (cournotPotential P₀ b c) (Set.pi Set.univ S) :=
    ((continuousOn_const.mul hsum_cont).sub
      (continuousOn_const.mul ((hsum_cont.pow 2).add hsq_cont))).sub hcost_cont
  have hpot : IsWeightedPotentialOn S (cournotPayoff P₀ b c) (fun _ ↦ 1)
      (cournotPotential P₀ b c) :=
    (isExactPotentialOn_cournotPotential P₀ b c S).isWeightedPotentialOn_one
  obtain ⟨x, hx, -⟩ := exists_isNashEquilibriumOn_of_isWeightedPotentialOn_compact hne hcomp
    (fun _ ↦ zero_le_one) hpot hpot_cont
  exact ⟨x, hx⟩

end CournotModel

section PotentialGameWitnesses

/-- Matching Pennies violates the Monderer–Shapley four-cycle identity at $(0, 0)$ with players
$0 \ne 1$ and deviations $y_0 = y_1 = 1$ (yielding $-4 \ne 4$). -/
theorem not_fourCycle_matchingPennies :
    ¬ ∀ (x : Fin 2 → Fin 2) (i j : Fin 2), i ≠ j → ∀ (yi yj : Fin 2),
      (matchingPenniesPayoff i (Function.update x i yi) - matchingPenniesPayoff i x) +
          (matchingPenniesPayoff j (Function.update (Function.update x i yi) j yj) -
            matchingPenniesPayoff j (Function.update x i yi)) =
        (matchingPenniesPayoff j (Function.update x j yj) - matchingPenniesPayoff j x) +
          (matchingPenniesPayoff i (Function.update (Function.update x i yi) j yj) -
            matchingPenniesPayoff i (Function.update x j yj)) := by
  intro h4
  have h := h4 (fun _ ↦ 0) 0 1 (by decide) 1 1
  simp only [matchingPenniesPayoff_zero, matchingPenniesPayoff_one, Function.update_self,
    Function.update_of_ne (by decide : (1 : Fin 2) ≠ 0),
    Function.update_of_ne (by decide : (0 : Fin 2) ≠ 1),
    one_ne_zero, zero_ne_one, ↓reduceIte] at h
  norm_num at h

/-- Matching Pennies admits no constrained exact potential on `Set.univ`. -/
theorem not_exists_isExactPotentialOn_matchingPennies : ¬ ∃ Φ : (Fin 2 → Fin 2) → ℝ,
      IsExactPotentialOn (fun _ ↦ Set.univ) matchingPenniesPayoff Φ := by
  rintro ⟨Φ, hΦ⟩
  exact not_fourCycle_matchingPennies fun x i j hij yi yj ↦
    hΦ.fourCycle (fun _ _ ↦ trivial) hij trivial trivial

/-- Matching Pennies admits no ambient exact potential over $\mathbb{R}$. -/
theorem not_exists_isExactPotential_matchingPennies :
    ¬ ∃ Φ : (Fin 2 → Fin 2) → ℝ, IsExactPotential matchingPenniesPayoff Φ := by
  rintro ⟨Φ, hΦ⟩
  exact not_exists_isExactPotentialOn_matchingPennies
    ⟨Φ, hΦ.isExactPotentialOn (fun _ ↦ Set.univ)⟩

/-- Four-step strict better-response cycle $(0, 0) \to (0, 1) \to (1, 1) \to (1, 0) \to (0, 0)$ in
Matching Pennies. -/
theorem transGen_betterResponseStepOn_matchingPennies_zero :
    Relation.TransGen (BetterResponseStepOn (fun _ ↦ Set.univ) matchingPenniesPayoff)
      (fun _ ↦ 0) (fun _ ↦ 0) := by
  let x₀ : Fin 2 → Fin 2 := fun _ ↦ 0
  let x₁ : Fin 2 → Fin 2 := Function.update x₀ 1 1
  let x₂ : Fin 2 → Fin 2 := Function.update x₁ 0 1
  let x₃ : Fin 2 → Fin 2 := Function.update x₂ 1 0
  have hs01 : BetterResponseStepOn (fun _ ↦ Set.univ) matchingPenniesPayoff x₀ x₁ :=
    ⟨fun _ _ ↦ trivial, 1, 1, trivial, rfl, by simp [x₀, x₁]⟩
  have hs12 : BetterResponseStepOn (fun _ ↦ Set.univ) matchingPenniesPayoff x₁ x₂ :=
    ⟨fun _ _ ↦ trivial, 0, 1, trivial, rfl, by simp [x₀, x₁, x₂]⟩
  have hs23 : BetterResponseStepOn (fun _ ↦ Set.univ) matchingPenniesPayoff x₂ x₃ :=
    ⟨fun _ _ ↦ trivial, 1, 0, trivial, rfl, by simp [x₁, x₂, x₃]⟩
  have hx30 : Function.update x₃ 0 0 = x₀ := by ext i; fin_cases i <;> simp [x₀, x₃]
  have hs30 : BetterResponseStepOn (fun _ ↦ Set.univ) matchingPenniesPayoff x₃ x₀ :=
    ⟨fun _ _ ↦ trivial, 0, 0, trivial, hx30.symm, by simp [x₀, x₂, x₃]⟩
  exact (((Relation.TransGen.single hs01).tail hs12).tail hs23).tail hs30

/-- Matching Pennies admits no ordinal potential on `Set.univ` into any preorder $\gamma$. -/
theorem not_exists_isOrdinalPotentialOn_matchingPennies {γ : Type*} [Preorder γ] :
    ¬ ∃ Φ : (Fin 2 → Fin 2) → γ,
      IsOrdinalPotentialOn (fun _ ↦ Set.univ) matchingPenniesPayoff Φ := by
  rintro ⟨Φ, hΦ⟩
  exact hΦ.not_transGen_betterResponseStepOn_self (fun _ ↦ 0)
    transGen_betterResponseStepOn_matchingPennies_zero

/-- Matching Pennies admits no positively weighted potential on `Set.univ` over $\mathbb{R}$. -/
theorem not_exists_isWeightedPotentialOn_matchingPennies :
    ¬ ∃ (w : Fin 2 → ℝ) (Φ : (Fin 2 → Fin 2) → ℝ),
      (∀ i, 0 < w i) ∧ IsWeightedPotentialOn (fun _ ↦ Set.univ) matchingPenniesPayoff w Φ := by
  rintro ⟨w, Φ, hw, hΦ⟩
  exact not_exists_isOrdinalPotentialOn_matchingPennies ⟨Φ, hΦ.isOrdinalPotentialOn hw⟩

/-- Nontrivial positive witness for `IsExactPotentialOn` via a two-firm Cournot oligopoly. -/
theorem exists_nontrivial_isExactPotentialOn :
    ∃ (n : ℕ) (S : Fin n → Set ℝ) (u : Fin n → (Fin n → ℝ) → ℝ) (Φ : (Fin n → ℝ) → ℝ),
      Nontrivial (Fin n) ∧ IsExactPotentialOn S u Φ :=
  ⟨2, fun _ ↦ Set.Icc 0 1, cournotPayoff 4 1 (fun _ q ↦ q),
    cournotPotential 4 1 (fun _ q ↦ q), inferInstance,
    isExactPotentialOn_cournotPotential 4 1 (fun _ q ↦ q) (fun _ ↦ Set.Icc 0 1)⟩

/-- Nontrivial negative witness for `IsExactPotentialOn` on binary two-player spaces. -/
theorem exists_nontrivial_not_isExactPotentialOn :
    ∃ (n m : ℕ) (S : Fin n → Set (Fin m)) (u : Fin n → (Fin n → Fin m) → ℝ)
      (Φ : (Fin n → Fin m) → ℝ),
      Nontrivial (Fin n) ∧ Nontrivial (Fin m) ∧ ¬ IsExactPotentialOn S u Φ :=
  ⟨2, 2, fun _ ↦ Set.univ, matchingPenniesPayoff, fun _ ↦ 0, inferInstance, inferInstance,
    fun h ↦ not_exists_isExactPotentialOn_matchingPennies ⟨fun _ ↦ 0, h⟩⟩

/-- Strict separation witness between `IsWeightedPotentialOn` and `IsExactPotentialOn` on nontrivial
player and strategy spaces: asymmetric coordination $u_0(x) = x_0 x_1$, $u_1(x) = 2 x_0 x_1$ admits
the positively weighted potential $\Phi(x) = x_0 x_1$ with weights $(1, 2)$ yet admits no exact
potential. -/
theorem exists_nontrivial_isWeightedPotentialOn_not_exists_isExactPotentialOn :
    ∃ (n : ℕ) (S : Fin n → Set ℝ) (u : Fin n → (Fin n → ℝ) → ℝ) (w : Fin n → ℝ)
      (Φ : (Fin n → ℝ) → ℝ),
      Nontrivial (Fin n) ∧ (∀ i, 0 < w i) ∧ IsWeightedPotentialOn S u w Φ ∧
        ¬ ∃ Ψ, IsExactPotentialOn S u Ψ := by
  let u : Fin 2 → (Fin 2 → ℝ) → ℝ := fun i x ↦ (if i = 0 then 1 else 2) * (x 0 * x 1)
  let w : Fin 2 → ℝ := fun i ↦ if i = 0 then 1 else 2
  let Φ : (Fin 2 → ℝ) → ℝ := fun x ↦ x 0 * x 1
  refine ⟨2, fun _ ↦ Set.univ, u, w, Φ, inferInstance, ?_, ?_, ?_⟩
  · intro i; fin_cases i <;> norm_num [w]
  · intro x _ i y _
    fin_cases i
    · simp only [Fin.zero_eta, u, w, Φ, ↓reduceIte, Function.update_self,
        Function.update_of_ne (by decide : (1 : Fin 2) ≠ 0)]; ring
    · simp only [Fin.mk_one, u, w, Φ, one_ne_zero, ↓reduceIte, Function.update_self,
        Function.update_of_ne (by decide : (0 : Fin 2) ≠ 1)]; ring
  · rintro ⟨Ψ, hΨ⟩
    have h4 := hΨ.fourCycle (x := fun _ ↦ 0) (fun _ _ ↦ trivial) (i := 0) (j := 1) (by decide)
      (yi := 1) trivial (yj := 1) trivial
    simp only [u, ↓reduceIte, one_ne_zero, Function.update_self,
      Function.update_of_ne (by decide : (1 : Fin 2) ≠ 0),
      Function.update_of_ne (by decide : (0 : Fin 2) ≠ 1)] at h4
    norm_num at h4

/-- Nontrivial negative witness for `IsWeightedPotentialOn` with positive weights on binary
two-player spaces. -/
theorem exists_nontrivial_not_isWeightedPotentialOn :
    ∃ (n m : ℕ) (S : Fin n → Set (Fin m)) (u : Fin n → (Fin n → Fin m) → ℝ)
      (w : Fin n → ℝ) (Φ : (Fin n → Fin m) → ℝ),
      Nontrivial (Fin n) ∧ Nontrivial (Fin m) ∧ (∀ i, 0 < w i) ∧
        ¬ IsWeightedPotentialOn S u w Φ :=
  ⟨2, 2, fun _ ↦ Set.univ, matchingPenniesPayoff, fun _ ↦ 1, fun _ ↦ 0, inferInstance,
    inferInstance, fun _ ↦ one_pos,
    fun h ↦ not_exists_isWeightedPotentialOn_matchingPennies
      ⟨fun _ ↦ 1, fun _ ↦ 0, fun _ ↦ one_pos, h⟩⟩

/-- Nontrivial positive witness for `IsOrdinalPotentialOn` on two-player real spaces. -/
theorem exists_nontrivial_isOrdinalPotentialOn :
    ∃ (n : ℕ) (S : Fin n → Set ℝ) (u : Fin n → (Fin n → ℝ) → ℝ) (Φ : (Fin n → ℝ) → ℝ),
      Nontrivial (Fin n) ∧ IsOrdinalPotentialOn S u Φ :=
  ⟨2, fun _ ↦ Set.Icc 0 1, cournotPayoff 4 1 (fun _ q ↦ q),
    cournotPotential 4 1 (fun _ q ↦ q), inferInstance,
    (isExactPotentialOn_cournotPotential 4 1 (fun _ q ↦ q)
      (fun _ ↦ Set.Icc 0 1)).isOrdinalPotentialOn⟩

/-- Nontrivial negative witness for `IsOrdinalPotentialOn` on binary two-player spaces. -/
theorem exists_nontrivial_not_isOrdinalPotentialOn :
    ∃ (n m : ℕ) (S : Fin n → Set (Fin m)) (u : Fin n → (Fin n → Fin m) → ℝ)
      (Φ : (Fin n → Fin m) → ℝ),
      Nontrivial (Fin n) ∧ Nontrivial (Fin m) ∧ ¬ IsOrdinalPotentialOn S u Φ :=
  ⟨2, 2, fun _ ↦ Set.univ, matchingPenniesPayoff, fun _ ↦ 0, inferInstance, inferInstance,
    fun h ↦ not_exists_isOrdinalPotentialOn_matchingPennies ⟨fun _ ↦ 0, h⟩⟩

/-- Nontrivial positive witness for `BetterResponseStepOn` on binary two-player spaces. -/
theorem exists_nontrivial_betterResponseStepOn :
    ∃ (n m : ℕ) (S : Fin n → Set (Fin m)) (u : Fin n → (Fin n → Fin m) → ℝ)
      (x y : Fin n → Fin m),
      Nontrivial (Fin n) ∧ Nontrivial (Fin m) ∧ BetterResponseStepOn S u x y :=
  ⟨2, 2, fun _ ↦ Set.univ, matchingPenniesPayoff, fun _ ↦ 0,
    Function.update (fun _ : Fin 2 ↦ (0 : Fin 2)) 1 1, inferInstance, inferInstance,
    fun _ _ ↦ trivial, 1, 1, trivial, rfl, by simp⟩

/-- Nontrivial negative witness for `BetterResponseStepOn`: at the mutual-defection equilibrium of
the Prisoner's Dilemma, no strict better-response step exists. -/
theorem exists_nontrivial_not_betterResponseStepOn :
    ∃ (n m : ℕ) (S : Fin n → Set (Fin m)) (u : Fin n → (Fin n → Fin m) → ℝ)
      (x y : Fin n → Fin m),
      Nontrivial (Fin n) ∧ Nontrivial (Fin m) ∧ x ∈ Set.pi Set.univ S ∧
        y ∈ Set.pi Set.univ S ∧ ¬ BetterResponseStepOn S u x y := by
  refine ⟨2, 2, fun _ ↦ Set.univ, prisonersDilemmaPayoff, fun _ ↦ 1, fun _ ↦ 0,
    inferInstance, inferInstance, fun _ _ ↦ trivial, fun _ _ ↦ trivial, fun hstep ↦ ?_⟩
  have hne : IsNashEquilibriumOn (fun _ ↦ Set.univ) prisonersDilemmaPayoff (fun _ ↦ 1) :=
    isNashEquilibriumOn_univ_iff.mpr isNashEquilibrium_const_one_prisonersDilemma
  exact (isNashEquilibriumOn_iff_not_exists_betterResponseStepOn (S := fun _ ↦ Set.univ) (fun _ _ ↦ trivial)).mp hne
    ⟨fun _ ↦ 0, hstep⟩

/-- Nontrivial positive witness for `IsImprovementPathOn` on binary two-player spaces. -/
theorem exists_nontrivial_isImprovementPathOn :
    ∃ (n k : ℕ) (S : Fin n → Set (Fin k)) (u : Fin n → (Fin n → Fin k) → ℝ)
      (path : Fin 2 → Fin n → Fin k),
      Nontrivial (Fin n) ∧ Nontrivial (Fin k) ∧ IsImprovementPathOn S u path := by
  let x₀ : Fin 2 → Fin 2 := fun _ ↦ 0
  let x₁ : Fin 2 → Fin 2 := Function.update x₀ 1 1
  refine ⟨2, 2, fun _ ↦ Set.univ, matchingPenniesPayoff, ![x₀, x₁], inferInstance, inferInstance,
    fun _ _ _ ↦ trivial, fun j ↦ ?_⟩
  fin_cases j
  exact ⟨fun _ _ ↦ trivial, 1, 1, trivial, rfl, by simp [x₀, x₁]⟩

/-- Nontrivial negative witness for `IsImprovementPathOn` on binary two-player spaces. -/
theorem exists_nontrivial_not_isImprovementPathOn :
    ∃ (n k : ℕ) (S : Fin n → Set (Fin k)) (u : Fin n → (Fin n → Fin k) → ℝ)
      (path : Fin 2 → Fin n → Fin k),
      Nontrivial (Fin n) ∧ Nontrivial (Fin k) ∧ (∀ j, path j ∈ Set.pi Set.univ S) ∧
        ¬ IsImprovementPathOn S u path := by
  refine ⟨2, 2, fun _ ↦ Set.univ, prisonersDilemmaPayoff, fun _ _ ↦ 1, inferInstance,
    inferInstance, fun _ _ _ ↦ trivial, fun hpath ↦ ?_⟩
  have hne : IsNashEquilibriumOn (fun _ ↦ Set.univ) prisonersDilemmaPayoff (fun _ ↦ 1) :=
    isNashEquilibriumOn_univ_iff.mpr isNashEquilibrium_const_one_prisonersDilemma
  exact (isNashEquilibriumOn_iff_not_exists_betterResponseStepOn (S := fun _ ↦ Set.univ) (fun _ _ ↦ trivial)).mp hne
    ⟨fun _ ↦ 1, hpath.2 0⟩

end PotentialGameWitnesses



/-! ### Competing Ownership-Fund Strategic Bridge -/

section CompetingOwnershipFunds

open Filter Topology

/-- **Extremal Nash equilibria for competing ownership funds (no concavity required):**
For finite competing funds `ι` choosing reserve/investment scales `x i ∈ [a i, b i]` (`a i ≤ b i`)
with continuous payoffs exhibiting strategic complementarities (`IsSupermodularGameOn`), there
exist least and greatest pure Nash equilibria `xLeast ≤ xGreatest` bounding EVERY Nash equilibrium
of the fund market. -/
theorem competing_funds_extremal_equilibria {ι : Type*} [Finite ι] [DecidableEq ι]
    {a b : ι → ℝ} (hab : ∀ i, a i ≤ b i) {u : ι → (ι → ℝ) → ℝ}
    (hgame : IsSupermodularGameOn (fun i => Set.Icc (a i) (b i)) u)
    (hcont : ∀ i, ContinuousOn (u i) ((Set.univ : Set ι).pi fun j => Set.Icc (a j) (b j))) :
    ∃ xLeast xGreatest : ι → ℝ,
      IsNashEquilibriumOn (fun i => Set.Icc (a i) (b i)) u xLeast ∧
      IsNashEquilibriumOn (fun i => Set.Icc (a i) (b i)) u xGreatest ∧
      xLeast ≤ xGreatest ∧
      ∀ x, IsNashEquilibriumOn (fun i => Set.Icc (a i) (b i)) u x →
        xLeast ≤ x ∧ x ≤ xGreatest :=
  hgame.exists_least_greatest_isNashEquilibriumOn_Icc hab hcont

/-- **Global best-response convergence when competing funds have a unique equilibrium:**
If a supermodular competing-fund game on `∏ [a_i, b_i]` has continuous payoffs, single-valued best
responses `br`, and at most one pure Nash equilibrium, then BOTH bottom-up (`a`) and top-down (`b`)
simultaneous best-response dynamics converge monotonically to the exact SAME unique equilibrium `x*`. -/
theorem competing_funds_unique_br_convergence {ι : Type*} [Finite ι] [DecidableEq ι]
    {a b : ι → ℝ} (hab : ∀ i, a i ≤ b i) {u : ι → (ι → ℝ) → ℝ}
    (hgame : IsSupermodularGameOn (fun i => Set.Icc (a i) (b i)) u)
    (hcont : ∀ i, ContinuousOn (u i) ((Set.univ : Set ι).pi fun j => Set.Icc (a j) (b j)))
    (br : (ι → ℝ) → (ι → ℝ))
    (hbr : ∀ x ∈ (Set.univ : Set ι).pi (fun j => Set.Icc (a j) (b j)),
      ∀ i, IsBestResponseOn (fun j => Set.Icc (a j) (b j)) u i x (br x i))
    (huniq_br : ∀ x ∈ (Set.univ : Set ι).pi (fun j => Set.Icc (a j) (b j)),
      ∀ i z, IsBestResponseOn (fun j => Set.Icc (a j) (b j)) u i x z → z = br x i)
    (huniq_ne : ∀ x y, IsNashEquilibriumOn (fun i => Set.Icc (a i) (b i)) u x →
      IsNashEquilibriumOn (fun i => Set.Icc (a i) (b i)) u y → x = y) :
    ∃! xStar, IsNashEquilibriumOn (fun i => Set.Icc (a i) (b i)) u xStar ∧
      Tendsto (simultaneousBRSeq br a) atTop (𝓝 xStar) ∧
      Tendsto (simultaneousBRSeq br b) atTop (𝓝 xStar) := by
  obtain ⟨-, xLo, _, hLoNE, hLoTend⟩ :=
    hgame.tendsto_simultaneousBR_of_unique hab hcont br hbr huniq_br
  obtain ⟨-, xHi, _, hHiNE, hHiTend⟩ :=
    hgame.tendsto_simultaneousBR_top_of_unique hab hcont br hbr huniq_br
  have hEq : xHi = xLo := huniq_ne xHi xLo hHiNE hLoNE
  rw [hEq] at hHiTend
  refine ⟨xLo, ⟨hLoNE, hLoTend, hHiTend⟩, ?_⟩
  rintro q ⟨hqNE, -, -⟩
  exact huniq_ne q xLo hqNE hLoNE

/-- **Co-investment ownership funds form BOTH a supermodular game AND an exact potential game:**
For two ownership funds choosing co-investment scale `x_i ∈ [0, 1]` with standalone net yield
`g i (x i)` and nonnegative bilateral spillover `c * x 0 * x 1` (`0 ≤ c`), the payoff profile
`u_i(x) = g i (x i) + c * x 0 * x 1`:
1. has exact potential `Φ(x) = g 0 (x 0) + g 1 (x 1) + c * x 0 * x 1`;
2. is a supermodular game on `[0, 1]²`;
3. whenever `g 0, g 1` are continuous on `[0, 1]`, possesses least and greatest pure Nash
   equilibria on `[0, 1]²`. -/
theorem co_investment_funds_supermodular_and_potential (g : Fin 2 → ℝ → ℝ) {c : ℝ} (hc : 0 ≤ c)
    (hg : ∀ i, ContinuousOn (g i) (Set.Icc (0 : ℝ) 1)) :
    let S : Fin 2 → Set ℝ := fun _ => Set.Icc (0 : ℝ) 1
    let u : Fin 2 → (Fin 2 → ℝ) → ℝ := fun i x => g i (x i) + c * x 0 * x 1
    let Φ : (Fin 2 → ℝ) → ℝ := fun x => g 0 (x 0) + g 1 (x 1) + c * x 0 * x 1
    IsExactPotentialOn S u Φ ∧
    IsSupermodularGameOn S u ∧
    ∃ xLeast xGreatest : Fin 2 → ℝ,
      IsNashEquilibriumOn S u xLeast ∧
      IsNashEquilibriumOn S u xGreatest ∧
      xLeast ≤ xGreatest := by
  intro S u Φ
  have hPot : IsExactPotentialOn S u Φ := by
    intro x _ i y _
    fin_cases i
    · simp only [Fin.zero_eta, u, Φ, Function.update_self,
        Function.update_of_ne (by decide : (1 : Fin 2) ≠ 0)]; ring
    · simp only [Fin.mk_one, u, Φ, Function.update_self,
        Function.update_of_ne (by decide : (0 : Fin 2) ≠ 1)]; ring
  have hSup : IsSupermodularGameOn S u := by
    refine ⟨fun _ => isSublatticeOn_Icc (0 : ℝ) 1, fun _ _ _ => isSupermodularOn_of_linearOrder _ _,
      fun i j hij x _ y₁ _ y₂ _ hy12 z₁ _ z₂ _ hz12 => ?_⟩
    fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · simp only [Fin.zero_eta, Fin.mk_one, u, Function.update_self,
        Function.update_of_ne (by decide : (1 : Fin 2) ≠ 0)]
      have hprod : 0 ≤ c * ((y₂ - y₁) * (z₂ - z₁)) :=
        mul_nonneg hc (mul_nonneg (sub_nonneg.mpr hy12) (sub_nonneg.mpr hz12))
      linarith
    · simp only [Fin.zero_eta, Fin.mk_one, u, Function.update_self,
        Function.update_of_ne (by decide : (0 : Fin 2) ≠ 1)]
      have hprod : 0 ≤ c * ((y₂ - y₁) * (z₂ - z₁)) :=
        mul_nonneg hc (mul_nonneg (sub_nonneg.mpr hy12) (sub_nonneg.mpr hz12))
      linarith
    · exact absurd rfl hij
  have hCont : ∀ i : Fin 2, ContinuousOn (u i) ((Set.univ : Set (Fin 2)).pi S) := fun i => by
    have hgi : ContinuousOn (fun x : Fin 2 → ℝ => g i (x i)) ((Set.univ : Set (Fin 2)).pi S) :=
      (hg i).comp (continuous_apply i).continuousOn (fun x hx => hx i trivial)
    have hprod : ContinuousOn (fun x : Fin 2 → ℝ => c * x 0 * x 1) ((Set.univ : Set (Fin 2)).pi S) :=
      ((continuous_const.mul (continuous_apply 0)).mul (continuous_apply 1)).continuousOn
    exact hgi.add hprod
  obtain ⟨xL, xG, hL, hG, hLG, -⟩ :=
    hSup.exists_least_greatest_isNashEquilibriumOn_Icc (fun _ => zero_le_one) hCont
  exact ⟨hPot, hSup, xL, xG, hL, hG, hLG⟩

end CompetingOwnershipFunds

end SupermodularFundCompetition

#print axioms SupermodularFundCompetition.IsBestResponseOn.inf_mem_and_sup_mem
#print axioms SupermodularFundCompetition.IsSupermodularGameOn.exists_least_greatest_isNashEquilibriumOn_Icc
#print axioms SupermodularFundCompetition.IsSupermodularGameOn.tendsto_simultaneousBR_of_unique
#print axioms SupermodularFundCompetition.IsSupermodularGameOn.tendsto_alternatingBR_of_unique
#print axioms SupermodularFundCompetition.exists_nontrivial_isWeightedPotentialOn_not_exists_isExactPotentialOn
#print axioms SupermodularFundCompetition.competing_funds_extremal_equilibria
#print axioms SupermodularFundCompetition.competing_funds_unique_br_convergence
#print axioms SupermodularFundCompetition.co_investment_funds_supermodular_and_potential
