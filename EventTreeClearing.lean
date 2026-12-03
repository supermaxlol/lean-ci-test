import Mathlib

/-!
# Stage 390 (part A, draft): sequential trading on an event tree — budgets, Walras, clearing

Stages 386 and 388 proved existence of incomplete-markets equilibrium for one period and for two
dates. Over three or more dates households trade at every node of an event tree, with one budget
constraint per node, so the one-budget (Negishi) reduction used there no longer applies. This
file sets up the multi-period model and proves the two structural facts the existence proof needs.

## What is proved

* `walras_node`: summing the node budgets of all households gives the node Walras law
  `p n · Zc n + Σ_j q n j · Zθ n j = p n · Σ_j Zθ (parent n) j · d j n`
  (`Zc`, `Zθ` aggregate excess demand for the good and for the assets).
* `clear_of_nonpos`: on any finite event tree (a parent map with a rank that increases along
  edges), if every node price of the good is positive, every excess demand is `≤ 0`, and every
  asset either has a positive price or zero excess, then **every market at every node clears**.
  The proof goes down the tree by strong induction on rank.
* `global_of_local`: for a concave objective on a convex choice set, a maximiser over the choice
  set cut down to a neighbourhood is a maximiser over the whole set. This is the step that later
  removes the portfolio and consumption bounds.

## Limits (stated honestly)

This is a foundation, not existence. Truncated demand, its continuity, the fixed point, positive
prices and the a priori bounds are later parts. The lemmas are elementary.
-/

noncomputable section

open Finset

namespace EventTreeClearing

variable {Nd J I : Type*} [Fintype J] [Fintype I]

/-- Asset income at node `n`: holdings bought at the parent times payoffs at `n`. -/
def inc (par : Nd → Option Nd) (d : J → Nd → ℝ) (θ : Nd → J → ℝ) (n : Nd) : ℝ :=
  match par n with
  | none => 0
  | some m => ∑ j, θ m j * d j n

/-- The household budget, with equality, at every node. -/
def Budget (par : Nd → Option Nd) (d : J → Nd → ℝ) (p : Nd → ℝ) (q : Nd → J → ℝ)
    (e c : Nd → ℝ) (θ : Nd → J → ℝ) : Prop :=
  ∀ n, p n * c n + ∑ j, q n j * θ n j = p n * e n + p n * inc par d θ n

/-- Aggregate excess demand for the good. -/
def Zc (e c : I → Nd → ℝ) (n : Nd) : ℝ := ∑ i, (c i n - e i n)

/-- Aggregate asset holdings (zero net supply). -/
def Zθ (θ : I → Nd → J → ℝ) (n : Nd) (j : J) : ℝ := ∑ i, θ i n j

theorem inc_sum (par : Nd → Option Nd) (d : J → Nd → ℝ) (θ : I → Nd → J → ℝ) (n : Nd) :
    ∑ i, inc par d (θ i) n = inc par d (Zθ θ) n := by
  unfold inc Zθ
  cases par n with
  | none => simp
  | some m =>
    simp only
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j _
    rw [Finset.sum_mul]

/-- **Node Walras law.** -/
theorem walras_node (par : Nd → Option Nd) (d : J → Nd → ℝ) (p : Nd → ℝ) (q : Nd → J → ℝ)
    (e c : I → Nd → ℝ) (θ : I → Nd → J → ℝ) (hb : ∀ i, Budget par d p q (e i) (c i) (θ i))
    (n : Nd) :
    p n * Zc e c n + ∑ j, q n j * Zθ θ n j = p n * inc par d (Zθ θ) n := by
  have h := Finset.sum_congr rfl (fun i (_ : i ∈ (univ : Finset I)) => hb i n)
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib] at h
  rw [← inc_sum, Finset.mul_sum, Zc, Finset.mul_sum]
  simp only [Zθ, Finset.mul_sum]
  rw [Finset.sum_comm (f := fun j i => q n j * θ i n j)]
  have h2 : ∑ i, p n * (c i n - e i n) = ∑ i, p n * c i n - ∑ i, p n * e i n := by
    rw [← Finset.sum_sub_distrib]; congr 1; funext i; ring
  rw [h2]
  linarith

/-- Sum of nonpositive terms equal to zero: every term is zero. -/
theorem terms_zero (x : ℝ) (f : J → ℝ) (hx : x ≤ 0) (hf : ∀ j, f j ≤ 0)
    (h : x + ∑ j, f j = 0) : x = 0 ∧ ∀ j, f j = 0 := by
  have hs : ∑ j, f j ≤ 0 := Finset.sum_nonpos fun j _ => hf j
  have hx0 : x = 0 := by linarith
  refine ⟨hx0, ?_⟩
  have hs0 : ∑ j, f j = 0 := by linarith
  intro j
  have := (Finset.sum_eq_zero_iff_of_nonpos fun j _ => hf j).mp hs0 j (mem_univ j)
  exact this

/-- **Clearing on the whole tree.** -/
theorem clear_of_nonpos (par : Nd → Option Nd) (rank : Nd → ℕ)
    (hrank : ∀ n m, par n = some m → rank m < rank n) (d : J → Nd → ℝ) (p : Nd → ℝ)
    (q : Nd → J → ℝ) (e c : I → Nd → ℝ) (θ : I → Nd → J → ℝ)
    (hb : ∀ i, Budget par d p q (e i) (c i) (θ i)) (hp : ∀ n, 0 < p n)
    (hzc : ∀ n, Zc e c n ≤ 0) (hzθ : ∀ n j, Zθ θ n j ≤ 0)
    (hq : ∀ n j, 0 < q n j ∨ Zθ θ n j = 0) :
    ∀ n, Zc e c n = 0 ∧ ∀ j, Zθ θ n j = 0 := by
  have key : ∀ k, ∀ n, rank n = k → Zc e c n = 0 ∧ ∀ j, Zθ θ n j = 0 := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      intro n hn
      have hinc : inc par d (Zθ θ) n = 0 := by
        unfold inc
        cases hpn : par n with
        | none => rfl
        | some m =>
          simp only
          have hm := (ih (rank m) (hn ▸ hrank n m hpn) m rfl).2
          simp [hm]
      have hw := walras_node par d p q e c θ hb n
      rw [hinc, mul_zero] at hw
      have hqz : ∀ j, q n j * Zθ θ n j ≤ 0 := by
        intro j
        rcases hq n j with h | h
        · exact mul_nonpos_of_nonneg_of_nonpos h.le (hzθ n j)
        · rw [h, mul_zero]
      obtain ⟨h1, h2⟩ := terms_zero (p n * Zc e c n) (fun j => q n j * Zθ θ n j)
        (mul_nonpos_of_nonneg_of_nonpos (hp n).le (hzc n)) hqz hw
      refine ⟨(mul_eq_zero.mp h1).resolve_left (hp n).ne', fun j => ?_⟩
      rcases hq n j with h | h
      · exact (mul_eq_zero.mp (h2 j)).resolve_left h.ne'
      · exact h
  exact fun n => key (rank n) n rfl

/-- **Local to global.** A maximiser of a concave function over `X ∩ U`, with `U` a
neighbourhood of the maximiser, is a maximiser over the convex set `X`. -/
theorem global_of_local {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (X U : Set E) (f : E → ℝ) (hf : ConcaveOn ℝ X f) (a : E) (ha : a ∈ X)
    (hU : U ∈ nhds a) (hmax : ∀ y ∈ X ∩ U, f y ≤ f a) : ∀ y ∈ X, f y ≤ f a := by
  have hloc : IsLocalMaxOn f X a := by
    rw [IsLocalMaxOn, IsMaxFilter, eventually_nhdsWithin_iff]
    filter_upwards [hU] with y hyU hyX
    exact hmax y ⟨hyX, hyU⟩
  intro y hy
  exact IsMaxOn.of_isLocalMaxOn_of_concaveOn ha hloc hf hy

end EventTreeClearing

#print axioms EventTreeClearing.inc_sum
#print axioms EventTreeClearing.walras_node
#print axioms EventTreeClearing.terms_zero
#print axioms EventTreeClearing.clear_of_nonpos
#print axioms EventTreeClearing.global_of_local
