import ContinuousMantel

/-! Stage 606 (draft): a monotone, quasi-concave utility for each Debreu consumer, for any bounded excess demand.

Stage 372 (`ContinuousMantel`) splits a Walras excess demand `z` into `n` trades
`x_k(p) = (A p_k + z_k(p)) (e_k − p_k p)` and rationalises each by a linear order (Szpilrajn), with no regularity.
Gap D asks for regular preferences when `z` is merely continuous (stage 353 needs Lipschitz `z`).

Here, for any price set `P` of positive unit vectors on which consumer `k`'s weight is positive, define
`U_k(y) = − sup ({0} ∪ {p_k : p ∈ P, p · y ≤ 0})` (minus the highest `k`-th price at which `y` is affordable).

(i)   `U_trade`: `U_k(x_k(p)) = −p_k` (stage 372 `step_lt`: if `x_k(p)` is affordable at `q ≠ p` then `q_k < p_k`).
(ii)  `rational`: at every price `p ∈ P`, `x_k(p)` maximises `U_k` on the budget `p · y ≤ 0`.
(iii) `mono`: `U_k` is monotone (more of every good is at least as good).
(iv)  `quasiconcave`: `U_k` is quasi-concave on the whole space: preferences are convex.
(v)   `decomposition`: with `P` the prices whose coordinates are all at least `ε` and `A = M/ε + 1`, every Walras `z`
      bounded by `M` on `P` (continuity not even needed) is the sum of `n` trades, each exhausting its budget and
      each the choice of a consumer with a real-valued, monotone, quasi-concave utility.

This needs no Lipschitz bound. It also restates stage 372's `continuous_decomposition` on the `ε`-interior `P`:
372 assumes `ε ≤ q_k` for every `q` in the WHOLE positive unit sphere, which no `ε > 0` satisfies when there are two
or more goods, so 372's final theorem is vacuous as stated (its lemmas `step_lt`, `warp`, `rationalised` are not
affected). Stage 606 (v) is the non-vacuous version.

Still OPEN (Gap D): continuity of `U_k`, strict convexity (`x_k(p)` the UNIQUE maximiser of `U_k`), and concavity
(as opposed to quasi-concavity). Literature: Debreu (1974) and Mantel (1974) obtain continuous, monotone, strictly
convex preferences; not re-checked against the papers. Status: PROVED ON PAPER, Lean draft not yet compiled. -/
noncomputable section
open scoped BigOperators
open Finset

namespace RevealedUtility
open ContinuousMantel

variable {S : Type*} [Fintype S] [DecidableEq S]

/-- Prices in `P` at which `y` is affordable, read off in coordinate `k`, together with `0`. -/
def T (P : Set (S → ℝ)) (k : S) (y : S → ℝ) : Set ℝ :=
  insert 0 ((fun p => p k) '' {p | p ∈ P ∧ dot p y ≤ 0})

/-- The revealed utility. -/
def U (P : Set (S → ℝ)) (k : S) (y : S → ℝ) : ℝ := - sSup (T P k y)

omit [DecidableEq S] in
theorem coord_le_one {p : S → ℝ} (hp : p ∈ (Cap : Set (S → ℝ))) (k : S) : p k ≤ 1 := by
  have h1 : p k * p k ≤ dot p p := by
    unfold dot
    exact single_le_sum (f := fun s => p s * p s) (fun s _ => mul_self_nonneg (p s)) (mem_univ k)
  rw [hp.1] at h1
  nlinarith [hp.2 k]

omit [DecidableEq S] in
theorem T_bdd {P : Set (S → ℝ)} (hP : P ⊆ Cap) (k : S) (y : S → ℝ) : BddAbove (T P k y) := by
  refine ⟨1, fun t ht => ?_⟩
  rcases ht with rfl | ⟨p, hp, rfl⟩
  · exact zero_le_one
  · exact coord_le_one (hP hp.1) k

omit [DecidableEq S] in
/-- `r ≤ U y` exactly when `r ≤ 0` and every price in `P` at which `y` is affordable has `p_k ≤ −r`. -/
theorem le_U_iff {P : Set (S → ℝ)} (hP : P ⊆ Cap) (k : S) (y : S → ℝ) (r : ℝ) :
    r ≤ U P k y ↔ r ≤ 0 ∧ ∀ p ∈ P, dot p y ≤ 0 → p k ≤ -r := by
  unfold U
  rw [le_neg, csSup_le_iff (T_bdd hP k y) (Set.insert_nonempty _ _)]
  constructor
  · intro h
    refine ⟨by linarith [h 0 (Set.mem_insert _ _)], fun p hp hy => ?_⟩
    have := h (p k) (Set.mem_insert_of_mem _ ⟨p, ⟨hp, hy⟩, rfl⟩)
    linarith
  · rintro ⟨h0, h⟩ t ht
    rcases ht with rfl | ⟨p, ⟨hp, hy⟩, rfl⟩
    · linarith
    · linarith [h p hp hy]

omit [DecidableEq S] in
/-- Any bundle affordable at `p ∈ P` has utility at most `−p_k`. -/
theorem U_le {P : Set (S → ℝ)} (hP : P ⊆ Cap) (k : S) {p : S → ℝ} (hp : p ∈ P) {y : S → ℝ}
    (hy : dot p y ≤ 0) : U P k y ≤ -p k := by
  unfold U
  rw [neg_le_neg_iff]
  exact le_csSup (T_bdd hP k y) (Set.mem_insert_of_mem _ ⟨p, ⟨hp, hy⟩, rfl⟩)

/-- (i) The chosen trade has utility exactly `−p_k`. -/
theorem U_trade {P : Set (S → ℝ)} (hP : P ⊆ Cap) (w : (S → ℝ) → ℝ) (k : S) (hw : ∀ q ∈ P, 0 < w q)
    {p : S → ℝ} (hp : p ∈ P) : U P k (trade w k p) = -p k := by
  apply le_antisymm (U_le hP k hp (le_of_eq (budget w k p (hP hp).1)))
  rw [le_U_iff hP]
  refine ⟨by linarith [(hP hp).2 k], fun q hq hqy => ?_⟩
  rw [neg_neg]
  by_cases hqp : q = p
  · rw [hqp]
  · exact (step_lt w k q p (hP hq) (hP hp) (hw p hp) hqp hqy).le

/-- (ii) At every price in `P`, the trade maximises the utility on the budget. -/
theorem rational {P : Set (S → ℝ)} (hP : P ⊆ Cap) (w : (S → ℝ) → ℝ) (k : S) (hw : ∀ q ∈ P, 0 < w q)
    {p : S → ℝ} (hp : p ∈ P) {y : S → ℝ} (hy : dot p y ≤ 0) : U P k y ≤ U P k (trade w k p) := by
  rw [U_trade hP w k hw hp]
  exact U_le hP k hp hy

omit [DecidableEq S] in
/-- (iii) More of every good is at least as good. -/
theorem mono {P : Set (S → ℝ)} (hP : P ⊆ Cap) (k : S) {y y' : S → ℝ} (h : ∀ s, y s ≤ y' s) :
    U P k y ≤ U P k y' := by
  rw [le_U_iff hP]
  have hU := (le_U_iff hP k y (U P k y)).1 le_rfl
  refine ⟨hU.1, fun p hp hy' => hU.2 p hp ?_⟩
  have : dot p y ≤ dot p y' :=
    sum_le_sum fun s _ => mul_le_mul_of_nonneg_left (h s) ((hP hp).2 s).le
  linarith

omit [DecidableEq S] in
/-- (iv) The utility is quasi-concave: preferences are convex. -/
theorem quasiconcave {P : Set (S → ℝ)} (hP : P ⊆ Cap) (k : S) :
    QuasiconcaveOn ℝ Set.univ (U P k) := by
  intro r
  intro y hy y' hy' a b ha hb hab
  simp only [Set.mem_setOf_eq, Set.mem_univ, true_and] at hy hy' ⊢
  rw [le_U_iff hP] at hy hy' ⊢
  refine ⟨hy.1, fun p hp hz => ?_⟩
  have hlin : dot p (a • y + b • y') = a * dot p y + b * dot p y' := by
    unfold dot
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_add, sum_add_distrib, mul_sum]
    congr 1 <;> exact sum_congr rfl fun s _ => by ring
  rw [hlin] at hz
  by_cases h1 : dot p y ≤ 0
  · exact hy.2 p hp h1
  · push_neg at h1
    by_contra hc
    have h2 : 0 < dot p y' := by
      by_contra h2
      push_neg at h2
      exact hc (hy'.2 p hp h2)
    rcases ha.eq_or_lt with rfl | ha'
    · rw [zero_add] at hab; subst hab; linarith
    · nlinarith [mul_pos ha' h1, mul_nonneg hb h2.le]

/-- (v) Decomposition on the `ε`-interior, with a monotone quasi-concave utility for each consumer. -/
theorem decomposition (z : (S → ℝ) → S → ℝ) (ε M : ℝ) (hε : 0 < ε) (hM : 0 ≤ M) :
    let P : Set (S → ℝ) := {p | p ∈ (Cap : Set (S → ℝ)) ∧ ∀ s, ε ≤ p s}
    (∀ p ∈ P, dot p (z p) = 0) → (∀ k, ∀ q ∈ P, |z q k| ≤ M) →
    let x : S → (S → ℝ) → S → ℝ := fun k => trade (fun q => (M / ε + 1) * q k + z q k) k
    (∀ p ∈ P, ∀ s, z p s = ∑ k, x k p s) ∧
    (∀ k, ∀ p ∈ P, dot p (x k p) = 0) ∧
    (∀ k, ∀ p ∈ P, ∀ y, dot p y ≤ 0 → U P k y ≤ U P k (x k p)) ∧
    (∀ k y y', (∀ s, y s ≤ y' s) → U P k y ≤ U P k y') ∧
    (∀ k, QuasiconcaveOn ℝ Set.univ (U P k)) := by
  intro P hW hz x
  have hP : P ⊆ Cap := fun p hp => hp.1
  have hw : ∀ k, ∀ q ∈ P, 0 < (M / ε + 1) * q k + z q k := fun k =>
    positive_weight z k ε M hε hM P (hz k) (fun q hq => hq.2 k)
  refine ⟨fun p hp s => ?_, fun k p hp => budget _ k p hp.1.1,
    fun k p hp y hy => rational hP _ k (hw k) hp hy, fun k y y' h => mono hP k h,
    fun k => quasiconcave hP k⟩
  exact decomp (M / ε + 1) z p hp.1.1 (hW p hp) s

end RevealedUtility

end

#print axioms RevealedUtility.U_trade
#print axioms RevealedUtility.rational
#print axioms RevealedUtility.mono
#print axioms RevealedUtility.quasiconcave
#print axioms RevealedUtility.decomposition
