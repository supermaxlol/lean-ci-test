import ReserveLoop

/-! Stage 752 (draft): uniqueness of the A3 equilibrium with reserve income for ONE issue, and uniqueness of the
751 path in that case (749/751's open uniqueness item, single-issue scope).

With one issue the budgets force `u_h = S_h/q`, so clearing reads `Σ_h S_h / q = supplyC(q)`: the left side is
strictly decreasing in `q > 0`, the right side nondecreasing, so `q` is unique, hence holdings. Every household
holds a positive amount, so its first-order condition holds with equality, `w_h · B_h = q` with `B_h > 0`
determined by the holdings, so the weights are unique too.
(i)  `eq_unique`: any two A3 equilibria at the same savings coincide (weights, price, holdings).
(ii) `path_unique`: two 751 paths with the same state sequence and initial savings coincide at every date.
Not claimed: uniqueness with two or more issues (OPEN).
Status: PROVED (REPL-clean 2026-12-02); two or more issues OPEN. -/
noncomputable section
open scoped BigOperators
open Set Finset
open scoped Classical

namespace SingleIssueUnique
open MaximumTheorem OverlapUniqueness OverlapHeteroExistence IncomeMultiplier NegishiContinuity NegishiIncome
  NegishiPrice NegishiFace NegishiCommon NegishiHetero ReserveLoop

variable {Sx J Hh : Type*} [Fintype Sx] [Fintype J] [Fintype Hh]

lemma supplyC_mono {θ K c : ℝ} (hθ : 0 ≤ θ) {q q' : ℝ} (h : q ≤ q') : supplyC θ K c q ≤ supplyC θ K c q' := by
  unfold supplyC
  gcongr

/-- (i) Uniqueness of the date's A3 equilibrium with a single issue. -/
theorem eq_unique [Nonempty Hh] [Unique J] {θ K c : J → ℝ} (hθ : ∀ j, 0 < θ j)
    {π : Hh → Sx → ℝ} (hπ : ∀ h s, 0 < π h s) {R : Sx → J → ℝ}
    (hR : ∀ s j, 0 ≤ R s j) (hpay : ∀ j, ∃ s, 0 < R s j) {y : Hh → ℝ} (hy : ∀ h, 0 < y h)
    {S : Hh → ℝ} (hS : ∀ h, 0 < S h) {x x' : (Hh → ℝ) × (J → ℝ) × (Hh → J → ℝ)}
    (hx : IsEq θ K c π R y S x) (hx' : IsEq θ K c π R y S x') : x = x' := by
  obtain ⟨-, -, hq0, -, hfoc, hcl, hbud⟩ := hx
  obtain ⟨-, -, hq0', -, hfoc', hcl', hbud'⟩ := hx'
  set j : J := default
  have hJ : ∀ i : J, i = j := fun i => Subsingleton.elim i j
  have hu : ∀ h, x.2.2 h j = S h / x.2.1 j := fun h => by
    have := hbud h; rw [Fintype.sum_unique] at this
    rw [eq_div_iff (hq0 j).ne']; rw [← this, hJ default]; ring
  have hu' : ∀ h, x'.2.2 h j = S h / x'.2.1 j := fun h => by
    have := hbud' h; rw [Fintype.sum_unique] at this
    rw [eq_div_iff (hq0' j).ne']; rw [← this, hJ default]; ring
  -- clearing pins the price
  have key : ∀ (a b : ℝ), 0 < a → 0 < b → ∑ h, S h / a = supplyC (θ j) (K j) (c j) a →
      ∑ h, S h / b = supplyC (θ j) (K j) (c j) b → a ≤ b := fun a b ha hb ea eb => by
    by_contra hlt
    push Not at hlt
    have h1 : ∑ h, S h / a < ∑ h, S h / b :=
      Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun h _ => div_lt_div_of_pos_left (hS h) hb hlt
    have h2 := supplyC_mono (K := K j) (c := c j) (hθ j).le hlt.le
    linarith
  have ca : ∑ h, S h / x.2.1 j = supplyC (θ j) (K j) (c j) (x.2.1 j) := by
    rw [← hcl j]; exact Finset.sum_congr rfl fun h _ => (hu h).symm
  have cb : ∑ h, S h / x'.2.1 j = supplyC (θ j) (K j) (c j) (x'.2.1 j) := by
    rw [← hcl' j]; exact Finset.sum_congr rfl fun h _ => (hu' h).symm
  have hqq : x.2.1 j = x'.2.1 j :=
    le_antisymm (key _ _ (hq0 j) (hq0' j) ca cb) (key _ _ (hq0' j) (hq0 j) cb ca)
  have hq : x.2.1 = x'.2.1 := funext fun i => by rw [hJ i]; exact hqq
  have huu : x.2.2 = x'.2.2 := funext fun h => funext fun i => by rw [hJ i, hu, hu', hqq]
  -- weights from the first-order conditions
  have hw : x.1 = x'.1 := funext fun h => by
    have hpos : 0 < x.2.2 h j := by rw [hu]; exact div_pos (hS h) (hq0 j)
    have hpos' : 0 < x'.2.2 h j := by rw [← huu]; exact hpos
    have e1 := hfoc h j hpos
    have e2 := hfoc' h j hpos'
    rw [← huu] at e2
    unfold resvY at e1 e2
    obtain ⟨s0, hs0⟩ := hpay j
    have hWy : ∀ s, 0 < W R (x.2.2 h) s + y h := fun s => by
      have : 0 ≤ W R (x.2.2 h) s := Finset.sum_nonneg fun i _ => by
        rw [hJ i]; exact mul_nonneg (hR s j) hpos.le
      linarith [hy h]
    have hB : 0 < ∑ s, π h s * R s j / (W R (x.2.2 h) s + y h) :=
      Finset.sum_pos' (fun s _ => div_nonneg (mul_nonneg (hπ h s).le (hR s j)) (hWy s).le)
        ⟨s0, mem_univ _, div_pos (mul_pos (hπ h s0) hs0) (hWy s0)⟩
    rw [hqq] at e1
    exact mul_right_cancel₀ hB.ne' (e1.trans e2.symm)
  exact Prod.ext hw (Prod.ext hq huu)

/-- (ii) Uniqueness of the 751 path with a single issue. -/
theorem path_unique [Nonempty Hh] [Unique J] {θ K c : J → ℝ} (hθ : ∀ j, 0 < θ j)
    {π : Hh → Sx → ℝ} (hπ : ∀ h s, 0 < π h s) {R : Sx → J → ℝ}
    (hR : ∀ s j, 0 ≤ R s j) (hpay : ∀ j, ∃ s, 0 < R s j) {y : Hh → ℝ} (hy : ∀ h, 0 < y h)
    {β : ℝ} (σ : ℕ → Sx) {S S' : ℕ → Hh → ℝ} {x x' : ℕ → (Hh → ℝ) × (J → ℝ) × (Hh → J → ℝ)}
    (h0 : S 0 = S' 0)
    (hp : ∀ t, (∀ h, 0 < S t h) ∧ IsEq θ K c π R y (S t) (x t) ∧
      ∀ h, S (t + 1) h = β * (W R ((x t).2.2 h) (σ t) + y h))
    (hp' : ∀ t, (∀ h, 0 < S' t h) ∧ IsEq θ K c π R y (S' t) (x' t) ∧
      ∀ h, S' (t + 1) h = β * (W R ((x' t).2.2 h) (σ t) + y h)) :
    ∀ t, S t = S' t ∧ x t = x' t := by
  intro t
  induction t with
  | zero =>
    refine ⟨h0, eq_unique hθ hπ hR hpay hy (hp 0).1 (hp 0).2.1 ?_⟩
    rw [h0]; exact (hp' 0).2.1
  | succ n ih =>
    have hS : S (n + 1) = S' (n + 1) := funext fun h => by
      rw [(hp n).2.2 h, (hp' n).2.2 h, ih.2]
    refine ⟨hS, eq_unique hθ hπ hR hpay hy (hp (n + 1)).1 (hp (n + 1)).2.1 ?_⟩
    rw [hS]; exact (hp' (n + 1)).2.1

end SingleIssueUnique

end

#print axioms SingleIssueUnique.path_unique
