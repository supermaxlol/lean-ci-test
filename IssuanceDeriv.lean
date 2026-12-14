import FrechetLink
import IssuanceContinuation

/-! Stage 583: stage 580's nondegeneracy hypothesis, reduced to a linear-algebra statement.

Stage 580 (`unique_all_model`) proves Gap B on `[0, ē]` under the hypothesis that at every positive
zero `(x, e)` of the class map `Φ` the price-Jacobian `v ↦ DΦ(x, e)(v, 0)` is injective. Stage 570
computed that Jacobian only at `e = 0`. Here it is computed at every issuance level.

(1) `deriv_formula_e`: along the line `x + s v`, component `i ≥ 1` of `Φ(·, e)` has derivative
    `Lin x v i`: the derivative of `x_i^p`, minus the private part
    `∑_j π_j (T_j(v,i) T_j(x,0) − T_j(x,i) T_j(v,0)) / T_j(x,0)²`, minus `e` times the transfer part
    `∑_{1≤l<i} [p x_l^{p−1} v_l ∑_j w_j T_j(x,i)/T_j(x,l) + x_l^p ∑_j w_j (T_j(v,i) T_j(x,l) − T_j(x,i) T_j(v,l)) / T_j(x,l)²]`.
(2) `inj_of_kernel`: if the linear system `v_0 = 0`, `Lin x v t = 0` (`1 ≤ t ≤ N`) has only the
    solution `v = 0`, then the price-Jacobian at `(x, e)` is injective.
(3) `unique_of_kernel`: Gap B on `[0, ē]` follows from that kernel statement at every positive zero.

So Gap B for a given horizon is now a statement about one finite linear system, with no calculus left.

Status: DRAFT (unpublished). -/

noncomputable section

open Finset CohortNondegenerate FrechetLink

namespace IssuanceDeriv

variable {N m : ℕ}

/-- The linearised cohort system at issuance `e`, component `i`. -/
def Lin (N m : ℕ) (B π w : ℕ → ℝ) (p e : ℝ) (x v : ℕ → ℝ) (i : ℕ) : ℝ :=
  p * x i ^ (p - 1) * v i -
    (∑ j ∈ range m, π j * ((T N (B j) v i * T N (B j) x 0 - T N (B j) x i * T N (B j) v 0)
        / T N (B j) x 0 ^ 2)
      + e * ∑ l ∈ Ico 1 i, (p * x l ^ (p - 1) * v l * ∑ j ∈ range m, w j * (T N (B j) x i / T N (B j) x l)
          + x l ^ p * ∑ j ∈ range m, w j * ((T N (B j) v i * T N (B j) x l - T N (B j) x i * T N (B j) v l)
              / T N (B j) x l ^ 2)))

theorem hlin' (a b : ℝ) : HasDerivAt (fun s : ℝ => a + s * b) b 0 := by
  simpa using ((hasDerivAt_id' (x := (0 : ℝ))).mul_const b).const_add a

/-- (1) The derivative along a line, component `i ≥ 1`, at any issuance level. -/
theorem deriv_formula_e {B π w : ℕ → ℝ} {p : ℝ} (hB : ∀ j < m, 0 < B j)
    {ρ : Fin (N + 1) → ℝ} (hρ : ∀ i, 0 < ρ i) (v : Fin (N + 1) → ℝ) (e : ℝ) (i : Fin (N + 1))
    (hi : (i : ℕ) ≠ 0) :
    HasDerivAt (fun s : ℝ => Φ N m B π w p (ρ + s • v, e) i)
      (Lin N m B π w p e (ext ρ) (ext v) i) 0 := by
  have hiN : (i : ℕ) ≤ N := Nat.lt_succ_iff.1 i.2
  have hρ' : ∀ k ≤ N, 0 < ext ρ k := fun k hk => by rw [ext_lt ρ (by omega)]; exact hρ _
  have hTp : ∀ j ∈ range m, ∀ l ≤ N, T N (B j) (ext ρ) l ≠ 0 := fun j hj l hl =>
    (T_pos' (hB j (mem_range.1 hj)) hρ hl).ne'
  have hfun : (fun s : ℝ => Φ N m B π w p (ρ + s • v, e) i) = fun s =>
      (ext ρ i + s * ext v i) ^ p - (∑ j ∈ range m, π j *
        ((T N (B j) (ext ρ) i + s * T N (B j) (ext v) i)
          / (T N (B j) (ext ρ) 0 + s * T N (B j) (ext v) 0))
        + e * ∑ l ∈ Ico 1 (i : ℕ), (ext ρ l + s * ext v l) ^ p *
          ∑ j ∈ range m, w j * ((T N (B j) (ext ρ) i + s * T N (B j) (ext v) i)
            / (T N (B j) (ext ρ) l + s * T N (B j) (ext v) l))) := by
    funext s
    simp only [Φ, hi, ite_false]
    have he : ext (ρ + s • v) = fun k => ext ρ k + s * ext v k := funext (ext_line ρ v s)
    rw [he]
    simp only [T_line]
  rw [hfun]
  have hq : ∀ j ∈ range m, ∀ l ≤ N, HasDerivAt (fun s : ℝ =>
      (T N (B j) (ext ρ) i + s * T N (B j) (ext v) i) / (T N (B j) (ext ρ) l + s * T N (B j) (ext v) l))
      ((T N (B j) (ext v) i * T N (B j) (ext ρ) l - T N (B j) (ext ρ) i * T N (B j) (ext v) l)
        / T N (B j) (ext ρ) l ^ 2) 0 := fun j hj l hl => by
    have := (hlin' (T N (B j) (ext ρ) i) (T N (B j) (ext v) i)).fun_div
      (hlin' (T N (B j) (ext ρ) l) (T N (B j) (ext v) l)) (by simpa using hTp j hj l hl)
    simpa using this
  have hpw : ∀ l ≤ N, HasDerivAt (fun s : ℝ => (ext ρ l + s * ext v l) ^ p)
      (p * ext ρ l ^ (p - 1) * ext v l) 0 := fun l hl => by
    have := (hlin' (ext ρ l) (ext v l)).rpow_const (p := p) (Or.inl (by simpa using (hρ' l hl).ne'))
    simp only [zero_mul, add_zero] at this
    exact this.congr_deriv (by ring)
  have h2 := HasDerivAt.fun_sum (u := range m) fun j hj => (hq j hj 0 (Nat.zero_le N)).const_mul (π j)
  have h3 := (HasDerivAt.fun_sum (u := Ico 1 (i : ℕ)) fun l hl =>
    have hl' : l ≤ N := by have := (mem_Ico.1 hl).2; omega
    (hpw l hl').mul (HasDerivAt.fun_sum (u := range m) fun j hj => (hq j hj l hl').const_mul (w j))).const_mul e
  have h := (hpw i hiN).sub (h2.add h3)
  refine h.congr_deriv ?_
  unfold Lin
  simp only [zero_mul, add_zero]

/-- (2) A trivial kernel of the linearised system gives an injective price-Jacobian. -/
theorem inj_of_kernel {B π w : ℕ → ℝ} {p : ℝ} (hB : ∀ j < m, 0 < B j)
    {x : Fin (N + 1) → ℝ} (hx : ∀ i, 0 < x i) (e : ℝ)
    (hker : ∀ v : Fin (N + 1) → ℝ, v 0 = 0 →
      (∀ t, 1 ≤ t → t ≤ N → Lin N m B π w p e (ext x) (ext v) t = 0) → v = 0) :
    Function.Injective fun v => fderiv ℝ (Φ N m B π w p) (x, e) (v, 0) := by
  have hS := (cd_Φ (π := π) (w := w) (p := p) hB hx e).hasStrictFDerivAt one_ne_zero
  set Φ' := fderiv ℝ (Φ N m B π w p) (x, e) with hΦ'
  have hline : ∀ v, HasDerivAt (fun s : ℝ => Φ N m B π w p (x + s • v, e)) (Φ' (v, 0)) 0 := by
    intro v
    have hl : HasDerivAt (fun s : ℝ => ((x + s • v, e) : (Fin (N + 1) → ℝ) × ℝ)) ((v, 0)) 0 := by
      have h1 : HasDerivAt (fun s : ℝ => x + s • v) v 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add x
      exact h1.prodMk (hasDerivAt_const (0 : ℝ) e)
    exact hS.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) hl (by simp)
  have hzero : ∀ v, Φ' (v, 0) = 0 → v = 0 := by
    intro v hv
    have hcomp := fun i => (hasDerivAt_pi.1 (hline v)) i
    have hv0 : v 0 = 0 := by
      have h0' : HasDerivAt (fun s : ℝ => Φ N m B π w p (x + s • v, e) 0) (v 0) 0 := by
        have : (fun s : ℝ => Φ N m B π w p (x + s • v, e) 0) = fun s => (x 0 - 1) + s * v 0 := by
          funext s; simp [Φ]; ring
        rw [this]; exact hlin' _ _
      have := (hcomp 0).unique h0'
      rw [hv] at this; simpa using this.symm
    refine hker v hv0 fun t ht1 htN => ?_
    have h1 := hcomp ⟨t, by omega⟩
    have h2 := deriv_formula_e (π := π) (w := w) (p := p) hB hx v e ⟨t, by omega⟩ (by simp; omega)
    have := h1.unique h2
    rw [hv] at this
    simpa using this.symm
  intro a b hab
  have : Φ' (a - b, 0) = 0 := by
    have hsub : ((a - b, (0 : ℝ)) : (Fin (N + 1) → ℝ) × ℝ) = (a, 0) - (b, 0) := by simp
    rw [hsub, map_sub]; exact sub_eq_zero.2 hab
  exact sub_eq_zero.1 (hzero _ this)

/-- (3) **Gap B on `[0, ē]` from the kernel statement.** -/
theorem unique_of_kernel {B π : ℕ → ℝ} {n : ℕ → ℕ} {p : ℝ} (hp : 1 < p) (hN : 1 ≤ N)
    (hB : ∀ j < m, 0 < B j) (hπ : ∀ j < m, 0 ≤ π j) (hπp : 0 < ∑ j ∈ range m, π j)
    (hn : ∀ j < m, 0 < n j) {ē : ℝ} (hē : 0 ≤ ē)
    (hker : ∀ x : Fin (N + 1) → ℝ, ∀ e, (∀ i, 0 < x i) → 0 ≤ e → e ≤ ē →
      Φ N m B π (fun j => (n j : ℝ)) p (x, e) = 0 →
      ∀ v : Fin (N + 1) → ℝ, v 0 = 0 →
        (∀ t, 1 ≤ t → t ≤ N → Lin N m B π (fun j => (n j : ℝ)) p e (ext x) (ext v) t = 0) → v = 0) :
    ∀ e, 0 ≤ e → e ≤ ē → ∀ x y : Fin (N + 1) → ℝ, (∀ i, 0 < x i) → (∀ i, 0 < y i) →
      Φ N m B π (fun j => (n j : ℝ)) p (x, e) = 0 →
      Φ N m B π (fun j => (n j : ℝ)) p (y, e) = 0 → x = y :=
  IssuanceContinuation.unique_all_model hp hN hB hπ hπp hn hē fun x e hx he0 he1 hz =>
    inj_of_kernel hB hx e (hker x e hx he0 he1 hz)

end IssuanceDeriv

end

#print axioms IssuanceDeriv.unique_of_kernel
