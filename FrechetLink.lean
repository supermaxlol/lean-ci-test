import CohortNondegenerate
import SmallIssuance

/-! Stage 570 (draft): the linearisation of stage 566 is the Fréchet derivative, and it is bounded below
(open-problems finding 57, link (b)).

The cohort system in class form (patience classes `j < m`, `B` strictly increasing, initial weights `π`,
multiplicities `w`) is written as a map on the finite space `E = ℝ^{N+1}` (the path `ρ_0..ρ_N`) times the issuance
level `e`:

  `Φ (x, e)_0 = x_0 − 1`,
  `Φ (x, e)_t = x_t^p − ∑_j π_j T_j(x,t)/T_j(x,0) − e ∑_{1≤l<t} x_l^p ∑_j w_j T_j(x,t)/T_j(x,l)`  (`1 ≤ t ≤ N`),

with `T_j(x,t) = ∑_{t≤k≤N} B_j^k x_k`. Its zeros with `e = 0` are exactly stage 566's `hfix` solutions with `ρ_0 = 1`.

`frechet_link`: at any zero `(ρ, 0)` with `ρ > 0` there is `Φ'` with `HasStrictFDerivAt Φ Φ' (ρ, 0)` and some `c > 0`
with `c ‖v‖ ≤ ‖Φ' (v, 0)‖` for all `v`. Proof: `Φ` is `C¹` near positive paths (rpow at positive points, linear
tails, quotients with positive denominators), so the strict derivative is `fderiv`. Along each line `ρ + s v` the
components have explicit one-variable derivatives, which equal stage 566's linear formula (`deriv_formula`). So
`Φ' (v, 0) = 0` forces `v_0 = 0` and `hlin`, and stage 566 gives `v = 0`. Injective linear maps on finite-dimensional
spaces are antilipschitz, which is the bound.

`local_unique_model`: plugging this into stage 564 (i): near `(ρ, 0)`, two paths solving the system with the same
(small) issuance level coincide.

Status: PROVED. Not done here: the merge of households with equal patience into classes (bookkeeping), and global
continuity of `Φ` as stage 564 (ii) asks (Lean's `x/0 = 0` makes `Φ` discontinuous where a tail vanishes; the
box of stages 565/569 keeps solutions away from there, but the compactness step must be restated on that region). -/
noncomputable section
open Finset CohortNondegenerate

namespace FrechetLink

/-- Extension of a finite path to `ℕ` (zero beyond `N`). -/
def ext {N : ℕ} (x : Fin (N + 1) → ℝ) (k : ℕ) : ℝ := if h : k < N + 1 then x ⟨k, h⟩ else 0

/-- The cohort system as a map. -/
def Φ (N m : ℕ) (B π w : ℕ → ℝ) (p : ℝ) (q : (Fin (N + 1) → ℝ) × ℝ) : Fin (N + 1) → ℝ :=
  fun i => if (i : ℕ) = 0 then q.1 i - 1 else
    ext q.1 i ^ p - (∑ j ∈ range m, π j * (T N (B j) (ext q.1) i / T N (B j) (ext q.1) 0)
      + q.2 * ∑ l ∈ Ico 1 (i : ℕ), ext q.1 l ^ p *
          ∑ j ∈ range m, w j * (T N (B j) (ext q.1) i / T N (B j) (ext q.1) l))

variable {N m : ℕ}

theorem ext_lt (x : Fin (N + 1) → ℝ) {k : ℕ} (hk : k < N + 1) : ext x k = x ⟨k, hk⟩ := by
  simp [ext, hk]

theorem ext_line (x v : Fin (N + 1) → ℝ) (s : ℝ) (k : ℕ) :
    ext (x + s • v) k = ext x k + s * ext v k := by
  unfold ext; split_ifs <;> simp

theorem T_line (b : ℝ) (f g : ℕ → ℝ) (s : ℝ) (t : ℕ) :
    T N b (fun k => f k + s * g k) t = T N b f t + s * T N b g t := by
  unfold T; rw [mul_sum, ← sum_add_distrib]; refine sum_congr rfl fun k _ => by ring

theorem cd_ext (k : ℕ) {n : WithTop ℕ∞} :
    ContDiff ℝ n (fun q : (Fin (N + 1) → ℝ) × ℝ => ext q.1 k) := by
  by_cases hk : k < N + 1
  · simp only [ext, hk, dite_eq_left]
    exact (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (N + 1) => ℝ)
      (⟨k, hk⟩ : Fin (N + 1))).contDiff.comp contDiff_fst
  · simp only [ext, hk, dite_eq_right, not_false_eq_true]
    exact contDiff_const

theorem cd_T (b : ℝ) (t : ℕ) {n : WithTop ℕ∞} :
    ContDiff ℝ n (fun q : (Fin (N + 1) → ℝ) × ℝ => T N b (ext q.1) t) := by
  unfold T
  exact ContDiff.sum fun k _ => contDiff_const.mul (cd_ext k)

theorem T_pos' {b : ℝ} (hb : 0 < b) {ρ : Fin (N + 1) → ℝ} (hρ : ∀ i, 0 < ρ i) {t : ℕ}
    (ht : t ≤ N) : 0 < T N b (ext ρ) t := by
  unfold T
  refine lt_of_lt_of_le ?_ (single_le_sum (f := fun k => b ^ k * ext ρ k)
    (fun k hk => mul_nonneg (pow_pos hb k).le ?_) (mem_Ico.2 ⟨le_rfl, Nat.lt_succ_of_le ht⟩))
  · show 0 < b ^ t * ext ρ t
    rw [ext_lt ρ (Nat.lt_succ_of_le ht)]; exact mul_pos (pow_pos hb t) (hρ _)
  · have := Nat.lt_succ_iff.1 (mem_Ico.1 hk).2
    rw [ext_lt ρ (by omega)]; exact (hρ _).le

/-- `Φ` is `C¹` at positive paths. -/
theorem cd_Φ {B π w : ℕ → ℝ} {p : ℝ} (hB : ∀ j < m, 0 < B j) {ρ : Fin (N + 1) → ℝ}
    (hρ : ∀ i, 0 < ρ i) (e0 : ℝ) : ContDiffAt ℝ 1 (Φ N m B π w p) (ρ, e0) := by
  refine contDiffAt_pi' fun i => ?_
  have hiN : (i : ℕ) ≤ N := Nat.lt_succ_iff.1 i.2
  by_cases hi : (i : ℕ) = 0
  · simp only [Φ, hi, ite_true]
    exact (((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (N + 1) => ℝ) i).contDiff.comp
      contDiff_fst).sub contDiff_const).contDiffAt
  · simp only [Φ, hi, ite_false]
    have hpow : ∀ k ≤ N, ContDiffAt ℝ 1 (fun q : (Fin (N + 1) → ℝ) × ℝ => ext q.1 k ^ p)
        (ρ, e0) := fun k hk =>
      (cd_ext k).contDiffAt.rpow_const_of_ne (by
        simp only; rw [ext_lt ρ (by omega)]; exact (hρ _).ne')
    have hq : ∀ j ∈ range m, ∀ t l, l ≤ N → ContDiffAt ℝ 1
        (fun q : (Fin (N + 1) → ℝ) × ℝ => T N (B j) (ext q.1) t / T N (B j) (ext q.1) l)
        (ρ, e0) := fun j hj t l hl =>
      (cd_T (B j) t).contDiffAt.div (cd_T (B j) l).contDiffAt
        (T_pos' (hB j (mem_range.1 hj)) hρ hl).ne'
    refine (hpow i hiN).sub (ContDiffAt.add ?_ ?_)
    · exact ContDiffAt.sum fun j hj => contDiffAt_const.mul (hq j hj _ 0 (Nat.zero_le _))
    · refine contDiffAt_snd.mul (ContDiffAt.sum fun l hl => ?_)
      have hl' : l ≤ N := by have := (mem_Ico.1 hl).2; omega
      exact (hpow l hl').mul (ContDiffAt.sum fun j hj => contDiffAt_const.mul (hq j hj _ l hl'))

/-- The derivative along a line, component `t ≥ 1`, at `e = 0`. -/
theorem deriv_formula {B π w : ℕ → ℝ} {p : ℝ} (_hp : 1 < p) (hB : ∀ j < m, 0 < B j)
    {ρ : Fin (N + 1) → ℝ} (hρ : ∀ i, 0 < ρ i) (v : Fin (N + 1) → ℝ) (i : Fin (N + 1))
    (hi : (i : ℕ) ≠ 0) :
    HasDerivAt (fun s : ℝ => Φ N m B π w p (ρ + s • v, 0) i)
      (p * ext ρ i ^ (p - 1) * ext v i - ∑ j ∈ range m, π j *
        (T N (B j) (ext v) i / T N (B j) (ext ρ) 0
          - T N (B j) (ext ρ) i * T N (B j) (ext v) 0 / T N (B j) (ext ρ) 0 ^ 2)) 0 := by
  have hiN : (i : ℕ) ≤ N := Nat.lt_succ_iff.1 i.2
  have hfun : (fun s : ℝ => Φ N m B π w p (ρ + s • v, 0) i) = fun s =>
      (ext ρ i + s * ext v i) ^ p - ∑ j ∈ range m, π j *
        ((T N (B j) (ext ρ) i + s * T N (B j) (ext v) i)
          / (T N (B j) (ext ρ) 0 + s * T N (B j) (ext v) 0)) := by
    funext s
    simp only [Φ, hi, ite_false, zero_mul, add_zero]
    have he : ext (ρ + s • v) = fun k => ext ρ k + s * ext v k := funext (ext_line ρ v s)
    rw [he]
    beta_reduce
    congr 1
    refine sum_congr rfl fun j _ => ?_
    rw [T_line, T_line]
  rw [hfun]
  have hlin : ∀ a b : ℝ, HasDerivAt (fun s : ℝ => a + s * b) b 0 := fun a b => by
    simpa using ((hasDerivAt_id' (x := (0 : ℝ))).mul_const b).const_add a
  have h1 := (hlin (ext ρ i) (ext v i)).rpow_const (p := p)
    (Or.inl (by simp only [zero_mul, add_zero]; rw [ext_lt ρ i.2]; exact (hρ i).ne'))
  have h2 : HasDerivAt (fun s : ℝ => ∑ j ∈ range m, π j *
        ((T N (B j) (ext ρ) i + s * T N (B j) (ext v) i)
          / (T N (B j) (ext ρ) 0 + s * T N (B j) (ext v) 0)))
      (∑ j ∈ range m, π j * ((T N (B j) (ext v) i * (T N (B j) (ext ρ) 0 + 0 * T N (B j) (ext v) 0)
          - (T N (B j) (ext ρ) i + 0 * T N (B j) (ext v) i) * T N (B j) (ext v) 0)
          / (T N (B j) (ext ρ) 0 + 0 * T N (B j) (ext v) 0) ^ 2)) 0 :=
    HasDerivAt.fun_sum fun j hj => ((hlin _ _).fun_div (hlin _ _) (by
      simp only [zero_mul, add_zero]
      exact (T_pos' (hB j (mem_range.1 hj)) hρ (Nat.zero_le N)).ne')).const_mul (π j)
  refine (h1.sub h2).congr_deriv ?_
  simp only [zero_mul, add_zero]
  congr 1
  · ring
  · refine sum_congr rfl fun j hj => ?_
    have := (T_pos' (hB j (mem_range.1 hj)) hρ (Nat.zero_le N)).ne'
    field_simp

/-- Link (b). -/
theorem frechet_link {B π w : ℕ → ℝ} {p : ℝ} (hp : 1 < p) (hB : ∀ j < m, 0 < B j)
    (hBm : ∀ i j, i < j → j < m → B i < B j) (hπ : ∀ j < m, 0 ≤ π j)
    {ρ : Fin (N + 1) → ℝ} (hρ : ∀ i, 0 < ρ i) (hz : Φ N m B π w p (ρ, 0) = 0) :
    ∃ Φ' : ((Fin (N + 1) → ℝ) × ℝ) →L[ℝ] (Fin (N + 1) → ℝ),
      HasStrictFDerivAt (Φ N m B π w p) Φ' (ρ, 0) ∧
      ∃ c > 0, ∀ v, c * ‖v‖ ≤ ‖Φ' (v, 0)‖ := by
  have hcd := cd_Φ (π := π) (w := w) (p := p) hB hρ 0
  have hS := hcd.hasStrictFDerivAt one_ne_zero
  set Φ' := fderiv ℝ (Φ N m B π w p) (ρ, 0) with hΦ'
  refine ⟨Φ', hS, ?_⟩
  -- derivative along lines
  have hline : ∀ v, HasDerivAt (fun s : ℝ => Φ N m B π w p (ρ + s • v, 0)) (Φ' (v, 0)) 0 := by
    intro v
    have hl : HasDerivAt (fun s : ℝ => ((ρ + s • v, (0 : ℝ)) : (Fin (N + 1) → ℝ) × ℝ))
        ((v, 0)) 0 := by
      have h1 : HasDerivAt (fun s : ℝ => ρ + s • v) v 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add ρ
      exact h1.prodMk (hasDerivAt_const (0 : ℝ) (0 : ℝ))
    exact hS.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) hl (by simp)
  -- injectivity
  have hinj : ∀ v, Φ' (v, 0) = 0 → v = 0 := by
    intro v hv
    have hcomp := fun i => (hasDerivAt_pi.1 (hline v)) i
    -- component 0
    have hv0 : v 0 = 0 := by
      have h0 := hcomp 0
      have h0' : HasDerivAt (fun s : ℝ => Φ N m B π w p (ρ + s • v, 0) 0) (v 0) 0 := by
        have : (fun s : ℝ => Φ N m B π w p (ρ + s • v, 0) 0) = fun s => (ρ 0 - 1) + s * v 0 := by
          funext s; simp [Φ]; ring
        rw [this]
        simpa using ((hasDerivAt_id' (x := (0 : ℝ))).mul_const (v 0)).const_add (ρ 0 - 1)
      have := h0.unique h0'
      rw [hv] at this; simpa using this.symm
    have hX0 : ext v 0 = 0 := by rw [ext_lt v (Nat.succ_pos N)]; exact hv0
    have hρ' : ∀ k ≤ N, 0 < ext ρ k := fun k hk => by rw [ext_lt ρ (by omega)]; exact hρ _
    have hfix : ∀ t, 1 ≤ t → t ≤ N →
        ext ρ t ^ p = ∑ j ∈ range m, π j * (T N (B j) (ext ρ) t / T N (B j) (ext ρ) 0) := by
      intro t ht1 htN
      have := congrFun hz ⟨t, by omega⟩
      simp only [Φ, show t ≠ 0 by omega, ite_false, zero_mul, add_zero, Pi.zero_apply] at this
      linarith
    have hlin : ∀ t, 1 ≤ t → t ≤ N →
        p * ext ρ t ^ (p - 1) * ext v t = ∑ j ∈ range m, π j *
          (T N (B j) (ext v) t / T N (B j) (ext ρ) 0
            - T N (B j) (ext ρ) t * T N (B j) (ext v) 0 / T N (B j) (ext ρ) 0 ^ 2) := by
      intro t ht1 htN
      have h1 := hcomp ⟨t, by omega⟩
      have h2 := deriv_formula (π := π) (w := w) hp hB hρ v ⟨t, by omega⟩ (by simp; omega)
      have := h1.unique h2
      rw [hv] at this
      simp only [Pi.zero_apply] at this
      linarith
    have hall := nondegenerate hp hB hBm hπ hρ' hfix hX0 hlin
    funext i
    by_cases hi : (i : ℕ) = 0
    · have : i = 0 := Fin.ext hi
      rw [this]; exact hv0
    · have := hall i (by omega) (Nat.lt_succ_iff.1 i.2)
      rw [ext_lt v i.2] at this
      simpa using this
  -- antilipschitz
  let L : (Fin (N + 1) → ℝ) →L[ℝ] (Fin (N + 1) → ℝ) := Φ'.comp (ContinuousLinearMap.inl ℝ _ ℝ)
  have hLinj : Function.Injective (L : (Fin (N + 1) → ℝ) →ₗ[ℝ] (Fin (N + 1) → ℝ)) := by
    intro x y hxy
    have : L (x - y) = 0 := by
      rw [map_sub]; exact sub_eq_zero.2 hxy
    exact sub_eq_zero.1 (hinj _ (by simpa [L] using this))
  obtain ⟨K, hK, hA⟩ := (L : (Fin (N + 1) → ℝ) →ₗ[ℝ] (Fin (N + 1) → ℝ)).injective_iff_antilipschitz.1 hLinj
  refine ⟨(K : ℝ)⁻¹, inv_pos.2 (by exact_mod_cast hK), fun v => ?_⟩
  have := hA.mul_le_dist v 0
  rw [map_zero, dist_zero_right, dist_zero_right] at this
  exact this

/-- Stage 564 (i) applied to the model. -/
theorem local_unique_model {B π w : ℕ → ℝ} {p : ℝ} (hp : 1 < p) (hB : ∀ j < m, 0 < B j)
    (hBm : ∀ i j, i < j → j < m → B i < B j) (hπ : ∀ j < m, 0 ≤ π j)
    {ρ : Fin (N + 1) → ℝ} (hρ : ∀ i, 0 < ρ i) (hz : Φ N m B π w p (ρ, 0) = 0) :
    ∃ δ > 0, ∀ x y : Fin (N + 1) → ℝ, ∀ e : ℝ, dist (x, e) (ρ, (0 : ℝ)) < δ →
      dist (y, e) (ρ, (0 : ℝ)) < δ → Φ N m B π w p (x, e) = Φ N m B π w p (y, e) → x = y := by
  obtain ⟨Φ', hS, c, hc, hA⟩ := frechet_link hp hB hBm hπ hρ hz
  exact SmallIssuance.local_unique hS hc hA

end FrechetLink

end

#print axioms FrechetLink.deriv_formula
#print axioms FrechetLink.frechet_link
#print axioms FrechetLink.local_unique_model
