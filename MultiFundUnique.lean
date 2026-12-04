import MultiFund

/-! Stage 845: when the several-fund returns are unique.

Stage 834 proves that returns `R*` with `(R*_f − 1) S_f(R*) = n_f` in every fund exist (Brouwer), and leaves
uniqueness open. Here:

(i)   `inv_diff`, `tau_lip`, `Sf_lip`: for returns at least one, a household's contribution to fund `f` moves by at
      most `L_hf · D` when no return moves by more than `D`, with `L_hf = δ_hf/(1+Δ_h) · Σ_g y_hg + y_hf`. Summing
      gives `L_f = Σ_h L_hf` for the fund.
(ii)  `returns_unique`: if every fund's inflow is small relative to its contributions, `n_f L_f < m_f²` (with
      `m_f` the lower bound on contributions from 834), then two return vectors with `R ≥ 1` that both satisfy
      `(R_f − 1) S_f(R) = n_f` in every fund are equal.
(iii) `multi_fund_unique`: under the 834 conditions and this one, there is exactly one return vector with
      `R ≥ 1` that is fulfilled in every fund, and every household's split is optimal at it.

The condition is sufficient, not shown necessary. It always holds when inflows are small, and with `n = 0` the
unique return is `R = 1`.
-/

noncomputable section
open scoped BigOperators
open Finset

namespace MultiFundUnique
open MultiFund

variable {F : Type*} [Fintype F]

theorem inv_diff {a b : ℝ} (ha : 1 ≤ a) (hb : 1 ≤ b) : |1 / a - 1 / b| ≤ |a - b| := by
  have ha0 : 0 < a := lt_of_lt_of_le one_pos ha
  have hb0 : 0 < b := lt_of_lt_of_le one_pos hb
  have e : 1 / a - 1 / b = (b - a) / (a * b) := by field_simp
  rw [e, abs_div, abs_of_pos (mul_pos ha0 hb0), abs_sub_comm]
  exact div_le_self (abs_nonneg _) (by nlinarith)

theorem div_diff (y : ℝ) (hy : 0 ≤ y) {a b D : ℝ} (ha : 1 ≤ a) (hb : 1 ≤ b) (hD : |a - b| ≤ D) :
    |y / a - y / b| ≤ y * D := by
  have e : y / a - y / b = y * (1 / a - 1 / b) := by ring
  rw [e, abs_mul, abs_of_nonneg hy]
  exact mul_le_mul_of_nonneg_left ((inv_diff ha hb).trans hD) hy

/-- The Lipschitz coefficient of one household's contribution to fund `f`. -/
def Lh (δ y : F → ℝ) (f : F) : ℝ := δ f / (1 + ∑ g, δ g) * ∑ g, y g + y f

theorem tau_lip {δ y : F → ℝ} (hδ : ∀ f, 0 < δ f) (hy : ∀ f, 0 < y f) (w : ℝ) {R R' : F → ℝ}
    (hR : ∀ f, 1 ≤ R f) (hR' : ∀ f, 1 ≤ R' f) {D : ℝ} (hD : ∀ g, |R g - R' g| ≤ D) (f : F) :
    |tau δ y w R f - tau δ y w R' f| ≤ Lh δ y f * D := by
  have hΔ : 0 < 1 + ∑ g, δ g := by
    have := sum_nonneg (fun f (_ : f ∈ Finset.univ) => (hδ f).le); linarith
  have hR0 : ∀ g, R g ≠ 0 := fun g => (lt_of_lt_of_le one_pos (hR g)).ne'
  have hR0' : ∀ g, R' g ≠ 0 := fun g => (lt_of_lt_of_le one_pos (hR' g)).ne'
  have e : tau δ y w R f - tau δ y w R' f =
      δ f / (1 + ∑ g, δ g) * ((∑ g, y g / R g) - (∑ g, y g / R' g)) - (y f / R f - y f / R' f) := by
    unfold tau tot
    field_simp
    ring
  have hA : |(∑ g, y g / R g) - (∑ g, y g / R' g)| ≤ (∑ g, y g) * D := by
    rw [← sum_sub_distrib, sum_mul]
    exact (abs_sum_le_sum_abs _ _).trans
      (sum_le_sum (fun g _ => div_diff (y g) (hy g).le (hR g) (hR' g) (hD g)))
  have hc : 0 ≤ δ f / (1 + ∑ g, δ g) := div_nonneg (hδ f).le hΔ.le
  rw [e]
  refine (abs_sub _ _).trans ?_
  rw [abs_mul, abs_of_nonneg hc]
  have h1 := mul_le_mul_of_nonneg_left hA hc
  have h2 := div_diff (y f) (hy f).le (hR f) (hR' f) (hD f)
  unfold Lh
  nlinarith

variable {H : Type*} [Fintype H] [Nonempty H]

/-- The Lipschitz coefficient of fund `f`'s contributions. -/
def L (δ y : H → F → ℝ) (f : F) : ℝ := ∑ h, Lh (δ h) (y h) f

omit [Nonempty H] in
theorem Sf_lip {δ y : H → F → ℝ} {w : H → ℝ} (hδ : ∀ h f, 0 < δ h f) (hy : ∀ h f, 0 < y h f)
    {R R' : F → ℝ} (hR : ∀ f, 1 ≤ R f) (hR' : ∀ f, 1 ≤ R' f) {D : ℝ} (hD : ∀ g, |R g - R' g| ≤ D)
    (f : F) : |Sf δ y w R f - Sf δ y w R' f| ≤ L δ y f * D := by
  unfold Sf L
  rw [← sum_sub_distrib, sum_mul]
  exact (abs_sum_le_sum_abs _ _).trans
    (sum_le_sum (fun h _ => tau_lip (hδ h) (hy h) (w h) hR hR' hD f))

omit [Nonempty H] in
theorem Sf_ge {δ y : H → F → ℝ} {w : H → ℝ} (hδ : ∀ h f, 0 < δ h f) (hy : ∀ h f, 0 < y h f)
    {R : F → ℝ} (hR : ∀ f, 1 ≤ R f) (f : F) : m δ y w f ≤ Sf δ y w R f :=
  sum_le_sum (fun h _ => tau_ge (hδ h) (hy h) hR f)

omit [Nonempty H] in
/-- **Uniqueness of the several-fund returns** when inflows are small relative to contributions. -/
theorem returns_unique {δ y : H → F → ℝ} {w : H → ℝ} (hδ : ∀ h f, 0 < δ h f) (hy : ∀ h f, 0 < y h f)
    {n : F → ℝ} (hn : ∀ f, 0 ≤ n f) (hm : ∀ f, 0 < m δ y w f)
    (hsmall : ∀ f, n f * L δ y f < m δ y w f ^ 2)
    {R R' : F → ℝ} (hR : ∀ f, 1 ≤ R f) (hR' : ∀ f, 1 ≤ R' f)
    (hfix : ∀ f, (R f - 1) * Sf δ y w R f = n f) (hfix' : ∀ f, (R' f - 1) * Sf δ y w R' f = n f) :
    R = R' := by
  cases isEmpty_or_nonempty F with
  | inl _ => funext f; exact isEmptyElim f
  | inr _ =>
  obtain ⟨k, -, hk⟩ := Finset.exists_max_image Finset.univ (fun f => |R f - R' f|) Finset.univ_nonempty
  obtain ⟨D, hDdef⟩ : ∃ D, D = |R k - R' k| := ⟨_, rfl⟩
  have hD : ∀ g, |R g - R' g| ≤ D := fun g => by rw [hDdef]; exact hk g (Finset.mem_univ g)
  have hS := Sf_ge (w := w) hδ hy hR k
  have hS' := Sf_ge (w := w) hδ hy hR' k
  have hSp : 0 < Sf δ y w R k := (hm k).trans_le hS
  have hSp' : 0 < Sf δ y w R' k := (hm k).trans_le hS'
  have eR : R k = 1 + n k / Sf δ y w R k := by
    have := hfix k; field_simp; linarith
  have eR' : R' k = 1 + n k / Sf δ y w R' k := by
    have := hfix' k; field_simp; linarith
  have e : R k - R' k = n k * (Sf δ y w R' k - Sf δ y w R k) / (Sf δ y w R k * Sf δ y w R' k) := by
    rw [eR, eR']; field_simp; ring
  have hlip := Sf_lip (w := w) hδ hy hR hR' hD k
  have hm2 : m δ y w k ^ 2 ≤ Sf δ y w R k * Sf δ y w R' k := by
    rw [sq]; exact mul_le_mul hS hS' (hm k).le hSp.le
  have hbound0 : |R k - R' k| ≤ n k * L δ y k * D / m δ y w k ^ 2 := by
    rw [e, abs_div, abs_mul, abs_of_nonneg (hn k), abs_of_pos (mul_pos hSp hSp'), abs_sub_comm]
    have hm2p : 0 < m δ y w k ^ 2 := pow_pos (hm k) 2
    calc n k * |Sf δ y w R k - Sf δ y w R' k| / (Sf δ y w R k * Sf δ y w R' k)
        ≤ n k * |Sf δ y w R k - Sf δ y w R' k| / m δ y w k ^ 2 :=
          div_le_div_of_nonneg_left (mul_nonneg (hn k) (abs_nonneg _)) hm2p hm2
      _ ≤ n k * (L δ y k * D) / m δ y w k ^ 2 := by
          apply div_le_div_of_nonneg_right _ hm2p.le
          exact mul_le_mul_of_nonneg_left hlip (hn k)
      _ = n k * L δ y k * D / m δ y w k ^ 2 := by ring
  have hbound : D ≤ n k * L δ y k * D / m δ y w k ^ 2 := hDdef ▸ hbound0
  have hm2p : 0 < m δ y w k ^ 2 := pow_pos (hm k) 2
  have hD0 : D = 0 := by
    have hDn : 0 ≤ D := by rw [hDdef]; exact abs_nonneg _
    rw [le_div_iff₀ hm2p] at hbound
    have := hsmall k
    nlinarith
  funext g
  have := hD g
  rw [hD0] at this
  have := abs_nonpos_iff.1 this
  linarith

/-- **Exactly one** return vector is fulfilled in every fund. -/
theorem multi_fund_unique {δ y : H → F → ℝ} {w : H → ℝ} (hδ : ∀ h f, 0 < δ h f) (hy : ∀ h f, 0 < y h f)
    (hw : ∀ h, 0 < w h) (hint : ∀ h f, (1 + ∑ g, δ h g) * y h f < δ h f * w h)
    {n : F → ℝ} (hn : ∀ f, 0 ≤ n f) (hsmall : ∀ f, n f * L δ y f < m δ y w f ^ 2) :
    ∃ R : F → ℝ, ((∀ f, 1 ≤ R f) ∧ (∀ f, (R f - 1) * Sf δ y w R f = n f) ∧
      (∀ h τ, (∀ f, 0 ≤ τ f) → ∑ f, τ f < w h →
        U (δ h) (y h) (w h) R τ ≤ U (δ h) (y h) (w h) R (tau (δ h) (y h) (w h) R))) ∧
      ∀ R' : F → ℝ, (∀ f, 1 ≤ R' f) → (∀ f, (R' f - 1) * Sf δ y w R' f = n f) → R' = R := by
  obtain ⟨hm, R, hRb, hfix, -, -, hopt⟩ := multi_fund hδ hy hw hint hn
  refine ⟨R, ⟨fun f => (hRb f).1, hfix, hopt⟩, fun R' hR' hfix' => ?_⟩
  exact returns_unique hδ hy hn hm hsmall hR' (fun f => (hRb f).1) hfix' hfix

end MultiFundUnique

#print axioms MultiFundUnique.inv_diff
#print axioms MultiFundUnique.tau_lip
#print axioms MultiFundUnique.Sf_lip
#print axioms MultiFundUnique.returns_unique
#print axioms MultiFundUnique.multi_fund_unique
