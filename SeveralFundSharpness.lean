import MultiFundUnique

/-!
# Stage 867: Unconditional uniqueness and monotone comparative statics for several-fund returns

Closes the open necessity question left by Stage 845 (`MultiFundUnique`) in `docs/ROADMAP.md`:

Stage 834 (`MultiFund`) proved existence of simultaneous equilibrium returns `R ≥ 1` solving
`(R_f - 1) * S_f(R) = n_f` across finitely many competing funds `F`, and Stage 845 (`MultiFundUnique`)
proved uniqueness under the contraction bound `∀ f, n_f * L_f < m_f ^ 2`, explicitly leaving open
whether that small-inflow bound is necessary.

Here we prove that **Stage 845's small-inflow bound is NOT necessary at all**: the several-fund
equilibrium return vector `R ≥ 1` is **unconditionally unique for every `n : F → ℝ` (`n ≥ 0`)**,
via a direct discrete M-matrix / strict-excess-set argument over `P = {f | R'_f < R_f}`:

1. **Strict excess-set monotonicity (`tau_sum_sub_pos`):** for any household `(δ > 0, y > 0)` and
   any two return vectors `R, R' ≥ 1`, whenever `P = {f | R'_f < R_f}` is nonempty, the household's
   total contribution to the higher-return funds in `P` strictly rises:
   `0 < ∑ f ∈ P, (tau δ y w R f - tau δ y w R' f)`.
2. **Monotone comparative statics in productive inflows (`returns_monotone_in_inflow`):** if
   `0 ≤ n f ≤ n' f` in every fund, then equilibrium returns rise weakly in every fund
   (`∀ f, R f ≤ R' f`).
3. **Unconditional global uniqueness (`returns_unique_unconditional`,
   `multi_fund_unconditionally_unique`):** under ONLY Stage 834's interior existence hypotheses
   (with ZERO upper bound on `n_f`), there is **exactly one** equilibrium return vector `R ≥ 1`
   fulfilling every fund simultaneously.
4. **Explicit non-necessity witness (`stage845_bound_not_necessary_witness`):** a concrete
   1-household, 2-fund economy (`δ = 1, y = 1, w = 10, n = 100`) where Stage 845's condition fails
   strictly (`m_f ^ 2 = 49 / 9 < 500 / 3 = n_f * L_f`), yet equilibrium returns exist and are
   strictly unique.

Not claimed: corner solutions where some household contributes zero to a fund (Stage 834's
interiority condition `(1 + Δ_h) * y_hf < δ_hf * w_h` remains maintained).
-/

noncomputable section
open scoped BigOperators
open Finset

namespace SeveralFundSharpness
open MultiFund MultiFundUnique

section GeneralReturns

variable {F : Type*} [Fintype F] [DecidableEq F]

/-- **Strict excess-set contribution monotonicity:**
For a household with `δ > 0, y > 0` and any `R, R' ≥ 1`, if the set `P = {f | R' f < R f}` of
funds whose return is strictly higher under `R` is nonempty, then the household's aggregate
contribution to `P` is strictly larger under `R` than under `R'`. -/
theorem tau_sum_sub_pos {δ y : F → ℝ} (hδ : ∀ f, 0 < δ f) (hy : ∀ f, 0 < y f) (w : ℝ)
    {R R' : F → ℝ} (hR : ∀ f, 1 ≤ R f) (hR' : ∀ f, 1 ≤ R' f)
    (hPne : (Finset.univ.filter (fun f => R' f < R f)).Nonempty) :
    0 < ∑ f ∈ Finset.univ.filter (fun f => R' f < R f), (tau δ y w R f - tau δ y w R' f) := by
  set P := Finset.univ.filter (fun f => R' f < R f)
  have hΔ_pos : 0 < 1 + ∑ g, δ g := by
    have hnn : 0 ≤ ∑ g, δ g := Finset.sum_nonneg (fun g _ => (hδ g).le)
    linarith
  have hR_pos : ∀ g, 0 < R g := fun g => lt_of_lt_of_le one_pos (hR g)
  have hR'_pos : ∀ g, 0 < R' g := fun g => lt_of_lt_of_le one_pos (hR' g)
  let d : F → ℝ := fun g => y g * (1 / R g - 1 / R' g)
  have hdiff : ∀ f, tau δ y w R f - tau δ y w R' f =
      (δ f / (1 + ∑ g, δ g)) * (∑ g, d g) - d f := fun f => by
    have h1 := (hR_pos f).ne'
    have h2 := (hR'_pos f).ne'
    have h3 : ∑ g, d g = (∑ g, y g / R g) - (∑ g, y g / R' g) := by
      simp only [d, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl (fun g _ => by ring)
    rw [h3]
    unfold tau tot
    simp only [d]
    field_simp [hΔ_pos.ne', h1, h2]
    ring
  let α : ℝ := (∑ f ∈ P, δ f) / (1 + ∑ g, δ g)
  have hα_pos : 0 < α :=
    div_pos (Finset.sum_pos (fun f _ => hδ f) hPne) hΔ_pos
  have hα_lt_one : α < 1 := by
    rw [div_lt_one hΔ_pos]
    have hsub : ∑ f ∈ P, δ f ≤ ∑ g, δ g :=
      Finset.sum_le_univ_sum_of_nonneg (fun g => (hδ g).le)
    linarith
  have hsum_eq : ∑ f ∈ P, (tau δ y w R f - tau δ y w R' f) =
      (α - 1) * (∑ g ∈ P, d g) + α * (∑ g ∈ Pᶜ, d g) := by
    rw [Finset.sum_congr rfl (fun f _ => hdiff f), Finset.sum_sub_distrib, ← Finset.sum_mul,
      ← Finset.sum_div]
    have hsplit : ∑ g, d g = (∑ g ∈ P, d g) + (∑ g ∈ Pᶜ, d g) :=
      (Finset.sum_add_sum_compl P d).symm
    rw [hsplit]
    dsimp only [α]
    ring
  have hd_neg : ∀ g ∈ P, d g < 0 := by
    intro g hg
    have hlt : R' g < R g := (Finset.mem_filter.1 hg).2
    have hinv : 1 / R g < 1 / R' g := one_div_lt_one_div_of_lt (hR'_pos g) hlt
    exact mul_neg_of_pos_of_neg (hy g) (sub_neg.2 hinv)
  have hd_nonneg : ∀ g ∈ Pᶜ, 0 ≤ d g := by
    intro g hg
    have hnot : ¬ R' g < R g := by
      intro hlt
      exact (Finset.mem_compl.1 hg) (Finset.mem_filter.2 ⟨Finset.mem_univ g, hlt⟩)
    have hle : R g ≤ R' g := not_lt.1 hnot
    have hinv : 1 / R' g ≤ 1 / R g := one_div_le_one_div_of_le (hR_pos g) hle
    exact mul_nonneg (hy g).le (sub_nonneg.2 hinv)
  have hsumP_neg : ∑ g ∈ P, d g < 0 := by
    have hpos : 0 < ∑ g ∈ P, (-d g) := Finset.sum_pos (fun g hg => neg_pos.mpr (hd_neg g hg)) hPne
    rw [Finset.sum_neg_distrib] at hpos
    linarith
  have hterm1 : 0 < (α - 1) * (∑ g ∈ P, d g) :=
    mul_pos_of_neg_of_neg (sub_neg.2 hα_lt_one) hsumP_neg
  have hterm2 : 0 ≤ α * (∑ g ∈ Pᶜ, d g) :=
    mul_nonneg hα_pos.le (Finset.sum_nonneg hd_nonneg)
  rw [hsum_eq]
  linarith

variable {H : Type*} [Fintype H] [Nonempty H]

/-- **Monotone comparative statics in productive inflows:**
Under positive contributions `m δ y w f > 0` (`δ > 0, y > 0`), if fund inflows satisfy
`0 ≤ n f ≤ n' f` in every fund, then equilibrium returns satisfy `R f ≤ R' f` in every fund
with NO upper bound on inflows. -/
theorem returns_monotone_in_inflow {δ y : H → F → ℝ} {w : H → ℝ}
    (hδ : ∀ h f, 0 < δ h f) (hy : ∀ h f, 0 < y h f)
    {n n' : F → ℝ} (hnn' : ∀ f, n f ≤ n' f)
    (hm : ∀ f, 0 < m δ y w f)
    {R R' : F → ℝ} (hR : ∀ f, 1 ≤ R f) (hR' : ∀ f, 1 ≤ R' f)
    (hfix : ∀ f, (R f - 1) * Sf δ y w R f = n f)
    (hfix' : ∀ f, (R' f - 1) * Sf δ y w R' f = n' f) :
    ∀ f, R f ≤ R' f := by
  by_contra hall
  push Not at hall
  obtain ⟨f₀, hf₀⟩ := hall
  set P := Finset.univ.filter (fun f => R' f < R f)
  have hPne : P.Nonempty := ⟨f₀, Finset.mem_filter.2 ⟨Finset.mem_univ f₀, hf₀⟩⟩
  have hpos : 0 < ∑ f ∈ P, (Sf δ y w R f - Sf δ y w R' f) := by
    have hswap : ∑ f ∈ P, (Sf δ y w R f - Sf δ y w R' f) =
        ∑ h : H, ∑ f ∈ P, (tau (δ h) (y h) (w h) R f - tau (δ h) (y h) (w h) R' f) := by
      unfold Sf
      simp_rw [← Finset.sum_sub_distrib]
      exact Finset.sum_comm
    rw [hswap]
    exact Finset.sum_pos (fun h _ => tau_sum_sub_pos (hδ h) (hy h) (w h) hR hR' hPne)
      Finset.univ_nonempty
  have hlt_S : ∀ f ∈ P, Sf δ y w R f - Sf δ y w R' f < 0 := by
    intro f hf
    have hRf : R' f < R f := (Finset.mem_filter.1 hf).2
    have hSf : 0 < Sf δ y w R f := (hm f).trans_le (Sf_ge (w := w) hδ hy hR f)
    have hle : (R f - 1) * Sf δ y w R f ≤ (R' f - 1) * Sf δ y w R' f := by
      rw [hfix f, hfix' f]; exact hnn' f
    have hR'0 : 0 ≤ R' f - 1 := sub_nonneg.2 (hR' f)
    by_contra hge
    push Not at hge
    have hSge : Sf δ y w R' f ≤ Sf δ y w R f := by linarith
    have hmul1 : (R' f - 1) * Sf δ y w R' f ≤ (R' f - 1) * Sf δ y w R f :=
      mul_le_mul_of_nonneg_left hSge hR'0
    have hmul2 : (R' f - 1) * Sf δ y w R f < (R f - 1) * Sf δ y w R f :=
      mul_lt_mul_of_pos_right (by linarith) hSf
    linarith
  have hneg : ∑ f ∈ P, (Sf δ y w R f - Sf δ y w R' f) < 0 := by
    have hneg_pos : 0 < ∑ f ∈ P, -(Sf δ y w R f - Sf δ y w R' f) :=
      Finset.sum_pos (fun f hf => neg_pos.mpr (hlt_S f hf)) hPne
    rw [Finset.sum_neg_distrib] at hneg_pos
    linarith
  linarith

/-- **Unconditional uniqueness of several-fund equilibrium returns:**
Removes Stage 845's small-inflow condition `n_f * L_f < m_f ^ 2` completely. Any two return
vectors `R, R' ≥ 1` solving `(R f - 1) * Sf δ y w R f = n f` in every fund are identical. -/
theorem returns_unique_unconditional {δ y : H → F → ℝ} {w : H → ℝ}
    (hδ : ∀ h f, 0 < δ h f) (hy : ∀ h f, 0 < y h f)
    {n : F → ℝ} (hm : ∀ f, 0 < m δ y w f)
    {R R' : F → ℝ} (hR : ∀ f, 1 ≤ R f) (hR' : ∀ f, 1 ≤ R' f)
    (hfix : ∀ f, (R f - 1) * Sf δ y w R f = n f)
    (hfix' : ∀ f, (R' f - 1) * Sf δ y w R' f = n f) :
    R = R' := by
  have h1 : ∀ f, R f ≤ R' f :=
    returns_monotone_in_inflow hδ hy (fun _ => le_rfl) hm hR hR' hfix hfix'
  have h2 : ∀ f, R' f ≤ R f :=
    returns_monotone_in_inflow hδ hy (fun _ => le_rfl) hm hR' hR hfix' hfix
  funext f
  exact le_antisymm (h1 f) (h2 f)

/-- **Unconditional existence and uniqueness for Stage 834 (`MultiFund`):**
Under ONLY Stage 834's interior conditions (zero upper bound on inflows `n ≥ 0`), there exists a
**unique** return vector `R ≥ 1` fulfilled in every fund simultaneously, with optimal household
splits. -/
theorem multi_fund_unconditionally_unique {δ y : H → F → ℝ} {w : H → ℝ}
    (hδ : ∀ h f, 0 < δ h f) (hy : ∀ h f, 0 < y h f)
    (hw : ∀ h, 0 < w h) (hint : ∀ h f, (1 + ∑ g, δ h g) * y h f < δ h f * w h)
    {n : F → ℝ} (hn : ∀ f, 0 ≤ n f) :
    ∃ R : F → ℝ, ((∀ f, 1 ≤ R f) ∧ (∀ f, (R f - 1) * Sf δ y w R f = n f) ∧
      (∀ h τ, (∀ f, 0 ≤ τ f) → ∑ f, τ f < w h →
        U (δ h) (y h) (w h) R τ ≤ U (δ h) (y h) (w h) R (tau (δ h) (y h) (w h) R))) ∧
      ∀ R' : F → ℝ, (∀ f, 1 ≤ R' f) → (∀ f, (R' f - 1) * Sf δ y w R' f = n f) → R' = R := by
  obtain ⟨hm, R, hRb, hfix, -, -, hopt⟩ := multi_fund hδ hy hw hint hn
  refine ⟨R, ⟨fun f => (hRb f).1, hfix, hopt⟩, fun R' hR' hfix' => ?_⟩
  exact returns_unique_unconditional hδ hy hm hR' (fun f => (hRb f).1) hfix' hfix

end GeneralReturns

/-- **Explicit witness that Stage 845's condition `n_f * L_f < m_f ^ 2` is NOT necessary:**
For 1 household and 2 funds (`δ = 1, y = 1, w = 10, n = 100`), every Stage 834 interior hypothesis
holds, Stage 845's bound fails strictly in both funds (`m_f ^ 2 = 49 / 9 < 500 / 3 = n_f * L_f`),
yet the several-fund equilibrium return vector exists and is **strictly unique**. -/
theorem stage845_bound_not_necessary_witness :
    let δ : Unit → Bool → ℝ := fun _ _ => 1
    let y : Unit → Bool → ℝ := fun _ _ => 1
    let w : Unit → ℝ := fun _ => 10
    let n : Bool → ℝ := fun _ => 100
    (∀ f : Bool, m δ y w f ^ 2 < n f * L δ y f) ∧
    (∃! R : Bool → ℝ, (∀ f, 1 ≤ R f) ∧ ∀ f, (R f - 1) * Sf δ y w R f = n f) := by
  intro δ y w n
  have hδ : ∀ h f, 0 < δ h f := fun _ _ => one_pos
  have hy : ∀ h f, 0 < y h f := fun _ _ => one_pos
  have hw : ∀ h, 0 < w h := fun _ => by norm_num [w]
  have hint : ∀ h f, (1 + ∑ g : Bool, δ h g) * y h f < δ h f * w h := fun _ _ => by
    simp only [Fintype.sum_bool, δ, y, w]; norm_num
  have hn : ∀ f, 0 ≤ n f := fun _ => by norm_num [n]
  have hfail : ∀ f : Bool, m δ y w f ^ 2 < n f * L δ y f := fun f => by
    unfold m L Lh
    simp only [Finset.univ_unique, Finset.sum_singleton, PUnit.default_eq_unit, Fintype.sum_bool,
      δ, y, w, n]
    norm_num
  obtain ⟨R, ⟨hR1, hfix, -⟩, huniq⟩ := multi_fund_unconditionally_unique hδ hy hw hint hn
  exact ⟨hfail, R, ⟨hR1, hfix⟩, fun R' ⟨hR'1, hfix'⟩ => huniq R' hR'1 hfix'⟩

end SeveralFundSharpness

#print axioms SeveralFundSharpness.tau_sum_sub_pos
#print axioms SeveralFundSharpness.returns_monotone_in_inflow
#print axioms SeveralFundSharpness.returns_unique_unconditional
#print axioms SeveralFundSharpness.multi_fund_unconditionally_unique
#print axioms SeveralFundSharpness.stage845_bound_not_necessary_witness
