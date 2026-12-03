import NonLogLoop
import EffortSelect

/-! Stage 718 (draft): saving with EIS below one can have several fixed points (696/706's open item (a)).

696 proved the within-period saving fixed point `S = Σ_h sr ρ γ_h (m S) W_h` exists, and is unique when `ρ > 0`
and the return does not rise with saving. For `ρ < 0` (EIS below one) uniqueness was OPEN.

(i)   `two_fix` (NEGATIVE): uniqueness fails. One household, `ρ = −1`, `γ = 1`, wealth `W = 2`, and the
      return `m(S) = 1 / k(S)²` with `k(S) = (32 S⁴ + 33)/65`. The return is positive and FALLS with saving
      (`mE_pos`, `mE_anti`), exactly 696's setting, yet `S = 1` and `S = 3/2` are both fixed points. With
      `ρ < 0` a falling return raises the savings rate, so expected low returns can be self-confirming at two
      saving levels.
(ii)  `agg_mono`: for `ρ < 0` and a return that falls with saving, the aggregate saving map is nondecreasing.
(iii) `least_saving`, `greatest_saving`: so a LEAST and a GREATEST saving fixed point exist in `[0, ΣW]`
      (Tarski, 714's lemma; no continuity needed). Either is a canonical selection, so the loop runs with a
      within-period saving level even when it is not unique. The example in (i) satisfies the hypotheses of (iii):
      monotonicity gives selection, not uniqueness.

Not claimed: which fixed point adaptive expectations reach; conditions on `m` (e.g. elasticity of `m·S` in `S`)
that restore uniqueness for `ρ < 0`.
Status: PROVED ON PAPER, Lean draft not yet compiled. -/
noncomputable section
open Finset Set

namespace NegRhoMulti
open EISBox NonLogLoop

lemma kap_k {k : ℝ} (hk : 0 < k) : kap 1 (-1) ((k ^ (2 : ℝ))⁻¹) = k := by
  unfold kap
  rw [one_mul, Real.rpow_neg_one, inv_inv, ← Real.rpow_mul hk.le]
  norm_num

/-- The example's `k` and return. -/
def kE (S : ℝ) : ℝ := (32 * S ^ 4 + 33) / 65
def mE (S : ℝ) : ℝ := (kE S ^ (2 : ℝ))⁻¹

lemma kE_pos (S : ℝ) : 0 < kE S := by unfold kE; positivity

lemma mE_pos (S : ℝ) : 0 < mE S := by
  unfold mE; exact inv_pos.2 (Real.rpow_pos_of_pos (kE_pos S) _)

lemma mE_anti {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) : mE y ≤ mE x := by
  unfold mE
  have hk : kE x ≤ kE y := by
    unfold kE
    have : x ^ 4 ≤ y ^ 4 := pow_le_pow_left₀ hx hxy 4
    linarith
  exact inv_anti₀ (Real.rpow_pos_of_pos (kE_pos x) _)
    (Real.rpow_le_rpow (kE_pos x).le hk (by norm_num))

lemma agg_E (S : ℝ) : agg (-1) (fun _ : Unit => (1 : ℝ)) (fun _ => 2) mE S = kE S / (1 + kE S) * 2 := by
  unfold agg sr
  rw [Fintype.sum_unique]
  simp only [mE, kap_k (kE_pos S)]

/-- (i) Two saving fixed points with EIS below one and a falling return. -/
theorem two_fix :
    agg (-1) (fun _ : Unit => (1 : ℝ)) (fun _ => 2) mE 1 = 1 ∧
      agg (-1) (fun _ : Unit => (1 : ℝ)) (fun _ => 2) mE (3 / 2) = 3 / 2 := by
  rw [agg_E, agg_E]; unfold kE; norm_num

variable {H : Type*} [Fintype H]

/-- (ii) With `ρ < 0` and a falling return the saving map is nondecreasing. -/
theorem agg_mono {ρ : ℝ} (hρ : ρ < 0) {γ W : H → ℝ} {m : ℝ → ℝ} (hγ : ∀ h, 0 < γ h) (hW : ∀ h, 0 ≤ W h)
    (hpos : ∀ x ∈ Icc 0 (∑ h, W h), 0 < m x)
    (hanti : ∀ x ∈ Icc 0 (∑ h, W h), ∀ y ∈ Icc 0 (∑ h, W h), x ≤ y → m y ≤ m x)
    {x y : ℝ} (hx : x ∈ Icc 0 (∑ h, W h)) (hy : y ∈ Icc 0 (∑ h, W h)) (hxy : x ≤ y) :
    agg ρ γ W m x ≤ agg ρ γ W m y :=
  sum_le_sum fun h _ => mul_le_mul_of_nonneg_right
    (sr_anti hρ (hγ h) (hpos y hy) (hanti x hx y hy hxy)) (hW h)

lemma agg_maps {ρ : ℝ} {γ W : H → ℝ} {m : ℝ → ℝ} (hγ : ∀ h, 0 < γ h) (hW : ∀ h, 0 ≤ W h)
    (hpos : ∀ x ∈ Icc 0 (∑ h, W h), 0 < m x) {x : ℝ} (hx : x ∈ Icc 0 (∑ h, W h)) :
    agg ρ γ W m x ∈ Icc 0 (∑ h, W h) :=
  ⟨sum_nonneg fun h _ => mul_nonneg (sr_bounds (ρ := ρ) (hγ h) (hpos x hx)).1.le (hW h),
    sum_le_sum fun h _ => by
      have := (sr_bounds (ρ := ρ) (hγ h) (hpos x hx)).2
      nlinarith [hW h]⟩

/-- (iii) Least saving fixed point. -/
theorem least_saving {ρ : ℝ} (hρ : ρ < 0) {γ W : H → ℝ} {m : ℝ → ℝ} (hγ : ∀ h, 0 < γ h)
    (hW : ∀ h, 0 ≤ W h) (hpos : ∀ x ∈ Icc 0 (∑ h, W h), 0 < m x)
    (hanti : ∀ x ∈ Icc 0 (∑ h, W h), ∀ y ∈ Icc 0 (∑ h, W h), x ≤ y → m y ≤ m x) :
    ∃ S ∈ Icc 0 (∑ h, W h), agg ρ γ W m S = S ∧
      ∀ S' ∈ Icc 0 (∑ h, W h), agg ρ γ W m S' = S' → S ≤ S' :=
  EffortSelect.least_fix (sum_nonneg fun h _ => hW h) (fun _ hx => agg_maps hγ hW hpos hx)
    (fun _ hx _ hy hxy => agg_mono hρ hγ hW hpos hanti hx hy hxy)

/-- (iii) Greatest saving fixed point. -/
theorem greatest_saving {ρ : ℝ} (hρ : ρ < 0) {γ W : H → ℝ} {m : ℝ → ℝ} (hγ : ∀ h, 0 < γ h)
    (hW : ∀ h, 0 ≤ W h) (hpos : ∀ x ∈ Icc 0 (∑ h, W h), 0 < m x)
    (hanti : ∀ x ∈ Icc 0 (∑ h, W h), ∀ y ∈ Icc 0 (∑ h, W h), x ≤ y → m y ≤ m x) :
    ∃ S ∈ Icc 0 (∑ h, W h), agg ρ γ W m S = S ∧
      ∀ S' ∈ Icc 0 (∑ h, W h), agg ρ γ W m S' = S' → S' ≤ S :=
  EffortSelect.greatest_fix (sum_nonneg fun h _ => hW h) (fun _ hx => agg_maps hγ hW hpos hx)
    (fun _ hx _ hy hxy => agg_mono hρ hγ hW hpos hanti hx hy hxy)

end NegRhoMulti

end

#print axioms NegRhoMulti.two_fix
#print axioms NegRhoMulti.least_saving
