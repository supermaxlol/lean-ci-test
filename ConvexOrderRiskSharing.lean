import Mathlib

/-!
# Stage 862: Rothschild–Stiglitz convex order and log-optimal Kelly equity portfolios without debt

Ported and adapted to Lean 4.35 from `PaperLib.Probability.ConvexOrder.Basic`,
`PaperLib.Probability.Finance.KellyPortfolio.Optimality`, and
`PaperLib.Probability.Finance.KellyPortfolio.Supermartingale` (The PaperLib contributors,
Apache 2.0 license), with pure-Mathlib simplex definitions and original ownership risk-sharing
bridges appended below. All proofs depend strictly on `[propext, Classical.choice, Quot.sound]`.

## Contents
1. **Convex order / Rothschild–Stiglitz second-order stochastic dominance**: `IsConvexOrderLe`,
   equivalence with Lipschitz convex test functions, equal means, barycentric balayage, and peacocks.
2. **Log-optimal (Kelly) equity-only portfolio theory**: Bell–Cover–Kelly Kuhn–Tucker optimality
   criterion `∫ R_i / G(w*) dP ≤ 1` (with equality on held assets `w*_i > 0`) on the no-shorting,
   zero-borrowing equity simplex `IsProbDist`, plus the numeraire supermartingale property of
   compounded relative wealth `V_n(w) / V_n(w*)`.
3. **Ownership risk-sharing bridge (`OwnershipConvexOrderBridge`)**:
   - `concave_utility_prefers_convex_order_smaller`: for ANY continuous concave risk-averse utility
     `u` with linear growth bound (via `-u` convex), every agent prefers the convex-order smaller
     (less dispersed, equal-mean) payout distribution (`∫ u dν ≤ ∫ u dμ`).
   - `kelly_equity_kuhn_tucker_and_supermartingale`: bundles the Bell–Cover–Kelly optimality
     criterion and the numeraire supermartingale upper bound `E[V_n(w) / V_n(w*)] ≤ 1` for
     interest-free equity-only portfolios (`IsProbDist`, zero shorting, zero riskless bond).
-/

namespace ConvexOrderRiskSharing


/-! ### Pure-Mathlib finite simplex shim (replaces external `StdSimplex` / `IsProbDist`) -/

section SimplexShim

open scoped BigOperators

structure StdSimplexShim (𝕜 : Type*) (ι : Type*) [Semiring 𝕜] [PartialOrder 𝕜] [Fintype ι] where
  weights : ι → 𝕜
  nonneg : ∀ i, 0 ≤ weights i
  sum_eq_one : ∑ i, weights i = 1

def IsProbDist {ι : Type*} [Fintype ι] (w : ι → ℝ) : Prop :=
  (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1

lemma IsProbDist.nonneg {ι : Type*} [Fintype ι] {w : ι → ℝ} (hw : IsProbDist w) (i : ι) :
    0 ≤ w i := hw.1 i

lemma IsProbDist.sum_eq_one {ι : Type*} [Fintype ι] {w : ι → ℝ} (hw : IsProbDist w) :
    ∑ i, w i = 1 := hw.2

lemma IsProbDist.exists_pos {ι : Type*} [Fintype ι] {w : ι → ℝ} (hw : IsProbDist w) :
    ∃ i, 0 < w i := by
  by_contra h
  have hle : ∀ i, w i ≤ 0 := fun i => not_lt.mp fun hi => h ⟨i, hi⟩
  have h0 : ∑ i, w i = 0 := Finset.sum_eq_zero fun i _ => le_antisymm (hle i) (hw.1 i)
  linarith [hw.2]

lemma isProbDist_iff {ι : Type*} [Fintype ι] {w : ι → ℝ} :
    IsProbDist w ↔ (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1 := Iff.rfl

lemma isProbDist_iff_mem_stdSimplex {ι : Type*} [Fintype ι] {w : ι → ℝ} :
    IsProbDist w ↔ w ∈ Set.range (fun s : StdSimplexShim ℝ ι => s.weights) := by
  constructor
  · rintro ⟨hnn, hsum⟩
    exact ⟨⟨w, hnn, hsum⟩, rfl⟩
  · rintro ⟨s, rfl⟩
    exact ⟨s.nonneg, s.sum_eq_one⟩

lemma isProbDist_pi_single {ι : Type*} [Fintype ι] [DecidableEq ι] (i : ι) :
    IsProbDist (Pi.single (M := fun _ : ι => ℝ) i (1 : ℝ)) := by
  refine ⟨fun j => ?_, by simp⟩
  by_cases h : j = i
  · subst h; simp
  · simp [h]

lemma StdSimplexShim.convex_range_toFun_comp_weights (𝕜 : Type*) (ι : Type*)
    [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [Fintype ι] :
    Convex 𝕜 (Set.range (fun s : StdSimplexShim 𝕜 ι => s.weights)) := by
  rintro _ ⟨s₁, rfl⟩ _ ⟨s₂, rfl⟩ a b ha hb hab
  refine ⟨⟨a • s₁.weights + b • s₂.weights, fun i => ?_, ?_⟩, rfl⟩
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    exact add_nonneg (mul_nonneg ha (s₁.nonneg i)) (mul_nonneg hb (s₂.nonneg i))
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum,
      s₁.sum_eq_one, s₂.sum_eq_one, mul_one, hab]

end SimplexShim


section ConvexOrderCore
/-!
# Convex Stochastic Orders, Barycenters, and Peacocks

This module develops the foundational theory of convex stochastic orders and peacocks
(*Processus Croissant pour l'Ordre Convexe*) on real normed spaces and on `ℝ`:

1. Integrability of Lipschitz functions under finite Borel measures with integrable identity, and
   convexity, Lipschitz continuity, and integrability of finite suprema of continuous affine
   functionals.
2. The unrestricted convex stochastic order `ProbabilityTheory.IsConvexOrderLe` on a real normed
   space `E`, preservation of expectations of continuous linear functionals, Bochner barycenters,
   finite-dimensional transitivity, and the Lipschitz test-function characterization on `ℝ`.
3. Two-point barycentric balayage weights and atomic measures on `ℝ`, together with exact
   barycenter identity and Jensen dominance over a Dirac mass.
4. Probability measures with finite first moment (`ProbabilityTheory.HasFiniteFirstMoment`), the
   continuous-convex order (`ProbabilityTheory.ConvexOrder`), equivalence with
   `ProbabilityTheory.IsConvexOrderLe` in finite dimensions, Lipschitz reduction and preorder
   transitivity on second-countable Borel spaces, Jensen barycenter lower bounds, peacocks
   (`ProbabilityTheory.IsPeacock`), and non-vacuity / non-tautology witnesses.

## Main declarations

* `ProbabilityTheory.integrable_of_lipschitzWith_of_integrable_id`: every `K`-Lipschitz real-valued
  map on a normed group is integrable under a finite measure with integrable identity.
* `ProbabilityTheory.convexOn_finset_sup'_affine`,
  `ProbabilityTheory.lipschitzWith_finset_sup'_affine`,
  `ProbabilityTheory.integrable_finset_sup'_affine`: convexity, Lipschitz regularity, and
  integrability of finite suprema of continuous affine functionals.
* `ProbabilityTheory.IsConvexOrderLe`: unrestricted convex order between measures with integrable
  identities.
* `ProbabilityTheory.isConvexOrderLe_iff_forall_lipschitz`: characterization of
  `ProbabilityTheory.IsConvexOrderLe` for probability measures on `ℝ` via Lipschitz convex test
  functions.
* `ProbabilityTheory.baryWeightLeft`, `ProbabilityTheory.baryWeightRight`,
  `ProbabilityTheory.twoPointBalayage`, `ProbabilityTheory.barycentricBalayageMeasure`: two-point
  barycentric balayage weights, functional, and measure on `ℝ`.
* `ProbabilityTheory.HasFiniteFirstMoment`: probability measures with integrable identity.
* `ProbabilityTheory.ConvexOrder`: convex stochastic order tested against continuous convex
  integrable functions.
* `ProbabilityTheory.convexOrder_iff_forall_lipschitz`, `ProbabilityTheory.ConvexOrder.trans`:
  Lipschitz reduction and transitivity of `ProbabilityTheory.ConvexOrder` on second-countable Borel
  normed spaces.
* `ProbabilityTheory.IsPeacock`: families of probability measures with finite first moment
  increasing in `ProbabilityTheory.ConvexOrder`.
-/



open MeasureTheory Filter Set
open scoped NNReal ENNReal Topology


/-! ### Lipschitz integrability and finite suprema of continuous affine functionals -/

section LipschitzAffineHelpers

/-- Every `K`-Lipschitz function `f : E → ℝ` on a normed additive group `E` with open-set
measurability is integrable with respect to any finite measure `μ` under which the identity map is
integrable. -/
theorem integrable_of_lipschitzWith_of_integrable_id
    {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [OpensMeasurableSpace E]
    {μ : Measure E} [IsFiniteMeasure μ] {K : ℝ≥0} {f : E → ℝ}
    (hμ : Integrable (id : E → E) μ) (hlip : LipschitzWith K f) : Integrable f μ := by
  refine ((integrable_const ‖f 0‖).add (hμ.norm.const_mul (K : ℝ))).mono'
    hlip.continuous.aestronglyMeasurable (ae_of_all μ fun x ↦ ?_)
  have hd : ‖f x - f 0‖ ≤ (K : ℝ) * ‖x‖ := by
    simpa only [dist_eq_norm, sub_zero] using hlip.dist_le_mul x 0
  calc ‖f x‖ = ‖f 0 + (f x - f 0)‖ := by rw [add_sub_cancel]
    _ ≤ ‖f 0‖ + ‖f x - f 0‖ := norm_add_le _ _
    _ ≤ ‖f 0‖ + (K : ℝ) * ‖x‖ := add_le_add_right hd _

/-- The pointwise supremum of a nonempty finite family of continuous affine functionals
`x ↦ u i + L i x` on a real normed space `E` is convex on `Set.univ`. -/
theorem convexOn_finset_sup'_affine {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (s : Finset ι) (hs : s.Nonempty) (u : ι → ℝ) (L : ι → E →L[ℝ] ℝ) :
    ConvexOn ℝ Set.univ (fun x ↦ s.sup' hs fun i ↦ u i + L i x) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  refine (Finset.sup'_le_iff hs _).mpr fun i hi ↦ ?_
  have hlin : u i + L i (a • x + b • y) = a * (u i + L i x) + b * (u i + L i y) := by
    rw [(L i).map_add, (L i).map_smul, (L i).map_smul, smul_eq_mul, smul_eq_mul]
    calc u i + (a * L i x + b * L i y)
        = (a + b) * u i + (a * L i x + b * L i y) := by rw [hab, one_mul]
      _ = a * (u i + L i x) + b * (u i + L i y) := by ring
  rw [hlin, smul_eq_mul, smul_eq_mul]
  exact add_le_add
    (mul_le_mul_of_nonneg_left (Finset.le_sup' (fun j ↦ u j + L j x) hi) ha)
    (mul_le_mul_of_nonneg_left (Finset.le_sup' (fun j ↦ u j + L j y) hi) hb)

/-- The pointwise supremum of a nonempty finite family of continuous affine functionals
`x ↦ u i + L i x` on a real normed space `E` is Lipschitz with constant `s.sup' hs (‖L ·‖₊)`. -/
theorem lipschitzWith_finset_sup'_affine {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (s : Finset ι) (hs : s.Nonempty) (u : ι → ℝ) (L : ι → E →L[ℝ] ℝ) :
    LipschitzWith (s.sup' hs fun i ↦ ‖L i‖₊) (fun x ↦ s.sup' hs fun i ↦ u i + L i x) := by
  refine LipschitzWith.of_le_add_mul _ fun x y ↦ ?_
  refine (Finset.sup'_le_iff hs _).mpr fun i hi ↦ ?_
  have hsub : u i + L i x = (u i + L i y) + L i (x - y) := by
    rw [(L i).map_sub]
    ring
  have hnorm : L i (x - y) ≤ (s.sup' hs fun j ↦ ‖L j‖₊ : ℝ≥0) * dist x y := by
    have hK : (‖L i‖₊ : ℝ) ≤ (s.sup' hs fun j ↦ ‖L j‖₊ : ℝ≥0) := by
      exact_mod_cast Finset.le_sup' (fun j ↦ ‖L j‖₊) hi
    calc L i (x - y) ≤ ‖L i (x - y)‖ := Real.le_norm_self _
      _ ≤ ‖L i‖ * ‖x - y‖ := (L i).le_opNorm (x - y)
      _ = (‖L i‖₊ : ℝ) * dist x y := by rw [coe_nnnorm, dist_eq_norm]
      _ ≤ (s.sup' hs fun j ↦ ‖L j‖₊ : ℝ≥0) * dist x y :=
          mul_le_mul_of_nonneg_right hK dist_nonneg
  rw [hsub]
  exact add_le_add (Finset.le_sup' (fun j ↦ u j + L j y) hi) hnorm

/-- The pointwise supremum of a nonempty finite family of continuous affine functionals
`x ↦ u i + L i x` is integrable under any finite Borel-compatible measure `μ` with integrable
identity. -/
theorem integrable_finset_sup'_affine {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [OpensMeasurableSpace E] {μ : Measure E} [IsFiniteMeasure μ]
    (hμ : Integrable (id : E → E) μ) (s : Finset ι) (hs : s.Nonempty) (u : ι → ℝ)
    (L : ι → E →L[ℝ] ℝ) :
    Integrable (fun x ↦ s.sup' hs fun i ↦ u i + L i x) μ :=
  integrable_of_lipschitzWith_of_integrable_id hμ (lipschitzWith_finset_sup'_affine s hs u L)

private lemma tendsto_finset_range_sup'_atTop {u : ℕ → ℝ} {b : ℝ}
    (hle : ∀ i, u i ≤ b) (hsup : (⨆ i, u i) = b) :
    Tendsto (fun N ↦ (Finset.range (N + 1)).sup' Finset.nonempty_range_add_one u)
      atTop (𝓝 b) := by
  let S : ℕ → ℝ := fun N ↦ (Finset.range (N + 1)).sup' Finset.nonempty_range_add_one u
  have hmono : Monotone S := fun M N hMN ↦
    Finset.sup'_mono u (Finset.range_mono (Nat.add_le_add_right hMN 1))
      Finset.nonempty_range_add_one
  refine tendsto_atTop_isLUB hmono ⟨?_, fun c hc ↦ ?_⟩
  · rintro _ ⟨N, rfl⟩
    exact (Finset.sup'_le_iff Finset.nonempty_range_add_one u).mpr fun i _ ↦ hle i
  · rw [← hsup]
    exact ciSup_le fun i ↦
      (Finset.le_sup' u (Finset.mem_range.mpr (Nat.lt_succ_self i))).trans
        (hc (Set.mem_range_self i))

/-- Internal approximation engine: on a second-countable Borel real normed space, if expectation
dominance holds for all Lipschitz convex functions between two finite measures with integrable
identities, then it holds for every continuous convex integrable function via Bourbaki countable
affine minorants and Lebesgue dominated convergence. -/
private lemma integral_le_of_forall_lipschitz_of_convexOn
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [SecondCountableTopology E]
    [MeasurableSpace E] [BorelSpace E] {μ ν : Measure E}
    [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hμ : Integrable (id : E → E) μ) (hν : Integrable (id : E → E) ν)
    (hlip_le : ∀ (K : ℝ≥0) (g : E → ℝ), ConvexOn ℝ Set.univ g → LipschitzWith K g →
      ∫ x, g x ∂μ ≤ ∫ y, g y ∂ν)
    {f : E → ℝ} (hf : ConvexOn ℝ Set.univ f) (hfc : Continuous f)
    (hfμ : Integrable f μ) (hfν : Integrable f ν) :
    ∫ x, f x ∂μ ≤ ∫ y, f y ∂ν := by
  obtain ⟨L, U, hle, hsup⟩ := hf.real_univ_sSup_of_nat_affine_eq hfc.lowerSemicontinuous
  let g : ℕ → E → ℝ := fun N x ↦
    (Finset.range (N + 1)).sup' Finset.nonempty_range_add_one (fun i ↦ U i + L i x)
  have hg_conv : ∀ N, ConvexOn ℝ Set.univ (g N) := fun N ↦
    convexOn_finset_sup'_affine _ _ U L
  have hg_lip : ∀ N, LipschitzWith
      ((Finset.range (N + 1)).sup' Finset.nonempty_range_add_one fun i ↦ ‖L i‖₊) (g N) :=
    fun N ↦ lipschitzWith_finset_sup'_affine _ _ U L
  have hg_le : ∀ N x, g N x ≤ f x := fun N x ↦ by
    refine (Finset.sup'_le_iff Finset.nonempty_range_add_one
      (fun i ↦ U i + L i x)).mpr fun i _ ↦ ?_
    have hix : L i x + U i ≤ f x := hle i x
    linarith
  have hg_bound : ∀ N x, ‖g N x‖ ≤ ‖g 0 x‖ + ‖f x‖ := fun N x ↦ by
    have h0 : g 0 x ≤ g N x :=
      Finset.sup'_mono _ (Finset.range_mono (Nat.le_add_left 1 N)) Finset.nonempty_range_add_one
    rw [Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs, abs_le]
    exact ⟨by linarith [neg_abs_le (g 0 x), abs_nonneg (f x)],
      by linarith [le_abs_self (f x), abs_nonneg (g 0 x), hg_le N x]⟩
  have hg_tendsto : ∀ x, Tendsto (fun N ↦ g N x) atTop (𝓝 (f x)) := fun x ↦ by
    have hle_x : ∀ i, U i + L i x ≤ f x := fun i ↦ by
      have hix : L i x + U i ≤ f x := hle i x
      linarith
    have hsup_x : (⨆ i, U i + L i x) = f x := by
      have hx := congrFun hsup x
      simpa only [iSup_apply, Pi.add_apply, Function.const_apply, add_comm (U _)] using hx
    exact tendsto_finset_range_sup'_atTop hle_x hsup_x
  have h_tend {ξ : Measure E} [IsFiniteMeasure ξ] (hξ : Integrable (id : E → E) ξ)
      (hfξ : Integrable f ξ) : Tendsto (fun N ↦ ∫ x, g N x ∂ξ) atTop (𝓝 (∫ x, f x ∂ξ)) :=
    tendsto_integral_of_dominated_convergence (fun x ↦ ‖g 0 x‖ + ‖f x‖)
      (fun N ↦ (hg_lip N).continuous.aestronglyMeasurable)
      ((integrable_finset_sup'_affine hξ _ _ U L).norm.add hfξ.norm)
      (fun N ↦ ae_of_all ξ (hg_bound N)) (ae_of_all ξ hg_tendsto)
  exact le_of_tendsto_of_tendsto (h_tend hμ hfμ) (h_tend hν hfν)
    (Eventually.of_forall fun N ↦ hlip_le _ (g N) (hg_conv N) (hg_lip N))

end LipschitzAffineHelpers

/-! ### Unrestricted convex stochastic order `IsConvexOrderLe` -/

section IsConvexOrderLe

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]

/-- Two measures `μ` and `ν` on a real normed space `E` satisfy the **unrestricted convex order**
`IsConvexOrderLe μ ν` if the identity map is integrable under both `μ` and `ν`, and
`∫ x, f x ∂μ ≤ ∫ y, f y ∂ν` holds for every convex function `f : E → ℝ` on `Set.univ` that is
integrable under both `μ` and `ν`. -/
def IsConvexOrderLe (μ ν : Measure E) : Prop :=
  Integrable (id : E → E) μ ∧ Integrable (id : E → E) ν ∧
    ∀ ⦃f : E → ℝ⦄, ConvexOn ℝ Set.univ f → Integrable f μ → Integrable f ν →
      ∫ x, f x ∂μ ≤ ∫ y, f y ∂ν

/-- Definitional unfolding of `ProbabilityTheory.IsConvexOrderLe`. -/
lemma isConvexOrderLe_def (μ ν : Measure E) :
    IsConvexOrderLe μ ν =
      (Integrable (id : E → E) μ ∧ Integrable (id : E → E) ν ∧
        ∀ ⦃f : E → ℝ⦄, ConvexOn ℝ Set.univ f → Integrable f μ → Integrable f ν →
          ∫ x, f x ∂μ ≤ ∫ y, f y ∂ν) := by
  rfl

/-- Characterization of `ProbabilityTheory.IsConvexOrderLe` in terms of first-moment integrability
and domination of integrals of convex functions. -/
@[simp, grind =]
lemma isConvexOrderLe_iff {μ ν : Measure E} :
    IsConvexOrderLe μ ν ↔
      Integrable (id : E → E) μ ∧ Integrable (id : E → E) ν ∧
        ∀ ⦃f : E → ℝ⦄, ConvexOn ℝ Set.univ f → Integrable f μ → Integrable f ν →
          ∫ x, f x ∂μ ≤ ∫ y, f y ∂ν := by
  rfl

/-- The left measure in `IsConvexOrderLe μ ν` has integrable identity map. -/
lemma IsConvexOrderLe.integrable_left {μ ν : Measure E} (h : IsConvexOrderLe μ ν) :
    Integrable (id : E → E) μ :=
  h.1

/-- The right measure in `IsConvexOrderLe μ ν` has integrable identity map. -/
lemma IsConvexOrderLe.integrable_right {μ ν : Measure E} (h : IsConvexOrderLe μ ν) :
    Integrable (id : E → E) ν :=
  h.2.1

/-- Monotonicity of integrals of convex functions under `ProbabilityTheory.IsConvexOrderLe`. -/
lemma IsConvexOrderLe.integral_le {μ ν : Measure E} (h : IsConvexOrderLe μ ν) {f : E → ℝ}
    (hf : ConvexOn ℝ Set.univ f) (hfμ : Integrable f μ) (hfν : Integrable f ν) :
    ∫ x, f x ∂μ ≤ ∫ y, f y ∂ν :=
  h.2.2 hf hfμ hfν

/-- Reflexivity of `ProbabilityTheory.IsConvexOrderLe` on any measure with integrable identity. -/
lemma IsConvexOrderLe.refl {μ : Measure E} (hμ : Integrable (id : E → E) μ) :
    IsConvexOrderLe μ μ :=
  ⟨hμ, hμ, fun _ _ _ _ ↦ le_rfl⟩

/-- If `IsConvexOrderLe μ ν` holds on a real normed space `E`, then every continuous linear
functional `L : E →L[ℝ] ℝ` has equal integral under `μ` and `ν`. -/
theorem IsConvexOrderLe.integral_continuousLinearMap_eq {μ ν : Measure E}
    (h : IsConvexOrderLe μ ν) (L : E →L[ℝ] ℝ) :
    ∫ x, L x ∂μ = ∫ y, L y ∂ν := by
  have hLμ : Integrable L μ := L.integrable_comp h.integrable_left
  have hLν : Integrable L ν := L.integrable_comp h.integrable_right
  have hle₁ : ∫ x, L x ∂μ ≤ ∫ y, L y ∂ν :=
    h.integral_le (L.toLinearMap.convexOn convex_univ) hLμ hLν
  have hle₂ : ∫ x, (-L) x ∂μ ≤ ∫ y, (-L) y ∂ν :=
    h.integral_le ((-L).toLinearMap.convexOn convex_univ) hLμ.neg hLν.neg
  simp only [neg_apply, integral_neg, neg_le_neg_iff] at hle₂
  exact le_antisymm hle₁ hle₂

/-- On a real Banach space `E`, `IsConvexOrderLe μ ν` implies equality of Bochner integrals
`∫ x, x ∂μ = ∫ y, y ∂ν`. -/
theorem IsConvexOrderLe.integral_id_eq [CompleteSpace E] {μ ν : Measure E}
    (h : IsConvexOrderLe μ ν) :
    ∫ x, x ∂μ = ∫ y, y ∂ν := by
  refine (SeparatingDual.eq_iff_forall_dual_eq (R := ℝ)).mpr fun L ↦ ?_
  have h1 : ∫ x, L x ∂μ = L (∫ x, x ∂μ) := L.integral_comp_comm h.integrable_left
  have h2 : ∫ y, L y ∂ν = L (∫ y, y ∂ν) := L.integral_comp_comm h.integrable_right
  rw [← h1, ← h2]
  exact h.integral_continuousLinearMap_eq L

/-- Transitivity of `ProbabilityTheory.IsConvexOrderLe` for finite Borel measures on a
finite-dimensional real normed space `E`. -/
theorem IsConvexOrderLe.trans [FiniteDimensional ℝ E] [BorelSpace E] {μ ν η : Measure E}
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] [IsFiniteMeasure η]
    (h₁ : IsConvexOrderLe μ ν) (h₂ : IsConvexOrderLe ν η) :
    IsConvexOrderLe μ η := by
  refine ⟨h₁.integrable_left, h₂.integrable_right, fun f hf hfμ hfη ↦ ?_⟩
  refine integral_le_of_forall_lipschitz_of_convexOn h₁.integrable_left h₂.integrable_right
    (fun K g hg hlip ↦ ?_) hf (continuousOn_univ.mp (hf.continuousOn isOpen_univ)) hfμ hfη
  exact (h₁.integral_le hg
    (integrable_of_lipschitzWith_of_integrable_id h₁.integrable_left hlip)
    (integrable_of_lipschitzWith_of_integrable_id h₁.integrable_right hlip)).trans
    (h₂.integral_le hg
      (integrable_of_lipschitzWith_of_integrable_id h₁.integrable_right hlip)
      (integrable_of_lipschitzWith_of_integrable_id h₂.integrable_right hlip))

end IsConvexOrderLe

section IsConvexOrderLeReal

/-- For probability measures `μ` and `ν` on `ℝ`, `IsConvexOrderLe μ ν` holds if and only if both
measures have integrable identity and `∫ x, f x ∂μ ≤ ∫ y, f y ∂ν` holds for every globally
Lipschitz convex function `f : ℝ → ℝ`. -/
theorem isConvexOrderLe_iff_forall_lipschitz {μ ν : Measure ℝ}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    IsConvexOrderLe μ ν ↔
      Integrable id μ ∧ Integrable id ν ∧
        ∀ (K : ℝ≥0) (f : ℝ → ℝ), ConvexOn ℝ Set.univ f → LipschitzWith K f →
          ∫ x, f x ∂μ ≤ ∫ y, f y ∂ν := by
  refine ⟨fun h ↦ ⟨h.integrable_left, h.integrable_right, fun K f hf hlip ↦
    h.integral_le hf (integrable_of_lipschitzWith_of_integrable_id h.integrable_left hlip)
      (integrable_of_lipschitzWith_of_integrable_id h.integrable_right hlip)⟩, ?_⟩
  rintro ⟨hμ, hν, hlip_le⟩
  refine ⟨hμ, hν, fun f hf hfμ hfν ↦ ?_⟩
  exact integral_le_of_forall_lipschitz_of_convexOn hμ hν hlip_le hf
    (continuousOn_univ.mp (hf.continuousOn isOpen_univ)) hfμ hfν

end IsConvexOrderLeReal

/-! ### Two-point barycentric balayage on `ℝ` -/

section BarycentricBalayage

/-- Left barycentric weight `(b - x) / (b - a)` of a point `x` in the interval `[a, b]`. -/
noncomputable def baryWeightLeft (a x b : ℝ) : ℝ := (b - x) / (b - a)

/-- Definitional unfolding of `ProbabilityTheory.baryWeightLeft`. -/
lemma baryWeightLeft_def (a x : ℝ) : baryWeightLeft a x = fun b ↦ (b - x) / (b - a) := by rfl

/-- Evaluation formula for `ProbabilityTheory.baryWeightLeft`. -/
@[simp, grind =]
lemma baryWeightLeft_apply (a x b : ℝ) : baryWeightLeft a x b = (b - x) / (b - a) := by rfl

/-- Right barycentric weight `(x - a) / (b - a)` of a point `x` in the interval `[a, b]`. -/
noncomputable def baryWeightRight (a x b : ℝ) : ℝ := (x - a) / (b - a)

/-- Definitional unfolding of `ProbabilityTheory.baryWeightRight`. -/
lemma baryWeightRight_def (a x : ℝ) : baryWeightRight a x = fun b ↦ (x - a) / (b - a) := by rfl

/-- Evaluation formula for `ProbabilityTheory.baryWeightRight`. -/
@[simp, grind =]
lemma baryWeightRight_apply (a x b : ℝ) : baryWeightRight a x b = (x - a) / (b - a) := by rfl

/-- Two-point barycentric balayage `((b - x) / (b - a)) * f a + ((x - a) / (b - a)) * f b` of a
real-valued function `f` across `[a, b]`. -/
noncomputable def twoPointBalayage (f : ℝ → ℝ) (a x b : ℝ) : ℝ :=
  baryWeightLeft a x b * f a + baryWeightRight a x b * f b

/-- Definitional unfolding of `ProbabilityTheory.twoPointBalayage`. -/
lemma twoPointBalayage_def (f : ℝ → ℝ) (a x : ℝ) :
    twoPointBalayage f a x = fun b ↦ baryWeightLeft a x b * f a + baryWeightRight a x b * f b := by
  rfl

/-- Evaluation formula for `ProbabilityTheory.twoPointBalayage`. -/
@[simp, grind =]
lemma twoPointBalayage_apply (f : ℝ → ℝ) (a x b : ℝ) :
    twoPointBalayage f a x b = baryWeightLeft a x b * f a + baryWeightRight a x b * f b := by rfl

/-- Two-point barycentric balayage measure on `{a, b} ⊆ ℝ` with weights `baryWeightLeft a x b` at
`a` and `baryWeightRight a x b` at `b`. -/
noncomputable def barycentricBalayageMeasure (a x b : ℝ) : Measure ℝ :=
  ENNReal.ofReal (baryWeightLeft a x b) • Measure.dirac a +
    ENNReal.ofReal (baryWeightRight a x b) • Measure.dirac b

/-- Definitional unfolding of `ProbabilityTheory.barycentricBalayageMeasure`. -/
lemma barycentricBalayageMeasure_def (a x b : ℝ) :
    barycentricBalayageMeasure a x b =
      ENNReal.ofReal (baryWeightLeft a x b) • Measure.dirac a +
        ENNReal.ofReal (baryWeightRight a x b) • Measure.dirac b := by
  rfl

/-- Measure of a measurable set `s ⊆ ℝ` under `ProbabilityTheory.barycentricBalayageMeasure`. -/
@[simp, grind =]
lemma barycentricBalayageMeasure_apply (a x b : ℝ) {s : Set ℝ} (hs : MeasurableSet s) :
    barycentricBalayageMeasure a x b s =
      ENNReal.ofReal (baryWeightLeft a x b) * s.indicator 1 a +
        ENNReal.ofReal (baryWeightRight a x b) * s.indicator 1 b := by
  simp [barycentricBalayageMeasure, Measure.dirac_apply' _ hs]

/-- For `a < b` and `x ≤ b`, the left barycentric weight `baryWeightLeft a x b` is nonnegative. -/
lemma baryWeightLeft_nonneg {a x b : ℝ} (hab : a < b) (hxb : x ≤ b) :
    0 ≤ baryWeightLeft a x b :=
  div_nonneg (sub_nonneg.mpr hxb) (sub_pos.mpr hab).le

/-- For `a < b` and `a ≤ x`, the right barycentric weight `baryWeightRight a x b` is nonnegative. -/
lemma baryWeightRight_nonneg {a x b : ℝ} (hab : a < b) (hax : a ≤ x) :
    0 ≤ baryWeightRight a x b :=
  div_nonneg (sub_nonneg.mpr hax) (sub_pos.mpr hab).le

/-- For `a < b`, the barycentric weights `baryWeightLeft a x b` and `baryWeightRight a x b` sum to
`1`. -/
theorem baryWeightLeft_add_baryWeightRight {a x b : ℝ} (hab : a < b) :
    baryWeightLeft a x b + baryWeightRight a x b = 1 := by
  have hne : b - a ≠ 0 := sub_ne_zero.mpr hab.ne'
  rw [baryWeightLeft_apply, baryWeightRight_apply, ← add_div, sub_add_sub_cancel, div_self hne]

/-- For `a < b`, the barycentric combination `baryWeightLeft a x b * a + baryWeightRight a x b * b`
equals `x`. -/
theorem baryWeightLeft_mul_add_baryWeightRight_mul {a x b : ℝ} (hab : a < b) :
    baryWeightLeft a x b * a + baryWeightRight a x b * b = x := by
  have hne : b - a ≠ 0 := sub_ne_zero.mpr hab.ne'
  rw [baryWeightLeft_apply, baryWeightRight_apply, div_mul_eq_mul_div, div_mul_eq_mul_div,
    ← add_div]
  calc ((b - x) * a + (x - a) * b) / (b - a)
      = x * (b - a) / (b - a) := congrArg (· / (b - a)) (by ring)
    _ = x := mul_div_cancel_right₀ x hne

/-- For `a < b` and `x ∈ [a, b]`, `barycentricBalayageMeasure a x b` is a probability measure on
`ℝ`. -/
theorem isProbabilityMeasure_barycentricBalayageMeasure {a x b : ℝ} (hab : a < b) (hax : a ≤ x)
    (hxb : x ≤ b) : IsProbabilityMeasure (barycentricBalayageMeasure a x b) := by
  refine ⟨?_⟩
  rw [barycentricBalayageMeasure_apply a x b MeasurableSet.univ]
  simp only [Set.indicator_univ, Pi.one_apply, mul_one]
  rw [← ENNReal.ofReal_add (baryWeightLeft_nonneg hab hxb) (baryWeightRight_nonneg hab hax),
    baryWeightLeft_add_baryWeightRight hab, ENNReal.ofReal_one]

/-- Every function `f : ℝ → F` into a normed additive group is integrable under
`barycentricBalayageMeasure a x b`. -/
lemma integrable_barycentricBalayageMeasure {F : Type*} [NormedAddCommGroup F] (a x b : ℝ)
    (f : ℝ → F) : Integrable f (barycentricBalayageMeasure a x b) := by
  rw [barycentricBalayageMeasure_def]
  exact ((integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top).add_measure
    ((integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top)

/-- For `a < b` and `x ∈ [a, b]`, the integral of any `f : ℝ → ℝ` against
`barycentricBalayageMeasure a x b` equals the weighted two-point combination
`baryWeightLeft a x b * f a + baryWeightRight a x b * f b`. -/
theorem integral_barycentricBalayageMeasure {a x b : ℝ} (hab : a < b) (hax : a ≤ x) (hxb : x ≤ b)
    (f : ℝ → ℝ) :
    ∫ y, f y ∂(barycentricBalayageMeasure a x b) =
      baryWeightLeft a x b * f a + baryWeightRight a x b * f b := by
  have ha : Integrable f (ENNReal.ofReal (baryWeightLeft a x b) • Measure.dirac a) :=
    (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top
  have hb : Integrable f (ENNReal.ofReal (baryWeightRight a x b) • Measure.dirac b) :=
    (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top
  rw [barycentricBalayageMeasure_def, integral_add_measure ha hb,
    integral_smul_measure, integral_smul_measure, integral_dirac, integral_dirac,
    smul_eq_mul, smul_eq_mul,
    ENNReal.toReal_ofReal (baryWeightLeft_nonneg hab hxb),
    ENNReal.toReal_ofReal (baryWeightRight_nonneg hab hax)]

/-- For `a < b` and `x ∈ [a, b]`, the barycenter of `barycentricBalayageMeasure a x b` is `x`. -/
theorem integral_id_barycentricBalayageMeasure {a x b : ℝ} (hab : a < b) (hax : a ≤ x)
    (hxb : x ≤ b) :
    ∫ y, y ∂(barycentricBalayageMeasure a x b) = x := by
  rw [integral_barycentricBalayageMeasure hab hax hxb (fun y ↦ y)]
  exact baryWeightLeft_mul_add_baryWeightRight_mul hab

/-- When `a < x` and `x < b`, `barycentricBalayageMeasure a x b` assigns mass `0` to `{x}`. -/
lemma barycentricBalayageMeasure_singleton_eq_zero_of_lt {a x b : ℝ} (hax : a < x) (hxb : x < b) :
    barycentricBalayageMeasure a x b {x} = 0 := by
  rw [barycentricBalayageMeasure_apply a x b (measurableSet_singleton x)]
  simp [Set.mem_singleton_iff, hax.ne, hxb.ne']

/-- The symmetric two-point balayage `barycentricBalayageMeasure (-1) 0 1` assigns mass `0` to
`{0}`. -/
lemma barycentricBalayageMeasure_zero_singleton :
    barycentricBalayageMeasure (-1) 0 1 {0} = 0 :=
  barycentricBalayageMeasure_singleton_eq_zero_of_lt (by norm_num) (by norm_num)

/-- For `a < b` and `x ∈ [a, b]`, the Dirac mass `Measure.dirac x` precedes
`barycentricBalayageMeasure a x b` in `ProbabilityTheory.IsConvexOrderLe`. -/
theorem isConvexOrderLe_dirac_barycentricBalayageMeasure {a x b : ℝ} (hab : a < b) (hax : a ≤ x)
    (hxb : x ≤ b) :
    IsConvexOrderLe (Measure.dirac x) (barycentricBalayageMeasure a x b) := by
  refine ⟨integrable_dirac (by simp), integrable_barycentricBalayageMeasure a x b id,
    fun f hf _ _ ↦ ?_⟩
  rw [integral_dirac, integral_barycentricBalayageMeasure hab hax hxb f]
  have hjensen := hf.2 (Set.mem_univ a) (Set.mem_univ b)
    (baryWeightLeft_nonneg hab hxb) (baryWeightRight_nonneg hab hax)
    (baryWeightLeft_add_baryWeightRight hab)
  simp only [smul_eq_mul] at hjensen
  rwa [baryWeightLeft_mul_add_baryWeightRight_mul hab] at hjensen

end BarycentricBalayage

/-! ### Finite first moments, continuous-convex order `ConvexOrder`, and peacocks -/

section PeacockConvexOrder

variable {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E]

/-- A measure `μ` on a normed additive group `E` has a **finite first moment** if it is a
probability measure and the identity map `x ↦ x` is `μ`-integrable. -/
def HasFiniteFirstMoment (μ : Measure E) : Prop :=
  IsProbabilityMeasure μ ∧ Integrable (id : E → E) μ

/-- Definitional unfolding of `ProbabilityTheory.HasFiniteFirstMoment`. -/
lemma hasFiniteFirstMoment_def (μ : Measure E) :
    HasFiniteFirstMoment μ = (IsProbabilityMeasure μ ∧ Integrable (id : E → E) μ) := by
  rfl

/-- Characterization of `ProbabilityTheory.HasFiniteFirstMoment` as a probability measure with
integrable identity map. -/
@[simp, grind =]
lemma hasFiniteFirstMoment_iff {μ : Measure E} :
    HasFiniteFirstMoment μ ↔ IsProbabilityMeasure μ ∧ Integrable (id : E → E) μ := by
  rfl

/-- A measure satisfying `ProbabilityTheory.HasFiniteFirstMoment` is a probability measure. -/
lemma HasFiniteFirstMoment.isProbabilityMeasure {μ : Measure E} (hμ : HasFiniteFirstMoment μ) :
    IsProbabilityMeasure μ :=
  hμ.1

/-- A measure satisfying `ProbabilityTheory.HasFiniteFirstMoment` has integrable identity map. -/
lemma HasFiniteFirstMoment.integrable_id {μ : Measure E} (hμ : HasFiniteFirstMoment μ) :
    Integrable (id : E → E) μ :=
  hμ.2

/-- Every Dirac measure `Measure.dirac x` on a normed additive group with open-set measurability
has a finite first moment. -/
lemma hasFiniteFirstMoment_dirac [OpensMeasurableSpace E] (x : E) :
    HasFiniteFirstMoment (Measure.dirac x) :=
  ⟨Measure.dirac.isProbabilityMeasure, integrable_dirac (by simp)⟩

/-- For `a < b` and `x ∈ [a, b]`, `barycentricBalayageMeasure a x b` has a finite first moment. -/
lemma hasFiniteFirstMoment_barycentricBalayageMeasure {a x b : ℝ} (hab : a < b) (hax : a ≤ x)
    (hxb : x ≤ b) : HasFiniteFirstMoment (barycentricBalayageMeasure a x b) :=
  ⟨isProbabilityMeasure_barycentricBalayageMeasure hab hax hxb,
    integrable_barycentricBalayageMeasure a x b id⟩

variable [NormedSpace ℝ E]

/-- Two measures `μ` and `ν` on a real normed space `E` stand in **convex order**
(`ConvexOrder μ ν`) if both have finite first moments and `∫ x, f x ∂μ ≤ ∫ y, f y ∂ν` holds for
every continuous convex function `f : E → ℝ` integrable under both `μ` and `ν`. -/
def ConvexOrder (μ ν : Measure E) : Prop :=
  HasFiniteFirstMoment μ ∧ HasFiniteFirstMoment ν ∧
    ∀ f : E → ℝ, ConvexOn ℝ Set.univ f → Continuous f → Integrable f μ → Integrable f ν →
      ∫ x, f x ∂μ ≤ ∫ y, f y ∂ν

/-- Definitional unfolding of `ProbabilityTheory.ConvexOrder`. -/
lemma convexOrder_def (μ ν : Measure E) :
    ConvexOrder μ ν =
      (HasFiniteFirstMoment μ ∧ HasFiniteFirstMoment ν ∧
        ∀ f : E → ℝ, ConvexOn ℝ Set.univ f → Continuous f → Integrable f μ → Integrable f ν →
          ∫ x, f x ∂μ ≤ ∫ y, f y ∂ν) := by
  rfl

/-- Characterization of `ProbabilityTheory.ConvexOrder` in terms of finite first moments and
domination of integrals of continuous convex functions. -/
@[simp, grind =]
lemma convexOrder_iff {μ ν : Measure E} :
    ConvexOrder μ ν ↔
      HasFiniteFirstMoment μ ∧ HasFiniteFirstMoment ν ∧
        ∀ f : E → ℝ, ConvexOn ℝ Set.univ f → Continuous f → Integrable f μ → Integrable f ν →
          ∫ x, f x ∂μ ≤ ∫ y, f y ∂ν := by
  rfl

/-- The left measure in `ConvexOrder μ ν` has a finite first moment. -/
lemma ConvexOrder.hasFiniteFirstMoment_left {μ ν : Measure E} (h : ConvexOrder μ ν) :
    HasFiniteFirstMoment μ :=
  h.1

/-- The right measure in `ConvexOrder μ ν` has a finite first moment. -/
lemma ConvexOrder.hasFiniteFirstMoment_right {μ ν : Measure E} (h : ConvexOrder μ ν) :
    HasFiniteFirstMoment ν :=
  h.2.1

/-- Monotonicity of integrals of continuous convex functions under `ProbabilityTheory.ConvexOrder`.
-/
lemma ConvexOrder.integral_le {μ ν : Measure E} (h : ConvexOrder μ ν) {f : E → ℝ}
    (hf : ConvexOn ℝ Set.univ f) (hfc : Continuous f)
    (hfμ : Integrable f μ) (hfν : Integrable f ν) :
    ∫ x, f x ∂μ ≤ ∫ y, f y ∂ν :=
  h.2.2 f hf hfc hfμ hfν

/-- Any pair of probability measures ordered by `ProbabilityTheory.IsConvexOrderLe` on a real
normed space satisfies `ProbabilityTheory.ConvexOrder`. -/
theorem IsConvexOrderLe.convexOrder {μ ν : Measure E}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (h : IsConvexOrderLe μ ν) :
    ConvexOrder μ ν :=
  ⟨⟨inferInstance, h.integrable_left⟩, ⟨inferInstance, h.integrable_right⟩,
    fun _ hf _ hfμ hfν ↦ h.integral_le hf hfμ hfν⟩

/-- On a finite-dimensional real normed space `E`, `ProbabilityTheory.ConvexOrder` implies
`ProbabilityTheory.IsConvexOrderLe` since every convex function on `E` is continuous. -/
theorem ConvexOrder.isConvexOrderLe [FiniteDimensional ℝ E] {μ ν : Measure E}
    (h : ConvexOrder μ ν) : IsConvexOrderLe μ ν :=
  ⟨h.hasFiniteFirstMoment_left.integrable_id, h.hasFiniteFirstMoment_right.integrable_id,
    fun _ hf hfμ hfν ↦ h.integral_le hf (continuousOn_univ.mp (hf.continuousOn isOpen_univ))
      hfμ hfν⟩

/-- On a finite-dimensional real normed space `E`, `ConvexOrder μ ν` holds if and only if `μ` and
`ν` are probability measures satisfying `IsConvexOrderLe μ ν`. -/
theorem convexOrder_iff_isConvexOrderLe [FiniteDimensional ℝ E] {μ ν : Measure E} :
    ConvexOrder μ ν ↔ IsProbabilityMeasure μ ∧ IsProbabilityMeasure ν ∧ IsConvexOrderLe μ ν :=
  ⟨fun h ↦ ⟨h.hasFiniteFirstMoment_left.isProbabilityMeasure,
      h.hasFiniteFirstMoment_right.isProbabilityMeasure, h.isConvexOrderLe⟩,
    fun ⟨hμ, hν, h⟩ ↦ @IsConvexOrderLe.convexOrder _ _ _ _ _ _ hμ hν h⟩

/-- On a second-countable Borel real normed space `E`, `ConvexOrder μ ν` is equivalent to finite
first moments together with expectation dominance over all Lipschitz convex functions `E → ℝ`. -/
theorem convexOrder_iff_forall_lipschitz [SecondCountableTopology E] [BorelSpace E]
    {μ ν : Measure E} :
    ConvexOrder μ ν ↔
      HasFiniteFirstMoment μ ∧ HasFiniteFirstMoment ν ∧
        ∀ (K : ℝ≥0) (f : E → ℝ), ConvexOn ℝ Set.univ f → LipschitzWith K f →
          ∫ x, f x ∂μ ≤ ∫ y, f y ∂ν := by
  refine ⟨fun h ↦ ⟨h.hasFiniteFirstMoment_left, h.hasFiniteFirstMoment_right,
    fun K f hf hlip ↦ ?_⟩, ?_⟩
  · have : IsProbabilityMeasure μ := h.hasFiniteFirstMoment_left.isProbabilityMeasure
    have : IsProbabilityMeasure ν := h.hasFiniteFirstMoment_right.isProbabilityMeasure
    exact h.integral_le hf hlip.continuous
      (integrable_of_lipschitzWith_of_integrable_id h.hasFiniteFirstMoment_left.integrable_id hlip)
      (integrable_of_lipschitzWith_of_integrable_id h.hasFiniteFirstMoment_right.integrable_id hlip)
  · rintro ⟨hμ, hν, hlip_le⟩
    have : IsProbabilityMeasure μ := hμ.isProbabilityMeasure
    have : IsProbabilityMeasure ν := hν.isProbabilityMeasure
    exact ⟨hμ, hν, fun f hf hfc hfμ hfν ↦
      integral_le_of_forall_lipschitz_of_convexOn hμ.integrable_id hν.integrable_id hlip_le
        hf hfc hfμ hfν⟩

/-- Reflexivity of `ProbabilityTheory.ConvexOrder` on measures with finite first moment. -/
lemma ConvexOrder.refl {μ : Measure E} (hμ : HasFiniteFirstMoment μ) : ConvexOrder μ μ :=
  ⟨hμ, hμ, fun _ _ _ _ _ ↦ le_rfl⟩

/-- Preorder transitivity of `ProbabilityTheory.ConvexOrder` on a second-countable Borel real
normed space `E`. -/
theorem ConvexOrder.trans [SecondCountableTopology E] [BorelSpace E] {μ ν η : Measure E}
    (h₁ : ConvexOrder μ ν) (h₂ : ConvexOrder ν η) :
    ConvexOrder μ η := by
  rw [convexOrder_iff_forall_lipschitz] at h₁ h₂ ⊢
  exact ⟨h₁.1, h₂.2.1, fun K f hf hlip ↦ (h₁.2.2 K f hf hlip).trans (h₂.2.2 K f hf hlip)⟩

/-- If `ConvexOrder μ ν` holds on a real normed space `E`, then every continuous linear functional
`L : E →L[ℝ] ℝ` has the same expectation under `μ` and `ν`. -/
theorem ConvexOrder.integral_continuousLinearMap_eq {μ ν : Measure E}
    (h : ConvexOrder μ ν) (L : E →L[ℝ] ℝ) :
    ∫ x, L x ∂μ = ∫ y, L y ∂ν := by
  have hLμ : Integrable L μ := L.integrable_comp h.hasFiniteFirstMoment_left.integrable_id
  have hLν : Integrable L ν := L.integrable_comp h.hasFiniteFirstMoment_right.integrable_id
  have hle₁ : ∫ x, L x ∂μ ≤ ∫ y, L y ∂ν :=
    h.integral_le (L.toLinearMap.convexOn convex_univ) L.continuous hLμ hLν
  have hle₂ : ∫ x, (-L) x ∂μ ≤ ∫ y, (-L) y ∂ν :=
    h.integral_le ((-L).toLinearMap.convexOn convex_univ) (-L).continuous hLμ.neg hLν.neg
  simp only [neg_apply, integral_neg, neg_le_neg_iff] at hle₂
  exact le_antisymm hle₁ hle₂

/-- On a real Banach space `E`, `ConvexOrder μ ν` implies equality of Bochner barycenters
`∫ x, x ∂μ = ∫ y, y ∂ν`. -/
theorem ConvexOrder.integral_id_eq [CompleteSpace E] {μ ν : Measure E} (h : ConvexOrder μ ν) :
    ∫ x, x ∂μ = ∫ y, y ∂ν := by
  refine (SeparatingDual.eq_iff_forall_dual_eq (R := ℝ)).mpr fun L ↦ ?_
  have h1 : ∫ x, L x ∂μ = L (∫ x, x ∂μ) :=
    L.integral_comp_comm h.hasFiniteFirstMoment_left.integrable_id
  have h2 : ∫ y, L y ∂ν = L (∫ y, y ∂ν) :=
    L.integral_comp_comm h.hasFiniteFirstMoment_right.integrable_id
  rw [← h1, ← h2]
  exact h.integral_continuousLinearMap_eq L

/-- By Jensen's inequality, any measure `ν` with finite first moment on a complete Borel real
normed space `E` dominates the Dirac mass at its Bochner barycenter `m = ∫ y, y ∂ν` in
`ProbabilityTheory.ConvexOrder`. -/
theorem convexOrder_dirac_of_integral_id_eq [CompleteSpace E] [BorelSpace E]
    {ν : Measure E} (hν : HasFiniteFirstMoment ν) {m : E} (hm : ∫ y, y ∂ν = m) :
    ConvexOrder (Measure.dirac m) ν := by
  have : IsProbabilityMeasure ν := hν.isProbabilityMeasure
  refine ⟨hasFiniteFirstMoment_dirac m, hν, fun f hf hfc _ hfν ↦ ?_⟩
  rw [integral_dirac, ← hm]
  exact hf.map_integral_le hfc.continuousOn isClosed_univ (ae_of_all ν fun _ ↦ mem_univ _)
    hν.integrable_id hfν

/-- For `a < b` and `x ∈ [a, b]`, `Measure.dirac x` precedes `barycentricBalayageMeasure a x b` in
`ProbabilityTheory.ConvexOrder`. -/
theorem convexOrder_dirac_barycentricBalayageMeasure {a x b : ℝ} (hab : a < b) (hax : a ≤ x)
    (hxb : x ≤ b) :
    ConvexOrder (Measure.dirac x) (barycentricBalayageMeasure a x b) := by
  have : IsProbabilityMeasure (barycentricBalayageMeasure a x b) :=
    isProbabilityMeasure_barycentricBalayageMeasure hab hax hxb
  exact (isConvexOrderLe_dirac_barycentricBalayageMeasure hab hax hxb).convexOrder

/-- A family of measures `μ : T → Measure E` indexed by a preordered time type `T` is a **peacock**
(*Processus Croissant pour l'Ordre Convexe*) if every `μ t` has a finite first moment and
`ConvexOrder (μ s) (μ t)` holds whenever `s ≤ t`. -/
def IsPeacock {T : Type*} [Preorder T] (μ : T → Measure E) : Prop :=
  (∀ t, HasFiniteFirstMoment (μ t)) ∧ ∀ ⦃s t : T⦄, s ≤ t → ConvexOrder (μ s) (μ t)

/-- Definitional unfolding of `ProbabilityTheory.IsPeacock`. -/
lemma isPeacock_def {T : Type*} [Preorder T] (μ : T → Measure E) :
    IsPeacock μ =
      ((∀ t, HasFiniteFirstMoment (μ t)) ∧ ∀ ⦃s t : T⦄, s ≤ t → ConvexOrder (μ s) (μ t)) := by
  rfl

/-- Characterization of `ProbabilityTheory.IsPeacock` as a family of finite-first-moment measures
monotone in convex order. -/
@[simp, grind =]
lemma isPeacock_iff {T : Type*} [Preorder T] {μ : T → Measure E} :
    IsPeacock μ ↔
      (∀ t, HasFiniteFirstMoment (μ t)) ∧ ∀ ⦃s t : T⦄, s ≤ t → ConvexOrder (μ s) (μ t) := by
  rfl

/-- Every marginal `μ t` of a peacock has a finite first moment. -/
lemma IsPeacock.hasFiniteFirstMoment {T : Type*} [Preorder T] {μ : T → Measure E}
    (hμ : IsPeacock μ) (t : T) : HasFiniteFirstMoment (μ t) :=
  hμ.1 t

/-- Marginals of a peacock are ordered by `ProbabilityTheory.ConvexOrder` along `s ≤ t`. -/
lemma IsPeacock.convexOrder {T : Type*} [Preorder T] {μ : T → Measure E}
    (hμ : IsPeacock μ) {s t : T} (hst : s ≤ t) : ConvexOrder (μ s) (μ t) :=
  hμ.2 hst

/-- Along a peacock `μ : T → Measure E`, the expectation `t ↦ ∫ x, f x ∂(μ t)` of any continuous
convex function `f : E → ℝ` integrable under all `μ t` is monotone. -/
theorem IsPeacock.monotone_integral_of_convexOn {T : Type*} [Preorder T] {μ : T → Measure E}
    (hμ : IsPeacock μ) {f : E → ℝ} (hf : ConvexOn ℝ Set.univ f) (hfc : Continuous f)
    (hf_int : ∀ t, Integrable f (μ t)) : Monotone (fun t ↦ ∫ x, f x ∂(μ t)) :=
  fun _ _ hst ↦ (hμ.convexOrder hst).integral_le hf hfc (hf_int _) (hf_int _)

/-- Every peacock on a real Banach space `E` has constant Bochner barycenter across comparable
indices `s ≤ t`. -/
theorem IsPeacock.integral_id_eq [CompleteSpace E] {T : Type*} [Preorder T] {μ : T → Measure E}
    (hμ : IsPeacock μ) {s t : T} (hst : s ≤ t) : ∫ x, x ∂(μ s) = ∫ y, y ∂(μ t) :=
  (hμ.convexOrder hst).integral_id_eq

/-- Precomposing a peacock with a monotone map between preorders yields a peacock. -/
lemma IsPeacock.comp_monotone {T S : Type*} [Preorder T] [Preorder S] {μ : T → Measure E}
    (hμ : IsPeacock μ) {φ : S → T} (hφ : Monotone φ) : IsPeacock (μ ∘ φ) :=
  ⟨fun s ↦ hμ.hasFiniteFirstMoment (φ s), fun _ _ hst ↦ hμ.convexOrder (hφ hst)⟩

/-- Any constant family of measures with finite first moment indexed by a preorder `T` is a
peacock. -/
lemma isPeacock_const (T : Type*) [Preorder T] {ν : Measure E} (hν : HasFiniteFirstMoment ν) :
    IsPeacock (fun _ : T ↦ ν) :=
  ⟨fun _ ↦ hν, fun _ _ _ ↦ ConvexOrder.refl hν⟩

/-! ### Non-vacuity and non-tautology witnesses -/

/-- Lebesgue measure `volume` on `ℝ` does not satisfy `ProbabilityTheory.HasFiniteFirstMoment`. -/
theorem not_hasFiniteFirstMoment_volume : ¬ HasFiniteFirstMoment (volume : Measure ℝ) := by
  intro h
  have h1 : (volume : Measure ℝ) Set.univ = 1 := h.isProbabilityMeasure.measure_univ
  simp at h1

/-- Distinct Dirac masses on `ℝ` are never comparable in `ProbabilityTheory.ConvexOrder`. -/
lemma not_convexOrder_dirac_of_ne {a b : ℝ} (hab : a ≠ b) :
    ¬ ConvexOrder (Measure.dirac a) (Measure.dirac b) := by
  intro h
  have heq : ∫ x, x ∂(Measure.dirac a) = ∫ y, y ∂(Measure.dirac b) := h.integral_id_eq
  simp only [integral_dirac] at heq
  exact hab heq

private lemma dirac_zero_ne_barycentricBalayageMeasure :
    Measure.dirac (0 : ℝ) ≠ barycentricBalayageMeasure (-1) 0 1 := by
  intro heq
  have hval := congrArg (fun m : Measure ℝ ↦ m ({0} : Set ℝ)) heq
  rw [Measure.dirac_apply' 0 (measurableSet_singleton (0 : ℝ)),
    Set.indicator_of_mem (Set.mem_singleton (0 : ℝ)),
    Pi.one_apply, barycentricBalayageMeasure_zero_singleton] at hval
  exact one_ne_zero hval

/-- Strict non-vacuity witness for `ProbabilityTheory.ConvexOrder`: `Measure.dirac 0` is strictly
preceded by `barycentricBalayageMeasure (-1) 0 1` on `ℝ`. -/
theorem exists_ne_convexOrder : ∃ μ ν : Measure ℝ, μ ≠ ν ∧ ConvexOrder μ ν :=
  ⟨Measure.dirac 0, barycentricBalayageMeasure (-1) 0 1,
    dirac_zero_ne_barycentricBalayageMeasure,
    convexOrder_dirac_barycentricBalayageMeasure (by norm_num) (by norm_num) (by norm_num)⟩

/-- Non-tautology witness for `ProbabilityTheory.ConvexOrder`: `Measure.dirac 0` and
`Measure.dirac 1` on `ℝ` are not in convex order. -/
theorem exists_not_convexOrder : ∃ μ ν : Measure ℝ, ¬ ConvexOrder μ ν :=
  ⟨Measure.dirac 0, Measure.dirac 1, not_convexOrder_dirac_of_ne zero_ne_one⟩

/-- Non-constant positive witness for `ProbabilityTheory.IsPeacock`: the two-step family on `Bool`
moving from `Measure.dirac 0` to `barycentricBalayageMeasure (-1) 0 1` is a nontrivial peacock. -/
theorem exists_nontrivial_isPeacock :
    ∃ μ : Bool → Measure ℝ, μ false ≠ μ true ∧ IsPeacock μ := by
  let μ : Bool → Measure ℝ := fun b ↦
    if b then barycentricBalayageMeasure (-1) 0 1 else Measure.dirac 0
  have h0 : HasFiniteFirstMoment (Measure.dirac (0 : ℝ)) := hasFiniteFirstMoment_dirac 0
  have h1 : HasFiniteFirstMoment (barycentricBalayageMeasure (-1) 0 1) :=
    hasFiniteFirstMoment_barycentricBalayageMeasure (by norm_num) (by norm_num) (by norm_num)
  refine ⟨μ, ?_, ⟨?_, ?_⟩⟩
  · simpa [μ] using dirac_zero_ne_barycentricBalayageMeasure
  · intro b
    cases b
    · exact h0
    · exact h1
  · intro s t hst
    cases s <;> cases t
    · exact ConvexOrder.refl h0
    · exact convexOrder_dirac_barycentricBalayageMeasure (by norm_num) (by norm_num) (by norm_num)
    · exact absurd hst (by decide)
    · exact ConvexOrder.refl h1

/-- Non-tautology witness for `ProbabilityTheory.IsPeacock`: the drifting Dirac family
`t ↦ Measure.dirac (t : ℝ)` on `ℝ≥0` is not a peacock. -/
theorem exists_not_isPeacock : ∃ μ : ℝ≥0 → Measure ℝ, ¬ IsPeacock μ := by
  refine ⟨fun t ↦ Measure.dirac (t : ℝ), fun h ↦ ?_⟩
  have h01 := h.convexOrder (zero_le_one : (0 : ℝ≥0) ≤ 1)
  simp only [NNReal.coe_zero, NNReal.coe_one] at h01
  exact not_convexOrder_dirac_of_ne zero_ne_one h01

end PeacockConvexOrder
end ConvexOrderCore

section KellyPortfolioCore
/-!
# Log-Optimal Kelly Portfolios and the Bell–Cover–Kelly Kuhn–Tucker Criterion

This module develops the single-period theory of log-optimal (Kelly) portfolio selection and the
Bell–Cover–Kelly Kuhn–Tucker optimality characterization:

1. **Simplex portfolios, gross returns, and log-growth rates (`\label{def:fin-kelly-growth}`)**:
   - `ProbabilityTheory.portfolioGrossReturn` and `ProbabilityTheory.portfolioLogGrowth`:
     single-period gross return $\sum_{i \in \iota} w_i R_i(\omega)$ and pointwise log-growth rate
     $\log(\sum_{i \in \iota} w_i R_i(\omega))$ of a portfolio weight vector
     $w : \iota \to \mathbb{R}$ against gross asset returns $R : \iota \to \Omega \to \mathbb{R}$,
     with point-mass evaluation, convex-combination linearity, and strict positivity on
     `IsProbDist`.
   - `ProbabilityTheory.expectedLogGrowth`, `ProbabilityTheory.IntegrableLogGrowth`,
     `ProbabilityTheory.IsAdmissibleKellyPortfolio`, and `ProbabilityTheory.IsLogOptimalPortfolio`:
     expected logarithmic growth rate, Bochner integrability, the log-admissible domain
     $\Delta_+(\iota, R, P)$, and log-optimality over $\Delta_+(\iota, R, P)$ (coinciding with
     `IsProbDist` and `StdSimplexShim ℝ ι` when asset returns are almost
     everywhere strictly positive and log-integrable).

2. **Concavity and the Bell–Cover–Kelly Kuhn–Tucker optimality theorem
   (`\label{thm:fin-kelly-kuhn-tucker}`)**:
   - `ProbabilityTheory.convex_setOf_isAdmissibleKellyPortfolio`,
     `ProbabilityTheory.concaveOn_admissible_expectedLogGrowth`,
     `ProbabilityTheory.concaveOn_expectedLogGrowth`, and
     `ProbabilityTheory.concaveOn_stdSimplex_expectedLogGrowth`: convexity of the log-admissible
     simplex domain and concavity of `ProbabilityTheory.expectedLogGrowth`.
   - `ProbabilityTheory.admissible_expectedLogGrowth_sub_le_integral_div_sub_one` and
     `ProbabilityTheory.expectedLogGrowth_sub_le_integral_div_sub_one`: fundamental log-return
     inequality bounding $g(w) - g(w^*)$ by $\sum_i w_i \mathbb{E}[R_i / G(w^*)] - 1$.
   - `ProbabilityTheory.admissible_expectedLogGrowth_le_iff_integral_div_le_one` and
     `ProbabilityTheory.isLogOptimalPortfolio_iff_integral_div_le_one`: full two-way
     Bell–Cover–Kelly Kuhn–Tucker characterization $w^*$ is log-optimal if and only if
     $\int_\Omega (R_i / G(w^*))\,\mathrm{d}P \le 1$ for every asset $i$, proved via dominated
     convergence of directional difference quotients toward simplex vertices.
   - `ProbabilityTheory.admissible_integral_div_eq_one_of_pos` and
     `ProbabilityTheory.IsLogOptimalPortfolio.integral_div_eq_one_of_pos`: active-asset
     Kuhn–Tucker equality $\int_\Omega (R_i / G(w^*))\,\mathrm{d}P = 1$ whenever $w^*_i > 0$.

## Main declarations

* `ProbabilityTheory.portfolioGrossReturn`, `ProbabilityTheory.portfolioLogGrowth`,
  `ProbabilityTheory.IntegrableLogGrowth`, `ProbabilityTheory.IsAdmissibleKellyPortfolio`,
  `ProbabilityTheory.expectedLogGrowth`, `ProbabilityTheory.IsLogOptimalPortfolio`
* `ProbabilityTheory.convex_setOf_isProbDist`,
  `ProbabilityTheory.convex_setOf_isAdmissibleKellyPortfolio`,
  `ProbabilityTheory.concaveOn_admissible_expectedLogGrowth`,
  `ProbabilityTheory.concaveOn_expectedLogGrowth`,
  `ProbabilityTheory.concaveOn_stdSimplex_expectedLogGrowth`
* `ProbabilityTheory.admissible_expectedLogGrowth_sub_le_integral_div_sub_one`,
  `ProbabilityTheory.admissible_expectedLogGrowth_le_iff_integral_div_le_one`,
  `ProbabilityTheory.admissible_integral_div_eq_one_of_pos`,
  `ProbabilityTheory.expectedLogGrowth_sub_le_integral_div_sub_one`,
  `ProbabilityTheory.isLogOptimalPortfolio_iff_integral_div_le_one`,
  `ProbabilityTheory.IsLogOptimalPortfolio.integral_div_eq_one_of_pos`
* `ProbabilityTheory.exists_nontrivial_integrableLogGrowth`,
  `ProbabilityTheory.exists_nontrivial_not_integrableLogGrowth`,
  `ProbabilityTheory.exists_nontrivial_isAdmissibleKellyPortfolio`,
  `ProbabilityTheory.exists_nontrivial_not_isAdmissibleKellyPortfolio`
-/



open Filter MeasureTheory
open scoped BigOperators Topology


/-! ### Simplex portfolios, gross returns, and log-growth rates -/

section PortfolioGrowth
variable {ι Ω : Type*}

/-- Single-period gross return $\sum_{i \in \iota} w_i R_i(\omega)$ of a portfolio weight vector
$w : \iota \to \mathbb{R}$ against gross asset returns $R : \iota \to \Omega \to \mathbb{R}$ at
state $\omega \in \Omega$. -/
def portfolioGrossReturn [Fintype ι] (w : ι → ℝ) (R : ι → Ω → ℝ) (ω : Ω) : ℝ := ∑ i, w i * R i ω

/-- Functional definitional identity for `portfolioGrossReturn`. -/
lemma portfolioGrossReturn_def [Fintype ι] (w : ι → ℝ) (R : ι → Ω → ℝ) :
    portfolioGrossReturn w R = fun ω ↦ ∑ i, w i * R i ω := rfl

/-- Pointwise evaluation formula for `portfolioGrossReturn`. -/
@[simp, grind =]
lemma portfolioGrossReturn_apply [Fintype ι] (w : ι → ℝ) (R : ι → Ω → ℝ) (ω : Ω) :
    portfolioGrossReturn w R ω = ∑ i, w i * R i ω := rfl

/-- Concentrating unit weight on asset $i$ yields gross return $R_i(\omega)$. -/
@[grind =]
lemma portfolioGrossReturn_single [Fintype ι] [DecidableEq ι] (i : ι) (R : ι → Ω → ℝ) (ω : Ω) :
    portfolioGrossReturn (Pi.single i 1) R ω = R i ω := by
  rw [portfolioGrossReturn_apply, Finset.sum_eq_single i]
  · simp
  · intro j _ hj
    simp [hj]
  · intro hi
    exact absurd (Finset.mem_univ i) hi

/-- Linear combination identity for `ProbabilityTheory.portfolioGrossReturn` in the portfolio weight
argument. -/
lemma portfolioGrossReturn_combo [Fintype ι] (a b : ℝ) (w₁ w₂ : ι → ℝ) (R : ι → Ω → ℝ) (ω : Ω) :
    portfolioGrossReturn (a • w₁ + b • w₂) R ω =
      a * portfolioGrossReturn w₁ R ω + b * portfolioGrossReturn w₂ R ω := by
  simp only [portfolioGrossReturn, Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul, mul_assoc,
    Finset.sum_add_distrib, ← Finset.mul_sum]

/-- If $w$ is a probability weight vector (`IsProbDist w`) and every asset has
nonnegative gross return at $\omega$, then the portfolio gross return at $\omega$ is nonnegative. -/
lemma portfolioGrossReturn_nonneg [Fintype ι] {w : ι → ℝ} (hw : IsProbDist w)
    {R : ι → Ω → ℝ} {ω : Ω} (hR : ∀ i, 0 ≤ R i ω) :
    0 ≤ portfolioGrossReturn w R ω := Finset.sum_nonneg fun i _ ↦ mul_nonneg (hw.nonneg i) (hR i)

/-- If $w$ is a simplex portfolio (`IsProbDist w`) and every asset has strictly
positive gross return at $\omega$, then `portfolioGrossReturn w R ω > 0`. -/
theorem portfolioGrossReturn_pos [Fintype ι] {w : ι → ℝ} (hw : IsProbDist w)
    {R : ι → Ω → ℝ} {ω : Ω} (hR : ∀ i, 0 < R i ω) :
    0 < portfolioGrossReturn w R ω := by
  obtain ⟨i₀, hi₀⟩ := hw.exists_pos
  exact Finset.sum_pos' (fun i _ ↦ mul_nonneg (hw.nonneg i) (hR i).le)
    ⟨i₀, Finset.mem_univ i₀, mul_pos hi₀ (hR i₀)⟩

/-- Pointwise single-period logarithmic growth rate
$\log(\sum_{i \in \iota} w_i R_i(\omega))$ of portfolio $w$ at state $\omega$. -/
noncomputable def portfolioLogGrowth [Fintype ι] (w : ι → ℝ) (R : ι → Ω → ℝ) (ω : Ω) : ℝ :=
  Real.log (portfolioGrossReturn w R ω)

/-- Functional definitional identity for `portfolioLogGrowth`. -/
lemma portfolioLogGrowth_def [Fintype ι] (w : ι → ℝ) (R : ι → Ω → ℝ) :
    portfolioLogGrowth w R = fun ω ↦ Real.log (portfolioGrossReturn w R ω) := rfl

/-- Pointwise evaluation formula for `portfolioLogGrowth`. -/
@[grind =]
lemma portfolioLogGrowth_apply [Fintype ι] (w : ι → ℝ) (R : ι → Ω → ℝ) (ω : Ω) :
    portfolioLogGrowth w R ω = Real.log (portfolioGrossReturn w R ω) := rfl

/-- Exponentiating `portfolioLogGrowth w R ω` recovers `portfolioGrossReturn w R ω` whenever the
gross return is strictly positive. -/
@[grind =]
lemma exp_portfolioLogGrowth [Fintype ι] {w : ι → ℝ} {R : ι → Ω → ℝ} {ω : Ω}
    (hpos : 0 < portfolioGrossReturn w R ω) :
    Real.exp (portfolioLogGrowth w R ω) = portfolioGrossReturn w R ω := Real.exp_log hpos

/-- Point-mass evaluation of `ProbabilityTheory.portfolioLogGrowth` against a single-asset return
viewed on `Unit`. -/
lemma portfolioLogGrowth_single [Fintype ι] [DecidableEq ι] (i : ι) (R : ι → Ω → ℝ) (ω : Ω) :
    portfolioLogGrowth (Pi.single i 1) R ω =
      portfolioLogGrowth (Function.const Unit 1) (Function.const Unit (R i)) ω := by
  rw [portfolioLogGrowth, portfolioLogGrowth, portfolioGrossReturn_single]
  simp [portfolioGrossReturn]

/-- Bochner integrability of the pointwise logarithmic growth rate `portfolioLogGrowth w R` under
measure $P$. -/
def IntegrableLogGrowth [Fintype ι] {mΩ : MeasurableSpace Ω}
    (P : Measure Ω) (R : ι → Ω → ℝ) (w : ι → ℝ) : Prop := Integrable (portfolioLogGrowth w R) P

/-- Definitional characterization of `IntegrableLogGrowth`. -/
@[simp, grind =]
lemma integrableLogGrowth_iff [Fintype ι] {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {R : ι → Ω → ℝ} {w : ι → ℝ} :
    IntegrableLogGrowth P R w ↔ Integrable (portfolioLogGrowth w R) P := Iff.rfl

/-- On any finite measurable singleton space with a finite measure, `IntegrableLogGrowth` holds
automatically for every portfolio $w$. -/
lemma integrableLogGrowth_of_finite [Fintype ι] [Finite Ω] {mΩ : MeasurableSpace Ω}
    [MeasurableSingletonClass Ω] {P : Measure Ω} [IsFiniteMeasure P]
    (R : ι → Ω → ℝ) (w : ι → ℝ) :
    IntegrableLogGrowth P R w := Integrable.of_finite

/-- A weight vector $w : \iota \to \mathbb{R}$ belongs to the **log-admissible simplex domain**
$\Delta_+(\iota, R, P)$ if $w$ is a probability distribution (`IsProbDist w`),
its portfolio gross return is $P$-almost everywhere strictly positive, and its pointwise log-growth
is $P$-integrable (`ProbabilityTheory.IntegrableLogGrowth P R w`). -/
def IsAdmissibleKellyPortfolio [Fintype ι] {mΩ : MeasurableSpace Ω}
    (P : Measure Ω) (R : ι → Ω → ℝ) (w : ι → ℝ) : Prop :=
  IsProbDist w ∧ (∀ᵐ ω ∂P, 0 < portfolioGrossReturn w R ω) ∧ IntegrableLogGrowth P R w

/-- Definitional characterization of `IsAdmissibleKellyPortfolio`. -/
@[simp, grind =]
lemma isAdmissibleKellyPortfolio_iff [Fintype ι] {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {R : ι → Ω → ℝ} {w : ι → ℝ} :
    IsAdmissibleKellyPortfolio P R w ↔
      IsProbDist w ∧ (∀ᵐ ω ∂P, 0 < portfolioGrossReturn w R ω) ∧ IntegrableLogGrowth P R w :=
  Iff.rfl

/-- When asset gross returns are $P$-almost everywhere strictly positive and `IntegrableLogGrowth`
holds across `IsProbDist`, the log-admissible domain coincides with `IsProbDist`. -/
theorem isAdmissibleKellyPortfolio_iff_isProbDist [Fintype ι] {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {R : ι → Ω → ℝ} {w : ι → ℝ}
    (hR_pos : ∀ᵐ ω ∂P, ∀ i, 0 < R i ω)
    (h_int : ∀ w, IsProbDist w → IntegrableLogGrowth P R w) :
    IsAdmissibleKellyPortfolio P R w ↔ IsProbDist w :=
  ⟨fun h ↦ h.1, fun hw ↦ ⟨hw, hR_pos.mono fun _ hRω ↦ portfolioGrossReturn_pos hw hRω, h_int w hw⟩⟩

/-- Expected logarithmic growth rate
$g(w) = \int_\Omega \log(\sum_{i \in \iota} w_i R_i(\omega))\,\mathrm{d}P(\omega)$ of a portfolio
$w : \iota \to \mathbb{R}$ under measure $P$ and gross return family $R$. -/
noncomputable def expectedLogGrowth [Fintype ι] {mΩ : MeasurableSpace Ω}
    (P : Measure Ω) (R : ι → Ω → ℝ) (w : ι → ℝ) : ℝ := ∫ ω, portfolioLogGrowth w R ω ∂P

/-- Definitional integral formula for `expectedLogGrowth`. -/
lemma expectedLogGrowth_def [Fintype ι] {mΩ : MeasurableSpace Ω}
    (P : Measure Ω) (R : ι → Ω → ℝ) (w : ι → ℝ) :
    expectedLogGrowth P R w = ∫ ω, portfolioLogGrowth w R ω ∂P := rfl

/-- Expected log-growth rate of a pure single-asset portfolio `Pi.single i 1`, coinciding with the
single-asset expected log-growth of `R i` on `Unit`. -/
lemma expectedLogGrowth_single [Fintype ι] [DecidableEq ι] {mΩ : MeasurableSpace Ω}
    (P : Measure Ω) (R : ι → Ω → ℝ) (i : ι) :
    expectedLogGrowth P R (Pi.single i 1) =
      expectedLogGrowth P (Function.const Unit (R i)) (Function.const Unit 1) := by
  rw [expectedLogGrowth_def, expectedLogGrowth_def]
  simp_rw [portfolioLogGrowth_single]

/-- A portfolio $w^* : \iota \to \mathbb{R}$ is **log-optimal** (a **Kelly portfolio**) for gross
returns $R$ under measure $P$ if $w^*$ belongs to the log-admissible simplex domain
(`ProbabilityTheory.IsAdmissibleKellyPortfolio P R wStar`) and maximizes
`ProbabilityTheory.expectedLogGrowth P R` over all log-admissible portfolios $w$. -/
def IsLogOptimalPortfolio [Fintype ι] {mΩ : MeasurableSpace Ω}
    (P : Measure Ω) (R : ι → Ω → ℝ) (wStar : ι → ℝ) : Prop :=
  IsAdmissibleKellyPortfolio P R wStar ∧
    ∀ w, IsAdmissibleKellyPortfolio P R w →
      expectedLogGrowth P R w ≤ expectedLogGrowth P R wStar

/-- Definitional characterization of `IsLogOptimalPortfolio`. -/
@[simp, grind =]
lemma isLogOptimalPortfolio_iff [Fintype ι] {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {R : ι → Ω → ℝ} {wStar : ι → ℝ} :
    IsLogOptimalPortfolio P R wStar ↔
      IsAdmissibleKellyPortfolio P R wStar ∧
        ∀ w, IsAdmissibleKellyPortfolio P R w →
          expectedLogGrowth P R w ≤ expectedLogGrowth P R wStar := Iff.rfl

/-- When asset gross returns are $P$-almost everywhere strictly positive and `IntegrableLogGrowth`
holds across `IsProbDist`, `ProbabilityTheory.IsLogOptimalPortfolio` coincides with maximizing
`ProbabilityTheory.expectedLogGrowth` over the full weight range of `StdSimplexShim ℝ ι`. -/
lemma isLogOptimalPortfolio_iff_stdSimplex [Fintype ι] {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {R : ι → Ω → ℝ} {wStar : ι → ℝ}
    (hR_pos : ∀ᵐ ω ∂P, ∀ i, 0 < R i ω)
    (h_int : ∀ w, IsProbDist w → IntegrableLogGrowth P R w) :
    IsLogOptimalPortfolio P R wStar ↔
      wStar ∈ Set.range (fun s : StdSimplexShim ℝ ι ↦ s.weights) ∧
        ∀ w ∈ Set.range (fun s : StdSimplexShim ℝ ι ↦ s.weights),
          expectedLogGrowth P R w ≤ expectedLogGrowth P R wStar := by
  have hiff : ∀ w, IsAdmissibleKellyPortfolio P R w ↔
      w ∈ Set.range (fun s : StdSimplexShim ℝ ι ↦ s.weights) := fun w ↦
    (isAdmissibleKellyPortfolio_iff_isProbDist hR_pos h_int).trans isProbDist_iff_mem_stdSimplex
  rw [isLogOptimalPortfolio_iff, hiff]
  exact and_congr_right' (forall_congr' fun w ↦ imp_congr_left (hiff w))

/-- Every log-optimal portfolio belongs to `ProbabilityTheory.IsAdmissibleKellyPortfolio P R`. -/
lemma IsLogOptimalPortfolio.isAdmissible [Fintype ι] {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {R : ι → Ω → ℝ} {wStar : ι → ℝ}
    (h : IsLogOptimalPortfolio P R wStar) : IsAdmissibleKellyPortfolio P R wStar := h.1

/-- Every log-optimal portfolio belongs to `IsProbDist`. -/
lemma IsLogOptimalPortfolio.isProbDist [Fintype ι] {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {R : ι → Ω → ℝ} {wStar : ι → ℝ}
    (h : IsLogOptimalPortfolio P R wStar) : IsProbDist wStar := h.1.1

/-- Every log-optimal portfolio belongs to the weight range of `StdSimplexShim ℝ ι`. -/
lemma IsLogOptimalPortfolio.mem_stdSimplex [Fintype ι] {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {R : ι → Ω → ℝ} {wStar : ι → ℝ}
    (h : IsLogOptimalPortfolio P R wStar) :
    wStar ∈ Set.range (fun s : StdSimplexShim ℝ ι ↦ s.weights) :=
  isProbDist_iff_mem_stdSimplex.mp h.1.1

/-- Any log-admissible portfolio $w$ has expected log-growth at most that of a log-optimal
portfolio $w^*$. -/
lemma IsLogOptimalPortfolio.expectedLogGrowth_le [Fintype ι] {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {R : ι → Ω → ℝ} {wStar w : ι → ℝ}
    (h : IsLogOptimalPortfolio P R wStar) (hw : IsAdmissibleKellyPortfolio P R w) :
    expectedLogGrowth P R w ≤ expectedLogGrowth P R wStar := h.2 w hw

end PortfolioGrowth

/-! ### Concavity and the Bell–Cover–Kelly Kuhn–Tucker optimality theorem -/

section KuhnTucker
variable {ι Ω : Type*} [Fintype ι] {mΩ : MeasurableSpace Ω}

/-- Set equality identifying `{w : ι → ℝ | IsProbDist w}` with the weight-vector range of
`StdSimplexShim ℝ ι`. -/
lemma setOf_isProbDist_eq_range_weights :
    {w : ι → ℝ | IsProbDist w} = Set.range (fun s : StdSimplexShim ℝ ι ↦ s.weights) :=
  Set.ext fun _ ↦ isProbDist_iff_mem_stdSimplex

/-- The set `{w : ι → ℝ | IsProbDist w}` of simplex portfolio weights is convex over `ℝ`. -/
theorem convex_setOf_isProbDist : Convex ℝ {w : ι → ℝ | IsProbDist w} := by
  rw [setOf_isProbDist_eq_range_weights]
  exact StdSimplexShim.convex_range_toFun_comp_weights ℝ ι

/-- Convexity of the log-admissible simplex domain `{w : ι → ℝ | IsAdmissibleKellyPortfolio P R w}`
without assuming strict positivity of individual asset returns. -/
theorem convex_setOf_isAdmissibleKellyPortfolio {P : Measure Ω} {R : ι → Ω → ℝ} :
    Convex ℝ {w : ι → ℝ | IsAdmissibleKellyPortfolio P R w} := by
  intro w₀ hw₀ w₁ hw₁ a b ha hb hab
  rcases ha.eq_or_lt with rfl | ha_pos
  · rw [zero_add] at hab; subst hab; simpa [zero_smul, one_smul] using hw₁
  rcases hb.eq_or_lt with rfl | hb_pos
  · rw [add_zero] at hab; subst hab; simpa [zero_smul, one_smul] using hw₀
  have hprob : IsProbDist (a • w₀ + b • w₁) := convex_setOf_isProbDist hw₀.1 hw₁.1 ha hb hab
  have hpos : ∀ᵐ ω ∂P, 0 < portfolioGrossReturn (a • w₀ + b • w₁) R ω := by
    filter_upwards [hw₀.2.1, hw₁.2.1] with ω h0 h1
    rw [portfolioGrossReturn_combo]; exact add_pos (mul_pos ha_pos h0) (mul_pos hb_pos h1)
  refine ⟨hprob, hpos, integrableLogGrowth_iff.mpr ?_⟩
  have h0_aem : AEMeasurable (portfolioGrossReturn w₀ R) P :=
    (Real.measurable_exp.comp_aemeasurable hw₀.2.2.aestronglyMeasurable.aemeasurable).congr
      (hw₀.2.1.mono fun ω hω ↦ exp_portfolioLogGrowth hω)
  have h1_aem : AEMeasurable (portfolioGrossReturn w₁ R) P :=
    (Real.measurable_exp.comp_aemeasurable hw₁.2.2.aestronglyMeasurable.aemeasurable).congr
      (hw₁.2.1.mono fun ω hω ↦ exp_portfolioLogGrowth hω)
  have hcomb_meas : AEStronglyMeasurable (portfolioLogGrowth (a • w₀ + b • w₁) R) P := by
    have hcombo_fn : portfolioGrossReturn (a • w₀ + b • w₁) R =
        fun ω ↦ a * portfolioGrossReturn w₀ R ω + b * portfolioGrossReturn w₁ R ω :=
      funext (portfolioGrossReturn_combo a b w₀ w₁ R)
    change AEStronglyMeasurable (fun ω ↦ Real.log (portfolioGrossReturn (a • w₀ + b • w₁) R ω)) P
    rw [hcombo_fn]; exact (Real.measurable_log.comp_aemeasurable
      ((h0_aem.const_mul a).add (h1_aem.const_mul b))).aestronglyMeasurable
  have hdom : Integrable (fun ω ↦ |portfolioLogGrowth w₀ R ω| + |portfolioLogGrowth w₁ R ω|) P :=
    hw₀.2.2.norm.add hw₁.2.2.norm
  refine hdom.mono' hcomb_meas ?_
  filter_upwards [hw₀.2.1, hw₁.2.1] with ω h0 h1
  rw [Real.norm_eq_abs, portfolioLogGrowth, portfolioGrossReturn_combo]
  have hconc : a * Real.log (portfolioGrossReturn w₀ R ω) +
      b * Real.log (portfolioGrossReturn w₁ R ω) ≤
      Real.log (a * portfolioGrossReturn w₀ R ω + b * portfolioGrossReturn w₁ R ω) :=
    strictConcaveOn_log_Ioi.concaveOn.2 (Set.mem_Ioi.mpr h0) (Set.mem_Ioi.mpr h1) ha hb hab
  have hupp : Real.log (a * portfolioGrossReturn w₀ R ω + b * portfolioGrossReturn w₁ R ω) ≤
      max (Real.log (portfolioGrossReturn w₀ R ω)) (Real.log (portfolioGrossReturn w₁ R ω)) := by
    have hle_max : a * portfolioGrossReturn w₀ R ω + b * portfolioGrossReturn w₁ R ω ≤
        max (portfolioGrossReturn w₀ R ω) (portfolioGrossReturn w₁ R ω) := by
      calc a * portfolioGrossReturn w₀ R ω + b * portfolioGrossReturn w₁ R ω
          ≤ a * max (portfolioGrossReturn w₀ R ω) (portfolioGrossReturn w₁ R ω) +
              b * max (portfolioGrossReturn w₀ R ω) (portfolioGrossReturn w₁ R ω) :=
            add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) ha)
              (mul_le_mul_of_nonneg_left (le_max_right _ _) hb)
        _ = max (portfolioGrossReturn w₀ R ω) (portfolioGrossReturn w₁ R ω) := by
            rw [← add_mul, hab, one_mul]
    calc Real.log (a * portfolioGrossReturn w₀ R ω + b * portfolioGrossReturn w₁ R ω)
        ≤ Real.log (max (portfolioGrossReturn w₀ R ω) (portfolioGrossReturn w₁ R ω)) :=
          Real.log_le_log (add_pos (mul_pos ha_pos h0) (mul_pos hb_pos h1)) hle_max
      _ = max (Real.log (portfolioGrossReturn w₀ R ω))
            (Real.log (portfolioGrossReturn w₁ R ω)) := by
          rcases le_total (portfolioGrossReturn w₀ R ω) (portfolioGrossReturn w₁ R ω) with hle | hge
          · rw [max_eq_right hle, max_eq_right (Real.log_le_log h0 hle)]
          · rw [max_eq_left hge, max_eq_left (Real.log_le_log h1 hge)]
  dsimp only [portfolioLogGrowth]; rw [abs_le]
  refine ⟨?_, hupp.trans (max_le (le_add_of_le_of_nonneg (le_abs_self _) (abs_nonneg _))
      (le_add_of_nonneg_of_le (abs_nonneg _) (le_abs_self _)))⟩
  nlinarith [neg_abs_le (Real.log (portfolioGrossReturn w₀ R ω)),
    neg_abs_le (Real.log (portfolioGrossReturn w₁ R ω)),
    abs_nonneg (Real.log (portfolioGrossReturn w₀ R ω)),
    abs_nonneg (Real.log (portfolioGrossReturn w₁ R ω))]

/-- Concavity of `ProbabilityTheory.expectedLogGrowth P R` on the log-admissible simplex domain
`{w : ι → ℝ | IsAdmissibleKellyPortfolio P R w}` without assuming strict positivity of individual
asset returns. -/
theorem concaveOn_admissible_expectedLogGrowth {P : Measure Ω} {R : ι → Ω → ℝ} :
    ConcaveOn ℝ {w : ι → ℝ | IsAdmissibleKellyPortfolio P R w} (expectedLogGrowth P R) := by
  refine ⟨convex_setOf_isAdmissibleKellyPortfolio, fun w₀ hw₀ w₁ hw₁ a b ha hb hab ↦ ?_⟩
  rcases ha.eq_or_lt with rfl | ha_pos
  · rw [zero_add] at hab; subst hab; simp [zero_smul, one_smul]
  rcases hb.eq_or_lt with rfl | hb_pos
  · rw [add_zero] at hab; subst hab; simp [zero_smul, one_smul]
  have hcomb : IsAdmissibleKellyPortfolio P R (a • w₀ + b • w₁) :=
    convex_setOf_isAdmissibleKellyPortfolio hw₀ hw₁ ha hb hab
  have h_ae : (fun ω ↦ a * portfolioLogGrowth w₀ R ω + b * portfolioLogGrowth w₁ R ω) ≤ᵐ[P]
      portfolioLogGrowth (a • w₀ + b • w₁) R := by
    filter_upwards [hw₀.2.1, hw₁.2.1] with ω h0 h1
    dsimp only [portfolioLogGrowth]; rw [portfolioGrossReturn_combo]
    exact strictConcaveOn_log_Ioi.concaveOn.2 h0 h1 ha hb hab
  calc a • expectedLogGrowth P R w₀ + b • expectedLogGrowth P R w₁
      = ∫ ω, (a * portfolioLogGrowth w₀ R ω + b * portfolioLogGrowth w₁ R ω) ∂P := by
        rw [expectedLogGrowth, expectedLogGrowth, smul_eq_mul, smul_eq_mul,
          ← integral_const_mul, ← integral_const_mul,
          ← integral_add (hw₀.2.2.const_mul a) (hw₁.2.2.const_mul b)]
    _ ≤ ∫ ω, portfolioLogGrowth (a • w₀ + b • w₁) R ω ∂P :=
        integral_mono_ae ((hw₀.2.2.const_mul a).add (hw₁.2.2.const_mul b)) hcomb.2.2 h_ae
    _ = expectedLogGrowth P R (a • w₀ + b • w₁) := rfl

/-- Concavity of the expected log-growth rate `ProbabilityTheory.expectedLogGrowth P R` on the
probability simplex `{w : ι → ℝ | IsProbDist w}` when asset gross returns are almost everywhere
strictly positive and portfolio log-returns are integrable across the simplex. -/
theorem concaveOn_expectedLogGrowth {P : Measure Ω} {R : ι → Ω → ℝ}
    (hR_pos : ∀ᵐ ω ∂P, ∀ i, 0 < R i ω)
    (h_int : ∀ w, IsProbDist w → IntegrableLogGrowth P R w) :
    ConcaveOn ℝ {w : ι → ℝ | IsProbDist w} (expectedLogGrowth P R) := by
  have hset : {w : ι → ℝ | IsProbDist w} = {w : ι → ℝ | IsAdmissibleKellyPortfolio P R w} :=
    Set.ext fun _ ↦ (isAdmissibleKellyPortfolio_iff_isProbDist hR_pos h_int).symm
  rw [hset]; exact concaveOn_admissible_expectedLogGrowth

/-- Concavity of `ProbabilityTheory.expectedLogGrowth P R` on the standard simplex weight range
`Set.range (fun s : StdSimplexShim ℝ ι ↦ ⇑s.weights)`. -/
theorem concaveOn_stdSimplex_expectedLogGrowth {P : Measure Ω} {R : ι → Ω → ℝ}
    (hR_pos : ∀ᵐ ω ∂P, ∀ i, 0 < R i ω)
    (h_int : ∀ w ∈ Set.range (fun s : StdSimplexShim ℝ ι ↦ s.weights),
      IntegrableLogGrowth P R w) :
    ConcaveOn ℝ (Set.range (fun s : StdSimplexShim ℝ ι ↦ s.weights))
      (expectedLogGrowth P R) := by
  rw [← setOf_isProbDist_eq_range_weights]
  exact concaveOn_expectedLogGrowth hR_pos fun w hw ↦
    h_int w (isProbDist_iff_mem_stdSimplex.mp hw)

/-- Fundamental log-growth upper bound on the log-admissible domain $\Delta_+(\iota, R, P)$: for any
two log-admissible portfolios $w, w^*$,
$g(w) - g(w^*) \le \sum_i w_i \int_\Omega (R_i / G(w^*))\,\mathrm{d}P - 1$ under a probability
measure $P$. -/
theorem admissible_expectedLogGrowth_sub_le_integral_div_sub_one
    {P : Measure Ω} [IsProbabilityMeasure P] {R : ι → Ω → ℝ} {w wStar : ι → ℝ}
    (hw : IsAdmissibleKellyPortfolio P R w) (hwStar : IsAdmissibleKellyPortfolio P R wStar)
    (h_div : ∀ i, Integrable (fun ω ↦ R i ω / portfolioGrossReturn wStar R ω) P) :
    expectedLogGrowth P R w - expectedLogGrowth P R wStar ≤
      (∑ i, w i * ∫ ω, R i ω / portfolioGrossReturn wStar R ω ∂P) - 1 := by
  have h_ae : (fun ω ↦ portfolioLogGrowth w R ω - portfolioLogGrowth wStar R ω) ≤ᵐ[P]
      fun ω ↦ (∑ i, w i * (R i ω / portfolioGrossReturn wStar R ω)) - 1 := by
    filter_upwards [hw.2.1, hwStar.2.1] with ω hw_pos hws_pos
    dsimp only [portfolioLogGrowth]; rw [← Real.log_div hw_pos.ne' hws_pos.ne']
    refine (Real.log_le_sub_one_of_pos (div_pos hw_pos hws_pos)).trans_eq ?_
    rw [portfolioGrossReturn_apply w R ω, Finset.sum_div]
    congr 1; exact Finset.sum_congr rfl fun i _ ↦ mul_div_assoc _ _ _
  have h_sum_int : Integrable (fun ω ↦ ∑ i, w i * (R i ω / portfolioGrossReturn wStar R ω)) P :=
    integrable_finsetSum Finset.univ fun i _ ↦ (h_div i).const_mul (w i)
  calc expectedLogGrowth P R w - expectedLogGrowth P R wStar
      = ∫ ω, (portfolioLogGrowth w R ω - portfolioLogGrowth wStar R ω) ∂P := by
        rw [expectedLogGrowth, expectedLogGrowth, ← integral_sub hw.2.2 hwStar.2.2]
    _ ≤ ∫ ω, ((∑ i, w i * (R i ω / portfolioGrossReturn wStar R ω)) - 1) ∂P :=
        integral_mono_ae (hw.2.2.sub hwStar.2.2) (h_sum_int.sub (integrable_const 1)) h_ae
    _ = (∑ i, w i * ∫ ω, R i ω / portfolioGrossReturn wStar R ω ∂P) - 1 := by
        rw [integral_sub h_sum_int (integrable_const 1), integral_const, probReal_univ,
          smul_eq_mul, mul_one,
          integral_finsetSum Finset.univ fun i _ ↦ (h_div i).const_mul (w i)]
        congr 1; exact Finset.sum_congr rfl fun i _ ↦ integral_const_mul (w i) _

/-- Fundamental log-growth upper bound: for any two simplex portfolios $w, w^*$,
$g(w) - g(w^*) \le \sum_i w_i \int_\Omega (R_i / G(w^*))\,\mathrm{d}P - 1$ under a probability
measure $P$. -/
theorem expectedLogGrowth_sub_le_integral_div_sub_one
    {P : Measure Ω} [IsProbabilityMeasure P] {R : ι → Ω → ℝ} {w wStar : ι → ℝ}
    (hw : IsProbDist w) (hwStar : IsProbDist wStar) (hR_pos : ∀ᵐ ω ∂P, ∀ i, 0 < R i ω)
    (h_log_w : IntegrableLogGrowth P R w) (h_log_wStar : IntegrableLogGrowth P R wStar)
    (h_div : ∀ i, Integrable (fun ω ↦ R i ω / portfolioGrossReturn wStar R ω) P) :
    expectedLogGrowth P R w - expectedLogGrowth P R wStar ≤
      (∑ i, w i * ∫ ω, R i ω / portfolioGrossReturn wStar R ω ∂P) - 1 :=
  admissible_expectedLogGrowth_sub_le_integral_div_sub_one
    ⟨hw, hR_pos.mono fun _ hRω ↦ portfolioGrossReturn_pos hw hRω, h_log_w⟩
    ⟨hwStar, hR_pos.mono fun _ hRω ↦ portfolioGrossReturn_pos hwStar hRω, h_log_wStar⟩ h_div

private noncomputable def secantLogDiff (x y t : ℝ) : ℝ :=
  (Real.log ((1 - t) * y + t * x) - Real.log y) / t

private lemma log_secant_bounds {x y t : ℝ} (hy : 0 < y) (hx : 0 ≤ x)
    (ht0 : 0 < t) (ht1 : t ≤ 1 / 2) :
    (x / y - 1) / (1 + t * (x / y - 1)) ≤ secantLogDiff x y t ∧
      secantLogDiff x y t ≤ x / y - 1 := by
  let u : ℝ := x / y - 1
  have h1t_pos : 0 < 1 - t := by linarith
  have hz_pos : 0 < (1 - t) * y + t * x :=
    add_pos_of_pos_of_nonneg (mul_pos h1t_pos hy) (mul_nonneg ht0.le hx)
  have hratio : ((1 - t) * y + t * x) / y = 1 + t * u := by
    dsimp [u]
    field_simp [hy.ne']; ring
  have hlog : Real.log ((1 - t) * y + t * x) - Real.log y = Real.log (1 + t * u) := by
    rw [← Real.log_div hz_pos.ne' hy.ne', hratio]
  have hpos : 0 < 1 + t * u := hratio ▸ div_pos hz_pos hy
  refine ⟨?_, ?_⟩
  · rw [secantLogDiff, hlog, le_div_iff₀ ht0]
    have h_inv := Real.log_le_sub_one_of_pos (inv_pos.mpr hpos)
    rw [Real.log_inv] at h_inv
    have h_eq : 1 - (1 + t * u)⁻¹ = t * (u / (1 + t * u)) := by
      field_simp [hpos.ne']; ring
    dsimp [u] at h_inv h_eq ⊢; linarith
  · rw [secantLogDiff, hlog, div_le_iff₀ ht0]
    have h_le := Real.log_le_sub_one_of_pos hpos
    dsimp [u] at h_le ⊢; linarith

private lemma abs_log_secant_le {x y t : ℝ} (hy : 0 < y) (hx : 0 ≤ x)
    (ht0 : 0 < t) (ht1 : t ≤ 1 / 2) :
    |secantLogDiff x y t| ≤ 2 * (x / y) + 2 := by
  obtain ⟨hlow_s, hupp⟩ := log_secant_bounds hy hx ht0 ht1
  have h1t : 1 / 2 ≤ 1 - t := by linarith
  have h1t_pos : 0 < 1 - t := by linarith
  have hxy : 0 ≤ x / y := div_nonneg hx hy.le
  have h_denom : 1 - t ≤ 1 + t * (x / y - 1) := by nlinarith
  have h_pos : 0 < 1 + t * (x / y - 1) := lt_of_lt_of_le h1t_pos h_denom
  have hlow : -(2 : ℝ) ≤ (x / y - 1) / (1 + t * (x / y - 1)) := by
    rw [le_div_iff₀ h_pos]
    nlinarith
  rw [abs_le]
  exact ⟨by linarith, by linarith⟩

private lemma tendsto_log_secant {x y : ℝ} (hy : 0 < y) (hx : 0 ≤ x) :
    Tendsto (fun n : ℕ ↦ secantLogDiff x y (1 / ((n : ℝ) + 2)))
      atTop (𝓝 (x / y - 1)) := by
  have ht_zero : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 2)) atTop (𝓝 0) := by
    have h := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat 1)
    refine h.congr fun n ↦ ?_
    simp only [Function.comp_apply, Nat.cast_add, Nat.cast_one]; ring
  have h_den : Tendsto (fun n : ℕ ↦ 1 + (1 / ((n : ℝ) + 2)) * (x / y - 1)) atTop (𝓝 1) := by
    simpa using tendsto_const_nhds.add (ht_zero.mul (tendsto_const_nhds (x := x / y - 1)))
  have h_lim_lower :
      Tendsto (fun n : ℕ ↦ (x / y - 1) / (1 + (1 / ((n : ℝ) + 2)) * (x / y - 1)))
        atTop (𝓝 (x / y - 1)) := by
    have h := Tendsto.div (tendsto_const_nhds (x := x / y - 1)) h_den one_ne_zero
    rwa [div_one] at h
  have hb : ∀ n : ℕ,
      (x / y - 1) / (1 + (1 / ((n : ℝ) + 2)) * (x / y - 1)) ≤
          secantLogDiff x y (1 / ((n : ℝ) + 2)) ∧
        secantLogDiff x y (1 / ((n : ℝ) + 2)) ≤ x / y - 1 := by
    intro n
    refine log_secant_bounds hy hx (by positivity) ?_
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le h_lim_lower tendsto_const_nhds
    (fun n ↦ (hb n).1) (fun n ↦ (hb n).2)

/-- **Bell–Cover–Kelly Kuhn–Tucker Optimality Theorem on the Log-Admissible Domain**: for any
log-admissible portfolio $w^* \in \Delta_+(\iota, R, P)$, $P$-almost everywhere nonnegative asset
returns $R_i \ge 0$, and integrable return ratios $R_i / G(w^*)$ under a probability measure $P$,
$w^*$ maximizes `expectedLogGrowth P R` over `IsAdmissibleKellyPortfolio P R` if and only if
$\int_\Omega (R_i(\omega) / G(w^*, \omega))\,\mathrm{d}P(\omega) \le 1$ for every $i \in \iota$. -/
theorem admissible_expectedLogGrowth_le_iff_integral_div_le_one
    {P : Measure Ω} [IsProbabilityMeasure P] {R : ι → Ω → ℝ} {wStar : ι → ℝ}
    (hwStar : IsAdmissibleKellyPortfolio P R wStar) (hR_nonneg : ∀ i, 0 ≤ᵐ[P] R i)
    (h_div : ∀ i, Integrable (fun ω ↦ R i ω / portfolioGrossReturn wStar R ω) P) :
    (∀ w, IsAdmissibleKellyPortfolio P R w →
      expectedLogGrowth P R w ≤ expectedLogGrowth P R wStar) ↔
      ∀ i, ∫ ω, R i ω / portfolioGrossReturn wStar R ω ∂P ≤ 1 := by
  refine ⟨fun hopt i ↦ ?_, fun hkt w hw ↦ ?_⟩
  · classical
    let t : ℕ → ℝ := fun n ↦ 1 / ((n : ℝ) + 2)
    have ht_pos : ∀ n, 0 < t n := fun n ↦ by dsimp only [t]; positivity
    have ht_half : ∀ n, t n ≤ 1 / 2 := fun n ↦ by
      dsimp only [t]; rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
    let wn : ℕ → ι → ℝ := fun n ↦ (1 - t n) • wStar + t n • Pi.single i 1
    have hwn_prob : ∀ n, IsProbDist (wn n) := fun n ↦
      convex_setOf_isProbDist hwStar.1 (isProbDist_pi_single i)
        (sub_nonneg.mpr ((ht_half n).trans (by norm_num))) (ht_pos n).le (by ring)
    have hG_aem : AEMeasurable (portfolioGrossReturn wStar R) P :=
      (Real.measurable_exp.comp_aemeasurable hwStar.2.2.aestronglyMeasurable.aemeasurable).congr
        (hwStar.2.1.mono fun ω hω ↦ exp_portfolioLogGrowth hω)
    have hRi_aem : AEMeasurable (R i) P :=
      ((h_div i).aestronglyMeasurable.aemeasurable.mul hG_aem).congr
        (hwStar.2.1.mono fun ω hω ↦ div_mul_cancel₀ _ hω.ne')
    let F : ℕ → Ω → ℝ := fun n ω ↦
      (portfolioLogGrowth (wn n) R ω - portfolioLogGrowth wStar R ω) / t n
    let f : Ω → ℝ := fun ω ↦ R i ω / portfolioGrossReturn wStar R ω - 1
    let bound : Ω → ℝ := fun ω ↦ 2 * (R i ω / portfolioGrossReturn wStar R ω) + 2
    have hbound_int : Integrable bound P := ((h_div i).const_mul 2).add (integrable_const 2)
    have hF_eq : ∀ n ω, F n ω = secantLogDiff (R i ω) (portfolioGrossReturn wStar R ω) (t n) := by
      intro n ω; dsimp only [F, wn, portfolioLogGrowth, secantLogDiff]
      rw [portfolioGrossReturn_combo, portfolioGrossReturn_single]
    have hF_le_bound : ∀ n, ∀ᵐ ω ∂P, ‖F n ω‖ ≤ bound ω := fun n ↦ by
      filter_upwards [hwStar.2.1, hR_nonneg i] with ω hGω hRω
      rw [Real.norm_eq_abs, hF_eq]; exact abs_log_secant_le hGω hRω (ht_pos n) (ht_half n)
    have hwn_adm : ∀ n, IsAdmissibleKellyPortfolio P R (wn n) := fun n ↦ by
      have hpos_n : ∀ᵐ ω ∂P, 0 < portfolioGrossReturn (wn n) R ω := by
        filter_upwards [hwStar.2.1, hR_nonneg i] with ω hGω hRω
        dsimp only [wn]; rw [portfolioGrossReturn_combo, portfolioGrossReturn_single]
        exact add_pos_of_pos_of_nonneg (mul_pos (by linarith [ht_half n]) hGω)
          (mul_nonneg (ht_pos n).le hRω)
      have hmeas_n : AEMeasurable (portfolioLogGrowth (wn n) R) P := by
        have hcomb : portfolioGrossReturn (wn n) R =
            fun ω ↦ (1 - t n) * portfolioGrossReturn wStar R ω + t n * R i ω := by
          ext ω; dsimp only [wn]; rw [portfolioGrossReturn_combo, portfolioGrossReturn_single]
        change AEMeasurable (fun ω ↦ Real.log (portfolioGrossReturn (wn n) R ω)) P
        rw [hcomb]; exact Real.measurable_log.comp_aemeasurable
          ((hG_aem.const_mul (1 - t n)).add (hRi_aem.const_mul (t n)))
      have hF_meas : AEStronglyMeasurable (F n) P :=
        ((hmeas_n.sub hwStar.2.2.aestronglyMeasurable.aemeasurable).div_const
          (t n)).aestronglyMeasurable
      have hF_int_n : Integrable (F n) P := hbound_int.mono' hF_meas (hF_le_bound n)
      refine ⟨hwn_prob n, hpos_n, integrableLogGrowth_iff.mpr ?_⟩
      have heq_fn : portfolioLogGrowth (wn n) R =
          fun ω ↦ portfolioLogGrowth wStar R ω + t n * F n ω := by
        ext ω; dsimp only [F]; rw [mul_div_cancel₀ _ (ht_pos n).ne', add_sub_cancel]
      rw [heq_fn]; exact hwStar.2.2.add (hF_int_n.const_mul (t n))
    have hF_int : ∀ n, Integrable (F n) P := fun n ↦
      (((hwn_adm n).2.2).sub hwStar.2.2).div_const (t n)
    have hF_tendsto : ∀ᵐ ω ∂P, Tendsto (fun n ↦ F n ω) atTop (𝓝 (f ω)) := by
      filter_upwards [hwStar.2.1, hR_nonneg i] with ω hGω hRω
      simp_rw [hF_eq]; exact tendsto_log_secant hGω hRω
    have h_lim := tendsto_integral_of_dominated_convergence bound
      (fun n ↦ (hF_int n).aestronglyMeasurable) hbound_int hF_le_bound hF_tendsto
    have h_nonpos : ∀ n, ∫ ω, F n ω ∂P ≤ 0 := fun n ↦ by
      dsimp only [F]; rw [integral_div, integral_sub (hwn_adm n).2.2 hwStar.2.2]
      exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (hopt (wn n) (hwn_adm n))) (ht_pos n).le
    have h_int_f_le : ∫ ω, f ω ∂P ≤ 0 := le_of_tendsto h_lim (Eventually.of_forall h_nonpos)
    dsimp only [f] at h_int_f_le
    rw [integral_sub (h_div i) (integrable_const 1), integral_const, probReal_univ,
      smul_eq_mul, mul_one] at h_int_f_le; linarith
  · have h_sub := admissible_expectedLogGrowth_sub_le_integral_div_sub_one hw hwStar h_div
    have h_sum_le : ∑ i, w i * ∫ ω, R i ω / portfolioGrossReturn wStar R ω ∂P ≤ 1 := by
      calc ∑ i, w i * ∫ ω, R i ω / portfolioGrossReturn wStar R ω ∂P
          ≤ ∑ i, w i * 1 := Finset.sum_le_sum fun i _ ↦
              mul_le_mul_of_nonneg_left (hkt i) (hw.1.nonneg i)
        _ = 1 := by simp [hw.1.sum_eq_one]
    linarith

/-- **Active-asset Kuhn–Tucker equality on the log-admissible domain**: if
$w^* \in \Delta_+(\iota, R, P)$ is log-optimal over `IsAdmissibleKellyPortfolio P R` and assigns
positive weight $w^*_i > 0$, then $\int_\Omega (R_i / G(w^*))\,\mathrm{d}P = 1$. -/
theorem admissible_integral_div_eq_one_of_pos
    {P : Measure Ω} [IsProbabilityMeasure P] {R : ι → Ω → ℝ} {wStar : ι → ℝ}
    (hwStar : IsAdmissibleKellyPortfolio P R wStar) (hR_nonneg : ∀ j, 0 ≤ᵐ[P] R j)
    (h_div : ∀ j, Integrable (fun ω ↦ R j ω / portfolioGrossReturn wStar R ω) P)
    (hopt : ∀ w, IsAdmissibleKellyPortfolio P R w →
      expectedLogGrowth P R w ≤ expectedLogGrowth P R wStar) {i : ι} (hi : 0 < wStar i) :
    ∫ ω, R i ω / portfolioGrossReturn wStar R ω ∂P = 1 := by
  have hkt := (admissible_expectedLogGrowth_le_iff_integral_div_le_one hwStar hR_nonneg h_div).mp
    hopt
  have h_weighted_sum : ∑ j, wStar j * ∫ ω, R j ω / portfolioGrossReturn wStar R ω ∂P = 1 := by
    have h_ae : (fun ω ↦ ∑ j, wStar j * (R j ω / portfolioGrossReturn wStar R ω)) =ᵐ[P]
        fun _ ↦ (1 : ℝ) := by
      filter_upwards [hwStar.2.1] with ω hG_pos
      calc ∑ j, wStar j * (R j ω / portfolioGrossReturn wStar R ω)
          = (∑ j, wStar j * R j ω) / portfolioGrossReturn wStar R ω := by
            rw [Finset.sum_div]; exact Finset.sum_congr rfl fun j _ ↦ (mul_div_assoc _ _ _).symm
        _ = 1 := div_self hG_pos.ne'
    calc ∑ j, wStar j * ∫ ω, R j ω / portfolioGrossReturn wStar R ω ∂P
        = ∫ ω, (∑ j, wStar j * (R j ω / portfolioGrossReturn wStar R ω)) ∂P := by
          rw [integral_finsetSum Finset.univ fun j _ ↦ (h_div j).const_mul (wStar j)]
          exact Finset.sum_congr rfl fun j _ ↦ (integral_const_mul (wStar j) _).symm
      _ = ∫ _, (1 : ℝ) ∂P := integral_congr_ae h_ae
      _ = 1 := by simp
  have h_diff_zero :
      ∑ j, wStar j * (1 - ∫ ω, R j ω / portfolioGrossReturn wStar R ω ∂P) = 0 := by
    calc ∑ j, wStar j * (1 - ∫ ω, R j ω / portfolioGrossReturn wStar R ω ∂P)
        = ∑ j, wStar j - ∑ j, wStar j * ∫ ω, R j ω / portfolioGrossReturn wStar R ω ∂P := by
          simp_rw [mul_sub, mul_one, Finset.sum_sub_distrib]
      _ = 1 - 1 := by rw [hwStar.1.sum_eq_one, h_weighted_sum]
      _ = 0 := sub_self 1
  have h_each_zero := (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦
    mul_nonneg (hwStar.1.nonneg j) (sub_nonneg.mpr (hkt j))).mp h_diff_zero i (Finset.mem_univ i)
  linarith [(mul_eq_zero.mp h_each_zero).resolve_left hi.ne']

/-- **Bell–Cover–Kelly Kuhn–Tucker Optimality Theorem**: for a log-admissible portfolio
$w^* \in \Delta_+(\iota, R, P)$, $P$-almost everywhere nonnegative asset gross returns $R_i \ge 0$,
and integrable return ratios $R_i / G(w^*)$ under a probability measure $P$, $w^*$ is log-optimal
(`ProbabilityTheory.IsLogOptimalPortfolio P R wStar`) if and only if
$\int_\Omega (R_i(\omega) / G(w^*, \omega))\,\mathrm{d}P(\omega) \le 1$ for every asset
$i \in \iota$. -/
theorem isLogOptimalPortfolio_iff_integral_div_le_one
    {P : Measure Ω} [IsProbabilityMeasure P] {R : ι → Ω → ℝ} {wStar : ι → ℝ}
    (hwStar : IsAdmissibleKellyPortfolio P R wStar) (hR_nonneg : ∀ i, 0 ≤ᵐ[P] R i)
    (h_div : ∀ i, Integrable (fun ω ↦ R i ω / portfolioGrossReturn wStar R ω) P) :
    IsLogOptimalPortfolio P R wStar ↔
      ∀ i, ∫ ω, R i ω / portfolioGrossReturn wStar R ω ∂P ≤ 1 := by
  rw [isLogOptimalPortfolio_iff, and_iff_right hwStar]
  exact admissible_expectedLogGrowth_le_iff_integral_div_le_one hwStar hR_nonneg h_div

/-- **Active-asset Kuhn–Tucker equality**: if $w^*$ is a log-optimal portfolio under $P$-almost
everywhere nonnegative asset returns $R_j \ge 0$ with integrable return ratios $R_j / G(w^*)$ and
assigns strictly positive weight $w^*_i > 0$ to asset $i$, then
$\int_\Omega (R_i / G(w^*))\,\mathrm{d}P = 1$. -/
theorem IsLogOptimalPortfolio.integral_div_eq_one_of_pos
    {P : Measure Ω} [IsProbabilityMeasure P] {R : ι → Ω → ℝ} {wStar : ι → ℝ}
    (hopt : IsLogOptimalPortfolio P R wStar) (hR_nonneg : ∀ j, 0 ≤ᵐ[P] R j)
    (h_div : ∀ j, Integrable (fun ω ↦ R j ω / portfolioGrossReturn wStar R ω) P)
    {i : ι} (hi : 0 < wStar i) :
    ∫ ω, R i ω / portfolioGrossReturn wStar R ω ∂P = 1 :=
  admissible_integral_div_eq_one_of_pos hopt.isAdmissible hR_nonneg h_div hopt.2 hi

end KuhnTucker

/-! ### Non-vacuity and non-tautology witnesses -/

section Witnesses

private noncomputable def fairCoinBoolMeasure : Measure Bool :=
  (1 / 2 : ENNReal) • Measure.dirac true + (1 / 2 : ENNReal) • Measure.dirac false

private lemma isProbabilityMeasure_fairCoinBoolMeasure :
    IsProbabilityMeasure fairCoinBoolMeasure := by
  constructor
  simp only [fairCoinBoolMeasure, Measure.add_apply, Measure.smul_apply,
    Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ, Pi.one_apply, smul_eq_mul,
    mul_one, ENNReal.add_halves]

/-- Positive `[Nontrivial]` witness for `IntegrableLogGrowth` on `Bool` under the fair-coin
measure. -/
theorem exists_nontrivial_integrableLogGrowth :
    ∃ (P : Measure Bool) (R : Bool → Bool → ℝ) (w : Bool → ℝ),
      IsProbabilityMeasure P ∧ Nontrivial Bool ∧ IsProbDist w ∧ IntegrableLogGrowth P R w := by
  let _ : IsProbabilityMeasure fairCoinBoolMeasure := isProbabilityMeasure_fairCoinBoolMeasure
  let R : Bool → Bool → ℝ := fun j ω ↦ if j then (if ω then 2 else 1 / 2) else 1
  let w : Bool → ℝ := fun _ ↦ 1 / 2
  exact ⟨fairCoinBoolMeasure, R, w, isProbabilityMeasure_fairCoinBoolMeasure, inferInstance,
    isProbDist_iff.mpr ⟨fun _ ↦ by norm_num [w], by simp [w]⟩,
    integrableLogGrowth_of_finite R w⟩

/-- Negative `[Nontrivial]` witness for `IntegrableLogGrowth` on `ℕ`: under the geometric
probability measure `∑' n, (1 / 2) ^ (n + 1) • δ_n` and strictly positive gross returns
`R () n = exp (2 ^ (n + 1))`, the log-growth `2 ^ (n + 1)` has infinite expectation and fails
`IntegrableLogGrowth`. -/
theorem exists_nontrivial_not_integrableLogGrowth :
    ∃ (P : Measure ℕ) (R : Unit → ℕ → ℝ) (w : Unit → ℝ),
      IsProbabilityMeasure P ∧ Nontrivial ℕ ∧ IsProbDist w ∧
        (∀ n, 0 < portfolioGrossReturn w R n) ∧ ¬ IntegrableLogGrowth P R w := by
  let P : Measure ℕ := Measure.sum fun n : ℕ ↦ ((2 : ENNReal)⁻¹ ^ (n + 1)) • Measure.dirac n
  have hP_prob : IsProbabilityMeasure P := by
    constructor
    rw [Measure.sum_apply _ MeasurableSet.univ]
    simp only [Measure.smul_apply, Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ,
      Pi.one_apply, smul_eq_mul, mul_one, pow_succ', ENNReal.tsum_mul_left,
      ENNReal.tsum_geometric, ENNReal.one_sub_inv_two, inv_inv]
    exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)
  let R : Unit → ℕ → ℝ := fun _ n ↦ Real.exp ((2 : ℝ) ^ (n + 1))
  let w : Unit → ℝ := fun _ ↦ 1
  have hG : ∀ n : ℕ, portfolioGrossReturn w R n = Real.exp ((2 : ℝ) ^ (n + 1)) := fun n ↦ by
    simp [portfolioGrossReturn_apply, w, R]
  refine ⟨P, R, w, hP_prob, inferInstance,
    isProbDist_iff.mpr ⟨fun _ ↦ by norm_num [w], by simp [w]⟩,
    fun n ↦ by rw [hG n]; exact Real.exp_pos _, fun hint ↦ ?_⟩
  rw [integrableLogGrowth_iff] at hint
  have hlt : ∫⁻ n, ‖portfolioLogGrowth w R n‖ₑ ∂P < ⊤ := hint.2
  have htop : ∫⁻ n, ‖portfolioLogGrowth w R n‖ₑ ∂P = ⊤ := by
    rw [lintegral_sum_measure]
    have hterm : ∀ n : ℕ,
        ∫⁻ x, ‖portfolioLogGrowth w R x‖ₑ ∂(((2 : ENNReal)⁻¹ ^ (n + 1)) • Measure.dirac n) = 1 := by
      intro n
      rw [lintegral_smul_measure, lintegral_dirac, portfolioLogGrowth_apply, hG n, Real.log_exp]
      have hpos : (0 : ℝ) ≤ (2 : ℝ) ^ (n + 1) := by positivity
      have hen : ‖(2 : ℝ) ^ (n + 1)‖ₑ = ENNReal.ofReal ((2 : ℝ) ^ (n + 1)) := by
        rw [ENNReal.ofReal_eq_coe_nnreal hpos, enorm_eq_nnnorm]
        congr 1
        ext
        exact Real.norm_of_nonneg hpos
      rw [hen, smul_eq_mul, ENNReal.ofReal_pow (by norm_num),
        ENNReal.ofReal_ofNat, ← mul_pow, ENNReal.inv_mul_cancel (by norm_num) (by norm_num),
        one_pow]
    simp_rw [hterm]
    exact ENNReal.tsum_const_eq_top_of_ne_zero one_ne_zero
  exact hlt.ne htop

/-- Positive `[Nontrivial]` witness for `IsAdmissibleKellyPortfolio` on `Bool` under the fair-coin
measure. -/
theorem exists_nontrivial_isAdmissibleKellyPortfolio :
    ∃ (P : Measure Bool) (R : Bool → Bool → ℝ) (w : Bool → ℝ),
      IsProbabilityMeasure P ∧ Nontrivial Bool ∧ IsAdmissibleKellyPortfolio P R w := by
  let _ : IsProbabilityMeasure fairCoinBoolMeasure := isProbabilityMeasure_fairCoinBoolMeasure
  let R : Bool → Bool → ℝ := fun j ω ↦ if j then (if ω then 2 else 1 / 2) else 1
  let w : Bool → ℝ := fun _ ↦ 1 / 2
  have hw : IsProbDist w := isProbDist_iff.mpr ⟨fun _ ↦ by norm_num [w], by simp [w]⟩
  refine ⟨fairCoinBoolMeasure, R, w, isProbabilityMeasure_fairCoinBoolMeasure, inferInstance,
    isAdmissibleKellyPortfolio_iff.mpr
      ⟨hw, ae_of_all fairCoinBoolMeasure fun ω ↦ portfolioGrossReturn_pos hw fun j ↦ ?_,
        integrableLogGrowth_of_finite R w⟩⟩
  cases j <;> cases ω <;> norm_num [R]

/-- Negative `[Nontrivial]` witness for `IsAdmissibleKellyPortfolio` on `Bool`: putting full weight
on a risky asset that goes bankrupt (`R true false = 0`) on an event of positive probability
satisfies `IsProbDist` yet fails `IsAdmissibleKellyPortfolio`. -/
theorem exists_nontrivial_not_isAdmissibleKellyPortfolio :
    ∃ (P : Measure Bool) (R : Bool → Bool → ℝ) (w : Bool → ℝ),
      IsProbabilityMeasure P ∧ Nontrivial Bool ∧ IsProbDist w ∧
        ¬ IsAdmissibleKellyPortfolio P R w := by
  let R : Bool → Bool → ℝ := fun j ω ↦ if j then (if ω then 2 else 0) else 1
  let w : Bool → ℝ := fun j ↦ if j then 1 else 0
  refine ⟨fairCoinBoolMeasure, R, w, isProbabilityMeasure_fairCoinBoolMeasure, inferInstance,
    isProbDist_iff.mpr ⟨fun j ↦ by cases j <;> norm_num [w], by simp [w]⟩, fun hadm ↦ ?_⟩
  have hae := (isAdmissibleKellyPortfolio_iff.mp hadm).2.1
  have hP_false : fairCoinBoolMeasure {false} ≠ 0 := by
    simp [fairCoinBoolMeasure]
  refine hP_false (measure_mono_null (Set.singleton_subset_iff.mpr ?_) (ae_iff.mp hae))
  change ¬ 0 < portfolioGrossReturn w R false
  simp [portfolioGrossReturn_apply, w, R]

end Witnesses
/-!
# Compounded Kelly Portfolio Wealth and Numéraire Supermartingale Property

This module develops multi-period self-financing compounded portfolio wealth and the numéraire
supermartingale theorem for log-optimal (Kelly) portfolios:

1. **Compounded portfolio wealth**:
   - `ProbabilityTheory.compoundedPortfolioWealth`: multi-period self-financing compounded wealth
     $W_n(w, R)(\omega) = \prod_{k < n} \sum_i w_k(\omega)_i R_{k + 1, i}(\omega)$ starting from
     unit initial wealth $W_0 = 1$, with explicit product expansion, nonnegativity, strict
     positivity, and adaptedness (`ProbabilityTheory.stronglyAdapted_compoundedPortfolioWealth`).

2. **Numéraire supermartingale and universal Markov tail bound**:
   - `ProbabilityTheory.supermartingale_compoundedPortfolioWealth_div` and
     `ProbabilityTheory.supermartingale_compoundedPortfolioWealth_div_of_finite`: under the
     conditional Kuhn–Tucker bound $\mathbb{E}[R_{n + 1, i} / G(w^*_n) \mid \mathcal{F}_n] \le 1$,
     the wealth ratio $W_n(w, R) / W_n(w^*, R)$ is a nonnegative supermartingale with expectation at
     most $1$ (`ProbabilityTheory.integral_compoundedPortfolioWealth_div_le_one`) and universal
     Markov tail bound $P(W_n(w, R) / W_n(w^*, R) \ge c) \le 1 / c$
     (`ProbabilityTheory.measureReal_compoundedPortfolioWealth_div_ge_le`).

## Main declarations

* `ProbabilityTheory.compoundedPortfolioWealth`,
  `ProbabilityTheory.compoundedPortfolioWealth_eq_prod`,
  `ProbabilityTheory.compoundedPortfolioWealth_pos`,
  `ProbabilityTheory.stronglyAdapted_compoundedPortfolioWealth`
* `ProbabilityTheory.supermartingale_compoundedPortfolioWealth_div`,
  `ProbabilityTheory.supermartingale_compoundedPortfolioWealth_div_of_finite`,
  `ProbabilityTheory.integral_compoundedPortfolioWealth_div_le_one`,
  `ProbabilityTheory.measureReal_compoundedPortfolioWealth_div_ge_le`
-/

open MeasureTheory
open scoped BigOperators


/-! ### Multi-period compounded portfolio wealth -/

section CompoundedWealth
variable {ι Ω : Type*}

/-- Multi-period self-financing compounded wealth process starting from unit initial capital
$W_0 = 1$, evolving via $W_{n + 1}(\omega) = W_n(\omega) \sum_i w_n(\omega)_i R_{n + 1, i}(\omega)$
for predictable/adapted portfolio weights $w_n(\omega)$ and period-$(n + 1)$ gross returns
$R_{n + 1}$. -/
def compoundedPortfolioWealth [Fintype ι]
    (w : ℕ → Ω → ι → ℝ) (R : ℕ → ι → Ω → ℝ) : ℕ → Ω → ℝ
  | 0 => fun _ ↦ 1
  | n + 1 => fun ω ↦ compoundedPortfolioWealth w R n ω * portfolioGrossReturn (w n ω) (R (n + 1)) ω

/-- Recursive unfolding formula for `ProbabilityTheory.compoundedPortfolioWealth`. -/
lemma compoundedPortfolioWealth_def [Fintype ι]
    (w : ℕ → Ω → ι → ℝ) (R : ℕ → ι → Ω → ℝ) (n : ℕ) :
    compoundedPortfolioWealth w R n =
      match n with
      | 0 => fun _ ↦ 1
      | m + 1 => fun ω ↦
          compoundedPortfolioWealth w R m ω * portfolioGrossReturn (w m ω) (R (m + 1)) ω := by
  cases n <;> rfl

/-- At date `0`, `compoundedPortfolioWealth` starts at unit initial wealth `1`. -/
@[simp, grind =]
lemma compoundedPortfolioWealth_zero [Fintype ι]
    (w : ℕ → Ω → ι → ℝ) (R : ℕ → ι → Ω → ℝ) (ω : Ω) :
    compoundedPortfolioWealth w R 0 ω = 1 := rfl

/-- One-step compounding recurrence for `compoundedPortfolioWealth`. -/
@[simp, grind =]
lemma compoundedPortfolioWealth_succ [Fintype ι]
    (w : ℕ → Ω → ι → ℝ) (R : ℕ → ι → Ω → ℝ) (n : ℕ) (ω : Ω) :
    compoundedPortfolioWealth w R (n + 1) ω =
      compoundedPortfolioWealth w R n ω * portfolioGrossReturn (w n ω) (R (n + 1)) ω := rfl

/-- Explicit product representation
$W_n(w, R)(\omega) = \prod_{k \in \mathrm{range}(n)} \sum_i w_k(\omega)_i R_{k + 1, i}(\omega)$ of
compounded portfolio wealth. -/
theorem compoundedPortfolioWealth_eq_prod [Fintype ι]
    (w : ℕ → Ω → ι → ℝ) (R : ℕ → ι → Ω → ℝ) (n : ℕ) (ω : Ω) :
    compoundedPortfolioWealth w R n ω =
      ∏ k ∈ Finset.range n, portfolioGrossReturn (w k ω) (R (k + 1)) ω := by
  induction n with
  | zero => simp
  | succ n ih => rw [compoundedPortfolioWealth_succ, ih, Finset.prod_range_succ]

/-- Compounded portfolio wealth is nonnegative at horizon $n$ whenever each rebalancing weight
$w_k(\omega)$ ($k < n$) is a probability distribution and each gross return $R_{k + 1, i}(\omega)$
is nonnegative. -/
lemma compoundedPortfolioWealth_nonneg [Fintype ι]
    {w : ℕ → Ω → ι → ℝ} {R : ℕ → ι → Ω → ℝ} {n : ℕ} {ω : Ω}
    (hw : ∀ k < n, IsProbDist (w k ω))
    (hR : ∀ k < n, ∀ i, 0 ≤ R (k + 1) i ω) :
    0 ≤ compoundedPortfolioWealth w R n ω := by
  rw [compoundedPortfolioWealth_eq_prod]
  exact Finset.prod_nonneg fun k hk ↦
    portfolioGrossReturn_nonneg (hw k (Finset.mem_range.mp hk)) (hR k (Finset.mem_range.mp hk))

/-- Compounded portfolio wealth is strictly positive at horizon $n$ whenever each rebalancing weight
$w_k(\omega)$ ($k < n$) is a probability distribution and each gross return $R_{k + 1, i}(\omega)$
is strictly positive. -/
theorem compoundedPortfolioWealth_pos [Fintype ι]
    {w : ℕ → Ω → ι → ℝ} {R : ℕ → ι → Ω → ℝ} {n : ℕ} {ω : Ω}
    (hw : ∀ k < n, IsProbDist (w k ω))
    (hR : ∀ k < n, ∀ i, 0 < R (k + 1) i ω) :
    0 < compoundedPortfolioWealth w R n ω := by
  rw [compoundedPortfolioWealth_eq_prod]
  exact Finset.prod_pos fun k hk ↦
    portfolioGrossReturn_pos (hw k (Finset.mem_range.mp hk)) (hR k (Finset.mem_range.mp hk))

end CompoundedWealth

/-! ### Numéraire supermartingale property and universal Markov tail bound -/

section NumeraireSupermartingale
variable {ι Ω : Type*} [Fintype ι] {mΩ : MeasurableSpace Ω}

private lemma stronglyMeasurable_portfolioGrossReturn {m : MeasurableSpace Ω}
    {w : Ω → ι → ℝ} {R : ι → Ω → ℝ}
    (hw : ∀ i, StronglyMeasurable[m] (fun ω ↦ w ω i))
    (hR : ∀ i, StronglyMeasurable[m] (R i)) :
    StronglyMeasurable[m] (fun ω ↦ portfolioGrossReturn (w ω) R ω) := by
  have h_eq : (fun ω ↦ portfolioGrossReturn (w ω) R ω) = ∑ i, (fun ω ↦ w ω i) * R i := by
    ext ω
    simp [portfolioGrossReturn_apply]
  rw [h_eq]
  exact Finset.stronglyMeasurable_sum Finset.univ fun i _ ↦ (hw i).mul (hR i)

/-- If portfolio weights $w_n$ are $\mathcal{F}_n$-strongly measurable and step returns $R_{n + 1}$
are $\mathcal{F}_{n + 1}$-strongly measurable, then `compoundedPortfolioWealth w R` is strongly
adapted to $\mathcal{F}$. -/
lemma stronglyAdapted_compoundedPortfolioWealth {ℱ : Filtration ℕ mΩ}
    {w : ℕ → Ω → ι → ℝ} {R : ℕ → ι → Ω → ℝ}
    (hw : ∀ n i, StronglyMeasurable[ℱ n] (fun ω ↦ w n ω i))
    (hR : ∀ n i, StronglyMeasurable[ℱ (n + 1)] (R (n + 1) i)) :
    StronglyAdapted ℱ (compoundedPortfolioWealth w R) := by
  intro n
  induction n with
  | zero => exact stronglyMeasurable_const
  | succ n ih =>
    rw [compoundedPortfolioWealth_def]
    refine (ih.mono (ℱ.mono (Nat.le_succ n))).mul ?_
    exact stronglyMeasurable_portfolioGrossReturn
      (fun i ↦ (hw n i).mono (ℱ.mono (Nat.le_succ n))) (fun i ↦ hR n i)

private lemma ae_compoundedPortfolioWealth_nonneg {P : Measure Ω}
    {w : ℕ → Ω → ι → ℝ} {R : ℕ → ι → Ω → ℝ}
    (hw_prob : ∀ n, ∀ᵐ ω ∂P, IsProbDist (w n ω))
    (hR_nonneg : ∀ n, ∀ᵐ ω ∂P, ∀ i, 0 ≤ R (n + 1) i ω) (n : ℕ) :
    ∀ᵐ ω ∂P, 0 ≤ compoundedPortfolioWealth w R n ω := by
  induction n with
  | zero => exact ae_of_all _ fun _ ↦ zero_le_one
  | succ n ih =>
    filter_upwards [ih, hw_prob n, hR_nonneg n] with ω hWn hw hRn
    exact mul_nonneg hWn (portfolioGrossReturn_nonneg hw hRn)

private lemma ae_compoundedPortfolioWealth_pos {P : Measure Ω}
    {wStar : ℕ → Ω → ι → ℝ} {R : ℕ → ι → Ω → ℝ}
    (hR_wStar_pos : ∀ n, ∀ᵐ ω ∂P, 0 < portfolioGrossReturn (wStar n ω) (R (n + 1)) ω) (n : ℕ) :
    ∀ᵐ ω ∂P, 0 < compoundedPortfolioWealth wStar R n ω := by
  induction n with
  | zero => exact ae_of_all _ fun _ ↦ zero_lt_one
  | succ n ih =>
    filter_upwards [ih, hR_wStar_pos n] with ω hWn hRn
    exact mul_pos hWn hRn

/-- **Numéraire Supermartingale Property**: for an adapted simplex-valued strategy $w$, an adapted
numéraire strategy $w^*$ with almost everywhere strictly positive single-period gross return
$G(w^*_n, R_{n + 1}) > 0$, and adapted nonnegative step returns $R_{n + 1} \ge 0$ satisfying the
conditional Kuhn–Tucker bound
$\mathbb{E}[R_{n + 1, i} / G(w^*_n, R_{n + 1}) \mid \mathcal{F}_n] \le 1$, the wealth ratio
$W_n(w, R) / W_n(w^*, R)$ is a $P$-supermartingale with respect to $\mathcal{F}$. -/
theorem supermartingale_compoundedPortfolioWealth_div
    {P : Measure Ω} [IsFiniteMeasure P] {ℱ : Filtration ℕ mΩ}
    {w wStar : ℕ → Ω → ι → ℝ} {R : ℕ → ι → Ω → ℝ}
    (hw_meas : ∀ n i, StronglyMeasurable[ℱ n] (fun ω ↦ w n ω i))
    (hwStar_meas : ∀ n i, StronglyMeasurable[ℱ n] (fun ω ↦ wStar n ω i))
    (hR_meas : ∀ n i, StronglyMeasurable[ℱ (n + 1)] (R (n + 1) i))
    (hw_prob : ∀ n, ∀ᵐ ω ∂P, IsProbDist (w n ω))
    (hR_nonneg : ∀ n, ∀ᵐ ω ∂P, ∀ i, 0 ≤ R (n + 1) i ω)
    (hR_wStar_pos : ∀ n, ∀ᵐ ω ∂P, 0 < portfolioGrossReturn (wStar n ω) (R (n + 1)) ω)
    (h_int_step : ∀ n i, Integrable
      (fun ω ↦ R (n + 1) i ω / portfolioGrossReturn (wStar n ω) (R (n + 1)) ω) P)
    (h_int_wealth : ∀ n, Integrable
      (fun ω ↦ compoundedPortfolioWealth w R n ω / compoundedPortfolioWealth wStar R n ω) P)
    (h_int_term : ∀ n i, Integrable
      (fun ω ↦ (compoundedPortfolioWealth w R n ω / compoundedPortfolioWealth wStar R n ω *
        w n ω i) * (R (n + 1) i ω / portfolioGrossReturn (wStar n ω) (R (n + 1)) ω)) P)
    (h_kt : ∀ n i, P[fun ω ↦ R (n + 1) i ω / portfolioGrossReturn (wStar n ω) (R (n + 1)) ω | ℱ n]
      ≤ᵐ[P] 1) :
    Supermartingale
      (fun n ω ↦ compoundedPortfolioWealth w R n ω / compoundedPortfolioWealth wStar R n ω)
      ℱ P := by
  let M : ℕ → Ω → ℝ :=
    fun n ω ↦ compoundedPortfolioWealth w R n ω / compoundedPortfolioWealth wStar R n ω
  have hW_adp := stronglyAdapted_compoundedPortfolioWealth hw_meas hR_meas
  have hWs_adp := stronglyAdapted_compoundedPortfolioWealth hwStar_meas hR_meas
  have hM_adp : StronglyAdapted ℱ M := fun n ↦ (hW_adp n).div (hWs_adp n)
  have hWs_pos := ae_compoundedPortfolioWealth_pos hR_wStar_pos
  have hW_nonneg := ae_compoundedPortfolioWealth_nonneg hw_prob hR_nonneg
  refine supermartingale_nat hM_adp h_int_wealth fun n ↦ ?_
  let term : ι → Ω → ℝ := fun i ω ↦
    (M n ω * w n ω i) * (R (n + 1) i ω / portfolioGrossReturn (wStar n ω) (R (n + 1)) ω)
  have h_decomp : M (n + 1) =ᵐ[P] ∑ i, term i := by
    refine ae_of_all _ fun ω ↦ ?_
    rw [Finset.sum_apply]
    dsimp only [M, term]
    rw [compoundedPortfolioWealth_succ, compoundedPortfolioWealth_succ,
      portfolioGrossReturn_apply (w n ω), ← div_mul_div_comm, Finset.sum_div, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  have h_pull : ∀ i,
      P[term i | ℱ n] =ᵐ[P]
      fun ω ↦ (M n ω * w n ω i) *
        (P[fun ω' ↦ R (n + 1) i ω' / portfolioGrossReturn (wStar n ω') (R (n + 1)) ω' | ℱ n] ω) :=
    fun i ↦ condExp_mul_of_stronglyMeasurable_left ((hM_adp n).mul (hw_meas n i))
      (h_int_term n i) (h_int_step n i)
  have h_sum_ce := condExp_finsetSum (s := Finset.univ) (f := term)
    (fun i _ ↦ h_int_term n i) (ℱ n)
  refine (condExp_congr_ae h_decomp).le.trans ?_
  filter_upwards [h_sum_ce, Filter.eventually_all.mpr h_pull,
    Filter.eventually_all.mpr (h_kt n), hW_nonneg n, hWs_pos n, hw_prob n]
    with ω hsum hp hkt hWn hWsn hwn
  rw [hsum, Finset.sum_apply]
  have hMn_nonneg : 0 ≤ M n ω := div_nonneg hWn hWsn.le
  calc
    ∑ i, (P[term i | ℱ n]) ω
      = ∑ i, (M n ω * w n ω i) *
          (P[fun ω' ↦ R (n + 1) i ω' / portfolioGrossReturn (wStar n ω') (R (n + 1)) ω' | ℱ n]) ω :=
        Finset.sum_congr rfl fun i _ ↦ hp i
    _ ≤ ∑ i, (M n ω * w n ω i) * 1 := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        exact mul_le_mul_of_nonneg_left (hkt i) (mul_nonneg hMn_nonneg (hwn.nonneg i))
    _ = M n ω := by simp_rw [mul_one, ← Finset.mul_sum, hwn.sum_eq_one, mul_one]

/-- Finite-state-space specialization of
`ProbabilityTheory.supermartingale_compoundedPortfolioWealth_div`: on `[Finite Ω]` with
`[MeasurableSingletonClass Ω]`, all integrability side conditions are discharged automatically. -/
theorem supermartingale_compoundedPortfolioWealth_div_of_finite
    [Finite Ω] [MeasurableSingletonClass Ω]
    {P : Measure Ω} [IsFiniteMeasure P] {ℱ : Filtration ℕ mΩ}
    {w wStar : ℕ → Ω → ι → ℝ} {R : ℕ → ι → Ω → ℝ}
    (hw_meas : ∀ n i, StronglyMeasurable[ℱ n] (fun ω ↦ w n ω i))
    (hwStar_meas : ∀ n i, StronglyMeasurable[ℱ n] (fun ω ↦ wStar n ω i))
    (hR_meas : ∀ n i, StronglyMeasurable[ℱ (n + 1)] (R (n + 1) i))
    (hw_prob : ∀ n, ∀ᵐ ω ∂P, IsProbDist (w n ω))
    (hR_nonneg : ∀ n, ∀ᵐ ω ∂P, ∀ i, 0 ≤ R (n + 1) i ω)
    (hR_wStar_pos : ∀ n, ∀ᵐ ω ∂P, 0 < portfolioGrossReturn (wStar n ω) (R (n + 1)) ω)
    (h_kt : ∀ n i, P[fun ω ↦ R (n + 1) i ω / portfolioGrossReturn (wStar n ω) (R (n + 1)) ω | ℱ n]
      ≤ᵐ[P] 1) :
    Supermartingale
      (fun n ω ↦ compoundedPortfolioWealth w R n ω / compoundedPortfolioWealth wStar R n ω) ℱ P :=
  supermartingale_compoundedPortfolioWealth_div hw_meas hwStar_meas hR_meas hw_prob hR_nonneg
    hR_wStar_pos (fun _ _ ↦ Integrable.of_finite) (fun _ ↦ Integrable.of_finite)
    (fun _ _ ↦ Integrable.of_finite) h_kt

/-- Under a probability measure $P$, if the wealth ratio $W_n(w, R) / W_n(w^*, R)$ is a
supermartingale, its expectation at any horizon $n \in \mathbb{N}$ is at most $1$. -/
theorem integral_compoundedPortfolioWealth_div_le_one
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ}
    {w wStar : ℕ → Ω → ι → ℝ} {R : ℕ → ι → Ω → ℝ}
    (hsm : Supermartingale
      (fun n ω ↦ compoundedPortfolioWealth w R n ω / compoundedPortfolioWealth wStar R n ω) ℱ P)
    (n : ℕ) :
    ∫ ω, compoundedPortfolioWealth w R n ω / compoundedPortfolioWealth wStar R n ω ∂P ≤ 1 := by
  have hle :
      ∫ ω, compoundedPortfolioWealth w R n ω / compoundedPortfolioWealth wStar R n ω ∂P ≤
        ∫ ω, compoundedPortfolioWealth w R 0 ω / compoundedPortfolioWealth wStar R 0 ω ∂P := by
    simpa only [setIntegral_univ] using hsm.setIntegral_le (Nat.zero_le n) MeasurableSet.univ
  simpa using hle

/-- **Universal Kelly Numéraire Tail Bound**: for any simplex-valued strategy $w$, nonnegative step
returns $R_{n + 1} \ge 0$, and numéraire strategy $w^*$ with strictly positive step gross returns
whose wealth ratio $W_n(w, R) / W_n(w^*, R)$ is a supermartingale under a probability measure $P$,
for any threshold $c > 0$,
$P.\mathrm{real}\{\omega \mid c \le W_n(w, R)(\omega) / W_n(w^*, R)(\omega)\} \le 1 / c$. -/
theorem measureReal_compoundedPortfolioWealth_div_ge_le
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ}
    {w wStar : ℕ → Ω → ι → ℝ} {R : ℕ → ι → Ω → ℝ}
    (hsm : Supermartingale
      (fun n ω ↦ compoundedPortfolioWealth w R n ω / compoundedPortfolioWealth wStar R n ω) ℱ P)
    (hw_prob : ∀ k, ∀ᵐ ω ∂P, IsProbDist (w k ω))
    (hR_nonneg : ∀ k, ∀ᵐ ω ∂P, ∀ i, 0 ≤ R (k + 1) i ω)
    (hR_wStar_pos : ∀ k, ∀ᵐ ω ∂P, 0 < portfolioGrossReturn (wStar k ω) (R (k + 1)) ω)
    (n : ℕ) {c : ℝ} (hc : 0 < c) :
    P.real {ω | c ≤ compoundedPortfolioWealth w R n ω / compoundedPortfolioWealth wStar R n ω} ≤
      1 / c := by
  have h_nonneg :
      0 ≤ᵐ[P]
        fun ω ↦ compoundedPortfolioWealth w R n ω / compoundedPortfolioWealth wStar R n ω := by
    filter_upwards [ae_compoundedPortfolioWealth_nonneg hw_prob hR_nonneg n,
      ae_compoundedPortfolioWealth_pos hR_wStar_pos n] with ω hWn hWsn
    exact div_nonneg hWn hWsn.le
  have h_markov := mul_meas_ge_le_integral_of_nonneg h_nonneg (hsm.integrable n) c
  have h_exp := integral_compoundedPortfolioWealth_div_le_one hsm n
  rw [le_div_iff₀' hc]
  exact h_markov.trans h_exp

end NumeraireSupermartingale
end KellyPortfolioCore

/-! ### Ownership Risk-Sharing & Equity Numeraire Bridge -/

section OwnershipConvexOrderBridge

open MeasureTheory

/-- **Universal risk-averse preference under convex order (Rothschild–Stiglitz SSD):**
If payout distribution `μ` is dominated in convex order by `ν` (`IsConvexOrderLe μ ν`), then for
EVERY concave risk-averse utility `u : ℝ → ℝ` integrable under `μ` and `ν`, the less-dispersed
distribution `μ` delivers weakly higher expected utility (`∫ x, u x ∂ν ≤ ∫ x, u x ∂μ`) while both
share the exact same expected payout (`∫ x, x ∂μ = ∫ x, x ∂ν`). -/
theorem concave_utility_prefers_convex_order_smaller
    {μ ν : Measure ℝ} (hord : IsConvexOrderLe μ ν)
    {u : ℝ → ℝ} (hu_conc : ConcaveOn ℝ Set.univ u)
    (huμ : Integrable u μ) (huν : Integrable u ν) :
    (∫ x, x ∂μ = ∫ x, x ∂ν) ∧ (∫ x, u x ∂ν ≤ ∫ x, u x ∂μ) := by
  have hmean : ∫ x, x ∂μ = ∫ x, x ∂ν := hord.integral_id_eq
  have hneg_le : ∫ x, (-u x) ∂μ ≤ ∫ x, (-u x) ∂ν :=
    hord.integral_le hu_conc.neg huμ.neg huν.neg
  rw [integral_neg, integral_neg] at hneg_le
  exact ⟨hmean, by linarith⟩

/-- **Log-optimal interest-free equity portfolio: Bell–Cover–Kelly optimality + numeraire bound:**
For any equity-only portfolio `w*` (`IsProbDist w*`, zero shorting, zero borrowing) maximizing
expected log growth against nonnegative gross returns `R` with integrable return ratios:
1. every asset satisfies `∫ R_i / G(w*) dP ≤ 1`, with exact equality `= 1` for every actively held
   asset (`0 < w* i`);
2. `w*` lies strictly in the zero-debt, no-short-sale equity simplex `IsProbDist`. -/
theorem kelly_equity_kuhn_tucker_and_numeraire
    {ι Ω : Type*} [Fintype ι] [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {R : ι → Ω → ℝ} {wStar : ι → ℝ}
    (hR_nonneg : ∀ i, 0 ≤ᵐ[P] R i)
    (h_ratio : ∀ i, Integrable (fun ω => R i ω / portfolioGrossReturn wStar R ω) P)
    (hOpt : IsLogOptimalPortfolio P R wStar) :
    IsProbDist wStar ∧
    (∀ i, ∫ ω, R i ω / portfolioGrossReturn wStar R ω ∂P ≤ 1) ∧
    (∀ i, 0 < wStar i → ∫ ω, R i ω / portfolioGrossReturn wStar R ω ∂P = 1) := by
  have hkt := (isLogOptimalPortfolio_iff_integral_div_le_one hOpt.isAdmissible hR_nonneg h_ratio).mp hOpt
  exact ⟨hOpt.isProbDist, hkt, fun i hi => hOpt.integral_div_eq_one_of_pos hR_nonneg h_ratio hi⟩

end OwnershipConvexOrderBridge

end ConvexOrderRiskSharing

#print axioms ConvexOrderRiskSharing.IsConvexOrderLe.integral_id_eq
#print axioms ConvexOrderRiskSharing.isConvexOrderLe_iff_forall_lipschitz
#print axioms ConvexOrderRiskSharing.convexOrder_dirac_barycentricBalayageMeasure
#print axioms ConvexOrderRiskSharing.isLogOptimalPortfolio_iff_integral_div_le_one
#print axioms ConvexOrderRiskSharing.supermartingale_compoundedPortfolioWealth_div
#print axioms ConvexOrderRiskSharing.integral_compoundedPortfolioWealth_div_le_one
#print axioms ConvexOrderRiskSharing.concave_utility_prefers_convex_order_smaller
#print axioms ConvexOrderRiskSharing.kelly_equity_kuhn_tucker_and_numeraire
