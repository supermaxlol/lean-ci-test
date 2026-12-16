/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import ObservableMap
import ConcentrationBounds

/-!
# Comparative statics: concentration (Stage 1311)

Milestone 10 states the restricted model's predictions in
checkable form: sign, region, and observable. This stage takes
the Stage 1297 ownership-dynamics comparison — in regime R1,
with the debt rate above the borrower's return, share paths
concentrate toward lenders — and states its comparative static
in the lender–borrower return gap `g = Rd - Rg`. Stage 1297 is
the intended supplier of the share path; this stage is drafted
against the return-weighted successor form that Stage 1282
(`StochasticOwnershipLimit`) proved for type-differing realised
returns, specialised to two holders: a lender with initial
share `a` earning the gross debt return `Rd = Rg + g` and a
borrower with share `1 - a` earning the gross productive return
`Rg`. Stage 1297's draft is complete and integrates before this
stage in stage order, but no name from it is cited here, and the
identification of its first-step successor (`transferStep` /
`regimeSuccessor`) with `lenderShare` below is unproved: it is a
named interface remainder, not a result of this stage.

**Results.**

* `lenderShare a Rg g = a * (Rg + g) / (Rg + a * g)` is the
  one-step return-weighted lender share. `lenderShare_mono_gap`:
  it is weakly increasing in the gap on the region
  `0 ≤ a ≤ 1`, `0 < Rg`, `0 ≤ g` — the signed prediction.
  `lenderShare_strict_gap`: strictly increasing when
  `0 < a < 1`. `lenderShare_zero_gap`: at gap zero the share is
  unchanged, `lenderShare a Rg 0 = a` — the rate gap, not the
  debt contract's existence, does the concentrating (the
  Stage 1297 `debt_not_sufficient` guard in static form).
* `topShare_mono_gap`: when the lender is initially at least
  half the economy (`1 / 2 ≤ a`), the Stage 1309 top-share
  observable of the successor vector equals `lenderShare` and
  is therefore weakly increasing in the gap; strictly when
  `a < 1` as well.
* `lenderSharePath` iterates the constant-gap successor in
  closed form, `a * (Rg + g) ^ t / (a * (Rg + g) ^ t +
  (1 - a) * Rg ^ t)`. `lenderSharePath_tendsto_one`: at any
  strictly positive gap the lender share tends to one — the
  limit leg, at the ratio-power rate of Stages 1259/1262.
  `lenderSharePath_zero_gap`: at gap zero the path is constant.
* `floor_caps_static`: the floor interaction. If a share floor
  `f` is maintained on the successor vector, Stage 1262
  `floor_bounds_top` caps the top-share observable at
  `1 - (card I - 1) * f` whatever the gap — the static is
  truncated by the floor, and a maintained positive floor is
  incompatible with the limit leg above. Which of the two
  binds is a regime question, stated, not resolved here.
* `observable_topShare_mono_gap`: the same sign at the
  Stage 1309 observable level, with the successor vector as
  the shares field and every other quantity held fixed.
* `concentration_prediction`: sign, region and observable
  bundled as one statement, the form Stage 1314 attaches
  parameter regions to and Stage 1315 matches to data series.

**NEGATIVE.** `concentration_not_debt_signature`: a rising top
share does not identify debt as its cause. In regime R0 — no
debt market, pro-rata issuance at `lam = 1` — unequal patience
alone drives the most patient holder's share monotonically to
one and the Herfindahl index to one (Stage 1259
`limit_no_grant_unique_max` and Stage 1262 `herf_tendsto_one`,
transported). The concentration trend predicted above is
therefore also an R0 prediction under unequal patience;
separating the two causes needs the Stage 1313 separators
(interest payments, default events), not the trend alone.

**Witness.** `concentration_witness`: equal initial shares
`a = 1 / 2`, productive return `Rg = 3 / 2` (the Stage 1297
numbers), gaps `0, 1 / 2, 1` (debt rates `3 / 2, 2, 5 / 2`):
lender and top shares `1 / 2, 4 / 7, 5 / 8`, strictly rising;
the gap-`1 / 2` path tends to one; the gap-zero path is
constant at `1 / 2`. Every hypothesis of the headline static
holds with numbers.

**Built on.** Stage 1309 (`ObservableMap.topShare`,
`le_topShare`, `topShare_le`, `observableMap`), Stage 1262
(`ConcentrationBounds.floor_bounds_top`, `herf_tendsto_one`),
Stage 1259 (`UnequalPatienceLimit.limit_no_grant_unique_max`),
the return-weighted renormalisation form of Stage 1282 in
prose. Stage 1297 supplies the path this static summarises;
no name from it is cited.

**Status: PARTIAL.** The sign is proved as stated for the
two-holder return-weighted successor; the many-holder path,
the issuance-rate feedback of Stage 1257, and the cleared
debt rate are Stage 1297's content and are not claimed here.
The gap is a supplied parameter: no rate-formation result is
asserted. No parameter region (Stage 1314), no data checklist
(Stage 1315, documentation), no identification claim
(Stage 1313 proves the opposite for trend data alone).

**Not claimed.** That any observed concentration trend was
caused by debt; that the lender is the patient type in any
real economy; any number about a real economy.
-/

namespace ComparativeStaticsConcentration

open Filter Topology

/-- One-step return-weighted lender share: lender initial share
`a` earning gross return `Rg + g` (debt rate `Rd = Rg + g`),
borrower share `1 - a` earning `Rg`, renormalised. The
denominator `Rg + a * g` is `a * (Rg + g) + (1 - a) * Rg`. -/
noncomputable def lenderShare (a Rg g : ℝ) : ℝ :=
  a * (Rg + g) / (Rg + a * g)

#print axioms ComparativeStaticsConcentration.lenderShare

/-- At gap zero nothing moves: debt at the productive return
concentrates nothing. -/
theorem lenderShare_zero_gap {a Rg : ℝ} (hRg : Rg ≠ 0) :
    lenderShare a Rg 0 = a := by
  unfold lenderShare
  simp only [add_zero, mul_zero]
  field_simp

#print axioms ComparativeStaticsConcentration.lenderShare_zero_gap

/-- **The signed static.** The one-step lender share is weakly
increasing in the lender–borrower return gap. -/
theorem lenderShare_mono_gap {a Rg g₁ g₂ : ℝ}
    (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hRg : 0 < Rg)
    (hg₁ : 0 ≤ g₁) (hgg : g₁ ≤ g₂) :
    lenderShare a Rg g₁ ≤ lenderShare a Rg g₂ := by
  unfold lenderShare
  have hd₁ : (0 : ℝ) < Rg + a * g₁ := by positivity
  have hd₂ : (0 : ℝ) < Rg + a * g₂ := by
    have : (0 : ℝ) ≤ a * g₂ :=
      mul_nonneg ha0 (le_trans hg₁ hgg)
    linarith
  rw [div_le_div_iff₀ hd₁ hd₂]
  nlinarith [mul_nonneg ha0 (sub_nonneg.mpr ha1),
    mul_nonneg hRg.le (sub_nonneg.mpr hgg),
    mul_nonneg (mul_nonneg ha0 (sub_nonneg.mpr ha1))
      (mul_nonneg hRg.le (sub_nonneg.mpr hgg))]

#print axioms ComparativeStaticsConcentration.lenderShare_mono_gap

/-- Strict form: interior initial share, strict gap increase,
strict share increase. -/
theorem lenderShare_strict_gap {a Rg g₁ g₂ : ℝ}
    (ha0 : 0 < a) (ha1 : a < 1) (hRg : 0 < Rg)
    (hg₁ : 0 ≤ g₁) (hgg : g₁ < g₂) :
    lenderShare a Rg g₁ < lenderShare a Rg g₂ := by
  unfold lenderShare
  have hd₁ : (0 : ℝ) < Rg + a * g₁ := by positivity
  have hd₂ : (0 : ℝ) < Rg + a * g₂ := by
    have : (0 : ℝ) ≤ a * g₂ :=
      mul_nonneg ha0.le (le_trans hg₁ hgg.le)
    linarith
  rw [div_lt_div_iff₀ hd₁ hd₂]
  nlinarith [mul_pos ha0 (sub_pos.mpr ha1),
    mul_pos hRg (sub_pos.mpr hgg),
    mul_pos (mul_pos ha0 (sub_pos.mpr ha1))
      (mul_pos hRg (sub_pos.mpr hgg))]

#print axioms ComparativeStaticsConcentration.lenderShare_strict_gap

/-- Successor share vector on two holders: lender first. -/
noncomputable def successorShares (a Rg g : ℝ) : Fin 2 → ℝ :=
  ![lenderShare a Rg g, 1 - lenderShare a Rg g]

#print axioms ComparativeStaticsConcentration.successorShares

/-- When the lender starts at least half and the gap is
non-negative, the top share is the lender share. -/
theorem topShare_successor {a Rg g : ℝ}
    (ha : 1 / 2 ≤ a) (ha1 : a ≤ 1) (hRg : 0 < Rg)
    (hg : 0 ≤ g) :
    ObservableMap.topShare (successorShares a Rg g) =
      lenderShare a Rg g := by
  have hge : a ≤ lenderShare a Rg g := by
    have h := lenderShare_mono_gap (a := a) (Rg := Rg)
      (g₁ := 0) (g₂ := g) (by linarith) ha1 hRg le_rfl hg
    rwa [lenderShare_zero_gap hRg.ne'] at h
  apply le_antisymm
  · apply ObservableMap.topShare_le
    rw [Fin.forall_fin_two]
    constructor
    · simp [successorShares]
    · simp only [successorShares, Matrix.cons_val_one,
        Matrix.cons_val_zero]
      linarith
  · have h := ObservableMap.le_topShare
      (successorShares a Rg g) 0
    simpa [successorShares] using h

#print axioms ComparativeStaticsConcentration.topShare_successor

/-- **Top-share static.** The Stage 1309 top-share observable
of the successor vector is weakly increasing in the gap when
the lender starts at least half. -/
theorem topShare_mono_gap {a Rg g₁ g₂ : ℝ}
    (ha : 1 / 2 ≤ a) (ha1 : a ≤ 1) (hRg : 0 < Rg)
    (hg₁ : 0 ≤ g₁) (hgg : g₁ ≤ g₂) :
    ObservableMap.topShare (successorShares a Rg g₁) ≤
      ObservableMap.topShare (successorShares a Rg g₂) := by
  rw [topShare_successor ha ha1 hRg hg₁,
    topShare_successor ha ha1 hRg (le_trans hg₁ hgg)]
  exact lenderShare_mono_gap (by linarith) ha1 hRg hg₁ hgg

#print axioms ComparativeStaticsConcentration.topShare_mono_gap

/-- Constant-gap lender share path, closed form. -/
noncomputable def lenderSharePath (a Rg g : ℝ) (t : ℕ) : ℝ :=
  a * (Rg + g) ^ t / (a * (Rg + g) ^ t + (1 - a) * Rg ^ t)

#print axioms ComparativeStaticsConcentration.lenderSharePath

/-- At gap zero the path is constant at the initial share. -/
theorem lenderSharePath_zero_gap {a Rg : ℝ} (hRg : 0 < Rg)
    (t : ℕ) :
    lenderSharePath a Rg 0 t = a := by
  unfold lenderSharePath
  simp only [add_zero]
  have hpow : (0 : ℝ) < Rg ^ t := pow_pos hRg t
  field_simp
  ring

#print axioms ComparativeStaticsConcentration.lenderSharePath_zero_gap

/-- **Limit leg.** At any strictly positive gap the lender
share tends to one. -/
theorem lenderSharePath_tendsto_one {a Rg g : ℝ}
    (ha0 : 0 < a) (ha1 : a ≤ 1) (hRg : 0 < Rg) (hg : 0 < g) :
    Tendsto (lenderSharePath a Rg g) atTop (𝓝 1) := by
  have hbound : ∀ t : ℕ, 1 - lenderSharePath a Rg g t ≤
      ((1 - a) / a) * (Rg / (Rg + g)) ^ t := by
    intro t
    unfold lenderSharePath
    have h1 : (0 : ℝ) < a * (Rg + g) ^ t :=
      mul_pos ha0 (pow_pos (by linarith) t)
    have h2 : (0 : ℝ) ≤ (1 - a) * Rg ^ t :=
      mul_nonneg (by linarith) (pow_nonneg hRg.le t)
    have hden : (0 : ℝ) < a * (Rg + g) ^ t + (1 - a) * Rg ^ t :=
      by linarith
    have heq : 1 - a * (Rg + g) ^ t /
        (a * (Rg + g) ^ t + (1 - a) * Rg ^ t) =
        (1 - a) * Rg ^ t /
          (a * (Rg + g) ^ t + (1 - a) * Rg ^ t) := by
      field_simp
      ring
    rw [heq]
    have hle : (1 - a) * Rg ^ t /
        (a * (Rg + g) ^ t + (1 - a) * Rg ^ t) ≤
        (1 - a) * Rg ^ t / (a * (Rg + g) ^ t) := by
      apply div_le_div_of_nonneg_left h2 h1 (by linarith)
    refine hle.trans_eq ?_
    rw [div_pow]
    field_simp
  have hnonneg : ∀ t : ℕ, 0 ≤ 1 - lenderSharePath a Rg g t := by
    intro t
    unfold lenderSharePath
    have h1 : (0 : ℝ) < a * (Rg + g) ^ t :=
      mul_pos ha0 (pow_pos (by linarith) t)
    have h2 : (0 : ℝ) ≤ (1 - a) * Rg ^ t :=
      mul_nonneg (by linarith) (pow_nonneg hRg.le t)
    rw [sub_nonneg, div_le_one (by linarith : (0 : ℝ) <
      a * (Rg + g) ^ t + (1 - a) * Rg ^ t)]
    linarith
  have hratio0 : (0 : ℝ) ≤ Rg / (Rg + g) :=
    div_nonneg hRg.le (by linarith)
  have hratio1 : Rg / (Rg + g) < 1 :=
    (div_lt_one (by linarith : (0 : ℝ) < Rg + g)).mpr
      (by linarith)
  have hlim : Tendsto (fun t : ℕ =>
      ((1 - a) / a) * (Rg / (Rg + g)) ^ t) atTop (𝓝 0) := by
    have h := (tendsto_pow_atTop_nhds_zero_of_lt_one
      hratio0 hratio1).const_mul ((1 - a) / a)
    simpa using h
  have hzero : Tendsto (fun t : ℕ =>
      1 - lenderSharePath a Rg g t) atTop (𝓝 0) :=
    squeeze_zero hnonneg hbound hlim
  have h := tendsto_const_nhds (x := (1 : ℝ)) |>.sub hzero
  simpa using h

#print axioms ComparativeStaticsConcentration.lenderSharePath_tendsto_one

/-- **Floor interaction.** A maintained share floor caps the
top-share observable whatever the gap (Stage 1262
`floor_bounds_top`, cited). -/
theorem floor_caps_static {I : Type*} [Fintype I] [DecidableEq I]
    [Nonempty I] {x : I → ℝ} {f : ℝ}
    (hx0 : ∀ i, 0 ≤ x i) (hx : ∑ i, x i = 1)
    (hf : ∀ i, f ≤ x i) :
    ObservableMap.topShare x ≤
      1 - ((Fintype.card I : ℝ) - 1) * f := by
  obtain ⟨htop, -, -⟩ :=
    ConcentrationBounds.floor_bounds_top (I := I) hx0 hx hf
  exact ObservableMap.topShare_le htop

#print axioms ComparativeStaticsConcentration.floor_caps_static

/-- The static at the Stage 1309 observable level: successor
shares in the shares field, every other quantity fixed. -/
theorem observable_topShare_mono_gap {a Rg g₁ g₂ : ℝ}
    (ha : 1 / 2 ≤ a) (ha1 : a ≤ 1) (hRg : 0 < Rg)
    (hg₁ : 0 ≤ g₁) (hgg : g₁ ≤ g₂)
    (q : ObservableMap.ModelQuantities (Fin 2)) :
    (ObservableMap.observableMap
      { q with shares := successorShares a Rg g₁ }).topShare ≤
    (ObservableMap.observableMap
      { q with shares := successorShares a Rg g₂ }).topShare :=
  topShare_mono_gap ha ha1 hRg hg₁ hgg

#print axioms ComparativeStaticsConcentration.observable_topShare_mono_gap

/-- **The prediction, bundled.** Sign, region and observable:
on `1 / 2 ≤ a ≤ 1`, `0 < Rg`, `0 ≤ g`, the top-share
observable is weakly increasing in the gap, strictly between
gap zero and any positive gap when `a < 1`, and the
constant-gap path tends to one at any positive gap. -/
theorem concentration_prediction {a Rg : ℝ}
    (ha : 1 / 2 ≤ a) (ha1 : a ≤ 1) (hRg : 0 < Rg) :
    MonotoneOn (fun g =>
        ObservableMap.topShare (successorShares a Rg g))
        (Set.Ici 0) ∧
    (a < 1 → ∀ g : ℝ, 0 < g →
      ObservableMap.topShare (successorShares a Rg 0) <
        ObservableMap.topShare (successorShares a Rg g)) ∧
    (∀ g : ℝ, 0 < g →
      Tendsto (lenderSharePath a Rg g) atTop (𝓝 1)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro g₁ hg₁ g₂ hg₂ hgg
    exact topShare_mono_gap ha ha1 hRg hg₁ hgg
  · intro ha1' g hg
    rw [topShare_successor ha ha1 hRg le_rfl,
      topShare_successor ha ha1 hRg hg.le,
      lenderShare_zero_gap hRg.ne']
    have h := lenderShare_strict_gap (a := a) (Rg := Rg)
      (g₁ := 0) (g₂ := g) (by linarith) ha1' hRg le_rfl hg
    rwa [lenderShare_zero_gap hRg.ne'] at h
  · intro g hg
    exact lenderSharePath_tendsto_one (by linarith) ha1 hRg hg

#print axioms ComparativeStaticsConcentration.concentration_prediction

/-- **NEGATIVE: concentration is not a debt signature.** In
regime R0 — pro-rata issuance, no debt market — unequal
patience alone drives the most patient holder's share
monotonically to one and the Herfindahl index to one
(Stages 1259/1262, transported). A rising top share therefore
does not identify debt as its cause. -/
theorem concentration_not_debt_signature
    {I κ J : Type*} [Fintype I] [DecidableEq I]
    [Fintype κ] [Fintype J] [DecidableEq J] [Nonempty I]
    (par : DynamicComputeEquilibriumState.ComputeEquilibriumParams I κ J) (γ : ℝ)
    (hγ : 0 ≤ γ) (hβ : ∀ j, 0 < par.βi j) (x0 : I → ℝ)
    (hx0 : VotedOwnership.Simplex x0) (i : I) (hi0 : 0 < x0 i)
    (hmax : ∀ j, j ≠ i → par.βi j < par.βi i) :
    Monotone (fun t =>
      UnequalPatienceComputeGE.sharePath γ 1
        (OwnershipShareMap.weightsOf par) x0 t i) ∧
    Tendsto (fun t =>
      UnequalPatienceComputeGE.sharePath γ 1
        (OwnershipShareMap.weightsOf par) x0 t i) atTop (𝓝 1) ∧
    Tendsto (fun t => CaptureConcentration.herf
      (UnequalPatienceComputeGE.sharePath γ 1
        (OwnershipShareMap.weightsOf par) x0 t)) atTop (𝓝 1) := by
  obtain ⟨hmono, -, hlim, -⟩ :=
    UnequalPatienceLimit.limit_no_grant_unique_max
      (I := I) (κ := κ) (J := J) par γ hγ hβ x0 hx0 i hi0 hmax
  exact ⟨hmono, hlim,
    ConcentrationBounds.herf_tendsto_one (I := I) (κ := κ)
      (J := J) par γ hγ hβ x0 hx0 i hi0 hmax⟩

#print axioms ComparativeStaticsConcentration.concentration_not_debt_signature

/-- **Non-vacuity witness.** Equal initial shares, productive
return `3 / 2`, gaps `0, 1 / 2, 1`: top shares
`1 / 2, 4 / 7, 5 / 8`, strictly rising; positive-gap path
tends to one; zero-gap path constant. -/
theorem concentration_witness :
    lenderShare (1 / 2) (3 / 2) 0 = 1 / 2 ∧
    lenderShare (1 / 2) (3 / 2) (1 / 2) = 4 / 7 ∧
    lenderShare (1 / 2) (3 / 2) 1 = 5 / 8 ∧
    ObservableMap.topShare
        (successorShares (1 / 2) (3 / 2) 0) = 1 / 2 ∧
    ObservableMap.topShare
        (successorShares (1 / 2) (3 / 2) (1 / 2)) = 4 / 7 ∧
    ObservableMap.topShare
        (successorShares (1 / 2) (3 / 2) 1) = 5 / 8 ∧
    (1 : ℝ) / 2 < 4 / 7 ∧ (4 : ℝ) / 7 < 5 / 8 ∧
    Tendsto (lenderSharePath (1 / 2) (3 / 2) (1 / 2))
      atTop (𝓝 1) ∧
    (∀ t : ℕ, lenderSharePath (1 / 2) (3 / 2) 0 t = 1 / 2) := by
  have htop : ∀ g : ℝ, 0 ≤ g →
      ObservableMap.topShare (successorShares (1 / 2) (3 / 2) g) =
        lenderShare (1 / 2) (3 / 2) g := fun g hg =>
    topShare_successor (a := 1 / 2) (Rg := 3 / 2) le_rfl
      (by norm_num) (by norm_num) hg
  refine ⟨by norm_num [lenderShare], by norm_num [lenderShare],
    by norm_num [lenderShare], ?_, ?_, ?_, by norm_num,
    by norm_num, ?_, ?_⟩
  · rw [htop 0 le_rfl]; norm_num [lenderShare]
  · rw [htop (1 / 2) (by norm_num)]; norm_num [lenderShare]
  · rw [htop 1 (by norm_num)]; norm_num [lenderShare]
  · exact lenderSharePath_tendsto_one (by norm_num)
      (by norm_num) (by norm_num) (by norm_num)
  · intro t
    exact lenderSharePath_zero_gap (by norm_num) t

#print axioms ComparativeStaticsConcentration.concentration_witness

end ComparativeStaticsConcentration
