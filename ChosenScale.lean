import CostlyScale

/-! Stage 537 (draft): choosing the share of savings spent on scale.

Stage 527's growth condition needs a rate `g > 1` with `g ≤ (1 − σ) β0 L` (savings side, falling in `σ`) and
`g ≤ 1 − dep + κ σ / (1 − σ)` (scale side, rising in `σ`). So the best rate the condition allows at `σ` is
`φ σ = min (A σ) (B σ)`.

(i) `balance_max`: for any falling `A` and rising `B`, a `σ*` with `A σ* = B σ*` maximises `min A B`.
(ii) `best_exists`: on `[0, σm]` with continuous `A`, `B`, some `σ*` maximises `min A B` (a corner or a balance point).
(iii) `A_anti`, `B_mono`, `AB_cont`: stage 527's two sides have these properties on `[0, σm]`, `σm < 1`.
(iv) `chosen_grow`: if at the chosen `σ*` the best rate exceeds one, stage 527's economy grows without bound.

Status: PROVED that a best `σ` exists and that it yields growth when its bound exceeds one. Firms in the model do not
choose `σ`; stage 540 (`ScaleVote`) lets owners vote on it. The bound is a sufficient condition, so the true growth-
maximising `σ` may differ. -/
noncomputable section
open scoped BigOperators
open scoped Classical
open Set Filter Topology

namespace ChosenScale

/-- (i) A balance point maximises the smaller side. -/
theorem balance_max {A B : ℝ → ℝ} {I : Set ℝ} (hA : AntitoneOn A I) (hB : MonotoneOn B I)
    {σs : ℝ} (hs : σs ∈ I) (hbal : A σs = B σs) : ∀ σ ∈ I, min (A σ) (B σ) ≤ min (A σs) (B σs) := by
  intro σ hσ
  rw [← hbal, min_self]
  rcases le_total σ σs with h | h
  · exact (min_le_right _ _).trans (hbal ▸ hB hσ hs h)
  · exact (min_le_left _ _).trans (hA hs hσ h)

/-- (ii) A best `σ` exists on `[0, σm]`. -/
theorem best_exists {A B : ℝ → ℝ} {σm : ℝ} (hσm : 0 ≤ σm) (hA : AntitoneOn A (Icc 0 σm))
    (hB : MonotoneOn B (Icc 0 σm)) (hAc : ContinuousOn A (Icc 0 σm))
    (hBc : ContinuousOn B (Icc 0 σm)) :
    ∃ σs ∈ Icc 0 σm, ∀ σ ∈ Icc 0 σm, min (A σ) (B σ) ≤ min (A σs) (B σs) := by
  have h0 : (0 : ℝ) ∈ Icc 0 σm := ⟨le_rfl, hσm⟩
  have h1 : σm ∈ Icc 0 σm := ⟨hσm, le_rfl⟩
  by_cases c0 : A 0 ≤ B 0
  · refine ⟨0, h0, fun σ hσ => ?_⟩
    rw [min_eq_left c0]
    exact (min_le_left _ _).trans (hA h0 hσ hσ.1)
  by_cases c1 : B σm ≤ A σm
  · refine ⟨σm, h1, fun σ hσ => ?_⟩
    rw [min_eq_right c1]
    exact (min_le_right _ _).trans (hB hσ h1 hσ.2)
  push Not at c0 c1
  have hc : ContinuousOn (fun σ => A σ - B σ) (Icc 0 σm) := hAc.sub hBc
  have hm : (0 : ℝ) ∈ Icc (A σm - B σm) (A 0 - B 0) := ⟨by linarith, by linarith⟩
  obtain ⟨σs, hs, hz⟩ := intermediate_value_Icc' hσm hc hm
  have hz' : A σs - B σs = 0 := hz
  exact ⟨σs, hs, balance_max hA hB hs (by linarith)⟩

/-- Stage 527's savings side. -/
def A (c σ : ℝ) : ℝ := (1 - σ) * c

/-- Stage 527's scale side. -/
def B (dep κ σ : ℝ) : ℝ := 1 - dep + κ * σ / (1 - σ)

/-- (iii) The two sides fall and rise, and are continuous, on `[0, σm]` with `σm < 1`. -/
theorem A_anti {c : ℝ} (hc : 0 ≤ c) (σm : ℝ) : AntitoneOn (A c) (Icc 0 σm) :=
  fun a _ b _ hab => by unfold A; nlinarith

theorem B_mono {dep κ σm : ℝ} (hκ : 0 ≤ κ) (hσm : σm < 1) : MonotoneOn (B dep κ) (Icc 0 σm) := by
  intro a ha b hb hab
  have ha1 : 0 < 1 - a := by linarith [ha.2]
  have hb1 : 0 < 1 - b := by linarith [hb.2]
  unfold B
  have : κ * a / (1 - a) ≤ κ * b / (1 - b) := by
    rw [div_le_div_iff₀ ha1 hb1]; nlinarith
  linarith

theorem AB_cont {c dep κ σm : ℝ} (hσm : σm < 1) :
    ContinuousOn (A c) (Icc 0 σm) ∧ ContinuousOn (B dep κ) (Icc 0 σm) := by
  refine ⟨by unfold A; fun_prop, ?_⟩
  unfold B
  refine ContinuousOn.add continuousOn_const (ContinuousOn.div (by fun_prop) (by fun_prop) ?_)
  intro σ hσ; linarith [hσ.2]

open OverlapUniqueness OverlapHeteroExistence EndogenousCycle InvestmentGrowth ScaleLaw CostlyScale

variable {Sx J Hh : Type*} [Fintype Sx] [Fintype J] [Fintype Hh]

/-- (iv) Growth at the chosen share. -/
theorem chosen_grow [Nonempty Hh] {E : Economy Sx J Hh} {dep κ σm : ℝ} {β0 L : ℝ}
    (hβ00 : 0 ≤ β0) (hβ0 : ∀ h, β0 ≤ E.β h) {ℓ : J → ℝ} (hℓK : ∀ j, ℓ j ≤ E.K j)
    (hℓ : ∀ j, (E.c j + ℓ j / E.θ j) * ℓ j * Fintype.card J ≤ 1) {lo : Sx → ℝ}
    (hlo : ∀ s j, lo s ≤ E.R s j * ℓ j) (hL : ∀ s, L ≤ lo s) (hL0 : 0 ≤ L)
    (hσm0 : 0 ≤ σm) (hσm : σm < 1) (hdep : dep ≤ 1) (hκ : 0 ≤ κ) :
    ∃ σs ∈ Icc 0 σm, (∀ σ ∈ Icc 0 σm,
        min (A (β0 * L) σ) (B dep κ σ) ≤ min (A (β0 * L) σs) (B dep κ σs)) ∧
      (1 < min (A (β0 * L) σs) (B dep κ σs) →
        ∀ {x : ℕ → (Hh → ℝ) × ℝ} {ω : ℕ → Sx}, (∀ t, Good (x t)) →
          (∀ t, CStep E σs dep κ (x t) (ω t) (x (t + 1))) →
          Tendsto (fun t => ∑ h, (x t).1 h) atTop atTop ∧ Tendsto (fun t => (x t).2) atTop atTop) := by
  obtain ⟨hAc, hBc⟩ := AB_cont (c := β0 * L) (dep := dep) (κ := κ) hσm
  obtain ⟨σs, hs, hmax⟩ := best_exists hσm0 (A_anti (mul_nonneg hβ00 hL0) σm) (B_mono hκ hσm) hAc hBc
  refine ⟨σs, hs, hmax, fun hg x ω hgood hstep => ?_⟩
  have h1σ : 0 ≤ 1 - σs := by linarith [hs.2]
  refine costly_grow hβ00 hβ0 hℓK hℓ hlo hs.1 (lt_of_le_of_lt hs.2 hσm) hdep hκ hgood hstep hg
    (fun t => ?_) (min_le_right _ _)
  refine (min_le_left _ _).trans ?_
  unfold A
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hL _) hβ00) h1σ

end ChosenScale

end

#print axioms ChosenScale.balance_max
#print axioms ChosenScale.best_exists
#print axioms ChosenScale.chosen_grow
