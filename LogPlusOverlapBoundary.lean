import UniquenessBoundaries

/-!
# Stage 868: Sharp `RRA = 1` Uniqueness Boundary and Multiplicity for Non-CRRA `LogPlusOverlap` (`RRA > 1`)

Resolves the open `RRA > 1` uniqueness question for Stage 780 (`LogPlusOverlap`) in `docs/ROADMAP.md`
**negatively (proved sharp boundary)**:

Stage 851 (`UniquenessBoundaries.logplus_overlap_unique`) proved that every equilibrium of Stage 780's
non-CRRA overlapping-payoff model (`v_h(w) = log w + g_h(w)`) has unique state-wealth profiles and
unique active asset prices whenever each household satisfies `RRA ≤ 1`, i.e., `w ↦ w * g_h'(w)` is
non-decreasing on `(0, ∞)`.

Here we prove that **Stage 851's `RRA ≤ 1` condition is sharp**: as soon as `w ↦ w * g'(w)` is
allowed to decrease (`RRA > 1`), both the single-household Law of Demand and global equilibrium
uniqueness fail inside `LogPlusOverlap.GEq`:

1. **Valid `C¹` `RRA > 1` bonus (`gRamp_bonus`, `gRamp_rra_gt_one`):** an explicit `C¹` concave
   non-decreasing ramp bonus `gRamp` (`gRamp'(w) = max 0 (min 6 (6 * (b - w) / (b - a)))` with
   `a = 293/320`, `b = 229/160`) satisfies EVERY field of `LogPlusOverlap.Bonus gRamp gRamp' 9`,
   yet strictly violates `MonotoneOn (fun w => w * gRamp' w) (Ioi 0)` (`RRA > 1` on `(a, b)`).
2. **Failure of the single-household Law of Demand (`logplus_single_household_law_of_demand_fails`):**
   even for a SINGLE household with `gRamp` and diagonal payoffs `R = I_2`, two strictly optimal
   unit-budget bundles `u = (3/4, 3/2)` and `v = (1/2, 11/8)` satisfy `0 < ∑ j, (u j - v j) * (q j - r j)`
   (`= 29 / 6936`), directly explaining why Stage 851's per-household Law-of-Demand proof cannot
   extend past `RRA = 1`.
3. **Three distinct `LogPlusOverlap.GEq` equilibria (`logplus_rra_gt_one_three_equilibria`):**
   a concrete symmetric 2-household, 2-state, 2-asset economy (`θ = 10, K = 2, c = 0, S = 1`,
   `π false = (2/13, 11/13)`, `π true = (11/13, 2/13)`, `R = I_2`, `g = gRamp`) satisfying EVERY
   existence hypothesis of `LogPlusOverlap.logplus_exists` admits **three strictly distinct
   `LogPlusOverlap.GEq` equilibria** at exact rational prices `q₁ = (1/2, 1/2)`, `q₂ = (2/3, 1/3)`,
   and `q₃ = (1/3, 2/3)`, with pairwise distinct prices and pairwise distinct state-wealth profiles.
4. **Combined sharp boundary theorem (`logplus_rra_le_one_sharp_boundary`):** packages Stage 851's
   positive uniqueness result for `RRA ≤ 1` alongside the `RRA > 1` 3-equilibrium counterexample.

Not claimed: multiplicity for utilities whose `g'` is strictly log-convex (e.g. pure CRRA `RRA > 1`,
which Stage 504 already proved unique via homotheticity). The obstruction here is genuine
non-homotheticity combined with local `RRA > 1`.
-/

noncomputable section
open scoped BigOperators
open Set Filter Topology
open LogPlusOverlap OverlapUniqueness OverlapHeteroExistence UniquenessBoundaries

namespace LogPlusOverlapBoundary

section RampBonus

/-- Lower ramp threshold `a = 293 / 320`. -/
def aRamp : ℝ := 293 / 320

/-- Upper ramp threshold `b = 229 / 160` (`b - a = 33 / 64 > 0`). -/
def bRamp : ℝ := 229 / 160

/-- Derivative of the `C¹` concave ramp bonus `gRamp`. -/
def gRamp' (w : ℝ) : ℝ :=
  if w ≤ aRamp then 6
  else if w ≤ bRamp then 6 * (bRamp - w) / (bRamp - aRamp)
  else 0

/-- `C¹` concave non-decreasing bonus with `RRA > 1` on `(aRamp, bRamp)`. -/
def gRamp (w : ℝ) : ℝ :=
  if w ≤ aRamp then 6 * w
  else if w ≤ bRamp then 6 * aRamp + 3 * (bRamp - aRamp) - 3 * (bRamp - w) ^ 2 / (bRamp - aRamp)
  else 3 * (aRamp + bRamp)

private lemma ab_lt : aRamp < bRamp := by unfold aRamp bRamp; norm_num
private lemma ab_sub_pos : 0 < bRamp - aRamp := sub_pos.mpr ab_lt

lemma gRamp'_eq_clamp (w : ℝ) :
    gRamp' w = max 0 (min 6 (6 * (bRamp - w) / (bRamp - aRamp))) := by
  have hL : 0 < bRamp - aRamp := ab_sub_pos
  unfold gRamp'
  split_ifs with h1 h2
  · have hge : 6 ≤ 6 * (bRamp - w) / (bRamp - aRamp) := by
      rw [le_div_iff₀ hL]; linarith
    rw [min_eq_left hge, max_eq_right (by norm_num)]
  · have hle : 6 * (bRamp - w) / (bRamp - aRamp) ≤ 6 := by
      rw [div_le_iff₀ hL]; linarith
    have hnn : 0 ≤ 6 * (bRamp - w) / (bRamp - aRamp) :=
      div_nonneg (by linarith) hL.le
    rw [min_eq_right hle, max_eq_right hnn]
  · have hneg : 6 * (bRamp - w) / (bRamp - aRamp) ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (by linarith) hL.le
    rw [min_eq_right (hneg.trans (by norm_num)), max_eq_left hneg]

lemma gRamp'_continuous : Continuous gRamp' := by
  have h : gRamp' = fun w => max 0 (min 6 (6 * (bRamp - w) / (bRamp - aRamp))) :=
    funext gRamp'_eq_clamp
  rw [h]
  fun_prop

lemma gRamp'_antitone : Antitone gRamp' := by
  intro x y hxy
  rw [gRamp'_eq_clamp, gRamp'_eq_clamp]
  have h1 : 6 * (bRamp - y) / (bRamp - aRamp) ≤ 6 * (bRamp - x) / (bRamp - aRamp) :=
    div_le_div_of_nonneg_right (by linarith) ab_sub_pos.le
  exact max_le_max_left 0 (min_le_min_left 6 h1)

lemma gRamp'_nonneg (w : ℝ) : 0 ≤ gRamp' w := by
  rw [gRamp'_eq_clamp]; exact le_max_left _ _

lemma gRamp_hasDerivAt (w : ℝ) : HasDerivAt gRamp (gRamp' w) w := by
  have hL : 0 < bRamp - aRamp := ab_sub_pos
  rcases lt_trichotomy w aRamp with hlt | rfl | hgt
  · have hev : gRamp =ᶠ[𝓝 w] fun x => 6 * x := by
      filter_upwards [Iio_mem_nhds hlt] with x hx
      unfold gRamp; rw [if_pos (le_of_lt hx)]
    have hd : HasDerivAt (fun x : ℝ => 6 * x) 6 w := by
      simpa using (hasDerivAt_id w).const_mul (6 : ℝ)
    have hval : gRamp' w = 6 := by unfold gRamp'; rw [if_pos (le_of_lt hlt)]
    rw [hval]
    exact hd.congr_of_eventuallyEq hev
  · have hval : gRamp' aRamp = 6 := by unfold gRamp'; rw [if_pos le_rfl]
    rw [hval, hasDerivAt_iff_tendsto_slope]
    have hbound : ∀ᶠ x in 𝓝[≠] aRamp,
        ‖slope gRamp aRamp x - 6‖ ≤ (3 / (bRamp - aRamp)) * |x - aRamp| := by
      filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds ab_lt), self_mem_nhdsWithin] with x hx hne
      have hxne : x - aRamp ≠ 0 := sub_ne_zero.mpr hne
      have hga : gRamp aRamp = 6 * aRamp := by unfold gRamp; rw [if_pos le_rfl]
      have hdiff : gRamp x - gRamp aRamp - 6 * (x - aRamp) =
          if x ≤ aRamp then 0 else -3 * (x - aRamp) ^ 2 / (bRamp - aRamp) := by
        unfold gRamp
        split_ifs with hxa hxb
        · rw [hga]; ring
        · rw [hga]; field_simp [hL.ne']; ring
        · exfalso; exact hxb (le_of_lt hx)
      rw [Real.norm_eq_abs, slope_def_field,
        show (gRamp x - gRamp aRamp) / (x - aRamp) - 6 =
          (gRamp x - gRamp aRamp - 6 * (x - aRamp)) / (x - aRamp) by field_simp [hxne],
        hdiff]
      split_ifs
      · simp only [zero_div, abs_zero]
        exact mul_nonneg (div_nonneg (by norm_num) hL.le) (abs_nonneg _)
      · have hsimp : (-3 * (x - aRamp) ^ 2 / (bRamp - aRamp)) / (x - aRamp) =
            -(3 / (bRamp - aRamp)) * (x - aRamp) := by field_simp [hL.ne', hxne]
        rw [hsimp, abs_mul, abs_neg, abs_of_pos (div_pos (by norm_num) hL)]
    have hlim : Tendsto (fun x : ℝ => (3 / (bRamp - aRamp)) * |x - aRamp|) (𝓝[≠] aRamp) (𝓝 0) := by
      have hc : Continuous (fun x : ℝ => (3 / (bRamp - aRamp)) * |x - aRamp|) := by fun_prop
      have h0 := hc.continuousAt (x := aRamp)
      simp only [sub_self, abs_zero, mul_zero] at h0
      exact h0.tendsto.mono_left nhdsWithin_le_nhds
    exact tendsto_sub_nhds_zero_iff.mp (squeeze_zero_norm' hbound hlim)
  · rcases lt_trichotomy w bRamp with hltb | rfl | hgtb
    · have hev : gRamp =ᶠ[𝓝 w] fun x =>
          6 * aRamp + 3 * (bRamp - aRamp) - 3 * (bRamp - x) ^ 2 / (bRamp - aRamp) := by
        filter_upwards [Ioo_mem_nhds hgt hltb] with x hx
        unfold gRamp
        rw [if_neg (not_le.mpr hx.1), if_pos (le_of_lt hx.2)]
      have hval : gRamp' w = 6 * (bRamp - w) / (bRamp - aRamp) := by
        unfold gRamp'; rw [if_neg (not_le.mpr hgt), if_pos (le_of_lt hltb)]
      rw [hval]
      have hd : HasDerivAt (fun x : ℝ =>
          6 * aRamp + 3 * (bRamp - aRamp) - 3 * (bRamp - x) ^ 2 / (bRamp - aRamp))
          (6 * (bRamp - w) / (bRamp - aRamp)) w := by
        have h1 : HasDerivAt (fun x : ℝ => bRamp - x) (-1) w := by
          simpa using (hasDerivAt_const w bRamp).sub (hasDerivAt_id w)
        have h2 : HasDerivAt (fun x : ℝ => (bRamp - x) ^ 2) (2 * (bRamp - w) * (-1)) w := by
          simpa using h1.pow 2
        have h3 := (hasDerivAt_const w (6 * aRamp + 3 * (bRamp - aRamp))).sub
          ((h2.const_mul (3 : ℝ)).div_const (bRamp - aRamp))
        convert h3 using 1
        ring
      exact hd.congr_of_eventuallyEq hev
    · have hval : gRamp' bRamp = 0 := by
        unfold gRamp'
        rw [if_neg (not_le.mpr ab_lt), if_pos le_rfl]
        simp
      rw [hval, hasDerivAt_iff_tendsto_slope]
      have hbound : ∀ᶠ x in 𝓝[≠] bRamp,
          ‖slope gRamp bRamp x - 0‖ ≤ (3 / (bRamp - aRamp)) * |x - bRamp| := by
        filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds ab_lt), self_mem_nhdsWithin] with x hx hne
        have hxne : x - bRamp ≠ 0 := sub_ne_zero.mpr hne
        have hgb : gRamp bRamp = 3 * (aRamp + bRamp) := by
          unfold gRamp
          rw [if_neg (not_le.mpr ab_lt), if_pos le_rfl]
          ring
        have hdiff : gRamp x - gRamp bRamp =
            if x ≤ bRamp then -3 * (x - bRamp) ^ 2 / (bRamp - aRamp) else 0 := by
          unfold gRamp
          rw [if_neg (not_le.mpr hx)]
          split_ifs with hxb
          · rw [hgb]; field_simp [hL.ne']; ring
          · rw [hgb]; ring
        rw [sub_zero, Real.norm_eq_abs, slope_def_field, hdiff]
        split_ifs
        · have hsimp : (-3 * (x - bRamp) ^ 2 / (bRamp - aRamp)) / (x - bRamp) =
              -(3 / (bRamp - aRamp)) * (x - bRamp) := by field_simp [hL.ne', hxne]
          rw [hsimp, abs_mul, abs_neg, abs_of_pos (div_pos (by norm_num) hL)]
        · simp only [zero_div, abs_zero]
          exact mul_nonneg (div_nonneg (by norm_num) hL.le) (abs_nonneg _)
      have hlim : Tendsto (fun x : ℝ => (3 / (bRamp - aRamp)) * |x - bRamp|) (𝓝[≠] bRamp) (𝓝 0) := by
        have hc : Continuous (fun x : ℝ => (3 / (bRamp - aRamp)) * |x - bRamp|) := by fun_prop
        have h0 := hc.continuousAt (x := bRamp)
        simp only [sub_self, abs_zero, mul_zero] at h0
        exact h0.tendsto.mono_left nhdsWithin_le_nhds
      exact tendsto_sub_nhds_zero_iff.mp (squeeze_zero_norm' hbound hlim)
    · have hev : gRamp =ᶠ[𝓝 w] fun _ => 3 * (aRamp + bRamp) := by
        filter_upwards [Ioi_mem_nhds hgtb] with x hx
        unfold gRamp
        rw [if_neg (not_le.mpr (ab_lt.trans hx)), if_neg (not_le.mpr hx)]
      have hval : gRamp' w = 0 := by
        unfold gRamp'
        rw [if_neg (not_le.mpr (ab_lt.trans hgtb)), if_neg (not_le.mpr hgtb)]
      rw [hval]
      exact (hasDerivAt_const w (3 * (aRamp + bRamp))).congr_of_eventuallyEq hev

lemma gRamp_tangent (x y : ℝ) : gRamp y ≤ gRamp x + gRamp' x * (y - x) := by
  let h : ℝ → ℝ := fun z => gRamp z - gRamp x - gRamp' x * (z - x)
  have hhx : h x = 0 := by simp [h]
  have hh_deriv : ∀ z : ℝ, HasDerivAt h (gRamp' z - gRamp' x) z := fun z => by
    have h1 := (gRamp_hasDerivAt z).sub_const (gRamp x)
    have h2 : HasDerivAt (fun u : ℝ => gRamp' x * (u - x)) (gRamp' x) z := by
      simpa using ((hasDerivAt_id z).sub_const x).const_mul (gRamp' x)
    exact h1.sub h2
  have hh_le : h y ≤ 0 := by
    rcases le_total x y with hxy | hyx
    · have hanti : AntitoneOn h (Icc x y) := by
        refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc x y)
          (fun z _ => (hh_deriv z).continuousAt.continuousWithinAt)
          (fun z _ => (hh_deriv z).hasDerivWithinAt)
          (fun z hz => by
            have := gRamp'_antitone (interior_subset hz).1
            linarith)
      rw [← hhx]
      exact hanti ⟨le_rfl, hxy⟩ ⟨hxy, le_rfl⟩ hxy
    · have hmono : MonotoneOn h (Icc y x) := by
        refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc y x)
          (fun z _ => (hh_deriv z).continuousAt.continuousWithinAt)
          (fun z _ => (hh_deriv z).hasDerivWithinAt)
          (fun z hz => by
            have := gRamp'_antitone (interior_subset hz).2
            linarith)
      rw [← hhx]
      exact hmono ⟨le_rfl, hyx⟩ ⟨hyx, le_rfl⟩ hyx
  simp only [h] at hh_le
  linarith

/-- **`gRamp` satisfies every hypothesis of `LogPlusOverlap.Bonus gRamp gRamp' 9`.** -/
theorem gRamp_bonus : Bonus gRamp gRamp' 9 where
  cont := continuous_iff_continuousAt.mpr fun w => (gRamp_hasDerivAt w).continuousAt
  conc := by
    refine ⟨convex_Ici 0, fun x _ y _ a b ha hb hab => ?_⟩
    set m : ℝ := a * x + b * y
    have h1 := mul_le_mul_of_nonneg_left (gRamp_tangent m x) ha
    have h2 := mul_le_mul_of_nonneg_left (gRamp_tangent m y) hb
    have hlin : a * (gRamp m + gRamp' m * (x - m)) + b * (gRamp m + gRamp' m * (y - m)) =
        gRamp m := by
      have : a * x + b * y - (a + b) * m = 0 := by rw [hab]; simp [m]
      calc a * (gRamp m + gRamp' m * (x - m)) + b * (gRamp m + gRamp' m * (y - m))
          = (a + b) * gRamp m + gRamp' m * (a * x + b * y - (a + b) * m) := by ring
        _ = gRamp m := by rw [hab, this]; ring
    simp only [smul_eq_mul]
    linarith
  mono := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0)
    (fun w _ => (gRamp_hasDerivAt w).continuousAt.continuousWithinAt)
    (fun w _ => (gRamp_hasDerivAt w).hasDerivWithinAt)
    (fun w _ => gRamp'_nonneg w)
  deriv := fun w _ => gRamp_hasDerivAt w
  dnn := fun w _ => gRamp'_nonneg w
  dle := fun w hw => by
    unfold gRamp'
    split_ifs with h1 h2
    · unfold aRamp at h1; linarith
    · have hle : 6 * (bRamp - w) / (bRamp - aRamp) ≤ 6 := by
        rw [div_le_iff₀ ab_sub_pos]; linarith
      have hmul : w * (6 * (bRamp - w) / (bRamp - aRamp)) ≤ w * 6 :=
        mul_le_mul_of_nonneg_left hle hw.le
      unfold bRamp at h2
      linarith
    · simp only [mul_zero]; norm_num
  dcont := gRamp'_continuous.continuousOn

/-- **`gRamp` strictly violates Stage 851's `RRA ≤ 1` condition (`MonotoneOn (w * g'(w))`):**
at `w₁ = 1 < 4 / 3 = w₂`, `1 * gRamp' 1 = 276 / 55 > 4 / 3 * gRamp' (4 / 3) = 448 / 165`. -/
theorem gRamp_rra_gt_one : ¬ MonotoneOn (fun w => w * gRamp' w) (Ioi 0) := by
  intro hmono
  have hle := hmono (show (1 : ℝ) ∈ Ioi 0 by norm_num)
    (show (4 / 3 : ℝ) ∈ Ioi 0 by norm_num) (by norm_num)
  unfold gRamp' aRamp bRamp at hle
  norm_num at hle

end RampBonus

section CounterexampleEconomy

/-- Diagonal 2×2 payoff matrix (`R = I_2`), so `W R u s = u s`. -/
def diagR (s j : Bool) : ℝ := if s = j then 1 else 0

/-- Symmetric opposing beliefs: household `false` puts `2/13` on `false`, `11/13` on `true`;
household `true` puts `11/13` on `false`, `2/13` on `true`. -/
def symPi (h s : Bool) : ℝ := if h = s then 2 / 13 else 11 / 13

/-- Common supply parameters: `θ = 10, K = 2, c = 0`, unit household savings `S = 1`. -/
def symTheta (_ : Bool) : ℝ := 10
def symK (_ : Bool) : ℝ := 2
def symC (_ : Bool) : ℝ := 0
def symS (_ : Bool) : ℝ := 1

private lemma W_diagR (u : Bool → ℝ) (s : Bool) : W diagR u s = u s := by
  unfold W diagR
  cases s <;> simp

private lemma supplyC_sym {q : ℝ} (hq : 1 / 5 ≤ q) : supplyC 10 2 0 q = 2 := by
  unfold supplyC
  rw [sub_zero, max_eq_right (by linarith), min_eq_left (by linarith)]

private lemma gRamp'_eval_five_eighths : gRamp' (5 / 8) = 6 := by
  unfold gRamp' aRamp; norm_num

private lemma gRamp'_eval_eleven_eighths : gRamp' (11 / 8) = 36 / 55 := by
  unfold gRamp' aRamp bRamp; norm_num

private lemma gRamp'_eval_three_quarters : gRamp' (3 / 4) = 6 := by
  unfold gRamp' aRamp; norm_num

private lemma gRamp'_eval_three_halves : gRamp' (3 / 2) = 0 := by
  unfold gRamp' aRamp bRamp; norm_num

private lemma gRamp'_eval_five_quarters : gRamp' (5 / 4) = 116 / 55 := by
  unfold gRamp' aRamp bRamp; norm_num

private lemma gRamp'_eval_one_half : gRamp' (1 / 2) = 6 := by
  unfold gRamp' aRamp; norm_num

/-- **Failure of the single-household Law of Demand when `RRA > 1`:**
for a single household with `gRamp`, beliefs `(2/13, 11/13)`, and diagonal payoffs `R = I_2`,
`u = (3/4, 3/2)` is optimal at `q = (2/3, 1/3)` (spending `1`) and `v = (1/2, 11/8)` is optimal
at `r = (160/289, 152/289)` (spending `1`), yet
`0 < ∑ j, (u j - v j) * (q j - r j)` (`= 29 / 6936`). -/
theorem logplus_single_household_law_of_demand_fails :
    ∃ (q r u v : Bool → ℝ),
      (∀ j, 0 < q j) ∧ (∀ j, 0 < r j) ∧
      (∀ j, 0 ≤ u j) ∧ (∀ j, 0 ≤ v j) ∧
      (∀ s, 0 < W diagR u s) ∧ (∀ s, 0 < W diagR v s) ∧
      (∑ j, q j * u j = 1) ∧ (∑ j, r j * v j = 1) ∧
      (∀ x : Bool → ℝ, (∀ j, 0 ≤ x j) → (∀ s, 0 < W diagR x s) → ∑ j, q j * x j ≤ 1 →
        V (symPi false) diagR gRamp x ≤ V (symPi false) diagR gRamp u) ∧
      (∀ x : Bool → ℝ, (∀ j, 0 ≤ x j) → (∀ s, 0 < W diagR x s) → ∑ j, r j * x j ≤ 1 →
        V (symPi false) diagR gRamp x ≤ V (symPi false) diagR gRamp v) ∧
      0 < ∑ j, (u j - v j) * (q j - r j) := by
  let q : Bool → ℝ := fun j => if j then 1 / 3 else 2 / 3
  let u : Bool → ℝ := fun j => if j then 3 / 2 else 3 / 4
  let r : Bool → ℝ := fun j => if j then 152 / 289 else 160 / 289
  let v : Bool → ℝ := fun j => if j then 11 / 8 else 1 / 2
  have hpi : ∀ s, 0 < symPi false s := fun s => by cases s <;> norm_num [symPi]
  have hbud_u : ∑ j, q j * u j = 1 := by simp [Fintype.sum_bool, q, u]; norm_num
  have hbud_v : ∑ j, r j * v j = 1 := by simp [Fintype.sum_bool, r, v]; norm_num
  have hres_u : ∀ j, resvG (symPi false) diagR gRamp' (13 / 22) u j = q j := fun j => by
    unfold resvG mu
    cases j <;>
    · simp only [Fintype.sum_bool, W_diagR, diagR, symPi, u, q, ite_true, ite_false,
        Bool.false_eq_true, Bool.true_eq_false, gRamp'_eval_three_quarters, gRamp'_eval_three_halves]
      norm_num
  have hres_v : ∀ j, resvG (symPi false) diagR gRamp' (130 / 289) v j = r j := fun j => by
    unfold resvG mu
    cases j <;>
    · simp only [Fintype.sum_bool, W_diagR, diagR, symPi, v, r, ite_true, ite_false,
        Bool.false_eq_true, Bool.true_eq_false, gRamp'_eval_one_half, gRamp'_eval_eleven_eighths]
      norm_num
  refine ⟨q, r, u, v,
    fun j => by cases j <;> norm_num [q],
    fun j => by cases j <;> norm_num [r],
    fun j => by cases j <;> norm_num [u],
    fun j => by cases j <;> norm_num [v],
    fun s => by rw [W_diagR]; cases s <;> norm_num [u],
    fun s => by rw [W_diagR]; cases s <;> norm_num [v],
    hbud_u, hbud_v,
    fun x hx hWx hbx => house_optimal hpi gRamp_bonus (by norm_num) (fun j => by cases j <;> norm_num [u])
      (fun s => by rw [W_diagR]; cases s <;> norm_num [u]) (fun j => (hres_u j).le)
      (fun j _ => hres_u j) hbud_u hx hWx hbx,
    fun x hx hWx hbx => house_optimal hpi gRamp_bonus (by norm_num) (fun j => by cases j <;> norm_num [v])
      (fun s => by rw [W_diagR]; cases s <;> norm_num [v]) (fun j => (hres_v j).le)
      (fun j _ => hres_v j) hbud_v hx hWx hbx, ?_⟩
  simp only [Fintype.sum_bool, u, v, q, r, ite_true, ite_false]
  norm_num

/-- **Three strictly distinct `LogPlusOverlap.GEq` equilibria under `RRA > 1`:**
with symmetric households (`Bool`), 2 states (`Bool`), 2 diagonal assets (`Bool`), and valid
`Bonus gRamp gRamp' 9`, every hypothesis of `LogPlusOverlap.logplus_exists` holds, yet there are
THREE strictly distinct equilibria at `q₁ = (1/2, 1/2)`, `q₂ = (2/3, 1/3)`, and `q₃ = (1/3, 2/3)`,
with pairwise distinct prices and pairwise distinct state-wealth profiles. -/
theorem logplus_rra_gt_one_three_equilibria :
    -- All Stage 780 existence hypotheses hold
    (∀ j, 0 < symTheta j) ∧ (∀ j, 0 ≤ symC j) ∧ (∀ j, 0 < symK j) ∧
    (∀ h, 0 < symS h) ∧ (∀ h s, 0 < symPi h s) ∧ (∀ h, ∑ s, symPi h s = 1) ∧
    (∀ s j, 0 ≤ diagR s j) ∧ (∀ s, ∃ j, 0 < diagR s j) ∧ (∀ j, ∃ s, 0 < diagR s j) ∧
    (∀ _ : Bool, Bonus gRamp gRamp' 9) ∧
    -- Three strictly distinct GEq equilibria
    ∃ (q₁ q₂ q₃ : Bool → ℝ) (u₁ u₂ u₃ : Bool → Bool → ℝ),
      GEq symTheta symK symC symPi diagR (fun _ => gRamp) symS q₁ u₁ ∧
      GEq symTheta symK symC symPi diagR (fun _ => gRamp) symS q₂ u₂ ∧
      GEq symTheta symK symC symPi diagR (fun _ => gRamp) symS q₃ u₃ ∧
      q₁ ≠ q₂ ∧ q₁ ≠ q₃ ∧ q₂ ≠ q₃ ∧
      W diagR (u₁ false) false ≠ W diagR (u₂ false) false ∧
      W diagR (u₁ false) false ≠ W diagR (u₃ false) false ∧
      W diagR (u₂ false) false ≠ W diagR (u₃ false) false := by
  have hpi : ∀ h s, 0 < symPi h s := fun h s => by cases h <;> cases s <;> norm_num [symPi]
  let q₁ : Bool → ℝ := fun _ => 1 / 2
  let u₁ : Bool → Bool → ℝ := fun h j => if h = j then 5 / 8 else 11 / 8
  let q₂ : Bool → ℝ := fun j => if j then 1 / 3 else 2 / 3
  let u₂ : Bool → Bool → ℝ := fun h j =>
    if h then (if j then 1 / 2 else 5 / 4) else (if j then 3 / 2 else 3 / 4)
  let q₃ : Bool → ℝ := fun j => if j then 2 / 3 else 1 / 3
  let u₃ : Bool → Bool → ℝ := fun h j =>
    if h then (if j then 3 / 4 else 3 / 2) else (if j then 5 / 4 else 1 / 2)
  have hGE1 : GEq symTheta symK symC symPi diagR (fun _ => gRamp) symS q₁ u₁ := by
    have hbud : ∀ h, ∑ j, q₁ j * u₁ h j = symS h := fun h => by
      cases h <;> simp [Fintype.sum_bool, q₁, u₁, symS] <;> norm_num
    have hres : ∀ h j, resvG (symPi h) diagR gRamp' (65 / 152) (u₁ h) j = q₁ j := fun h j => by
      unfold resvG mu
      cases h <;> cases j <;>
      · simp only [Fintype.sum_bool, W_diagR, diagR, symPi, u₁, q₁, ite_true, ite_false,
          Bool.false_eq_true, Bool.true_eq_false, gRamp'_eval_five_eighths,
          gRamp'_eval_eleven_eighths]
        norm_num
    refine ⟨⟨fun h j => by cases h <;> cases j <;> norm_num [u₁],
      fun j => by cases j <;> simp [Fintype.sum_bool, u₁, symK] <;> norm_num⟩,
      fun _ => by norm_num [q₁], hbud,
      fun h s => by rw [W_diagR]; cases h <;> cases s <;> norm_num [u₁],
      fun h v hv hWv hbv => house_optimal (hpi h) gRamp_bonus (by norm_num)
        (fun j => by cases h <;> cases j <;> norm_num [u₁])
        (fun s => by rw [W_diagR]; cases h <;> cases s <;> norm_num [u₁])
        (fun j => (hres h j).le) (fun j _ => hres h j) (hbud h) hv hWv hbv,
      fun j => by
        simp only [symTheta, symK, symC, q₁, supplyC_sym (by norm_num : (1 / 5 : ℝ) ≤ 1 / 2)]
        cases j <;> simp [Fintype.sum_bool, u₁] <;> norm_num⟩
  have hGE2 : GEq symTheta symK symC symPi diagR (fun _ => gRamp) symS q₂ u₂ := by
    have hbud : ∀ h, ∑ j, q₂ j * u₂ h j = symS h := fun h => by
      cases h <;> simp [Fintype.sum_bool, q₂, u₂, symS] <;> norm_num
    let w₂ : Bool → ℝ := fun h => if h then 13 / 48 else 13 / 22
    have hres : ∀ h j, resvG (symPi h) diagR gRamp' (w₂ h) (u₂ h) j = q₂ j := fun h j => by
      unfold resvG mu
      cases h <;> cases j <;>
      · simp only [Fintype.sum_bool, W_diagR, diagR, symPi, u₂, q₂, w₂, ite_true, ite_false,
          Bool.false_eq_true, Bool.true_eq_false, gRamp'_eval_three_quarters,
          gRamp'_eval_three_halves, gRamp'_eval_five_quarters, gRamp'_eval_one_half]
        norm_num
    refine ⟨⟨fun h j => by cases h <;> cases j <;> norm_num [u₂],
      fun j => by cases j <;> simp [Fintype.sum_bool, u₂, symK] <;> norm_num⟩,
      fun j => by cases j <;> norm_num [q₂], hbud,
      fun h s => by rw [W_diagR]; cases h <;> cases s <;> norm_num [u₂],
      fun h v hv hWv hbv => house_optimal (hpi h) gRamp_bonus
        (by cases h <;> norm_num [w₂])
        (fun j => by cases h <;> cases j <;> norm_num [u₂])
        (fun s => by rw [W_diagR]; cases h <;> cases s <;> norm_num [u₂])
        (fun j => (hres h j).le) (fun j _ => hres h j) (hbud h) hv hWv hbv,
      fun j => by
        cases j
        · simp only [symTheta, symK, symC, q₂, ite_false,
            supplyC_sym (by norm_num : (1 / 5 : ℝ) ≤ 2 / 3), Fintype.sum_bool, u₂, ite_true]
          norm_num
        · simp only [symTheta, symK, symC, q₂, ite_true,
            supplyC_sym (by norm_num : (1 / 5 : ℝ) ≤ 1 / 3), Fintype.sum_bool, u₂, ite_false]
          norm_num⟩
  have hGE3 : GEq symTheta symK symC symPi diagR (fun _ => gRamp) symS q₃ u₃ := by
    have hbud : ∀ h, ∑ j, q₃ j * u₃ h j = symS h := fun h => by
      cases h <;> simp [Fintype.sum_bool, q₃, u₃, symS] <;> norm_num
    let w₃ : Bool → ℝ := fun h => if h then 13 / 22 else 13 / 48
    have hres : ∀ h j, resvG (symPi h) diagR gRamp' (w₃ h) (u₃ h) j = q₃ j := fun h j => by
      unfold resvG mu
      cases h <;> cases j <;>
      · simp only [Fintype.sum_bool, W_diagR, diagR, symPi, u₃, q₃, w₃, ite_true, ite_false,
          Bool.false_eq_true, Bool.true_eq_false, gRamp'_eval_three_quarters,
          gRamp'_eval_three_halves, gRamp'_eval_five_quarters, gRamp'_eval_one_half]
        norm_num
    refine ⟨⟨fun h j => by cases h <;> cases j <;> norm_num [u₃],
      fun j => by cases j <;> simp [Fintype.sum_bool, u₃, symK] <;> norm_num⟩,
      fun j => by cases j <;> norm_num [q₃], hbud,
      fun h s => by rw [W_diagR]; cases h <;> cases s <;> norm_num [u₃],
      fun h v hv hWv hbv => house_optimal (hpi h) gRamp_bonus
        (by cases h <;> norm_num [w₃])
        (fun j => by cases h <;> cases j <;> norm_num [u₃])
        (fun s => by rw [W_diagR]; cases h <;> cases s <;> norm_num [u₃])
        (fun j => (hres h j).le) (fun j _ => hres h j) (hbud h) hv hWv hbv,
      fun j => by
        cases j
        · simp only [symTheta, symK, symC, q₃, ite_false,
            supplyC_sym (by norm_num : (1 / 5 : ℝ) ≤ 1 / 3), Fintype.sum_bool, u₃, ite_true]
          norm_num
        · simp only [symTheta, symK, symC, q₃, ite_true,
            supplyC_sym (by norm_num : (1 / 5 : ℝ) ≤ 2 / 3), Fintype.sum_bool, u₃, ite_false]
          norm_num⟩
  refine ⟨fun _ => by norm_num [symTheta], fun _ => le_rfl, fun _ => by norm_num [symK],
    fun _ => by norm_num [symS], hpi,
    fun h => by cases h <;> simp [Fintype.sum_bool, symPi] <;> norm_num,
    fun s j => by cases s <;> cases j <;> norm_num [diagR],
    fun s => ⟨s, by simp [diagR]⟩, fun j => ⟨j, by simp [diagR]⟩,
    fun _ => gRamp_bonus,
    q₁, q₂, q₃, u₁, u₂, u₃, hGE1, hGE2, hGE3,
    fun h => by have := congrFun h true; norm_num [q₁, q₂] at this,
    fun h => by have := congrFun h true; norm_num [q₁, q₃] at this,
    fun h => by have := congrFun h true; norm_num [q₂, q₃] at this,
    by rw [W_diagR, W_diagR]; norm_num [u₁, u₂],
    by rw [W_diagR, W_diagR]; norm_num [u₁, u₃],
    by rw [W_diagR, W_diagR]; norm_num [u₂, u₃]⟩

/-- **Exact sharp `RRA = 1` boundary for non-CRRA `LogPlusOverlap` equilibria:**
1. (`RRA ≤ 1` — Stage 851): whenever `w ↦ w * g_h'(w)` is non-decreasing on `(0, ∞)` for every
   household `h`, state wealths and active prices are globally unique across all `LogPlusOverlap.GEq`.
2. (`RRA > 1` — Stage 868): dropping `MonotoneOn (fun w => w * g'(w)) (Ioi 0)` admits a valid
   `LogPlusOverlap` economy with THREE strictly distinct equilibria. -/
theorem logplus_rra_le_one_sharp_boundary :
    (∀ {Sx J Hh : Type*} [Fintype Sx] [Fintype J] [Fintype Hh] [Nonempty Sx] [DecidableEq J]
      {θ K c : J → ℝ}, (∀ j, 0 < θ j) → (∀ j, 0 < K j) →
      ∀ {π : Hh → Sx → ℝ} {R : Sx → J → ℝ} {S : Hh → ℝ},
        (∀ h, 0 < S h) → (∀ h s, 0 < π h s) → (∀ s j, 0 ≤ R s j) →
        ∀ {g g' : Hh → ℝ → ℝ} {B : ℝ}, (∀ h, Bonus (g h) (g' h) B) →
          (∀ h, MonotoneOn (fun w => w * g' h w) (Ioi 0)) →
          ∀ {q q' : J → ℝ} {u u' : Hh → J → ℝ},
            GEq θ K c π R g S q u → GEq θ K c π R g S q' u' →
            (∀ h s, W R (u h) s = W R (u' h) s) ∧
            (∀ j, (0 < ∑ h, u h j ∨ 0 < ∑ h, u' h j ∨ c j = 0) → q j = q' j)) ∧
    (¬ MonotoneOn (fun w => w * gRamp' w) (Ioi 0) ∧
      ∃ (q₁ q₂ q₃ : Bool → ℝ) (u₁ u₂ u₃ : Bool → Bool → ℝ),
        GEq symTheta symK symC symPi diagR (fun _ => gRamp) symS q₁ u₁ ∧
        GEq symTheta symK symC symPi diagR (fun _ => gRamp) symS q₂ u₂ ∧
        GEq symTheta symK symC symPi diagR (fun _ => gRamp) symS q₃ u₃ ∧
        q₁ ≠ q₂ ∧ q₁ ≠ q₃ ∧ q₂ ≠ q₃) := by
  refine ⟨?_, gRamp_rra_gt_one, ?_⟩
  · intro Sx J Hh _ _ _ _ _ θ K c hθ hK π R S hS hπ hR g g' B hb hRRA q q' u u' heq1 heq2
    exact logplus_overlap_unique hθ hK hS hπ hR hb hRRA heq1 heq2
  · obtain ⟨_, _, _, _, _, _, _, _, _, _, q₁, q₂, q₃, u₁, u₂, u₃, h1, h2, h3, h12, h13, h23, -⟩ :=
      logplus_rra_gt_one_three_equilibria
    exact ⟨q₁, q₂, q₃, u₁, u₂, u₃, h1, h2, h3, h12, h13, h23⟩

end CounterexampleEconomy

end LogPlusOverlapBoundary

#print axioms LogPlusOverlapBoundary.gRamp_bonus
#print axioms LogPlusOverlapBoundary.gRamp_rra_gt_one
#print axioms LogPlusOverlapBoundary.logplus_single_household_law_of_demand_fails
#print axioms LogPlusOverlapBoundary.logplus_rra_gt_one_three_equilibria
#print axioms LogPlusOverlapBoundary.logplus_rra_le_one_sharp_boundary
