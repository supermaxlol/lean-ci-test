/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import IntervalParameters
import FirmOptimalComputeDemand
import HouseholdComputeDemand
import ConcentrationBounds

/-!
# Parameter bounds: sign regions for the bridge predictions (Stage 1314)

Milestone 10 states the restricted model's predictions in checkable
form. A signed prediction without its parameter region is not
checkable: outside the region the sign can flatten or reverse, and
an observation there neither confirms nor refutes anything. This
stage gives, for each bridge prediction, the region where its sign
holds, the boundary behaviour at the region edge, and witness
parameters inside, on the boundary, and outside.

The predictions covered, listed explicitly:

* Collateral (Stage 1310's prediction, stated here on primitives):
  investment capped by pledgeable land, `min desired (land / rho)`
  with `rho` the required collateral ratio, is strictly decreasing
  in `rho` on the binding region `land / rho < desired` and flat
  off it. The kink at `rho = land / desired` is exact.
* Concentration (Stage 1311's prediction): the one-step
  return-weighted lender share rises with the lender return (hence
  with the return gap at fixed borrower return) for interior
  initial shares, is flat at the share boundaries `s = 0` and
  `s = 1`, and falls below the initial share when the gap is
  negative. The Stage 1262 floor cap on the top share is cited as
  the level bound that accompanies the sign.
* Revaluation (Stage 1312's prediction): investment capped by
  `chi * landValue` rises with land value only on the binding
  region `chi * landValue < desired`; on the non-binding region
  the response is exactly zero, which is the flat leg behind the
  consistency reading of a null revaluation response.
* Elasticity (Stage 1169): the price elasticity of derived compute
  demand, `-(1 / (1 - gamma))`, is negative exactly on
  `gamma < 1` (with `gamma > 0` for the demand formula), positive
  for `gamma > 1`, and degenerate at `gamma = 1`. Stage 1169's
  `demand_scaling` is cited; its statement carries no `gamma < 1`
  hypothesis, so the sign region is a real restriction, not a
  restatement.
* Expenditure share (Stage 1172): the share equals the taste
  weight `theta` as a formula for every `theta`, but it is a
  share, in `(0, 1)`, only on the region `theta ∈ (0, 1)`;
  outside, the same formula returns values no share can take.

**Results.**

* `cappedInvestment` region lemmas: strict response below the cap,
  flat at and above it, boundary value at the cap.
* `collateral_sign_region`, `collateral_flat_region`,
  `collateral_boundary`: the three regimes in `rho`, with the
  boundary point computed.
* `lenderShare_strictMono_return`, `lenderShare_vs_initial`,
  `lenderShare_boundaries`: sign, reversal, and flat boundaries
  for the concentration prediction; `floor_cap_region` cites
  Stage 1262 `floor_bounds_top` as the accompanying level region.
* `revaluation_sign_region`, `revaluation_flat_region`,
  `revaluation_boundary`: positive response only when binding,
  exact zero response when not.
* `elasticity_sign_region`, `elasticity_boundary`: sign of
  `-(1 / (1 - gamma))` by region, cited against Stage 1169
  `demand_scaling` and `demand_strictAntiOn_price`.
* `share_region`: Stage 1172 `theta_endogenous_share` with its
  interpretation region.
* `capacity_box_binding`, `capacity_box_flat`: interval
  propagation in the Stage 1092 form — a parameter box lying
  wholly in the binding region keeps the sign throughout, a box
  wholly in the flat region keeps the zero response throughout.
* `sign_region_not_point` (NEGATIVE, headline): outside the
  elasticity region the sign reverses — at `gamma = 2` derived
  demand doubles when the price doubles, by Stage 1169
  `demand_scaling` itself. A prediction quoted without its region
  is unfalsifiable in the bad way: the same formula gives both
  signs, and only the region says which is predicted.
* `box_straddling_boundary` (NEGATIVE companion): a parameter box
  straddling the collateral boundary contains both a binding and
  a flat point, so interval uncertainty that crosses the boundary
  determines no sign at all.
* `parameter_bounds_witness`: every region at explicit numbers —
  inside, on the boundary, and outside — computed.

**Built on.** Stage 1092 (`IntervalParameters.mul_mem_nonneg`), Stage 1169 (`FirmOptimalComputeDemand.demand_scaling`,
`demand_strictAntiOn_price`, `cstar_pos`), Stage 1172
(`HouseholdComputeDemand.theta_endogenous_share`), Stage 1262
(`ConcentrationBounds.floor_bounds_top`). Stages 1310–1312 and
1300 are the intended owners of the collateral, concentration,
revaluation and dominance predictions; their drafts are complete
and integrate before this stage in stage order, but no name from
them is cited here and the regions are stated on the primitives
those stages use — desired investment, pledgeable land, required
collateral ratio, pledgeability, initial share, lender and
borrower returns. Equivalence of the reduced forms below to the
Stage 1295/1310/1312 forms is unproved and holds only under the
`own = 0` restriction (with `sought = desired`; no own-funds
floor and no `max 0` here), and to Stage 1311's `lenderShare`
only at `Rd = Rg + g`: a named interface remainder. The sign
regions therefore formally apply to these reduced forms, not, as stated,
to the 1310–1312 predictions they are named for. The Stage 1300 sufficient conditions enter the
same way: binding collateral and low pledgeability are the
binding region below; no constant from Stage 1300 is asserted.

**Status: PARTIAL.** Sign regions, boundaries and interval
propagation for the listed predictions. The capped-investment and
one-step share forms are the restricted model's reduced forms as
designed for Stages 1295/1297/1310–1312; equilibrium-level
comparative statics belong to those stages.

**Not claimed.** That any real economy's parameters lie in any
region here; that a sign observed in data selects a regime
(Stage 1313); any estimate, standard error, or sampling statement.
-/

namespace ParameterBounds

open Set

/-- Investment capped by a financing capacity: the reduced form
shared by the collateral and revaluation predictions. -/
def cappedInvestment (desired cap : ℝ) : ℝ := min desired cap

/-- Collateral-capped investment: capacity is land value over the
required collateral ratio `rho`. -/
noncomputable def collateralInvestment (desired land rho : ℝ) : ℝ :=
  cappedInvestment desired (land / rho)

/-- Revaluation-capped investment: capacity is pledgeability
times land value. -/
def revaluationInvestment (desired chi land : ℝ) : ℝ :=
  cappedInvestment desired (chi * land)

/-- One-step return-weighted lender share: initial share `s`,
lender gross return `Rd`, borrower gross return `Rg`. -/
noncomputable def lenderShare (s Rd Rg : ℝ) : ℝ :=
  s * Rd / (s * Rd + (1 - s) * Rg)

/-- Price elasticity of derived compute demand, Stage 1169 form. -/
noncomputable def elasticity (gamma : ℝ) : ℝ := -(1 / (1 - gamma))

theorem cappedInvestment_binding {desired cap : ℝ} (h : cap ≤ desired) :
    cappedInvestment desired cap = cap :=
  min_eq_right h

theorem cappedInvestment_flat {desired cap : ℝ} (h : desired ≤ cap) :
    cappedInvestment desired cap = desired :=
  min_eq_left h

theorem cappedInvestment_strictMono_binding {desired cap₁ cap₂ : ℝ}
    (h : cap₁ < cap₂) (h₂ : cap₂ ≤ desired) :
    cappedInvestment desired cap₁ < cappedInvestment desired cap₂ := by
  rw [cappedInvestment_binding (h.le.trans h₂),
    cappedInvestment_binding h₂]
  exact h

/-- Collateral sign region: on the binding region, investment is
strictly decreasing in the required collateral ratio. -/
theorem collateral_sign_region {desired land rho₁ rho₂ : ℝ}
    (hland : 0 < land) (hrho₁ : 0 < rho₁) (h : rho₁ < rho₂)
    (hbind : land / rho₁ ≤ desired) :
    collateralInvestment desired land rho₂
      < collateralInvestment desired land rho₁ := by
  unfold collateralInvestment
  apply cappedInvestment_strictMono_binding _ hbind
  exact div_lt_div_of_pos_left hland hrho₁ h

/-- Collateral flat region: once capacity covers desired
investment at the tighter ratio, tightening further within the
flat region changes nothing. -/
theorem collateral_flat_region {desired land rho₁ rho₂ : ℝ}
    (hland : 0 < land) (hrho₁ : 0 < rho₁) (h : rho₁ ≤ rho₂)
    (hflat : desired ≤ land / rho₂) :
    collateralInvestment desired land rho₁ = desired
      ∧ collateralInvestment desired land rho₂ = desired := by
  have hcap : land / rho₂ ≤ land / rho₁ :=
    div_le_div_of_nonneg_left hland.le hrho₁ h
  exact ⟨cappedInvestment_flat (hflat.trans hcap),
    cappedInvestment_flat hflat⟩

/-- Collateral boundary: at `rho = land / desired` investment
equals desired investment exactly; the kink point. -/
theorem collateral_boundary {desired land : ℝ}
    (hdesired : 0 < desired) (hland : 0 < land) :
    collateralInvestment desired land (land / desired) = desired := by
  unfold collateralInvestment cappedInvestment
  have hcap : land / (land / desired) = desired := by
    field_simp
  rw [hcap, min_self]

/-- Concentration sign region: interior initial share, positive
borrower return — the lender share is strictly increasing in the
lender return, hence in the return gap at fixed `Rg`. -/
theorem lenderShare_strictMono_return {s Rg Rd₁ Rd₂ : ℝ}
    (hs0 : 0 < s) (hs1 : s < 1) (hRg : 0 < Rg)
    (hRd₁ : 0 < Rd₁) (h : Rd₁ < Rd₂) :
    lenderShare s Rd₁ Rg < lenderShare s Rd₂ Rg := by
  have hden₁ : 0 < s * Rd₁ + (1 - s) * Rg :=
    add_pos (mul_pos hs0 hRd₁) (mul_pos (sub_pos.mpr hs1) hRg)
  have hden₂ : 0 < s * Rd₂ + (1 - s) * Rg := by
    exact add_pos (mul_pos hs0 (hRd₁.trans h))
      (mul_pos (sub_pos.mpr hs1) hRg)
  unfold lenderShare
  rw [div_lt_div_iff₀ hden₁ hden₂]
  nlinarith [mul_pos (mul_pos hs0 (sub_pos.mpr hs1)) hRg,
    mul_lt_mul_of_pos_left h (mul_pos (mul_pos hs0 (sub_pos.mpr hs1)) hRg)]

/-- Concentration sign against the initial share: the share rises
iff the lender return exceeds the borrower return, falls iff it
is below, and is unchanged at equality — the boundary. -/
theorem lenderShare_vs_initial {s Rd Rg : ℝ}
    (hs0 : 0 < s) (hs1 : s < 1) (hRg : 0 < Rg) (hRd : 0 < Rd) :
    (Rg < Rd → s < lenderShare s Rd Rg)
      ∧ (Rd < Rg → lenderShare s Rd Rg < s)
      ∧ (Rd = Rg → lenderShare s Rd Rg = s) := by
  have hden : 0 < s * Rd + (1 - s) * Rg :=
    add_pos (mul_pos hs0 hRd) (mul_pos (sub_pos.mpr hs1) hRg)
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
  · unfold lenderShare
    rw [lt_div_iff₀ hden]
    nlinarith [mul_pos (mul_pos hs0 (sub_pos.mpr hs1)) (sub_pos.mpr h)]
  · unfold lenderShare
    rw [div_lt_iff₀ hden]
    nlinarith [mul_pos (mul_pos hs0 (sub_pos.mpr hs1)) (sub_pos.mpr h)]
  · unfold lenderShare
    rw [h]
    field_simp
    ring

/-- Concentration flat boundaries: at initial share `0` or `1`
the return gap moves nothing. -/
theorem lenderShare_boundaries {Rd Rg : ℝ} (hRd : 0 < Rd) :
    lenderShare 0 Rd Rg = 0 ∧ lenderShare 1 Rd Rg = 1 := by
  constructor
  · unfold lenderShare; simp
  · unfold lenderShare; simp [hRd.ne']

/-- Level region accompanying the concentration sign: a share
floor bounds every share and the Herfindahl index (Stage 1262,
cited). -/
theorem floor_cap_region {I : Type*} [Fintype I] [Nonempty I]
    {x : I → ℝ} {f : ℝ}
    (hx0 : ∀ i, 0 ≤ x i) (hx : ∑ i, x i = 1) (hf : ∀ i, f ≤ x i) :
    (∀ i, x i ≤ 1 - ((Fintype.card I : ℝ) - 1) * f)
      ∧ CaptureConcentration.herf x
        ≤ 1 - ((Fintype.card I : ℝ) - 1) * f := by
  classical
  exact ⟨(ConcentrationBounds.floor_bounds_top hx0 hx hf).1,
    (ConcentrationBounds.floor_bounds_top hx0 hx hf).2.1⟩

/-- Revaluation sign region: on the binding region, investment
is strictly increasing in land value. -/
theorem revaluation_sign_region {desired chi land₁ land₂ : ℝ}
    (hchi : 0 < chi) (h : land₁ < land₂)
    (hbind : chi * land₂ ≤ desired) :
    revaluationInvestment desired chi land₁
      < revaluationInvestment desired chi land₂ := by
  unfold revaluationInvestment
  exact cappedInvestment_strictMono_binding
    (mul_lt_mul_of_pos_left h hchi) hbind

/-- Revaluation flat region: on the non-binding region the
response to revaluation is exactly zero. -/
theorem revaluation_flat_region {desired chi land₁ land₂ : ℝ}
    (hchi : 0 ≤ chi) (h : land₁ ≤ land₂)
    (hflat : desired ≤ chi * land₁) :
    revaluationInvestment desired chi land₁ = desired
      ∧ revaluationInvestment desired chi land₂ = desired :=
  ⟨cappedInvestment_flat hflat,
   cappedInvestment_flat (hflat.trans (mul_le_mul_of_nonneg_left h hchi))⟩

/-- Revaluation boundary: at `chi * land = desired` investment
equals desired investment; the kink between the two regions. -/
theorem revaluation_boundary {desired chi land : ℝ}
    (h : chi * land = desired) :
    revaluationInvestment desired chi land = desired := by
  unfold revaluationInvestment cappedInvestment
  rw [h, min_self]

/-- Elasticity sign region: negative below `gamma = 1`, positive
above it. Stage 1169's demand formula needs `gamma > 0`; the sign
prediction needs in addition `gamma < 1`, which is the region
where `demand_strictAntiOn_price` applies. -/
theorem elasticity_sign_region {gamma : ℝ} :
    (gamma < 1 → elasticity gamma < 0)
      ∧ (1 < gamma → 0 < elasticity gamma) := by
  constructor
  · intro h
    unfold elasticity
    have : 0 < 1 / (1 - gamma) := one_div_pos.mpr (sub_pos.mpr h)
    linarith
  · intro h
    unfold elasticity
    have : 1 / (1 - gamma) < 0 := by
      apply div_neg_of_pos_of_neg one_pos
      linarith
    linarith

/-- Elasticity boundary: at `gamma = 1` the elasticity formula
is degenerate (division by zero), so no sign is predicted on the
boundary itself. -/
theorem elasticity_boundary : elasticity 1 = 0 := by
  unfold elasticity
  norm_num

/-- Share interpretation region: the expenditure share equals
`theta` as a formula (Stage 1172, cited), and lies in `(0, 1)`
exactly on the region `theta ∈ (0, 1)`; at `theta = 2` the same
formula returns `2`, which no share can be. -/
theorem share_region {theta p e : ℝ} (hp : 0 < p) (he : 0 < e) :
    p * HouseholdComputeDemand.computeDemand theta p e / e = theta
      ∧ (0 < theta → theta < 1 →
        p * HouseholdComputeDemand.computeDemand theta p e / e ∈ Ioo 0 1)
      ∧ p * HouseholdComputeDemand.computeDemand 2 p e / e = 2 := by
  have h :=
    (HouseholdComputeDemand.theta_endogenous_share (θ := theta)
      hp he).1
  refine ⟨h, fun h0 h1 => ⟨by rw [h]; exact h0, by rw [h]; exact h1⟩, ?_⟩
  exact (HouseholdComputeDemand.theta_endogenous_share (θ := 2) hp he).1

/-- Interval propagation, binding box: pledgeability and land
value known only in intervals (Stage 1092 form); if the whole
capacity box lies at or below desired investment, capacity is
binding throughout the box and the revaluation sign holds at
every point of it. -/
theorem capacity_box_binding {desired chi land chil chih landl landh : ℝ}
    (hchil : 0 ≤ chil) (hlandl : 0 ≤ landl)
    (hchi : chi ∈ Icc chil chih) (hland : land ∈ Icc landl landh)
    (hbox : chih * landh ≤ desired) :
    chi * land ∈ Icc (chil * landl) (chih * landh)
      ∧ revaluationInvestment desired chi land = chi * land :=
  ⟨IntervalParameters.mul_mem_nonneg hchil hlandl hchi hland,
   cappedInvestment_binding
     ((IntervalParameters.mul_mem_nonneg hchil hlandl hchi hland).2.trans hbox)⟩

/-- Interval propagation, flat box: if the whole capacity box
lies at or above desired investment, the zero revaluation
response holds throughout the box. -/
theorem capacity_box_flat {desired chi land chil chih landl landh : ℝ}
    (hchil : 0 ≤ chil) (hlandl : 0 ≤ landl)
    (hchi : chi ∈ Icc chil chih) (hland : land ∈ Icc landl landh)
    (hbox : desired ≤ chil * landl) :
    revaluationInvestment desired chi land = desired :=
  cappedInvestment_flat
    (hbox.trans
      (IntervalParameters.mul_mem_nonneg hchil hlandl hchi hland).1)

/-- NEGATIVE, headline: sign region is not a point prediction.
Outside the elasticity region the sign reverses by Stage 1169's
own scaling formula: at `gamma = 2`, doubling the price doubles
derived demand instead of reducing it. The prediction "demand
falls in price" is therefore a statement about the region
`0 < gamma < 1`, and an observation outside that region neither
confirms nor refutes it. -/
theorem sign_region_not_point {A α K L p : ℝ}
    (hA : 0 < A) (hK : 0 < K) (hL : 0 < L) (hp : 0 < p) :
    FirmOptimalComputeDemand.Cstar A α 2 K L (2 * p)
      = 2 * FirmOptimalComputeDemand.Cstar A α 2 K L p
      ∧ FirmOptimalComputeDemand.Cstar A α 2 K L p
        < FirmOptimalComputeDemand.Cstar A α 2 K L (2 * p) := by
  have hscale := FirmOptimalComputeDemand.demand_scaling
    A α 2 K L p 2 hA hK hL (by norm_num) hp (by norm_num)
  have hpos := FirmOptimalComputeDemand.cstar_pos
    A α 2 K L p hA hK hL (by norm_num) hp
  have hexp : (2 : ℝ) ^ (-(1 / (1 - 2 : ℝ))) = 2 := by
    have h1 : (-(1 / (1 - 2 : ℝ))) = 1 := by norm_num
    rw [h1, Real.rpow_one]
  rw [hexp] at hscale
  exact ⟨hscale, by rw [hscale]; linarith⟩

/-- NEGATIVE companion: a parameter box straddling the collateral
boundary determines no sign. The box `land ∈ [2, 8]` at
`desired = 2`, `chi = 1 / 2` contains a binding point
(`land = 2`, investment `1`, revaluation-responsive) and a flat
point (`land = 8`, investment `2 = desired`, zero response), so
interval uncertainty crossing the boundary is not a prediction. -/
theorem box_straddling_boundary :
    (2 : ℝ) ∈ Icc 2 8 ∧ (8 : ℝ) ∈ Icc 2 8
      ∧ revaluationInvestment 2 (1 / 2) 2 = 1
      ∧ revaluationInvestment 2 (1 / 2) 4 = 2
      ∧ revaluationInvestment 2 (1 / 2) 8 = 2 := by
  refine ⟨⟨le_rfl, by norm_num⟩, ⟨by norm_num, le_rfl⟩, ?_, ?_, ?_⟩ <;>
    unfold revaluationInvestment cappedInvestment <;> norm_num [min_def]

/-- Non-vacuity witness: every region at explicit numbers,
inside, on the boundary, and outside. Collateral at
`desired = 2`, `land = 4`: boundary ratio `2`, investment `2`
inside the flat region at `rho = 1`, `2` on the boundary,
`1` in the binding region at `rho = 4`. Concentration at
`s = 1 / 2`, `Rg = 1`: share `1 / 3` at negative gap
(`Rd = 1 / 2`), `1 / 2` at zero gap, `2 / 3` and `3 / 4` at
positive gaps. Revaluation at `desired = 2`, `chi = 1 / 2`:
investment `1` binding at `land = 2`, `2` on the boundary at
`land = 4`, `2` flat at `land = 8`. Elasticity `-2` at
`gamma = 1 / 2`, degenerate at `gamma = 1`, `1` at `gamma = 2`. -/
theorem parameter_bounds_witness :
    collateralInvestment 2 4 1 = 2
      ∧ collateralInvestment 2 4 2 = 2
      ∧ collateralInvestment 2 4 4 = 1
      ∧ lenderShare (1 / 2) (1 / 2) 1 = 1 / 3
      ∧ lenderShare (1 / 2) 1 1 = 1 / 2
      ∧ lenderShare (1 / 2) 2 1 = 2 / 3
      ∧ lenderShare (1 / 2) 3 1 = 3 / 4
      ∧ revaluationInvestment 2 (1 / 2) 2 = 1
      ∧ revaluationInvestment 2 (1 / 2) 4 = 2
      ∧ revaluationInvestment 2 (1 / 2) 8 = 2
      ∧ elasticity (1 / 2) = -2
      ∧ elasticity 1 = 0
      ∧ elasticity 2 = 1 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [collateralInvestment, revaluationInvestment,
      cappedInvestment, lenderShare, elasticity, min_def]

end ParameterBounds

#print axioms ParameterBounds.cappedInvestment
#print axioms ParameterBounds.collateralInvestment
#print axioms ParameterBounds.revaluationInvestment
#print axioms ParameterBounds.lenderShare
#print axioms ParameterBounds.elasticity
#print axioms ParameterBounds.cappedInvestment_binding
#print axioms ParameterBounds.cappedInvestment_flat
#print axioms ParameterBounds.cappedInvestment_strictMono_binding
#print axioms ParameterBounds.collateral_sign_region
#print axioms ParameterBounds.collateral_flat_region
#print axioms ParameterBounds.collateral_boundary
#print axioms ParameterBounds.lenderShare_strictMono_return
#print axioms ParameterBounds.lenderShare_vs_initial
#print axioms ParameterBounds.lenderShare_boundaries
#print axioms ParameterBounds.floor_cap_region
#print axioms ParameterBounds.revaluation_sign_region
#print axioms ParameterBounds.revaluation_flat_region
#print axioms ParameterBounds.revaluation_boundary
#print axioms ParameterBounds.elasticity_sign_region
#print axioms ParameterBounds.elasticity_boundary
#print axioms ParameterBounds.share_region
#print axioms ParameterBounds.capacity_box_binding
#print axioms ParameterBounds.capacity_box_flat
#print axioms ParameterBounds.sign_region_not_point
#print axioms ParameterBounds.box_straddling_boundary
#print axioms ParameterBounds.parameter_bounds_witness
