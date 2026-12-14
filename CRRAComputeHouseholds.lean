/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import CRRAPrecaution
import RetentionLoopCRRA
import HouseholdComputeDemand
import CobbDouglasDemand

/-!
# CRRA compute households (Stage 1178)

Stage 1172 derived household compute demand under log utility: the
expenditure share is the constant `θ` at every price. Log is the knife
edge. This stage replaces it with CRRA curvature `σ > 0`, `σ ≠ 1`, over
the goods-plus-compute bundle,

`U(g, c) = ((1 - θ) * g ^ (1 - σ) + θ * c ^ (1 - σ)) / (1 - σ)`,

so the elasticity of substitution is `1 / σ` and both the compute
expenditure share and the saving share respond to prices and returns
with signs determined by `σ` against one.

**Supplied:** curvature `σ`, preference weight `θ`, discount factor `β`,
compute price `p`, expenditure `e`, gross return `R`. **Derived:** the
intratemporal optimum and its expenditure share, the Euler growth
factor, and the sign of the saving and share responses.

* `crra_demand` (headline): the unique-form optimum spends the share
  `share σ θ p = θ ^ (1/σ) * p ^ (1 - 1/σ) /
    ((1 - θ) ^ (1/σ) + θ ^ (1/σ) * p ^ (1 - 1/σ))`
  of expenditure on compute, exhausts the budget, and is optimal among
  strictly positive bundles. Optimality is the tangent-line bound for
  the concave CRRA function (Stage 768 `CRRAValueIteration.tangent`),
  the CRRA analogue of Stage 252's log comparison
  (`CobbDouglasDemand.term_le`), which does not apply at `σ ≠ 1`.
* `log_recovers`: at `σ = 1` the share is `θ`, the demands are Stage
  1172's `goodsDemand`/`computeDemand`, and Stage 1172
  `demand_derived` applies. Constant share is exactly the log case.
* `euler_crra`: an interior Euler condition
  `x ^ (-σ) = β * R * y ^ (-σ)` holds iff consumption grows by the
  factor `(β * R) ^ (1/σ)`: `y = (β * R) ^ (1/σ) * x`. The elasticity
  of intertemporal substitution is `1 / σ`, replacing log's unit
  elasticity (growth factor `β * R`).
* `saving_elasticity_sign`: the deterministic CRRA saving share
  `savingShare σ β R = (β * R ^ (1 - σ)) ^ (1/σ)` (the Stage 1111
  form `sstar = κ ^ (1/γ)` at a sure return, `CRRAPrecaution.sstar_eq`)
  rises strictly in `R` when `σ < 1`, falls strictly when `σ > 1`,
  and is constant in `R` at `σ = 1`. Substitution dominates below one,
  income above one.
* `compute_share_price_response`: the compute expenditure share falls
  strictly in the price when `σ < 1` (elasticity of substitution
  `1 / σ > 1`), rises strictly when `σ > 1` (complements in
  expenditure), and is price-invariant at `σ = 1`. Note the sign is
  the reverse of a first guess: with low substitutability a price rise
  raises the share spent on compute, it does not lower it.
* `precautionary_bridge`: the stochastic boundary is Stage 1111's, not
  claimed here: under its hypotheses, return risk raises the saving
  rate when `σ > 1` (`CRRAPrecaution.precautionary`) and lowers it
  when `σ < 1` (`CRRAPrecaution.risk_lowers_saving`), and the CRRA
  value function is concave and continuous
  (`RetentionLoopCRRA.value_concave_continuous`, Stage 1115). Wave 5
  builds the stochastic economy on that sign.
* `log_not_generic` (NEGATIVE): for `σ ≠ 1` there are prices at which
  the optimal share differs from `θ`, so constant-share accounting in
  the Stage 1146/1172 form misstates the quantity demanded by the
  factor `share σ θ p / θ` at those prices. Share-based accounting is
  a log-utility theorem, not a household theorem.

**Built on.** Stage 1111 (`CRRAPrecaution.sstar_eq`,
`sstar_strictMono`, `precautionary`, `risk_lowers_saving`,
`saving_continuous_R`), Stage 1115
(`RetentionLoopCRRA.value_concave_continuous`), Stage 1172
(`HouseholdComputeDemand.demand_derived`, `demand_elasticity`,
`spending_not_quantity`), Stage 252 (`CobbDouglasDemand.term_le`,
`term_lt`, the log intratemporal core this stage generalises), Stage
768 (`CRRAValueIteration.tangent`).

**Status: PARTIAL.** Intratemporal demand, the Euler factor and the
response signs are derived for supplied prices, expenditure and
returns. Saving dynamics along a transition are Stage 1177, labour
Stage 1179, stochastic risk Wave 5. No equilibrium is claimed here.

**Not claimed.** Uniqueness of the intratemporal optimum (optimality
is proved; strictness of the tangent bound is not), any equilibrium,
any number about a real economy.
-/

noncomputable section

namespace CRRAComputeHouseholds

/-- CRRA utility over goods `g` and compute `c`, curvature `σ ≠ 1`,
preference weight `θ`. -/
def utility (σ θ g c : ℝ) : ℝ :=
  ((1 - θ) * g ^ (1 - σ) + θ * c ^ (1 - σ)) / (1 - σ)

/-- Denominator of the CRRA expenditure share: the price index term
`(1 - θ) ^ (1/σ) + θ ^ (1/σ) * p ^ (1 - 1/σ)`. -/
def denom (σ θ p : ℝ) : ℝ :=
  (1 - θ) ^ (1 / σ) + θ ^ (1 / σ) * p ^ (1 - 1 / σ)

/-- Derived compute expenditure share at curvature `σ`, weight `θ`,
price `p`. At `σ = 1` this is the constant `θ` of Stage 1172. -/
def share (σ θ p : ℝ) : ℝ :=
  θ ^ (1 / σ) * p ^ (1 - 1 / σ) / denom σ θ p

/-- Derived goods demand at expenditure `e`. -/
def goodsDemand (σ θ p e : ℝ) : ℝ := (1 - share σ θ p) * e

/-- Derived compute demand at price `p` and expenditure `e`. -/
def computeDemand (σ θ p e : ℝ) : ℝ := share σ θ p * e / p

/-- Deterministic CRRA saving share at discount factor `β` and sure
gross return `R`: the Stage 1111 form `κ ^ (1/σ)` with
`κ = β * R ^ (1 - σ)`. -/
def savingShare (σ β R : ℝ) : ℝ := (β * R ^ (1 - σ)) ^ (1 / σ)

/-- **CRRA household compute demand is derived.** For `σ > 0`, `σ ≠ 1`
and an interior preference weight, the candidate bundle exhausts the
budget, spends the share `share σ θ p` of expenditure on compute, and
is optimal among strictly positive bundles on the same budget. -/
theorem crra_demand {σ θ p e : ℝ} (hσ : 0 < σ) (hσ1 : σ ≠ 1)
    (hθ0 : 0 < θ) (hθ1 : θ < 1) (hp : 0 < p) (he : 0 < e) :
    goodsDemand σ θ p e + p * computeDemand σ θ p e = e ∧
      0 < goodsDemand σ θ p e ∧ 0 < computeDemand σ θ p e ∧
      p * computeDemand σ θ p e = share σ θ p * e ∧
      ∀ g' c', 0 < g' → 0 < c' → g' + p * c' = e →
        utility σ θ g' c' ≤
          utility σ θ (goodsDemand σ θ p e) (computeDemand σ θ p e) := by
  have h1θ : 0 < 1 - θ := by linarith
  set a : ℝ := (1 - θ) ^ (1 / σ) with ha_def
  set b : ℝ := θ ^ (1 / σ) * p ^ (1 - 1 / σ) with hb_def
  have ha : 0 < a := Real.rpow_pos_of_pos h1θ _
  have hb : 0 < b :=
    mul_pos (Real.rpow_pos_of_pos hθ0 _) (Real.rpow_pos_of_pos hp _)
  have hD : 0 < denom σ θ p := by unfold denom; rw [← ha_def, ← hb_def]; linarith
  have hshare : share σ θ p = b / denom σ θ p := rfl
  have hgoods : goodsDemand σ θ p e = a * e / denom σ θ p := by
    unfold goodsDemand
    rw [hshare]
    have hD' := hD.ne'
    unfold denom at *
    rw [← ha_def, ← hb_def] at *
    field_simp
    ring
  have hcompute : computeDemand σ θ p e
      = e * θ ^ (1 / σ) * p ^ (-1 / σ) / denom σ θ p := by
    unfold computeDemand
    rw [hshare, hb_def]
    have hp' := hp.ne'
    have hD' := hD.ne'
    have hpp : p ^ (1 - 1 / σ) / p = p ^ (-1 / σ) := by
      rw [show (1 : ℝ) - 1 / σ = 1 + (-1 / σ) by ring,
        Real.rpow_add hp, Real.rpow_one]
      field_simp
    calc θ ^ (1 / σ) * p ^ (1 - 1 / σ) / denom σ θ p * e / p
        = e * θ ^ (1 / σ) * (p ^ (1 - 1 / σ) / p) / denom σ θ p := by
          field_simp
      _ = e * θ ^ (1 / σ) * p ^ (-1 / σ) / denom σ θ p := by rw [hpp]
  have hg_pos : 0 < goodsDemand σ θ p e := by
    rw [hgoods]; positivity
  have hc_pos : 0 < computeDemand σ θ p e := by
    rw [hcompute]
    apply div_pos _ hD
    positivity
  have hspend : p * computeDemand σ θ p e = share σ θ p * e := by
    unfold computeDemand
    field_simp
  have hbudget : goodsDemand σ θ p e + p * computeDemand σ θ p e = e := by
    rw [hspend]
    unfold goodsDemand
    ring
  -- First-order conditions: marginal utilities are proportional to prices.
  have haσ : a ^ σ = 1 - θ := by
    rw [ha_def, ← Real.rpow_mul h1θ.le, one_div_mul_cancel hσ.ne',
      Real.rpow_one]
  have hθσ : (θ ^ (1 / σ)) ^ σ = θ := by
    rw [← Real.rpow_mul hθ0.le, one_div_mul_cancel hσ.ne', Real.rpow_one]
  have hpσ : (p ^ (-1 / σ)) ^ σ = p⁻¹ := by
    rw [← Real.rpow_mul hp.le]
    have : (-1 / σ) * σ = -1 := by field_simp
    rw [this, Real.rpow_neg_one]
  have hg_pow : (goodsDemand σ θ p e) ^ σ
      = (1 - θ) * e ^ σ / (denom σ θ p) ^ σ := by
    rw [hgoods, Real.div_rpow (mul_pos ha he).le hD.le,
      Real.mul_rpow ha.le he.le, haσ]
  have hc_pow : (computeDemand σ θ p e) ^ σ
      = θ * e ^ σ / (p * (denom σ θ p) ^ σ) := by
    rw [hcompute, Real.div_rpow (by positivity) hD.le,
      Real.mul_rpow (mul_pos he (Real.rpow_pos_of_pos hθ0 _)).le
        (Real.rpow_nonneg hp.le _),
      Real.mul_rpow he.le (Real.rpow_nonneg hθ0.le _), hθσ, hpσ]
    field_simp
  have hlam : 0 < (denom σ θ p) ^ σ / e ^ σ :=
    div_pos (Real.rpow_pos_of_pos hD _) (Real.rpow_pos_of_pos he _)
  have hfoc_g : (1 - θ) * (goodsDemand σ θ p e) ^ (-σ)
      = (denom σ θ p) ^ σ / e ^ σ := by
    rw [Real.rpow_neg hg_pos.le, hg_pow]
    have h1 : (1 - θ) ≠ 0 := h1θ.ne'
    have h2 : e ^ σ ≠ 0 := (Real.rpow_pos_of_pos he _).ne'
    have h3 : (denom σ θ p) ^ σ ≠ 0 := (Real.rpow_pos_of_pos hD _).ne'
    field_simp
  have hfoc_c : θ * (computeDemand σ θ p e) ^ (-σ)
      = p * ((denom σ θ p) ^ σ / e ^ σ) := by
    rw [Real.rpow_neg hc_pos.le, hc_pow]
    have h1 : θ ≠ 0 := hθ0.ne'
    have h2 : e ^ σ ≠ 0 := (Real.rpow_pos_of_pos he _).ne'
    have h3 : (denom σ θ p) ^ σ ≠ 0 := (Real.rpow_pos_of_pos hD _).ne'
    have h4 : p ≠ 0 := hp.ne'
    field_simp
  refine ⟨hbudget, hg_pos, hc_pos, hspend, fun g' c' hg' hc' hbud' => ?_⟩
  have he1 : (1 : ℝ) - σ < 1 := by linarith
  have he0 : (1 : ℝ) - σ ≠ 0 := fun h => hσ1 (by linarith)
  have tg := CRRAValueIteration.tangent (e := 1 - σ) (x := g')
    (y := goodsDemand σ θ p e) he1 he0 hg' hg_pos
  have tc := CRRAValueIteration.tangent (e := 1 - σ) (x := c')
    (y := computeDemand σ θ p e) he1 he0 hc' hc_pos
  rw [show (1 : ℝ) - σ - 1 = -σ by ring] at tg tc
  have htg := mul_le_mul_of_nonneg_left tg h1θ.le
  have htc := mul_le_mul_of_nonneg_left tc hθ0.le
  have hlin : (1 - θ) * ((goodsDemand σ θ p e) ^ (-σ) *
        (g' - goodsDemand σ θ p e))
      + θ * ((computeDemand σ θ p e) ^ (-σ) *
        (c' - computeDemand σ θ p e)) = 0 := by
    have e1 : (1 - θ) * ((goodsDemand σ θ p e) ^ (-σ) *
          (g' - goodsDemand σ θ p e))
        = ((denom σ θ p) ^ σ / e ^ σ) * (g' - goodsDemand σ θ p e) := by
      rw [← hfoc_g]; ring
    have e2 : θ * ((computeDemand σ θ p e) ^ (-σ) *
          (c' - computeDemand σ θ p e))
        = ((denom σ θ p) ^ σ / e ^ σ) *
          (p * c' - p * computeDemand σ θ p e) := by
      have hfoc_c' : θ * (computeDemand σ θ p e) ^ (-σ)
          = ((denom σ θ p) ^ σ / e ^ σ) * p := by
        rw [hfoc_c]; ring
      rw [show θ * ((computeDemand σ θ p e) ^ (-σ) *
            (c' - computeDemand σ θ p e))
          = (θ * (computeDemand σ θ p e) ^ (-σ)) *
            (c' - computeDemand σ θ p e) by ring, hfoc_c']
      ring
    rw [e1, e2, ← mul_add]
    have : (g' - goodsDemand σ θ p e)
        + (p * c' - p * computeDemand σ θ p e) = 0 := by linarith
    rw [this, mul_zero]
  have hutil : utility σ θ g' c'
      = (1 - θ) * (g' ^ (1 - σ) / (1 - σ))
        + θ * (c' ^ (1 - σ) / (1 - σ)) := by
    unfold utility; ring
  have hutil_star : utility σ θ (goodsDemand σ θ p e)
        (computeDemand σ θ p e)
      = (1 - θ) * ((goodsDemand σ θ p e) ^ (1 - σ) / (1 - σ))
        + θ * ((computeDemand σ θ p e) ^ (1 - σ) / (1 - σ)) := by
    unfold utility; ring
  rw [hutil, hutil_star]
  linarith

/-- **Log utility is the knife edge.** At `σ = 1` the CRRA share is the
constant `θ`, the demands are Stage 1172's, and Stage 1172
`demand_derived` gives optimality with spending `θ * e`. -/
theorem log_recovers {θ p e : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1)
    (hp : 0 < p) (he : 0 < e) :
    share 1 θ p = θ ∧
      goodsDemand 1 θ p e = HouseholdComputeDemand.goodsDemand θ e ∧
      computeDemand 1 θ p e = HouseholdComputeDemand.computeDemand θ p e ∧
      HouseholdComputeDemand.HouseholdDemand θ p e
        (goodsDemand 1 θ p e) (computeDemand 1 θ p e) ∧
      p * computeDemand 1 θ p e = θ * e := by
  have hshare : share 1 θ p = θ := by
    unfold share denom
    norm_num
  have hg : goodsDemand 1 θ p e = HouseholdComputeDemand.goodsDemand θ e := by
    unfold goodsDemand HouseholdComputeDemand.goodsDemand
    rw [hshare]
  have hc : computeDemand 1 θ p e
      = HouseholdComputeDemand.computeDemand θ p e := by
    unfold computeDemand HouseholdComputeDemand.computeDemand
    rw [hshare]
  have h1172 := HouseholdComputeDemand.demand_derived (θ := θ) (p := p)
    (e := e) hθ0 hθ1 hp he
  refine ⟨hshare, hg, hc, ?_, ?_⟩
  · rw [hg, hc]; exact h1172.1
  · rw [hc]; exact h1172.2.2.1

/-- **CRRA Euler equation.** An interior Euler condition
`x ^ (-σ) = β * R * y ^ (-σ)` holds exactly when consumption grows by
the factor `(β * R) ^ (1/σ)`. -/
theorem euler_crra {σ β R x y : ℝ} (hσ : 0 < σ) (hβ : 0 < β) (hR : 0 < R)
    (hx : 0 < x) (hy : 0 < y) :
    x ^ (-σ) = β * R * y ^ (-σ) ↔ y = (β * R) ^ (1 / σ) * x := by
  have hxσ : 0 < x ^ σ := Real.rpow_pos_of_pos hx _
  have hyσ : 0 < y ^ σ := Real.rpow_pos_of_pos hy _
  have hβR : 0 < β * R := mul_pos hβ hR
  constructor
  · intro h
    rw [Real.rpow_neg hx.le, Real.rpow_neg hy.le] at h
    have h2 : y ^ σ = β * R * x ^ σ := by
      field_simp at h
      linarith [h]
    apply (Real.rpow_left_inj hy.le
      (mul_pos (Real.rpow_pos_of_pos hβR _) hx).le hσ.ne').mp
    rw [Real.mul_rpow (Real.rpow_nonneg hβR.le _) hx.le,
      ← Real.rpow_mul hβR.le, one_div_mul_cancel hσ.ne', Real.rpow_one]
    exact h2
  · intro h
    rw [h, Real.rpow_neg (mul_pos (Real.rpow_pos_of_pos hβR _) hx).le,
      Real.mul_rpow (Real.rpow_nonneg hβR.le _) hx.le,
      ← Real.rpow_mul hβR.le, one_div_mul_cancel hσ.ne', Real.rpow_one,
      Real.rpow_neg hx.le]
    field_simp

/-- **Saving response sign.** The deterministic CRRA saving share rises
strictly in the gross return when `σ < 1`, falls strictly when
`σ > 1`, and does not respond at `σ = 1`. -/
theorem saving_elasticity_sign {σ β R₁ R₂ : ℝ} (hσ : 0 < σ) (hβ : 0 < β)
    (hR₁ : 0 < R₁) (hR₂ : 0 < R₂) (hlt : R₁ < R₂) :
    (σ < 1 → savingShare σ β R₁ < savingShare σ β R₂) ∧
      (1 < σ → savingShare σ β R₂ < savingShare σ β R₁) ∧
      (σ = 1 → savingShare σ β R₁ = savingShare σ β R₂) := by
  have hform : ∀ R : ℝ, 0 < R →
      savingShare σ β R = β ^ (1 / σ) * R ^ ((1 - σ) / σ) := by
    intro R hR
    unfold savingShare
    rw [Real.mul_rpow hβ.le (Real.rpow_nonneg hR.le _),
      ← Real.rpow_mul hR.le,
      show (1 - σ) * (1 / σ) = (1 - σ) / σ by ring]
  have hβ' : 0 < β ^ (1 / σ) := Real.rpow_pos_of_pos hβ _
  refine ⟨fun hσ1 => ?_, fun hσ1 => ?_, fun hσ1 => ?_⟩
  · rw [hform R₁ hR₁, hform R₂ hR₂]
    apply mul_lt_mul_of_pos_left _ hβ'
    exact Real.rpow_lt_rpow hR₁.le hlt (div_pos (by linarith) hσ)
  · rw [hform R₁ hR₁, hform R₂ hR₂]
    apply mul_lt_mul_of_pos_left _ hβ'
    exact Real.rpow_lt_rpow_of_neg hR₁ hlt
      (div_neg_of_neg_of_pos (by linarith) hσ)
  · subst hσ1
    unfold savingShare
    norm_num

/-- **Compute share price response.** The expenditure share falls
strictly in the price when `σ < 1`, rises strictly when `σ > 1`, and
is price-invariant at `σ = 1`. Low substitutability (`σ > 1`) means a
price rise raises the share spent on compute. -/
theorem compute_share_price_response {σ θ p₁ p₂ : ℝ} (hσ : 0 < σ)
    (hθ0 : 0 < θ) (hθ1 : θ < 1) (hp₁ : 0 < p₁) (hp₂ : 0 < p₂)
    (hlt : p₁ < p₂) :
    (σ < 1 → share σ θ p₂ < share σ θ p₁) ∧
      (1 < σ → share σ θ p₁ < share σ θ p₂) ∧
      (σ = 1 → share σ θ p₁ = share σ θ p₂) := by
  have h1θ : 0 < 1 - θ := by linarith
  set a : ℝ := (1 - θ) ^ (1 / σ) with ha_def
  have ha : 0 < a := Real.rpow_pos_of_pos h1θ _
  have hθ' : 0 < θ ^ (1 / σ) := Real.rpow_pos_of_pos hθ0 _
  have hshare : ∀ p : ℝ, share σ θ p
      = (θ ^ (1 / σ) * p ^ (1 - 1 / σ))
        / (a + θ ^ (1 / σ) * p ^ (1 - 1 / σ)) := fun p => rfl
  have hmono : ∀ b₁ b₂ : ℝ, 0 < b₁ → b₁ < b₂ →
      b₁ / (a + b₁) < b₂ / (a + b₂) := by
    intro b₁ b₂ hb₁ hb
    rw [div_lt_div_iff₀ (by linarith [hb₁, hb]) (by linarith [hb₁, hb])]
    have h := mul_lt_mul_of_pos_left hb ha
    nlinarith [h]
  have hb : ∀ p : ℝ, 0 < p → 0 < θ ^ (1 / σ) * p ^ (1 - 1 / σ) :=
    fun p hp => mul_pos hθ' (Real.rpow_pos_of_pos hp _)
  refine ⟨fun hσ1 => ?_, fun hσ1 => ?_, fun hσ1 => ?_⟩
  · rw [hshare p₁, hshare p₂]
    apply hmono _ _ (hb p₂ hp₂)
    apply mul_lt_mul_of_pos_left _ hθ'
    apply Real.rpow_lt_rpow_of_neg hp₁ hlt
    have h1 : (1 : ℝ) < 1 / σ := by
      rw [lt_div_iff₀ hσ]; linarith
    linarith
  · rw [hshare p₁, hshare p₂]
    apply hmono _ _ (hb p₁ hp₁)
    apply mul_lt_mul_of_pos_left _ hθ'
    apply Real.rpow_lt_rpow hp₁.le hlt
    have h1 : (1 : ℝ) / σ < 1 := by
      rw [div_lt_one hσ]; linarith
    linarith
  · subst hσ1
    have e1 : share 1 θ p₁ = θ := by
      unfold share denom; norm_num
    have e2 : share 1 θ p₂ = θ := by
      unfold share denom; norm_num
    rw [e1, e2]

/-- **Precautionary boundary (Stage 1111/1115, cited).** Under Stage
1111's hypotheses, return risk raises the saving rate when `σ > 1` and
lowers it when `σ < 1`; the CRRA value function is concave and
continuous. The stochastic economy built on this sign is Wave 5. -/
theorem precautionary_bridge {J : Type*} [Fintype J] {σ β R : ℝ}
    {p ρ : J → ℝ}
    (H : CRRAValueIteration.Hyp σ β R p ρ)
    (Hs : CRRAValueIteration.Hyp σ β R p (CRRAPrecaution.sure p ρ)) :
    (1 < σ → CRRAVerification.sstar σ β R p (CRRAPrecaution.sure p ρ)
        ≤ CRRAVerification.sstar σ β R p ρ) ∧
      (σ < 1 → CRRAVerification.sstar σ β R p ρ
        ≤ CRRAVerification.sstar σ β R p (CRRAPrecaution.sure p ρ)) ∧
      (let v := CRRAValueIteration.hom σ
          (CRRAValueIteration.Astar σ (CRRAValueIteration.kap σ β R p ρ));
        ConcaveOn ℝ (Set.Ioi 0) v ∧ ContinuousOn v (Set.Ioi 0)) := by
  refine ⟨fun hσ => CRRAPrecaution.precautionary (γ := σ) (β := β)
      (R := R) (p := p) (ρ := ρ) H Hs hσ,
    fun hσ => CRRAPrecaution.risk_lowers_saving (γ := σ) (β := β)
      (R := R) (p := p) (ρ := ρ) H Hs hσ, ?_⟩
  have hv := RetentionLoopCRRA.value_concave_continuous (J := J) (γ := σ)
    (β := β) (R := R) (p := p) (ρ := ρ) H
  exact ⟨hv.1, hv.2.1⟩

/-- **Log is not generic (NEGATIVE).** For `σ ≠ 1` there is a price at
which the optimal compute share differs from `θ`, so constant-share
accounting misstates the quantity demanded there: the derived demand
differs from the Stage 1172 quantity `θ * e / p`. -/
theorem log_not_generic {σ θ e : ℝ} (hσ : 0 < σ) (hσ1 : σ ≠ 1)
    (hθ0 : 0 < θ) (hθ1 : θ < 1) (he : 0 < e) :
    ∃ p : ℝ, 0 < p ∧ share σ θ p ≠ θ ∧
      computeDemand σ θ p e ≠ θ * e / p := by
  have hresp := compute_share_price_response (σ := σ) (θ := θ)
    (p₁ := 1) (p₂ := 2) hσ hθ0 hθ1 one_pos (by norm_num) (by norm_num)
  have hne : share σ θ 1 ≠ share σ θ 2 := by
    rcases lt_or_gt_of_ne hσ1 with h | h
    · exact ne_of_gt (hresp.1 h)
    · exact ne_of_lt (hresp.2.1 h)
  have hdem_ne : ∀ p : ℝ, 0 < p → share σ θ p ≠ θ →
      computeDemand σ θ p e ≠ θ * e / p := by
    intro p hp hshare hdem
    apply hshare
    unfold computeDemand at hdem
    have h : share σ θ p * e = θ * e := by
      have h2 := congrArg (fun z => z * p) hdem
      rwa [div_mul_cancel₀ _ hp.ne', div_mul_cancel₀ _ hp.ne'] at h2
    exact mul_right_cancel₀ he.ne' h
  by_cases h1 : share σ θ 1 = θ
  · have h2 : share σ θ 2 ≠ θ := fun h2 => hne (by rw [h1, h2])
    exact ⟨2, by norm_num, h2, hdem_ne 2 (by norm_num) h2⟩
  · exact ⟨1, one_pos, h1, hdem_ne 1 one_pos h1⟩

end CRRAComputeHouseholds

end

#print axioms CRRAComputeHouseholds.crra_demand
#print axioms CRRAComputeHouseholds.log_recovers
#print axioms CRRAComputeHouseholds.euler_crra
#print axioms CRRAComputeHouseholds.saving_elasticity_sign
#print axioms CRRAComputeHouseholds.compute_share_price_response
#print axioms CRRAComputeHouseholds.precautionary_bridge
#print axioms CRRAComputeHouseholds.log_not_generic
