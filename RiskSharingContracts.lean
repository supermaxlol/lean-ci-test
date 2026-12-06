import DynamicIntegratedEconomy

/-!
# Stage 853: Default-free nonlinear risk-sharing contracts and reserve-backed floors

Stage 847 (`DynamicIntegratedEconomy`) proved that at endogenous Stage 846 equilibrium revenues
`X d = vd p d (y j) ≥ 0`, pure linear equity `(β X, (1 − β) X)` and fixed-claim debt
`(min(F₀, X), max(X − F₀, 0))` induce opposite risk preferences when expected investor payouts match:
risk-averse operators weakly prefer linear ownership while risk-averse investors weakly prefer debt.

Here we resolve the resulting contract-design problem directly on endogenous Stage 846 equilibrium
revenues, without introducing defaultable fixed claims:

1. **Unbacked default-free ceiling (`no_unbacked_safe_payoff_above_min`):**
   A revenue-sharing contract `φ` is **default-free** (`IsDefaultFree s X φ`) if `0 ≤ φ d ≤ X d` on
   every operating state `d ∈ s` (investor gets `φ d`, operator keeps `X d − φ d ≥ 0`). No unbacked
   default-free contract can guarantee a constant payoff `F` exceeding `X d₀` in any state `d₀ ∈ s`.
2. **Borch–Wilson optimality condition (`borch_wilson_default_free_foc`):**
   Every default-free contract maximising a weighted sum of differentiable investor and operator
   expected utilities satisfies `mI (wI + φ d) = λw * mO (wO + X d − φ d)` at every interior state
   `0 < φ d < X d`.
3. **Strict Pareto dominance of default-free nonlinear sharing over linear equity
   (`nonlinear_dominates_linear_on_finset`, `hetero_crra_nonlinear_dominates_linear`,
   `integrated_nonlinear_dominates_linear`):**
   Whenever operating-date revenues take two distinct positive values `X d₁, X d₂ > 0` with positive
   weights `π d₁, π d₂ > 0` and the investor's and operator's marginal-rate ratios differ at linear
   equity `β X` (for example, any two distinct CRRA curvatures `γI ≠ γO`), there exists a
   **default-free nonlinear state-contingent ownership contract** `φ` (`0 ≤ φ d ≤ X d`) that
   **strictly improves BOTH the investor AND the operator** over linear equity `(β X, (1 − β) X)`,
   with zero default in every state.
4. **Funded physical-reserve floor and its sharp capacity boundary
   (`reserve_backed_floor_zero_default`, `reserve_floor_capacity_boundary`,
   `integrated_risk_sharing_package`):**
   Adding a funded physical reserve with equilibrium value `B d ≥ 0` raises the default-free payoff
   floor to `inf_d (X d + B d)` (strictly above `min_d X d` whenever `B d > 0` in the worst state),
   while any promised floor `F > X d₀ + B d₀` suffers a strict shortfall `F − (X d₀ + B d₀) > 0`.

Not claimed: that nonlinear ownership removes aggregate physical revenue risk (it reallocates risk
optimally within `[0, X d]`); or that a reserve-backed floor eliminates shortfall beyond funded
reserve capacity `X d + B d`.
-/

noncomputable section
open scoped BigOperators
open Filter Topology GEOverlap MaximumTheorem ArrowDebreu SequentialEconomy ProductiveOwnershipGE
  IntegratedOwnershipEconomy DynamicIntegratedEconomy

namespace RiskSharingContracts

section CoreContracts

variable {D : Type*}

/-- A revenue-sharing contract `φ` on operating states `s` is **default-free** if every state's
investor payout lies in `[0, X d]` (limited liability and zero contractual shortfall). -/
def IsDefaultFree (s : Finset D) (X φ : D → ℝ) : Prop :=
  ∀ d ∈ s, 0 ≤ φ d ∧ φ d ≤ X d

/-- Weighted expected utility over operating states `s`. -/
def EU (s : Finset D) (π : D → ℝ) (u : ℝ → ℝ) (c : D → ℝ) : ℝ :=
  ∑ d ∈ s, π d * u (c d)

/-- **Unbacked default-free ceiling:** no unbacked default-free contract can guarantee an investor
payoff `F` exceeding realised revenue `X d₀` in any state `d₀ ∈ s`. -/
theorem no_unbacked_safe_payoff_above_min (s : Finset D) (X : D → ℝ) (F : ℝ)
    (d₀ : D) (hd₀ : d₀ ∈ s) (hlt : X d₀ < F) :
    (∀ φ : D → ℝ, IsDefaultFree s X φ → ¬ (∀ d ∈ s, F ≤ φ d)) ∧
    min F (X d₀) < F := by
  refine ⟨fun φ hφ hge => ?_, min_lt_iff.2 (Or.inr hlt)⟩
  have h1 := (hφ d₀ hd₀).2
  have h2 := hge d₀ hd₀
  linarith

/-- **Borch–Wilson FOC for default-free contracts:** at any interior state `0 < φ d < X d` of a
Pareto-optimal default-free contract maximising `EU_I + lw * EU_O`, the marginal utility ratio
equals `lw`. -/
theorem borch_wilson_default_free_foc [DecidableEq D] (s : Finset D) (π X φ : D → ℝ)
    (uI mI uO mO : ℝ → ℝ) (wI wO lw : ℝ)
    (hopt : ∀ φ' : D → ℝ, IsDefaultFree s X φ' →
      EU s π uI (fun r => wI + φ' r) + lw * EU s π uO (fun r => wO + X r - φ' r)
        ≤ EU s π uI (fun r => wI + φ r) + lw * EU s π uO (fun r => wO + X r - φ r))
    (hφ : IsDefaultFree s X φ)
    {d : D} (hd : d ∈ s) (hπd : 0 < π d) (hlo : 0 < φ d) (hhi : φ d < X d)
    (huI : HasDerivAt uI (mI (wI + φ d)) (wI + φ d))
    (huO : HasDerivAt uO (mO (wO + X d - φ d)) (wO + X d - φ d)) :
    mI (wI + φ d) = lw * mO (wO + X d - φ d) := by
  let f : ℝ → ℝ := fun ε =>
    EU s π uI (fun r => wI + Function.update φ d (φ d + ε) r)
      + lw * EU s π uO (fun r => wO + X r - Function.update φ d (φ d + ε) r)
  have hdiff_eq : ∀ ε : ℝ, f ε - f 0
      = π d * (uI (wI + φ d + ε) - uI (wI + φ d))
        + lw * (π d * (uO (wO + X d - φ d - ε) - uO (wO + X d - φ d))) := by
    intro ε
    have hupd0 : Function.update φ d (φ d + 0) = φ := by
      ext r; by_cases hr : r = d
      · subst hr; simp
      · simp [Function.update_of_ne hr]
    have hI : EU s π uI (fun r => wI + Function.update φ d (φ d + ε) r)
          - EU s π uI (fun r => wI + φ r)
        = π d * (uI (wI + φ d + ε) - uI (wI + φ d)) := by
      unfold EU; rw [← Finset.sum_sub_distrib]
      have ht : ∀ r ∈ s, π r * uI (wI + Function.update φ d (φ d + ε) r) - π r * uI (wI + φ r)
          = if r = d then π d * (uI (wI + φ d + ε) - uI (wI + φ d)) else 0 := by
        intro r _
        by_cases hr : r = d
        · subst hr; simp only [ite_true, Function.update_self]; ring
        · simp only [hr, ite_false, Function.update_of_ne hr, sub_self]
      rw [Finset.sum_congr rfl ht, Finset.sum_ite_eq', ite_eq_left hd]
    have hO : EU s π uO (fun r => wO + X r - Function.update φ d (φ d + ε) r)
          - EU s π uO (fun r => wO + X r - φ r)
        = π d * (uO (wO + X d - φ d - ε) - uO (wO + X d - φ d)) := by
      unfold EU; rw [← Finset.sum_sub_distrib]
      have ht : ∀ r ∈ s, π r * uO (wO + X r - Function.update φ d (φ d + ε) r) - π r * uO (wO + X r - φ r)
          = if r = d then π d * (uO (wO + X d - φ d - ε) - uO (wO + X d - φ d)) else 0 := by
        intro r _
        by_cases hr : r = d
        · subst hr; simp only [ite_true, Function.update_self]
          have : wO + X r - (φ r + ε) = wO + X r - φ r - ε := by ring
          rw [this]; ring
        · simp only [hr, ite_false, Function.update_of_ne hr, sub_self]
      rw [Finset.sum_congr rfl ht, Finset.sum_ite_eq', ite_eq_left hd]
    dsimp only [f]
    rw [hupd0]
    linear_combination hI + lw * hO
  have hderiv : HasDerivAt f (π d * (mI (wI + φ d) - lw * mO (wO + X d - φ d))) 0 := by
    have h1 : HasDerivAt (fun ε : ℝ => π d * (uI (wI + φ d + ε) - uI (wI + φ d)))
        (π d * mI (wI + φ d)) 0 := by
      have hin : HasDerivAt (fun ε : ℝ => wI + φ d + ε) 1 0 := by
        simpa using (hasDerivAt_id (0 : ℝ)).const_add (wI + φ d)
      have hout : HasDerivAt uI (mI (wI + φ d)) (wI + φ d + 0) := by simpa using huI
      simpa using ((hout.comp 0 hin).sub_const (uI (wI + φ d))).const_mul (π d)
    have h2 : HasDerivAt (fun ε : ℝ => lw * (π d * (uO (wO + X d - φ d - ε) - uO (wO + X d - φ d))))
        (lw * (π d * (-mO (wO + X d - φ d)))) 0 := by
      have hin : HasDerivAt (fun ε : ℝ => wO + X d - φ d - ε) (-1) 0 := by
        simpa using (hasDerivAt_const (0 : ℝ) (wO + X d - φ d)).sub (hasDerivAt_id (0 : ℝ))
      have hout : HasDerivAt uO (mO (wO + X d - φ d)) (wO + X d - φ d - 0) := by simpa using huO
      simpa using (((hout.comp 0 hin).sub_const (uO (wO + X d - φ d))).const_mul (π d)).const_mul lw
    have hsum := (h1.add h2).add_const (f 0)
    have hfeq : (fun ε => (π d * (uI (wI + φ d + ε) - uI (wI + φ d))
        + lw * (π d * (uO (wO + X d - φ d - ε) - uO (wO + X d - φ d)))) + f 0) = f := by
      funext ε; linarith [hdiff_eq ε]
    rw [hfeq] at hsum
    have hval : π d * mI (wI + φ d) + lw * (π d * -mO (wO + X d - φ d))
        = π d * (mI (wI + φ d) - lw * mO (wO + X d - φ d)) := by ring
    rwa [hval] at hsum
  have hmax : IsLocalMax f 0 := by
    let δ : ℝ := min (φ d) (X d - φ d)
    have hδ : 0 < δ := lt_min hlo (sub_pos.2 hhi)
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hδ] with ε hε
    rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hε
    have habs := abs_lt.1 hε
    have hfeas : IsDefaultFree s X (Function.update φ d (φ d + ε)) := by
      intro r hr
      by_cases hrd : r = d
      · subst hrd; simp only [Function.update_self]
        exact ⟨by linarith [min_le_left (φ r) (X r - φ r)],
          by linarith [min_le_right (φ r) (X r - φ r)]⟩
      · simp only [Function.update_of_ne hrd]; exact hφ r hr
    have hupd0 : Function.update φ d (φ d + 0) = φ := by
      ext r; by_cases hr : r = d
      · subst hr; simp
      · simp [Function.update_of_ne hr]
    dsimp only [f]; rw [hupd0]
    exact hopt _ hfeas
  have hzero := hmax.hasDerivAt_eq_zero hderiv
  have hsub0 := (mul_eq_zero.1 hzero).resolve_left hπd.ne'
  linarith

private lemma positive_deriv_eventually_gt {g : ℝ → ℝ} {d : ℝ} (hd : 0 < d) (hg : HasDerivAt g d 0) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ ε : ℝ, 0 < ε → ε < δ → g 0 < g ε := by
  have ht := (hasDerivAt_iff_tendsto_slope.1 hg)
  have hev := (Metric.tendsto_nhds.1 ht) (d / 2) (half_pos hd)
  rw [Metric.eventually_nhdsWithin_iff] at hev
  obtain ⟨δ, hδ, hball⟩ := hev
  refine ⟨δ, hδ, fun ε hε0 hεδ => ?_⟩
  have hmem : ε ∈ Metric.ball (0 : ℝ) δ := by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hε0]; exact hεδ
  have hne : ε ∈ ({(0 : ℝ)}ᶜ : Set ℝ) := Set.mem_compl_singleton_iff.2 hε0.ne'
  have hdist := hball hmem hne
  rw [Real.dist_eq, slope_def_field, sub_zero] at hdist
  have hlb : d / 2 < (g ε - g 0) / ε := by linarith [(abs_lt.1 hdist).1]
  have hmul : (d / 2) * ε < g ε - g 0 := (lt_div_iff₀ hε0).1 hlb
  have hpos : 0 < (d / 2) * ε := mul_pos (half_pos hd) hε0
  linarith

private lemma nonlinear_dominates_oriented [DecidableEq D] (s : Finset D) (π X : D → ℝ)
    (hX : ∀ d ∈ s, 0 ≤ X d) {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1)
    {d₁ d₂ : D} (hd₁ : d₁ ∈ s) (hd₂ : d₂ ∈ s) (hne : d₁ ≠ d₂)
    (hπ₁ : 0 < π d₁) (hπ₂ : 0 < π d₂) (hX₁ : 0 < X d₁) (hX₂ : 0 < X d₂)
    (uI mI uO mO : ℝ → ℝ) (wI wO : ℝ)
    (huI₁ : HasDerivAt uI (mI (wI + β * X d₁)) (wI + β * X d₁))
    (huI₂ : HasDerivAt uI (mI (wI + β * X d₂)) (wI + β * X d₂))
    (huO₁ : HasDerivAt uO (mO (wO + (1 - β) * X d₁)) (wO + (1 - β) * X d₁))
    (huO₂ : HasDerivAt uO (mO (wO + (1 - β) * X d₂)) (wO + (1 - β) * X d₂))
    (hmI₂ : 0 < mI (wI + β * X d₂)) (hmO₂ : 0 < mO (wO + (1 - β) * X d₂))
    (hskew : mI (wI + β * X d₂) * mO (wO + (1 - β) * X d₁)
      < mI (wI + β * X d₁) * mO (wO + (1 - β) * X d₂)) :
    ∃ φ : D → ℝ, IsDefaultFree s X φ ∧
      EU s π uI (fun d => wI + β * X d) < EU s π uI (fun d => wI + φ d) ∧
      EU s π uO (fun d => wO + (1 - β) * X d) < EU s π uO (fun d => wO + X d - φ d) := by
  set mI₁ := mI (wI + β * X d₁)
  set mI₂ := mI (wI + β * X d₂)
  set mO₁ := mO (wO + (1 - β) * X d₁)
  set mO₂ := mO (wO + (1 - β) * X d₂)
  set k : ℝ := (mI₁ / mI₂ + mO₁ / mO₂) / 2
  have hk_gt : mO₁ / mO₂ < k := by
    have hlt : mO₁ / mO₂ < mI₁ / mI₂ := (div_lt_div_iff₀ hmO₂ hmI₂).2 (by linarith)
    linarith
  have hk_lt : k < mI₁ / mI₂ := by
    have hlt : mO₁ / mO₂ < mI₁ / mI₂ := (div_lt_div_iff₀ hmO₂ hmI₂).2 (by linarith)
    linarith
  have hdI_pos : 0 < mI₁ - k * mI₂ := by
    have h1 : k * mI₂ < mI₁ := (lt_div_iff₀ hmI₂).1 hk_lt
    linarith
  have hdO_pos : 0 < k * mO₂ - mO₁ := by
    have h1 : mO₁ < k * mO₂ := (div_lt_iff₀ hmO₂).1 hk_gt
    linarith
  let φε : ℝ → D → ℝ := fun ε d =>
    β * X d + (if d = d₁ then ε / π d₁ else if d = d₂ then -(k * ε) / π d₂ else 0)
  let gI : ℝ → ℝ := fun ε => EU s π uI (fun d => wI + φε ε d)
  let gO : ℝ → ℝ := fun ε => EU s π uO (fun d => wO + X d - φε ε d)
  have hgI0 : gI 0 = EU s π uI (fun d => wI + β * X d) := by
    simp [gI, φε]
  have hgO0 : gO 0 = EU s π uO (fun d => wO + (1 - β) * X d) := by
    unfold gO EU
    refine Finset.sum_congr rfl (fun d _ => ?_)
    have e : wO + X d - φε 0 d = wO + (1 - β) * X d := by simp [φε]; ring
    rw [e]
  have hderivI : HasDerivAt gI (mI₁ - k * mI₂) 0 := by
    have hdiff : ∀ ε : ℝ, gI ε - gI 0
        = π d₁ * (uI (wI + β * X d₁ + ε / π d₁) - uI (wI + β * X d₁))
          + π d₂ * (uI (wI + β * X d₂ + -(k * ε) / π d₂) - uI (wI + β * X d₂)) := by
      intro ε; rw [hgI0]; unfold gI EU; rw [← Finset.sum_sub_distrib]
      have hterm : ∀ d ∈ s, π d * uI (wI + φε ε d) - π d * uI (wI + β * X d)
          = (if d = d₁ then π d₁ * (uI (wI + β * X d₁ + ε / π d₁) - uI (wI + β * X d₁)) else 0)
            + (if d = d₂ then π d₂ * (uI (wI + β * X d₂ + -(k * ε) / π d₂) - uI (wI + β * X d₂)) else 0) := by
        intro d _
        by_cases h1 : d = d₁
        · subst h1; simp only [ite_true, hne, ite_false, add_zero, φε]; ring
        · by_cases h2 : d = d₂
          · subst h2; simp only [h1, ite_false, ite_true, zero_add, φε]; ring
          · simp only [h1, h2, ite_false, add_zero, φε, sub_self]
      rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib,
        Finset.sum_ite_eq', ite_eq_left hd₁, Finset.sum_ite_eq', ite_eq_left hd₂]
    have h1 : HasDerivAt (fun ε : ℝ => π d₁ * (uI (wI + β * X d₁ + ε / π d₁) - uI (wI + β * X d₁))) mI₁ 0 := by
      have hin : HasDerivAt (fun ε : ℝ => wI + β * X d₁ + ε / π d₁) (1 / π d₁) 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).div_const (π d₁)).const_add (wI + β * X d₁)
      have hout : HasDerivAt uI mI₁ (wI + β * X d₁ + 0 / π d₁) := by simpa using huI₁
      have hc := ((hout.comp 0 hin).sub_const (uI (wI + β * X d₁))).const_mul (π d₁)
      have hv : π d₁ * (mI₁ * (1 / π d₁)) = mI₁ := by field_simp [hπ₁.ne']
      rwa [hv] at hc
    have h2 : HasDerivAt (fun ε : ℝ => π d₂ * (uI (wI + β * X d₂ + -(k * ε) / π d₂) - uI (wI + β * X d₂)))
        (-(k * mI₂)) 0 := by
      have hin : HasDerivAt (fun ε : ℝ => wI + β * X d₂ + -(k * ε) / π d₂) (-k / π d₂) 0 := by
        have ha : HasDerivAt (fun ε : ℝ => -(k * ε)) (-k) 0 := by
          simpa using ((hasDerivAt_id (0 : ℝ)).const_mul k).neg
        simpa using (ha.div_const (π d₂)).const_add (wI + β * X d₂)
      have hout : HasDerivAt uI mI₂ (wI + β * X d₂ + -(k * 0) / π d₂) := by simpa using huI₂
      have hc := ((hout.comp 0 hin).sub_const (uI (wI + β * X d₂))).const_mul (π d₂)
      have hv : π d₂ * (mI₂ * (-k / π d₂)) = -(k * mI₂) := by field_simp [hπ₂.ne']
      rwa [hv] at hc
    have hsum := (h1.add h2).add_const (gI 0)
    have hfun : (fun ε => (π d₁ * (uI (wI + β * X d₁ + ε / π d₁) - uI (wI + β * X d₁))
        + π d₂ * (uI (wI + β * X d₂ + -(k * ε) / π d₂) - uI (wI + β * X d₂))) + gI 0) = gI := by
      funext ε; linarith [hdiff ε]
    rw [hfun] at hsum
    have hv : mI₁ + -(k * mI₂) = mI₁ - k * mI₂ := by ring
    rwa [hv] at hsum
  have hderivO : HasDerivAt gO (k * mO₂ - mO₁) 0 := by
    have hdiff : ∀ ε : ℝ, gO ε - gO 0
        = π d₁ * (uO (wO + (1 - β) * X d₁ - ε / π d₁) - uO (wO + (1 - β) * X d₁))
          + π d₂ * (uO (wO + (1 - β) * X d₂ + (k * ε) / π d₂) - uO (wO + (1 - β) * X d₂)) := by
      intro ε; rw [hgO0]; unfold gO EU; rw [← Finset.sum_sub_distrib]
      have hterm : ∀ d ∈ s, π d * uO (wO + X d - φε ε d) - π d * uO (wO + (1 - β) * X d)
          = (if d = d₁ then π d₁ * (uO (wO + (1 - β) * X d₁ - ε / π d₁) - uO (wO + (1 - β) * X d₁)) else 0)
            + (if d = d₂ then π d₂ * (uO (wO + (1 - β) * X d₂ + (k * ε) / π d₂) - uO (wO + (1 - β) * X d₂)) else 0) := by
        intro d _
        by_cases h1 : d = d₁
        · subst h1; simp only [ite_true, hne, ite_false, add_zero, φε]
          have e : wO + X d - (β * X d + ε / π d) = wO + (1 - β) * X d - ε / π d := by ring
          rw [e]; ring
        · by_cases h2 : d = d₂
          · subst h2; simp only [h1, ite_false, ite_true, zero_add, φε]
            have e : wO + X d - (β * X d + -(k * ε) / π d) = wO + (1 - β) * X d + (k * ε) / π d := by ring
            rw [e]; ring
          · simp only [h1, h2, ite_false, add_zero, φε]
            have e : wO + X d - β * X d = wO + (1 - β) * X d := by ring
            rw [e, sub_self]
      rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib,
        Finset.sum_ite_eq', ite_eq_left hd₁, Finset.sum_ite_eq', ite_eq_left hd₂]
    have h1 : HasDerivAt (fun ε : ℝ => π d₁ * (uO (wO + (1 - β) * X d₁ - ε / π d₁) - uO (wO + (1 - β) * X d₁)))
        (-mO₁) 0 := by
      have hin : HasDerivAt (fun ε : ℝ => wO + (1 - β) * X d₁ - ε / π d₁) (-(1 / π d₁)) 0 := by
        simpa using (hasDerivAt_const (0 : ℝ) (wO + (1 - β) * X d₁)).sub
          ((hasDerivAt_id (0 : ℝ)).div_const (π d₁))
      have hout : HasDerivAt uO mO₁ (wO + (1 - β) * X d₁ - 0 / π d₁) := by simpa using huO₁
      have hc := ((hout.comp 0 hin).sub_const (uO (wO + (1 - β) * X d₁))).const_mul (π d₁)
      have hv : π d₁ * (mO₁ * -(1 / π d₁)) = -mO₁ := by field_simp [hπ₁.ne']
      rwa [hv] at hc
    have h2 : HasDerivAt (fun ε : ℝ => π d₂ * (uO (wO + (1 - β) * X d₂ + (k * ε) / π d₂) - uO (wO + (1 - β) * X d₂)))
        (k * mO₂) 0 := by
      have hin : HasDerivAt (fun ε : ℝ => wO + (1 - β) * X d₂ + (k * ε) / π d₂) (k / π d₂) 0 := by
        have ha : HasDerivAt (fun ε : ℝ => k * ε) k 0 := by
          simpa using (hasDerivAt_id (0 : ℝ)).const_mul k
        simpa using (ha.div_const (π d₂)).const_add (wO + (1 - β) * X d₂)
      have hout : HasDerivAt uO mO₂ (wO + (1 - β) * X d₂ + (k * 0) / π d₂) := by simpa using huO₂
      have hc := ((hout.comp 0 hin).sub_const (uO (wO + (1 - β) * X d₂))).const_mul (π d₂)
      have hv : π d₂ * (mO₂ * (k / π d₂)) = k * mO₂ := by field_simp [hπ₂.ne']
      rwa [hv] at hc
    have hsum := (h1.add h2).add_const (gO 0)
    have hfun : (fun ε => (π d₁ * (uO (wO + (1 - β) * X d₁ - ε / π d₁) - uO (wO + (1 - β) * X d₁))
        + π d₂ * (uO (wO + (1 - β) * X d₂ + (k * ε) / π d₂) - uO (wO + (1 - β) * X d₂))) + gO 0) = gO := by
      funext ε; linarith [hdiff ε]
    rw [hfun] at hsum
    have hv : -mO₁ + k * mO₂ = k * mO₂ - mO₁ := by ring
    rwa [hv] at hsum
  obtain ⟨δI, hδI, hgtI⟩ := positive_deriv_eventually_gt hdI_pos hderivI
  obtain ⟨δO, hδO, hgtO⟩ := positive_deriv_eventually_gt hdO_pos hderivO
  let m₁ : ℝ := min (β * X d₁) ((1 - β) * X d₁) * π d₁
  let m₂ : ℝ := min (β * X d₂) ((1 - β) * X d₂) * π d₂ / (|k| + 1)
  have hm₁ : 0 < m₁ := mul_pos (lt_min (mul_pos hβ0 hX₁) (mul_pos (by linarith) hX₁)) hπ₁
  have hm₂ : 0 < m₂ := div_pos (mul_pos (lt_min (mul_pos hβ0 hX₂) (mul_pos (by linarith) hX₂)) hπ₂) (by positivity)
  let ε : ℝ := min (min δI δO) (min m₁ m₂) / 2
  have hε0 : 0 < ε := half_pos (lt_min (lt_min hδI hδO) (lt_min hm₁ hm₂))
  have hεδI : ε < δI := by
    have h1 : min (min δI δO) (min m₁ m₂) ≤ δI := (min_le_left _ _).trans (min_le_left _ _)
    linarith
  have hεδO : ε < δO := by
    have h1 : min (min δI δO) (min m₁ m₂) ≤ δO := (min_le_left _ _).trans (min_le_right _ _)
    linarith
  have hεm₁ : ε ≤ m₁ := by
    have h1 : min (min δI δO) (min m₁ m₂) ≤ m₁ := (min_le_right _ _).trans (min_le_left _ _)
    linarith
  have hεm₂ : ε ≤ m₂ := by
    have h1 : min (min δI δO) (min m₁ m₂) ≤ m₂ := (min_le_right _ _).trans (min_le_right _ _)
    linarith
  refine ⟨φε ε, fun d hd => ?_, ?_, ?_⟩
  · by_cases h1 : d = d₁
    · subst h1; simp only [φε, ite_true]
      have hdiv : ε / π d ≤ min (β * X d) ((1 - β) * X d) := (div_le_iff₀ hπ₁).2 hεm₁
      exact ⟨by linarith [mul_pos hβ0 hX₁, div_pos hε0 hπ₁],
        by linarith [hdiv.trans (min_le_right _ _)]⟩
    · by_cases h2 : d = d₂
      · subst h2; simp only [φε, h1, ite_false, ite_true]
        have hka : |k| * ε ≤ min (β * X d) ((1 - β) * X d) * π d := by
          have h1' : (|k| + 1) * ε ≤ min (β * X d) ((1 - β) * X d) * π d :=
            (le_div_iff₀ (by positivity : (0 : ℝ) < |k| + 1)).1 hεm₂
          nlinarith
        have habs : |-(k * ε) / π d| ≤ min (β * X d) ((1 - β) * X d) := by
          rw [abs_div, abs_neg, abs_mul, abs_of_pos hε0, abs_of_pos hπ₂, div_le_iff₀ hπ₂]
          exact hka
        have hbd := abs_le.1 habs
        exact ⟨by linarith [hbd.1, min_le_left (β * X d) ((1 - β) * X d)],
          by linarith [hbd.2, min_le_right (β * X d) ((1 - β) * X d)]⟩
      · simp only [φε, h1, h2, ite_false, add_zero]
        exact ⟨mul_nonneg hβ0.le (hX d hd), by nlinarith [hX d hd]⟩
  · have h := hgtI ε hε0 hεδI; rwa [hgI0] at h
  · have h := hgtO ε hε0 hεδO; rwa [hgO0] at h

/-- **Strict Pareto dominance of default-free nonlinear sharing over linear equity:**
whenever investor and operator marginal-rate ratios differ across two positive-revenue states at
linear equity `β X`, there exists a default-free nonlinear contract `φ` (`0 ≤ φ d ≤ X d`) that
strictly improves BOTH the investor AND the operator over `(β X, (1 − β) X)`. -/
theorem nonlinear_dominates_linear_on_finset [DecidableEq D] (s : Finset D) (π X : D → ℝ)
    (hX : ∀ d ∈ s, 0 ≤ X d) {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1)
    {d₁ d₂ : D} (hd₁ : d₁ ∈ s) (hd₂ : d₂ ∈ s) (hne : d₁ ≠ d₂)
    (hπ₁ : 0 < π d₁) (hπ₂ : 0 < π d₂) (hX₁ : 0 < X d₁) (hX₂ : 0 < X d₂)
    (uI mI uO mO : ℝ → ℝ) (wI wO : ℝ)
    (huI₁ : HasDerivAt uI (mI (wI + β * X d₁)) (wI + β * X d₁))
    (huI₂ : HasDerivAt uI (mI (wI + β * X d₂)) (wI + β * X d₂))
    (huO₁ : HasDerivAt uO (mO (wO + (1 - β) * X d₁)) (wO + (1 - β) * X d₁))
    (huO₂ : HasDerivAt uO (mO (wO + (1 - β) * X d₂)) (wO + (1 - β) * X d₂))
    (hmI₁ : 0 < mI (wI + β * X d₁)) (hmI₂ : 0 < mI (wI + β * X d₂))
    (hmO₁ : 0 < mO (wO + (1 - β) * X d₁)) (hmO₂ : 0 < mO (wO + (1 - β) * X d₂))
    (hskew : mI (wI + β * X d₁) * mO (wO + (1 - β) * X d₂)
      ≠ mI (wI + β * X d₂) * mO (wO + (1 - β) * X d₁)) :
    ∃ φ : D → ℝ, IsDefaultFree s X φ ∧
      EU s π uI (fun d => wI + β * X d) < EU s π uI (fun d => wI + φ d) ∧
      EU s π uO (fun d => wO + (1 - β) * X d) < EU s π uO (fun d => wO + X d - φ d) := by
  rcases lt_or_gt_of_ne hskew with hlt | hgt
  · exact nonlinear_dominates_oriented s π X hX hβ0 hβ1 hd₂ hd₁ hne.symm hπ₂ hπ₁ hX₂ hX₁
      uI mI uO mO wI wO huI₂ huI₁ huO₂ huO₁ hmI₁ hmO₁ hlt
  · exact nonlinear_dominates_oriented s π X hX hβ0 hβ1 hd₁ hd₂ hne hπ₁ hπ₂ hX₁ hX₂
      uI mI uO mO wI wO huI₁ huI₂ huO₁ huO₂ hmI₂ hmO₂ hgt

/-- **Heterogeneous CRRA corollary:** for any two distinct CRRA risk aversions `γI ≠ γO` and any
dispersed positive revenues `X d₁ ≠ X d₂`, a default-free nonlinear contract strictly Pareto-improves
BOTH investor and operator over linear equity `(β X, (1 − β) X)`. -/
theorem hetero_crra_nonlinear_dominates_linear [DecidableEq D] (s : Finset D) (π X : D → ℝ)
    (hX : ∀ d ∈ s, 0 ≤ X d) {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1)
    {d₁ d₂ : D} (hd₁ : d₁ ∈ s) (hd₂ : d₂ ∈ s) (hne : d₁ ≠ d₂)
    (hπ₁ : 0 < π d₁) (hπ₂ : 0 < π d₂) (hX₁ : 0 < X d₁) (hX₂ : 0 < X d₂) (hXne : X d₁ ≠ X d₂)
    (uI uO : ℝ → ℝ) (γI γO : ℝ) (hγne : γI ≠ γO)
    (huI : ∀ c : ℝ, 0 < c → HasDerivAt uI (c ^ (-γI)) c)
    (huO : ∀ c : ℝ, 0 < c → HasDerivAt uO (c ^ (-γO)) c) :
    ∃ φ : D → ℝ, IsDefaultFree s X φ ∧
      EU s π uI (fun d => β * X d) < EU s π uI φ ∧
      EU s π uO (fun d => (1 - β) * X d) < EU s π uO (fun d => X d - φ d) := by
  have hb1 : 0 < β * X d₁ := mul_pos hβ0 hX₁
  have hb2 : 0 < β * X d₂ := mul_pos hβ0 hX₂
  have ho1 : 0 < (1 - β) * X d₁ := mul_pos (by linarith) hX₁
  have ho2 : 0 < (1 - β) * X d₂ := mul_pos (by linarith) hX₂
  have hskew : (0 + β * X d₁) ^ (-γI) * (0 + (1 - β) * X d₂) ^ (-γO)
      ≠ (0 + β * X d₂) ^ (-γI) * (0 + (1 - β) * X d₁) ^ (-γO) := by
    simp only [zero_add]
    intro heq
    rw [Real.mul_rpow hβ0.le hX₁.le, Real.mul_rpow (by linarith) hX₂.le,
      Real.mul_rpow hβ0.le hX₂.le, Real.mul_rpow (by linarith) hX₁.le] at heq
    have hK : 0 < β ^ (-γI) * (1 - β) ^ (-γO) :=
      mul_pos (Real.rpow_pos_of_pos hβ0 _) (Real.rpow_pos_of_pos (by linarith) _)
    have hpow : X d₁ ^ (-γI) * X d₂ ^ (-γO) = X d₂ ^ (-γI) * X d₁ ^ (-γO) := by
      apply mul_left_cancel₀ hK.ne'
      linear_combination heq
    have hlog := congrArg Real.log hpow
    rw [Real.log_mul (Real.rpow_pos_of_pos hX₁ _).ne' (Real.rpow_pos_of_pos hX₂ _).ne',
      Real.log_mul (Real.rpow_pos_of_pos hX₂ _).ne' (Real.rpow_pos_of_pos hX₁ _).ne',
      Real.log_rpow hX₁, Real.log_rpow hX₂, Real.log_rpow hX₂, Real.log_rpow hX₁] at hlog
    have hprod : (γO - γI) * (Real.log (X d₁) - Real.log (X d₂)) = 0 := by linear_combination hlog
    rcases mul_eq_zero.1 hprod with h0 | h0
    · exact hγne (by linarith)
    · exact hXne (Real.log_injOn_pos (Set.mem_Ioi.2 hX₁) (Set.mem_Ioi.2 hX₂) (by linarith))
  have hres := nonlinear_dominates_linear_on_finset s π X hX hβ0 hβ1 hd₁ hd₂ hne hπ₁ hπ₂ hX₁ hX₂
    uI (fun c => c ^ (-γI)) uO (fun c => c ^ (-γO)) 0 0
    (by simpa using huI _ hb1) (by simpa using huI _ hb2)
    (by simpa using huO _ ho1) (by simpa using huO _ ho2)
    (by simpa using Real.rpow_pos_of_pos hb1 (-γI))
    (by simpa using Real.rpow_pos_of_pos hb2 (-γI))
    (by simpa using Real.rpow_pos_of_pos ho1 (-γO))
    (by simpa using Real.rpow_pos_of_pos ho2 (-γO))
    hskew
  simpa only [zero_add] using hres

/-- **Funded physical-reserve floor:** given non-negative operating revenues `X d ≥ 0` and a
funded physical reserve contributing value `B d ≥ 0` in each state `d ∈ s`, the reserve-backed
floor contract `φ_res d = min F (X d + B d)` delivers exact payout `F` with **zero default**
whenever `F ≤ X d + B d` on `s`, keeps operator residual `max (X d + B d - F) 0 ≥ 0`, and
strictly exceeds the unbacked default-free ceiling `X d₀` whenever `X d₀ < F ≤ X d₀ + B d₀`. -/
theorem reserve_backed_floor_zero_default (s : Finset D) (X B : D → ℝ)
    (hX : ∀ d ∈ s, 0 ≤ X d) (hB : ∀ d ∈ s, 0 ≤ B d) {F : ℝ} (hF0 : 0 ≤ F)
    (hcov : ∀ d ∈ s, F ≤ X d + B d) :
    let φres : D → ℝ := fun d => min F (X d + B d)
    (∀ d ∈ s, φres d = F) ∧
    (∀ d ∈ s, 0 ≤ φres d ∧ φres d ≤ X d + B d) ∧
    (∀ d ∈ s, 0 ≤ X d + B d - φres d) ∧
    (∀ d₀ ∈ s, X d₀ < F → 0 < B d₀ ∧ X d₀ < φres d₀) := by
  intro φres
  have heq : ∀ d ∈ s, φres d = F := fun d hd => min_eq_left (hcov d hd)
  refine ⟨heq, fun d hd => ⟨by rw [heq d hd]; exact hF0, min_le_right _ _⟩,
    fun d hd => by rw [heq d hd]; linarith [hcov d hd], fun d₀ hd₀ hlt => ?_⟩
  rw [heq d₀ hd₀]
  have _ := hX d₀ hd₀; have _ := hB d₀ hd₀
  exact ⟨by linarith [hcov d₀ hd₀], hlt⟩

/-- **Sharp reserve-capacity boundary:** if promised floor `F` exceeds combined revenue plus funded
reserve `X d₀ + B d₀` in some state `d₀ ∈ s`, even the reserve-backed contract suffers a strict
shortfall `F − (X d₀ + B d₀) > 0` in state `d₀`. -/
theorem reserve_floor_capacity_boundary (s : Finset D) (X B : D → ℝ) {F : ℝ}
    {d₀ : D} (_hd₀ : d₀ ∈ s) (hshort : X d₀ + B d₀ < F) :
    let φres : D → ℝ := fun d => min F (X d + B d)
    φres d₀ = X d₀ + B d₀ ∧ 0 < F - φres d₀ := by
  intro φres
  have heq : φres d₀ = X d₀ + B d₀ := min_eq_right hshort.le
  exact ⟨heq, by linarith⟩

end CoreContracts

section IntegratedLift

variable {I J F D G : Type*} [Fintype I] [Fintype J] [Fintype F] [Fintype D] [Fintype G]
  [Nonempty I] [Nonempty J] [Nonempty F] [Nonempty G]
  [DecidableEq D] [DecidableEq G] [DecidableEq J]

omit [Nonempty I] [Nonempty J] [Nonempty F] [DecidableEq G] [DecidableEq J] in
/-- **Integrated Stage 846 lift:** at the endogenous operating-date revenues
`X d = vd (pg z.1) d (z.2.2.2.1 j)` of any `IntegratedOwnershipEconomy` equilibrium, whenever
investor and operator marginal-rate ratios differ across two positive-revenue states at linear
equity `β X`, there exists a default-free nonlinear contract strictly Pareto-dominating linear
equity for BOTH parties. -/
theorem integrated_nonlinear_dominates_linear (E : OwnershipEconomy I J F D G)
    {z : EqTuple I J F D G} (hz : IsIntegratedEq E z) (j : J)
    (π : D → ℝ) {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1)
    {d₁ d₂ : D} (hd₁ : d₁ ∈ E.laterDates) (hd₂ : d₂ ∈ E.laterDates) (hne : d₁ ≠ d₂)
    (hπ₁ : 0 < π d₁) (hπ₂ : 0 < π d₂)
    (hX₁ : 0 < vd (pg z.1) d₁ (z.2.2.2.1 j)) (hX₂ : 0 < vd (pg z.1) d₂ (z.2.2.2.1 j))
    (uI mI uO mO : ℝ → ℝ) (wI wO : ℝ)
    (huI₁ : HasDerivAt uI (mI (wI + β * vd (pg z.1) d₁ (z.2.2.2.1 j)))
      (wI + β * vd (pg z.1) d₁ (z.2.2.2.1 j)))
    (huI₂ : HasDerivAt uI (mI (wI + β * vd (pg z.1) d₂ (z.2.2.2.1 j)))
      (wI + β * vd (pg z.1) d₂ (z.2.2.2.1 j)))
    (huO₁ : HasDerivAt uO (mO (wO + (1 - β) * vd (pg z.1) d₁ (z.2.2.2.1 j)))
      (wO + (1 - β) * vd (pg z.1) d₁ (z.2.2.2.1 j)))
    (huO₂ : HasDerivAt uO (mO (wO + (1 - β) * vd (pg z.1) d₂ (z.2.2.2.1 j)))
      (wO + (1 - β) * vd (pg z.1) d₂ (z.2.2.2.1 j)))
    (hmI₁ : 0 < mI (wI + β * vd (pg z.1) d₁ (z.2.2.2.1 j)))
    (hmI₂ : 0 < mI (wI + β * vd (pg z.1) d₂ (z.2.2.2.1 j)))
    (hmO₁ : 0 < mO (wO + (1 - β) * vd (pg z.1) d₁ (z.2.2.2.1 j)))
    (hmO₂ : 0 < mO (wO + (1 - β) * vd (pg z.1) d₂ (z.2.2.2.1 j)))
    (hskew : mI (wI + β * vd (pg z.1) d₁ (z.2.2.2.1 j)) * mO (wO + (1 - β) * vd (pg z.1) d₂ (z.2.2.2.1 j))
      ≠ mI (wI + β * vd (pg z.1) d₂ (z.2.2.2.1 j)) * mO (wO + (1 - β) * vd (pg z.1) d₁ (z.2.2.2.1 j))) :
    let X : D → ℝ := fun d => vd (pg z.1) d (z.2.2.2.1 j)
    ∃ φ : D → ℝ, IsDefaultFree E.laterDates X φ ∧
      EU E.laterDates π uI (fun d => wI + β * X d) < EU E.laterDates π uI (fun d => wI + φ d) ∧
      EU E.laterDates π uO (fun d => wO + (1 - β) * X d) < EU E.laterDates π uO (fun d => wO + X d - φ d) := by
  have hX : ∀ d ∈ E.laterDates, 0 ≤ vd (pg z.1) d (z.2.2.2.1 j) := fun d hd =>
    (hz.2.1 j).2.2.2 d (E.mem_laterDates.1 hd)
  exact nonlinear_dominates_linear_on_finset E.laterDates π (fun d => vd (pg z.1) d (z.2.2.2.1 j))
    hX hβ0 hβ1 hd₁ hd₂ hne hπ₁ hπ₂ hX₁ hX₂ uI mI uO mO wI wO
    huI₁ huI₂ huO₁ huO₂ hmI₁ hmI₂ hmO₁ hmO₂ hskew

omit [Nonempty I] [Nonempty J] [Nonempty F] [DecidableEq G] [DecidableEq J] in
/-- **Unified Stage 853 package at endogenous Stage 846 equilibrium revenues and reserves:**
combines (i) the unbacked default-free ceiling, (ii) strict Pareto dominance of default-free
nonlinear sharing over linear equity for heterogeneous CRRA investor and operator, and (iii) the
funded physical-reserve floor using equilibrium fund reserve `B f d = H f * val (blockD pv d) (u f).2.1 d`
together with its sharp capacity boundary. -/
theorem integrated_risk_sharing_package (E : OwnershipEconomy I J F D G)
    {z : EqTuple I J F D G} (hz : IsIntegratedEq E z) (j : J) (f : F)
    (π : D → ℝ) {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1)
    {d₁ d₂ : D} (hd₁ : d₁ ∈ E.laterDates) (hd₂ : d₂ ∈ E.laterDates) (hne : d₁ ≠ d₂)
    (hπ₁ : 0 < π d₁) (hπ₂ : 0 < π d₂)
    (hX₁ : 0 < vd (pg z.1) d₁ (z.2.2.2.1 j)) (hX₂ : 0 < vd (pg z.1) d₂ (z.2.2.2.1 j))
    (hXne : vd (pg z.1) d₁ (z.2.2.2.1 j) ≠ vd (pg z.1) d₂ (z.2.2.2.1 j))
    (uI uO : ℝ → ℝ) (γI γO : ℝ) (hγne : γI ≠ γO)
    (huI : ∀ c : ℝ, 0 < c → HasDerivAt uI (c ^ (-γI)) c)
    (huO : ∀ c : ℝ, 0 < c → HasDerivAt uO (c ^ (-γO)) c) :
    let X : D → ℝ := fun d => vd (pg z.1) d (z.2.2.2.1 j)
    let B : D → ℝ := fun d => (∑ i, z.2.2.1 i f) * val (blockD z.1 d) ((z.2.2.2.2 f).2.1 d)
    -- (i) Unbacked ceiling
    (∀ F_c : ℝ, ∀ d₀ ∈ E.laterDates, X d₀ < F_c →
      ∀ φ : D → ℝ, IsDefaultFree E.laterDates X φ → ¬ (∀ d ∈ E.laterDates, F_c ≤ φ d)) ∧
    -- (ii) Default-free nonlinear Pareto improvement over linear equity for hetero CRRA
    (∃ φ : D → ℝ, IsDefaultFree E.laterDates X φ ∧
      EU E.laterDates π uI (fun d => β * X d) < EU E.laterDates π uI φ ∧
      EU E.laterDates π uO (fun d => (1 - β) * X d) < EU E.laterDates π uO (fun d => X d - φ d)) ∧
    -- (iii) Funded physical reserve raises the default-free floor up to X + B
    (∀ F_c : ℝ, 0 ≤ F_c → (∀ d ∈ E.laterDates, F_c ≤ X d + B d) →
      ∀ d ∈ E.laterDates, min F_c (X d + B d) = F_c ∧ 0 ≤ X d + B d - min F_c (X d + B d)) ∧
    -- (iv) Sharp capacity boundary beyond funded reserve
    (∀ F_c : ℝ, ∀ d₀ ∈ E.laterDates, X d₀ + B d₀ < F_c → 0 < F_c - min F_c (X d₀ + B d₀)) := by
  intro X B
  have hX : ∀ d ∈ E.laterDates, 0 ≤ X d := fun d hd => (hz.2.1 j).2.2.2 d (E.mem_laterDates.1 hd)
  have hB : ∀ d ∈ E.laterDates, 0 ≤ B d := fun d hd => by
    have hH : 0 ≤ ∑ i, z.2.2.1 i f := Finset.sum_nonneg (fun i _ => (hz.2.2.2.2.1 i).2.1 f)
    have hr : ∀ g, 0 ≤ (z.2.2.2.2 f).2.1 d g := (hz.2.2.1 f).1.2.1 d
    have hp := (hz.1.2 d (E.mem_laterDates.1 hd)).1
    exact mul_nonneg hH (Finset.sum_nonneg (fun g _ => mul_nonneg (hp g) (hr g)))
  refine ⟨fun Fc d₀ hd₀ hlt => (no_unbacked_safe_payoff_above_min E.laterDates X Fc d₀ hd₀ hlt).1,
    hetero_crra_nonlinear_dominates_linear E.laterDates π X hX hβ0 hβ1 hd₁ hd₂ hne hπ₁ hπ₂ hX₁ hX₂
      hXne uI uO γI γO hγne huI huO,
    fun Fc hF0 hcov d hd => by
      have hr := reserve_backed_floor_zero_default E.laterDates X B hX hB hF0 hcov
      exact ⟨hr.1 d hd, hr.2.2.1 d hd⟩,
    fun Fc d₀ hd₀ hshort => (reserve_floor_capacity_boundary E.laterDates X B hd₀ hshort).2⟩

end IntegratedLift

end RiskSharingContracts

#print axioms RiskSharingContracts.no_unbacked_safe_payoff_above_min
#print axioms RiskSharingContracts.borch_wilson_default_free_foc
#print axioms RiskSharingContracts.nonlinear_dominates_linear_on_finset
#print axioms RiskSharingContracts.hetero_crra_nonlinear_dominates_linear
#print axioms RiskSharingContracts.reserve_backed_floor_zero_default
#print axioms RiskSharingContracts.reserve_floor_capacity_boundary
#print axioms RiskSharingContracts.integrated_nonlinear_dominates_linear
#print axioms RiskSharingContracts.integrated_risk_sharing_package
