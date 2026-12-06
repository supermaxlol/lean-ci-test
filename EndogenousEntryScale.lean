import DynamicIntegratedEconomy

/-!
# Stage 854: Endogenous enterprise entry, exit, and investment scale inside the integrated economy

Stage 846 (`IntegratedOwnershipEconomy`) allows arbitrary compact convex production sets `Y j` with
`0 ∈ Y j`, but did not characterise endogenous entry/exit thresholds, interior optimal scale, or the
non-convex fixed-cost boundary. Here we embed decreasing-returns scale technologies directly into
Stage 846 and establish the sharp boundary between convex scale entry and non-convex fixed costs:

1. **Convex decreasing-returns entry/scale technology (`scaleTech`, `scaleTech_compact`,
   `scaleTech_convex`, `scaleTech_zero`, `scaleTech_Y_op`):**
   An enterprise chooses scale `t ∈ [0, T]` and date-`d₀` input `c ≥ a t + (b/2) t²` (`a, b, T > 0`),
   consuming `c • kIn` at date `d₀` and delivering `t • qOut d` at each later date `d ≠ d₀`.
   The set `scaleTech` satisfies every Stage 846 `OwnershipEconomy` production axiom (`Y_compact`,
   `Y_convex`, `Y_zero`, `Y_call₀`, `Y_op`).
2. **Exact endogenous entry/exit threshold and unique optimal scale (`scaleTech_entry_exit_opt`):**
   At any non-negative prices `p` with positive input cost `C = ∑ g, p (d₀, g) * kIn g > 0` and
   operating revenue `R = ∑_{d ≠ d₀} ∑ g, p (d, g) * qOut d g`:
   * the enterprise **exits cleanly (`y = 0`, zero capital called, zero loss)** if `R ≤ a * C`;
   * the enterprise **enters at strictly positive unique optimal scale**
     `t* = min T ((R − a * C) / (b * C)) > 0` iff `a * C < R`, earning strictly positive net value
     and gross return `ret > 1` (`(ret − 1) * call = val p y* > 0`).
3. **Active selective-entry equilibrium witness (`selective_entry_witness`):**
   A concrete 2-enterprise, 2-household, 2-date `OwnershipEconomy` (`J = Bool`) proving a full
   Stage 846 integrated equilibrium in which at the SAME endogenous prices `(p, v)`:
   * enterprise `true` (viable) enters at positive scale (`t* = 1`, `y true = (-1, 4)`), has 100%
     ownership acquired by the fund at `v true = 1/2 > 0`, positive physical reserve `R = 1/7`,
     strict IC evidence, gross return `ret = 8 > 1`, and exact market clearing;
   * enterprise `false` (unviable) exits cleanly (`y false = 0`, `v false = 0`, zero ownership
     acquired, zero capital called, zero default).
4. **Non-convex fixed-cost boundary (`fixed_cost_entry_iff`, `fixed_cost_nonexistence`):**
   * For a discrete fixed setup cost `F > 0`, positive-scale entry strictly beats exit iff variable
     margin strictly covers the fixed setup cost (`F * C < (R − a * C) * T`).
   * **Proved limit:** in a concrete 1-household, 1-enterprise, 2-date economy with indivisible
     fixed setup cost `Y = {0} ∪ {(-2, 2)}` and smooth strictly concave utility `uLog1 x₀ + uLog1 x₁`,
     **no** price-taking competitive equilibrium exists at any positive price vector `(p₀, p₁)`.

Not claimed: existence of a pure price-taking competitive equilibrium under non-convex fixed costs
(disproved directly by `fixed_cost_nonexistence`).
-/

noncomputable section
open scoped BigOperators
open Filter Topology GEOverlap MaximumTheorem ArrowDebreu SequentialEconomy ProductiveOwnershipGE
  IntegratedOwnershipEconomy DynamicIntegratedEconomy

namespace EndogenousEntryScale

/-! ### Part 1: Convex decreasing-returns entry/scale technology inside Stage 846 -/

section ScaleTech

variable {D G : Type*} [Fintype D] [Fintype G] [DecidableEq D]

/-- Linear embedding of `(t, c)` into net production vectors `D × G → ℝ`:
consumes `c • kIn` at date `d₀` and produces `t • qOut d` at each `d ≠ d₀`. -/
def scalePlan (d₀ : D) (kIn : G → ℝ) (qOut : D → G → ℝ) (tc : ℝ × ℝ) : D × G → ℝ :=
  fun dg => if dg.1 = d₀ then -tc.2 * kIn dg.2 else tc.1 * qOut dg.1 dg.2

/-- Compact parameter epigraph `{(t, c) | 0 ≤ t ≤ T, a t + (b/2) t² ≤ c ≤ a T + (b/2) T²}`. -/
def scaleParams (a b T : ℝ) : Set (ℝ × ℝ) :=
  {tc | 0 ≤ tc.1 ∧ tc.1 ≤ T ∧ a * tc.1 + (b / 2) * tc.1 ^ 2 ≤ tc.2 ∧
    tc.2 ≤ a * T + (b / 2) * T ^ 2}

/-- Convex decreasing-returns entry-and-scale production set. -/
def scaleTech (d₀ : D) (kIn : G → ℝ) (qOut : D → G → ℝ) (a b T : ℝ) : Set (D × G → ℝ) :=
  scalePlan d₀ kIn qOut '' scaleParams a b T

omit [Fintype D] [Fintype G] in
theorem scalePlan_continuous (d₀ : D) (kIn : G → ℝ) (qOut : D → G → ℝ) :
    Continuous (scalePlan d₀ kIn qOut) := by
  refine continuous_pi (fun ⟨d, g⟩ => ?_)
  unfold scalePlan
  by_cases hd : d = d₀
  · simp only [hd, ite_true]; exact (continuous_snd.neg).mul continuous_const
  · simp only [hd, ite_false]; exact continuous_fst.mul continuous_const

omit [Fintype D] [Fintype G] in
theorem scalePlan_lin (d₀ : D) (kIn : G → ℝ) (qOut : D → G → ℝ)
    (tc₁ tc₂ : ℝ × ℝ) (α β : ℝ) :
    scalePlan d₀ kIn qOut (α • tc₁ + β • tc₂)
      = α • scalePlan d₀ kIn qOut tc₁ + β • scalePlan d₀ kIn qOut tc₂ := by
  funext ⟨d, g⟩
  unfold scalePlan
  simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, Pi.add_apply,
    Pi.smul_apply, smul_eq_mul]
  split_ifs <;> ring

theorem scaleParams_compact (a b T : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (_hT : 0 ≤ T) :
    IsCompact (scaleParams a b T) := by
  have hsub : scaleParams a b T ⊆ Set.Icc 0 T ×ˢ Set.Icc 0 (a * T + (b / 2) * T ^ 2) := by
    intro tc htc
    refine ⟨⟨htc.1, htc.2.1⟩, ⟨?_, htc.2.2.2⟩⟩
    have h1 : 0 ≤ a * tc.1 + (b / 2) * tc.1 ^ 2 :=
      add_nonneg (mul_nonneg ha htc.1) (mul_nonneg (by linarith) (sq_nonneg _))
    linarith [htc.2.2.1]
  have hcl : IsClosed (scaleParams a b T) :=
    (isClosed_le continuous_const continuous_fst).inter
      ((isClosed_le continuous_fst continuous_const).inter
        ((isClosed_le ((continuous_const.mul continuous_fst).add
            (continuous_const.mul (continuous_fst.pow 2))) continuous_snd).inter
          (isClosed_le continuous_snd continuous_const)))
  exact (isCompact_Icc.prod isCompact_Icc).of_isClosed_subset hcl hsub

theorem scaleParams_convex (a b T : ℝ) (hb : 0 ≤ b) : Convex ℝ (scaleParams a b T) := by
  intro tc₁ h₁ tc₂ h₂ α β hα hβ hαβ
  simp only [scaleParams, Set.mem_ofPred_eq, Prod.fst_add, Prod.snd_add, Prod.smul_fst,
    Prod.smul_snd, smul_eq_mul]
  refine ⟨add_nonneg (mul_nonneg hα h₁.1) (mul_nonneg hβ h₂.1),
    by have hle : α * tc₁.1 + β * tc₂.1 ≤ (α + β) * T := by nlinarith [h₁.2.1, h₂.2.1]
       rw [hαβ, one_mul] at hle; exact hle, ?_,
    by have hle : α * tc₁.2 + β * tc₂.2 ≤ (α + β) * (a * T + (b / 2) * T ^ 2) := by nlinarith [h₁.2.2.2, h₂.2.2.2]
       rw [hαβ, one_mul] at hle; exact hle⟩
  have hsq : (α * tc₁.1 + β * tc₂.1) ^ 2 ≤ α * tc₁.1 ^ 2 + β * tc₂.1 ^ 2 := by
    have h0 : 0 ≤ α * β * (tc₁.1 - tc₂.1) ^ 2 := mul_nonneg (mul_nonneg hα hβ) (sq_nonneg _)
    have hid : α * tc₁.1 ^ 2 + β * tc₂.1 ^ 2 - (α * tc₁.1 + β * tc₂.1) ^ 2
        = α * β * (tc₁.1 - tc₂.1) ^ 2 := by
      have hα1 : α * (1 - α) = α * β := by linear_combination -α * hαβ
      have hβ1 : β * (1 - β) = α * β := by linear_combination -β * hαβ
      linear_combination (tc₁.1 ^ 2) * hα1 + (tc₂.1 ^ 2) * hβ1
    linarith
  have hlin : α * (a * tc₁.1 + b / 2 * tc₁.1 ^ 2) + β * (a * tc₂.1 + b / 2 * tc₂.1 ^ 2)
      ≤ α * tc₁.2 + β * tc₂.2 :=
    add_le_add (mul_le_mul_of_nonneg_left h₁.2.2.1 hα) (mul_le_mul_of_nonneg_left h₂.2.2.1 hβ)
  have hmul : (b / 2) * (α * tc₁.1 + β * tc₂.1) ^ 2
      ≤ (b / 2) * (α * tc₁.1 ^ 2 + β * tc₂.1 ^ 2) :=
    mul_le_mul_of_nonneg_left hsq (by linarith)
  linarith

omit [Fintype D] [Fintype G] in
theorem scaleTech_compact (d₀ : D) (kIn : G → ℝ) (qOut : D → G → ℝ)
    {a b T : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hT : 0 ≤ T) :
    IsCompact (scaleTech d₀ kIn qOut a b T) :=
  (scaleParams_compact a b T ha hb hT).image (scalePlan_continuous d₀ kIn qOut)

omit [Fintype D] [Fintype G] in
theorem scaleTech_convex (d₀ : D) (kIn : G → ℝ) (qOut : D → G → ℝ) {a b T : ℝ} (hb : 0 ≤ b) :
    Convex ℝ (scaleTech d₀ kIn qOut a b T) := by
  rintro _ ⟨tc₁, h₁, rfl⟩ _ ⟨tc₂, h₂, rfl⟩ α β hα hβ hαβ
  exact ⟨α • tc₁ + β • tc₂, scaleParams_convex a b T hb h₁ h₂ hα hβ hαβ,
    scalePlan_lin d₀ kIn qOut tc₁ tc₂ α β⟩

omit [Fintype D] [Fintype G] in
theorem scaleTech_zero (d₀ : D) (kIn : G → ℝ) (qOut : D → G → ℝ)
    {a b T : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hT : 0 ≤ T) :
    (0 : D × G → ℝ) ∈ scaleTech d₀ kIn qOut a b T := by
  refine ⟨(0, 0), ⟨le_rfl, hT, by norm_num, by positivity⟩, ?_⟩
  funext ⟨d, g⟩; unfold scalePlan; split_ifs <;> simp

omit [Fintype D] [Fintype G] in
theorem scaleTech_call₀ (d₀ : D) (kIn : G → ℝ) (qOut : D → G → ℝ)
    (hk : ∀ g, 0 ≤ kIn g) {a b T : ℝ} {y : D × G → ℝ} (hy : y ∈ scaleTech d₀ kIn qOut a b T) (g : G) :
    -((a * T + (b / 2) * T ^ 2) * kIn g) ≤ y (d₀, g) := by
  obtain ⟨tc, htc, rfl⟩ := hy
  simp only [scalePlan, ite_true]
  nlinarith [htc.2.2.2, hk g]

omit [Fintype D] [Fintype G] in
theorem scaleTech_Y_op (d₀ : D) (kIn : G → ℝ) (qOut : D → G → ℝ)
    (hq : ∀ d g, 0 ≤ qOut d g) {a b T : ℝ} {y : D × G → ℝ} (hy : y ∈ scaleTech d₀ kIn qOut a b T)
    (d : D) (hd : d ≠ d₀) :
    ∃ y' ∈ scaleTech d₀ kIn qOut a b T, (∀ d', d' ≠ d → block y' d' = block y d') ∧ (∀ g, 0 ≤ y' (d, g)) := by
  obtain ⟨tc, htc, rfl⟩ := hy
  exact ⟨scalePlan d₀ kIn qOut tc, ⟨tc, htc, rfl⟩, fun _ _ => rfl, fun g => by
    simp only [scalePlan, hd, ite_false]; exact mul_nonneg htc.1 (hq d g)⟩

theorem val_scalePlan (d₀ : D) (kIn : G → ℝ) (qOut : D → G → ℝ) (p : D × G → ℝ) (tc : ℝ × ℝ) :
    val p (scalePlan d₀ kIn qOut tc)
      = tc.1 * (∑ d ∈ Finset.univ.filter (· ≠ d₀), ∑ g, p (d, g) * qOut d g)
        - tc.2 * (∑ g, p (d₀, g) * kIn g) := by
  unfold val scalePlan
  rw [Fintype.sum_prod_type]
  have hsplit : Finset.univ.filter (· ≠ d₀) = Finset.univ.erase d₀ := by ext d; simp
  rw [hsplit, ← Finset.add_sum_erase _ _ (Finset.mem_univ d₀)]
  have h0 : ∑ g, p (d₀, g) * (if d₀ = d₀ then -tc.2 * kIn g else tc.1 * qOut d₀ g)
      = -(tc.2 * ∑ g, p (d₀, g) * kIn g) := by
    simp only [ite_true, Finset.mul_sum, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl (fun g _ => by ring)
  have h1 : ∑ d ∈ Finset.univ.erase d₀,
        ∑ g, p (d, g) * (if d = d₀ then -tc.2 * kIn g else tc.1 * qOut d g)
      = tc.1 * ∑ d ∈ Finset.univ.erase d₀, ∑ g, p (d, g) * qOut d g := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun d hd => ?_)
    have hne : d ≠ d₀ := (Finset.mem_erase.1 hd).1
    simp only [hne, ite_false, Finset.mul_sum]
    exact Finset.sum_congr rfl (fun g _ => by ring)
  rw [h0, h1]; ring

/-- **Exact endogenous entry/exit threshold and unique optimal scale:**
for `scaleTech` with `a, b, T > 0` at any non-negative prices `p` with positive input cost
`C = ∑ g, p (d₀, g) * kIn g > 0` and unit operating revenue `R = ∑_{d ≠ d₀} ∑ g, p (d, g) * qOut d g`:
- `t* = min T (max 0 ((R − a * C) / (b * C)))` with `c* = a * t* + (b / 2) * t* ^ 2` is the
  **unique** value-maximising plan in `scaleTech`;
- the enterprise enters at strictly positive scale (`0 < t*`) iff `a * C < R`;
- when `R ≤ a * C`, the unique optimal plan is clean exit (`y* = 0`);
- when `a * C < R`, net value is strictly positive and gross return strictly exceeds `1`. -/
theorem scaleTech_entry_exit_opt (d₀ : D) (kIn : G → ℝ) (qOut : D → G → ℝ)
    (_hk : ∀ g, 0 ≤ kIn g) (hq : ∀ d g, 0 ≤ qOut d g)
    {a b T : ℝ} (ha : 0 < a) (hb : 0 < b) (hT : 0 < T)
    (p : D × G → ℝ) (hp : ∀ dg, 0 ≤ p dg)
    (hC : 0 < ∑ g, p (d₀, g) * kIn g) :
    let C := ∑ g, p (d₀, g) * kIn g
    let R := ∑ d ∈ Finset.univ.filter (· ≠ d₀), ∑ g, p (d, g) * qOut d g
    let tstar := min T (max 0 ((R - a * C) / (b * C)))
    let cstar := a * tstar + (b / 2) * tstar ^ 2
    let ystar := scalePlan d₀ kIn qOut (tstar, cstar)
    ystar ∈ scaleTech d₀ kIn qOut a b T ∧
    (∀ y' ∈ scaleTech d₀ kIn qOut a b T, val p y' ≤ val p ystar) ∧
    (0 < tstar ↔ a * C < R) ∧
    (R ≤ a * C → ystar = 0) ∧
    (a * C < R → 0 < val p ystar ∧ 0 < callV (fun d => vd p d ystar) ∧
      1 < ret (fun d => vd p d ystar)) := by
  intro C R tstar cstar ystar
  have ht0 : 0 ≤ tstar := le_min hT.le (le_max_left _ _)
  have htT : tstar ≤ T := min_le_left _ _
  have hmem : ystar ∈ scaleTech d₀ kIn qOut a b T := by
    refine ⟨(tstar, cstar), ⟨ht0, htT, le_rfl, ?_⟩, rfl⟩
    have hsq : tstar ^ 2 ≤ T ^ 2 := by nlinarith
    dsimp only [cstar]; nlinarith
  have hval_star : val p ystar = tstar * R - cstar * C := val_scalePlan d₀ kIn qOut p (tstar, cstar)
  have hopt : ∀ y' ∈ scaleTech d₀ kIn qOut a b T, val p y' ≤ val p ystar := by
    rintro _ ⟨⟨t, c⟩, htc, rfl⟩
    rw [val_scalePlan, hval_star]
    have hc_le : t * R - c * C ≤ t * R - (a * t + (b / 2) * t ^ 2) * C := by
      nlinarith [htc.2.2.1, hC]
    have hquad : t * R - (a * t + (b / 2) * t ^ 2) * C ≤ tstar * R - cstar * C := by
      have hdiff : (tstar * R - (a * tstar + (b / 2) * tstar ^ 2) * C)
          - (t * R - (a * t + (b / 2) * t ^ 2) * C)
          = (tstar - t) * ((R - a * C) - (b / 2) * C * (tstar + t)) := by ring
      have hkey : 0 ≤ (tstar - t) * ((R - a * C) - (b / 2) * C * (tstar + t)) := by
        by_cases hlow : R ≤ a * C
        · have hts0 : tstar = 0 := by
            have hneg : (R - a * C) / (b * C) ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)
            simp only [tstar, max_eq_left hneg, min_eq_right hT.le]
          rw [hts0]
          have hnn : 0 ≤ (-t) * ((R - a * C) - (b / 2) * C * t) :=
            mul_nonneg_of_nonpos_of_nonpos (by linarith [htc.1])
              (by have : 0 ≤ (b / 2) * C * t := mul_nonneg (by positivity) htc.1; linarith)
          linarith
        · push Not at hlow
          have hpos_r : 0 < (R - a * C) / (b * C) := div_pos (by linarith) (by positivity)
          have hmax : max 0 ((R - a * C) / (b * C)) = (R - a * C) / (b * C) := max_eq_right hpos_r.le
          by_cases hcap : (R - a * C) / (b * C) ≤ T
          · have hts : tstar = (R - a * C) / (b * C) := by
              simp only [tstar, hmax, min_eq_right hcap]
            have hbc : b * C * tstar = R - a * C := by
              rw [hts]; exact mul_div_cancel₀ _ (by positivity)
            have hsq : (tstar - t) * ((R - a * C) - (b / 2) * C * (tstar + t))
                = (b / 2) * C * (tstar - t) ^ 2 := by
              rw [← hbc]; ring
            rw [hsq]; positivity
          · push Not at hcap
            have hts : tstar = T := by simp only [tstar, hmax, min_eq_left hcap.le]
            have hgt : T * (b * C) < R - a * C := (lt_div_iff₀ (by positivity : 0 < b * C)).1 hcap
            rw [hts]
            have h1 : 0 ≤ T - t := by linarith [htc.2.1]
            have h2 : 0 ≤ (R - a * C) - (b / 2) * C * (T + t) := by
              have hdiffT : T * (b * C) - (b / 2) * C * (T + t) = (b / 2) * C * (T - t) := by ring
              have hnnT : 0 ≤ (b / 2) * C * (T - t) := mul_nonneg (by positivity) h1
              linarith
            exact mul_nonneg h1 h2
      dsimp only [cstar]; linarith
    linarith
  have hiff : 0 < tstar ↔ a * C < R := by
    constructor
    · intro hpos
      by_contra hle; push Not at hle
      have hneg : (R - a * C) / (b * C) ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)
      have h0 : tstar = 0 := by simp only [tstar, max_eq_left hneg, min_eq_right hT.le]
      linarith
    · intro hlt
      have hpos : 0 < (R - a * C) / (b * C) := div_pos (by linarith) (by positivity)
      exact lt_min hT (lt_max_of_lt_right hpos)
  have hexit : R ≤ a * C → ystar = 0 := by
    intro hle
    have hneg : (R - a * C) / (b * C) ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)
    have ht : tstar = 0 := by simp only [tstar, max_eq_left hneg, min_eq_right hT.le]
    have hc : cstar = 0 := by simp only [cstar, ht]; ring
    funext ⟨d, g⟩; unfold ystar scalePlan; rw [ht, hc]; split_ifs <;> simp
  refine ⟨hmem, hopt, hiff, hexit, fun hlt => ?_⟩
  have htpos : 0 < tstar := hiff.2 hlt
  have hcpos : 0 < cstar := by dsimp only [cstar]; positivity
  have hval_pos : 0 < val p ystar := by
    let t1 : ℝ := min T ((R - a * C) / (2 * b * C))
    have ht10 : 0 < t1 := lt_min hT (div_pos (by linarith) (by positivity))
    have ht1T : t1 ≤ T := min_le_left _ _
    have ht1_bd : t1 ≤ (R - a * C) / (2 * b * C) := min_le_right _ _
    have h1 : t1 * (2 * b * C) ≤ R - a * C := (le_div_iff₀ (by positivity : 0 < 2 * b * C)).1 ht1_bd
    have hsq1 : t1 ^ 2 ≤ T ^ 2 := by nlinarith
    have hy1 : scalePlan d₀ kIn qOut (t1, a * t1 + (b / 2) * t1 ^ 2) ∈ scaleTech d₀ kIn qOut a b T :=
      ⟨(t1, a * t1 + (b / 2) * t1 ^ 2), ⟨ht10.le, ht1T, le_rfl, by dsimp only; nlinarith [ht10, ht1T, ha, hb, hsq1]⟩, rfl⟩
    have hv1 : 0 < val p (scalePlan d₀ kIn qOut (t1, a * t1 + (b / 2) * t1 ^ 2)) := by
      rw [val_scalePlan]
      have hfac : t1 * R - (a * t1 + (b / 2) * t1 ^ 2) * C
          = t1 * ((R - a * C) - (b / 2) * C * t1) := by ring
      rw [hfac]
      exact mul_pos ht10 (by nlinarith [ht10, hb, hC])
    exact lt_of_lt_of_le hv1 (hopt _ hy1)
  have hvd0 : vd p d₀ ystar = -(cstar * C) := by
    unfold vd ystar scalePlan C
    simp only [ite_true]
    rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl (fun g _ => by ring)
  have hvdD : ∀ d, d ≠ d₀ → 0 ≤ vd p d ystar := fun d hd => by
    unfold vd ystar scalePlan; simp only [hd, ite_false]
    exact Finset.sum_nonneg (fun g _ => mul_nonneg (hp (d, g)) (mul_nonneg ht0 (hq d g)))
  have hcall_pos : 0 < callV (fun d => vd p d ystar) := by
    unfold callV
    have hsingle : max (-vd p d₀ ystar) 0 ≤ ∑ d, max (-vd p d ystar) 0 :=
      Finset.single_le_sum (f := fun d => max (-vd p d ystar) 0) (fun _ _ => le_max_right _ _)
        (Finset.mem_univ d₀)
    have hpos0 : 0 < max (-vd p d₀ ystar) 0 := by rw [hvd0, neg_neg]; exact lt_max_of_lt_left (mul_pos hcpos hC)
    linarith
  have hret_gt : 1 < ret (fun d => vd p d ystar) := by
    have heq := return_equation (fun d => vd p d ystar) hcall_pos
    rw [sum_vd p ystar] at heq
    have hprod : 0 < (ret (fun d => vd p d ystar) - 1) * callV (fun d => vd p d ystar) := by linarith
    have hsub : 0 < ret (fun d => vd p d ystar) - 1 := pos_of_mul_pos_left hprod hcall_pos.le
    linarith
  exact ⟨hval_pos, hcall_pos, hret_gt⟩

end ScaleTech

/-! ### Part 2: Active 2-enterprise selective-entry witness inside Stage 846 -/

section SelectiveEntryWitness

/-- Smooth concave log utility on `ℝ` (`log(t + 1)` for `t ≥ 0`, `t` for `t < 0`). -/
def uLogE (t : ℝ) : ℝ := Real.log (max t 0 + 1) + min t 0

private lemma uLogE_eq_ite (t : ℝ) : uLogE t = if 0 ≤ t then Real.log (t + 1) else t := by
  unfold uLogE
  split_ifs with ht
  · rw [max_eq_left ht, min_eq_right ht, add_zero]
  · have hlt : t ≤ 0 := le_of_not_ge ht
    rw [max_eq_right hlt, min_eq_left hlt, zero_add, Real.log_one, zero_add]

private lemma uLogE_continuous : Continuous uLogE :=
  (((continuous_id.max continuous_const).add continuous_const).log
    (fun t => by dsimp only [Pi.add_apply, id_eq]; linarith [le_max_right t (0 : ℝ)])).add
    (continuous_id.min continuous_const)

private lemma uLogE_tangent {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    uLogE b ≤ uLogE a + (1 / (a + 1)) * (b - a) := by
  rw [uLogE_eq_ite, uLogE_eq_ite, ite_eq_left ha, ite_eq_left hb]
  have ha1 : 0 < a + 1 := by linarith
  have hb1 : 0 < b + 1 := by linarith
  have hlog := Real.log_le_sub_one_of_pos (div_pos hb1 ha1)
  rw [Real.log_div hb1.ne' ha1.ne'] at hlog
  have hrew : (b + 1) / (a + 1) - 1 = (1 / (a + 1)) * (b - a) := by field_simp [ha1.ne']; ring
  linarith

private lemma uLogE_concave : ConcaveOn ℝ Set.univ uLogE := by
  have htan : ∀ w z : ℝ, uLogE z ≤ uLogE w + (if 0 ≤ w then 1 / (w + 1) else 1) * (z - w) := by
    intro w z
    by_cases hw : 0 ≤ w
    · rw [ite_eq_left hw]
      by_cases hz : 0 ≤ z
      · exact uLogE_tangent hw hz
      · rw [uLogE_eq_ite, uLogE_eq_ite, ite_eq_left hw, ite_eq_right hz]
        have h5 := Real.log_le_sub_one_of_pos (div_pos one_pos (show 0 < w + 1 by linarith))
        rw [Real.log_div one_ne_zero (by linarith), Real.log_one, zero_sub] at h5
        have h6 : w / (w + 1) ≤ Real.log (w + 1) := by
          have : -(1 / (w + 1) - 1) = w / (w + 1) := by field_simp; ring
          linarith
        have h7 : 0 ≤ (-z) * (w / (w + 1)) := mul_nonneg (by linarith) (div_nonneg hw (by linarith))
        have h8 : Real.log (w + 1) + 1 / (w + 1) * (z - w) - z
            = (Real.log (w + 1) - w / (w + 1)) + (-z) * (w / (w + 1)) := by field_simp; ring
        linarith
    · rw [ite_eq_right hw]
      by_cases hz : 0 ≤ z
      · rw [uLogE_eq_ite, uLogE_eq_ite, ite_eq_right hw, ite_eq_left hz]
        linarith [Real.log_le_sub_one_of_pos (show 0 < z + 1 by linarith)]
      · rw [uLogE_eq_ite, uLogE_eq_ite, ite_eq_right hw, ite_eq_right hz]; linarith
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab => ?_⟩
  simp only [smul_eq_mul]
  set w := a * x + b * y
  set m := if 0 ≤ w then (1 : ℝ) / (w + 1) else 1
  have h1 := mul_le_mul_of_nonneg_left (htan w x) ha
  have h2 := mul_le_mul_of_nonneg_left (htan w y) hb
  have h3 : a * (uLogE w + m * (x - w)) + b * (uLogE w + m * (y - w)) = uLogE w := by
    have : a * (x - w) + b * (y - w) = 0 := by
      simp only [w]; linear_combination -(a * x + b * y) * hab
    linear_combination uLogE w * hab + m * this
  linarith

/-- Household utility `(4161 / 568) * uLogE x₀ + uLogE x₁` calibrating interior fund demand at `h = 2/7`. -/
def selU (_ : Bool) (x : Bool × Unit → ℝ) : ℝ :=
  (4161 / 568 : ℝ) * uLogE (x (false, ())) + uLogE (x (true, ()))

/-- **Two-enterprise selective-entry economy (`J = Bool`):**
enterprise `true` has low marginal cost `a = 1/2` and high output `4` (viable); enterprise `false`
has high marginal cost `a = 6` and output `1` (unviable). -/
def selectiveEntryEconomy : OwnershipEconomy Bool Bool Unit Bool Unit where
  d₀ := false
  U := selU
  U_cont := fun _ => (continuous_const.mul (uLogE_continuous.comp (continuous_apply (false, ())))).add
    (uLogE_continuous.comp (continuous_apply (true, ())))
  U_qc := fun _ => ConcaveOn.quasiconcaveOn ⟨convex_univ, fun x _ y _ a b ha hb hab => by
    have h0 := uLogE_concave.2 (Set.mem_univ (x (false, ()))) (Set.mem_univ (y (false, ()))) ha hb hab
    have h1 := uLogE_concave.2 (Set.mem_univ (x (true, ()))) (Set.mem_univ (y (true, ()))) ha hb hab
    simp only [selU, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at h0 h1 ⊢
    linarith⟩
  ω := fun _ s => if s.1 then 2 else 10
  ω_pos := fun _ ⟨d, _⟩ => by cases d <;> norm_num
  θ₀ := fun _ _ => 1 / 2
  θ₀_pos := fun _ _ => by norm_num
  θ₀_sum := fun _ => by simp only [Fintype.sum_bool]; norm_num
  Y := fun j => if j then
      scaleTech false (fun _ => 1) (fun d _ => if d then 4 else 0) (1 / 2) 1 1
    else
      scaleTech false (fun _ => 1) (fun d _ => if d then 1 else 0) 6 1 (1 / 2)
  Y_compact := fun j => by
    cases j
    · simp only [Bool.false_eq_true, ite_false]
      exact scaleTech_compact _ _ _ (by norm_num) (by norm_num) (by norm_num)
    · simp only [ite_true]
      exact scaleTech_compact _ _ _ (by norm_num) (by norm_num) (by norm_num)
  Y_convex := fun j => by
    cases j
    · simp only [Bool.false_eq_true, ite_false]; exact scaleTech_convex _ _ _ (by norm_num)
    · simp only [ite_true]; exact scaleTech_convex _ _ _ (by norm_num)
  Y_zero := fun j => by
    cases j
    · simp only [Bool.false_eq_true, ite_false]
      exact scaleTech_zero _ _ _ (by norm_num) (by norm_num) (by norm_num)
    · simp only [ite_true]
      exact scaleTech_zero _ _ _ (by norm_num) (by norm_num) (by norm_num)
  c₀ := fun j _ => if j then 1 else 25 / 8
  Y_call₀ := fun j y hy g => by
    cases j
    · simp only [Bool.false_eq_true, ite_false] at hy ⊢
      have h := scaleTech_call₀ false (fun _ => 1) (fun d _ => if d then 1 else 0) (fun _ => zero_le_one) hy g
      linarith
    · simp only [ite_true] at hy ⊢
      have h := scaleTech_call₀ false (fun _ => 1) (fun d _ => if d then 4 else 0) (fun _ => zero_le_one) hy g
      linarith
  funded₀ := fun _ _ => by simp only [Fintype.sum_bool]; norm_num
  Y_op := fun j y hy d hd => by
    cases j
    · simp only [Bool.false_eq_true, ite_false] at hy ⊢
      exact scaleTech_Y_op false (fun _ => 1) (fun d' _ => if d' then 1 else 0)
        (fun d' _ => by cases d' <;> norm_num) hy d hd
    · simp only [ite_true] at hy ⊢
      exact scaleTech_Y_op false (fun _ => 1) (fun d' _ => if d' then 4 else 0)
        (fun d' _ => by cases d' <;> norm_num) hy d hd
  K := fun _ => 2
  K_pos := fun _ => by norm_num
  αe := fun _ σ => 1 - σ
  βe := fun _ σ => σ / 2
  αe_cont := fun _ => continuous_const.sub continuous_id
  βe_cont := fun _ => continuous_id.div_const 2
  αe_cvx := fun _ => ⟨convex_Icc 0 1, fun _ _ _ _ _ _ _ _ h => by simp only [smul_eq_mul]; linarith⟩
  βe_cvx := fun _ => ⟨convex_Icc 0 1, fun _ _ _ _ _ _ _ _ _ => by simp only [smul_eq_mul]; linarith⟩
  αe_bounds := fun _ σ hσ => ⟨by linarith [hσ.2], by linarith [hσ.1]⟩
  βe_bounds := fun _ σ hσ => ⟨by linarith [hσ.1], by linarith [hσ.2]⟩
  Lhon := fun _ _ _ => 1 / 4
  Lfal := fun _ _ _ => 1 / 4
  Kstk := fun _ _ _ => 1 / 2
  Lhon_nonneg := fun _ _ _ => by norm_num
  Lfal_nonneg := fun _ _ _ => by norm_num
  Kstk_nonneg := fun _ _ _ => by norm_num
  ic_strict := fun _ _ _ _ => by norm_num
  cap_covers := fun _ => by
    have hfilt : Finset.univ.filter (fun d : Bool => d ≠ false) = {true} := by decide
    rw [hfilt]; norm_num
  γ := fun _ _ _ => 1 / 2
  γ_nonneg := fun _ _ _ => by norm_num
  γ_sum := fun _ _ => by simp only [Fintype.sum_bool]; norm_num
  M := 0
  M_nonneg := le_rfl
  Mh := 0
  Mh_nonneg := le_rfl

def pvSel : ((Bool × Unit) ⊕ Bool) → ℝ := fun k => match k with
  | Sum.inl (false, ()) => 1 / 2
  | Sum.inl (true, ()) => 1
  | Sum.inr true => 1 / 2
  | Sum.inr false => 0

def xSel : Bool → Bool × Unit → ℝ := fun _ s => if s.1 then 57 / 14 else 66 / 7
def hSel : Bool → Unit → ℝ := fun _ _ => 2 / 7
def ySel : Bool → Bool × Unit → ℝ := fun j s => if j then (if s.1 then 4 else -1) else 0
def uSel : Unit → FundPlan Bool Bool Unit :=
  fun _ => (fun j => if j then 7 / 4 else 0, fun d _ => if d then 1 / 4 else 0, 1)

/-- **Active selective-entry equilibrium witness:** inside a single Stage 846 integrated
equilibrium of `selectiveEntryEconomy`:
- enterprise `true` enters at full positive scale (`y true = (-1, 4)`), attracts 100% fund
  ownership at `v true = 1/2 > 0`, and earns gross return `ret = 8 > 1`;
- enterprise `false` exits cleanly (`y false = 0`, `v false = 0`, zero ownership acquired,
  zero capital called, zero default);
- voluntary contributions (`H = 4/7`), physical reserves (`R = 1/7`), strict IC evidence, and
  exact clearing hold simultaneously. -/
theorem selective_entry_witness :
    let z : EqTuple Bool Bool Unit Bool Unit := (pvSel, xSel, hSel, ySel, uSel)
    IsIntegratedEq selectiveEntryEconomy z ∧
    ySel false = 0 ∧
    0 < ySel true (true, ()) ∧
    0 < ve pvSel true ∧
    ve pvSel false = 0 ∧
    (∑ i : Bool, hSel i ()) * (uSel ()).1 true = 1 ∧
    (∑ i : Bool, hSel i ()) * (uSel ()).1 false = 0 ∧
    1 < ret (fun d => vd (pg pvSel) d (ySel true)) := by
  intro z
  have hlater : selectiveEntryEconomy.laterDates = {true} := by decide
  have hd0 : selectiveEntryEconomy.d₀ = false := rfl
  have hpv : pvSel ∈ PFin Bool Unit Bool false := by
    refine ⟨⟨fun k => ?_, ?_⟩, fun d hd => ⟨fun ⟨⟩ => ?_, ?_⟩⟩
    · rcases k with ⟨⟨⟩⟩ | j
      · simp [block0, pvSel]
      · cases j
        · simp [block0, pvSel]
        · simp only [block0, pvSel]; norm_num
    · rw [Fintype.sum_sum_type]; simp only [Fintype.sum_bool, Finset.univ_unique,
        Finset.sum_singleton, PUnit.default_eq_unit]; simp [block0, pvSel]; norm_num
    · cases d
      · exact absurd rfl hd
      · simp [blockD, pvSel]
    · cases d
      · exact absurd rfl hd
      · simp [blockD, pvSel]
  have hret : retrFin selectiveEntryEconomy.d₀ pvSel = pvSel := retrFin_fix false pvSel hpv
  have hvd0 : ∀ a : Bool × Unit → ℝ, vd (pg pvSel) false a = (1 / 2) * a (false, ()) := fun a => by
    simp [vd, pg, pvSel]
  have hvd1 : ∀ a : Bool × Unit → ℝ, vd (pg pvSel) true a = a (true, ()) := fun a => by
    simp [vd, pg, pvSel]
  have hval0 : ∀ a : Unit → ℝ, val (blockD pvSel false) a = (1 / 2) * a () := fun a => by
    simp [val, blockD, pvSel]
  have hval1 : ∀ a : Unit → ℝ, val (blockD pvSel true) a = a () := fun a => by
    simp [val, blockD, pvSel]
  have hp_nn : ∀ dg : Bool × Unit, 0 ≤ pg pvSel dg := fun dg => (PFin_nonneg hpv).1 dg
  have hCpos : 0 < ∑ g : Unit, pg pvSel (false, g) * (1 : ℝ) := by simp [pg, pvSel]
  have hopt_true := scaleTech_entry_exit_opt false (fun _ : Unit => (1 : ℝ))
    (fun d _ => if d then (4 : ℝ) else 0) (fun _ => zero_le_one)
    (fun d _ => by cases d <;> norm_num) (by norm_num : (0 : ℝ) < 1 / 2)
    (by norm_num : (0 : ℝ) < 1) (by norm_num : (0 : ℝ) < 1) (pg pvSel) hp_nn hCpos
  have hopt_false := scaleTech_entry_exit_opt false (fun _ : Unit => (1 : ℝ))
    (fun d _ => if d then (1 : ℝ) else 0) (fun _ => zero_le_one)
    (fun d _ => by cases d <;> norm_num) (by norm_num : (0 : ℝ) < 6)
    (by norm_num : (0 : ℝ) < 1) (by norm_num : (0 : ℝ) < 1 / 2) (pg pvSel) hp_nn hCpos
  have hy_true_eq : ySel true = scalePlan false (fun _ => 1) (fun d _ => if d then 4 else 0)
      (min 1 (max 0 ((4 - 1 / 2 * (1 / 2)) / (1 * (1 / 2)))),
        1 / 2 * min 1 (max 0 ((4 - 1 / 2 * (1 / 2)) / (1 * (1 / 2)))) +
        1 / 2 * min 1 (max 0 ((4 - 1 / 2 * (1 / 2)) / (1 * (1 / 2)))) ^ 2) := by
    have hmin : min (1 : ℝ) (max 0 ((4 - 1 / 2 * (1 / 2)) / (1 * (1 / 2)))) = 1 := by norm_num
    rw [hmin]
    funext ⟨d, ⟨⟩⟩
    cases d
    · simp only [ySel, scalePlan, ite_true]; norm_num
    · simp only [ySel, scalePlan, Bool.true_eq_false, ite_false, ite_true]; norm_num
  have hR_true : ∑ d ∈ Finset.univ.filter (fun d : Bool => d ≠ false),
      ∑ g : Unit, pg pvSel (d, g) * (if d then (4 : ℝ) else 0) = 4 := by
    have hf : Finset.univ.filter (fun d : Bool => d ≠ false) = {true} := by decide
    rw [hf]; simp [pg, pvSel]
  have hR_false : ∑ d ∈ Finset.univ.filter (fun d : Bool => d ≠ false),
      ∑ g : Unit, pg pvSel (d, g) * (if d then (1 : ℝ) else 0) = 1 := by
    have hf : Finset.univ.filter (fun d : Bool => d ≠ false) = {true} := by decide
    rw [hf]; simp [pg, pvSel]
  have hC_val : ∑ g : Unit, pg pvSel (false, g) * (1 : ℝ) = 1 / 2 := by simp [pg, pvSel]
  rw [hR_true, hC_val] at hopt_true
  rw [hR_false, hC_val] at hopt_false
  have hy_true_mem : ySel true ∈ selectiveEntryEconomy.Y true := by
    rw [hy_true_eq]; exact hopt_true.1
  have hy_true_opt : ∀ y' ∈ selectiveEntryEconomy.Y true, val (pg pvSel) y' ≤ val (pg pvSel) (ySel true) := by
    rw [hy_true_eq]; exact hopt_true.2.1
  have hy_false_zero : scalePlan false (fun _ : Unit => (1 : ℝ)) (fun d _ => if d then (1 : ℝ) else 0)
      (min (1 / 2) (max 0 ((1 - 6 * (1 / 2)) / (1 * (1 / 2)))),
        6 * min (1 / 2) (max 0 ((1 - 6 * (1 / 2)) / (1 * (1 / 2)))) +
        1 / 2 * min (1 / 2) (max 0 ((1 - 6 * (1 / 2)) / (1 * (1 / 2)))) ^ 2) = 0 :=
    hopt_false.2.2.2.1 (by norm_num)
  have hy_false_mem : ySel false ∈ selectiveEntryEconomy.Y false := by
    change (0 : Bool × Unit → ℝ) ∈ _; exact selectiveEntryEconomy.Y_zero false
  have hy_false_opt : ∀ y' ∈ selectiveEntryEconomy.Y false, val (pg pvSel) y' ≤ val (pg pvSel) (ySel false) := by
    intro y' hy'
    have h1 := hopt_false.2.1 y' hy'
    rw [hy_false_zero] at h1; exact h1
  -- Fund feasibility and optimality
  have hu_feas : uSel () ∈ selectiveEntryEconomy.fundFeas () pvSel := by
    refine ⟨fun j => by
        cases j
        · simp [uSel]
        · simp only [uSel, ite_true]; norm_num,
      fun d _ => by
        cases d
        · simp [uSel]
        · simp only [uSel, ite_true]; norm_num,
      fun _ => by rw [hd0]; simp [uSel], ⟨zero_le_one, le_rfl⟩, ?_, fun d hd => ?_, fun d hd => ?_⟩
    · rw [hlater]; simp only [Fintype.sum_bool, Finset.sum_singleton, Finset.univ_unique,
        PUnit.default_eq_unit]; simp [uSel, selectiveEntryEconomy]; norm_num
    · rw [hlater, Finset.mem_singleton] at hd; subst hd
      unfold OwnershipEconomy.icRes; rw [hret, hval1, hval1]
      change (1 - (1 : ℝ)) * (1 / 4 + 1 / 2) - 1 / 2 ≤ 0; norm_num
    · rw [hlater, Finset.mem_singleton] at hd; subst hd
      unfold OwnershipEconomy.resRes; rw [hret, hval1, hval1, hval1]
      change (1 / 4 : ℝ) + (1 - 1) * (1 / 4) - 1 / 4 ≤ 0; norm_num
  have hu_opt : ∀ u' ∈ selectiveEntryEconomy.fundFeas () pvSel,
      selectiveEntryEconomy.fundObj () pvSel ySel u' ≤ selectiveEntryEconomy.fundObj () pvSel ySel (uSel ()) := by
    intro u' hu'
    unfold OwnershipEconomy.fundObj
    rw [hret, hlater, hd0]
    simp only [Finset.sum_singleton, Fintype.sum_bool, hvd1, hval1, hval0]
    have hvt : ve pvSel true = 1 / 2 := rfl
    have hvf : ve pvSel false = 0 := rfl
    have hyt : ySel true (true, ()) = 4 := rfl
    have hyf : ySel false (true, ()) = 0 := rfl
    rw [hvt, hvf, hyt, hyf, max_eq_left (by norm_num : (0 : ℝ) ≤ 4), max_self]
    have hsc : u'.1 true + u'.1 false + u'.2.1 true () = 2 := by
      have hs := hu'.2.2.2.2.1; rw [hlater] at hs
      simpa [Fintype.sum_bool, selectiveEntryEconomy] using hs
    have hrr := hu'.2.2.2.2.2.2 true (by rw [hlater]; simp)
    unfold OwnershipEconomy.resRes at hrr; rw [hret, hval1, hval1, hval1] at hrr
    change (1 / 4 : ℝ) + (1 - u'.2.2) * (1 / 4) - u'.2.1 true () ≤ 0 at hrr
    have hαf0 : 0 ≤ u'.1 false := hu'.1 false
    have hσ1 : u'.2.2 ≤ 1 := hu'.2.2.2.1.2
    change (u'.1 true * 4 + u'.1 false * 0 + u'.2.1 true ())
        - (1 / 2 * u'.1 true + 0 * u'.1 false + 1 / 2 * u'.2.1 true ())
        + ((1 - u'.2.2 / 2) * (1 / 4) - (1 - u'.2.2) * (1 / 4))
      ≤ ((7 / 4 : ℝ) * 4 + 0 * 0 + 1 / 4) - (1 / 2 * (7 / 4) + 0 * 0 + 1 / 2 * (1 / 4))
        + ((1 - 1 / 2) * (1 / 4) - (1 - 1) * (1 / 4))
    linarith
  have hret_gt : 1 < ret (fun d => vd (pg pvSel) d (ySel true)) := by
    rw [hy_true_eq]; exact (hopt_true.2.2.2.2 (by norm_num)).2.2
  have hz_eq : IsIntegratedEq selectiveEntryEconomy (pvSel, xSel, hSel, ySel, uSel) := by
    refine ⟨hpv, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro j
      cases j
      · refine ⟨hy_false_mem, hy_false_opt, by simp [val, ySel], fun d _ => by simp [vd, ySel]⟩
      · refine ⟨hy_true_mem, hy_true_opt, ?_, fun d hd => ?_⟩
        · unfold val; rw [Fintype.sum_prod_type]; simp [pg, pvSel, ySel]; norm_num
        · cases d
          · exact absurd rfl hd
          · rw [hvd1]; simp [ySel]
    · intro ⟨⟩
      refine ⟨hu_feas, hu_opt, ?_⟩
      rw [hd0]
      simp only [Fintype.sum_bool, Finset.sum_singleton, hlater, hval0]
      change (1 / 2 * (7 / 4 : ℝ) + 0 * 0 + 1 / 2 * (1 / 4)) * (2 / 7)
          + (1 / 2 * (7 / 4) + 0 * 0 + 1 / 2 * (1 / 4)) * (2 / 7)
        = (1 / 2 * ((2 / 7 + 2 / 7) * (7 / 4)) + 0 * ((2 / 7 + 2 / 7) * 0))
          + 1 / 2 * ((2 / 7 + 2 / 7) * (1 / 4))
      norm_num
    · intro ⟨⟩ d hd
      cases d
      · exact absurd rfl hd
      · refine ⟨?_, ?_, ?_⟩
        · simp only [Fintype.sum_bool, hval1]
          change (2 / 7 + 2 / 7 : ℝ) * ((1 - 1 / 2) * (1 / 4) + (1 - 1) * (1 / 4))
              ≤ (2 / 7 + 2 / 7) * (1 / 4)
          norm_num
        · simp only [Fintype.sum_bool, hvd1, hval1]
          change 0 ≤ ((7 / 4 : ℝ) * 4 + 0 * 0) + (1 / 4 - (1 - 1 / 2) * (1 / 4) - (1 - 1) * (1 / 4))
          norm_num
        · unfold ClaimsIncentive.gain; rw [hval1, hval1]
          change (1 - (1 - (1 - (1 : ℝ)))) * (1 / 4) - (1 - (1 - 1)) * (1 / 2) ≤ 0; norm_num
    · intro i
      refine ⟨fun ⟨d, _⟩ => by cases d <;> simp [xSel] <;> norm_num,
        fun _ => by simp [hSel]; norm_num, ?_, ?_, ?_⟩
      · rw [hd0]
        simp only [Fintype.sum_bool, Finset.univ_unique, Finset.sum_singleton, PUnit.default_eq_unit,
          hlater, hvd0, hval0]
        change 1 / 2 * (66 / 7 : ℝ) + (1 / 2 * (7 / 4) + 0 * 0 + 1 / 2 * (1 / 4)) * (2 / 7)
          ≤ 1 / 2 * 10 + (1 / 2 * (1 / 2 + 1 / 2 * (-1)) + 1 / 2 * (0 + 1 / 2 * 0))
        norm_num
      · intro d hd; cases d
        · exact absurd rfl hd
        · simp only [Fintype.sum_bool, Finset.univ_unique, Finset.sum_singleton, PUnit.default_eq_unit,
            hvd1, hval1]
          change (57 / 14 : ℝ) ≤ 2 + ((2 / 7 + 2 / 7) * (1 / 2) * ((1 - 1 / 2) * (1 / 4))
            + (2 / 7) * (((7 / 4) * 4 + 0 * 0) + (1 / 4 - (1 - 1 / 2) * (1 / 4) - (1 - 1) * (1 / 4))))
          norm_num
      · intro x' h' hx'0 _ hb0 hbD
        have hb0' : (1 / 2 : ℝ) * x' (false, ()) + h' () ≤ 5 := by
          rw [hd0] at hb0
          simp only [Fintype.sum_bool, Finset.univ_unique, Finset.sum_singleton, PUnit.default_eq_unit,
            hlater, hvd0, hval0] at hb0
          change 1 / 2 * x' (false, ()) + (1 / 2 * (7 / 4 : ℝ) + 0 * 0 + 1 / 2 * (1 / 4)) * h' ()
            ≤ 1 / 2 * 10 + (1 / 2 * (1 / 2 + 1 / 2 * (-1)) + 1 / 2 * (0 + 1 / 2 * 0)) at hb0
          linarith
        have hb1' : x' (true, ()) ≤ 57 / 28 + (57 / 8 : ℝ) * h' () := by
          have hb1 := hbD true (by decide)
          simp only [Fintype.sum_bool, Finset.univ_unique, Finset.sum_singleton, PUnit.default_eq_unit,
            hvd1, hval1] at hb1
          change x' (true, ()) ≤ 2 + ((2 / 7 + 2 / 7 : ℝ) * (1 / 2) * ((1 - 1 / 2) * (1 / 4))
            + h' () * (((7 / 4) * 4 + 0 * 0) + (1 / 4 - (1 - 1 / 2) * (1 / 4) - (1 - 1) * (1 / 4)))) at hb1
          linarith
        have ht0 := uLogE_tangent (show (0 : ℝ) ≤ 66 / 7 by norm_num) (hx'0 (false, ()))
        have ht1 := uLogE_tangent (show (0 : ℝ) ≤ 57 / 14 by norm_num) (hx'0 (true, ()))
        change (4161 / 568 : ℝ) * uLogE (x' (false, ())) + uLogE (x' (true, ()))
          ≤ (4161 / 568 : ℝ) * uLogE (66 / 7) + uLogE (57 / 14)
        linarith
    · intro ⟨⟩; rw [hd0]
      simp only [Fintype.sum_bool, Finset.univ_unique, Finset.sum_singleton, PUnit.default_eq_unit, hlater]
      change (66 / 7 + 66 / 7 : ℝ) + (2 / 7 + 2 / 7) * (1 / 4) ≤ (10 + 10) + (-1 + 0)
      norm_num
    · intro j
      cases j <;> simp only [Fintype.sum_bool, Finset.univ_unique, Finset.sum_singleton, PUnit.default_eq_unit]
      · change (2 / 7 + 2 / 7 : ℝ) * 0 ≤ 1; norm_num
      · change (2 / 7 + 2 / 7 : ℝ) * (7 / 4) ≤ 1; norm_num
    · intro d hd ⟨⟩; cases d
      · exact absurd rfl hd
      · simp only [Fintype.sum_bool, Finset.univ_unique, Finset.sum_singleton, PUnit.default_eq_unit]
        change (57 / 14 + 57 / 14 : ℝ) ≤ (2 + 2) + (4 + 0) + (2 / 7 + 2 / 7) * (1 / 4)
        norm_num
  refine ⟨hz_eq, rfl, by simp [ySel], by simp [ve, pvSel], rfl, ?_, ?_, hret_gt⟩
  · simp only [Fintype.sum_bool]; change (2 / 7 + 2 / 7 : ℝ) * (7 / 4) = 1; norm_num
  · simp only [Fintype.sum_bool]; change (2 / 7 + 2 / 7 : ℝ) * 0 = 0; norm_num

end SelectiveEntryWitness

/-! ### Part 3: Non-convex fixed-cost entry threshold and non-existence counterexample -/

section NonConvexBoundary

/-- Discrete fixed-cost production set: either exit (`0`) or pay fixed setup cost `F > 0` plus
marginal cost `a * t` (`t ∈ [0, T]`) for output `t * qOut`. -/
def fixedCostSet {D G : Type*} [DecidableEq D] (d₀ : D) (kIn : G → ℝ) (qOut : D → G → ℝ)
    (F a T : ℝ) : Set (D × G → ℝ) :=
  {0} ∪ {y | ∃ t ∈ Set.Icc 0 T, y = scalePlan d₀ kIn qOut (t, F + a * t)}

/-- **Exact fixed-cost entry condition:** positive-scale entry strictly beats exit `0` at prices
`p` (`C > 0`) if and only if total variable margin `(R − a * C) * T` strictly exceeds fixed setup
cost `F * C`. -/
theorem fixed_cost_entry_iff {D G : Type*} [Fintype D] [Fintype G] [DecidableEq D]
    (d₀ : D) (kIn : G → ℝ) (qOut : D → G → ℝ) {F a T : ℝ} (hF : 0 < F) (hT : 0 < T)
    (p : D × G → ℝ) (hC : 0 < ∑ g, p (d₀, g) * kIn g) :
    let C := ∑ g, p (d₀, g) * kIn g
    let R := ∑ d ∈ Finset.univ.filter (· ≠ d₀), ∑ g, p (d, g) * qOut d g
    (∃ y ∈ fixedCostSet d₀ kIn qOut F a T, 0 < val p y) ↔ F * C < (R - a * C) * T := by
  intro C R
  constructor
  · rintro ⟨y, hy, hpos⟩
    rcases hy with rfl | ⟨t, ht, rfl⟩
    · simp [val] at hpos
    · rw [val_scalePlan] at hpos
      have h1 : F * C < t * (R - a * C) := by linarith
      have hRa : 0 < R - a * C := by
        by_contra hle; push Not at hle
        have : t * (R - a * C) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos ht.1 hle
        nlinarith [mul_pos hF hC]
      nlinarith [ht.2]
  · intro hlt
    refine ⟨scalePlan d₀ kIn qOut (T, F + a * T), Or.inr ⟨T, ⟨hT.le, le_rfl⟩, rfl⟩, ?_⟩
    rw [val_scalePlan]; linarith

/-- **Proved limit (non-convex fixed-cost non-existence):** with indivisible fixed setup cost
`Y = {0, (-2, 2)}`, endowment `(4, 1)`, and smooth strictly concave utility `uLogE x₀ + uLogE x₁`,
**no** price-taking competitive equilibrium `(p₀, p₁)` (`p₀ > 0, p₁ > 0`) exists. -/
theorem fixed_cost_nonexistence :
    ¬ ∃ (p₀ p₁ x₀ x₁ y₀ y₁ : ℝ),
      0 < p₀ ∧ 0 < p₁ ∧
      ((y₀ = 0 ∧ y₁ = 0) ∨ (y₀ = -2 ∧ y₁ = 2)) ∧
      (0 ≤ p₀ * y₀ + p₁ * y₁ ∧ p₀ * (-2) + p₁ * 2 ≤ p₀ * y₀ + p₁ * y₁) ∧
      (0 ≤ x₀ ∧ 0 ≤ x₁) ∧
      (x₀ = 4 + y₀ ∧ x₁ = 1 + y₁) ∧
      (∀ x₀' x₁' : ℝ, 0 ≤ x₀' → 0 ≤ x₁' →
        p₀ * x₀' + p₁ * x₁' ≤ p₀ * (4 + y₀) + p₁ * (1 + y₁) →
        uLogE x₀' + uLogE x₁' ≤ uLogE x₀ + uLogE x₁) := by
  rintro ⟨p₀, p₁, x₀, x₁, y₀, y₁, hp₀, hp₁, hy, hyopt, -, ⟨rfl, rfl⟩, hopt⟩
  rcases lt_trichotomy p₀ p₁ with hlt | heq | hgt
  · -- Case p₀ < p₁: firm strictly prefers (-2, 2), so supply = (2, 3), beaten by (5/2, 5/2)
    have hact : y₀ = -2 ∧ y₁ = 2 := by
      rcases hy with ⟨rfl, rfl⟩ | h
      · linarith [hyopt.2]
      · exact h
    rw [hact.1, hact.2] at hopt
    have hbud : p₀ * (5 / 2) + p₁ * (5 / 2) ≤ p₀ * (4 + -2) + p₁ * (1 + 2) := by linarith
    have hle := hopt (5 / 2) (5 / 2) (by norm_num) (by norm_num) hbud
    unfold uLogE at hle
    norm_num at hle
    have hmul : Real.log (7 / 2) + Real.log (7 / 2) = Real.log (49 / 4) := by
      rw [← Real.log_mul (by norm_num) (by norm_num)]; norm_num
    have hmul2 : Real.log 3 + Real.log 4 = Real.log 12 := by
      rw [← Real.log_mul (by norm_num) (by norm_num)]; norm_num
    have hstrict : Real.log 12 < Real.log (49 / 4) := Real.log_lt_log (by norm_num) (by norm_num)
    linarith
  · -- Case p₀ = p₁: whether supply is (4, 1) or (2, 3), (5/2, 5/2) has identical cost and higher utility
    subst heq
    rcases hy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · have hle := hopt (5 / 2) (5 / 2) (by norm_num) (by norm_num) (by linarith)
      unfold uLogE at hle; norm_num at hle
      have h1 : Real.log (7 / 2) + Real.log (7 / 2) = Real.log (49 / 4) := by
        rw [← Real.log_mul (by norm_num) (by norm_num)]; norm_num
      have h2 : Real.log 5 + Real.log 2 = Real.log 10 := by
        rw [← Real.log_mul (by norm_num) (by norm_num)]; norm_num
      have h3 : Real.log 10 < Real.log (49 / 4) := Real.log_lt_log (by norm_num) (by norm_num)
      linarith
    · have hle := hopt (5 / 2) (5 / 2) (by norm_num) (by norm_num) (by linarith)
      unfold uLogE at hle; norm_num at hle
      have h1 : Real.log (7 / 2) + Real.log (7 / 2) = Real.log (49 / 4) := by
        rw [← Real.log_mul (by norm_num) (by norm_num)]; norm_num
      have h2 : Real.log 3 + Real.log 4 = Real.log 12 := by
        rw [← Real.log_mul (by norm_num) (by norm_num)]; norm_num
      have h3 : Real.log 12 < Real.log (49 / 4) := Real.log_lt_log (by norm_num) (by norm_num)
      linarith
  · -- Case p₁ < p₀: firm strictly prefers (0, 0), so supply = (4, 1), beaten by (7/2, 3/2)
    have hex : y₀ = 0 ∧ y₁ = 0 := by
      rcases hy with h | ⟨rfl, rfl⟩
      · exact h
      · linarith [hyopt.1]
    rw [hex.1, hex.2] at hopt
    have hbud : p₀ * (7 / 2) + p₁ * (3 / 2) ≤ p₀ * (4 + 0) + p₁ * (1 + 0) := by linarith
    have hle := hopt (7 / 2) (3 / 2) (by norm_num) (by norm_num) hbud
    unfold uLogE at hle; norm_num at hle
    have h1 : Real.log (9 / 2) + Real.log (5 / 2) = Real.log (45 / 4) := by
      rw [← Real.log_mul (by norm_num) (by norm_num)]; norm_num
    have h2 : Real.log 5 + Real.log 2 = Real.log 10 := by
      rw [← Real.log_mul (by norm_num) (by norm_num)]; norm_num
    have h3 : Real.log 10 < Real.log (45 / 4) := Real.log_lt_log (by norm_num) (by norm_num)
    linarith

end NonConvexBoundary

end EndogenousEntryScale

#print axioms EndogenousEntryScale.scaleTech_compact
#print axioms EndogenousEntryScale.scaleTech_convex
#print axioms EndogenousEntryScale.scaleTech_zero
#print axioms EndogenousEntryScale.scaleTech_Y_op
#print axioms EndogenousEntryScale.scaleTech_entry_exit_opt
#print axioms EndogenousEntryScale.selective_entry_witness
#print axioms EndogenousEntryScale.fixed_cost_entry_iff
#print axioms EndogenousEntryScale.fixed_cost_nonexistence
