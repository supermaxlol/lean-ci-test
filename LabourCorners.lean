/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import Mathlib
import LabourEquilibrium

/-!
# Who works at the equilibrium wage, and how the equilibrium moves with capital (Stage 1007)

Setting of Stage 1006: household types `i` with mass `μ i ≥ 0`, leisure weight `φ i > 0` and
non-labour income `m i ≥ 0`, output `A K^α L^(1-α)`, and one type `i0` with `m i0 = 0` and
`μ i0 > 0`. Stage 1006 proved that for every `K > 0` exactly one `L > 0` clears the labour market
(`LabourEquilibrium.exists_unique_equilibrium`). That uniqueness is not proved again here.

Here `Leq K` names that clearing labour and `weq K = wage(K, Leq K)` the clearing wage.

**Corners.**

* `idle_iff`: type `i` works zero hours at the equilibrium exactly when `weq K ≤ φ i m i`.
* `works_iff`: type `i` works positive hours exactly when `φ i m i < weq K`.
* `interior_iff`: every type works exactly when `φ i m i < weq K` for all `i`.
* `wage_only_works`: a type with no non-labour income always works.
* `Leq_formula`: `Leq K = Σ_{i : φ i m i < weq K} μ i ℓ*_i(weq K)`. Only the working types count,
  each with its interior hours.

**How the equilibrium moves with `K`** (incomes `m i` held fixed).

* `Leq_mono`: more capital never lowers equilibrium labour.
* `weq_strictMono`: more capital strictly raises the equilibrium wage.
* `works_mono`: a type that works at `K` still works at every larger `K`. The set of idle types
  shrinks as capital grows.
* `ratio_strictMono`: capital per unit of labour `K / Leq K` rises strictly with `K`.
* `Leq_continuousOn`, `weq_continuousOn`: both are continuous on `(0, ∞)`.

The continuity proof uses only that `L ↦ Lsup(wage(K, L)) - L` is strictly decreasing and that
it is continuous in `K` for fixed `L`. No joint continuity is needed.

Status: **PROVED** (within the setting of Stage 1006, where incomes `m i` are given numbers).

**Not claimed here.** Anything when incomes depend on `K` or `L` (for example a capital holder
whose income is `(rent - δ) K`). Then the comparative statics can change sign. Existence when no
type has zero income (Stage 1006 leaves that open too).
-/

noncomputable section
open scoped BigOperators
open Set Filter Topology

namespace LabourCorners
open LabourChoice LabourAllTypes LabourAggregate FactorPrices LabourEquilibrium

variable {I : Type*} [Fintype I]

/-- The standing assumptions of Stage 1006. -/
structure Hyp (μ m φ : I → ℝ) (A α : ℝ) (i0 : I) : Prop where
  hμ : ∀ i, 0 ≤ μ i
  hm : ∀ i, 0 ≤ m i
  hφ : ∀ i, 0 < φ i
  hα : 0 < α
  hα1 : α < 1
  hA : 0 < A
  hm0 : m i0 = 0
  hμ0 : 0 < μ i0

open Classical in
/-- Equilibrium labour at capital `K` (the unique positive clearing level of Stage 1006). -/
def Leq (μ m φ : I → ℝ) (A α K : ℝ) : ℝ :=
  if h : ∃ L, 0 < L ∧ L = Lsup μ m φ (wage A α K L) then h.choose else 0

/-- The equilibrium wage at capital `K`. -/
def weq (μ m φ : I → ℝ) (A α K : ℝ) : ℝ := wage A α K (Leq μ m φ A α K)

/-- The lower bound for labour supplied by the wage-only type `i0`. -/
def lo (μ φ : I → ℝ) (i0 : I) : ℝ := μ i0 / (1 + φ i0)

variable {μ m φ : I → ℝ} {A α : ℝ} {i0 : I}

omit [Fintype I] in
theorem lo_pos (H : Hyp μ m φ A α i0) : 0 < lo μ φ i0 :=
  div_pos H.hμ0 (by linarith [H.hφ i0])

theorem Leq_spec (H : Hyp μ m φ A α i0) {K : ℝ} (hK : 0 < K) :
    0 < Leq μ m φ A α K ∧ Leq μ m φ A α K = Lsup μ m φ (wage A α K (Leq μ m φ A α K)) := by
  have hex : ∃ L, 0 < L ∧ L = Lsup μ m φ (wage A α K L) := by
    obtain ⟨L, hL1, -, hL⟩ :=
      exists_equilibrium μ m φ A α K H.hμ H.hm H.hφ H.hα H.hα1 H.hA hK i0 H.hm0 H.hμ0
    exact ⟨L, lt_of_lt_of_le (lo_pos H) hL1, hL⟩
  have e : Leq μ m φ A α K = hex.choose := by
    unfold Leq
    split_ifs
    rfl
  rw [e]
  exact hex.choose_spec

/-- Any positive clearing level of labour is `Leq K` (Stage 1006 uniqueness). -/
theorem Leq_eq (H : Hyp μ m φ A α i0) {K L : ℝ} (hK : 0 < K) (hL : 0 < L)
    (he : L = Lsup μ m φ (wage A α K L)) : L = Leq μ m φ A α K := by
  obtain ⟨h1, h2⟩ := Leq_spec H hK
  exact equilibrium_unique μ m φ A α K H.hμ H.hm H.hφ H.hα H.hα1 H.hA hK L _ hL h1 he h2

theorem weq_pos (H : Hyp μ m φ A α i0) {K : ℝ} (hK : 0 < K) : 0 < weq μ m φ A α K :=
  (prices_pos A α K _ H.hα H.hα1 H.hA hK (Leq_spec H hK).1).1

theorem Leq_bounds (H : Hyp μ m φ A α i0) {K : ℝ} (hK : 0 < K) :
    lo μ φ i0 ≤ Leq μ m φ A α K ∧ Leq μ m φ A α K ≤ ∑ i, μ i := by
  obtain ⟨hpos, he⟩ := Leq_spec H hK
  have hw := weq_pos H hK
  constructor
  · exact le_of_le_of_eq (Lsup_ge_wage_only μ m φ H.hμ H.hm H.hφ hw i0 H.hm0) he.symm
  · exact le_of_eq_of_le he (Lsup_bounds μ m φ H.hμ H.hm H.hφ hw).2

/-! ## Corner conditions -/

theorem works_iff (H : Hyp μ m φ A α i0) {K : ℝ} (hK : 0 < K) (i : I) :
    0 < lopt (weq μ m φ A α K) (m i) (φ i) ↔ φ i * m i < weq μ m φ A α K :=
  LabourAllTypes.works_iff (weq_pos H hK) (H.hφ i)

theorem idle_iff (H : Hyp μ m φ A α i0) {K : ℝ} (hK : 0 < K) (i : I) :
    lopt (weq μ m φ A α K) (m i) (φ i) = 0 ↔ weq μ m φ A α K ≤ φ i * m i := by
  have h0 := (lopt_mem (weq_pos H hK) (H.hm i) (H.hφ i)).1
  have hw := LabourCorners.works_iff H hK i
  constructor
  · intro h
    by_contra hc
    have := hw.mpr (lt_of_not_ge hc)
    linarith
  · intro h
    by_contra hc
    have := hw.mp (lt_of_le_of_ne h0 (Ne.symm hc))
    linarith

theorem interior_iff (H : Hyp μ m φ A α i0) {K : ℝ} (hK : 0 < K) :
    (∀ i, 0 < lopt (weq μ m φ A α K) (m i) (φ i)) ↔ ∀ i, φ i * m i < weq μ m φ A α K :=
  forall_congr' fun i => LabourCorners.works_iff H hK i

theorem wage_only_works (H : Hyp μ m φ A α i0) {K : ℝ} (hK : 0 < K) (i : I) (hi : m i = 0) :
    0 < lopt (weq μ m φ A α K) (m i) (φ i) := by
  rw [LabourCorners.works_iff H hK i, hi, mul_zero]
  exact weq_pos H hK

omit [Fintype I] in
theorem lopt_eq_ite (H : Hyp μ m φ A α i0) {w : ℝ} (hw : 0 < w) (i : I) :
    lopt w (m i) (φ i) = if φ i * m i < w then lstar w (m i) (φ i) else 0 := by
  split_ifs with h
  · exact lopt_interior hw (H.hm i) (H.hφ i) h.le
  · exact lopt_corner hw (H.hφ i) (le_of_not_gt h)

/-- Equilibrium labour counts only the working types, each at its interior hours. -/
theorem Leq_formula (H : Hyp μ m φ A α i0) {K : ℝ} (hK : 0 < K) :
    Leq μ m φ A α K = ∑ i ∈ Finset.univ.filter (fun i => φ i * m i < weq μ m φ A α K),
      μ i * lstar (weq μ m φ A α K) (m i) (φ i) := by
  have hw := weq_pos H hK
  rw [Finset.sum_filter]
  refine (Leq_spec H hK).2.trans ?_
  unfold Lsup
  refine Finset.sum_congr rfl fun i _ => ?_
  show μ i * lopt (weq μ m φ A α K) (m i) (φ i) = _
  rw [lopt_eq_ite H hw i]
  split_ifs <;> ring

/-! ## Comparative statics in capital -/

theorem supply_antitone (H : Hyp μ m φ A α i0) {K x y : ℝ} (hK : 0 < K) (hx : 0 < x)
    (hxy : x ≤ y) : Lsup μ m φ (wage A α K y) ≤ Lsup μ m φ (wage A α K x) := by
  have hy : 0 < y := lt_of_lt_of_le hx hxy
  have hwx := (prices_pos A α K x H.hα H.hα1 H.hA hK hx).1
  have hwy := (prices_pos A α K y H.hα H.hα1 H.hA hK hy).1
  have hle : wage A α K y ≤ wage A α K x :=
    (wage_strictAntiOn_L A α K H.hα H.hα1 H.hA hK).antitoneOn hx hy hxy
  exact Lsup_monotone μ m φ H.hμ H.hm H.hφ hwy hwx hle

theorem Leq_mono (H : Hyp μ m φ A α i0) {K₁ K₂ : ℝ} (h₁ : 0 < K₁) (h12 : K₁ ≤ K₂) :
    Leq μ m φ A α K₁ ≤ Leq μ m φ A α K₂ := by
  have h₂ : 0 < K₂ := lt_of_lt_of_le h₁ h12
  obtain ⟨p1, e1⟩ := Leq_spec H h₁
  obtain ⟨p2, e2⟩ := Leq_spec H h₂
  by_contra hc
  have hlt : Leq μ m φ A α K₂ < Leq μ m φ A α K₁ := lt_of_not_ge hc
  have hw1 : wage A α K₁ (Leq μ m φ A α K₁) ≤ wage A α K₂ (Leq μ m φ A α K₂) := by
    have a1 : wage A α K₁ (Leq μ m φ A α K₁) ≤ wage A α K₁ (Leq μ m φ A α K₂) :=
      (wage_strictAntiOn_L A α K₁ H.hα H.hα1 H.hA h₁).antitoneOn p2 p1 hlt.le
    have a2 : wage A α K₁ (Leq μ m φ A α K₂) ≤ wage A α K₂ (Leq μ m φ A α K₂) :=
      (wage_strictMonoOn_K A α _ H.hα H.hα1 H.hA p2).monotoneOn h₁ h₂ h12
    exact a1.trans a2
  have := Lsup_monotone μ m φ H.hμ H.hm H.hφ
    (prices_pos A α K₁ _ H.hα H.hα1 H.hA h₁ p1).1 (prices_pos A α K₂ _ H.hα H.hα1 H.hA h₂ p2).1
    hw1
  rw [← e1, ← e2] at this
  linarith

theorem weq_strictMono (H : Hyp μ m φ A α i0) {K₁ K₂ : ℝ} (h₁ : 0 < K₁) (h12 : K₁ < K₂) :
    weq μ m φ A α K₁ < weq μ m φ A α K₂ := by
  have h₂ : 0 < K₂ := lt_trans h₁ h12
  obtain ⟨p1, e1⟩ := Leq_spec H h₁
  obtain ⟨p2, e2⟩ := Leq_spec H h₂
  by_contra hc
  have hle : weq μ m φ A α K₂ ≤ weq μ m φ A α K₁ := le_of_not_gt hc
  have hs := Lsup_monotone μ m φ H.hμ H.hm H.hφ (weq_pos H h₂) (weq_pos H h₁) hle
  unfold weq at hs
  rw [← e1, ← e2] at hs
  have hm12 := Leq_mono H h₁ h12.le
  have heq : Leq μ m φ A α K₁ = Leq μ m φ A α K₂ := le_antisymm hm12 hs
  have hlt : wage A α K₁ (Leq μ m φ A α K₁) < wage A α K₂ (Leq μ m φ A α K₁) :=
    wage_strictMonoOn_K A α _ H.hα H.hα1 H.hA p1 h₁ h₂ h12
  unfold weq at hle
  rw [← heq] at hle
  linarith

theorem works_mono (H : Hyp μ m φ A α i0) {K₁ K₂ : ℝ} (h₁ : 0 < K₁) (h12 : K₁ ≤ K₂) (i : I)
    (hw : 0 < lopt (weq μ m φ A α K₁) (m i) (φ i)) :
    0 < lopt (weq μ m φ A α K₂) (m i) (φ i) := by
  have h₂ : 0 < K₂ := lt_of_lt_of_le h₁ h12
  rw [LabourCorners.works_iff H h₁] at hw
  rw [LabourCorners.works_iff H h₂]
  rcases h12.lt_or_eq with h | h
  · exact lt_trans hw (weq_strictMono H h₁ h)
  · rw [← h]
    exact hw

/-- The wage depends on `K` and `L` only through `K / L`. -/
theorem wage_ratio (A α K L : ℝ) (hK : 0 < K) (hL : 0 < L) :
    wage A α K L = wage A α (K / L) 1 := by
  have h := (homogeneous A α K L L⁻¹ (inv_pos.mpr hL) hK hL).1
  rw [inv_mul_cancel₀ hL.ne', inv_mul_eq_div] at h
  exact h.symm

theorem ratio_strictMono (H : Hyp μ m φ A α i0) {K₁ K₂ : ℝ} (h₁ : 0 < K₁) (h12 : K₁ < K₂) :
    K₁ / Leq μ m φ A α K₁ < K₂ / Leq μ m φ A α K₂ := by
  have h₂ : 0 < K₂ := lt_trans h₁ h12
  have p1 := (Leq_spec H h₁).1
  have p2 := (Leq_spec H h₂).1
  by_contra hc
  have hle : K₂ / Leq μ m φ A α K₂ ≤ K₁ / Leq μ m φ A α K₁ := le_of_not_gt hc
  have hw : weq μ m φ A α K₂ ≤ weq μ m φ A α K₁ := by
    unfold weq
    rw [wage_ratio A α K₁ _ h₁ p1, wage_ratio A α K₂ _ h₂ p2]
    exact (wage_strictMonoOn_K A α 1 H.hα H.hα1 H.hA one_pos).monotoneOn (div_pos h₂ p2)
      (div_pos h₁ p1) hle
  have := weq_strictMono H h₁ h12
  linarith

/-! ## Continuity in capital -/

theorem wage_continuousAt_K (A α L K : ℝ) (hK : 0 < K) :
    ContinuousAt (fun x => wage A α x L) K := by
  unfold wage
  exact (continuousAt_const.mul (Real.continuousAt_rpow_const K α (Or.inl hK.ne'))).mul
    continuousAt_const

theorem Leq_continuousAt (H : Hyp μ m φ A α i0) {K₀ : ℝ} (h₀ : 0 < K₀) :
    ContinuousAt (Leq μ m φ A α) K₀ := by
  rw [ContinuousAt, Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨p0, e0⟩ := Leq_spec H h₀
  set L₀ := Leq μ m φ A α K₀ with hL₀
  set e := min (ε / 2) (L₀ / 2) with he
  have he0 : 0 < e := lt_min (by linarith) (by linarith)
  have heε : e < ε := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have heL : e < L₀ := lt_of_le_of_lt (min_le_right _ _) (by linarith)
  set a := L₀ - e with ha
  set b := L₀ + e with hb
  have ha0 : 0 < a := by linarith
  -- the gap `F K L = Lsup(wage(K, L)) - L`
  have hFa : 0 < Lsup μ m φ (wage A α K₀ a) - a := by
    have := supply_antitone H h₀ ha0 (by linarith : a ≤ L₀)
    rw [← e0] at this
    linarith
  have hFb : Lsup μ m φ (wage A α K₀ b) - b < 0 := by
    have := supply_antitone H h₀ p0 (by linarith : L₀ ≤ b)
    rw [← e0] at this
    linarith
  have hcont : ∀ L, 0 < L →
      ContinuousAt (fun K => Lsup μ m φ (wage A α K L) - L) K₀ := by
    intro L hL
    have hw := (prices_pos A α K₀ L H.hα H.hα1 H.hA h₀ hL).1
    have hS : ContinuousAt (Lsup μ m φ) (wage A α K₀ L) :=
      (Lsup_continuousOn μ m φ H.hφ).continuousAt (Ioi_mem_nhds hw)
    exact (ContinuousAt.comp (g := Lsup μ m φ) (f := fun x => wage A α x L) hS
      (wage_continuousAt_K A α L K₀ h₀)).sub continuousAt_const
  have ev1 : ∀ᶠ K in 𝓝 K₀, 0 < Lsup μ m φ (wage A α K a) - a :=
    (hcont a ha0).eventually (lt_mem_nhds hFa)
  have ev2 : ∀ᶠ K in 𝓝 K₀, Lsup μ m φ (wage A α K b) - b < 0 :=
    (hcont b (by linarith)).eventually (gt_mem_nhds hFb)
  have ev3 : ∀ᶠ K in 𝓝 K₀, 0 < K := Ioi_mem_nhds h₀
  filter_upwards [ev1, ev2, ev3] with K hK1 hK2 hK3
  obtain ⟨pK, eK⟩ := Leq_spec H hK3
  have hlo : a < Leq μ m φ A α K := by
    by_contra hc
    have := supply_antitone H hK3 pK (le_of_not_gt hc)
    rw [← eK] at this
    linarith
  have hhi : Leq μ m φ A α K < b := by
    by_contra hc
    have := supply_antitone H hK3 (by linarith) (le_of_not_gt hc)
    rw [← eK] at this
    linarith
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

theorem Leq_continuousOn (H : Hyp μ m φ A α i0) : ContinuousOn (Leq μ m φ A α) (Ioi 0) :=
  fun _ hK => (Leq_continuousAt H (Set.mem_Ioi.mp hK)).continuousWithinAt

theorem weq_continuousAt (H : Hyp μ m φ A α i0) {K : ℝ} (hK : 0 < K) :
    ContinuousAt (weq μ m φ A α) K := by
  have hL := Leq_continuousAt H hK
  have p := (Leq_spec H hK).1
  show ContinuousAt (fun x => (1 - α) * A * x ^ α * Leq μ m φ A α x ^ (-α)) K
  exact (continuousAt_const.mul (Real.continuousAt_rpow_const K α (Or.inl hK.ne'))).mul
    (hL.rpow_const (Or.inl p.ne'))

theorem weq_continuousOn (H : Hyp μ m φ A α i0) : ContinuousOn (weq μ m φ A α) (Ioi 0) :=
  fun _ hK => (weq_continuousAt H (Set.mem_Ioi.mp hK)).continuousWithinAt

end LabourCorners

#print axioms LabourCorners.lo_pos
#print axioms LabourCorners.Leq_spec
#print axioms LabourCorners.Leq_eq
#print axioms LabourCorners.weq_pos
#print axioms LabourCorners.Leq_bounds
#print axioms LabourCorners.works_iff
#print axioms LabourCorners.idle_iff
#print axioms LabourCorners.interior_iff
#print axioms LabourCorners.wage_only_works
#print axioms LabourCorners.lopt_eq_ite
#print axioms LabourCorners.Leq_formula
#print axioms LabourCorners.supply_antitone
#print axioms LabourCorners.Leq_mono
#print axioms LabourCorners.weq_strictMono
#print axioms LabourCorners.works_mono
#print axioms LabourCorners.wage_ratio
#print axioms LabourCorners.ratio_strictMono
#print axioms LabourCorners.wage_continuousAt_K
#print axioms LabourCorners.Leq_continuousAt
#print axioms LabourCorners.Leq_continuousOn
#print axioms LabourCorners.weq_continuousAt
#print axioms LabourCorners.weq_continuousOn
