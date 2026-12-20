/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import Mathlib
import InfiniteEquilibrium

/-!
# Balanced growth in the integrated economy (Stage 1022)

Setting of Stage 1021, with **labour-augmenting technology** `E_t = (1 + g)^t` (`tech g t`),
`1 + g > 0`. Output at date `t` is `A K_t^α (E_t L_t)^(1-α)`; equivalently total factor
productivity `A (1 + g)^((1-α) t)`. Non-labour incomes in the hours decision grow with technology,
`m_{i,t} = E_t m_i`. (Without this the income effect of the fixed `m_i` fades as wages grow, and
hours are not stationary; see "Not claimed".)

**Definition** (`GrowthEq`). As Stage 1021's `InfEq`, at every date `t`, with hours chosen at
the wage `w_t` and income `E_t m_i + w_t ℓ_{t,i}`, `w_t = ∂Y/∂L = E_t · wage(K_t, E_t L_t)`,
`r_t = rent(K_t, E_t L_t)`, `K_{t+1} = s Y_t + (1 - δ) K_t`, `γ_t` financing investment at the
unit price (the `issue` field is the equation `Finances δ K_t I_t γ_t`;
`GrowthEq.issue_eq_issueRate` recovers `γ_t = issueRate …` when `δ < 1`), and shares following
the many-saver map.

**Detrending.** Write `k_t = K_t / E_t` and `ŵ_t = w_t / E_t`.

* `output_scale`, `output_eff`, `wage_eff`, `rent_eff`, `intra_scale`, `hours_iff`: output is
  homogeneous of degree one, prices of degree zero, and the hours condition is unchanged when the
  wage and income scale together.
* `accum_iff`, `issue_detrend`: the detrended capital follows Stage 1014's law with saving share
  `s' = s / (1 + g)` (`sg`) and depreciation `δ' = (δ + g) / (1 + g)` (`dg`), and the issuance
  rate is unchanged.
* `detrend_iff`: `(K, L, w, r, γ, ℓ, x)` is a growth equilibrium **iff** `(k, L, ŵ, r, γ, ℓ, x)`
  is a Stage 1021 infinite-horizon equilibrium of the economy with `(s', δ')`. So every result of
  Stages 1014-1021 transfers.

**Results.**

* `growth_path`, `growth_unique`: for every `K_0 > 0` and split `x_0` there is exactly one growth
  equilibrium: `K_t = E_t · K'_t`, `w_t = E_t · w'_t`, with `(K', L, w', r, γ, ℓ, x)` Stage 1014's
  path for `(s', δ')`. Requires `0 < δ + g` and `δ < 1` (so `0 < δ' < 1`).
* `gamma_growth`: on a balanced path the issuance rate is `γ* = δ' / (1 - δ') = (δ + g)/(1 - δ)`:
  new units must finance growth as well as replacement.
* `bgp_of_stationary`, `bgp_exists`: a **balanced growth path** exists: `K_t = k* E_t`,
  `w_t = ŵ* E_t`, output `Y_t = Y* E_t`, all growing at rate `g`; `L`, `r`, `γ` and the ownership
  shares constant (the Stage 1015 stationary state of the detrended economy).
* `balanced`: the growth equilibrium started at `(k*, x*)` is that path.
* `converge_growth`: from every start, `K_t / E_t → k*`, `L_t → L*`, `w_t / E_t → ŵ*`,
  `r_t → r*`, `γ_t → γ*`, shares `→ x*` (for `λ < 1`), and the growth factor
  `K_{t+1} / K_t → 1 + g`.
* `saving_level_not_growth`: the saving share changes the detrended level `k*/L*` (different `s`
  give different levels), but the long-run growth factor is `1 + g` for every `s`
  (`converge_growth`). **Growth is not endogenous in this economy**: with `α < 1` neither saving
  nor issuance moves the long-run growth rate.
* `no_growth`: with `g = 0` the detrended economy is the original one.

Status: **PARTIAL.** A balanced growth path with **exogenous** labour-augmenting technical change
(and incomes `m_i` growing at the same rate) is **PROVED** to exist, to be unique given the start,
and to attract every path. The roadmap's **endogenous** balanced growth is **OPEN**, and for this
technology **NEGATIVE**: the long-run rate is `g` whatever `s`, `κ` or `λ` (a growth rate set by
saving needs a technology with non-diminishing returns to accumulable factors, e.g. `α = 1`,
which Stage 1006's `Hyp` excludes). Saving remains the constant share `s`.

**Not claimed here.** Population growth (it enters exactly like `g` in `δ'` if labour supply per
type is scaled, but it is not formalised); balanced growth with fixed (non-growing) `m_i`; optimal
saving along the growth path; any endogenous growth mechanism.
-/

noncomputable section
open scoped BigOperators
open Finset Filter Topology

namespace BalancedGrowthPath
open VotedOwnership ConstrainedShares FactorPrices LabourAllTypes LabourAggregate LabourCorners
  LabourTransition LabourConverge EnterpriseInvest IntegratedIssuance IntegratedFinite
  IntegratedStationary IntegratedStability InfiniteEquilibrium

/-! ## Technology and detrended parameters -/

/-- Labour-augmenting technology. -/
def tech (g : ℝ) (t : ℕ) : ℝ := (1 + g) ^ t

/-- The detrended saving share. -/
def sg (s g : ℝ) : ℝ := s / (1 + g)

/-- The detrended depreciation rate. -/
def dg (δ g : ℝ) : ℝ := (δ + g) / (1 + g)

variable {g s δ : ℝ}

theorem tech_pos (hg : 0 < 1 + g) (t : ℕ) : 0 < tech g t := pow_pos hg t

theorem tech_succ (g : ℝ) (t : ℕ) : tech g (t + 1) = tech g t * (1 + g) := pow_succ _ _

theorem tech_zero (g : ℝ) : tech g 0 = 1 := pow_zero _

theorem sg_pos (hs : 0 < s) (hg : 0 < 1 + g) : 0 < sg s g := div_pos hs hg

theorem dg_pos (hdg : 0 < δ + g) (hg : 0 < 1 + g) : 0 < dg δ g := div_pos hdg hg

theorem dg_lt_one (hδ1 : δ < 1) (hg : 0 < 1 + g) : dg δ g < 1 := by
  unfold dg
  rw [div_lt_one hg]
  linarith

theorem one_sub_dg (hg : 0 < 1 + g) : 1 - dg δ g = (1 - δ) / (1 + g) := by
  unfold dg
  field_simp
  ring

theorem dg_nonpos (hdg : δ + g ≤ 0) (hg : 0 < 1 + g) : dg δ g ≤ 0 :=
  div_nonpos_of_nonpos_of_nonneg hdg hg.le

/-- **The issuance rate on a balanced path: growth plus replacement.** -/
theorem gamma_growth (hδ1 : δ < 1) (hg : 0 < 1 + g) :
    dg δ g / (1 - dg δ g) = (δ + g) / (1 - δ) := by
  have h1 : 1 - δ ≠ 0 := by linarith
  rw [one_sub_dg hg]
  unfold dg
  field_simp

/-- **No growth: the detrended economy is the original one.** -/
theorem no_growth : sg s 0 = s ∧ dg δ 0 = δ := by
  unfold sg dg
  simp

/-! ## Homogeneity -/

section Homog
variable {A α : ℝ}

theorem output_scale (A α c K L : ℝ) (hc : 0 < c) (hK : 0 < K) (hL : 0 < L) :
    output A α (c * K) (c * L) = c * output A α K L := by
  unfold output
  rw [Real.mul_rpow hc.le hK.le, Real.mul_rpow hc.le hL.le]
  have h : c ^ α * c ^ (1 - α) = c := by
    rw [← Real.rpow_add hc, show α + (1 - α) = (1 : ℝ) by ring, Real.rpow_one]
  calc A * (c ^ α * K ^ α) * (c ^ (1 - α) * L ^ (1 - α))
      = (c ^ α * c ^ (1 - α)) * (A * K ^ α * L ^ (1 - α)) := by ring
    _ = c * (A * K ^ α * L ^ (1 - α)) := by rw [h]

theorem detrend_mul {E : ℝ} (hE : 0 < E) (K : ℝ) : E * (K / E) = K := by
  field_simp

theorem output_eff {E K L : ℝ} (hE : 0 < E) (hK : 0 < K) (hL : 0 < L) :
    output A α K (E * L) = E * output A α (K / E) L := by
  have h := output_scale A α E (K / E) L hE (div_pos hK hE) hL
  rwa [detrend_mul hE] at h

theorem wage_eff {E K L : ℝ} (hE : 0 < E) (hK : 0 < K) (hL : 0 < L) :
    wage A α K (E * L) = wage A α (K / E) L := by
  have h := (homogeneous A α (K / E) L E hE (div_pos hK hE) hL).1
  rwa [detrend_mul hE] at h

theorem rent_eff {E K L : ℝ} (hE : 0 < E) (hK : 0 < K) (hL : 0 < L) :
    rent A α K (E * L) = rent A α (K / E) L := by
  have h := (homogeneous A α (K / E) L E hE (div_pos hK hE) hL).2
  rwa [detrend_mul hE] at h

end Homog

theorem intra_scale {E w φ c ℓ : ℝ} (hE : 0 < E) :
    HouseholdPlan.Intra (E * w) φ (E * c) ℓ ↔ HouseholdPlan.Intra w φ c ℓ := by
  unfold HouseholdPlan.Intra
  have e1 : E * w * (1 - ℓ) = E * (w * (1 - ℓ)) := by ring
  have e2 : φ * (E * c) = E * (φ * c) := by ring
  rw [e1, e2]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨le_of_mul_le_mul_left h1 hE, fun h => mul_left_cancel₀ hE.ne' (h2 h)⟩
  · rintro ⟨h1, h2⟩
    exact ⟨mul_le_mul_of_nonneg_left h1 hE.le, fun h => by rw [h2 h]⟩

/-- **Hours: scaling the wage and non-labour income together changes nothing.** -/
theorem hours_iff {E : ℝ} (hE : 0 < E) (w m φ ℓ : ℝ) :
    HouseholdPlan.Intra w φ (E * m + w * ℓ) ℓ ↔
      HouseholdPlan.Intra (w / E) φ (m + w / E * ℓ) ℓ := by
  have h := intra_scale (w := w / E) (φ := φ) (c := m + w / E * ℓ) (ℓ := ℓ) hE
  rw [mul_add, ← mul_assoc, detrend_mul hE] at h
  exact h

/-- **Detrended accumulation.** -/
theorem accum_iff (hg : 0 < 1 + g) {E : ℝ} (hE : 0 < E) (a K Y : ℝ) :
    a = s * (E * Y) + (1 - δ) * K ↔
      a / (E * (1 + g)) = sg s g * Y + (1 - dg δ g) * (K / E) := by
  have h : sg s g * Y + (1 - dg δ g) * (K / E) =
      (s * (E * Y) + (1 - δ) * K) / (E * (1 + g)) := by
    rw [one_sub_dg hg]
    unfold sg
    field_simp
  rw [h, div_left_inj' (mul_pos hE hg).ne']

/-- **Detrending leaves the issuance rate unchanged.** -/
theorem issue_detrend (hg : 0 < 1 + g) (hδ1 : δ < 1) {E K : ℝ} (hE : 0 < E) (hK : 0 < K)
    (K' : ℝ) :
    issueRate (dg δ g) (K / E) (invest (dg δ g) (K / E) (K' / (E * (1 + g)))) =
      issueRate δ K (invest δ K K') := by
  have h1 : 1 - δ ≠ 0 := by linarith
  unfold issueRate invest
  rw [one_sub_dg hg]
  field_simp

/-! ## The growth equilibrium -/

variable {I : Type*} [Fintype I]

/-- An equilibrium with labour-augmenting technology `E_t = (1 + g)^t`. -/
structure GrowthEq (μ m φ κ : I → ℝ) (A α s δ lam g : ℝ) (K L w r γ : ℕ → ℝ)
    (ℓ x : ℕ → I → ℝ) : Prop where
  K_pos : ∀ t, 0 < K t
  L_pos : ∀ t, 0 < L t
  hours_nonneg : ∀ t i, 0 ≤ ℓ t i
  hours : ∀ t i, HouseholdPlan.Intra (w t) (φ i) (tech g t * m i + w t * ℓ t i) (ℓ t i)
  clear : ∀ t, L t = ∑ i, μ i * ℓ t i
  wage_eq : ∀ t, w t = tech g t * wage A α (K t) (tech g t * L t)
  rent_eq : ∀ t, r t = rent A α (K t) (tech g t * L t)
  accum : ∀ t, K (t + 1) = s * output A α (K t) (tech g t * L t) + (1 - δ) * K t
  issue : ∀ t, Finances δ (K t) (invest δ (K t) (K (t + 1))) (γ t)
  shares : ∀ t, x (t + 1) = stepK (γ t) lam κ (x t)
  simplex : ∀ t, Simplex (x t)

variable {μ m φ κ : I → ℝ} {A α lam K0 : ℝ} {i0 : I}
variable {K L w r γ : ℕ → ℝ} {ℓ x : ℕ → I → ℝ}

/-- **Bridge:** for `δ < 1` the financing equation `Finances` pins the issuance rate to
`issueRate`. -/
theorem GrowthEq.issue_eq_issueRate (hδ1 : δ < 1)
    (G : GrowthEq μ m φ κ A α s δ lam g K L w r γ ℓ x) (t : ℕ) :
    γ t = issueRate δ (K t) (invest δ (K t) (K (t + 1))) :=
  (eq_issueRate_iff _ _ _ _ hδ1 (G.K_pos t)).2 (G.issue t)

/-- **Detrending: a growth equilibrium is exactly a Stage 1021 equilibrium of the economy with
saving share `s/(1+g)` and depreciation `(δ+g)/(1+g)`.** -/
theorem detrend_iff (hg : 0 < 1 + g) (hδ1 : δ < 1) :
    GrowthEq μ m φ κ A α s δ lam g K L w r γ ℓ x ↔
      InfEq μ m φ κ A α (sg s g) (dg δ g) lam (fun t => K t / tech g t) L
        (fun t => w t / tech g t) r γ ℓ x := by
  have hE := tech_pos hg
  constructor
  · intro G
    exact
      { K_pos := fun t => div_pos (G.K_pos t) (hE t)
        L_pos := G.L_pos
        hours_nonneg := G.hours_nonneg
        hours := fun t i => (hours_iff (hE t) _ _ _ _).1 (G.hours t i)
        clear := G.clear
        wage_eq := fun t => by
          show w t / tech g t = wage A α (K t / tech g t) (L t)
          rw [G.wage_eq t, wage_eff (hE t) (G.K_pos t) (G.L_pos t)]
          field_simp [(hE t).ne']
        rent_eq := fun t => by
          show r t = rent A α (K t / tech g t) (L t)
          rw [G.rent_eq t, rent_eff (hE t) (G.K_pos t) (G.L_pos t)]
        accum := fun t => by
          show K (t + 1) / tech g (t + 1) = sg s g * output A α (K t / tech g t) (L t) +
            (1 - dg δ g) * (K t / tech g t)
          have h := G.accum t
          rw [output_eff (hE t) (G.K_pos t) (G.L_pos t)] at h
          rw [tech_succ]
          exact (accum_iff hg (hE t) _ _ _).1 h
        issue := fun t => by
          show Finances (dg δ g) (K t / tech g t)
            (invest (dg δ g) (K t / tech g t) (K (t + 1) / tech g (t + 1))) (γ t)
          apply (eq_issueRate_iff _ _ _ _ (dg_lt_one hδ1 hg) (div_pos (G.K_pos t) (hE t))).1
          rw [G.issue_eq_issueRate hδ1 t, tech_succ, issue_detrend hg hδ1 (hE t) (G.K_pos t)]
        shares := G.shares
        simplex := G.simplex }
  · intro D
    have hK : ∀ t, 0 < K t := fun t => by
      have h := mul_pos (D.K_pos t) (hE t)
      rwa [div_mul_cancel₀ _ (hE t).ne'] at h
    exact
      { K_pos := hK
        L_pos := D.L_pos
        hours_nonneg := D.hours_nonneg
        hours := fun t i => (hours_iff (hE t) _ _ _ _).2 (D.hours t i)
        clear := D.clear
        wage_eq := fun t => by
          have h : w t / tech g t = wage A α (K t / tech g t) (L t) := D.wage_eq t
          rw [wage_eff (hE t) (hK t) (D.L_pos t), ← h]
          field_simp [(hE t).ne']
        rent_eq := fun t => by
          have h : r t = rent A α (K t / tech g t) (L t) := D.rent_eq t
          rw [rent_eff (hE t) (hK t) (D.L_pos t), h]
        accum := fun t => by
          have h : K (t + 1) / tech g (t + 1) = sg s g * output A α (K t / tech g t) (L t) +
            (1 - dg δ g) * (K t / tech g t) := D.accum t
          rw [tech_succ] at h
          rw [output_eff (hE t) (hK t) (D.L_pos t)]
          exact (accum_iff hg (hE t) _ _ _).2 h
        issue := fun t => by
          show Finances δ (K t) (invest δ (K t) (K (t + 1))) (γ t)
          apply (eq_issueRate_iff _ _ _ _ hδ1 (hK t)).1
          have h : γ t = issueRate (dg δ g) (K t / tech g t)
              (invest (dg δ g) (K t / tech g t) (K (t + 1) / tech g (t + 1))) :=
            (eq_issueRate_iff _ _ _ _ (dg_lt_one hδ1 hg) (div_pos (hK t) (hE t))).2 (D.issue t)
          rwa [tech_succ, issue_detrend hg hδ1 (hE t) (hK t)] at h
        shares := D.shares
        simplex := D.simplex }

theorem undetrend (hg : 0 < 1 + g) (f : ℕ → ℝ) :
    (fun t => tech g t * f t / tech g t) = f :=
  funext fun t => by field_simp [(tech_pos hg t).ne']

/-- **Existence: the growth path.** -/
theorem growth_path [Nonempty I] (H : Hyp μ m φ A α i0) (hs : 0 < s) (hg : 0 < 1 + g)
    (hdg : 0 < δ + g) (hδ1 : δ < 1) (hl0 : 0 ≤ lam) (hl1 : lam ≤ 1) (hκ : ∀ i, 0 < κ i)
    (h0 : 0 < K0) {x0 : I → ℝ} (hx0 : Simplex x0) :
    GrowthEq μ m φ κ A α s δ lam g
      (fun t => tech g t * Kp μ m φ A α (sg s g) (dg δ g) K0 t)
      (Lp μ m φ A α (sg s g) (dg δ g) K0)
      (fun t => tech g t * wp μ m φ A α (sg s g) (dg δ g) K0 t)
      (rp μ m φ A α (sg s g) (dg δ g) K0) (γp μ m φ A α (sg s g) (dg δ g) K0)
      (ℓp μ m φ A α (sg s g) (dg δ g) K0) (xp μ m φ κ A α (sg s g) (dg δ g) lam K0 x0) := by
  have P := path_infEq H (sg_pos hs hg) (dg_pos hdg hg) (dg_lt_one hδ1 hg) hl0 hl1 hκ h0 hx0
  rw [← undetrend hg (Kp μ m φ A α (sg s g) (dg δ g) K0),
    ← undetrend hg (wp μ m φ A α (sg s g) (dg δ g) K0)] at P
  exact (detrend_iff hg hδ1).2 P

/-- **Uniqueness of the growth equilibrium given the start.** -/
theorem growth_unique (H : Hyp μ m φ A α i0) (hg : 0 < 1 + g) (hδ1 : δ < 1) {x0 : I → ℝ}
    (G : GrowthEq μ m φ κ A α s δ lam g K L w r γ ℓ x) (hK0 : K 0 = K0) (hx0 : x 0 = x0) :
    K = (fun t => tech g t * Kp μ m φ A α (sg s g) (dg δ g) K0 t) ∧
      L = Lp μ m φ A α (sg s g) (dg δ g) K0 ∧
      w = (fun t => tech g t * wp μ m φ A α (sg s g) (dg δ g) K0 t) ∧
      r = rp μ m φ A α (sg s g) (dg δ g) K0 ∧ γ = γp μ m φ A α (sg s g) (dg δ g) K0 ∧
      ℓ = ℓp μ m φ A α (sg s g) (dg δ g) K0 ∧ x = xp μ m φ κ A α (sg s g) (dg δ g) lam K0 x0 := by
  have D := (detrend_iff hg hδ1).1 G
  have h0 : (fun t => K t / tech g t) 0 = K0 := by
    show K 0 / tech g 0 = K0
    rw [tech_zero, div_one, hK0]
  obtain ⟨a1, a2, a3, a4, a5, a6, a7⟩ :=
    InfiniteEquilibrium.unique H (dg_lt_one hδ1 hg) D h0 hx0
  have back : ∀ f F : ℕ → ℝ, (fun t => f t / tech g t) = F → f = fun t => tech g t * F t :=
    fun f F e => funext fun t => by
      have := congrFun e t
      rw [← this]
      field_simp [(tech_pos hg t).ne']
  exact ⟨back K _ a1, a2, back w _ a3, a4, a5, a6, a7⟩

/-! ## Balanced growth paths -/

/-- **A stationary state of the detrended economy is a balanced growth path.** -/
theorem bgp_of_stationary (hg : 0 < 1 + g) (hδ1 : δ < 1) {ks Ls ws rs γs : ℝ} {ℓs xs : I → ℝ}
    (S : IsStationary μ m φ κ A α (sg s g) (dg δ g) lam ks Ls ws rs γs ℓs xs) :
    GrowthEq μ m φ κ A α s δ lam g (fun t => ks * tech g t) (fun _ => Ls)
      (fun t => ws * tech g t) (fun _ => rs) (fun _ => γs) (fun _ => ℓs) (fun _ => xs) := by
  have P := stationary_infEq S
  have e : ∀ c : ℝ, (fun t => c * tech g t / tech g t) = fun _ => c := fun c =>
    funext fun t => by field_simp [(tech_pos hg t).ne']
  rw [← e ks, ← e ws] at P
  exact (detrend_iff hg hδ1).2 P

/-- **A balanced growth path exists.** Capital, wages and output grow at rate `g`; labour, the
rent, the issuance rate `(δ + g)/(1 - δ)` and the ownership shares are constant. -/
theorem bgp_exists [Nonempty I] (H : Hyp μ m φ A α i0) (hs : 0 < s) (hg : 0 < 1 + g)
    (hdg : 0 < δ + g) (hδ1 : δ < 1) (hl0 : 0 ≤ lam) (hl1 : lam < 1) (hκ : ∀ i, 0 < κ i) :
    ∃ ks Ls ws rs γs : ℝ, ∃ ℓs xs : I → ℝ,
      IsStationary μ m φ κ A α (sg s g) (dg δ g) lam ks Ls ws rs γs ℓs xs ∧
      GrowthEq μ m φ κ A α s δ lam g (fun t => ks * tech g t) (fun _ => Ls)
        (fun t => ws * tech g t) (fun _ => rs) (fun _ => γs) (fun _ => ℓs) (fun _ => xs) ∧
      γs = (δ + g) / (1 - δ) ∧
      ∀ t, output A α (ks * tech g t) (tech g t * Ls) = output A α ks Ls * tech g t := by
  obtain ⟨⟨ks, Ls, ws, rs, γs, ℓs, xs, S⟩, -⟩ :=
    IntegratedStationary.exists_unique H (sg_pos hs hg) (dg_pos hdg hg) (dg_lt_one hδ1 hg) hl0
      hl1 hκ
  refine ⟨ks, Ls, ws, rs, γs, ℓs, xs, S, bgp_of_stationary hg hδ1 S, ?_, fun t => ?_⟩
  · rw [gamma_eq (dg_lt_one hδ1 hg) S, gamma_growth hδ1 hg]
  · rw [mul_comm ks, output_scale A α _ _ _ (tech_pos hg t) S.K_pos S.L_pos, mul_comm]

/-- **The growth equilibrium started at the detrended stationary state is the balanced path.** -/
theorem balanced (H : Hyp μ m φ A α i0) (hg : 0 < 1 + g) (hδ1 : δ < 1) {ks Ls ws rs γs : ℝ}
    {ℓs xs : I → ℝ} (S : IsStationary μ m φ κ A α (sg s g) (dg δ g) lam ks Ls ws rs γs ℓs xs)
    (G : GrowthEq μ m φ κ A α s δ lam g K L w r γ ℓ x) (hK0 : K 0 = ks) (hx0 : x 0 = xs)
    (t : ℕ) :
    K t = ks * tech g t ∧ L t = Ls ∧ w t = ws * tech g t ∧ r t = rs ∧
      γ t = (δ + g) / (1 - δ) ∧ x t = xs := by
  obtain ⟨a1, a2, a3, a4, a5, -, a7⟩ := growth_unique H hg hδ1 G hK0 hx0
  obtain ⟨b1, b2, b3, b4⟩ := path_constant H S t
  subst a1 a2 a3 a4 a5 a7
  have hw : wp μ m φ A α (sg s g) (dg δ g) ks t = ws := by
    unfold wp
    rw [b1, b2, S.wage_eq]
  have hr : rp μ m φ A α (sg s g) (dg δ g) ks t = rs := by
    unfold rp
    rw [b1, b2, S.rent_eq]
  refine ⟨by simp only [b1, mul_comm], b2, by simp only [hw, mul_comm], hr, ?_, b4⟩
  rw [b3, gamma_eq (dg_lt_one hδ1 hg) S, gamma_growth hδ1 hg]

/-- **Every growth equilibrium converges to the balanced path; capital grows at rate `g` in the
limit.** -/
theorem converge_growth [Nonempty I] (H : Hyp μ m φ A α i0) (hs : 0 < s) (hg : 0 < 1 + g)
    (hdg : 0 < δ + g) (hδ1 : δ < 1) (hl0 : 0 ≤ lam) (hl1 : lam < 1) (hκ : ∀ i, 0 < κ i)
    {ks Ls ws rs γs : ℝ} {ℓs xs : I → ℝ}
    (S : IsStationary μ m φ κ A α (sg s g) (dg δ g) lam ks Ls ws rs γs ℓs xs)
    (G : GrowthEq μ m φ κ A α s δ lam g K L w r γ ℓ x) :
    Tendsto (fun t => K t / tech g t) atTop (𝓝 ks) ∧ Tendsto L atTop (𝓝 Ls) ∧
      Tendsto (fun t => w t / tech g t) atTop (𝓝 ws) ∧ Tendsto r atTop (𝓝 rs) ∧
      Tendsto γ atTop (𝓝 ((δ + g) / (1 - δ))) ∧
      (∀ i, Tendsto (fun t => x t i) atTop (𝓝 (xs i))) ∧
      Tendsto (fun t => K (t + 1) / K t) atTop (𝓝 (1 + g)) := by
  have D := (detrend_iff hg hδ1).1 G
  obtain ⟨cK, cL, cw, cr, cγ, cx⟩ :=
    converges H (sg_pos hs hg) (dg_pos hdg hg) (dg_lt_one hδ1 hg) hl0 hl1 hκ S D
  rw [gamma_eq (dg_lt_one hδ1 hg) S, gamma_growth hδ1 hg] at cγ
  refine ⟨cK, cL, cw, cr, cγ, cx, ?_⟩
  have cK1 : Tendsto (fun t => K (t + 1) / tech g (t + 1)) atTop (𝓝 ks) :=
    cK.comp (tendsto_add_atTop_nat 1)
  have hlim := (tendsto_const_nhds (x := 1 + g)).mul (cK1.div cK S.K_pos.ne')
  rw [div_self S.K_pos.ne', mul_one] at hlim
  refine hlim.congr fun t => ?_
  have hEt := (tech_pos hg t).ne'
  have hKt := (G.K_pos t).ne'
  show (1 + g) * (K (t + 1) / tech g (t + 1) / (K t / tech g t)) = K (t + 1) / K t
  rw [tech_succ]
  field_simp

/-- **Saving moves the level, not the growth rate.** Two saving shares give different detrended
stationary intensities, while every path grows at the factor `1 + g` in the limit
(`converge_growth`). -/
theorem saving_level_not_growth (H : Hyp μ m φ A α i0) {s₁ s₂ : ℝ} (h₁ : 0 < s₁) (h₂ : 0 < s₂)
    (hne : s₁ ≠ s₂) (hg : 0 < 1 + g) (hdg : 0 < δ + g)
    {K₁ L₁ w₁ r₁ γ₁ K₂ L₂ w₂ r₂ γ₂ : ℝ} {ℓ₁ x₁ ℓ₂ x₂ : I → ℝ}
    (S₁ : IsStationary μ m φ κ A α (sg s₁ g) (dg δ g) lam K₁ L₁ w₁ r₁ γ₁ ℓ₁ x₁)
    (S₂ : IsStationary μ m φ κ A α (sg s₂ g) (dg δ g) lam K₂ L₂ w₂ r₂ γ₂ ℓ₂ x₂) :
    K₁ / L₁ ≠ K₂ / L₂ := by
  rw [ratio_ks H (sg_pos h₁ hg) (dg_pos hdg hg) S₁, ratio_ks H (sg_pos h₂ hg) (dg_pos hdg hg) S₂]
  intro e
  apply hne
  have := ks_inj H.hα1 H.hA (dg_pos hdg hg) (sg_pos h₁ hg) (sg_pos h₂ hg) e
  unfold sg at this
  exact (div_left_inj' hg.ne').1 this

end BalancedGrowthPath

#print axioms BalancedGrowthPath.tech_pos
#print axioms BalancedGrowthPath.tech_succ
#print axioms BalancedGrowthPath.tech_zero
#print axioms BalancedGrowthPath.sg_pos
#print axioms BalancedGrowthPath.dg_pos
#print axioms BalancedGrowthPath.dg_lt_one
#print axioms BalancedGrowthPath.one_sub_dg
#print axioms BalancedGrowthPath.dg_nonpos
#print axioms BalancedGrowthPath.gamma_growth
#print axioms BalancedGrowthPath.no_growth
#print axioms BalancedGrowthPath.output_scale
#print axioms BalancedGrowthPath.detrend_mul
#print axioms BalancedGrowthPath.output_eff
#print axioms BalancedGrowthPath.wage_eff
#print axioms BalancedGrowthPath.rent_eff
#print axioms BalancedGrowthPath.intra_scale
#print axioms BalancedGrowthPath.hours_iff
#print axioms BalancedGrowthPath.accum_iff
#print axioms BalancedGrowthPath.issue_detrend
#print axioms BalancedGrowthPath.GrowthEq.issue_eq_issueRate
#print axioms BalancedGrowthPath.detrend_iff
#print axioms BalancedGrowthPath.undetrend
#print axioms BalancedGrowthPath.growth_path
#print axioms BalancedGrowthPath.growth_unique
#print axioms BalancedGrowthPath.bgp_of_stationary
#print axioms BalancedGrowthPath.bgp_exists
#print axioms BalancedGrowthPath.balanced
#print axioms BalancedGrowthPath.converge_growth
#print axioms BalancedGrowthPath.saving_level_not_growth
