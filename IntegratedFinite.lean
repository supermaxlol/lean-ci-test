/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import Mathlib
import IntegratedIssuance
import HouseholdPlan
import LabourTransition

/-!
# Finite-horizon equilibrium of the integrated economy (Stage 1014)

Household types `i` have mass `μ_i ≥ 0`, leisure weight `φ_i > 0`, non-labour income `m_i ≥ 0`
used in the hours decision, and a saving fraction `κ_i > 0` that drives the ownership shares.
One type `i0` has `m_{i0} = 0` and `μ_{i0} > 0` (Stage 1006's standing assumptions,
`LabourCorners.Hyp`). Output is `A K^α L^(1-α)`, depreciation `0 < δ < 1`, aggregate saving is
the constant share `s > 0` of output (Stage 1008), and a fraction `λ ∈ [0, 1]` of new units is
sold pro rata.

**Equilibrium over `T` dates** (`FiniteEq`). Sequences `K, L, w, r, γ` and hours `ℓ_t i` and
shares `x_t` such that, at every date `t ≤ T`,

* every household's hours meet its hours condition at the wage `w_t` (Stage 1011's `Intra`:
  `w (1 - ℓ) ≤ φ c`, with equality when `ℓ > 0`, where `c = m + w ℓ`),
* labour clears, `L_t = Σ μ_i ℓ_{t,i}`,
* the firm pays marginal products, `w_t = wage(K_t, L_t)`, `r_t = rent(K_t, L_t)`,
* the shares lie on the simplex,

and at every date `t < T`,

* capital accumulates, `K_{t+1} = s Y_t + (1 - δ) K_t`,
* the issuance rate finances investment at the unit price, `Finances δ K_t I_t γ_t`, that is
  `(1 - δ) K_t γ_t = I_t`, with `I_t = K_{t+1} - (1 - δ) K_t` (Stage 1012). The definition
  carries the financing equation, not the quotient `γ_t = issueRate δ K_t I_t`, so it stays
  meaningful at `δ = 1`; `issue_eq_issueRate` recovers the quotient form under `δ < 1`.
* shares follow the many-saver map, `x_{t+1} = stepK γ_t λ κ x_t` (Stage 1013).

**Results.**

* `path_eq`: the recursion `K_{t+1} = s Y(K_t, Leq K_t) + (1 - δ) K_t` with `L_t = Leq K_t`
  (Stage 1008), hours `lopt`, prices at marginal products, `γ_t` from investment and shares from
  `sharePath` is an equilibrium for every horizon `T`. So **an equilibrium exists**, by
  construction; no fixed-point theorem is used.
* `L_eq_Leq`, `unique`: every equilibrium with the same `K_0` and `x_0` is that one, date by
  date. So the equilibrium is **unique**.
* `exists_unique`: both together.
* `firm_optimal`: in an equilibrium the firm maximises profit at every date (Stage 1012's
  `demand_iff`), with zero profit (`zero_profit`).
* `goods_clear`, `financed`, `rate_pos`: consumption `(1 - s) Y_t` plus investment is output,
  the units sold at `(1 - δ) K_t` raise exactly `I_t`, and `γ_t > 0`.
* `income_exhaust`: dividends `x_{t,i} r_t K_t` plus wages are output.
* `no_transfer_one`: with `λ = 1`, the date-`t` financing, preceded by the saving step, clears
  at the unit price, moves no value between households, and gives exactly `x_{t+1}` (Stage
  1013's `endogenous_issue`).

Status: **PARTIAL.** Existence and uniqueness are proved for the constant saving share `s` and
given fractions `κ_i`, with the hours decision taking `m_i` as given.

**Not claimed here.** (1) Optimal saving: `s` and `κ_i` are not derived from the households'
intertemporal problems (Stage 1011 gives sufficiency of Euler plus transversality at given
prices, but the fixed point that makes the saving rule consistent with those prices is not
built). (2) The non-labour income in the hours decision is the given `m_i`, not the dividend
`x_{t,i} r_t K_t / μ_i`; with dividends, income depends on `L_t` inside the period and Stage
1006 does not apply. (3) `λ < 1` is not transfer-free (Stage 1013's `grant_transfer`).
-/

noncomputable section
open scoped BigOperators
open Finset

namespace IntegratedFinite
open VotedOwnership ConstrainedShares FactorPrices LabourAllTypes LabourAggregate LabourCorners
  LabourTransition EnterpriseInvest IntegratedIssuance

variable {I : Type*} [Fintype I]

/-- An equilibrium of the integrated economy over the dates `0, …, T`. -/
structure FiniteEq (μ m φ κ : I → ℝ) (A α s δ lam : ℝ) (T : ℕ) (K L w r γ : ℕ → ℝ)
    (ℓ x : ℕ → I → ℝ) : Prop where
  K_pos : ∀ t ≤ T, 0 < K t
  L_pos : ∀ t ≤ T, 0 < L t
  hours_nonneg : ∀ t ≤ T, ∀ i, 0 ≤ ℓ t i
  hours : ∀ t ≤ T, ∀ i, HouseholdPlan.Intra (w t) (φ i) (m i + w t * ℓ t i) (ℓ t i)
  clear : ∀ t ≤ T, L t = ∑ i, μ i * ℓ t i
  wage_eq : ∀ t ≤ T, w t = wage A α (K t) (L t)
  rent_eq : ∀ t ≤ T, r t = rent A α (K t) (L t)
  accum : ∀ t < T, K (t + 1) = s * output A α (K t) (L t) + (1 - δ) * K t
  issue : ∀ t < T, Finances δ (K t) (invest δ (K t) (K (t + 1))) (γ t)
  shares : ∀ t < T, x (t + 1) = stepK (γ t) lam κ (x t)
  simplex : ∀ t ≤ T, Simplex (x t)

/-- **Bridge to the quotient form.** Under `δ < 1`, an equilibrium's issuance rate is
the issue rate of Stage 1012. This is the only place the division is reintroduced. -/
theorem issue_eq_issueRate {μ m φ κ : I → ℝ} {A α s δ lam : ℝ} {T : ℕ}
    {K L w r γ : ℕ → ℝ} {ℓ x : ℕ → I → ℝ} (hδ1 : δ < 1)
    (E : FiniteEq μ m φ κ A α s δ lam T K L w r γ ℓ x) {t : ℕ} (ht : t < T) :
    γ t = issueRate δ (K t) (invest δ (K t) (K (t + 1))) :=
  (eq_issueRate_iff δ (K t) (invest δ (K t) (K (t + 1))) (γ t) hδ1
    (E.K_pos t ht.le)).2 (E.issue t ht)

/-! ## The constructed path -/

/-- Capital (Stage 1008). -/
def Kp (μ m φ : I → ℝ) (A α s δ K0 : ℝ) : ℕ → ℝ := capPath μ m φ A α s δ K0

/-- Labour: the within-period equilibrium. -/
def Lp (μ m φ : I → ℝ) (A α s δ K0 : ℝ) : ℕ → ℝ := labPath μ m φ A α s δ K0

def wp (μ m φ : I → ℝ) (A α s δ K0 : ℝ) (t : ℕ) : ℝ :=
  wage A α (Kp μ m φ A α s δ K0 t) (Lp μ m φ A α s δ K0 t)

def rp (μ m φ : I → ℝ) (A α s δ K0 : ℝ) (t : ℕ) : ℝ :=
  rent A α (Kp μ m φ A α s δ K0 t) (Lp μ m φ A α s δ K0 t)

def ℓp (μ m φ : I → ℝ) (A α s δ K0 : ℝ) (t : ℕ) (i : I) : ℝ :=
  lopt (wp μ m φ A α s δ K0 t) (m i) (φ i)

def γp (μ m φ : I → ℝ) (A α s δ K0 : ℝ) (t : ℕ) : ℝ :=
  issueRate δ (Kp μ m φ A α s δ K0 t)
    (invest δ (Kp μ m φ A α s δ K0 t) (Kp μ m φ A α s δ K0 (t + 1)))

def xp (μ m φ κ : I → ℝ) (A α s δ lam K0 : ℝ) (x0 : I → ℝ) : ℕ → I → ℝ :=
  sharePath (γp μ m φ A α s δ K0) lam κ x0

variable {μ m φ κ : I → ℝ} {A α s δ lam K0 : ℝ} {i0 : I}

theorem Kp_succ (t : ℕ) :
    Kp μ m φ A α s δ K0 (t + 1) =
      s * output A α (Kp μ m φ A α s δ K0 t) (Lp μ m φ A α s δ K0 t) +
        (1 - δ) * Kp μ m φ A α s δ K0 t := rfl

theorem Kp_pos (H : Hyp μ m φ A α i0) (hs : 0 < s) (hδ : 0 < δ) (hδ1 : δ ≤ 1) (h0 : 0 < K0)
    (t : ℕ) : 0 < Kp μ m φ A α s δ K0 t :=
  (path_bounds H hs hδ hδ1 h0 t).1

theorem Lp_spec (H : Hyp μ m φ A α i0) (hs : 0 < s) (hδ : 0 < δ) (hδ1 : δ ≤ 1) (h0 : 0 < K0)
    (t : ℕ) : 0 < Lp μ m φ A α s δ K0 t ∧
      Lp μ m φ A α s δ K0 t = Lsup μ m φ (wp μ m φ A α s δ K0 t) :=
  Leq_spec H (Kp_pos H hs hδ hδ1 h0 t)

theorem invest_eq (t : ℕ) :
    invest δ (Kp μ m φ A α s δ K0 t) (Kp μ m φ A α s δ K0 (t + 1)) =
      s * output A α (Kp μ m φ A α s δ K0 t) (Lp μ m φ A α s δ K0 t) := by
  rw [Kp_succ]
  unfold invest
  ring

theorem invest_pos (H : Hyp μ m φ A α i0) (hs : 0 < s) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (h0 : 0 < K0) (t : ℕ) :
    0 < invest δ (Kp μ m φ A α s δ K0 t) (Kp μ m φ A α s δ K0 (t + 1)) := by
  rw [invest_eq]
  exact mul_pos hs (output_pos H.hA (Kp_pos H hs hδ hδ1 h0 t) (Lp_spec H hs hδ hδ1 h0 t).1)

theorem γp_pos (H : Hyp μ m φ A α i0) (hs : 0 < s) (hδ : 0 < δ) (hδ1 : δ < 1) (h0 : 0 < K0)
    (t : ℕ) : 0 < γp μ m φ A α s δ K0 t :=
  (IntegratedIssuance.rate_pos δ _ _ hδ1 (Kp_pos H hs hδ hδ1.le h0 t)).2
    (invest_pos H hs hδ hδ1.le h0 t)

theorem wp_pos (H : Hyp μ m φ A α i0) (hs : 0 < s) (hδ : 0 < δ) (hδ1 : δ ≤ 1) (h0 : 0 < K0)
    (t : ℕ) : 0 < wp μ m φ A α s δ K0 t :=
  (prices_pos A α _ _ H.hα H.hα1 H.hA (Kp_pos H hs hδ hδ1 h0 t)
    (Lp_spec H hs hδ hδ1 h0 t).1).1

/-- **The constructed path is an equilibrium over every horizon.** -/
theorem path_eq [Nonempty I] (H : Hyp μ m φ A α i0) (hs : 0 < s) (hδ : 0 < δ) (hδ1 : δ < 1)
    (hl0 : 0 ≤ lam) (hl1 : lam ≤ 1) (hκ : ∀ i, 0 < κ i) (h0 : 0 < K0) {x0 : I → ℝ}
    (hx0 : Simplex x0) (T : ℕ) :
    FiniteEq μ m φ κ A α s δ lam T (Kp μ m φ A α s δ K0) (Lp μ m φ A α s δ K0)
      (wp μ m φ A α s δ K0) (rp μ m φ A α s δ K0) (γp μ m φ A α s δ K0)
      (ℓp μ m φ A α s δ K0) (xp μ m φ κ A α s δ lam K0 x0) where
  K_pos t _ := Kp_pos H hs hδ hδ1.le h0 t
  L_pos t _ := (Lp_spec H hs hδ hδ1.le h0 t).1
  hours_nonneg t _ i := (lopt_mem (wp_pos H hs hδ hδ1.le h0 t) (H.hm i) (H.hφ i)).1
  hours t _ i := HouseholdPlan.lopt_intra (wp_pos H hs hδ hδ1.le h0 t) (H.hm i) (H.hφ i)
  clear t _ := (Lp_spec H hs hδ hδ1.le h0 t).2
  wage_eq _ _ := rfl
  rent_eq _ _ := rfl
  accum t _ := Kp_succ t
  issue t _ := finances_issueRate δ _ _ hδ1 (Kp_pos H hs hδ hδ1.le h0 t)
  shares _ _ := rfl
  simplex t _ := sharePath_simplex _ lam κ x0 (fun t => (γp_pos H hs hδ hδ1 h0 t).le) hl0 hl1 hκ
    hx0 t

/-! ## Uniqueness -/

/-- In an equilibrium, labour is the within-period equilibrium at that date's capital. -/
theorem L_eq_Leq {T : ℕ} {K L w r γ : ℕ → ℝ} {ℓ x : ℕ → I → ℝ} (H : Hyp μ m φ A α i0)
    (E : FiniteEq μ m φ κ A α s δ lam T K L w r γ ℓ x) {t : ℕ} (ht : t ≤ T) :
    L t = Leq μ m φ A α (K t) := by
  have hK := E.K_pos t ht
  have hL := E.L_pos t ht
  have hw : 0 < w t := by
    rw [E.wage_eq t ht]
    exact (prices_pos A α _ _ H.hα H.hα1 H.hA hK hL).1
  have hℓ : ∀ i, ℓ t i = lopt (w t) (m i) (φ i) := fun i =>
    HouseholdPlan.intra_lopt hw (H.hφ i) (E.hours_nonneg t ht i) (E.hours t ht i)
  refine Leq_eq H hK hL ?_
  rw [← E.wage_eq t ht, E.clear t ht]
  unfold Lsup
  exact sum_congr rfl (fun i _ => by rw [hℓ i])

/-- **Every equilibrium with the same start is the constructed one.** -/
theorem unique {T : ℕ} {K L w r γ : ℕ → ℝ} {ℓ x : ℕ → I → ℝ} {x0 : I → ℝ}
    (H : Hyp μ m φ A α i0) (hδ1 : δ < 1)
    (E : FiniteEq μ m φ κ A α s δ lam T K L w r γ ℓ x)
    (hK0 : K 0 = K0) (hx0 : x 0 = x0) :
    (∀ t ≤ T, K t = Kp μ m φ A α s δ K0 t ∧ L t = Lp μ m φ A α s δ K0 t ∧
      w t = wp μ m φ A α s δ K0 t ∧ r t = rp μ m φ A α s δ K0 t ∧
      (∀ i, ℓ t i = ℓp μ m φ A α s δ K0 t i) ∧ x t = xp μ m φ κ A α s δ lam K0 x0 t) ∧
    (∀ t < T, γ t = γp μ m φ A α s δ K0 t) := by
  have hKx : ∀ t ≤ T, K t = Kp μ m φ A α s δ K0 t := by
    intro t
    induction t with
    | zero => intro _; exact hK0
    | succ t ih =>
      intro ht
      have ht' : t ≤ T := Nat.le_of_succ_le ht
      have hKt := ih ht'
      have hLt : L t = Lp μ m φ A α s δ K0 t := by
        rw [L_eq_Leq H E ht', hKt]
        rfl
      rw [E.accum t ht, hKt, hLt, Kp_succ]
  have hL : ∀ t ≤ T, L t = Lp μ m φ A α s δ K0 t := fun t ht => by
    rw [L_eq_Leq H E ht, hKx t ht]
    rfl
  have hw : ∀ t ≤ T, w t = wp μ m φ A α s δ K0 t := fun t ht => by
    rw [E.wage_eq t ht, hKx t ht, hL t ht]
    rfl
  have hγ : ∀ t < T, γ t = γp μ m φ A α s δ K0 t := fun t ht => by
    rw [issue_eq_issueRate hδ1 E ht, hKx t ht.le, hKx (t + 1) ht]
    rfl
  have hxx : ∀ t ≤ T, x t = xp μ m φ κ A α s δ lam K0 x0 t := by
    intro t
    induction t with
    | zero => intro _; exact hx0
    | succ t ih =>
      intro ht
      have ht1 : t < T := ht
      rw [E.shares t ht1, ih ht1.le, hγ t ht1]
      rfl
  refine ⟨fun t ht => ⟨hKx t ht, hL t ht, hw t ht, ?_, fun i => ?_, hxx t ht⟩, hγ⟩
  · rw [E.rent_eq t ht, hKx t ht, hL t ht]
    rfl
  · have hK := E.K_pos t ht
    have hLp := E.L_pos t ht
    have hwp : 0 < w t := by
      rw [E.wage_eq t ht]
      exact (prices_pos A α _ _ H.hα H.hα1 H.hA hK hLp).1
    rw [HouseholdPlan.intra_lopt hwp (H.hφ i) (E.hours_nonneg t ht i) (E.hours t ht i), hw t ht]
    rfl

/-- **Existence and uniqueness over every finite horizon.** -/
theorem exists_unique [Nonempty I] (H : Hyp μ m φ A α i0) (hs : 0 < s) (hδ : 0 < δ)
    (hδ1 : δ < 1) (hl0 : 0 ≤ lam) (hl1 : lam ≤ 1) (hκ : ∀ i, 0 < κ i) (h0 : 0 < K0)
    {x0 : I → ℝ} (hx0 : Simplex x0) (T : ℕ) :
    (∃ K L w r γ : ℕ → ℝ, ∃ ℓ x : ℕ → I → ℝ,
      FiniteEq μ m φ κ A α s δ lam T K L w r γ ℓ x ∧ K 0 = K0 ∧ x 0 = x0) ∧
    ∀ K L w r γ : ℕ → ℝ, ∀ ℓ x : ℕ → I → ℝ,
      FiniteEq μ m φ κ A α s δ lam T K L w r γ ℓ x → K 0 = K0 → x 0 = x0 →
        ∀ t ≤ T, K t = Kp μ m φ A α s δ K0 t ∧ L t = Lp μ m φ A α s δ K0 t ∧
          x t = xp μ m φ κ A α s δ lam K0 x0 t :=
  ⟨⟨_, _, _, _, _, _, _, path_eq H hs hδ hδ1 hl0 hl1 hκ h0 hx0 T, rfl, rfl⟩,
    fun _ _ _ _ _ _ _ E hK0 hx t ht =>
      let h := (unique H hδ1 E hK0 hx).1 t ht
      ⟨h.1, h.2.1, h.2.2.2.2.2⟩⟩

/-! ## Properties of an equilibrium -/

section Props
variable {T : ℕ} {K L w r γ : ℕ → ℝ} {ℓ x : ℕ → I → ℝ}

/-- **The firm maximises profit at every date.** -/
theorem firm_optimal (H : Hyp μ m φ A α i0) (E : FiniteEq μ m φ κ A α s δ lam T K L w r γ ℓ x)
    {t : ℕ} (ht : t ≤ T) (K' L' : ℝ) (hK' : 0 < K') (hL' : 0 < L') :
    profit A α (r t) (w t) K' L' ≤ profit A α (r t) (w t) (K t) (L t) :=
  (demand_iff A α (r t) (w t) (K t) (L t) H.hα H.hα1 H.hA (E.K_pos t ht) (E.L_pos t ht)).2
    ⟨E.rent_eq t ht, E.wage_eq t ht⟩ K' L' hK' hL'

theorem zero_profit_eq (E : FiniteEq μ m φ κ A α s δ lam T K L w r γ ℓ x) {t : ℕ} (ht : t ≤ T) :
    profit A α (r t) (w t) (K t) (L t) = 0 := by
  rw [E.rent_eq t ht, E.wage_eq t ht]
  exact profit_at A α _ _ (E.K_pos t ht) (E.L_pos t ht)

theorem invest_eq_of (E : FiniteEq μ m φ κ A α s δ lam T K L w r γ ℓ x) {t : ℕ} (ht : t < T) :
    invest δ (K t) (K (t + 1)) = s * output A α (K t) (L t) := by
  unfold invest
  rw [E.accum t ht]
  ring

/-- **Goods market.** -/
theorem goods_clear (E : FiniteEq μ m φ κ A α s δ lam T K L w r γ ℓ x) {t : ℕ} (ht : t < T) :
    (1 - s) * output A α (K t) (L t) + invest δ (K t) (K (t + 1)) = output A α (K t) (L t) := by
  rw [invest_eq_of E ht]
  ring

/-- **The units sold raise the investment.** This is the `issue` field itself, so it
needs no hypothesis on `δ`; `_hδ1` is kept only so existing callers still apply. -/
theorem financed (_hδ1 : δ < 1) (E : FiniteEq μ m φ κ A α s δ lam T K L w r γ ℓ x) {t : ℕ}
    (ht : t < T) : (1 - δ) * K t * γ t = invest δ (K t) (K (t + 1)) :=
  E.issue t ht

theorem rate_pos (H : Hyp μ m φ A α i0) (hs : 0 < s) (hδ1 : δ < 1)
    (E : FiniteEq μ m φ κ A α s δ lam T K L w r γ ℓ x) {t : ℕ} (ht : t < T) : 0 < γ t := by
  rw [issue_eq_issueRate hδ1 E ht]
  refine (IntegratedIssuance.rate_pos δ _ _ hδ1 (E.K_pos t ht.le)).2 ?_
  rw [invest_eq_of E ht]
  exact mul_pos hs (output_pos H.hA (E.K_pos t ht.le) (E.L_pos t ht.le))

/-- **Dividends plus wages are output.** -/
theorem income_exhaust (E : FiniteEq μ m φ κ A α s δ lam T K L w r γ ℓ x) {t : ℕ} (ht : t ≤ T) :
    ∑ i, x t i * (r t * K t) + w t * L t = output A α (K t) (L t) := by
  rw [← sum_mul, (E.simplex t ht).2, one_mul, E.rent_eq t ht, E.wage_eq t ht]
  have := euler A α (K t) (L t) (E.K_pos t ht) (E.L_pos t ht)
  linarith

/-- **With all units sold, the date-`t` financing is fair and gives the next shares.** -/
theorem no_transfer_one [Nonempty I] (H : Hyp μ m φ A α i0) (hs : 0 < s) (hδ1 : δ < 1)
    (hκ : ∀ i, 0 < κ i) (E : FiniteEq μ m φ κ A α s δ 1 T K L w r γ ℓ x) {t : ℕ} (ht : t < T) :
    let xs := saveStep κ (x t)
    let Inv := invest δ (K t) (K (t + 1))
    PricedVote.clearPrice (γ t) 1 (fun j => Inv * xs j) = price δ (K t) ∧
      (∀ h, PricedVote.transfer (γ t) 1 (price δ (K t)) xs (fun j => Inv * xs j) h = 0) ∧
      PricedVote.pricedIssue (γ t) 1 xs (fun j => Inv * xs j) = x (t + 1) := by
  intro xs Inv
  have hx := E.simplex t ht.le
  have hI : 0 < Inv := by
    show 0 < invest δ (K t) (K (t + 1))
    rw [invest_eq_of E ht]
    exact mul_pos hs (output_pos H.hA (E.K_pos t ht.le) (E.L_pos t ht.le))
  have hM := ManySaverReduce.mass_pos κ (x t) hκ hx
  obtain ⟨h1, h2, h3⟩ := endogenous_issue δ (K t) Inv κ (x t) hδ1 (E.K_pos t ht.le) hI
    (fun i => (hκ i).le) hx.1 hM
  rw [issue_eq_issueRate hδ1 E ht, E.shares t ht, issue_eq_issueRate hδ1 E ht]
  exact ⟨h1, h2, h3⟩

end Props

end IntegratedFinite

#print axioms IntegratedFinite.issue_eq_issueRate
#print axioms IntegratedFinite.Kp_succ
#print axioms IntegratedFinite.Kp_pos
#print axioms IntegratedFinite.Lp_spec
#print axioms IntegratedFinite.invest_eq
#print axioms IntegratedFinite.invest_pos
#print axioms IntegratedFinite.γp_pos
#print axioms IntegratedFinite.wp_pos
#print axioms IntegratedFinite.path_eq
#print axioms IntegratedFinite.L_eq_Leq
#print axioms IntegratedFinite.unique
#print axioms IntegratedFinite.exists_unique
#print axioms IntegratedFinite.firm_optimal
#print axioms IntegratedFinite.zero_profit_eq
#print axioms IntegratedFinite.invest_eq_of
#print axioms IntegratedFinite.goods_clear
#print axioms IntegratedFinite.financed
#print axioms IntegratedFinite.rate_pos
#print axioms IntegratedFinite.income_exhaust
#print axioms IntegratedFinite.no_transfer_one
