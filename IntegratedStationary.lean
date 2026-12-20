/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import Mathlib
import IntegratedFinite
import LabourConverge
import ManySaverStable
import RamseyStationary

/-!
# The integrated stationary equilibrium (Stage 1015)

Setting of Stage 1014: household types with masses `μ`, leisure weights `φ`, given non-labour
incomes `m` in the hours decision (one wage-only type `i0`), saving fractions `κ > 0`, a constant
aggregate saving share `s > 0`, depreciation `0 < δ < 1`, and a fraction `0 ≤ λ < 1` of new
units sold pro rata.

**Definition** (`IsStationary`). Numbers `K, L, w, r, γ`, hours `ℓ_i` and shares `x_i` such that
hours meet the hours condition, labour clears, prices are marginal products, capital is
replaced exactly (`K = s Y + (1 - δ) K`), `γ` finances the replacement investment at the unit
price (`Finances δ K (invest δ K K) γ`, that is `(1 - δ) K γ = invest δ K K`; the definition
carries the financing equation, not the quotient `γ = issueRate δ K (invest δ K K)`, and
`issue_eq_issueRate` recovers the quotient form under `δ < 1`), and the shares are a fixed
point of the many-saver map, `stepK γ λ κ x = x`.

* `invest_stationary`, `gamma_star`: at a stationary state investment is `δ K = s Y`, and the
  issuance rate is `γ* = δ / (1 - δ)`, whatever `K`, `s`, `κ` or the labour market.
* `constant_finiteEq`: a stationary state, repeated at every date, is a Stage 1014 equilibrium
  over every horizon. `path_constant`: Stage 1014's constructed path started at a stationary
  state stays there.
* `exists_unique`: a stationary state exists and is unique. Its capital is the unique positive
  rest point `K_f` of Stage 1009's transition (`LabourConverge.exists_fixed`, `fixed_unique`),
  its labour is `Leq K_f`, and its shares are the unique stationary split of the many-saver map
  at `γ*` (Stage 985, `ManySaverInvariant.exists_unique_fixed`).
* `ratio_ks`: capital per unit of labour is `k_s = (s A / δ)^(1/(1-α))` (Stage 1008).

**Agreement with the earlier stationary results.**

* `sstar_intensity`: with `s = s* = α β δ / (1 - β (1 - δ))` the stationary intensity is the
  patient Ramsey intensity `K*_δ` (Stages 937, 981), and the gross return on ownership
  `1 - δ + r` equals `1/β`. No interest rate appears: the return is the rent on capital.
* `ramsey_consistent`: at that intensity the constant path meets the Ramsey Euler equation and
  stationary consumption is positive (Stage 981's `stay_euler`, `cstar_pos`), in per-worker
  units.
* `holder_coincide`: in the holder economy of Stages 974-978 (interior case), with
  `s = s*`, the integrated stationary capital and labour are exactly Stage 1009's `K*` and `L*`.
* `shares_manySaver`: the stationary shares are the stationary split of the many-saver map at
  `γ*`, so every result of Stages 961-973 and 985 about that split applies.

Status: **PROVED** for the claims above (stationary states of the economy of Stage 1014, with
the constant saving share and given `κ_i` and `m_i`).

**Not claimed here.** That `s*` is chosen by households (it is the share that reproduces the
patient Euler condition, not a derived saving rule). That the hours decision uses dividend
income. The case `λ = 1` (then every split with `saveStep κ x = x` is stationary; see Stage
1016's failure cases).
-/

noncomputable section
open scoped BigOperators
open Finset

namespace IntegratedStationary
open VotedOwnership ConstrainedShares FactorPrices LabourAllTypes LabourAggregate LabourCorners
  LabourTransition LabourConverge EnterpriseInvest IntegratedIssuance IntegratedFinite
  ModifiedGoldenRule DepreciationGolden

variable {I : Type*} [Fintype I]

/-- A stationary equilibrium of the integrated economy. -/
structure IsStationary (μ m φ κ : I → ℝ) (A α s δ lam : ℝ) (K L w r γ : ℝ) (ℓ x : I → ℝ) :
    Prop where
  K_pos : 0 < K
  L_pos : 0 < L
  hours_nonneg : ∀ i, 0 ≤ ℓ i
  hours : ∀ i, HouseholdPlan.Intra w (φ i) (m i + w * ℓ i) (ℓ i)
  clear : L = ∑ i, μ i * ℓ i
  wage_eq : w = wage A α K L
  rent_eq : r = rent A α K L
  accum : K = s * output A α K L + (1 - δ) * K
  issue : Finances δ K (invest δ K K) γ
  shares : stepK γ lam κ x = x
  simplex : Simplex x

/-- **Bridge to the quotient form.** Under `δ < 1`, a stationary state's issuance rate
is the issue rate of Stage 1012. This is the only place the division is reintroduced. -/
theorem issue_eq_issueRate {μ m φ κ : I → ℝ} {A α s δ lam K L w r γ : ℝ} {ℓ x : I → ℝ}
    (hδ1 : δ < 1) (S : IsStationary μ m φ κ A α s δ lam K L w r γ ℓ x) :
    γ = issueRate δ K (invest δ K K) :=
  (eq_issueRate_iff δ K (invest δ K K) γ hδ1 S.K_pos).2 S.issue

theorem invest_self (δ K : ℝ) : invest δ K K = δ * K := by
  unfold invest
  ring

/-- **The stationary issuance rate.** -/
theorem gamma_star (δ K : ℝ) (hδ1 : δ < 1) (hK : 0 < K) :
    issueRate δ K (invest δ K K) = δ / (1 - δ) := by
  have h1 : (1 - δ) ≠ 0 := by linarith
  rw [invest_self]
  unfold issueRate
  field_simp

theorem gamma_star_pos (δ : ℝ) (hδ : 0 < δ) (hδ1 : δ < 1) : 0 < δ / (1 - δ) :=
  div_pos hδ (by linarith)

variable {μ m φ κ : I → ℝ} {A α s δ lam : ℝ} {i0 : I}
variable {K L w r γ : ℝ} {ℓ x : I → ℝ}

theorem invest_stationary (S : IsStationary μ m φ κ A α s δ lam K L w r γ ℓ x) :
    invest δ K K = δ * K ∧ s * output A α K L = δ * K := by
  refine ⟨invest_self δ K, ?_⟩
  have := S.accum
  linarith

theorem gamma_eq (hδ1 : δ < 1) (S : IsStationary μ m φ κ A α s δ lam K L w r γ ℓ x) :
    γ = δ / (1 - δ) := by
  have h := S.issue
  unfold Finances at h
  rw [invest_self] at h
  have hδ : (1 - δ) ≠ 0 := by linarith
  rw [eq_div_iff hδ]
  exact mul_right_cancel₀ S.K_pos.ne' (by
    calc γ * (1 - δ) * K = (1 - δ) * K * γ := by ring
      _ = δ * K := h)

/-- In a stationary state, labour is the within-period equilibrium. -/
theorem L_eq_Leq (H : Hyp μ m φ A α i0) (S : IsStationary μ m φ κ A α s δ lam K L w r γ ℓ x) :
    L = Leq μ m φ A α K := by
  have hw : 0 < w := by
    rw [S.wage_eq]
    exact (prices_pos A α _ _ H.hα H.hα1 H.hA S.K_pos S.L_pos).1
  have hℓ : ∀ i, ℓ i = lopt w (m i) (φ i) := fun i =>
    HouseholdPlan.intra_lopt hw (H.hφ i) (S.hours_nonneg i) (S.hours i)
  refine Leq_eq H S.K_pos S.L_pos ?_
  rw [← S.wage_eq, S.clear]
  unfold Lsup
  exact sum_congr rfl (fun i _ => by rw [hℓ i])

theorem next_fixed (H : Hyp μ m φ A α i0) (S : IsStationary μ m φ κ A α s δ lam K L w r γ ℓ x) :
    next μ m φ A α s δ K = K := by
  unfold next
  rw [← L_eq_Leq H S]
  exact S.accum.symm

theorem ratio_ks (H : Hyp μ m φ A α i0) (hs : 0 < s) (hδ : 0 < δ)
    (S : IsStationary μ m φ κ A α s δ lam K L w r γ ℓ x) : K / L = ks A α s δ := by
  rw [L_eq_Leq H S]
  exact (fixed_iff H hs hδ S.K_pos).1 (next_fixed H S)

/-- **A stationary state repeated is a Stage 1014 equilibrium over every horizon.** -/
theorem constant_finiteEq (S : IsStationary μ m φ κ A α s δ lam K L w r γ ℓ x) (T : ℕ) :
    FiniteEq μ m φ κ A α s δ lam T (fun _ => K) (fun _ => L) (fun _ => w) (fun _ => r)
      (fun _ => γ) (fun _ => ℓ) (fun _ => x) where
  K_pos _ _ := S.K_pos
  L_pos _ _ := S.L_pos
  hours_nonneg _ _ := S.hours_nonneg
  hours _ _ := S.hours
  clear _ _ := S.clear
  wage_eq _ _ := S.wage_eq
  rent_eq _ _ := S.rent_eq
  accum _ _ := S.accum
  issue _ _ := S.issue
  shares _ _ := S.shares.symm
  simplex _ _ := S.simplex

/-- **Stage 1014's path started at a stationary state stays there.** -/
theorem path_constant (H : Hyp μ m φ A α i0) (S : IsStationary μ m φ κ A α s δ lam K L w r γ ℓ x)
    (t : ℕ) :
    Kp μ m φ A α s δ K t = K ∧ Lp μ m φ A α s δ K t = L ∧ γp μ m φ A α s δ K t = γ ∧
      xp μ m φ κ A α s δ lam K x t = x := by
  have hK : ∀ t, Kp μ m φ A α s δ K t = K := by
    intro t
    induction t with
    | zero => rfl
    | succ t ih =>
      show next μ m φ A α s δ (capPath μ m φ A α s δ K t) = K
      have e : capPath μ m φ A α s δ K t = K := ih
      rw [e, next_fixed H S]
  have hL : ∀ t, Lp μ m φ A α s δ K t = L := fun t => by
    show Leq μ m φ A α (capPath μ m φ A α s δ K t) = L
    have e : capPath μ m φ A α s δ K t = K := hK t
    rw [e, ← L_eq_Leq H S]
  have hδ : δ ≠ 1 := by
    intro hδ
    subst hδ
    exact (finances_delta_one_NEGATIVE K (invest 1 K K) γ (by
      rw [invest_self, one_mul]
      exact S.K_pos.ne')).1 S.issue
  have hfin : Finances δ K (invest δ K K) (issueRate δ K (invest δ K K)) := by
    have hV : (1 - δ) * K ≠ 0 :=
      mul_ne_zero (sub_ne_zero.mpr (fun h => hδ h.symm)) S.K_pos.ne'
    unfold Finances issueRate
    field_simp
  have hγ : ∀ t, γp μ m φ A α s δ K t = γ := fun t => by
    unfold γp
    rw [hK t, hK (t + 1)]
    exact finances_unique δ K (invest δ K K) hδ S.K_pos.ne' hfin S.issue
  have hx : ∀ t, xp μ m φ κ A α s δ lam K x t = x := by
    intro t
    induction t with
    | zero => rfl
    | succ t ih =>
      show stepK (γp μ m φ A α s δ K t) lam κ (xp μ m φ κ A α s δ lam K x t) = x
      rw [ih, hγ t, S.shares]
  exact ⟨hK t, hL t, hγ t, hx t⟩

/-- **Existence and uniqueness of the integrated stationary equilibrium.** -/
theorem exists_unique [Nonempty I] (H : Hyp μ m φ A α i0) (hs : 0 < s) (hδ : 0 < δ)
    (hδ1 : δ < 1) (hl0 : 0 ≤ lam) (hl1 : lam < 1) (hκ : ∀ i, 0 < κ i) :
    (∃ K L w r γ : ℝ, ∃ ℓ x : I → ℝ, IsStationary μ m φ κ A α s δ lam K L w r γ ℓ x) ∧
    ∀ K L w r γ K' L' w' r' γ' : ℝ, ∀ ℓ x ℓ' x' : I → ℝ,
      IsStationary μ m φ κ A α s δ lam K L w r γ ℓ x →
      IsStationary μ m φ κ A α s δ lam K' L' w' r' γ' ℓ' x' →
        K = K' ∧ L = L' ∧ w = w' ∧ r = r' ∧ γ = γ' ∧ ℓ = ℓ' ∧ x = x' := by
  have hγs := gamma_star_pos δ hδ hδ1
  constructor
  · obtain ⟨Kf, h1, -, hfix⟩ := exists_fixed H hs hδ
    have hKf : 0 < Kf := lt_of_lt_of_le (Klo_pos H hs hδ) h1
    obtain ⟨hL, hLs⟩ := Leq_spec H hKf
    obtain ⟨ss, ⟨hss, hf⟩, -⟩ :=
      ManySaverInvariant.exists_unique_fixed (δ / (1 - δ)) lam κ hγs hl0 hl1 hκ
    have hw : 0 < wage A α Kf (Leq μ m φ A α Kf) :=
      (prices_pos A α _ _ H.hα H.hα1 H.hA hKf hL).1
    refine ⟨Kf, Leq μ m φ A α Kf, wage A α Kf (Leq μ m φ A α Kf),
      rent A α Kf (Leq μ m φ A α Kf), issueRate δ Kf (invest δ Kf Kf),
      fun i => lopt (wage A α Kf (Leq μ m φ A α Kf)) (m i) (φ i), ss, ?_⟩
    exact
      { K_pos := hKf
        L_pos := hL
        hours_nonneg := fun i => (lopt_mem hw (H.hm i) (H.hφ i)).1
        hours := fun i => HouseholdPlan.lopt_intra hw (H.hm i) (H.hφ i)
        clear := hLs
        wage_eq := rfl
        rent_eq := rfl
        accum := hfix.symm
        issue := finances_issueRate δ Kf (invest δ Kf Kf) hδ1 hKf
        shares := by rw [gamma_star δ Kf hδ1 hKf]; exact hf
        simplex := hss }
  · intro K L w r γ K' L' w' r' γ' ℓ x ℓ' x' S S'
    have hK : K = K' := fixed_unique H hs hδ S.K_pos S'.K_pos (next_fixed H S) (next_fixed H S')
    have hL : L = L' := by rw [L_eq_Leq H S, L_eq_Leq H S', hK]
    have hw : w = w' := by rw [S.wage_eq, S'.wage_eq, hK, hL]
    have hγ : γ = γ' := by rw [gamma_eq hδ1 S, gamma_eq hδ1 S']
    have hpw : 0 < w := by
      rw [S.wage_eq]
      exact (prices_pos A α _ _ H.hα H.hα1 H.hA S.K_pos S.L_pos).1
    have hpw' : 0 < w' := by
      rw [S'.wage_eq]
      exact (prices_pos A α _ _ H.hα H.hα1 H.hA S'.K_pos S'.L_pos).1
    refine ⟨hK, hL, hw, by rw [S.rent_eq, S'.rent_eq, hK, hL], hγ, ?_, ?_⟩
    · funext i
      rw [HouseholdPlan.intra_lopt hpw (H.hφ i) (S.hours_nonneg i) (S.hours i),
        HouseholdPlan.intra_lopt hpw' (H.hφ i) (S'.hours_nonneg i) (S'.hours i), hw]
    · have e1 := S.shares
      have e2 := S'.shares
      rw [gamma_eq hδ1 S] at e1
      rw [gamma_eq hδ1 S'] at e2
      obtain ⟨_, -, hu⟩ :=
        ManySaverInvariant.exists_unique_fixed (δ / (1 - δ)) lam κ hγs hl0 hl1 hκ
      exact (hu x ⟨S.simplex, e1⟩).trans (hu x' ⟨S'.simplex, e2⟩).symm

/-! ## Agreement with the earlier stationary results -/

/-- **The stationary shares are the many-saver stationary split at `γ* = δ/(1-δ)`.** -/
theorem shares_manySaver (hδ1 : δ < 1) (S : IsStationary μ m φ κ A α s δ lam K L w r γ ℓ x) :
    Simplex x ∧ stepK (δ / (1 - δ)) lam κ x = x := by
  refine ⟨S.simplex, ?_⟩
  rw [← gamma_eq hδ1 S]
  exact S.shares

/-- **With `s = s*`, the stationary intensity is the patient Ramsey intensity and the gross
return on ownership is `1/β`.** -/
theorem sstar_intensity (H : Hyp μ m φ A α i0) {β : ℝ} (hβ : 0 < β) (hβ1 : β < 1) (hδ : 0 < δ)
    (S : IsStationary μ m φ κ A α (sstar α β δ) δ lam K L w r γ ℓ x) :
    K / L = kstar_d α A β δ ∧ r = mpk α A (kstar_d α A β δ) ∧
      β * (1 - δ + r) = 1 := by
  have hk : K / L = kstar_d α A β δ := by
    rw [ratio_ks H (sstar_pos H.hα hβ hβ1 hδ) hδ S, ks_sstar hβ hβ1 hδ]
  have hr : r = mpk α A (kstar_d α A β δ) := by
    rw [S.rent_eq, ← hk, (EnterpriseInvest.prices_per_worker A α K L S.K_pos S.L_pos).1]
  refine ⟨hk, hr, ?_⟩
  rw [hr]
  exact golden_rule_d α A β δ H.hα H.hα1 H.hA hβ hβ1 hδ.le

/-- **At that intensity the constant path meets the Ramsey Euler equation.** -/
theorem ramsey_consistent (H : Hyp μ m φ A α i0) {β : ℝ} (hβ : 0 < β) (hβ1 : β < 1)
    (hδ : 0 < δ) (S : IsStationary μ m φ κ A α (sstar α β δ) δ lam K L w r γ ℓ x) (t : ℕ) :
    RamseySufficient.cons α A δ (fun _ => K / L) (t + 1) =
        β * rgross α A δ (K / L) * RamseySufficient.cons α A δ (fun _ => K / L) t ∧
      0 < RamseyConcave.fK α A δ (K / L) - K / L := by
  rw [(sstar_intensity H hβ hβ1 hδ S).1]
  exact ⟨RamseyStationary.stay_euler α A β δ H.hα H.hα1 H.hA hβ hβ1 hδ.le t,
    RamseyStationary.cstar_pos α A β δ H.hα H.hα1 H.hA hβ hβ1 hδ.le⟩

/-- **In the holder economy of Stages 974-978 the stationary state is Stage 1009's `(K*, L*)`.** -/
theorem holder_coincide [DecidableEq I] (H : Hyp μ m φ A α i0) {β : ℝ} (hβ : 0 < β)
    (hβ1 : β < 1) (hδ : 0 < δ) {h : I} {φh : ℝ}
    (E : HolderEcon μ m φ h φh (rst α A β δ * Lst α A β δ φh (Lw μ φ h)))
    (hin : φh * (rst α A β δ * Lw μ φ h) ≤ wst α A β δ)
    (S : IsStationary μ m φ κ A α (sstar α β δ) δ lam K L w r γ ℓ x) :
    K = Kst α A β δ φh (Lw μ φ h) ∧ L = Lst α A β δ φh (Lw μ φ h) := by
  obtain ⟨-, hLeq, hfix⟩ := stationary_fixed H hβ hβ1 hδ E hin
  have hk := kstar_d_pos α A β δ H.hα H.hA hβ hβ1 hδ.le
  have hφh : 0 < φh := by
    rw [← E.φh_eq]
    exact H.hφ h
  have hL := Lst_pos H.hα H.hα1 H.hA hβ hβ1 hδ.le hφh (Lw_nonneg H h)
  have hK : K = Kst α A β δ φh (Lw μ φ h) :=
    fixed_unique H (sstar_pos H.hα hβ hβ1 hδ) hδ S.K_pos (mul_pos hk hL) (next_fixed H S) hfix
  refine ⟨hK, ?_⟩
  rw [L_eq_Leq H S, hK, hLeq]

end IntegratedStationary

#print axioms IntegratedStationary.issue_eq_issueRate
#print axioms IntegratedStationary.invest_self
#print axioms IntegratedStationary.gamma_star
#print axioms IntegratedStationary.gamma_star_pos
#print axioms IntegratedStationary.invest_stationary
#print axioms IntegratedStationary.gamma_eq
#print axioms IntegratedStationary.L_eq_Leq
#print axioms IntegratedStationary.next_fixed
#print axioms IntegratedStationary.ratio_ks
#print axioms IntegratedStationary.constant_finiteEq
#print axioms IntegratedStationary.path_constant
#print axioms IntegratedStationary.exists_unique
#print axioms IntegratedStationary.shares_manySaver
#print axioms IntegratedStationary.sstar_intensity
#print axioms IntegratedStationary.ramsey_consistent
#print axioms IntegratedStationary.holder_coincide
