/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import Mathlib
import MainExistence

/-!
# Decentralisation and welfare in the productive-ownership economy (Stage 1026)

Setting: a valid economy `e` of Stage 1024. Write `n` for the number of household types. This
stage restates the decentralisation and welfare results of Stages 1002, 1012-1017 for that one
object. Nothing new is proved.

**Markets, at every date of every equilibrium** (Stages 1012, 1014, 1021).

* `firm_optimal`, `zero_profit`: the enterprise maximises profit at the equilibrium prices, and
  profit is zero.
* `income_exhaust`: dividends `x_{t,i} r_t K_t` plus wages are output.
* `goods_clear`, `financed`: consumption `(1 - s) Y_t` plus investment is output, and the new
  units sold at the price `(1 - δ) K_t` raise exactly the investment.

**Transfers.**

* `no_transfer_one`: with `λ = 1` (all new units sold), the date-`t` financing clears at the
  fair price `(1 - δ) K_t`, moves no value between households, and gives the next shares
  (Stage 1013's `endogenous_issue`, Stage 1014's `no_transfer_one`).
* `grant_transfer`: with `0 < λ < 1`, the next shares are the priced issue of the post-saving
  holdings `x̃ = saveStep κ x_t`, and the equal grant moves value: household `h` receives
  `V₀ (1 - λ) γ_t (1 + λ γ_t) / (1 + γ_t) · (1/n - x̃_h)` with `V₀ = (1 - δ) K_t`, which is zero
  exactly when `x̃_h = 1/n` (Stage 1013's `grant_transfer`, `grant_transfer_zero_iff`). So
  `λ < 1` is **not** transfer-free. It moves value from holders above the average share to
  holders below it. The floor of Stage 1025 is paid for by this transfer.

**Distribution at the stationary equilibrium, `λ < 1`** (Stage 1017).

* `share_order`: more patient savers own strictly more.
* `share_floor`, `share_ceiling`: every share lies in `[(1 - λ) δ / n, 1 - (1 - λ) δ (1 - 1/n)]`.
* `unequal`: different patience gives some share above `1/n` and some below.
* `factor_shares`: dividends are the share `α` of output and wages `1 - α`.

**Welfare, representative case, `s = s*`** (Stages 981, 982, 1002, 1017). For a discount factor
`β ∈ (0, 1)` with `s = s* = α β δ / (1 - β (1 - δ))` (`patient_stationary` restates the
stationary equilibrium with saving share `s*`):

* `no_overaccumulation`: the stationary intensity is below the golden rule, and stationary
  consumption per worker is at most the golden-rule level.
* `planner_optimal`: no feasible per-worker path from the stationary intensity beats staying.
* `decentralised`: a representative household at the stationary prices consumes the planner's
  consumption and meets its Euler equation. No interest-bearing claim appears.
* `planner_is_equilibrium`, `equilibrium_is_planner`: for the economy's technology, a planner
  path meeting Euler and transversality is a competitive equilibrium of the one-household
  ownership economy, and conversely (Stage 1002).

Status: **PARTIAL.** Every statement above is **PROVED**. The market and transfer results hold
for the many-household equilibrium of Stage 1021. The welfare results hold only in the
representative, per-worker economy at `s = s*`; the distribution results only at the stationary
equilibrium.

**Not claimed here (OPEN).** Pareto efficiency, or any welfare ranking, of the many-household
equilibrium: `κ_i` and `s` are given, not chosen, and consumption is not split by type. Welfare
along the transition. Whether the grant (`λ < 1`) raises any social welfare function: it is a
transfer, and this stage only measures it. A first or second welfare theorem for the economy with
several saving households.
-/

noncomputable section
open scoped BigOperators
open Finset Filter Topology

namespace DecentralWelfare
open VotedOwnership ConstrainedShares IntegratedFinite InfiniteEquilibrium ProductiveOwnershipEconomy

variable {I : Type*} [Fintype I] {e : ProductiveOwnershipEconomy I}
variable {K L w r γ : ℕ → ℝ} {ℓ x : ℕ → I → ℝ}

/-! ## Markets at every date -/

/-- **The enterprise maximises profit at the equilibrium prices.** -/
theorem firm_optimal (V : e.Valid) (E : e.Equilibrium K L w r γ ℓ x) (t : ℕ) (K' L' : ℝ)
    (hK' : 0 < K') (hL' : 0 < L') :
    EnterpriseInvest.profit e.A e.α (r t) (w t) K' L' ≤
      EnterpriseInvest.profit e.A e.α (r t) (w t) (K t) (L t) :=
  IntegratedFinite.firm_optimal V.hyp (iff_finite.1 E t) le_rfl K' L' hK' hL'

/-- **Zero profit.** -/
theorem zero_profit (E : e.Equilibrium K L w r γ ℓ x) (t : ℕ) :
    EnterpriseInvest.profit e.A e.α (r t) (w t) (K t) (L t) = 0 :=
  zero_profit_eq (iff_finite.1 E t) le_rfl

/-- **Dividends plus wages are output.** -/
theorem income_exhaust (E : e.Equilibrium K L w r γ ℓ x) (t : ℕ) :
    ∑ i, x t i * (r t * K t) + w t * L t = FactorPrices.output e.A e.α (K t) (L t) :=
  IntegratedFinite.income_exhaust (iff_finite.1 E t) le_rfl

/-- **Goods market.** -/
theorem goods_clear (E : e.Equilibrium K L w r γ ℓ x) (t : ℕ) :
    (1 - e.s) * FactorPrices.output e.A e.α (K t) (L t) +
        EnterpriseInvest.invest e.δ (K t) (K (t + 1)) =
      FactorPrices.output e.A e.α (K t) (L t) :=
  IntegratedFinite.goods_clear (iff_finite.1 E (t + 1)) (Nat.lt_succ_self t)

/-- **The units sold raise the investment.** -/
theorem financed (V : e.Valid) (E : e.Equilibrium K L w r γ ℓ x) (t : ℕ) :
    (1 - e.δ) * K t * γ t = EnterpriseInvest.invest e.δ (K t) (K (t + 1)) :=
  IntegratedFinite.financed V.hδ1 (iff_finite.1 E (t + 1)) (Nat.lt_succ_self t)

/-! ## Transfers -/

/-- **With all units sold, financing moves no value between households.** -/
theorem no_transfer_one (V : e.Valid) (hl : e.lam = 1) (E : e.Equilibrium K L w r γ ℓ x)
    (t : ℕ) :
    let xs := saveStep e.κ (x t)
    let Inv := EnterpriseInvest.invest e.δ (K t) (K (t + 1))
    PricedVote.clearPrice (γ t) 1 (fun j => Inv * xs j) = IntegratedIssuance.price e.δ (K t) ∧
      (∀ h, PricedVote.transfer (γ t) 1 (IntegratedIssuance.price e.δ (K t)) xs
        (fun j => Inv * xs j) h = 0) ∧
      PricedVote.pricedIssue (γ t) 1 xs (fun j => Inv * xs j) = x (t + 1) := by
  have := V.nonempty
  have E1 := iff_finite.1 E (t + 1)
  rw [hl] at E1
  exact IntegratedFinite.no_transfer_one V.hyp V.hs V.hδ1 V.hκ E1 (Nat.lt_succ_self t)

/-- **With `0 < λ < 1`, the equal grant is a value transfer.** -/
theorem grant_transfer (V : e.Valid) (hl0 : 0 < e.lam) (hl : e.lam < 1)
    (E : e.Equilibrium K L w r γ ℓ x) (t : ℕ) (h : I) :
    let xs := saveStep e.κ (x t)
    let V0 := IntegratedIssuance.price e.δ (K t)
    x (t + 1) = PricedVote.pricedIssue (γ t) e.lam xs (fun j => e.lam * γ t * V0 * xs j) ∧
      PricedVote.transfer (γ t) e.lam V0 xs (fun j => e.lam * γ t * V0 * xs j) h =
        V0 * (1 - e.lam) * γ t * (1 + e.lam * γ t) / (1 + γ t) *
          (1 / (Fintype.card I : ℝ) - xs h) ∧
      (PricedVote.transfer (γ t) e.lam V0 xs (fun j => e.lam * γ t * V0 * xs j) h = 0 ↔
        xs h = 1 / (Fintype.card I : ℝ)) := by
  intro xs V0
  have := V.nonempty
  have hγ := MainExistence.issue_pos V E t
  have hV0 : 0 < V0 := IntegratedIssuance.price_pos e.δ (K t) V.hδ1 (E.K_pos t)
  have hM := ManySaverReduce.mass_pos e.κ (x t) V.hκ (E.simplex t)
  have hxs : Simplex xs := saveStep_simplex e.κ (x t) (fun i => (V.hκ i).le) (E.simplex t).1 hM
  have hc : 0 < e.lam * γ t * V0 := mul_pos (mul_pos hl0 hγ) hV0
  refine ⟨?_, IntegratedIssuance.grant_transfer (γ t) e.lam V0 xs hγ.le hc hxs h,
    IntegratedIssuance.grant_transfer_zero_iff (γ t) e.lam V0 xs hγ hl0 hl hV0 hxs h⟩
  rw [E.shares t]
  exact IntegratedIssuance.stepK_priced (γ t) e.lam _ e.κ (x t) (fun i => (V.hκ i).le)
    (E.simplex t).1 hM hc

/-! ## Distribution at the stationary equilibrium -/

section Stationary
variable {Ks Ls ws rs γs : ℝ} {ℓs xs : I → ℝ}

/-- **More patient savers own more.** -/
theorem share_order (V : e.Valid) (hl : e.lam < 1) (S : e.Stationary Ks Ls ws rs γs ℓs xs)
    (i j : I) (hij : e.κ i < e.κ j) : xs i < xs j := by
  have := V.nonempty
  exact IntegratedWelfare.share_order V.hδ V.hδ1 V.hl0 hl V.hκ S i j hij

/-- **Nobody owns nothing.** -/
theorem share_floor (V : e.Valid) (hl : e.lam < 1) (S : e.Stationary Ks Ls ws rs γs ℓs xs)
    (i : I) : (1 - e.lam) * e.δ / (Fintype.card I : ℝ) ≤ xs i := by
  have := V.nonempty
  exact IntegratedWelfare.share_floor V.hδ V.hδ1 V.hl0 hl V.hκ S i

/-- **Nobody owns everything.** -/
theorem share_ceiling (V : e.Valid) (hl : e.lam < 1) (S : e.Stationary Ks Ls ws rs γs ℓs xs)
    (i : I) : xs i ≤ 1 - (1 - e.lam) * e.δ * (1 - 1 / (Fintype.card I : ℝ)) := by
  have := V.nonempty
  exact IntegratedWelfare.share_ceiling V.hδ V.hδ1 V.hl0 hl V.hκ S i

/-- **Different patience means unequal ownership.** -/
theorem unequal (V : e.Valid) (hl : e.lam < 1) (S : e.Stationary Ks Ls ws rs γs ℓs xs)
    (i j : I) (hij : e.κ i < e.κ j) :
    (∃ k, 1 / (Fintype.card I : ℝ) < xs k) ∧ ∃ k, xs k < 1 / (Fintype.card I : ℝ) := by
  have := V.nonempty
  exact IntegratedWelfare.unequal V.hδ V.hδ1 V.hl0 hl V.hκ S i j hij

/-- **Factor shares.** -/
theorem factor_shares (S : e.Stationary Ks Ls ws rs γs ℓs xs) :
    ∑ i, xs i * (rs * Ks) = e.α * FactorPrices.output e.A e.α Ks Ls ∧
      ws * Ls = (1 - e.α) * FactorPrices.output e.A e.α Ks Ls :=
  IntegratedWelfare.factor_shares S

/-! ## Welfare in the representative case, `s = s*` -/

/-- A stationary equilibrium of `e` with `s = s*` is one of the economy with saving share `s*`. -/
theorem patient_stationary {β : ℝ} (hsβ : e.s = LabourConverge.sstar e.α β e.δ)
    (S : e.Stationary Ks Ls ws rs γs ℓs xs) :
    IntegratedStationary.IsStationary e.μ e.m e.φ e.κ e.A e.α (LabourConverge.sstar e.α β e.δ)
      e.δ e.lam Ks Ls ws rs γs ℓs xs :=
  hsβ ▸ S

/-- **No over-accumulation.** -/
theorem no_overaccumulation (V : e.Valid) {β : ℝ} (hβ : 0 < β) (hβ1 : β < 1)
    (hsβ : e.s = LabourConverge.sstar e.α β e.δ) (S : e.Stationary Ks Ls ws rs γs ℓs xs) :
    Ks / Ls < GoldenCompare.kgold e.α e.A e.δ ∧
      e.A * (Ks / Ls) ^ e.α - e.δ * (Ks / Ls) ≤
        e.A * GoldenCompare.kgold e.α e.A e.δ ^ e.α - e.δ * GoldenCompare.kgold e.α e.A e.δ :=
  IntegratedWelfare.no_overaccumulation V.hyp hβ hβ1 V.hδ (patient_stationary hsβ S)

/-- **The stationary intensity is the planner's optimum from itself.** -/
theorem planner_optimal (V : e.Valid) {β : ℝ} (hβ : 0 < β) (hβ1 : β < 1)
    (hsβ : e.s = LabourConverge.sstar e.α β e.δ) (S : e.Stationary Ks Ls ws rs γs ℓs xs)
    (kk : ℕ → ℝ) (hkk0 : kk 0 = Ks / Ls) (hkk : ∀ t, 0 < kk t)
    (hcc : ∀ t, 0 < RamseySufficient.cons e.α e.A e.δ kk t) (U' : ℝ)
    (hU' : Tendsto (fun n => ∑ t ∈ range n,
      β ^ t * Real.log (RamseySufficient.cons e.α e.A e.δ kk t)) atTop (𝓝 U')) :
    U' ≤ Real.log (RamseyConcave.fK e.α e.A e.δ (Ks / Ls) - Ks / Ls) * (1 - β)⁻¹ :=
  IntegratedWelfare.planner_optimal V.hyp hβ hβ1 V.hδ (patient_stationary hsβ S) kk hkk0 hkk hcc U' hU'

/-- **Decentralisation at the stationary intensity.** -/
theorem decentralised (V : e.Valid) {β : ℝ} (hβ : 0 < β) (hβ1 : β < 1)
    (hsβ : e.s = LabourConverge.sstar e.α β e.δ) (S : e.Stationary Ks Ls ws rs γs ℓs xs)
    (t : ℕ) :
    RamseyDecentral.hcons (fun _ => DepreciationGolden.rgross e.α e.A e.δ (Ks / Ls))
        (fun _ => WageGrant.wage e.α e.A (Ks / Ls)) (fun _ => Ks / Ls) t =
        RamseyConcave.fK e.α e.A e.δ (Ks / Ls) - Ks / Ls ∧
      0 < RamseyConcave.fK e.α e.A e.δ (Ks / Ls) - Ks / Ls ∧
      β * DepreciationGolden.rgross e.α e.A e.δ (Ks / Ls) = 1 :=
  IntegratedWelfare.decentralised V.hyp hβ hβ1 V.hδ (patient_stationary hsβ S) t

end Stationary

/-! ## Planner and market, for the economy's technology -/

/-- **The planner's optimum is a competitive equilibrium (Stage 1002).** -/
theorem planner_is_equilibrium (e : ProductiveOwnershipEconomy I) {β : ℝ} (k a' : ℕ → ℝ) (hβ : 0 < β)
    (hk : ∀ t, 0 < k t) (hc : ∀ t, 0 < RamseySufficient.cons e.α e.A e.δ k t)
    (heu : ∀ t, RamseySufficient.cons e.α e.A e.δ k (t + 1) =
      β * DepreciationGolden.rgross e.α e.A e.δ (k (t + 1)) *
        RamseySufficient.cons e.α e.A e.δ k t)
    (htvc : Tendsto (fun T : ℕ => β ^ T * k (T + 1) / RamseySufficient.cons e.α e.A e.δ k T)
      atTop (𝓝 0))
    (h0 : a' 0 = k 0) (ha' : ∀ t, 0 ≤ a' t)
    (hc' : ∀ t, 0 < RamseyDecentral.hcons (fun s => DepreciationGolden.rgross e.α e.A e.δ (k s))
      (fun s => WageGrant.wage e.α e.A (k s)) a' t)
    (U U' : ℝ)
    (hU : Tendsto (fun n => ∑ t ∈ range n,
      β ^ t * Real.log (RamseySufficient.cons e.α e.A e.δ k t)) atTop (𝓝 U))
    (hU' : Tendsto (fun n => ∑ t ∈ range n, β ^ t *
      Real.log (RamseyDecentral.hcons (fun s => DepreciationGolden.rgross e.α e.A e.δ (k s))
        (fun s => WageGrant.wage e.α e.A (k s)) a' t)) atTop (𝓝 U')) :
    U' ≤ U :=
  RamseyDecentral.planner_is_equilibrium e.α e.A β e.δ k a' hβ hk hc heu htvc h0 ha' hc' U U'
    hU hU'

/-- **A competitive equilibrium is optimal for the planner (Stage 1002).** -/
theorem equilibrium_is_planner (V : e.Valid) {β K0 : ℝ} (k kk : ℕ → ℝ) (hβ : 0 < β)
    (hk0 : k 0 = K0) (hkk0 : kk 0 = K0) (hk : ∀ t, 0 < k t) (hkk : ∀ t, 0 < kk t)
    (hc : ∀ t, 0 < RamseyDecentral.hcons (fun s => DepreciationGolden.rgross e.α e.A e.δ (k s))
      (fun s => WageGrant.wage e.α e.A (k s)) k t)
    (hcc : ∀ t, 0 < RamseySufficient.cons e.α e.A e.δ kk t)
    (heu : ∀ t, RamseyDecentral.hcons (fun s => DepreciationGolden.rgross e.α e.A e.δ (k s))
        (fun s => WageGrant.wage e.α e.A (k s)) k (t + 1) =
      β * DepreciationGolden.rgross e.α e.A e.δ (k (t + 1)) *
        RamseyDecentral.hcons (fun s => DepreciationGolden.rgross e.α e.A e.δ (k s))
          (fun s => WageGrant.wage e.α e.A (k s)) k t)
    (htvc : Tendsto (fun T : ℕ => β ^ T * k (T + 1) /
      RamseyDecentral.hcons (fun s => DepreciationGolden.rgross e.α e.A e.δ (k s))
        (fun s => WageGrant.wage e.α e.A (k s)) k T) atTop (𝓝 0))
    (U U' : ℝ)
    (hU : Tendsto (fun n => ∑ t ∈ range n, β ^ t *
      Real.log (RamseyDecentral.hcons (fun s => DepreciationGolden.rgross e.α e.A e.δ (k s))
        (fun s => WageGrant.wage e.α e.A (k s)) k t)) atTop (𝓝 U))
    (hU' : Tendsto (fun n => ∑ t ∈ range n,
      β ^ t * Real.log (RamseySufficient.cons e.α e.A e.δ kk t)) atTop (𝓝 U')) :
    U' ≤ U :=
  RamseyDecentral.equilibrium_is_planner e.α e.A β e.δ K0 k kk V.hα V.hα1 V.hA hβ hk0 hkk0 hk
    hkk hc hcc heu htvc U U' hU hU'

end DecentralWelfare

#print axioms DecentralWelfare.firm_optimal
#print axioms DecentralWelfare.zero_profit
#print axioms DecentralWelfare.income_exhaust
#print axioms DecentralWelfare.goods_clear
#print axioms DecentralWelfare.financed
#print axioms DecentralWelfare.no_transfer_one
#print axioms DecentralWelfare.grant_transfer
#print axioms DecentralWelfare.share_order
#print axioms DecentralWelfare.share_floor
#print axioms DecentralWelfare.share_ceiling
#print axioms DecentralWelfare.unequal
#print axioms DecentralWelfare.factor_shares
#print axioms DecentralWelfare.patient_stationary
#print axioms DecentralWelfare.no_overaccumulation
#print axioms DecentralWelfare.planner_optimal
#print axioms DecentralWelfare.decentralised
#print axioms DecentralWelfare.planner_is_equilibrium
#print axioms DecentralWelfare.equilibrium_is_planner
