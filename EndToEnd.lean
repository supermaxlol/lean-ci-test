/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import Mathlib
import DomainAtlas

/-!
# The end-to-end productive-ownership theorem (Stage 1028)

Setting: a valid economy `e` of Stage 1024 with `λ < 1` (the domain of Stage 1027). The
primitives are household types with masses `μ_i`, leisure weights `φ_i`, incomes `m_i` used in
the hours decision and saving fractions `κ_i`; technology `A K^α L^(1-α)`; depreciation `δ`;
saving share `s`; sold fraction `λ`; technology growth `g`; start `(K0, x0)`. Write `n` for the
number of household types, `γ* = δ / (1 - δ)` and `k_s = (s A / δ)^(1/(1-α))`.

This stage proves nothing new. It assembles Stages 1025, 1026 and 1027 into one theorem about
one object. Each component is a named proposition about `e`, proved by import.

**Components.**

* `OutputDerived`: in every equilibrium, at every date, labour is the within-period labour
  equilibrium at that date's capital, hours are optimal at the wage, output is the derived output
  `A K^α (Leq K)^(1-α)` of Stage 1018, it is positive, and wages plus rents exhaust it
  (Stage 1025's `derived`).
* `UniqueEquilibrium`: from `(K0, x0)` there is exactly one infinite-horizon equilibrium
  (Stages 1021, 1025).
* `IssuanceFinances`: in every equilibrium, at every date, the unit price
  `p_t = (1 - δ) K_t` is positive, the issuance rate `γ_t` is positive, and `p_t γ_t` equals
  investment; goods clear; dividends `x_{t,i} r_t K_t` plus wages are output; profit is zero
  (Stages 1013, 1014, 1026). No asset other than ownership units exists, so no interest is paid:
  the return on ownership is the rent on capital.
* `StationaryUnique`: exactly one stationary equilibrium, with issuance rate `γ*`, intensity
  `k_s`, and shares strictly ordered by `κ` (Stages 1015, 1017, 1027).
* `GlobalConvergence`: every equilibrium, from any start, converges to it in capital, labour,
  the wage, the rent, the issuance rate and every share (Stage 1016). This is the global
  convergence proved there; nothing beyond it is assumed.
* `ShareFloor`: from date one every share is at least `(1 - λ) γ_{t-1} / (n (1 + γ_{t-1})) > 0`,
  and every stationary share is at least `(1 - λ) δ / n > 0` (Stages 1013, 1017).
* `PatientRamsey`: if `s = s*` for a discount factor `β ∈ (0, 1)`, the stationary intensity is
  the patient Ramsey intensity `K*_δ` and the gross return on ownership `1 - δ + r` is `1/β`;
  every equilibrium path converges to that intensity and that return (Stages 1015, 1021).
* `BalancedGrowth`: with technology `(1 + g)^t` a balanced growth path exists, with issuance rate
  `(δ + g) / (1 - δ)` and output growing at the exogenous rate `g`, and every growth equilibrium
  converges to it (Stage 1022).
* `StationaryPlanner`: with `s = s*`, at the stationary equilibrium a representative household
  at the market prices consumes the planner's consumption and meets its Euler equation, and no
  feasible per-worker path from the stationary intensity beats staying (log utility; Stages 1002,
  1017, 1026).
* `RepresentativePlanner`: for the economy's technology, a competitive equilibrium of the
  one-household ownership economy that meets the Euler equation and transversality is optimal for
  the planner (log utility; Stage 1002's `equilibrium_is_planner`, restated in Stage 1026).

**The theorem.** `productive_ownership` is the conjunction of all ten, for a valid economy with
`λ < 1`.

## Scope

**PROVED** (for the economy of Stage 1024 with `λ < 1`): every component above. Output from
technology and equilibrium labour. Existence and uniqueness of the infinite-horizon equilibrium.
Financing of investment by issuing ownership units at the unit price `(1 - δ) K_t`, with no
interest-bearing claim. A unique stationary equilibrium and global convergence to it. A positive
floor under every share. The patient Ramsey intensity and the return `1/β` when `s = s*`.
Balanced growth at the exogenous rate `g`. Planner optimality of the market outcome in the
representative case. Comparative statics of the stationary state on the domain (Stage 1027).

**PARTIAL.**

* Saving is the constant share `s`, and the fractions `κ_i` and incomes `m_i` are given numbers
  in the integrated economy. The fixed point that makes them the outcome of the households'
  intertemporal problems at equilibrium prices is not built.
* Optimal saving is proved only for a representative household with bounded continuous utility:
  a unique continuous optimal policy for bounded, strictly concave, nondecreasing utility
  (Stages 1020-1021, `InfiniteOptimal.optimal_unique`, `InfiniteOptimal.pol_continuous`). That
  policy is not decentralised into the integrated economy.
* With log utility, planner optimality is proved by sufficiency (Euler equation and
  transversality imply optimality, Stage 1002) and at the stationary state; existence of an
  optimal plan and of a policy function for log utility are **OPEN**.
* The price `(1 - δ) K_t` is the fair, transfer-free clearing price only when every new unit is
  sold (`λ = 1`, Stage 1026's `no_transfer_one`). With `λ < 1` the equal grant of the fraction
  `1 - λ` of new units is a value transfer (Stage 1026's `grant_transfer`), and that transfer pays
  for the floor.
* The welfare results hold in the representative, per-worker economy at `s = s*`, not for the
  many-household equilibrium.

**NEGATIVE.**

* Endogenous growth for this technology: with `α < 1` the long-run growth rate is the given `g`
  whatever `s`, `κ` or `λ` (Stage 1022's `saving_level_not_growth`).
* The transfer-free case `λ = 1` loses the floor and the unique split: the less patient share
  tends to zero, and with two or more types the stationary split is not unique (Stage 1027's
  `lambda_one_no_floor`, `lambda_one_not_unique`, `lambda_one_continuum`).
* `δ = 0`, `δ = 1` and `δ + g ≤ 0` break the stationary state, the financing and balanced growth
  (Stage 1027).

**OPEN.** Optimal saving with endogenous prices in the many-household economy. Dividend income in
the hours decision. Pareto efficiency, or any welfare ranking, of the many-household equilibrium.

**The core scope is frozen here.** Later stages may add results outside this scope, but they do
not change the statement of `productive_ownership`.

Status: **PARTIAL.** Every component is **PROVED** for the economy of Stage 1024. The partial
points are the given saving share, fractions and incomes, as listed above.

**Not claimed here.** That saving, the fractions `κ_i` or the incomes `m_i` are endogenous.
That growth is endogenous. Any result for `λ = 1` beyond the failure cases.
-/

noncomputable section
open scoped BigOperators
open Finset Filter Topology

namespace EndToEnd
open VotedOwnership ConstrainedShares FactorPrices LabourAllTypes LabourTransition
  InfiniteEquilibrium BalancedGrowthPath ManySaverReduce ProductiveOwnershipEconomy
  DepreciationGolden

variable {I : Type*} [Fintype I]

/-! ## The components -/

/-- (1) Output is derived from technology and equilibrium labour, at every date. -/
def OutputDerived (e : ProductiveOwnershipEconomy I) : Prop :=
  ∀ K L w r γ : ℕ → ℝ, ∀ ℓ x : ℕ → I → ℝ, e.Equilibrium K L w r γ ℓ x → ∀ t,
    L t = e.labourAt (K t) ∧ (∀ i, ℓ t i = lopt (w t) (e.m i) (e.φ i)) ∧
    output e.A e.α (K t) (L t) = e.derivedOutput (K t) ∧ 0 < e.derivedOutput (K t) ∧
    w t * L t + r t * K t = e.derivedOutput (K t)

/-- (2) Exactly one infinite-horizon equilibrium from `(K0, x0)`. -/
def UniqueEquilibrium (e : ProductiveOwnershipEconomy I) : Prop :=
  (∃ K L w r γ : ℕ → ℝ, ∃ ℓ x : ℕ → I → ℝ,
    e.Equilibrium K L w r γ ℓ x ∧ K 0 = e.K0 ∧ x 0 = e.x0) ∧
  ∀ K L w r γ K' L' w' r' γ' : ℕ → ℝ, ∀ ℓ x ℓ' x' : ℕ → I → ℝ,
    e.Equilibrium K L w r γ ℓ x → K 0 = e.K0 → x 0 = e.x0 →
    e.Equilibrium K' L' w' r' γ' ℓ' x' → K' 0 = e.K0 → x' 0 = e.x0 →
      K = K' ∧ L = L' ∧ w = w' ∧ r = r' ∧ γ = γ' ∧ ℓ = ℓ' ∧ x = x'

/-- (3) Issuing ownership units at the unit price finances investment; no interest is paid. -/
def IssuanceFinances (e : ProductiveOwnershipEconomy I) : Prop :=
  ∀ K L w r γ : ℕ → ℝ, ∀ ℓ x : ℕ → I → ℝ, e.Equilibrium K L w r γ ℓ x → ∀ t,
    0 < IntegratedIssuance.price e.δ (K t) ∧ 0 < γ t ∧
    IntegratedIssuance.price e.δ (K t) * γ t = EnterpriseInvest.invest e.δ (K t) (K (t + 1)) ∧
    (1 - e.s) * output e.A e.α (K t) (L t) + EnterpriseInvest.invest e.δ (K t) (K (t + 1)) =
      output e.A e.α (K t) (L t) ∧
    ∑ i, x t i * (r t * K t) + w t * L t = output e.A e.α (K t) (L t) ∧
    EnterpriseInvest.profit e.A e.α (r t) (w t) (K t) (L t) = 0

/-- (4) Exactly one stationary equilibrium, with rate `γ*`, intensity `k_s` and shares ordered
by `κ`. -/
def StationaryUnique (e : ProductiveOwnershipEconomy I) : Prop :=
  (∃ K L w r γ : ℝ, ∃ ℓ x : I → ℝ, e.Stationary K L w r γ ℓ x ∧ γ = e.δ / (1 - e.δ)) ∧
  (∀ K L w r γ K' L' w' r' γ' : ℝ, ∀ ℓ x ℓ' x' : I → ℝ,
    e.Stationary K L w r γ ℓ x → e.Stationary K' L' w' r' γ' ℓ' x' →
      K = K' ∧ L = L' ∧ w = w' ∧ r = r' ∧ γ = γ' ∧ ℓ = ℓ' ∧ x = x') ∧
  ∀ K L w r γ : ℝ, ∀ ℓ x : I → ℝ, e.Stationary K L w r γ ℓ x →
    K / L = ks e.A e.α e.s e.δ ∧ ∀ i j, e.κ i < e.κ j → x i < x j

/-- (5) Every equilibrium converges to the stationary equilibrium. -/
def GlobalConvergence (e : ProductiveOwnershipEconomy I) : Prop :=
  ∀ Ks Ls ws rs γs : ℝ, ∀ ℓs xs : I → ℝ, e.Stationary Ks Ls ws rs γs ℓs xs →
  ∀ K L w r γ : ℕ → ℝ, ∀ ℓ x : ℕ → I → ℝ, e.Equilibrium K L w r γ ℓ x →
    Tendsto K atTop (𝓝 Ks) ∧ Tendsto L atTop (𝓝 Ls) ∧ Tendsto w atTop (𝓝 ws) ∧
    Tendsto r atTop (𝓝 rs) ∧ Tendsto γ atTop (𝓝 (e.δ / (1 - e.δ))) ∧
    ∀ i, Tendsto (fun t => x t i) atTop (𝓝 (xs i))

/-- (6) Every share stays above a positive floor. -/
def ShareFloor (e : ProductiveOwnershipEconomy I) : Prop :=
  (∀ K L w r γ : ℕ → ℝ, ∀ ℓ x : ℕ → I → ℝ, e.Equilibrium K L w r γ ℓ x → ∀ t i,
    cc I (γ t) e.lam / (1 + γ t) ≤ x (t + 1) i ∧ 0 < cc I (γ t) e.lam / (1 + γ t)) ∧
  ∀ Ks Ls ws rs γs : ℝ, ∀ ℓs xs : I → ℝ, e.Stationary Ks Ls ws rs γs ℓs xs → ∀ i,
    (1 - e.lam) * e.δ / (Fintype.card I : ℝ) ≤ xs i ∧
      0 < (1 - e.lam) * e.δ / (Fintype.card I : ℝ)

/-- (7) With `s = s*`, the patient Ramsey intensity and the return `1/β`, at the stationary
equilibrium and in the limit of every equilibrium. -/
def PatientRamsey (e : ProductiveOwnershipEconomy I) : Prop :=
  ∀ β : ℝ, 0 < β → β < 1 → e.s = LabourConverge.sstar e.α β e.δ →
    (∀ Ks Ls ws rs γs : ℝ, ∀ ℓs xs : I → ℝ, e.Stationary Ks Ls ws rs γs ℓs xs →
      Ks / Ls = kstar_d e.α e.A β e.δ ∧ β * (1 - e.δ + rs) = 1) ∧
    ∀ Ks Ls ws rs γs : ℝ, ∀ ℓs xs : I → ℝ, e.Stationary Ks Ls ws rs γs ℓs xs →
    ∀ K L w r γ : ℕ → ℝ, ∀ ℓ x : ℕ → I → ℝ, e.Equilibrium K L w r γ ℓ x →
      Tendsto (fun t => K t / L t) atTop (𝓝 (kstar_d e.α e.A β e.δ)) ∧
      Tendsto (fun t => β * (1 - e.δ + r t)) atTop (𝓝 1)

/-- (8) Balanced growth at the exogenous rate `g`. -/
def BalancedGrowth (e : ProductiveOwnershipEconomy I) : Prop :=
  (∃ ks Ls ws rs γs : ℝ, ∃ ℓs xs : I → ℝ,
    e.DetrendedStationary ks Ls ws rs γs ℓs xs ∧
    e.GrowthEquilibrium (fun t => ks * tech e.g t) (fun _ => Ls) (fun t => ws * tech e.g t)
      (fun _ => rs) (fun _ => γs) (fun _ => ℓs) (fun _ => xs) ∧
    γs = (e.δ + e.g) / (1 - e.δ) ∧
    ∀ t, output e.A e.α (ks * tech e.g t) (tech e.g t * Ls) =
      output e.A e.α ks Ls * tech e.g t) ∧
  ∀ ks Ls ws rs γs : ℝ, ∀ ℓs xs : I → ℝ, e.DetrendedStationary ks Ls ws rs γs ℓs xs →
  ∀ K L w r γ : ℕ → ℝ, ∀ ℓ x : ℕ → I → ℝ, e.GrowthEquilibrium K L w r γ ℓ x →
    Tendsto (fun t => K t / tech e.g t) atTop (𝓝 ks) ∧ Tendsto L atTop (𝓝 Ls) ∧
    Tendsto (fun t => w t / tech e.g t) atTop (𝓝 ws) ∧ Tendsto r atTop (𝓝 rs) ∧
    Tendsto γ atTop (𝓝 ((e.δ + e.g) / (1 - e.δ))) ∧
    (∀ i, Tendsto (fun t => x t i) atTop (𝓝 (xs i))) ∧
    Tendsto (fun t => K (t + 1) / K t) atTop (𝓝 (1 + e.g))

/-- (9) With `s = s*`, the stationary market outcome is the planner's, in the representative
per-worker economy with log utility. -/
def StationaryPlanner (e : ProductiveOwnershipEconomy I) : Prop :=
  ∀ β : ℝ, 0 < β → β < 1 → e.s = LabourConverge.sstar e.α β e.δ →
  ∀ Ks Ls ws rs γs : ℝ, ∀ ℓs xs : I → ℝ, e.Stationary Ks Ls ws rs γs ℓs xs →
    (∀ t, RamseyDecentral.hcons (fun _ => rgross e.α e.A e.δ (Ks / Ls))
        (fun _ => WageGrant.wage e.α e.A (Ks / Ls)) (fun _ => Ks / Ls) t =
        RamseyConcave.fK e.α e.A e.δ (Ks / Ls) - Ks / Ls ∧
      0 < RamseyConcave.fK e.α e.A e.δ (Ks / Ls) - Ks / Ls ∧
      β * rgross e.α e.A e.δ (Ks / Ls) = 1) ∧
    ∀ kk : ℕ → ℝ, kk 0 = Ks / Ls → (∀ t, 0 < kk t) →
      (∀ t, 0 < RamseySufficient.cons e.α e.A e.δ kk t) → ∀ U' : ℝ,
      Tendsto (fun n => ∑ t ∈ range n,
        β ^ t * Real.log (RamseySufficient.cons e.α e.A e.δ kk t)) atTop (𝓝 U') →
      U' ≤ Real.log (RamseyConcave.fK e.α e.A e.δ (Ks / Ls) - Ks / Ls) * (1 - β)⁻¹

/-- (10) A competitive equilibrium of the one-household ownership economy, for the economy's
technology, that meets Euler and transversality is optimal for the planner (log utility). -/
def RepresentativePlanner (e : ProductiveOwnershipEconomy I) : Prop :=
  ∀ β K0 : ℝ, ∀ k kk : ℕ → ℝ, 0 < β → k 0 = K0 → kk 0 = K0 → (∀ t, 0 < k t) →
    (∀ t, 0 < kk t) →
    (∀ t, 0 < RamseyDecentral.hcons (fun s => rgross e.α e.A e.δ (k s))
      (fun s => WageGrant.wage e.α e.A (k s)) k t) →
    (∀ t, 0 < RamseySufficient.cons e.α e.A e.δ kk t) →
    (∀ t, RamseyDecentral.hcons (fun s => rgross e.α e.A e.δ (k s))
        (fun s => WageGrant.wage e.α e.A (k s)) k (t + 1) =
      β * rgross e.α e.A e.δ (k (t + 1)) *
        RamseyDecentral.hcons (fun s => rgross e.α e.A e.δ (k s))
          (fun s => WageGrant.wage e.α e.A (k s)) k t) →
    Tendsto (fun T : ℕ => β ^ T * k (T + 1) /
      RamseyDecentral.hcons (fun s => rgross e.α e.A e.δ (k s))
        (fun s => WageGrant.wage e.α e.A (k s)) k T) atTop (𝓝 0) →
    ∀ U U' : ℝ,
    Tendsto (fun n => ∑ t ∈ range n, β ^ t *
      Real.log (RamseyDecentral.hcons (fun s => rgross e.α e.A e.δ (k s))
        (fun s => WageGrant.wage e.α e.A (k s)) k t)) atTop (𝓝 U) →
    Tendsto (fun n => ∑ t ∈ range n,
      β ^ t * Real.log (RamseySufficient.cons e.α e.A e.δ kk t)) atTop (𝓝 U') →
    U' ≤ U

/-! ## Each component, by import -/

variable {e : ProductiveOwnershipEconomy I}

theorem outputDerived (V : e.Valid) : OutputDerived e :=
  fun _ _ _ _ _ _ _ E t => MainExistence.derived V E t

theorem uniqueEquilibrium (V : e.Valid) : UniqueEquilibrium e :=
  MainExistence.exists_unique V

theorem issuanceFinances (V : e.Valid) : IssuanceFinances e :=
  fun _ _ _ _ _ _ _ E t =>
    ⟨IntegratedIssuance.price_pos _ _ V.hδ1 (E.K_pos t), MainExistence.issue_pos V E t,
      DecentralWelfare.financed V E t, DecentralWelfare.goods_clear E t,
      DecentralWelfare.income_exhaust E t, DecentralWelfare.zero_profit E t⟩

theorem stationaryUnique (V : e.Valid) (hl : e.lam < 1) : StationaryUnique e :=
  ⟨(DomainAtlas.stationary_unique ⟨V, hl⟩).1, (DomainAtlas.stationary_unique ⟨V, hl⟩).2,
    fun _ _ _ _ _ _ _ S => ⟨DomainAtlas.intensity_eq ⟨V, hl⟩ S,
      DomainAtlas.share_order ⟨V, hl⟩ S⟩⟩

theorem globalConvergence (V : e.Valid) (hl : e.lam < 1) : GlobalConvergence e :=
  fun _ _ _ _ _ _ _ S _ _ _ _ _ _ _ E => DomainAtlas.converges ⟨V, hl⟩ S E

theorem shareFloor (V : e.Valid) (hl : e.lam < 1) : ShareFloor e :=
  MainExistence.floor V hl

theorem patientRamsey (V : e.Valid) (hl : e.lam < 1) : PatientRamsey e :=
  fun _ hβ hβ1 hsβ =>
    ⟨fun _ _ _ _ _ _ _ S =>
      have h := IntegratedStationary.sstar_intensity V.hyp hβ hβ1 V.hδ
        (DecentralWelfare.patient_stationary hsβ S)
      ⟨h.1, h.2.2⟩,
    fun _ _ _ _ _ _ _ S _ _ _ _ _ _ _ E => MainExistence.patient_limit V hl hβ hβ1 hsβ S E⟩

theorem balancedGrowth (V : e.Valid) (hl : e.lam < 1) : BalancedGrowth e :=
  MainExistence.balanced V hl

theorem stationaryPlanner (V : e.Valid) : StationaryPlanner e :=
  fun _ hβ hβ1 hsβ _ _ _ _ _ _ _ S =>
    ⟨fun t => DecentralWelfare.decentralised V hβ hβ1 hsβ S t,
      fun kk hkk0 hkk hcc U' hU' =>
        DecentralWelfare.planner_optimal V hβ hβ1 hsβ S kk hkk0 hkk hcc U' hU'⟩

theorem representativePlanner (V : e.Valid) : RepresentativePlanner e :=
  fun _ _ k kk hβ hk0 hkk0 hk hkk hc hcc heu htvc U U' hU hU' =>
    DecentralWelfare.equilibrium_is_planner V k kk hβ hk0 hkk0 hk hkk hc hcc heu htvc U U' hU hU'

/-! ## The end-to-end theorem -/

/-- **The end-to-end productive-ownership theorem.** For a valid economy with `λ < 1`: output is
derived from technology and equilibrium labour; a unique infinite-horizon equilibrium exists, in
which issuing ownership units at the unit price `(1 - δ) K_t` finances investment and no interest
is paid; there is a unique stationary equilibrium, every equilibrium converges to it, and every
share stays above a positive floor; with `s = s*` the stationary intensity is the patient Ramsey
intensity and the return on ownership is `1/β`; there is balanced growth at the exogenous rate
`g`; and in the representative case the market outcome is the planner's. Saving is the constant
share `s`, and the fractions `κ_i` and the incomes `m_i` are given. -/
theorem productive_ownership (V : e.Valid) (hl : e.lam < 1) :
    OutputDerived e ∧ UniqueEquilibrium e ∧ IssuanceFinances e ∧ StationaryUnique e ∧
      GlobalConvergence e ∧ ShareFloor e ∧ PatientRamsey e ∧ BalancedGrowth e ∧
      StationaryPlanner e ∧ RepresentativePlanner e :=
  ⟨outputDerived V, uniqueEquilibrium V, issuanceFinances V, stationaryUnique V hl,
    globalConvergence V hl, shareFloor V hl, patientRamsey V hl, balancedGrowth V hl,
    stationaryPlanner V, representativePlanner V⟩

end EndToEnd

#print axioms EndToEnd.outputDerived
#print axioms EndToEnd.uniqueEquilibrium
#print axioms EndToEnd.issuanceFinances
#print axioms EndToEnd.stationaryUnique
#print axioms EndToEnd.globalConvergence
#print axioms EndToEnd.shareFloor
#print axioms EndToEnd.patientRamsey
#print axioms EndToEnd.balancedGrowth
#print axioms EndToEnd.stationaryPlanner
#print axioms EndToEnd.representativePlanner
#print axioms EndToEnd.productive_ownership
