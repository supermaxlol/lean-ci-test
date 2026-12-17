/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Shehzad Ahmed
-/
import CanonicalJointTuple
import MultiSectorProductionNetwork
import AutomationOwnership
import OwnerSavingPath
import ShareConvergence

/-!
# Multi-sector, post-wage and stability (Stage 1778)

Integrated in v2.34. Residual 10 of
`RESIDUAL_FEASIBILITY_AUDIT.md`, roadmap stage 1778. Stage 1770
is imported, and `canonical_tuple_sector_income` states the
sector allocation, non-labour income and saving share
conclusions at the canonical tuple itself, applying Stage
1770 `equilibrium_derived_coordinates`. The sector network,
post-wage and stability legs below are still stated locally.
Identification of those legs with the canonical tuple is
OPEN: the local network carries an input-output structure and
final demand with no canonical counterpart, canonical sector
allocations sum to productive capital rather than serving
final demand, canonical non-labour income includes endowment
income on top of dividends by share, and no convergence
statement for canonical coordinates is proved here.
Legs from Stages 1723--1725 are recomposed here from the
published base, not imported.
`canonical_tuple_bridge` additionally records Stage 1770's
strong joint equilibrium witness as non-vacuity only; it does
not identify the local headline with that tuple.

**Canonical discipline.** Primitives (supplied, legitimately): the
sector network `N` with admissibility, household ownership shares
`θ` and wage shares `wsh` as distributions, revenue `R`, the
Stage 1006/1117 hypotheses with patience `β` and depreciation
`δ`, initial capital `K0`, and the issuance rule parameters
`γ, lam, n`. Derived outcomes (never supplied fields): the sector
allocation (the unique gross output serving final demand), the
post-wage income profile at labour share `0`, the dated saving
share, rent and ownership path, and their limits. The stability
hypothesis `hratio` (capital-output ratio convergence on the
owner path) is a named hypothesis of the conditional theorem, not
a supplied field and not discharged here.

**Headline (PARTIAL, conditional).**
`multi_sector_post_wage_stability_PARTIAL`: (i) sector projection
-- the derived allocation is non-negative, serves final demand,
dominates it sectorwise, and is the unique such vector
(Stage 1347 `gross_exists_unique`, `gross_ge_final`); (ii)
post-wage projection -- at labour share `0` income is the
ownership share of revenue and totals revenue
(Stage 251 `AutomationOwnership.income`, `income_total`);
(iii) conditional joint stability -- under ratio convergence
`K_t / Y_t → s* / δ` and equalising issuance `lam < 1` with
issuance bounded below, the triple (dated saving share, ownership
share, rent) converges jointly to `(s*, 1 / n, α / (s* / δ))`,
composing Stage 1117 `share_eq_sstar_iff`, `rk_mul`, `Ko_pos`,
`Yk_pos` and Stage 435 `ShareConvergence.converges`.

**Kill criterion applied.** Roadmap gate for this stage requires
ratio convergence discharged from owner-path dynamics, not
assumed. Unconditional convergence of the owner path `Ko` for
`δ < 1` is not in the base (Stage 1117 states it as not claimed;
Stage 1009 converges the different constant-share path), and
identifying those paths or adding a supplied contraction field
would be a new supplied identification. Per the kill criterion
the convergence leg stays explicitly conditional and the label
is PARTIAL. Sector prices, final demand derived from household
choices, derivation of labour share `0` from firm choice, and
identification of sector gross output with scalar output are
likewise not claimed.

**Supplied vs derived.**

| Object | Status in this stage |
| --- | --- |
| Network `N`, admissibility, final demand inside `N` | Supplied primitives |
| Shares `θ, wsh` summing to `1`, revenue `R` | Supplied distributions / scalar |
| Labour share `0` | Imposed regime restriction, not derived |
| Hypotheses `H`, `β, δ, K0`, issuance `γ, lam, n, x0` | Supplied (base hypotheses) |
| Ratio convergence `hratio` | Named stability hypothesis; conditional, not discharged |
| Sector allocation and uniqueness/domination | Derived (`sectorAllocation`, Stage 1347) |
| Post-wage income `= θ h * R`, total `= R` | Derived in-proof (Stage 251) |
| Joint convergence of (share, ownership, rent) | Derived conditional on `hratio` and `lam < 1` |
| Sector allocation, income and saving share conclusions at the Stage 1770 tuple | Derived there, composing Stage 1770 |
| Discharging `hratio`; sector prices; derived final demand; deriving labour share `0`; identification of the local legs with the tuple; convergence of canonical coordinates | Not claimed; PARTIAL residual, OPEN for the mismatch stated above |

**NEGATIVE.** Pure pro-rata issuance (`lam = 1`) freezes ownership
shares (Stage 435 `pro_rata_fixed`), so from `x0 ≠ 1 / n` there is
no convergence to the equal share: stability is a property of the
equalising rule, not of issuance as such. A second boundary is
retained in the base: productivity is not feasibility
(Stage 1347 `negative_productive_not_feasible`).

**Non-vacuity.** At `α = β = δ = 1 / 2`, `s* = 1 / 6`, the
stationary ratio is `1 / 3` and the dated share at that ratio
equals `s*`; the two-sector witness network is admissible with a
unique serving gross output; post-wage shares `(3 / 8, 5 / 8)` at
revenue `8` give incomes `3` and `5`.

**Status: PARTIAL (conditional). Sector and post-wage legs as
derived projections and joint convergence under named stability
hypotheses proved, with sector, income and saving conclusions
stated at the Stage 1770 tuple; discharging ratio convergence
and identification of the local legs with that tuple not
claimed, OPEN above.**
-/

namespace MultiSectorPostWageStability

open Filter Topology

/-- Derived sector allocation: the unique non-negative gross
output serving the network's final demand (Stage 1347). An output
of the primitive network, not a supplied field. -/
noncomputable def sectorAllocation {ι κ : Type*} [Fintype ι]
    [Fintype κ] (N : MultiSectorProductionNetwork.Network ι κ)
    (hN : MultiSectorProductionNetwork.Admissible N) : ι → ℝ :=
  Classical.choose
    (MultiSectorProductionNetwork.gross_exists_unique N hN)

/-- The derived allocation is non-negative, serves final demand,
dominates it sectorwise, and is unique with those properties. -/
theorem sectorAllocation_spec {ι κ : Type*} [Fintype ι] [Fintype κ]
    (N : MultiSectorProductionNetwork.Network ι κ)
    (hN : MultiSectorProductionNetwork.Admissible N) :
    (∀ j, 0 ≤ sectorAllocation N hN j) ∧
    MultiSectorProductionNetwork.Serves N (sectorAllocation N hN) ∧
    (∀ j, N.finalDemand j ≤ sectorAllocation N hN j) ∧
    (∀ y : ι → ℝ, (∀ j, 0 ≤ y j) →
      MultiSectorProductionNetwork.Serves N y →
      y = sectorAllocation N hN) := by
  obtain ⟨⟨hx0, hxserves⟩, huniq⟩ := Classical.choose_spec
    (MultiSectorProductionNetwork.gross_exists_unique N hN)
  exact ⟨hx0, hxserves,
    fun j => MultiSectorProductionNetwork.gross_ge_final
      N hN.A_nonneg _ hx0 hxserves j,
    fun y hy0 hyserves => huniq y ⟨hy0, hyserves⟩⟩

/-- Post-wage income profile: Stage 251 income at labour share
`0`, as a derived function of the ownership distribution. -/
noncomputable def postWageIncome {H : Type*} [Fintype H]
    (wsh θ : H → ℝ) (R : ℝ) (h : H) : ℝ :=
  AutomationOwnership.income wsh θ R 0 h

/-- Post-wage projection: income is the ownership share of
revenue, and total income is revenue. -/
theorem postWageIncome_spec {H : Type*} [Fintype H]
    (wsh θ : H → ℝ) (R : ℝ)
    (hw : ∑ h, wsh h = 1) (hθ : ∑ h, θ h = 1) :
    (∀ h, postWageIncome wsh θ R h = θ h * R) ∧
    (∑ h, postWageIncome wsh θ R h = R) :=
  ⟨fun h => by simp [postWageIncome, AutomationOwnership.income],
    AutomationOwnership.income_total wsh θ R 0 hw hθ⟩

/-- Dated saving share on the Stage 1117 owner path, as a derived
function of primitives and date. -/
noncomputable def datedShare {I : Type*} [Fintype I]
    (μ m φ : I → ℝ) (A α β δ K0 : ℝ) (t : ℕ) : ℝ :=
  α * β - (1 - β) * (1 - δ) *
    (OwnerSavingPath.Ko μ m φ A α β δ K0 t /
      OwnerSavingPath.Yk μ m φ A α
        (OwnerSavingPath.Ko μ m φ A α β δ K0 t))

/-- **Conditional joint stability.** Under capital-output ratio
convergence on the owner path (named stability hypothesis, not
discharged here) and equalising issuance `lam < 1` bounded below,
the triple (dated saving share, ownership share, rent) converges
jointly to `(s*, 1 / n, α / (s* / δ))`. -/
theorem joint_convergence_conditional {I : Type*} [Fintype I]
    {μ m φ : I → ℝ} {A α β δ K0 : ℝ} {i0 : I}
    (H : LabourCorners.Hyp μ m φ A α i0)
    (hβ : 0 < β) (hβ1 : β < 1) (hδ : 0 < δ) (hδ1 : δ < 1)
    (h0 : 0 < K0)
    (hratio : Tendsto (fun t => OwnerSavingPath.Ko μ m φ A α β δ K0 t /
        OwnerSavingPath.Yk μ m φ A α
          (OwnerSavingPath.Ko μ m φ A α β δ K0 t))
      atTop (𝓝 (LabourConverge.sstar α β δ / δ)))
    (γ : ℕ → ℝ) {g0 lam n x0 : ℝ} (hg0 : 0 < g0)
    (hγ : ∀ t, g0 ≤ γ t) (hl0 : 0 ≤ lam) (hl1 : lam < 1)
    (hn : n ≠ 0) :
    Tendsto (fun t => (datedShare μ m φ A α β δ K0 t,
        ShareConvergence.path γ lam n x0 t,
        OwnerSavingPath.rk μ m φ A α
          (OwnerSavingPath.Ko μ m φ A α β δ K0 t)))
      atTop (𝓝 (LabourConverge.sstar α β δ, 1 / n,
        α / (LabourConverge.sstar α β δ / δ))) := by
  have hlim_share_eq : α * β - (1 - β) * (1 - δ) *
        (LabourConverge.sstar α β δ / δ)
      = LabourConverge.sstar α β δ :=
    (OwnerSavingPath.share_eq_sstar_iff hβ hβ1 hδ hδ1).2 rfl
  have hshare : Tendsto (datedShare μ m φ A α β δ K0) atTop
      (𝓝 (LabourConverge.sstar α β δ)) := by
    have h1 : Tendsto (fun t => α * β - (1 - β) * (1 - δ) *
          (OwnerSavingPath.Ko μ m φ A α β δ K0 t /
            OwnerSavingPath.Yk μ m φ A α
              (OwnerSavingPath.Ko μ m φ A α β δ K0 t)))
        atTop (𝓝 (α * β - (1 - β) * (1 - δ) *
          (LabourConverge.sstar α β δ / δ))) :=
      tendsto_const_nhds.sub (tendsto_const_nhds.mul hratio)
    rw [hlim_share_eq] at h1
    exact h1
  have hown : Tendsto (ShareConvergence.path γ lam n x0) atTop
      (𝓝 (1 / n)) :=
    ShareConvergence.converges γ hg0 hγ hl0 hl1 hn
  have hsstar : 0 < LabourConverge.sstar α β δ :=
    LabourConverge.sstar_pos H.hα hβ hβ1 hδ
  have hrent : Tendsto (fun t => OwnerSavingPath.rk μ m φ A α
        (OwnerSavingPath.Ko μ m φ A α β δ K0 t))
      atTop (𝓝 (α / (LabourConverge.sstar α β δ / δ))) := by
    have hlim : Tendsto (fun t => α /
          (OwnerSavingPath.Ko μ m φ A α β δ K0 t /
            OwnerSavingPath.Yk μ m φ A α
              (OwnerSavingPath.Ko μ m φ A α β δ K0 t)))
        atTop (𝓝 (α / (LabourConverge.sstar α β δ / δ))) :=
      tendsto_const_nhds.div hratio (div_pos hsstar hδ).ne'
    refine hlim.congr' ?_
    filter_upwards with t
    have hK : 0 < OwnerSavingPath.Ko μ m φ A α β δ K0 t :=
      OwnerSavingPath.Ko_pos H hβ hδ1.le h0 t
    have hY : 0 < OwnerSavingPath.Yk μ m φ A α
        (OwnerSavingPath.Ko μ m φ A α β δ K0 t) :=
      OwnerSavingPath.Yk_pos H hK
    have hmul := OwnerSavingPath.rk_mul μ m φ A α hK
    rw [div_div_eq_mul_div, div_eq_iff hK.ne']
    linarith [hmul]
  exact hshare.prodMk_nhds (hown.prodMk_nhds hrent)

/-- **Headline (PARTIAL, conditional).** Sector allocation and
post-wage income as derived projections, with joint convergence
of (dated share, ownership, rent) under the named ratio-convergence
stability hypothesis and equalising issuance. Discharging ratio
convergence is not claimed (kill criterion above). -/
theorem multi_sector_post_wage_stability_PARTIAL
    {ι κ H I : Type*} [Fintype ι] [Fintype κ] [Fintype H]
    [Fintype I]
    (N : MultiSectorProductionNetwork.Network ι κ)
    (hN : MultiSectorProductionNetwork.Admissible N)
    (wsh θ : H → ℝ) (R : ℝ)
    (hw : ∑ h, wsh h = 1) (hθ : ∑ h, θ h = 1)
    {μ m φ : I → ℝ} {A α β δ K0 : ℝ} {i0 : I}
    (Hyp : LabourCorners.Hyp μ m φ A α i0)
    (hβ : 0 < β) (hβ1 : β < 1) (hδ : 0 < δ) (hδ1 : δ < 1)
    (h0 : 0 < K0)
    (hratio : Tendsto (fun t => OwnerSavingPath.Ko μ m φ A α β δ K0 t /
        OwnerSavingPath.Yk μ m φ A α
          (OwnerSavingPath.Ko μ m φ A α β δ K0 t))
      atTop (𝓝 (LabourConverge.sstar α β δ / δ)))
    (γ : ℕ → ℝ) {g0 lam n x0 : ℝ} (hg0 : 0 < g0)
    (hγ : ∀ t, g0 ≤ γ t) (hl0 : 0 ≤ lam) (hl1 : lam < 1)
    (hn : n ≠ 0) :
    ((∀ j, 0 ≤ sectorAllocation N hN j) ∧
      MultiSectorProductionNetwork.Serves N (sectorAllocation N hN) ∧
      (∀ j, N.finalDemand j ≤ sectorAllocation N hN j) ∧
      (∀ y : ι → ℝ, (∀ j, 0 ≤ y j) →
        MultiSectorProductionNetwork.Serves N y →
        y = sectorAllocation N hN)) ∧
    ((∀ h, postWageIncome wsh θ R h = θ h * R) ∧
      (∑ h, postWageIncome wsh θ R h = R)) ∧
    Tendsto (fun t => (datedShare μ m φ A α β δ K0 t,
        ShareConvergence.path γ lam n x0 t,
        OwnerSavingPath.rk μ m φ A α
          (OwnerSavingPath.Ko μ m φ A α β δ K0 t)))
      atTop (𝓝 (LabourConverge.sstar α β δ, 1 / n,
        α / (LabourConverge.sstar α β δ / δ))) :=
  ⟨sectorAllocation_spec N hN, postWageIncome_spec wsh θ R hw hθ,
    joint_convergence_conditional Hyp hβ hβ1 hδ hδ1 h0 hratio γ
      hg0 hγ hl0 hl1 hn⟩

/-- **NEGATIVE.** Pure pro-rata issuance (`lam = 1`) freezes
shares (Stage 435 `pro_rata_fixed`): from `x0 ≠ 1 / n` there is
no convergence to the equal share. -/
theorem pro_rata_no_convergence_NEGATIVE (γ : ℕ → ℝ)
    (hγ : ∀ t, 0 ≤ γ t) {n x0 : ℝ} (hx : x0 ≠ 1 / n) :
    ¬ Tendsto (ShareConvergence.path γ 1 n x0) atTop (𝓝 (1 / n)) := by
  intro h
  have hconst : ShareConvergence.path γ 1 n x0 = fun _ => x0 :=
    funext fun t => ShareConvergence.pro_rata_fixed γ hγ n x0 t
  rw [hconst] at h
  exact hx (tendsto_nhds_unique
    (l := (atTop : Filter ℕ))
    (tendsto_const_nhds (x := x0) (f := (atTop : Filter ℕ))) h)

/-- **Non-vacuity witness.** Stationary values at
`α = β = δ = 1 / 2`, admissible two-sector network, and post-wage
incomes `3, 5` at revenue `8`. -/
theorem witness_concrete :
    LabourConverge.sstar (1 / 2) (1 / 2) (1 / 2) = 1 / 6 ∧
    LabourConverge.sstar (1 / 2) (1 / 2) (1 / 2) / (1 / 2) = 1 / 3 ∧
    (1 / 2) * (1 / 2) - (1 - 1 / 2) * (1 - 1 / 2) * (1 / 3)
      = LabourConverge.sstar (1 / 2) (1 / 2) (1 / 2) ∧
    MultiSectorProductionNetwork.Admissible
      MultiSectorProductionNetwork.witnessNetwork ∧
    postWageIncome ![1 / 2, 1 / 2] ![3 / 8, 5 / 8] 8 0 = 3 ∧
    postWageIncome ![1 / 2, 1 / 2] ![3 / 8, 5 / 8] 8 1 = 5 := by
  obtain ⟨hadm, -, -, -, -⟩ :=
    MultiSectorProductionNetwork.witness_two_sector
  refine ⟨by norm_num [LabourConverge.sstar],
    by norm_num [LabourConverge.sstar],
    by norm_num [LabourConverge.sstar], hadm, ?_, ?_⟩ <;>
    norm_num [postWageIncome, AutomationOwnership.income]

/-- **Canonical tuple bridge (non-vacuity only).** Stage 1770
has a strong joint equilibrium witness. This does not identify
the headline above with that tuple. Identification is OPEN. -/
theorem canonical_tuple_bridge :
    CanonicalJointTuple.StrongJointEquilibrium
      CanonicalJointTuple.witnessPrimitives
      (fun _ => CanonicalJointTuple.witnessState (1 / 2)) :=
  CanonicalJointTuple.witness_strong_equilibrium

/-- **Sector allocation, income and saving share at the
Stage 1770 canonical tuple.** At any Stage 1770 joint
equilibrium, at every date sector allocations are
non-negative and sum to productive capital, non-labour income
is dividends by ownership share plus endowment, and the dated
corrected successor saving leg holds.
This applies Stage 1770 `equilibrium_derived_coordinates`;
convergence of these coordinates is not claimed. -/
theorem canonical_tuple_sector_income
    {I G J : Type*} [Fintype I] [Fintype G] [Fintype J]
    {par : CanonicalJointTuple.Primitives I J}
    {z : ℕ → CanonicalJointTuple.JointState I G J}
    (h : CanonicalJointTuple.JointEquilibrium par z) (t : ℕ) :
    (∀ j, 0 ≤ (z t).sector j) ∧
    ∑ j, (z t).sector j = (z t).K ∧
    (∀ i, (z t).m i = (z t).div * (z t).x i + par.endowment i) ∧
    (1 - par.delta) * (z t).K + (z t).s * (z t).Y
      = (∑ i, par.beta i * (z t).x i)
        * ((1 - par.delta) * (z t).K + (z t).div
          + (z t).retained) := by
  obtain ⟨hs, hm, -, -, -, -⟩ :=
    CanonicalJointTuple.equilibrium_derived_coordinates h t
  exact ⟨(h.date t).sector_nonneg, (h.date t).sector_sum, hm, hs⟩

#print axioms
  MultiSectorPostWageStability.canonical_tuple_sector_income

end MultiSectorPostWageStability

#print axioms
  MultiSectorPostWageStability.multi_sector_post_wage_stability_PARTIAL
#print axioms
  MultiSectorPostWageStability.pro_rata_no_convergence_NEGATIVE
#print axioms MultiSectorPostWageStability.witness_concrete
#print axioms MultiSectorPostWageStability.canonical_tuple_bridge
