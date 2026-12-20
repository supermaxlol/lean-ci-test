/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import StationaryDividendEquilibrium
import EndogenousStationaryGE
import OwnerWeights

/-!
# Boundaries of the stationary dividend equilibrium (milestone A2)

Milestone A1 packaged the stationary equilibrium in which every type's non-labour
income is its own dividend, hours are chosen, and the saving share is derived. This
stage states what that equilibrium excludes and where it stops. Each result is a
boundary, not an extension: the wage-only type, the idle type, full depreciation, and
unequal patience.

**Results.**
* `no_wage_only_type` (NEGATIVE): every type holds a strictly positive share, bounded
  below by the issuance floor `cc I γ lam / (1 + γ)` at `γ = δ / (1 - δ) > 0`
  (Stage 973 `fixed_floor`, positivity from `cc_pos`), hence every type's dividend
  income is strictly positive whenever `r > δ`. A pure worker with no capital income
  cannot exist in this equilibrium: the wage-only type of Stage 1006 is excluded by
  the issuance rule, not by choice. Ownership here is spread by issuance (`lam, κ`
  supplied), unlike Stages 1129/1130 where saving alone never spreads it
  (`share_frozen`, `worker_owns_nothing`). The models are contrasted, not merged.
* `idle_type_possible` (boundary): hours are a corner choice. At equilibrium prices,
  `ℓ i = 0` iff `w ≤ φ i * m i`, and `0 < ℓ i` iff `φ i * m i < w`
  (Stages 1003 `lopt_corner`, `lopt_interior`). Dividend income can price a type out
  of work entirely; aggregate labour `L` is still positive (Stage 1015) and the
  equilibrium tuple is still unique (milestone A1). The one-holder analogue is
  Stages 976/978 `works_iff` in deep parameters; the many-type version here is stated
  at equilibrium prices, not deep parameters.
* `full_depreciation_boundary`: the saving rule agrees with Stage 1131 at `δ = 1`,
  `sstar α β 1 = α * β` (Stage 1131 `matches_capstone`, cited), while the issuance
  rate of this structure, `γ = δ / (1 - δ)` (Stage 1015 `gamma_eq`), diverges as
  `δ → 1` and has no value at `δ = 1`. The A1 equilibrium therefore has no
  full-depreciation instance within this structure; that boundary is Stage 1131's
  separate fixed-labour equilibrium. The two results are complementary boundaries of
  one saving rule, not one theorem.
* `unequal_patience_excluded` (NEGATIVE): milestone A1 has a single patience `β`.
  In the full-sale ownership dynamics, an owner more patient than the share-weighted
  average strictly gains share (Stage 1122 `patient_grows`, cited in the form used
  here), so no interior stationary division survives unequal patience there. Whether
  an issuance-fed stationary state with chosen labour survives unequal patience is
  open and belongs to Wave 4 (Stage 1181), not here.

**Supplied:** as in milestone A1 — `A, α, δ, β`, masses `μ`, leisure weights `φ`,
issuance weights `κ`, pro-rata fraction `lam`. **Derived:** the share floor and
positive dividends, the idle/working threshold at equilibrium prices, and the two
exclusions above. Nothing new is derived about the equilibrium itself.

**Built on.** Milestone A1 (`StationaryDividendEquilibrium`), Stage 1015
(`IsStationary`, `gamma_eq`), Stage 973 (`fixed_floor`), Stage 1003 (`lopt_corner`,
`lopt_interior`), Stage 1131 (`matches_capstone`), Stage 1122 (`patient_grows`).

**Status: PARTIAL.** The boundaries are proved; the unequal-patience item is a cited
exclusion for the neighbouring dynamics plus an explicitly open question for this
structure, and the full-depreciation item is the cited saving-rule identity plus the
divergence of `γ`.

**Not claimed.** Any transition, any compute sector, unequal patience within this
structure, a `δ = 1` instance of the A1 equilibrium, or that issuance-spread ownership
is chosen by households — `lam, κ` remain supplied, as in milestone A1.
-/

namespace StationaryDividendBoundaries

open Finset FactorPrices IntegratedStationary LabourAllTypes LabourChoice

variable {I : Type*} [Fintype I] [Nonempty I]

/-- **NEGATIVE: no wage-only type.** In the stationary dividend equilibrium every type
holds a share above the positive issuance floor, so every dividend is strictly
positive when `r > δ`. The wage-only type is excluded by the issuance rule. -/
theorem no_wage_only_type {μ φ κ : I → ℝ} {A α δ lam β : ℝ} {K L w r γ : ℝ}
    {ℓ x m : I → ℝ}
    (S : IsStationary μ m φ κ A α (LabourConverge.sstar α β δ) δ lam K L w r γ ℓ x)
    (hm : ∀ i, m i = (r - δ) * (x i * K) / μ i)
    (hμ : ∀ i, 0 < μ i) (hκ : ∀ i, 0 < κ i) (hδ : 0 < δ) (hδ1 : δ < 1)
    (hl0 : 0 ≤ lam) (hl1 : lam < 1) (hr : δ < r) (i : I) :
    0 < ManySaverReduce.cc I γ lam / (1 + γ) ∧
      ManySaverReduce.cc I γ lam / (1 + γ) ≤ x i ∧ 0 < x i ∧ 0 < m i := by
  have hγ : γ = δ / (1 - δ) := gamma_eq hδ1 S
  have hγpos : 0 < γ := by rw [hγ]; exact gamma_star_pos δ hδ hδ1
  have hfloor : ManySaverReduce.cc I γ lam / (1 + γ) ≤ x i :=
    ManySaverInvariant.fixed_floor γ lam κ x hγpos.le hl0 hκ S.simplex S.shares i
  have hcc : 0 < ManySaverReduce.cc I γ lam := ManySaverReduce.cc_pos γ lam hγpos hl1
  have hpos : 0 < ManySaverReduce.cc I γ lam / (1 + γ) :=
    div_pos hcc (by linarith)
  have hx : 0 < x i := hpos.trans_le hfloor
  have hmpos : 0 < m i := by
    rw [hm i]
    exact div_pos (mul_pos (by linarith) (mul_pos hx S.K_pos)) (hμ i)
  exact ⟨hpos, hfloor, hx, hmpos⟩

omit [Nonempty I] in
/-- **Boundary: a type can be priced out of work by its dividend.** At equilibrium
prices hours are zero exactly when `w ≤ φ i * m i`, and positive exactly when
`φ i * m i < w`. Aggregate labour remains positive. -/
theorem idle_type_possible {μ φ κ : I → ℝ} {A α δ lam β : ℝ} {K L w r γ : ℝ}
    {ℓ x m : I → ℝ}
    (S : IsStationary μ m φ κ A α (LabourConverge.sstar α β δ) δ lam K L w r γ ℓ x)
    (hℓ : ∀ i, ℓ i = lopt w (m i) (φ i))
    (hφ : ∀ i, 0 < φ i) (hα : 0 < α) (hα1 : α < 1) (hA : 0 < A) (i : I) :
    (ℓ i = 0 ↔ w ≤ φ i * m i) ∧ (0 < ℓ i ↔ φ i * m i < w) ∧ 0 < L := by
  have hwpos : 0 < w := by
    rw [S.wage_eq]
    exact (prices_pos A α K L hα hα1 hA S.K_pos S.L_pos).1
  constructor
  · constructor
    · intro h0
      by_contra hc
      push Not at hc
      have hℓpos : 0 < ℓ i := by
        rw [hℓ i]
        unfold lopt lstar
        exact lt_max_of_lt_right
          (div_pos (by linarith) (mul_pos (by linarith [hφ i]) hwpos))
      rw [h0] at hℓpos
      exact lt_irrefl 0 hℓpos
    · intro hc
      rw [hℓ i]
      exact lopt_corner hwpos (hφ i) hc
  · constructor
    · constructor
      · intro hpos
        by_contra hc
        push Not at hc
        rw [hℓ i, lopt_corner hwpos (hφ i) hc] at hpos
        exact lt_irrefl 0 hpos
      · intro hc
        rw [hℓ i]
        unfold lopt lstar
        exact lt_max_of_lt_right
          (div_pos (by linarith) (mul_pos (by linarith [hφ i]) hwpos))
    · exact S.L_pos

/-- **Boundary: full depreciation.** The saving rule agrees with Stage 1131 at
`δ = 1`, but the issuance rate `γ = δ / (1 - δ)` of this structure diverges as
`δ → 1`, so the A1 equilibrium has no `δ = 1` instance here. -/
theorem full_depreciation_boundary {α β : ℝ} (hβ : 0 < β) (hβ1 : β < 1) :
    LabourConverge.sstar α β 1 = α * β ∧
      ∀ M : ℝ, ∃ δ : ℝ, 0 < δ ∧ δ < 1 ∧ M < δ / (1 - δ) := by
  refine ⟨(EndogenousStationaryGE.matches_capstone (A := 1) hβ hβ1).1, fun M => ?_⟩
  refine ⟨(|M| + 1) / (|M| + 2), by positivity, ?_, ?_⟩
  · rw [div_lt_one (by positivity : (0 : ℝ) < |M| + 2)]
    have := abs_nonneg M
    linarith
  · have h1 : (1 : ℝ) - (|M| + 1) / (|M| + 2) = 1 / (|M| + 2) := by
      field_simp
      ring
    rw [h1, div_div_eq_mul_div, div_one]
    have h2 : (|M| + 1) / (|M| + 2) * (|M| + 2) = |M| + 1 := by
      field_simp
    rw [h2]
    have := le_abs_self M
    linarith

/-- **Unequal patience in the full-sale share dynamics (restatement of 1122).** This is
`OwnerWeights.patient_grows` under a new name: in the full-sale ownership dynamics an owner more
patient than the share-weighted average strictly gains share in one step. It does not mention
the A1 structure of this file, so it does not by itself rule A1 out under unequal patience.
That question is taken up in Wave 4 (Stage 1181). -/
theorem unequal_patience_excluded {β x : I → ℝ} (hβ : ∀ i, 0 < β i)
    (hx : ∀ i, 0 < x i) {γ : ℝ} (hγ : 0 ≤ γ) (i : I)
    (hi : ∑ j, β j * x j < β i) :
    x i < ConstrainedShares.stepK γ 1 β x i :=
  OwnerWeights.patient_grows hβ hx hγ i hi

end StationaryDividendBoundaries

#print axioms StationaryDividendBoundaries.no_wage_only_type
#print axioms StationaryDividendBoundaries.idle_type_possible
#print axioms StationaryDividendBoundaries.full_depreciation_boundary
#print axioms StationaryDividendBoundaries.unequal_patience_excluded
