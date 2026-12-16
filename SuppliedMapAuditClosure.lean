/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Shehzad Ahmed
-/
import EndToEnd
import SuppliedConsistencyAudit

/-!
# Supplied-map audit, closure reading (Stage 1667)

Roadmap Closure 1667--1716, Milestone 46, Stage 1667:
`SuppliedMapAuditClosure`. Separate draft; not integrated into the
formal library and not published. Classified COMPOSE by the overlap
audit. This is the M46 starting audit: after Stage 1656's PARTIAL
capstone, exactly which coordinates of the Stage 1028 economy are
still supplied, and what does the Stage 1028 assembly fail to pin?

Stage 1618 audited the supplied pair `(s, κ_i)`. This stage audits
the full supplied map `(s, κ, m)`: the ten components of Stage 1028
`EndToEnd.productive_ownership` hold for `e` and for a second valid
economy with a strictly larger saving share, every saving fraction
doubled, and non-labour income raised at every type other than the
reference type, at the same sold fraction and growth rate. The
assembly therefore pins none of the three coordinates; deriving them
is Stages 1668--1670. Where each coordinate enters is read off
Stage 1027: stationary intensity is a function of supplied `s`
(`DomainAtlas.intensity_eq`), stationary shares are ordered by
supplied `κ` (`DomainAtlas.share_order`), and the share floor is
positive on the domain (`DomainAtlas.floor_pos`).

**Supplied vs derived.**

| Object | Status in this stage |
| --- | --- |
| Economy `e` (including `e.s`, `e.κ`, `e.m`, `e.lam`, `e.g`), validity, `e.lam < 1` | Supplied |
| Domain `D`, stationary tuple, second type `j ≠ e.i0` | Supplied hypotheses |
| Ten components for `e` and for the restamped `e'` | Derived (Stage 1028 `productive_ownership` in the proof) |
| Stationary intensity `= ks e.A e.α e.s e.δ`; share order by `e.κ`; positive floor | Derived (Stage 1027 read off) |
| Any pinning of `s`, `κ` or `m` by the ten components | Not derived; NEGATIVE headline below |
| Derivation of `s`, `κ`, `m` | Not claimed; Stages 1668--1670 |

**NEGATIVE.** `supplied_map_not_pinned_NEGATIVE` is the headline:
the fibre of the supplied map over the ten components contains
economies differing in all three coordinates. The `lam = 1`
boundary (`DomainAtlas.lambda_one_not_unique`) and vacuous supplied
consistency (`SuppliedConsistencyAudit.hcons_unsatisfiable`) are
read off alongside, so no later stage can quote the assembly
without its hypotheses.

**Non-vacuity.** `witness_concrete` exhibits a valid one-type
economy with `lam < 1` whose ten components hold, so the audited
class is inhabited. The `m`-movement leg needs a second type and is
not witnessed on `Fin 1`, exactly as stated.

**Status: PARTIAL (COMPOSE).** The audit is proved as stated; it
derives nothing. Its content is the exact starting point of M46:
`(s, κ, m)` are inputs to Stage 1028, and Stages 1668--1676 must
derive them or prove the obstruction.
-/

namespace SuppliedMapAuditClosure

variable {I J P ι : Type*} [Fintype I]
  [Fintype J] [Fintype ι]

/-- Stage 1028's ten components as one audit object: the conclusion
of `EndToEnd.productive_ownership` verbatim, nothing added or
removed. -/
def TenComponents (e : ProductiveOwnershipEconomy I) : Prop :=
  EndToEnd.OutputDerived e ∧ EndToEnd.UniqueEquilibrium e ∧
    EndToEnd.IssuanceFinances e ∧ EndToEnd.StationaryUnique e ∧
    EndToEnd.GlobalConvergence e ∧ EndToEnd.ShareFloor e ∧
    EndToEnd.PatientRamsey e ∧ EndToEnd.BalancedGrowth e ∧
    EndToEnd.StationaryPlanner e ∧
    EndToEnd.RepresentativePlanner e

/-- The ten components are exactly Stage 1028's theorem. -/
theorem tenComponents_of_valid
    {e : ProductiveOwnershipEconomy I} (V : e.Valid)
    (hl : e.lam < 1) : TenComponents e :=
  EndToEnd.productive_ownership V hl

/-- **NEGATIVE, headline: the supplied map `(s, κ, m)` is not
pinned by Stage 1028.** The ten components hold for `e` and for a
second valid economy with saving share `(e.s + 1) / 2 > e.s`, every
saving fraction doubled, and non-labour income raised by one at
every type other than the reference type, at the same sold fraction
and growth rate. -/
theorem supplied_map_not_pinned_NEGATIVE [DecidableEq I]
    {e : ProductiveOwnershipEconomy I} (V : e.Valid)
    (hl : e.lam < 1) {j : I} (hj : j ≠ e.i0) :
    TenComponents e ∧
      ∃ e' : ProductiveOwnershipEconomy I,
        e'.Valid ∧ e'.lam < 1 ∧ e.s < e'.s ∧ e'.κ ≠ e.κ ∧
          e'.m ≠ e.m ∧ e'.lam = e.lam ∧ e'.g = e.g ∧
          TenComponents e' := by
  have V' : ({ { { e with s := (e.s + 1) / 2 } with
      «κ» := (fun i => 2 * e.κ i) } with
      m := (fun i => if i = e.i0 then e.m i else e.m i + 1) } :
      ProductiveOwnershipEconomy I).Valid :=
    { V with
      hs := by
        show (0 : ℝ) < (e.s + 1) / 2
        linarith [V.hs, V.hs1]
      hs1 := by
        show (e.s + 1) / 2 < 1
        linarith [V.hs1]
      hκ := fun i => by
        show (0 : ℝ) < 2 * e.κ i
        linarith [V.hκ i]
      hm := fun i => by
        show (0 : ℝ) ≤ (if i = e.i0 then e.m i else e.m i + 1)
        split
        · exact V.hm i
        · linarith [V.hm i]
      hm0 := by
        show (if e.i0 = e.i0 then e.m e.i0 else e.m e.i0 + 1) = 0
        simp [V.hm0] }
  refine ⟨tenComponents_of_valid V hl,
    { { { e with s := (e.s + 1) / 2 } with
      «κ» := (fun i => 2 * e.κ i) } with
      m := (fun i => if i = e.i0 then e.m i else e.m i + 1) },
    V', hl, by
      show e.s < (e.s + 1) / 2
      linarith [V.hs1], ?_, ?_, rfl, rfl,
    tenComponents_of_valid V' hl⟩
  · intro h
    have hi : 2 * e.κ e.i0 = e.κ e.i0 := congrFun h e.i0
    linarith [V.hκ e.i0]
  · intro h
    have hj' : (if j = e.i0 then e.m j else e.m j + 1) = e.m j :=
      congrFun h j
    simp only [hj, ↓reduceIte] at hj'
    linarith

/-- Where supplied `s` enters: stationary intensity is a function
of `e.s` (Stage 1027 `DomainAtlas.intensity_eq`). -/
theorem stationary_intensity_uses_supplied_s
    {e : ProductiveOwnershipEconomy I} (D : DomainAtlas.Domain e)
    {Ks Ls ws rs γs : ℝ} {ℓs xs : I → ℝ}
    (S : e.Stationary Ks Ls ws rs γs ℓs xs) :
    Ks / Ls = LabourTransition.ks e.A e.α e.s e.δ :=
  DomainAtlas.intensity_eq D S

/-- Where supplied `κ` enters: stationary shares are strictly
ordered by `e.κ` (Stage 1027 `DomainAtlas.share_order`). -/
theorem stationary_shares_ordered_by_supplied_kappa
    {e : ProductiveOwnershipEconomy I} (D : DomainAtlas.Domain e)
    {Ks Ls ws rs γs : ℝ} {ℓs xs : I → ℝ}
    (S : e.Stationary Ks Ls ws rs γs ℓs xs) (i j : I)
    (hij : e.κ i < e.κ j) : xs i < xs j :=
  DomainAtlas.share_order D S i j hij

/-- The stationary share floor is positive on the domain
(Stage 1027 `DomainAtlas.floor_pos`). -/
theorem share_floor_pos_on_domain
    {e : ProductiveOwnershipEconomy I} (D : DomainAtlas.Domain e) :
    0 < DomainAtlas.floorS I e.lam e.δ :=
  DomainAtlas.floor_pos D

/-- **NEGATIVE: the `lam = 1` boundary.** Restamped at `lam = 1`
there are two stationary equilibria with the same aggregates and
different splits (Stage 1027 `DomainAtlas.lambda_one_not_unique`);
the `e.lam < 1` hypothesis cannot be dropped. -/
theorem lambda_one_boundary_NEGATIVE
    {e : ProductiveOwnershipEconomy I} (V : e.Valid)
    {k l : I} (hkl : k ≠ l) :
    ∃ K L w r γ : ℝ, ∃ ℓ y y' : I → ℝ,
      ({ e with lam := 1 } :
        ProductiveOwnershipEconomy I).Stationary K L w r γ ℓ y ∧
      ({ e with lam := 1 } :
        ProductiveOwnershipEconomy I).Stationary K L w r γ ℓ y' ∧
      y ≠ y' :=
  DomainAtlas.lambda_one_not_unique V hkl

/-- **NEGATIVE: supplied consistency can be vacuous.** Stage 1247
`SuppliedConsistencyAudit.hcons_unsatisfiable` read off whole:
consistency at every feasible state is false, and no date
consistency holds at zero hours. -/
theorem supplied_consistency_can_be_vacuous_NEGATIVE
    (par : DynamicComputeEquilibriumState.ComputeEquilibriumParams
      I ι J)
    (tr : ComputeFeasibleStateInvariant.Truncation)
    (ctx : ℕ → ComputeMarketClearingMap.ClearingContext J ι)
    (s0 : DynamicComputeEquilibriumState.DynamicState I P)
    (hs0 : s0 ∈ ComputeFeasibleStateInvariant.FeasibleStates
      par tr) :
    (¬ ∀ (t : ℕ)
      (s : DynamicComputeEquilibriumState.DynamicState I P),
      s ∈ ComputeFeasibleStateInvariant.FeasibleStates par tr →
      s.constitution = s0.constitution →
      s.access = s0.access →
      0 < s.K ∧
        FiniteHorizonComputeEquilibriumExistence.DateConsistency
          par tr (ctx t) s) ∧
    (∀ c : ComputeMarketClearingMap.ClearingContext J ι,
      ¬ FiniteHorizonComputeEquilibriumExistence.DateConsistency
        par tr c {s0 with ℓ := fun _ => 0}) :=
  SuppliedConsistencyAudit.hcons_unsatisfiable par tr ctx s0 hs0

/-- Non-vacuity witness economy: one type, primitives inside every
`Valid` bound. -/
noncomputable def witnessEconomy : ProductiveOwnershipEconomy (Fin 1) where
  μ := fun _ => 1
  φ := fun _ => 1
  m := fun _ => 0
  κ := fun _ => 1
  i0 := 0
  A := 1
  α := 1 / 2
  δ := 1 / 2
  s := 1 / 2
  lam := 1 / 2
  g := 0
  K0 := 1
  x0 := fun _ => 1

theorem witnessEconomy_valid : witnessEconomy.Valid where
  hμ := fun _ => by show (0 : ℝ) ≤ 1; norm_num
  hm := fun _ => by show (0 : ℝ) ≤ 0; norm_num
  hφ := fun _ => by show (0 : ℝ) < 1; norm_num
  hκ := fun _ => by show (0 : ℝ) < 1; norm_num
  hα := by show (0 : ℝ) < 1 / 2; norm_num
  hα1 := by show (1 : ℝ) / 2 < 1; norm_num
  hA := by show (0 : ℝ) < 1; norm_num
  hm0 := by show (0 : ℝ) = 0; norm_num
  hμ0 := by show (0 : ℝ) < 1; norm_num
  hδ := by show (0 : ℝ) < 1 / 2; norm_num
  hδ1 := by show (1 : ℝ) / 2 < 1; norm_num
  hs := by show (0 : ℝ) < 1 / 2; norm_num
  hs1 := by show (1 : ℝ) / 2 < 1; norm_num
  hl0 := by show (0 : ℝ) ≤ 1 / 2; norm_num
  hl1 := by show (1 : ℝ) / 2 ≤ 1; norm_num
  hg := by show (0 : ℝ) < 1 + 0; norm_num
  hdg := by show (0 : ℝ) < 1 / 2 + 0; norm_num
  hK0 := by show (0 : ℝ) < 1; norm_num
  hx0 := ⟨fun _ => by show (0 : ℝ) ≤ 1; norm_num, by
    simp [witnessEconomy]⟩

/-- **Non-vacuity witness.** The witness economy is valid with
`lam < 1` and its ten components hold. -/
theorem witness_concrete :
    witnessEconomy.Valid ∧ witnessEconomy.lam < 1 ∧
      witnessEconomy.s = 1 / 2 ∧ witnessEconomy.κ 0 = 1 ∧
      witnessEconomy.m 0 = 0 ∧ TenComponents witnessEconomy :=
  ⟨witnessEconomy_valid, by show (1 : ℝ) / 2 < 1; norm_num, rfl, rfl, rfl,
    tenComponents_of_valid witnessEconomy_valid
      (by show (1 : ℝ) / 2 < 1; norm_num)⟩

end SuppliedMapAuditClosure

#print axioms SuppliedMapAuditClosure.TenComponents
#print axioms SuppliedMapAuditClosure.tenComponents_of_valid
#print axioms SuppliedMapAuditClosure.supplied_map_not_pinned_NEGATIVE
#print axioms SuppliedMapAuditClosure.stationary_intensity_uses_supplied_s
#print axioms
  SuppliedMapAuditClosure.stationary_shares_ordered_by_supplied_kappa
#print axioms SuppliedMapAuditClosure.share_floor_pos_on_domain
#print axioms SuppliedMapAuditClosure.lambda_one_boundary_NEGATIVE
#print axioms
  SuppliedMapAuditClosure.supplied_consistency_can_be_vacuous_NEGATIVE
#print axioms SuppliedMapAuditClosure.witnessEconomy
#print axioms SuppliedMapAuditClosure.witnessEconomy_valid
#print axioms SuppliedMapAuditClosure.witness_concrete
