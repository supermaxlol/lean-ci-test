/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Shehzad Ahmed
-/
import EndToEnd
import SuppliedConsistencyAudit

/-!
# Supplied-primitive audit of Stage 1028 (Stage 1618)

Roadmap Joint Endogenous Equilibrium 1617--1666, Milestone 41,
Stage 1618: `SuppliedPrimitiveAudit1028`. Separate draft; not
integrated into the formal library and not published.
Classification: BRIDGE. This stage proves no new economics. It puts
on record, as theorems, exactly where the supplied primitives of
the Stage 1024 economy enter Stage 1028's ten components, so every
later gate of Stages 1617--1666 is checked against this table and
no supplied object is silently read as derived.

**Where each supplied primitive enters.**

| Primitive | Supplied as | Enters Stage 1028 through | Derived in 1028? |
| --- | --- | --- | --- |
| `e.s` | economy field, `0 < e.s < 1` in `Valid` | `IssuanceFinances` goods split `(1 - e.s) * output + invest = output`; `StationaryUnique` intensity `ks e.A e.α e.s e.δ` (Stage 1027 `intensity_eq`, read off below); `PatientRamsey`/`StationaryPlanner` only under the further supplied equality `e.s = sstar` | No. Stationary pin is Stage 1106, transition derivation Stage 1631 |
| `e.κ i` | economy field, `0 < e.κ i` in `Valid` | share dynamics inside every equilibrium/stationary predicate; `StationaryUnique` share order by `κ` (Stage 1027 `share_order`, read off below); `ShareFloor` split | No. Identification boundary Stages 1249/1318; derivation Stage 1630 |
| `e.m i` | economy field, `0 ≤ e.m i`, `e.m e.i0 = 0` in `Valid` | `OutputDerived` hours `lopt (w t) (e.m i) (e.φ i)` at every date | No. Stationary dividends Stage 1107, dated dividends Stage 1179, identification Stage 1628 |
| `e.lam` | economy field, `0 ≤ e.lam ≤ 1`; headline needs `e.lam < 1` | `ShareFloor` floor `(1 - e.lam) * e.δ / card I`, positive on the Stage 1027 domain (`floor_pos`, read off below); issuance split in every equilibrium predicate | No. Boundary `lam = 1` loses uniqueness and the floor (Stage 1027, NEGATIVE below); issuance from derived saving is Stage 1638 |
| `e.g` | economy field, `0 < 1 + e.g`, `0 < e.δ + e.g` in `Valid` | `BalancedGrowth` only: detrended stationary state, growth equilibrium at exogenous rate `g`, issuance rate `(e.δ + e.g) / (1 - e.δ)` | No. Exogenous throughout; no stage of 1617--1666 endogenises growth |
| `β`, Euler/transversality data | not economy fields; quantified hypotheses inside components | `PatientRamsey`, `StationaryPlanner` quantify over `β` with `e.s = sstar`; `RepresentativePlanner` assumes its Euler equation and transversality | No. Supergradient existence Stage 1634 |

**Headline NEGATIVE.** `supplied_primitives_not_pinned_NEGATIVE`
composes Stage 1028 `EndToEnd.productive_ownership` twice: the ten
components hold for `e`, and they also hold for a second valid
economy with a strictly larger saving share and every saving
fraction doubled, at the same `m`, `lam` and `g`. Stage 1028
therefore does not pin, select or derive `s` or `κ_i`; they are
inputs the theorem is conditional on, exactly as its scope note
states. `m_i` is not varied in that exhibit because `Valid`
normalises `e.m e.i0 = 0`; its supplied status is the
`OutputDerived` hours leg above, and deriving it is Stage 1628.

**Two boundary warnings carried with the table.**
`supplied_consistency_can_be_vacuous_NEGATIVE` is Stage 1247
`SuppliedConsistencyAudit.hcons_unsatisfiable` read off whole: a
supplied-consistency package quantified over all feasible states
can be contradictory, so later stages must state consistency on a
named domain, never over all feasible states.
`lambda_one_boundary_NEGATIVE` is Stage 1027
`DomainAtlas.lambda_one_not_unique` read off whole: at `lam = 1`
the stationary split is not unique, so the `e.lam < 1` hypothesis
of Stage 1028 is a real boundary, and the grant-transfer leg at
`lam < 1` must stay visible at Stage 1638.

**Status: PARTIAL.** The audit bridge is proved as stated; the
economics it audits is PARTIAL in exactly the table's right-hand
column. Nothing here derives `s`, `κ_i`, `m_i`, `lam`, `g` or any
Euler supergradient, and no later stage may cite this file as
doing so.
-/

namespace SuppliedPrimitiveAudit1028

variable {I J P ι : Type*} [Fintype I]
  [Fintype J] [Fintype ι]

/-- Stage 1028's ten components, named as one audit object. This is
`EndToEnd.productive_ownership`'s conclusion verbatim; the
definition adds no component and removes none. -/
def TenComponents (e : ProductiveOwnershipEconomy I) : Prop :=
  EndToEnd.OutputDerived e ∧ EndToEnd.UniqueEquilibrium e ∧
    EndToEnd.IssuanceFinances e ∧ EndToEnd.StationaryUnique e ∧
    EndToEnd.GlobalConvergence e ∧ EndToEnd.ShareFloor e ∧
    EndToEnd.PatientRamsey e ∧ EndToEnd.BalancedGrowth e ∧
    EndToEnd.StationaryPlanner e ∧
    EndToEnd.RepresentativePlanner e

/-- The ten components are exactly Stage 1028's theorem, at a valid
economy with `e.lam < 1`. -/
theorem tenComponents_of_valid
    {e : ProductiveOwnershipEconomy I} (V : e.Valid)
    (hl : e.lam < 1) : TenComponents e :=
  EndToEnd.productive_ownership V hl

/-- **NEGATIVE, headline: Stage 1028 does not pin its supplied
saving primitives.** The ten components hold for `e` and for a
second valid economy with saving share `(e.s + 1) / 2 > e.s` and
every saving fraction doubled, at the same non-labour incomes,
sold fraction and growth rate. `s` and `κ_i` are inputs to Stage
1028, not outputs of it. -/
theorem supplied_primitives_not_pinned_NEGATIVE
    {e : ProductiveOwnershipEconomy I} (V : e.Valid)
    (hl : e.lam < 1) :
    TenComponents e ∧
      ∃ e' : ProductiveOwnershipEconomy I,
        e'.Valid ∧ e'.lam < 1 ∧ e.s < e'.s ∧ e'.κ ≠ e.κ ∧
          e'.m = e.m ∧ e'.lam = e.lam ∧ e'.g = e.g ∧
          TenComponents e' := by
  have V' : ({ { e with s := (e.s + 1) / 2 } with
      «κ» := (fun i => 2 * e.κ i) } :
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
        linarith [V.hκ i] }
  refine ⟨tenComponents_of_valid V hl,
    { { e with s := (e.s + 1) / 2 } with
      «κ» := (fun i => 2 * e.κ i) },
    V', hl, by
      show e.s < (e.s + 1) / 2
      linarith [V.hs1],
    fun h => by
      have hi : 2 * e.κ e.i0 = e.κ e.i0 := congrFun h e.i0
      linarith [V.hκ e.i0],
    rfl, rfl, rfl, tenComponents_of_valid V' hl⟩

/-- Where `e.s` enters: on the Stage 1027 domain the stationary
intensity is `ks e.A e.α e.s e.δ`, a function of the supplied
saving share. Stage 1027 `DomainAtlas.intensity_eq`, read off. -/
theorem stationary_intensity_uses_supplied_s
    {e : ProductiveOwnershipEconomy I} (D : DomainAtlas.Domain e)
    {Ks Ls ws rs γs : ℝ} {ℓs xs : I → ℝ}
    (S : e.Stationary Ks Ls ws rs γs ℓs xs) :
    Ks / Ls = LabourTransition.ks e.A e.α e.s e.δ :=
  DomainAtlas.intensity_eq D S

/-- Where `e.κ` enters: on the Stage 1027 domain stationary shares
are strictly ordered by the supplied saving fractions. Stage 1027
`DomainAtlas.share_order`, read off. -/
theorem stationary_shares_ordered_by_supplied_kappa
    {e : ProductiveOwnershipEconomy I} (D : DomainAtlas.Domain e)
    {Ks Ls ws rs γs : ℝ} {ℓs xs : I → ℝ}
    (S : e.Stationary Ks Ls ws rs γs ℓs xs) (i j : I)
    (hij : e.κ i < e.κ j) : xs i < xs j :=
  DomainAtlas.share_order D S i j hij

/-- Where `e.lam` enters: on the Stage 1027 domain the stationary
share floor `(1 - e.lam) * e.δ / card I` is positive. Stage 1027
`DomainAtlas.floor_pos`, read off. -/
theorem share_floor_pos_on_domain
    {e : ProductiveOwnershipEconomy I} (D : DomainAtlas.Domain e) :
    0 < DomainAtlas.floorS I e.lam e.δ :=
  DomainAtlas.floor_pos D

/-- **NEGATIVE: the `lam = 1` boundary.** With two household types,
the economy restamped at `lam = 1` has two stationary equilibria
with the same aggregates and different splits. Stage 1027
`DomainAtlas.lambda_one_not_unique`, read off whole; the
`e.lam < 1` hypothesis of Stage 1028 cannot be dropped. -/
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
`SuppliedConsistencyAudit.hcons_unsatisfiable`, read off whole:
consistency demanded at every feasible state with the initial
constitution and access is false at every feasible initial state,
and no date consistency holds at zero hours. Later stages state
consistency on named domains only. -/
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

/-- Non-vacuity witness economy: one household type, stated
primitives inside every `Valid` bound. -/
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

/-- The witness economy is valid, clause by clause. -/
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
`lam < 1`, its supplied primitives take the stated values, and
Stage 1028's ten components hold for it -- so the audit, and the
NEGATIVE above, are about an inhabited class. -/
theorem witness_concrete :
    witnessEconomy.Valid ∧ witnessEconomy.lam < 1 ∧
      witnessEconomy.s = 1 / 2 ∧ witnessEconomy.κ 0 = 1 ∧
      witnessEconomy.m 0 = 0 ∧ TenComponents witnessEconomy :=
  ⟨witnessEconomy_valid, by show (1 : ℝ) / 2 < 1; norm_num, rfl, rfl, rfl,
    tenComponents_of_valid witnessEconomy_valid
      (by show (1 : ℝ) / 2 < 1; norm_num)⟩

end SuppliedPrimitiveAudit1028

#print axioms SuppliedPrimitiveAudit1028.TenComponents
#print axioms SuppliedPrimitiveAudit1028.tenComponents_of_valid
#print axioms SuppliedPrimitiveAudit1028.supplied_primitives_not_pinned_NEGATIVE
#print axioms SuppliedPrimitiveAudit1028.stationary_intensity_uses_supplied_s
#print axioms SuppliedPrimitiveAudit1028.stationary_shares_ordered_by_supplied_kappa
#print axioms SuppliedPrimitiveAudit1028.share_floor_pos_on_domain
#print axioms SuppliedPrimitiveAudit1028.lambda_one_boundary_NEGATIVE
#print axioms SuppliedPrimitiveAudit1028.supplied_consistency_can_be_vacuous_NEGATIVE
#print axioms SuppliedPrimitiveAudit1028.witnessEconomy
#print axioms SuppliedPrimitiveAudit1028.witnessEconomy_valid
#print axioms SuppliedPrimitiveAudit1028.witness_concrete
