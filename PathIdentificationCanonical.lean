/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Shehzad Ahmed
-/
import CanonicalJointTuple
import ConstrainedShares
import DatedJointExistence
import EndogenousFactorPriceClearing
import OwnerSavingPath
import TransitionDividendLabour
import DatedJointExistence
import CanonicalJointTuple

/-!
# Path identification on the canonical tuple (Stage 1772)

Integrated in v2.34. This stage attacks the
second half of residual 1 of `RESIDUAL_FEASIBILITY_AUDIT.md`:
identifying the Stage 1038 non-stationary path, the Stage 1117
owner-saving path and the Stage 1179 transition-labour path with
one dated canonical path. Stages 1770 and 1771 are imported.
This file still carries its own copy of the specification in
its own namespace: `Primitives` supplied only, every outcome
(`s`, `kappa`, `m`, `p`, `w`, `ph`, shares, ballot, retained,
floor, ESC, sector) a `JointState` coordinate constrained by
`JointEquilibrium`, never a primitive field. Identification
with Stage 1771 is now proved, not assumed:
`toDatedPrimitives` and `toDatedState` translate field by
field, `jointEquilibrium_iff_dated` proves the two equilibrium
predicates agree under that translation, and
`dated_existence_on_this_tuple` applies Stage 1771
`dated_joint_existence_PARTIAL` to give existence on this
file's tuple. Identification with the Stage 1770 tuple is
OPEN, for an exact reason: Stage 1770 `Primitives` has no
`A, alpha, gamma, Lbar, K0, x0, q, a, cap` fields and instead
carries endowments, two technology coefficients, two
depreciation rates, a shock path, entry costs and sector
technology, while its `JointState` has consumption, hours,
output, two investment coordinates, dividends, an active set
and ESC assets and liabilities where this tuple has a per-agent
ESC coordinate and no consumption, hours, output, investment,
dividend or active-set coordinate. No field-by-field
translation exists between those records, and none is faked.
`canonical_identification_obstruction_NEGATIVE` also records
that a Stage 1771 sketch equilibrium can violate the canonical
`StrongSavingLeg` equation, so identification with the
canonical tuple does not extend without that equation.

**Results.** `canonical_coordinates_dated`: on any canonical
equilibrium path the dated coordinates are explicit functions of
the current distribution. `s_t` is the Stage 1117/1177 share form
at aggregate patience `aggPatience par (z t).x`, `kappa_t = β / (1 + β)`,
`m_t` is ownership share times the dividend pool, `ballot_t = x_t`,
and capital accumulation expands to
`K_{t+1} = α * βbar_t * (A * K_t) + βbar_t * (1 - δ) * K_t`.
`owner_path_identification_PARTIAL`: under three named
identification hypotheses. aggregate patience is the constant
`β0` along the path, canonical capital is the Stage 1117 owner
path `Ko` at `β0`, and canonical output `A * K_t` is the owner
path output `Yk`. the canonical dated share is exactly the owner
rule share and canonical successor capital is exactly the owner
path successor, composing Stage 1117 `saving_share` in proof.
`labour_at_canonical_wage`: at the derived canonical wage path,
which is positive from primitives, Stage 1179 labour clearing
holds at every date, composing `labour_transition_exists`.

**Built on.** Stage 1117 `OwnerSavingPath.saving_share` and
`OwnerSavingPath.constant_share_negative`, with
`LabourCorners.Hyp` as in Stage 1670; Stage 1179
`TransitionDividendLabour.labour_transition_exists` as in Stage
1700; Stage 1791 stock-flow successor; Stage 1670's derived
share form. Stage 1038 `NonStationaryEquilibrium.exists_nonstationary`
is deliberately not composed as an identification: its economy
carries a constant supplied share `e.s`, and the NEGATIVE below is
exactly the obstruction to identifying that path with a dated
share path at varying capital-output ratios (Stage 1700's
characterisation, restated on the canonical tuple).

**Supplied vs derived.**

| Object | Status in this stage |
| --- | --- |
| `Primitives` (patience, technology, depreciation, rule parameters, endowments, compute technology/capacity); owner-path data `μ m φ i0`, `β0`; labour data `μ φ θ` | Supplied primitives / comparison-path data |
| Dated `s_t`, `kappa_t`, `m_t`, `ballot_t`, wage positivity, successor capital expansion | Derived from the canonical legs |
| Owner-rule share and successor under the three identification hypotheses | Derived, composing Stage 1117 |
| Labour clearing level at each canonical wage | Derived, composing Stage 1179 |
| The three identification hypotheses themselves (constant aggregate patience, `K_t = Ko t`, `A * K_t = Yk`) | Supplied hypotheses, named; NOT discharged |
| Identification with Stage 1038 constant-share path; convergence `s_t → s*` | Not claimed; NEGATIVE boundary / Stage 1778 |

**NEGATIVE.** `constant_share_NEGATIVE` (Stage 1117): no constant
share satisfies the owner rule at two capital-output ratios, so
the Stage 1038 constant-`e.s` path cannot be identified with the
canonical dated path in general. `s_distribution_dependent_NEGATIVE`:
the canonical dated share itself moves with the distribution
(`0` at patience `1/2`, `1/4` at patience `3/4`, unit capital), so
there is no distribution-free share to identify with either.

**Non-vacuity.** `witness_concrete`: the canonical state legs are
inhabited at concrete primitives with derived share `1/8`, and
Stage 1179 labour clearing holds at concrete wage `2`.

**Status: PARTIAL.** The canonical coordinates are dated and
explicit, and the owner/labour identifications hold exactly under
the named hypotheses. The hard core that remains is discharging
those hypotheses: aggregate patience is constant only under
homogeneous patience or a stationary distribution, canonical
output `A * K` is not yet identified with the owner path's
labour-clearing output `Yk`, and the Stage 1038 path is blocked
by the constant-share NEGATIVE rather than identified. That is
residual 1's remaining content, stated plainly instead of bridged.

**Not claimed.** Unconditional identification of the three paths;
`s_t → s*` convergence; identification with the Stage 1770
tuple, OPEN for the field mismatch stated above. Identification
with Stage 1771 is proved by translation, as stated above.

**Kill criterion.** If discharging the identification hypotheses
needs a supplied dated `s_t` sequence, a supplied aggregate
patience path, or a new supplied outcome field, the residual
stays PARTIAL; conjoining legs about unidentified tuples is not
closure.
-/

namespace PathIdentificationCanonical

variable {I κ J : Type*} [Fintype I] [Fintype κ] [Fintype J]
  [Nonempty I]

/-- Supplied primitives only: patience, technology, depreciation,
institutional rule parameters, endowments, compute technology and
capacity. No outcome coordinate (`s`, `kappa`, `m`, `p`, `w`, `ph`,
successor shares, ballot, retained, floor, ESC balances, sector
allocations) is a field of this record. -/
structure Primitives (I κ J : Type*) where
  β : I → ℝ
  A : ℝ
  α : ℝ
  γ : ℝ
  δ : ℝ
  lam : ℝ
  Lbar : ℝ
  K0 : ℝ
  x0 : I → ℝ
  q : κ → ℝ
  a : κ → ℝ
  cap : J → ℝ
  retainedRate : ℝ
  floorRate : ℝ

/-- Canonical dated joint state. Every outcome is a coordinate
here, constrained by `JointEquilibrium`, never supplied through
`Primitives`. -/
structure JointState (I κ J : Type*) where
  K : ℝ
  Kc : ℝ
  x : I → ℝ
  s : ℝ
  kappa : I → ℝ
  m : I → ℝ
  p : κ → ℝ
  w : ℝ
  ph : ℝ
  retained : ℝ
  floor : ℝ
  ballot : I → ℝ
  esc : I → ℝ
  sector : J → ℝ

/-- Distribution-weighted aggregate patience at shares `x`. -/
def aggPatience (par : Primitives I κ J) (x : I → ℝ) : ℝ :=
  ∑ i, x i * par.β i

/-- Adopted FOC saving fraction (Stage 1786). -/
noncomputable def focKappa (par : Primitives I κ J) : I → ℝ :=
  fun i => par.β i / (1 + par.β i)

/-- The dated derived aggregate saving share: the Stage 1117/1177
share form at aggregate patience. A function of the current
distribution and capital, not a supplied constant. -/
noncomputable def sOf (par : Primitives I κ J) (K : ℝ) (x : I → ℝ) : ℝ :=
  par.α * aggPatience par x
    - (1 - aggPatience par x) * (1 - par.δ) * K / (par.A * K)

/-- Dividend pool at capital `K`: the capital share of output,
distributed by ownership shares into the `m` coordinate. -/
def dividendPool (par : Primitives I κ J) (K : ℝ) : ℝ :=
  par.α * (par.A * K)

/-- State legs at one date: every outcome coordinate is pinned by
primitives and the current `(K, x)`; nothing is free. The price
leg is the slack unit-cost pin; the binding price is Stage 1773. -/
def StateLegs (par : Primitives I κ J) (z : JointState I κ J) :
    Prop :=
  0 < z.K ∧
  (∀ i, 0 < z.x i) ∧
  (∑ i, z.x i) = 1 ∧
  z.ballot = z.x ∧
  z.kappa = focKappa par ∧
  z.s = sOf par z.K z.x ∧
  (∀ i, z.m i = z.x i * dividendPool par z.K) ∧
  z.w = (1 - par.α) * (par.A * z.K) / par.Lbar ∧
  (∀ k, z.p k = JointComputeFactorChoice.unitCost par.q par.a) ∧
  z.ph = dividendPool par z.K ∧
  z.retained = par.retainedRate * dividendPool par z.K ∧
  z.floor = par.floorRate * (par.A * z.K) ∧
  (∀ i, z.esc i = z.x i * z.retained) ∧
  z.Kc = ∑ j, par.cap j ∧
  z.sector = par.cap

/-- Dated stock-flow successor shares (Stage 1791 semantic
split, listed change). Existing claim stock value is `ph`
(dividend pool), retained at shares `x`. New saving-financed
issuance amounts are `a i = kappa i * m i`, actual saving rate
times income. Post-issuance share is
`(ph * x i + a i) / (ph + sum a)`. This replaces
`saveStep kappa x`, which used saving rate as ownership weight.
Omega `a i / sum a` allocates new issuance only, not entire
transition. Equal-grant lam mixing is canonical survivor. -/
noncomputable def successorShares (par : Primitives I κ J)
    (K : ℝ) (x : I → ℝ) : I → ℝ :=
  CanonicalJointTuple.postIssuanceShares
    (dividendPool par K) 1
    (fun i => focKappa par i * (x i * dividendPool par K)) x

/-- Canonical dated joint equilibrium: state legs at every date,
capital accumulation at the dated derived share, ownership
successor by explicit stock-flow issuance from saving amounts, and the
primitive endowment as initial state. -/
def JointEquilibrium (par : Primitives I κ J)
    (z : ℕ → JointState I κ J) : Prop :=
  (∀ t, StateLegs par (z t)) ∧
  (∀ t, (z (t + 1)).K
    = (1 - par.δ) * (z t).K + (z t).s * (par.A * (z t).K)) ∧
  (∀ t, (z (t + 1)).x
    = successorShares par (z t).K (z t).x) ∧
  (z 0).K = par.K0 ∧
  (z 0).x = par.x0

/-- The state the legs force at `(K, x)`: the construction reads
every coordinate off the legs, so no coordinate is chosen. -/
noncomputable def stateOf (par : Primitives I κ J) (u : ℝ × (I → ℝ)) :
    JointState I κ J where
  K := u.1
  Kc := ∑ j, par.cap j
  x := u.2
  s := sOf par u.1 u.2
  kappa := focKappa par
  m := fun i => u.2 i * dividendPool par u.1
  p := fun _ => JointComputeFactorChoice.unitCost par.q par.a
  w := (1 - par.α) * (par.A * u.1) / par.Lbar
  ph := dividendPool par u.1
  retained := par.retainedRate * dividendPool par u.1
  floor := par.floorRate * (par.A * u.1)
  ballot := u.2
  esc := fun i =>
    u.2 i * (par.retainedRate * dividendPool par u.1)
  sector := par.cap


omit [Fintype κ] [Fintype J] [Nonempty I] in
/-- Investment at the dated share, expanded (as Stage 1771). -/
theorem sOf_mul_output (par : Primitives I κ J)
    (hA : 0 < par.A) {K : ℝ} (hK : 0 < K) (x : I → ℝ) :
    sOf par K x * (par.A * K)
      = par.α * aggPatience par x * (par.A * K)
        - (1 - aggPatience par x) * (1 - par.δ) * K := by
  unfold sOf
  field_simp

omit [Nonempty I] in
/-- **Headline (dated coordinates).** On a canonical equilibrium
path every dated coordinate is an explicit function of the current
distribution and capital; successor capital expands at aggregate
patience. Nothing dated is supplied. -/
theorem canonical_coordinates_dated (par : Primitives I κ J)
    (hA : 0 < par.A) {z : ℕ → JointState I κ J}
    (hz : JointEquilibrium par z) :
    (∀ t, (z t).s = par.α * aggPatience par (z t).x
      - (1 - aggPatience par (z t).x) * (1 - par.δ) * (z t).K
        / (par.A * (z t).K)) ∧
    (∀ t, (z t).kappa = focKappa par) ∧
    (∀ t i, (z t).m i = (z t).x i * dividendPool par (z t).K) ∧
    (∀ t, (z t).ballot = (z t).x) ∧
    (∀ t, (z (t + 1)).K
      = par.α * aggPatience par (z t).x * (par.A * (z t).K)
        + aggPatience par (z t).x * (1 - par.δ) * (z t).K) := by
  refine ⟨fun t => (hz.1 t).2.2.2.2.2.1,
    fun t => (hz.1 t).2.2.2.2.1,
    fun t i => (hz.1 t).2.2.2.2.2.2.1 i,
    fun t => (hz.1 t).2.2.2.1, fun t => ?_⟩
  rw [hz.2.1 t, (hz.1 t).2.2.2.2.2.1,
    sOf_mul_output par hA (hz.1 t).1]
  ring

omit [Nonempty I] in
/-- **Owner-path identification (PARTIAL).** Under the three named
identification hypotheses, the canonical dated share is the Stage
1117 owner-rule share and successor capital is the owner-path
successor, composing `OwnerSavingPath.saving_share`. The
hypotheses are supplied, not discharged: that is the residual. -/
theorem owner_path_identification_PARTIAL
    (par : Primitives I κ J) {μ m φ : I → ℝ} {i0 : I} {β0 : ℝ}
    (H : LabourCorners.Hyp μ m φ par.A par.α i0)
    (hβ0 : 0 < β0) (hδ : par.δ ≤ 1) (hK0 : 0 < par.K0)
    {z : ℕ → JointState I κ J} (hz : JointEquilibrium par z)
    (hβbar : ∀ t, aggPatience par (z t).x = β0)
    (hKpath : ∀ t, (z t).K
      = OwnerSavingPath.Ko μ m φ par.A par.α β0 par.δ par.K0 t)
    (hY : ∀ t, par.A * (z t).K
      = OwnerSavingPath.Yk μ m φ par.A par.α (z t).K) :
    (∀ t, (z t).s = par.α * β0
      - (1 - β0) * (1 - par.δ) * (z t).K
        / OwnerSavingPath.Yk μ m φ par.A par.α (z t).K) ∧
    (∀ t, (z (t + 1)).K
      = OwnerSavingPath.Ko μ m φ par.A par.α β0 par.δ par.K0
          (t + 1)) := by
  have hs : ∀ t, (z t).s = par.α * β0
      - (1 - β0) * (1 - par.δ) * (z t).K
        / OwnerSavingPath.Yk μ m φ par.A par.α (z t).K := by
    intro t
    rw [(hz.1 t).2.2.2.2.2.1]
    unfold sOf
    rw [hβbar t, hY t]
  refine ⟨hs, fun t => ?_⟩
  have hown := OwnerSavingPath.saving_share H hβ0 hδ hK0 t
  dsimp only at hown
  rw [hz.2.1 t, hs t, ← hY t, hown, ← hKpath t, ← hY t]
  ring

/-- **Labour identification.** The canonical wage is positive from
primitives, and Stage 1179 labour clearing holds at that derived
wage at every date, composing `labour_transition_exists`. -/
theorem labour_at_canonical_wage (par : Primitives I κ J)
    (hA : 0 < par.A) (hα1 : par.α < 1) (hLbar : 0 < par.Lbar)
    {z : ℕ → JointState I κ J} (hz : JointEquilibrium par z)
    {μ φ : I → ℝ} {θ : ℕ → I → ℝ}
    (hμ : ∀ i, 0 < μ i) (hφ : ∀ i, 0 < φ i)
    (hθ : ∀ t i, 0 ≤ θ t i) :
    (∀ t, 0 < (z t).w) ∧
    ∀ t, ∃! L : ℝ, 0 < L
      ∧ DividendHours.supply ((z t).w) μ φ (θ t) L = L := by
  have hw : ∀ t, 0 < (z t).w := by
    intro t
    rw [(hz.1 t).2.2.2.2.2.2.2.1]
    exact div_pos (mul_pos (by linarith)
      (mul_pos hA (hz.1 t).1)) hLbar
  exact ⟨hw, fun t =>
    TransitionDividendLabour.labour_transition_exists hw hμ hφ hθ t⟩

/-- **NEGATIVE.** A constant supplied share cannot be the dated
share at two capital-output ratios (Stage 1117 composed); this is
the obstruction to identifying the Stage 1038 constant-share path
with the canonical dated path. -/
theorem constant_share_NEGATIVE
    {α s β δ K1 Y1 r1 K2 Y2 r2 : ℝ} (hβ1 : β < 1) (hδ1 : δ < 1)
    (hY1 : 0 < Y1) (hY2 : 0 < Y2) (h1 : r1 * K1 = α * Y1)
    (h2 : r2 * K2 = α * Y2) (hne : K1 / Y1 ≠ K2 / Y2) :
    ¬ (s * Y1 + (1 - δ) * K1 = β * (1 - δ + r1) * K1 ∧
      s * Y2 + (1 - δ) * K2 = β * (1 - δ + r2) * K2) := by
  rintro ⟨e1, e2⟩
  exact hne (OwnerSavingPath.constant_share_negative hβ1 hδ1 hY1 hY2
    h1 h2 e1 e2)

/-- **NEGATIVE.** The canonical dated share moves with the
distribution: patience `1/2` gives share `0`, patience `3/4` gives
`1/4`, at unit capital. No distribution-free share exists. -/
theorem s_distribution_dependent_NEGATIVE :
    sOf (I := Fin 2) (κ := Fin 1) (J := Fin 1)
        { β := fun i => if i = 0 then 1 / 2 else 3 / 4, A := 1,
          α := 1 / 2, γ := 1 / 2, δ := 1 / 2, lam := 1, Lbar := 1,
          K0 := 1, x0 := fun i => if i = 0 then 1 else 0,
          q := fun _ => 1, a := fun _ => 1, cap := fun _ => 1 / 4,
          retainedRate := 1 / 4, floorRate := 1 / 8 }
        1 (fun i => if i = 0 then 1 else 0)
      ≠ sOf (I := Fin 2) (κ := Fin 1) (J := Fin 1)
        { β := fun i => if i = 0 then 1 / 2 else 3 / 4, A := 1,
          α := 1 / 2, γ := 1 / 2, δ := 1 / 2, lam := 1, Lbar := 1,
          K0 := 1, x0 := fun i => if i = 0 then 1 else 0,
          q := fun _ => 1, a := fun _ => 1, cap := fun _ => 1 / 4,
          retainedRate := 1 / 4, floorRate := 1 / 8 }
        1 (fun i => if i = 0 then 0 else 1) := by
  norm_num [sOf, aggPatience, Fin.sum_univ_two]

/-- **Non-vacuity witness.** Canonical legs inhabited at concrete
primitives with derived share `1/8`; Stage 1179 clearing at wage
`2`. -/
theorem witness_concrete :
    StateLegs (I := Fin 1) (κ := Fin 1) (J := Fin 1)
        { β := fun _ => 1 / 2, A := 2, α := 1 / 2, γ := 1 / 2,
          δ := 1 / 2, lam := 1, Lbar := 1, K0 := 1,
          x0 := fun _ => 1, q := fun _ => 1, a := fun _ => 1,
          cap := fun _ => 1 / 4, retainedRate := 1 / 4,
          floorRate := 1 / 8 }
        (stateOf (I := Fin 1) (κ := Fin 1) (J := Fin 1)
          { β := fun _ => 1 / 2, A := 2, α := 1 / 2,
            γ := 1 / 2, δ := 1 / 2, lam := 1, Lbar := 1, K0 := 1,
            x0 := fun _ => 1, q := fun _ => 1, a := fun _ => 1,
            cap := fun _ => 1 / 4, retainedRate := 1 / 4,
            floorRate := 1 / 8 } (1, fun _ => 1))
      ∧ (stateOf (I := Fin 1) (κ := Fin 1) (J := Fin 1)
          { β := fun _ => 1 / 2, A := 2, α := 1 / 2, γ := 1 / 2,
            δ := 1 / 2, lam := 1, Lbar := 1, K0 := 1,
            x0 := fun _ => 1, q := fun _ => 1, a := fun _ => 1,
            cap := fun _ => 1 / 4, retainedRate := 1 / 4,
            floorRate := 1 / 8 } (1, fun _ => 1)).s = 1 / 8
      ∧ ∃! L : ℝ, 0 < L ∧ DividendHours.supply
          ((fun _ : ℕ => (2 : ℝ)) 0) (1 : Fin 1 → ℝ)
          (1 : Fin 1 → ℝ)
          ((fun (_ : ℕ) (_ : Fin 1) => (0 : ℝ)) 0) L = L := by
  refine ⟨⟨by norm_num [stateOf], fun _ => by norm_num [stateOf],
    by simp [stateOf], rfl, rfl,
    rfl, fun _ => rfl, rfl, fun _ => rfl, rfl, rfl, rfl,
    fun _ => rfl, rfl, rfl⟩, ?_, ?_⟩
  · norm_num [stateOf, sOf, aggPatience]
  · exact TransitionDividendLabour.labour_transition_exists
      (μ := (1 : Fin 1 → ℝ)) (φ := (1 : Fin 1 → ℝ))
      (w := fun _ : ℕ => (2 : ℝ))
      (θ := fun (_ : ℕ) (_ : Fin 1) => (0 : ℝ))
      (by intro t; norm_num)
      (by intro i; rw [Pi.one_apply]; norm_num)
      (by intro i; rw [Pi.one_apply]; norm_num)
      (by intro t i; exact le_refl 0) 0

/-- **Canonical identification obstruction (composition).**
Stage 1771's sketch equilibrium exists, yet its translation
into the Stage 1770 tuple violates the canonical s_eq leg.
Identification in this stage therefore does not extend to
the canonical tuple without the StrongSavingLeg equation.
OPEN: a dated path satisfying StrongSavingLeg at every date. -/
theorem canonical_identification_obstruction_NEGATIVE :
    ∃ z : ℕ → DatedJointExistence.JointState (Fin 1) (Fin 1) (Fin 1),
      DatedJointExistence.JointEquilibrium
        DatedJointExistence.witnessPar z ∧
      ¬ DatedJointExistence.StrongSavingLeg
        DatedJointExistence.witnessPar (z 0) :=
  by
  obtain ⟨z, hz, hneg, -⟩ :=
    DatedJointExistence.sketch_equilibrium_not_canonical_strong_NEGATIVE
  exact ⟨z, hz, hneg⟩

/-- Field-by-field translation of this file's primitives to
Stage 1771 primitives. The two records have the same fields;
the translation is proved to carry equilibrium in
`jointEquilibrium_iff_dated`, not assumed to. -/
def toDatedPrimitives (par : Primitives I κ J) :
    DatedJointExistence.Primitives I κ J where
  β := par.β
  A := par.A
  α := par.α
  γ := par.γ
  δ := par.δ
  lam := par.lam
  Lbar := par.Lbar
  K0 := par.K0
  x0 := par.x0
  q := par.q
  a := par.a
  cap := par.cap
  retainedRate := par.retainedRate
  floorRate := par.floorRate

#print axioms PathIdentificationCanonical.toDatedPrimitives

/-- Field-by-field translation of this file's joint state to
Stage 1771 joint state. -/
def toDatedState (z : JointState I κ J) :
    DatedJointExistence.JointState I κ J where
  K := z.K
  Kc := z.Kc
  x := z.x
  s := z.s
  kappa := z.kappa
  m := z.m
  p := z.p
  w := z.w
  ph := z.ph
  retained := z.retained
  floor := z.floor
  ballot := z.ballot
  esc := z.esc
  sector := z.sector

#print axioms PathIdentificationCanonical.toDatedState

omit [Nonempty I] in
/-- **Identification with Stage 1771, proved.** This file's
equilibrium predicate at `par` and path `z` holds exactly when
Stage 1771 `JointEquilibrium` holds at the translated
primitives and translated path. Every leg is the same equation
in the same coordinates, which the proof checks leg by leg. -/
theorem jointEquilibrium_iff_dated (par : Primitives I κ J)
    (z : ℕ → JointState I κ J) :
    JointEquilibrium par z ↔
      DatedJointExistence.JointEquilibrium (toDatedPrimitives par)
        (fun t => toDatedState (z t)) := by
  constructor
  · rintro ⟨hlegs, hK, hx, hK0, hx0⟩
    refine ⟨fun t => ?_, hK, hx, hK0, hx0⟩
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12,
      h13, h14, h15⟩ := hlegs t
    exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12,
      h13, h14, h15⟩
  · rintro ⟨hlegs, hK, hx, hK0, hx0⟩
    refine ⟨fun t => ?_, hK, hx, hK0, hx0⟩
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12,
      h13, h14, h15⟩ := hlegs t
    exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12,
      h13, h14, h15⟩

#print axioms PathIdentificationCanonical.jointEquilibrium_iff_dated

/-- Inverse translation of a Stage 1771 state to this file's
state, field by field. -/
def ofDatedState (z : DatedJointExistence.JointState I κ J) :
    JointState I κ J where
  K := z.K
  Kc := z.Kc
  x := z.x
  s := z.s
  kappa := z.kappa
  m := z.m
  p := z.p
  w := z.w
  ph := z.ph
  retained := z.retained
  floor := z.floor
  ballot := z.ballot
  esc := z.esc
  sector := z.sector

#print axioms PathIdentificationCanonical.ofDatedState

/-- **Dated existence on this tuple, from Stage 1771.** Stage
1771 `dated_joint_existence_PARTIAL` at the translated
primitives gives a Stage 1771 equilibrium path; translating it
back field by field and applying `jointEquilibrium_iff_dated`
gives an equilibrium path on this file's tuple, with the dated
share, saving fractions, ballot and non-labour income legs
Stage 1771 derives. -/
theorem dated_existence_on_this_tuple (par : Primitives I κ J)
    (hβ : ∀ i, 0 < par.β i) (hA : 0 < par.A) (hα : 0 < par.α)
    (hδ : par.δ ≤ 1) (hK0 : 0 < par.K0)
    (hx0 : ∀ i, 0 < par.x0 i) (hx0sum : (∑ i, par.x0 i) = 1) :
    ∃ z : ℕ → JointState I κ J, JointEquilibrium par z ∧
      (∀ t, (z t).kappa = focKappa par) ∧
      (∀ t, (z t).ballot = (z t).x) ∧
      (∀ t, 0 < (z t).K) := by
  obtain ⟨z, hz, -, hkappa, hballot, -, hKpos⟩ :=
    DatedJointExistence.dated_joint_existence_PARTIAL
      (toDatedPrimitives par) hβ hA hα hδ hK0 hx0 hx0sum
  refine ⟨fun t => ofDatedState (z t), ?_, hkappa, hballot,
    hKpos⟩
  rw [jointEquilibrium_iff_dated]
  exact hz

#print axioms
  PathIdentificationCanonical.dated_existence_on_this_tuple

/-- **Corrected leg identification (composition).** Stage 1771
dated existence, with the corrected successor leg at every
date. This is the identification the original leg blocked. -/
theorem canonical_corrected_leg_on_path :
    ∃ z : ℕ → DatedJointExistence.JointState (Fin 1) (Fin 1) (Fin 1),
      DatedJointExistence.JointEquilibrium
        DatedJointExistence.witnessPar z ∧
      ∀ t, DatedJointExistence.CorrectedSuccessorLeg
        DatedJointExistence.witnessPar (z t) :=
  DatedJointExistence.corrected_leg_witness

end PathIdentificationCanonical

#print axioms PathIdentificationCanonical.canonical_coordinates_dated
#print axioms
  PathIdentificationCanonical.owner_path_identification_PARTIAL
#print axioms PathIdentificationCanonical.labour_at_canonical_wage
#print axioms PathIdentificationCanonical.constant_share_NEGATIVE
#print axioms
  PathIdentificationCanonical.s_distribution_dependent_NEGATIVE
#print axioms PathIdentificationCanonical.witness_concrete
#print axioms PathIdentificationCanonical.canonical_identification_obstruction_NEGATIVE
#print axioms PathIdentificationCanonical.canonical_corrected_leg_on_path
