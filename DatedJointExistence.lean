/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Shehzad Ahmed
-/
import CanonicalJointTuple
import ConstrainedShares
import EndogenousFactorPriceClearing
import OwnerSavingPath

/-!
# Dated joint existence, reconciled to the landed 1770 tuple (Stage 1771)

Integrated in v2.34. This stage attacks
residual 1 (dated-share path
identification, class B) at its first half: existence of a dated
path on a joint tuple. Round 2 reconciliation: Stage 1770 has
landed with a 22-field `JointState` (`K Kc x s kappaS m p w ph
retained floor ballot escAssets escLiabilities sector active c
hours Y invK invC div`), `s = ∑ kappaS * x`,
`m = div * x + endowment`, `escAssets = K + Kc`,
`escLiabilities = escAssets`, `ballot = x`, and the active set
by `entryCost ≤ ph * sectorTech`. The sketch tuple in this file
is NOT that tuple: its `Primitives` (β A α γ δ lam Lbar K0 x0
q a cap retainedRate floorRate) and 14-field `JointState` with
per-agent `esc : I → ℝ`, `s = sOf` (the optimal share form
`α * aggPatience - (1 - aggPatience) * (1 - δ) * K / (A * K)`)
and `kappa = β / (1 + β)` are a different, weaker specification. The final section imports Stage 1770
and adds `toCanonical`, the explicit translation to
`CanonicalJointTuple.JointState` filling
`c`/`hours`/`Y`/`invK`/`invC`/`div`/`active`/
`escAssets`/`escLiabilities`. Proved there, coordinate by
coordinate: ballot, ESC, active-rule and consumption-formula
legs survive; the `m` leg holds exactly under the
div/endowment identification `endowment i = x i * retained`;
the sector-sum leg holds exactly when `∑ cap = K` and fails
in general (NEGATIVE, capacity `1/4` at unit capital); and
crucially the optimality equality `sOf = ∑ kappa * x` is the
named `StrongSavingLeg`, which fails in general
(`1/8 ≠ 1/2` at the witness), so a sketch equilibrium is NOT
unconditionally a canonical strong equilibrium.

**Results.** Reconciliation: `toCanonical_fields` (all 22
coordinates), `canonical_surviving_legs`,
`canonical_m_leg_iff`, `canonical_sector_sum_iff`,
`original_s_leg_iff_strong`, and the NEGATIVEs
`canonical_sector_sum_NEGATIVE`, `strong_saving_leg_NEGATIVE`,
`sketch_equilibrium_not_canonical_strong_NEGATIVE`.
Sketch existence: `dated_joint_existence_PARTIAL`: from primitives alone
(patience profile, technology, depreciation, issuance and
retained/floor rule parameters, compute technology and capacity,
initial capital and ownership endowment) there exists a dated path
`z : ℕ → JointState` satisfying `JointEquilibrium`, constructed by
iterating the successor map the predicate itself imposes: capital
accumulates at the dated derived saving share `sOf` (the Stage
1117/1177 share form at distribution-weighted aggregate patience),
ownership shares move by the Stage 909 saving step at the derived
fractions `kappa = β / (1 + β)`, and every other coordinate (`s`, `kappa`,
`m`, `p`, `w`, `ph`, `retained`, `floor`, `ballot`, `esc`,
`sector`, `Kc`) is read off the state legs at each date. No dated
sequence `s_t` is supplied, and the initial state is the primitive
endowment, not a kernel-selected state. `equilibrium_path_unique`:
any two equilibrium paths for the same primitives agree in every
coordinate at every date, so the constructed path is the path.

**Built on.** Stage 1791 stock-flow `successorShares`
(ownership successor, replacing saveStep); Stage 1117
`OwnerSavingPath.constant_share_negative` (NEGATIVE); the dated
share form `sOf` is the Stage 1117 `saving_share` / Stage 1177
`saveShare` expression at aggregate patience, as isolated in
Stage 1670; `JointComputeFactorChoice.unitCost` (slack price leg,
Stage 1320 object). Stage 1708's kernel-selected existence
(Stage 1321 `deterministic_exists`) is deliberately not composed:
its parameter record carries supplied outcome coordinates and its
initial state is kernel-selected, both of which the audit's kill
criterion excludes from closure.

**Supplied vs derived.**

| Object | Status in this stage |
| --- | --- |
| `Primitives`: patience `β`, technology `A α γ`, depreciation `δ`, issuance rule `lam`, labour endowment `Lbar`, initial `K0 x0`, compute technology `q a`, capacity `cap`, retained/floor rule rates | Supplied; primitives only, no outcome fields |
| Path `z`, dated `s_t = sOf`, `kappa_t = β / (1 + β)`, `m_t`, `w_t`, `ph_t`, `retained_t`, `floor_t`, `ballot_t = x_t`, `esc_t`, `sector_t`, `Kc_t`, successor shares and capital | Derived in-proof by construction from primitives |
| Slack price leg `p_t = unitCost q a` | Derived as stated; binding scarcity price is Stage 1773, not claimed here |
| Household Euler/envelope optimality, firm compute demand, governance ballot equilibrium, viability-kernel membership, transversality | Not in this predicate; not claimed |
| Translation `toCanonical` to the exact 1770 22 fields; ballot/ESC/active/consumption legs | Proved; ESC/consumption by construction, ballot inherited, active at supplied comparison `entryCost`/`sectorTech` |
| Canonical `m` leg; sector-sum leg | Conditional exactly on `endowment i = x i * retained`; on `∑ cap = K` (NEGATIVE otherwise) |
| Canonical strong leg `sOf = ∑ kappa * x` (`StrongSavingLeg`) | False in general (NEGATIVE `1/8 ≠ 1/2`); sketch equilibrium ≠ canonical strong equilibrium unconditionally |
| Remaining 1770 legs (production with compute/shock, profit split, goods/issuance clearing, price normalisation, floor rule, contestability, `kappa` normalisation, successor mixing at `lam`) | Not established for the translation; not claimed |
| Identification with Stage 1770 module itself, with Stage 1038/1117/1179 paths, with compute-augmented output | Not claimed; paths Stage 1772 |

**NEGATIVE.** `constant_share_NEGATIVE`: one constant saving share
cannot satisfy the owner saving rule at two dates with different
capital-output ratios (Stage 1117 composed). The dated share in
the headline is therefore necessary, not a modelling taste: any
tuple carrying a constant supplied `s` in place of `sOf` fails
exactly here.

**Non-vacuity.** `witness_concrete`: concrete primitives
(`β = 1/2`, `A = 2`, `α = δ = 1/2`, `K0 = 1`, one agent) admit an
equilibrium path with `(z 0).K = 1` and derived `(z 0).s = 1/8`.

**Status: PARTIAL.** Exact survivors: dated existence and
uniqueness for the sketch predicate from primitives only, no
supplied `s_t` sequence, no kernel selection; and, for the
translation to the exact landed 1770 fields, the ballot, ESC,
active-rule and consumption-formula legs, with `m` and
sector-sum exactly under their named conditions. Exact
non-survivors: the strong saving leg `sOf = ∑ kappa * x`
fails in general, so sketch existence does not yield a
canonical (1770) equilibrium, strong or otherwise, without
imposing that equation and the remaining 1770 legs listed
above; optimality (Euler/envelope, firm demand at a binding
price), governance equilibrium, viability and transversality
are not legs of the sketch predicate; output is the reduced
form `A * K`. Quoting this as existence of the full joint
fixed point would overclaim by exactly those legs.

**Not claimed.** Full joint fixed point existence; canonical
1770 equilibrium existence (blocked by `StrongSavingLeg`
NEGATIVE); binding price in tuple (1773); path identification
with 1038/1117/1179 (1772); stochastic, entry/exit, scope legs.

**Kill criterion.** If closing the remaining legs requires a new
supplied outcome field in `Primitives`, or existence only from a
kernel-selected initial state, or a supplied dated `s_t` sequence,
this stage stays PARTIAL and the residual is restated, not closed.
-/

namespace DatedJointExistence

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

/-- Adopted FOC saving fraction (Stage 1786 statement change:
formerly `kappa = β`). Log-utility first-order value. -/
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

/-- Successor `(K, x)` pair imposed by the equilibrium predicate. -/
noncomputable def stepPair (par : Primitives I κ J) (u : ℝ × (I → ℝ)) :
    ℝ × (I → ℝ) :=
  ((1 - par.δ) * u.1 + sOf par u.1 u.2 * (par.A * u.1),
    successorShares par u.1 u.2)

/-- The constructed dated `(K, x)` path from the endowment. -/
noncomputable def pairPath (par : Primitives I κ J) : ℕ → ℝ × (I → ℝ)
  | 0 => (par.K0, par.x0)
  | t + 1 => stepPair par (pairPath par t)

omit [Fintype κ] [Fintype J] in
theorem aggPatience_pos (par : Primitives I κ J)
    (hβ : ∀ i, 0 < par.β i) {x : I → ℝ} (hx : ∀ i, 0 < x i) :
    0 < aggPatience par x :=
  Finset.sum_pos (fun i _ => mul_pos (hx i) (hβ i))
    Finset.univ_nonempty

omit [Fintype κ] [Fintype J] [Nonempty I] in
/-- Investment at the dated share, expanded: the share form makes
next capital a positive combination of output and surviving
capital, which is what keeps the constructed path positive. -/
theorem sOf_mul_output (par : Primitives I κ J)
    (hA : 0 < par.A) {K : ℝ} (hK : 0 < K) (x : I → ℝ) :
    sOf par K x * (par.A * K)
      = par.α * aggPatience par x * (par.A * K)
        - (1 - aggPatience par x) * (1 - par.δ) * K := by
  unfold sOf
  field_simp

omit [Fintype κ] [Fintype J] in
theorem pairPath_spec (par : Primitives I κ J)
    (hβ : ∀ i, 0 < par.β i) (hA : 0 < par.A) (hα : 0 < par.α)
    (hδ : par.δ ≤ 1) (hK0 : 0 < par.K0)
    (hx0 : ∀ i, 0 < par.x0 i) (hx0sum : (∑ i, par.x0 i) = 1) :
    ∀ t, 0 < (pairPath par t).1
      ∧ (∀ i, 0 < (pairPath par t).2 i)
      ∧ (∑ i, (pairPath par t).2 i) = 1 := by
  intro t
  induction t with
  | zero => exact ⟨hK0, hx0, hx0sum⟩
  | succ t ih =>
    obtain ⟨hK, hx, hxsum⟩ := ih
    have hβbar : 0 < aggPatience par (pairPath par t).2 :=
      aggPatience_pos par hβ hx
    refine ⟨?_, ?_, ?_⟩
    · have hstep : (pairPath par (t + 1)).1
          = par.α * aggPatience par (pairPath par t).2
              * (par.A * (pairPath par t).1)
            + aggPatience par (pairPath par t).2
              * (1 - par.δ) * (pairPath par t).1 := by
        show (stepPair par (pairPath par t)).1 = _
        unfold stepPair
        rw [sOf_mul_output par hA hK]
        ring
      rw [hstep]
      have h1 : 0 < par.α * aggPatience par (pairPath par t).2
          * (par.A * (pairPath par t).1) :=
        mul_pos (mul_pos hα hβbar) (mul_pos hA hK)
      have h2 : 0 ≤ aggPatience par (pairPath par t).2
          * (1 - par.δ) * (pairPath par t).1 :=
        mul_nonneg (mul_nonneg hβbar.le (by linarith)) hK.le
      linarith
    · intro i
      show 0 < successorShares par (pairPath par t).1
        (pairPath par t).2 i
      unfold successorShares
        CanonicalJointTuple.postIssuanceShares
      apply div_pos
      · have hV : 0 < dividendPool par (pairPath par t).1 :=
          mul_pos hα (mul_pos hA hK)
        have ha : 0 < focKappa par i
            * ((pairPath par t).2 i
              * dividendPool par (pairPath par t).1) :=
          mul_pos (div_pos (hβ i) (by linarith [hβ i]))
            (mul_pos (hx i) hV)
        have hVx : 0 < dividendPool par (pairPath par t).1
            * (pairPath par t).2 i := mul_pos hV (hx i)
        have hterm : dividendPool par (pairPath par t).1
              * (pairPath par t).2 i
            + 1 * (focKappa par i
              * ((pairPath par t).2 i
                * dividendPool par (pairPath par t).1))
            + (1 - 1) * (∑ j, focKappa par j
              * ((pairPath par t).2 j
                * dividendPool par (pairPath par t).1))
              / (Fintype.card I : ℝ)
          = dividendPool par (pairPath par t).1
              * (pairPath par t).2 i
            + focKappa par i
              * ((pairPath par t).2 i
                * dividendPool par (pairPath par t).1) := by ring
        rw [hterm]
        exact add_pos hVx ha
      · have hV : 0 < dividendPool par (pairPath par t).1 :=
          mul_pos hα (mul_pos hA hK)
        have hApos : 0 < ∑ j, focKappa par j
            * ((pairPath par t).2 j
              * dividendPool par (pairPath par t).1) :=
          Finset.sum_pos (fun j _ => mul_pos
            (div_pos (hβ j) (by linarith [hβ j]))
            (mul_pos (hx j) hV)) Finset.univ_nonempty
        linarith
    · show (∑ i, successorShares par (pairPath par t).1
        (pairPath par t).2 i) = 1
      unfold successorShares
        CanonicalJointTuple.postIssuanceShares
      rw [← Finset.sum_div]
      have hV : 0 < dividendPool par (pairPath par t).1 :=
        mul_pos hα (mul_pos hA hK)
      have hnum : (∑ i, (dividendPool par (pairPath par t).1
            * (pairPath par t).2 i
          + 1 * (focKappa par i
            * ((pairPath par t).2 i
              * dividendPool par (pairPath par t).1))
          + (1 - 1) * (∑ j, focKappa par j
            * ((pairPath par t).2 j
              * dividendPool par (pairPath par t).1))
            / (Fintype.card I : ℝ)))
        = dividendPool par (pairPath par t).1
          + ∑ j, focKappa par j
            * ((pairPath par t).2 j
              * dividendPool par (pairPath par t).1) := by
        have hterm : ∀ i ∈ Finset.univ,
            dividendPool par (pairPath par t).1
                * (pairPath par t).2 i
              + 1 * (focKappa par i
                * ((pairPath par t).2 i
                  * dividendPool par (pairPath par t).1))
              + (1 - 1) * (∑ j, focKappa par j
                * ((pairPath par t).2 j
                  * dividendPool par (pairPath par t).1))
                / (Fintype.card I : ℝ)
            = dividendPool par (pairPath par t).1
                * (pairPath par t).2 i
              + focKappa par i
                * ((pairPath par t).2 i
                  * dividendPool par (pairPath par t).1) := by
          intro i _
          ring
        rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib,
          ← Finset.mul_sum, hxsum, mul_one]
      rw [hnum]
      apply div_self
      have hApos : 0 < ∑ j, focKappa par j
          * ((pairPath par t).2 j
            * dividendPool par (pairPath par t).1) :=
        Finset.sum_pos (fun j _ => mul_pos
          (div_pos (hβ j) (by linarith [hβ j]))
          (mul_pos (hx j) hV)) Finset.univ_nonempty
      positivity

/-- **Headline (PARTIAL).** Dated joint equilibrium exists from
primitives only: no supplied `s_t` sequence, no kernel-selected
initial state, every outcome coordinate derived at each date. -/
theorem dated_joint_existence_PARTIAL (par : Primitives I κ J)
    (hβ : ∀ i, 0 < par.β i) (hA : 0 < par.A) (hα : 0 < par.α)
    (hδ : par.δ ≤ 1) (hK0 : 0 < par.K0)
    (hx0 : ∀ i, 0 < par.x0 i) (hx0sum : (∑ i, par.x0 i) = 1) :
    ∃ z : ℕ → JointState I κ J, JointEquilibrium par z ∧
      (∀ t, (z t).s = sOf par (z t).K (z t).x) ∧
      (∀ t, (z t).kappa = focKappa par) ∧
      (∀ t, (z t).ballot = (z t).x) ∧
      (∀ t i, (z t).m i = (z t).x i * dividendPool par (z t).K) ∧
      (∀ t, 0 < (z t).K) := by
  refine ⟨fun t => stateOf par (pairPath par t), ⟨?_, ?_, ?_, rfl,
    rfl⟩, fun t => rfl, fun t => rfl, fun t => rfl, fun t i => rfl,
    fun t => (pairPath_spec par hβ hA hα hδ hK0 hx0 hx0sum t).1⟩
  · intro t
    obtain ⟨hK, hx, hxsum⟩ :=
      pairPath_spec par hβ hA hα hδ hK0 hx0 hx0sum t
    exact ⟨hK, hx, hxsum, rfl, rfl, rfl, fun i => rfl, rfl,
      fun k => rfl, rfl, rfl, rfl, fun i => rfl, rfl, rfl⟩
  · intro t
    rfl
  · intro t
    rfl

omit [Nonempty I] in
/-- **Uniqueness on the tuple.** Any two equilibrium paths for the
same primitives agree in capital, shares and every derived
coordinate at every date: the legs leave no coordinate free. -/
theorem equilibrium_path_unique (par : Primitives I κ J)
    {z z' : ℕ → JointState I κ J}
    (hz : JointEquilibrium par z) (hz' : JointEquilibrium par z') :
    ∀ t, (z t).K = (z' t).K ∧ (z t).x = (z' t).x
      ∧ (z t).s = (z' t).s ∧ (z t).kappa = (z' t).kappa
      ∧ (z t).m = (z' t).m ∧ (z t).ballot = (z' t).ballot
      ∧ (z t).ph = (z' t).ph ∧ (z t).w = (z' t).w
      ∧ (z t).retained = (z' t).retained
      ∧ (z t).floor = (z' t).floor ∧ (z t).esc = (z' t).esc
      ∧ (z t).p = (z' t).p ∧ (z t).Kc = (z' t).Kc
      ∧ (z t).sector = (z' t).sector := by
  have hKx : ∀ t, (z t).K = (z' t).K ∧ (z t).x = (z' t).x := by
    intro t
    induction t with
    | zero => exact ⟨by rw [hz.2.2.2.1, hz'.2.2.2.1],
        by rw [hz.2.2.2.2, hz'.2.2.2.2]⟩
    | succ t ih =>
      obtain ⟨hK, hx⟩ := ih
      have hs : (z t).s = (z' t).s := by
        rw [(hz.1 t).2.2.2.2.2.1, (hz'.1 t).2.2.2.2.2.1, hK, hx]
      refine ⟨?_, ?_⟩
      · rw [hz.2.1 t, hz'.2.1 t, hK, hs]
      · rw [hz.2.2.1 t, hz'.2.2.1 t, hK, hx]
  intro t
  obtain ⟨hK, hx⟩ := hKx t
  obtain ⟨-, -, -, hbal, hkap, hs, hm, hw, hp, hph, hret, hfloor,
    hesc, hKc, hsec⟩ := hz.1 t
  obtain ⟨-, -, -, hbal', hkap', hs', hm', hw', hp', hph', hret',
    hfloor', hesc', hKc', hsec'⟩ := hz'.1 t
  refine ⟨hK, hx, by rw [hs, hs', hK, hx], by rw [hkap, hkap'],
    ?_, by rw [hbal, hbal', hx], by rw [hph, hph', hK],
    by rw [hw, hw', hK], by rw [hret, hret', hK],
    by rw [hfloor, hfloor', hK], ?_, funext fun k => by
      rw [hp k, hp' k], by rw [hKc, hKc'], by rw [hsec, hsec']⟩
  · funext i
    rw [hm i, hm' i, hx, hK]
  · funext i
    rw [hesc i, hesc' i, hx, hret, hret', hK]

/-- **NEGATIVE.** A constant supplied share cannot be the dated
share: the owner rule at two different capital-output ratios
forces the ratios equal (Stage 1117 composed). -/
theorem constant_share_NEGATIVE
    {α s β δ K1 Y1 r1 K2 Y2 r2 : ℝ} (hβ1 : β < 1) (hδ1 : δ < 1)
    (hY1 : 0 < Y1) (hY2 : 0 < Y2) (h1 : r1 * K1 = α * Y1)
    (h2 : r2 * K2 = α * Y2) (hne : K1 / Y1 ≠ K2 / Y2) :
    ¬ (s * Y1 + (1 - δ) * K1 = β * (1 - δ + r1) * K1 ∧
      s * Y2 + (1 - δ) * K2 = β * (1 - δ + r2) * K2) := by
  rintro ⟨e1, e2⟩
  exact hne (OwnerSavingPath.constant_share_negative hβ1 hδ1 hY1 hY2
    h1 h2 e1 e2)

/-- **Non-vacuity witness.** Concrete primitives admit the path,
with derived initial share `1/8`. -/
theorem witness_concrete :
    ∃ z : ℕ → JointState (Fin 1) (Fin 1) (Fin 1),
      JointEquilibrium
        { β := fun _ => 1 / 2, A := 2, α := 1 / 2, γ := 1 / 2,
          δ := 1 / 2, lam := 1, Lbar := 1, K0 := 1,
          x0 := fun _ => 1, q := fun _ => 1, a := fun _ => 1,
          cap := fun _ => 1 / 4, retainedRate := 1 / 4,
          floorRate := 1 / 8 } z
      ∧ (z 0).K = 1 ∧ (z 0).s = 1 / 8 := by
  obtain ⟨z, hz, hs, -, -, -, -⟩ := dated_joint_existence_PARTIAL
    (I := Fin 1) (κ := Fin 1) (J := Fin 1)
    { β := fun _ => 1 / 2, A := 2, α := 1 / 2, γ := 1 / 2,
      δ := 1 / 2, lam := 1, Lbar := 1, K0 := 1, x0 := fun _ => 1,
      q := fun _ => 1, a := fun _ => 1, cap := fun _ => 1 / 4,
      retainedRate := 1 / 4, floorRate := 1 / 8 }
    (fun _ => by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (fun _ => by norm_num)
    (by simp)
  refine ⟨z, hz, hz.2.2.2.1, ?_⟩
  rw [hs 0, hz.2.2.2.1, hz.2.2.2.2]
  norm_num [sOf, aggPatience]

/-! ## Reconciliation with the landed Stage 1770 tuple

The sketch `JointState` above has 14 fields and `esc : I → ℝ`;
the landed Stage 1770 `JointState` has 22 fields, scalar
`escAssets`/`escLiabilities`, and additionally `active`, `c`,
`hours`, `Y`, `invK`, `invC`, `div`. Stage 1770 is imported
and `toCanonical` is the explicit translation into its
`JointState` (goods index `κ`).

Translation choices for coordinates the sketch does not carry:
`escAssets = escLiabilities = K + Kc` (the 1770 ESC legs, by
construction, discarding the sketch per-agent `esc`);
`active j` by the 1770 entry rule at supplied comparison data
`entryCost`/`sectorTech` (not sketch primitives); `hours = 1`
and `c` by the 1770 consumption formula at those hours (so
that leg holds by construction, not by optimality);
`Y = A * K` (sketch output; the 1770 production leg with its
compute term and shock is not thereby established);
`invK = s * (A * K)` (matching sketch capital accumulation
against the 1770 successor form); `invC = 0` (no compute
accumulation leg is claimed); `div = dividendPool - retained`
(net dividends). Exact survivors and failures are proved
coordinate by coordinate below. -/


/-- Explicit translation from the 14-field sketch state to the
22-field canonical state, filling the eight coordinates the
sketch does not carry as documented above. -/
noncomputable def toCanonical (par : Primitives I κ J)
    (entryCost sectorTech : J → ℝ) (z : JointState I κ J) :
    CanonicalJointTuple.JointState I κ J where
  K := z.K
  Kc := z.Kc
  x := z.x
  s := z.s
  kappaS := z.kappa
  m := z.m
  p := z.p
  w := z.w
  ph := z.ph
  retained := z.retained
  floor := z.floor
  ballot := z.ballot
  escAssets := z.K + z.Kc
  escLiabilities := z.K + z.Kc
  sector := z.sector
  active := fun j => decide (entryCost j ≤ z.ph * sectorTech j)
  c := fun i => (1 - z.kappa i) * (z.m i + z.w * 1)
  hours := fun _ => 1
  Y := par.A * z.K
  invK := z.s * (par.A * z.K)
  invC := 0
  div := dividendPool par z.K - z.retained

omit [Fintype I] [Fintype κ] [Fintype J] [Nonempty I] in
/-- **Coordinate-by-coordinate translation.** Every one of the
22 canonical coordinates of the translated state, in order. -/
theorem toCanonical_fields (par : Primitives I κ J)
    (entryCost sectorTech : J → ℝ) (z : JointState I κ J) :
    (toCanonical par entryCost sectorTech z).K = z.K ∧
    (toCanonical par entryCost sectorTech z).Kc = z.Kc ∧
    (toCanonical par entryCost sectorTech z).x = z.x ∧
    (toCanonical par entryCost sectorTech z).s = z.s ∧
    (toCanonical par entryCost sectorTech z).kappaS = z.kappa ∧
    (toCanonical par entryCost sectorTech z).m = z.m ∧
    (toCanonical par entryCost sectorTech z).p = z.p ∧
    (toCanonical par entryCost sectorTech z).w = z.w ∧
    (toCanonical par entryCost sectorTech z).ph = z.ph ∧
    (toCanonical par entryCost sectorTech z).retained
      = z.retained ∧
    (toCanonical par entryCost sectorTech z).floor = z.floor ∧
    (toCanonical par entryCost sectorTech z).ballot = z.ballot ∧
    (toCanonical par entryCost sectorTech z).escAssets
      = z.K + z.Kc ∧
    (toCanonical par entryCost sectorTech z).escLiabilities
      = z.K + z.Kc ∧
    (toCanonical par entryCost sectorTech z).sector = z.sector ∧
    (toCanonical par entryCost sectorTech z).active
      = (fun j => decide (entryCost j ≤ z.ph * sectorTech j)) ∧
    (toCanonical par entryCost sectorTech z).c
      = (fun i => (1 - z.kappa i) * (z.m i + z.w * 1)) ∧
    (toCanonical par entryCost sectorTech z).hours
      = (fun _ => 1) ∧
    (toCanonical par entryCost sectorTech z).Y = par.A * z.K ∧
    (toCanonical par entryCost sectorTech z).invK
      = z.s * (par.A * z.K) ∧
    (toCanonical par entryCost sectorTech z).invC = 0 ∧
    (toCanonical par entryCost sectorTech z).div
      = dividendPool par z.K - z.retained :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- **The strong (optimality) saving leg.** The Stage 1770
`s_eq` leg for the translated state, stated at the sketch
share form: the dated share `sOf` must equal the
ownership-weighted saving fractions `∑ i, κ i * x i`. This is
an extra equation, not a consequence of the sketch legs;
see the NEGATIVE below. -/
def StrongSavingLeg (par : Primitives I κ J)
    (z : JointState I κ J) : Prop :=
  sOf par z.K z.x = ∑ i, par.β i * z.x i

/-- Original leg at adopted FOC kappa (Stage 1786). Distinct
from beta-leg StrongSavingLeg; not claimed to hold. -/
def FocSavingLeg (par : Primitives I κ J)
    (z : JointState I κ J) : Prop :=
  sOf par z.K z.x = ∑ i, z.kappa i * z.x i

omit [Nonempty I] in
/-- Under the sketch state legs, the canonical `s_eq` leg for
the translation is exactly `StrongSavingLeg`. -/
theorem original_s_leg_iff_foc (par : Primitives I κ J)
    (entryCost sectorTech : J → ℝ) {z : JointState I κ J}
    (hz : StateLegs par z) :
    ((toCanonical par entryCost sectorTech z).s
      = ∑ i, (toCanonical par entryCost sectorTech z).kappaS i
          * (toCanonical par entryCost sectorTech z).x i)
      ↔ FocSavingLeg par z := by
  unfold FocSavingLeg
  show (z.s = ∑ i, z.kappa i * z.x i) ↔ _
  rw [hz.2.2.2.2.2.1]

omit [Nonempty I] in
/-- **Surviving canonical legs.** For any sketch state
satisfying the state legs, the translation satisfies the
1770 ballot leg, both ESC legs, the active-set entry rule at
the supplied comparison data, and the consumption formula at
the filled hours. The ESC and consumption legs hold by the
translation's construction; the ballot leg is inherited. -/
theorem canonical_surviving_legs (par : Primitives I κ J)
    (entryCost sectorTech : J → ℝ) {z : JointState I κ J}
    (hz : StateLegs par z) :
    (toCanonical par entryCost sectorTech z).ballot
        = (toCanonical par entryCost sectorTech z).x ∧
      (toCanonical par entryCost sectorTech z).escAssets
        = (toCanonical par entryCost sectorTech z).K
          + (toCanonical par entryCost sectorTech z).Kc ∧
      (toCanonical par entryCost sectorTech z).escLiabilities
        = (toCanonical par entryCost sectorTech z).escAssets ∧
      (∀ j, (toCanonical par entryCost sectorTech z).active j
          = true
        ↔ entryCost j
          ≤ (toCanonical par entryCost sectorTech z).ph
            * sectorTech j) ∧
      (∀ i, (toCanonical par entryCost sectorTech z).c i
        = (1 - (toCanonical par entryCost sectorTech z).kappaS i)
          * ((toCanonical par entryCost sectorTech z).m i
            + (toCanonical par entryCost sectorTech z).w
              * (toCanonical par entryCost sectorTech z).hours
                i)) := by
  refine ⟨hz.2.2.2.1, rfl, rfl, fun j => ?_, fun i => rfl⟩
  simp [toCanonical]

omit [Nonempty I] in
/-- **The canonical `m` leg is conditional.** With net
dividends `div = dividendPool - retained`, the 1770 leg
`m i = div * x i + endowment i` holds for the translation
exactly under the div/endowment identification
`endowment i = x i * retained`: the retained part of the
dividend pool must be exactly the endowment income. It is
not automatic (e.g. zero endowment with positive retained
fails it). -/
theorem canonical_m_leg_iff (par : Primitives I κ J)
    (entryCost sectorTech : J → ℝ) (endowment : I → ℝ)
    {z : JointState I κ J} (hz : StateLegs par z) :
    (∀ i, (toCanonical par entryCost sectorTech z).m i
        = (toCanonical par entryCost sectorTech z).div
            * (toCanonical par entryCost sectorTech z).x i
          + endowment i)
      ↔ ∀ i, endowment i = z.x i * z.retained := by
  constructor
  · intro h i
    have hi : z.m i
        = (dividendPool par z.K - z.retained) * z.x i
          + endowment i := h i
    rw [hz.2.2.2.2.2.2.1 i] at hi
    linarith [hi]
  · intro h i
    show z.m i = (dividendPool par z.K - z.retained) * z.x i
      + endowment i
    rw [hz.2.2.2.2.2.2.1 i, h i]
    ring

omit [Nonempty I] in
/-- **The canonical sector-sum leg is conditional.** The
sketch sets `sector = cap`, so the 1770 leg
`∑ j, sector j = K` holds for the translation exactly when
capacity sums to capital, `∑ j, cap j = K`. -/
theorem canonical_sector_sum_iff (par : Primitives I κ J)
    (entryCost sectorTech : J → ℝ) {z : JointState I κ J}
    (hz : StateLegs par z) :
    (∑ j, (toCanonical par entryCost sectorTech z).sector j
        = (toCanonical par entryCost sectorTech z).K)
      ↔ (∑ j, par.cap j) = z.K := by
  show (∑ j, z.sector j = z.K) ↔ (∑ j, par.cap j) = z.K
  rw [hz.2.2.2.2.2.2.2.2.2.2.2.2.2.2]

/-- Concrete witness primitives (as in `witness_concrete`). -/
noncomputable def witnessPar : Primitives (Fin 1) (Fin 1) (Fin 1) where
  β := fun _ => 1 / 2
  A := 2
  α := 1 / 2
  γ := 1 / 2
  δ := 1 / 2
  lam := 1
  Lbar := 1
  K0 := 1
  x0 := fun _ => 1
  q := fun _ => 1
  a := fun _ => 1
  cap := fun _ => 1 / 4
  retainedRate := 1 / 4
  floorRate := 1 / 8

/-- **NEGATIVE: sector sum fails in general.** At the witness
primitives and unit capital, translated sector allocations
sum to capacity `1 / 4`, not to capital `1`. -/
theorem canonical_sector_sum_NEGATIVE :
    ¬ (∑ j, (toCanonical witnessPar (fun _ => 0) (fun _ => 1)
          (stateOf witnessPar (1, fun _ => 1))).sector j
        = (toCanonical witnessPar (fun _ => 0) (fun _ => 1)
          (stateOf witnessPar (1, fun _ => 1))).K) := by
  norm_num [toCanonical, stateOf, witnessPar]

/-- **NEGATIVE: the strong saving leg fails in general.** At
the witness primitives, unit capital and sole ownership,
`sOf = 1 / 8` while beta-leg sum `= 1 / 2`, FOC sum `= 1 / 3`. -/
theorem strong_saving_leg_NEGATIVE :
    ¬ StrongSavingLeg witnessPar
      (stateOf witnessPar (1, fun _ => 1)) := by
  norm_num [StrongSavingLeg, stateOf, sOf, aggPatience,
    witnessPar]

/-- **NEGATIVE: sketch equilibrium is not canonical strong
equilibrium.** The witness primitives admit a sketch
equilibrium path (existence above), yet at date `0` its
translation violates the original saving leg
(`s = 1 / 8`, `∑ kappaS * x = 1 / 2`). That original leg is
interior-impossible (Stage 1782) and is no longer the
canonical `s_eq` leg; the corrected successor leg holds on
this path at every date (`dated_path_corrected_leg`). -/
theorem sketch_equilibrium_not_canonical_strong_NEGATIVE :
    ∃ z : ℕ → JointState (Fin 1) (Fin 1) (Fin 1),
      JointEquilibrium witnessPar z ∧
      ¬ StrongSavingLeg witnessPar (z 0) ∧
      ¬ ((toCanonical witnessPar (fun _ => 0) (fun _ => 1)
            (z 0)).s
        = ∑ i, (toCanonical witnessPar (fun _ => 0)
              (fun _ => 1) (z 0)).kappaS i
            * (toCanonical witnessPar (fun _ => 0)
              (fun _ => 1) (z 0)).x i) := by
  obtain ⟨z, hz, -, -, -, -, -⟩ := dated_joint_existence_PARTIAL
    witnessPar (fun _ => by norm_num [witnessPar])
    (by norm_num [witnessPar]) (by norm_num [witnessPar])
    (by norm_num [witnessPar]) (by norm_num [witnessPar])
    (fun _ => by norm_num [witnessPar]) (by simp [witnessPar])
  have hlegs := hz.1 0
  have hs : (z 0).s = 1 / 8 := by
    rw [hlegs.2.2.2.2.2.1, hz.2.2.2.1, hz.2.2.2.2]
    norm_num [sOf, aggPatience, witnessPar]
  have hsum : (∑ i, witnessPar.β i * (z 0).x i) = 1 / 2 := by
    rw [hz.2.2.2.2]
    norm_num [witnessPar]
  have hsumF : (∑ i, (z 0).kappa i * (z 0).x i) = 1 / 3 := by
    rw [hlegs.2.2.2.2.1, hz.2.2.2.2]
    norm_num [focKappa, witnessPar]
  refine ⟨z, hz, ?_, ?_⟩
  · intro hstrong
    unfold StrongSavingLeg at hstrong
    rw [← hlegs.2.2.2.2.2.1, hs, hsum] at hstrong
    norm_num at hstrong
  · intro hcanon
    have hcanon' : (z 0).s
        = ∑ i, (z 0).kappa i * (z 0).x i := hcanon
    rw [hs, hsumF] at hcanon'
    norm_num at hcanon'


/-- **Corrected successor leg (adopted statement change).**
Surviving capital plus saving out of output equals aggregate
patience times surviving capital plus the dividend pool.
This replaces the original `StrongSavingLeg` equation as the
canonical saving leg; the original is retained above only as
a NEGATIVE boundary. -/
def CorrectedSuccessorLeg (par : Primitives I κ J)
    (z : JointState I κ J) : Prop :=
  (1 - par.δ) * z.K + z.s * (par.A * z.K)
    = aggPatience par z.x
      * ((1 - par.δ) * z.K + dividendPool par z.K)

omit [Nonempty I] in
/-- The corrected leg is derived at every leg-satisfying
state, from the Stage 1117 share form. No supplied field. -/
theorem corrected_leg_of_state_legs (par : Primitives I κ J)
    (hA : 0 < par.A) {z : JointState I κ J}
    (hz : StateLegs par z) :
    CorrectedSuccessorLeg par z := by
  unfold CorrectedSuccessorLeg dividendPool
  rw [hz.2.2.2.2.2.1, sOf_mul_output par hA hz.1]
  ring

/-- **Headline update (PARTIAL).** The dated path exists from
primitives only and satisfies the corrected successor leg at
every date, derived. The original leg fails in the interior
(Stage 1782); other canonical legs remain as audited above. -/
theorem dated_path_corrected_leg_PARTIAL
    (par : Primitives I κ J)
    (hβ : ∀ i, 0 < par.β i) (hA : 0 < par.A) (hα : 0 < par.α)
    (hδ : par.δ ≤ 1) (hK0 : 0 < par.K0)
    (hx0 : ∀ i, 0 < par.x0 i) (hx0sum : (∑ i, par.x0 i) = 1) :
    ∃ z : ℕ → JointState I κ J, JointEquilibrium par z ∧
      ∀ t, CorrectedSuccessorLeg par (z t) := by
  obtain ⟨z, hz, -, -, -, -, -⟩ :=
    dated_joint_existence_PARTIAL par hβ hA hα hδ hK0 hx0 hx0sum
  exact ⟨z, hz, fun t =>
    corrected_leg_of_state_legs par hA (hz.1 t)⟩

/-- **Witness.** Corrected leg at every date, headline applied
at witness primitives. -/
theorem corrected_leg_witness :
    ∃ z : ℕ → JointState (Fin 1) (Fin 1) (Fin 1),
      JointEquilibrium witnessPar z ∧
      ∀ t, CorrectedSuccessorLeg witnessPar (z t) :=
  dated_path_corrected_leg_PARTIAL witnessPar
    (fun _ => by norm_num [witnessPar])
    (by norm_num [witnessPar]) (by norm_num [witnessPar])
    (by norm_num [witnessPar]) (by norm_num [witnessPar])
    (fun _ => by norm_num [witnessPar]) (by simp [witnessPar])

omit [Nonempty I] in
/-- **Canonical corrected leg for the translation.** With
canonical patience `par.β` and depreciation `par.δ`, the
translated state satisfies the Stage 1770 corrected `s_eq`
equation exactly, since translated `div + retained` is the
dividend pool. -/
theorem canonical_corrected_s_leg (par : Primitives I κ J)
    (entryCost sectorTech : J → ℝ) (hA : 0 < par.A)
    {z : JointState I κ J} (hz : StateLegs par z) :
    (1 - par.δ) * (toCanonical par entryCost sectorTech z).K
        + (toCanonical par entryCost sectorTech z).s
          * (toCanonical par entryCost sectorTech z).Y
      = (∑ i, par.β i
          * (toCanonical par entryCost sectorTech z).x i)
        * ((1 - par.δ)
            * (toCanonical par entryCost sectorTech z).K
          + (toCanonical par entryCost sectorTech z).div
          + (toCanonical par entryCost sectorTech z).retained) := by
  have h := corrected_leg_of_state_legs par hA hz
  unfold CorrectedSuccessorLeg aggPatience dividendPool at h
  show (1 - par.δ) * z.K + z.s * (par.A * z.K)
      = (∑ i, par.β i * z.x i)
        * ((1 - par.δ) * z.K
          + (dividendPool par z.K - z.retained) + z.retained)
  rw [show (∑ i, par.β i * z.x i)
        = ∑ i, z.x i * par.β i from
      Finset.sum_congr rfl fun i _ => mul_comm _ _]
  unfold dividendPool
  linarith [h]

end DatedJointExistence

#print axioms DatedJointExistence.dated_joint_existence_PARTIAL
#print axioms DatedJointExistence.equilibrium_path_unique
#print axioms DatedJointExistence.constant_share_NEGATIVE
#print axioms DatedJointExistence.witness_concrete
#print axioms DatedJointExistence.toCanonical_fields
#print axioms DatedJointExistence.original_s_leg_iff_foc
#print axioms DatedJointExistence.canonical_surviving_legs
#print axioms DatedJointExistence.canonical_m_leg_iff
#print axioms DatedJointExistence.canonical_sector_sum_iff
#print axioms DatedJointExistence.canonical_sector_sum_NEGATIVE
#print axioms DatedJointExistence.strong_saving_leg_NEGATIVE
#print axioms
  DatedJointExistence.sketch_equilibrium_not_canonical_strong_NEGATIVE
#print axioms DatedJointExistence.corrected_leg_of_state_legs
#print axioms DatedJointExistence.dated_path_corrected_leg_PARTIAL
#print axioms DatedJointExistence.corrected_leg_witness
#print axioms DatedJointExistence.canonical_corrected_s_leg
