/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Shehzad Ahmed
-/
import CanonicalJointTuple
import ConstrainedShares
import EndogenousFactorPriceClearing
import TransversalityNoBubble
import DatedJointExistence

/-!
# Binding price and ownership price in the tuple (Stage 1773)

Integrated in v2.34. This stage attacks
residual 3 (binding price in
tuple plus ownership-price level, class A with a class C
sub-boundary), with residual 2's `κ` wording folded in as the
roadmap directs. Stages 1770 and 1771 are imported, and
`canonical_tuple_price_kappa_ballot` states the ownership
price, saving fraction, ballot and floor conclusions at the
Stage 1770 canonical tuple itself, applying Stage 1770
`equilibrium_derived_coordinates` and `kappa_ratio_derived`.
This file also carries its own 14-field sketch tuple in its
own namespace: `Primitives` supplied only (including the `κ`
normalisation level, a named primitive), every outcome (`s`,
`kappa`, `m`, `p`, `w`, `ph`, shares, ballot, retained, floor,
per-agent `esc`, sector) a sketch coordinate constrained by
`JointEquilibrium`, never a primitive field. In particular `ph`
is not a parameter field anywhere in this file. It also adds
`toCanonical` into Stage 1770's exact 22-field `JointState`,
plus the dated-path binding price theorem. The translation is
field-shape exact, not an identification of predicates: this
file's `Primitives` and `JointEquilibrium` are not Stage
1770's, and no claim is made that a translated state satisfies
Stage 1770's `DateEquilibrium`.

**Results.** `binding_price_in_tuple_PARTIAL`: at any sketch
state with positive capital, the price/wage/compute/sector
coordinates can be taken to be the Stage 1320 endogenous clearing
tuple at that capital. price floored at unit cost, slack-or-
binding regime disjunction with rent sign. composing
`endogenous_clearing_exists`, `clearing_price_floor` and
`clearing_regimes`, with all other coordinates unchanged.
`price_unique_in_tuple`: two states at the same capital satisfying
the price leg have identical price coordinates and compute
quantities, composing `clearing_price_unique`; the binding price
in the tuple is therefore determined, not chosen.
`ph_clearing_yield`: the ownership price coordinate clears the
claim market, `ph * newClaims = lam * (s * output)`, aggregate
non-labour income equals the dividend pool, and dividend yield is
the pool over `ph`. `kappa_mod_scale_normalised`: the `kappa`
coordinate is patience ratios times the normalisation level, and
rescaling `kappa` leaves the ownership successor unchanged.
`binding_price_along_path_PARTIAL`: **if** a dated
`JointEquilibrium` path is assumed, then at every date `t` the
price leg holds at `z t` and the price/wage/`Kc`/sector
coordinates are the Stage 1320 clearing tuple at `(z t).K`,
floored at unit cost, in the slack or binding regime. the
binding price at all dates is derived from the assumed path's
legs, with no new supplied field. `ownership_price_along_path`
is the same dated reading for `ph`. What this does **not** do is
prove that such a path exists from primitives: existence of a
path carrying the binding price at every date remains a survivor
(see Status), because the state-level headline replaces price
coordinates at one state and is not shown to preserve the
successor legs or assemble into a path.
`toCanonical_fields` / `toCanonical_coordinate_legs`: the exact
22-field translation and its coordinate legs, including
`escAssets = K + Kc = escLiabilities` and `ballot = x`.
`toCanonical_s_eq_iff`: the translated state satisfies Stage
1770's corrected successor `s_eq` leg if and only if the named
`CorrectedSEqCondition` holds; this sketch's legs alone do
not imply it, because its translation carries the dividend
pool as `div` plus separate positive `retained` (NEGATIVE).

**Built on.** Stage 1770's landed canonical field list (22
fields, `s_eq`, `escAssets = K + Kc = escLiabilities`,
`ballot = x`) as the translation target and as the tuple at
which `canonical_tuple_price_kappa_ballot` is stated.
Importing it does not identify it with this file's sketch
predicate. Stage 1320 `EndogenousFactorPriceClearing`:
`endogenous_clearing_exists`, `clearing_price_floor`,
`clearing_regimes`, `clearing_price_unique`, `witness_clearing`,
`witness_unit_cost` (signatures as composed in Stages
1687/1688/1693); Stage 1272
`TransversalityNoBubble.bubble_without_tvc` (NEGATIVE, as in
Stages 1684/1694); Stage 909 `ConstrainedShares.saveStep` with
the Stage 1677 scale-invariance argument; Stages 1678/1679
normalisation discipline for the `kappa` leg.

**Supplied vs derived.**

| Object | Status in this stage |
| --- | --- |
| `Primitives`: patience, technology `A α γ`, depreciation, rule parameters, endowments, compute technology `q a`, capacity `cap`, `kappaNorm` level | Supplied primitives only |
| Binding/slack clearing price `p`, wage `w`, compute `Kc`, sector allocation at a state | Derived, composing Stage 1320; uniqueness derived |
| Binding price at every date of an assumed `JointEquilibrium` path | Derived from the path's dated legs; no new supplied field |
| Existence of a `JointEquilibrium` path (hence of a path with binding price at all dates) from primitives | **Not proved; survivor.** The path theorem assumes the path |
| `ph`, claim-market clearing, dividend yield, aggregate `m` | Derived from the legs, at a state and along an assumed path |
| `kappa` ratios; `kappa` level given `kappaNorm` | Derived; level itself is the named normalisation primitive |
| `kappa` level from successor shares alone; `ph` from dividends alone | Not derived; NEGATIVE boundaries below |
| `CanonicalJointTuple.JointState` 22 fields: 13 sketch coordinates carried across (`kappa` renamed `kappaS`; per-agent `esc` not carried); the 9 canonical-only fields defined. `escAssets`/`escLiabilities` as `K + Kc`, `active`, `c`, `hours`, `Y`, `invK`, `invC`, `div` by named translation definitions | Field-shape translation only; the defined fields are definitions, not derived optimality, and Stage 1770's `DateEquilibrium` is not claimed for the translation |
| Stage 1770 `s_eq` for the translation | Holds iff the named `CorrectedSEqCondition` condition holds; not implied by the sketch legs (NEGATIVE) |
| Identification with Stage 1770/1771 primitives and predicates | OPEN; the translation is field-shape only and does not identify the predicates |
| Price, kappa ratio, ballot and floor conclusions at the Stage 1770 tuple | Derived there, composing Stage 1770 in `canonical_tuple_price_kappa_ballot` |
| Identification of this file's tuple with the Stage 1770 or 1771 tuple | OPEN: this tuple adds `kappaNorm` to the Stage 1771 primitives and replaces its slack price, wage, compute and sector legs with the binding `PriceLeg`, and it lacks the Stage 1770 consumption, hours, output, investment, dividend, active-set and ESC asset and liability coordinates; the `toCanonical` translation above is field-shape only and does not identify the predicates |
| Existence of a price path along a full equilibrium path from primitives | Not claimed; the dated theorem derives the price leg along an assumed path |

**NEGATIVE.** `kappa_level_not_identified_NEGATIVE`: patience
profiles `(1, 2)` and `(2, 4)` give the identical saving step, so
successor shares never pin the `kappa` level (residual 2, class
C). `dividends_not_pin_ph_NEGATIVE`: a positive zero-dividend
bubble price satisfies the pricing recursion and violates
transversality (Stage 1272), so dividends alone do not pin `ph`;
claim clearing plus the fundamental leg in this tuple does.
`canonical_s_eq_not_implied_NEGATIVE`: a concrete state
satisfying every sketch leg has corrected-leg sides `1/4`
and `1/3`, so the translation does not automatically satisfy
Stage 1770's corrected `s_eq`; the named
`CorrectedSEqCondition` is load-bearing for this stage.
`canonical_projection_lossy_NEGATIVE`: the 22-to-14 projection
forgets coordinates (e.g. `div`), so the translation is not an
equivalence of state spaces.

**Non-vacuity.** `witness_concrete`: Stage 1320 binding clearing
at price `2` strictly above unit cost `1`, rent `1/4`. the pin
is not the general price, inside this stage's price leg.

**Status: PARTIAL.** Proved here: the binding price is in the
tuple at a state and unique there; **given** a dated
`JointEquilibrium` path, the binding price (and the `ph` legs)
hold at every date of that path, derived from its legs with no
new supplied field; the exact 22-field `CanonicalJointTuple.JointState`
translation with its coordinate legs, including the ESC balance
and ballot legs; and Stage 1770's `s_eq` for the translation
exactly under the named `CorrectedSEqCondition` condition, with
a NEGATIVE showing the condition cannot be dropped.
`ph`/`kappa` have exactly the derived-or-normalised status the
audit requires.
The price, kappa ratio, ballot and floor conclusions that hold
at the Stage 1770 tuple are stated there directly in
`canonical_tuple_price_kappa_ballot`. What remains open is
carrying the binding price leg along a whole dated equilibrium
path from primitives (existence is Stage 1771 with the slack
leg; replacing that leg pathwise is integration work),
deriving the fundamental `ph` leg from a pricing recursion
with transversality on this tuple rather than stating it at
total claims normalised to one, and identifying this
specification with Stage 1770's module, for the field mismatch
in the table above.

Survivors, stated plainly. (1) **Existence of a path with the
binding price at all dates is not proved.** The dated theorem
assumes a `JointEquilibrium` path; constructing one from
primitives (Stage 1771's existence work, with the slack leg
replaced pathwise by this clearing leg) is integration work,
and the state-level headline's coordinate replacement is not
shown to preserve successor legs or assemble into a path.
(2) Identification with Stage 1770 is field-shape only: this
file's primitives and equilibrium predicate differ from Stage
1770's, the nine canonical-only fields (`escAssets`,
`escLiabilities`, `active`, `c`, `hours`, `Y`, `invK`, `invC`,
`div`) are translation definitions, and Stage 1770
`DateEquilibrium` legs such as
production, price normalisation, issuance clearing, sector sum
and the active-set iff are not claimed for the translation.
The sketch per-agent `esc` coordinate (a retained-earnings
share, summing to `retained`) is not the canonical aggregate
`escAssets`; the translation defines the latter as `K + Kc`
following Stage 1770. (3) Deriving `CorrectedSEqCondition`
from household optimality, rather than naming it as a
condition, remains open. (4) The fundamental `ph` leg is stated
at total claims normalised to one rather than derived from a
pricing recursion with transversality on this tuple.

**Not claimed.** Existence of an equilibrium path from
primitives, with or without the binding price; binding price at
every date of any Stage 1771 path not already satisfying this
file's dated legs; Stage 1770 `DateEquilibrium` for translated
states; bubble-free valuation on this tuple; `kappa` level or
`ph` level beyond the stated normalisation/fundamental legs.

**Kill criterion.** If `ph` or the clearing price has to enter as
a parameter field of the tuple rather than a clearing output, if
the normalisation level is presented as derived from shares, or
if the dated price theorem is presented as path existence
rather than derivation along an assumed path, this stage is not
closed and stays PARTIAL.
-/

namespace BindingPriceOwnershipPrice

variable {I κ J : Type*} [Fintype I] [Fintype κ] [Fintype J]
  [DecidableEq J] [Nonempty I] [Nonempty κ]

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
  kappaNorm : ℝ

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

/-- Binding-price leg: the price coordinate is the Stage 1320
clearing price at this state's capital, with wage, compute
quantity and sector allocation read off the same clearing tuple.
The unit-cost pin is only its slack cell. -/
def PriceLeg (par : Primitives I κ J) (z : JointState I κ J) :
    Prop :=
  ∃ P w r C cons invG Mh : ℝ, ∃ alloc : J → ℝ,
    (∀ k, z.p k = P) ∧
    EndogenousFactorPriceClearing.FactorPriceClearing par.A par.α
      par.γ z.K par.Lbar par.q par.a par.cap w r P C cons invG
      Mh alloc ∧
    z.w = w ∧ z.Kc = C ∧ z.sector = alloc

/-- State legs at one date: every outcome coordinate is pinned by
primitives and the current `(K, x)`. The `kappa` leg states
residual 2 exactly: fractions are proportional to patience
(ratios derived) with level fixed only by the normalisation
primitive `kappaNorm`. -/
def StateLegs (par : Primitives I κ J) (z : JointState I κ J) :
    Prop :=
  0 < z.K ∧
  (∀ i, 0 < z.x i) ∧
  (∑ i, z.x i) = 1 ∧
  z.ballot = z.x ∧
  (∃ c : ℝ, 0 < c ∧ ∀ i, z.kappa i = c * par.β i) ∧
  (∑ i, z.kappa i) = par.kappaNorm ∧
  z.s = sOf par z.K z.x ∧
  (∀ i, z.m i = z.x i * dividendPool par z.K) ∧
  PriceLeg par z ∧
  z.ph = dividendPool par z.K ∧
  z.retained = par.retainedRate * dividendPool par z.K ∧
  z.floor = par.floorRate * (par.A * z.K) ∧
  (∀ i, z.esc i = z.x i * z.retained)

/-- Canonical dated joint equilibrium: state legs at every date,
capital accumulation at the dated derived share, ownership
successor by explicit stock-flow issuance amounts, and the
primitive endowment as initial state. -/
def JointEquilibrium (par : Primitives I κ J)
    (z : ℕ → JointState I κ J) : Prop :=
  (∀ t, StateLegs par (z t)) ∧
  (∀ t, (z (t + 1)).K
    = (1 - par.δ) * (z t).K + (z t).s * (par.A * (z t).K)) ∧
  (∀ t, (z (t + 1)).x
    = CanonicalJointTuple.postIssuanceShares (z t).ph 1
        (fun i => (z t).kappa i * (z t).m i) (z t).x) ∧
  (z 0).K = par.K0 ∧
  (z 0).x = par.x0



/-- Exact 22-field translation of a sketch state. Thirteen
sketch coordinates are carried across unchanged (`kappa` renamed
`kappaS`); `escAssets` and `escLiabilities` are defined as the
aggregate book balance `K + Kc` following Stage 1770 (the sketch
per-agent `esc`, a retained-earnings share, is a different
object, is not carried across and is not summed here); the
remaining seven canonical-only fields are filled by named
translation definitions, not derived
optimality: `active` by positive sector allocation, `hours`
normalised to one with `c` in Stage 1770's budget form at those
hours, `Y` as this file's output `A * K`, `invK` as the
accumulation increment `s * (A * K)`, `invC` as zero (the sketch
has no compute successor leg), and `div` as the dividend pool.
No Stage 1770 `DateEquilibrium` claim is made for the result.
Note: this translation differs from Stage 1771's in `active`
(positive sector here, entry rule there) and `div` (pool here,
pool minus retained there). The two translations are not
identified. OPEN: one common translation. -/
noncomputable def toCanonical (par : Primitives I κ J)
    (z : JointState I κ J) :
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
  active := fun j => decide (0 < z.sector j)
  c := fun i => (1 - z.kappa i) * (z.m i + z.w * 1)
  hours := fun _ => 1
  Y := par.A * z.K
  invK := z.s * (par.A * z.K)
  invC := 0
  div := dividendPool par z.K

/-- Projection of a canonical state back to the sketch tuple.
The per-agent `esc` coordinate is recovered in its sketch-leg
form `x i * retained`; the canonical-only coordinates
(`escAssets`, `escLiabilities`, `active`, `c`, `hours`, `Y`,
`invK`, `invC`, `div`) are forgotten. -/
def ofCanonical (c : CanonicalJointTuple.JointState I κ J) : JointState I κ J where
  K := c.K
  Kc := c.Kc
  x := c.x
  s := c.s
  kappa := c.kappaS
  m := c.m
  p := c.p
  w := c.w
  ph := c.ph
  retained := c.retained
  floor := c.floor
  ballot := c.ballot
  esc := fun i => c.x i * c.retained
  sector := c.sector

/-- **The corrected `s_eq` condition.** Stage 1770's `s_eq`
is now the corrected successor leg (statement change, Stages
1782-1784): surviving capital plus saving out of output
equals aggregate patience times surviving capital plus
`div + retained`. This file's translation sets
`div = dividendPool` with `retained` separate, so the leg
holds exactly under this named condition, which fails when
the retained rate is positive (NEGATIVE below). The original
leg `s = ∑ kappaS * x` is interior-impossible (Stage 1782). -/
def CorrectedSEqCondition (par : Primitives I κ J)
    (z : JointState I κ J) : Prop :=
  (1 - par.δ) * z.K + sOf par z.K z.x * (par.A * z.K)
    = aggPatience par z.x
      * ((1 - par.δ) * z.K + dividendPool par z.K + z.retained)

omit [Fintype I] [Fintype κ] [Fintype J] [DecidableEq J]
  [Nonempty I] [Nonempty κ] in
/-- **Exact 22-field translation.** Every canonical field of the
translation, in Stage 1770's order, as a function of the sketch
state and primitives. -/
theorem toCanonical_fields (par : Primitives I κ J)
    (z : JointState I κ J) :
    (toCanonical par z).K = z.K ∧
    (toCanonical par z).Kc = z.Kc ∧
    (toCanonical par z).x = z.x ∧
    (toCanonical par z).s = z.s ∧
    (toCanonical par z).kappaS = z.kappa ∧
    (toCanonical par z).m = z.m ∧
    (toCanonical par z).p = z.p ∧
    (toCanonical par z).w = z.w ∧
    (toCanonical par z).ph = z.ph ∧
    (toCanonical par z).retained = z.retained ∧
    (toCanonical par z).floor = z.floor ∧
    (toCanonical par z).ballot = z.ballot ∧
    (toCanonical par z).escAssets = z.K + z.Kc ∧
    (toCanonical par z).escLiabilities = z.K + z.Kc ∧
    (toCanonical par z).sector = z.sector ∧
    (toCanonical par z).active
      = (fun j => decide (0 < z.sector j)) ∧
    (toCanonical par z).c
      = (fun i => (1 - z.kappa i) * (z.m i + z.w * 1)) ∧
    (toCanonical par z).hours = (fun _ => (1 : ℝ)) ∧
    (toCanonical par z).Y = par.A * z.K ∧
    (toCanonical par z).invK = z.s * (par.A * z.K) ∧
    (toCanonical par z).invC = 0 ∧
    (toCanonical par z).div = dividendPool par z.K :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

omit [DecidableEq J] [Nonempty I] [Nonempty κ] in
/-- **Coordinate legs of the translation.** At a sketch state
satisfying the legs, the canonical coordinates satisfy the
ballot leg `ballot = x`, the ESC balance legs
`escAssets = K + Kc = escLiabilities`, the `s`/`m`/`ph`/
retained/floor legs in canonical names, `div = ph`, the budget
form for `c` at the translated hours, and the active-set reading
by positive sector allocation; the price leg is the sketch
state's own, at the same price/wage/`Kc`/sector coordinates.
Stage 1770's remaining `DateEquilibrium` legs are not claimed. -/
theorem toCanonical_coordinate_legs (par : Primitives I κ J)
    {z : JointState I κ J} (hz : StateLegs par z) :
    (toCanonical par z).ballot = (toCanonical par z).x ∧
    (toCanonical par z).escAssets
      = (toCanonical par z).K + (toCanonical par z).Kc ∧
    (toCanonical par z).escLiabilities
      = (toCanonical par z).escAssets ∧
    (toCanonical par z).escLiabilities
      = (toCanonical par z).K + (toCanonical par z).Kc ∧
    (toCanonical par z).kappaS = z.kappa ∧
    (toCanonical par z).s = sOf par z.K z.x ∧
    (∀ i, (toCanonical par z).m i
      = (toCanonical par z).x i * dividendPool par z.K) ∧
    PriceLeg par z ∧
    (toCanonical par z).ph = dividendPool par z.K ∧
    (toCanonical par z).div = (toCanonical par z).ph ∧
    (toCanonical par z).retained
      = par.retainedRate * dividendPool par z.K ∧
    (toCanonical par z).floor = par.floorRate * (par.A * z.K) ∧
    (toCanonical par z).Y = par.A * z.K ∧
    (toCanonical par z).invK
      = (toCanonical par z).s * (par.A * z.K) ∧
    (∀ i, (toCanonical par z).c i
      = (1 - (toCanonical par z).kappaS i)
        * ((toCanonical par z).m i
          + (toCanonical par z).w * (toCanonical par z).hours i)) ∧
    (∀ j, (toCanonical par z).active j = true
      ↔ 0 < (toCanonical par z).sector j) := by
  obtain ⟨-, -, -, hballot, -, -, hs, hm, hprice, hph, hret,
    hfloor, -⟩ := hz
  exact ⟨hballot, rfl, rfl, rfl, rfl, hs, hm, hprice, hph,
    by show dividendPool par z.K = z.ph; rw [hph], hret, hfloor,
    rfl, rfl, fun _ => rfl,
    fun j => by
      show decide (0 < z.sector j) = true ↔ 0 < z.sector j
      simp⟩

omit [DecidableEq J] [Nonempty I] [Nonempty κ] in
/-- **Canonical corrected `s_eq` exactly under the named
condition.** At a sketch state satisfying the legs, the
translation satisfies Stage 1770's corrected successor leg
if and only if `CorrectedSEqCondition` holds. -/
theorem toCanonical_s_eq_iff (par : Primitives I κ J)
    {z : JointState I κ J} (hz : StateLegs par z) :
    (1 - par.δ) * (toCanonical par z).K
        + (toCanonical par z).s * (toCanonical par z).Y
      = (∑ i, par.β i * (toCanonical par z).x i)
        * ((1 - par.δ) * (toCanonical par z).K
          + (toCanonical par z).div
          + (toCanonical par z).retained)
      ↔ CorrectedSEqCondition par z := by
  obtain ⟨-, -, -, -, -, -, hs, -, -, -, -, -, -⟩ := hz
  show (1 - par.δ) * z.K + z.s * (par.A * z.K)
      = (∑ i, par.β i * z.x i)
        * ((1 - par.δ) * z.K + dividendPool par z.K + z.retained)
    ↔ CorrectedSEqCondition par z
  unfold CorrectedSEqCondition aggPatience
  rw [hs, show (∑ i, par.β i * z.x i) = ∑ i, z.x i * par.β i from
    Finset.sum_congr rfl fun i _ => mul_comm _ _]

omit [DecidableEq J] [Nonempty I] [Nonempty κ] in
/-- **Round trip on the sketch tuple.** Projecting the
translation of a leg-satisfying sketch state back recovers the
state exactly, using the sketch `esc` leg
`esc i = x i * retained`. The converse round trip fails in
general (NEGATIVE below): canonical-only coordinates are
forgotten by the projection. -/
theorem ofCanonical_toCanonical (par : Primitives I κ J)
    {z : JointState I κ J} (hz : StateLegs par z) :
    ofCanonical (toCanonical par z) = z := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, hesc⟩ := hz
  obtain ⟨K, Kc, x, s, kappa, m, p, w, ph, retained, floor,
    ballot, esc, sector⟩ := z
  show (⟨K, Kc, x, s, kappa, m, p, w, ph, retained, floor,
      ballot, fun i => x i * retained, sector⟩ :
      JointState I κ J)
    = ⟨K, Kc, x, s, kappa, m, p, w, ph, retained, floor, ballot,
        esc, sector⟩
  have hesc' : (fun i => x i * retained) = esc :=
    funext fun i => (hesc i).symm
  rw [hesc']

omit [Fintype I] [Fintype κ] [Fintype J] [DecidableEq J]
  [Nonempty I] [Nonempty κ] in
/-- **NEGATIVE: the translation is not an equivalence.** Two
canonical states differing only in `div` project to the same
sketch state, so canonical-only coordinates cannot be recovered
from the sketch tuple; the 22-field translation is exact as a
field map, not an isomorphism of state spaces. -/
theorem canonical_projection_lossy_NEGATIVE
    (par : Primitives I κ J) (z : JointState I κ J) :
    ofCanonical
        { toCanonical par z with
          div := (toCanonical par z).div + 1 }
      = ofCanonical (toCanonical par z) ∧
    { toCanonical par z with
        div := (toCanonical par z).div + 1 }
      ≠ toCanonical par z :=
  ⟨rfl, fun h => by
    have hdiv := congrArg CanonicalJointTuple.JointState.div h
    simp at hdiv⟩

/-- New ownership claims issued at the state: issuance-financed
saving over the claim price. A derived quantity, not a coordinate
anyone supplies. -/
noncomputable def newClaims (par : Primitives I κ J)
    (z : JointState I κ J) : ℝ :=
  par.lam * (z.s * (par.A * z.K)) / z.ph

/-- Dividend yield at the ownership price coordinate. -/
noncomputable def dividendYield (par : Primitives I κ J)
    (z : JointState I κ J) : ℝ :=
  dividendPool par z.K / z.ph

omit [Fintype I] [Nonempty I] in
open EndogenousFactorPriceClearing in
/-- **Headline (PARTIAL).** The binding clearing price is in the
tuple: at positive capital the price, wage, compute and sector
coordinates are the Stage 1320 clearing tuple at that capital,
floored at unit cost, in the slack or binding regime, all other
coordinates unchanged. -/
theorem binding_price_in_tuple_PARTIAL (par : Primitives I κ J)
    (hA : 0 < par.A) (hγ : 0 < par.γ) (hγ1 : par.γ < 1)
    (hLbar : 0 < par.Lbar)
    (huc : 0 < JointComputeFactorChoice.unitCost par.q par.a)
    (hcap : ∀ j, 0 ≤ par.cap j) (hcapPos : 0 < ∑ j, par.cap j)
    (z : JointState I κ J) (hK : 0 < z.K) :
    ∃ z' : JointState I κ J,
      z'.K = z.K ∧ z'.x = z.x ∧ z'.s = z.s ∧ z'.kappa = z.kappa
      ∧ z'.m = z.m ∧ z'.ballot = z.ballot ∧ z'.ph = z.ph
      ∧ z'.retained = z.retained ∧ z'.floor = z.floor
      ∧ z'.esc = z.esc ∧ PriceLeg par z'
      ∧ JointComputeFactorChoice.unitCost par.q par.a
          ≤ z'.p (Classical.arbitrary κ)
      ∧ ((z'.p (Classical.arbitrary κ)
            = JointComputeFactorChoice.unitCost par.q par.a
          ∧ (z'.p (Classical.arbitrary κ)
              - JointComputeFactorChoice.unitCost par.q par.a)
              * z'.Kc = 0
          ∧ z'.Kc ≤ ∑ j, par.cap j)
        ∨ (JointComputeFactorChoice.unitCost par.q par.a
            < z'.p (Classical.arbitrary κ)
          ∧ (∀ j, z'.sector j = par.cap j)
          ∧ z'.Kc = ∑ j, par.cap j
          ∧ 0 < (z'.p (Classical.arbitrary κ)
              - JointComputeFactorChoice.unitCost par.q par.a)
              * z'.Kc)) := by
  obtain ⟨w, r, P, C, cons, invG, Mh, alloc, hclear, -, -⟩ :=
    endogenous_clearing_exists par.A par.α par.γ z.K par.Lbar
      par.q par.a par.cap hA hK hLbar hγ hγ1 huc hcap hcapPos
  refine ⟨{ z with p := fun _ => P, w := w, Kc := C, sector := alloc },
    rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    rfl, rfl, ⟨P, w, r, C, cons, invG, Mh, alloc, fun k => rfl,
      hclear, rfl, rfl, rfl⟩,
    clearing_price_floor par.A par.α par.γ z.K par.Lbar par.q
      par.a par.cap w r P C cons invG Mh alloc hA hK hLbar hγ
      hclear, ?_⟩
  rcases clearing_regimes par.A par.α par.γ z.K par.Lbar par.q
      par.a par.cap w r P C cons invG Mh alloc hA hK hLbar hγ
      hclear with ⟨hP, hrent, hCle⟩ | ⟨hP, halloc, hCeq, hrent⟩
  · exact Or.inl ⟨hP, hrent, hCle⟩
  · exact Or.inr ⟨hP, halloc, hCeq, hrent⟩

omit [Fintype I] [Nonempty I] [Nonempty κ] in
open EndogenousFactorPriceClearing in
/-- **Price uniqueness in the tuple.** Two states at the same
capital satisfying the price leg have the same price coordinate
and compute quantity (Stage 1320 composed): the binding price is
determined by primitives and capital, not chosen. -/
theorem price_unique_in_tuple (par : Primitives I κ J)
    (hA : 0 < par.A) (hγ : 0 < par.γ) (hγ1 : par.γ < 1)
    (hLbar : 0 < par.Lbar)
    (huc : 0 < JointComputeFactorChoice.unitCost par.q par.a)
    {z z' : JointState I κ J} (hK : 0 < z.K) (hKeq : z'.K = z.K)
    (hz : PriceLeg par z) (hz' : PriceLeg par z') :
    z.p = z'.p ∧ z.Kc = z'.Kc := by
  obtain ⟨P, w, r, C, cons, invG, Mh, alloc, hp, hclear, -, hKc,
    -⟩ := hz
  obtain ⟨P', w', r', C', cons', invG', Mh', alloc', hp', hclear',
    -, hKc', -⟩ := hz'
  rw [hKeq] at hclear'
  obtain ⟨hP, hC, -⟩ := clearing_price_unique par.A par.α par.γ
    z.K par.Lbar par.q par.a par.cap w r P C cons invG Mh alloc
    w' r' P' C' cons' invG' Mh' alloc' hA hK hLbar hγ hγ1 huc
    hclear hclear'
  exact ⟨funext fun k => by rw [hp k, hp' k, hP],
    by rw [hKc, hKc', hC]⟩

omit [Nonempty I] [Nonempty κ] in
open EndogenousFactorPriceClearing in
/-- **Binding price along a dated path (PARTIAL).** If a dated
`JointEquilibrium` path is assumed, then at every date `t` the
price leg holds at `z t` and the price, wage, compute and sector
coordinates are the Stage 1320 clearing tuple at `(z t).K`:
price floored at unit cost, in the slack or binding regime with
rent sign. This composes the path's dated legs with
`clearing_price_floor` and `clearing_regimes`; no new supplied
field is introduced, and the price coordinate is a clearing
output at every date, never a parameter. It does **not** prove
that such a path exists from primitives: existence of a path
carrying the binding price at all dates is the survivor, since
the state-level headline's coordinate replacement is not shown
to preserve the successor legs or assemble into a path. -/
theorem binding_price_along_path_PARTIAL (par : Primitives I κ J)
    (hA : 0 < par.A) (hγ : 0 < par.γ) (hLbar : 0 < par.Lbar)
    {z : ℕ → JointState I κ J} (hz : JointEquilibrium par z) :
    ∀ t, PriceLeg par (z t) ∧
      ∃ P w r C cons invG Mh : ℝ, ∃ alloc : J → ℝ,
        (∀ k, (z t).p k = P) ∧
        EndogenousFactorPriceClearing.FactorPriceClearing par.A
          par.α par.γ (z t).K par.Lbar par.q par.a par.cap w r P
          C cons invG Mh alloc ∧
        (z t).w = w ∧ (z t).Kc = C ∧ (z t).sector = alloc ∧
        JointComputeFactorChoice.unitCost par.q par.a ≤ P ∧
        ((P = JointComputeFactorChoice.unitCost par.q par.a
          ∧ (P - JointComputeFactorChoice.unitCost par.q par.a)
              * C = 0
          ∧ C ≤ ∑ j, par.cap j)
        ∨ (JointComputeFactorChoice.unitCost par.q par.a < P
          ∧ (∀ j, alloc j = par.cap j)
          ∧ C = ∑ j, par.cap j
          ∧ 0 < (P - JointComputeFactorChoice.unitCost par.q par.a)
              * C)) := by
  intro t
  obtain ⟨hK, -, -, -, -, -, -, -, hprice, -, -, -, -⟩ := hz.1 t
  obtain ⟨P, w, r, C, cons, invG, Mh, alloc, hp, hclear, hw, hKc,
    hsec⟩ := hprice
  refine ⟨⟨P, w, r, C, cons, invG, Mh, alloc, hp, hclear, hw,
      hKc, hsec⟩,
    P, w, r, C, cons, invG, Mh, alloc, hp, hclear, hw, hKc, hsec,
    clearing_price_floor par.A par.α par.γ (z t).K par.Lbar par.q
      par.a par.cap w r P C cons invG Mh alloc hA hK hLbar hγ
      hclear, ?_⟩
  rcases clearing_regimes par.A par.α par.γ (z t).K par.Lbar
      par.q par.a par.cap w r P C cons invG Mh alloc hA hK hLbar
      hγ hclear with ⟨hP, hrent, hCle⟩ | ⟨hP, halloc, hCeq, hrent⟩
  · exact Or.inl ⟨hP, hrent, hCle⟩
  · exact Or.inr ⟨hP, halloc, hCeq, hrent⟩

omit [DecidableEq J] [Nonempty I] [Nonempty κ] in
/-- **Ownership price clearing and yield.** At a state satisfying
the legs, `ph` is positive, clears the claim market against
issuance-financed derived saving, aggregate non-labour income is
the dividend pool, and yield is pool over price. -/
theorem ph_clearing_yield (par : Primitives I κ J)
    (hA : 0 < par.A) (hα : 0 < par.α)
    {z : JointState I κ J} (hz : StateLegs par z) :
    0 < z.ph ∧ z.ph * newClaims par z
        = par.lam * (z.s * (par.A * z.K))
      ∧ (∑ i, z.m i) = dividendPool par z.K
      ∧ dividendYield par z = 1 := by
  obtain ⟨hK, -, hxsum, -, -, -, -, hm, -, hph, -, -, -⟩ := hz
  have hphpos : 0 < z.ph := by
    rw [hph]
    unfold dividendPool
    exact mul_pos hα (mul_pos hA hK)
  refine ⟨hphpos, ?_, ?_, ?_⟩
  · unfold newClaims
    exact mul_div_cancel₀ _ hphpos.ne'
  · calc (∑ i, z.m i) = ∑ i, z.x i * dividendPool par z.K :=
          Finset.sum_congr rfl fun i _ => hm i
      _ = (∑ i, z.x i) * dividendPool par z.K := by rw [Finset.sum_mul]
      _ = dividendPool par z.K := by rw [hxsum, one_mul]
  · unfold dividendYield
    rw [← hph]
    exact div_self hphpos.ne'

omit [DecidableEq J] [Nonempty I] [Nonempty κ] in
/-- **Ownership price along a dated path.** If a dated
`JointEquilibrium` path is assumed, then at every date `ph` is
positive, clears the claim market against issuance-financed
derived saving, aggregate non-labour income is the dividend
pool, and yield is one at the fundamental leg. As with the
binding price, this derives the dated legs along an assumed
path; it does not prove the path exists from primitives. -/
theorem ownership_price_along_path (par : Primitives I κ J)
    (hA : 0 < par.A) (hα : 0 < par.α)
    {z : ℕ → JointState I κ J} (hz : JointEquilibrium par z) :
    ∀ t, 0 < (z t).ph ∧ (z t).ph * newClaims par (z t)
        = par.lam * ((z t).s * (par.A * (z t).K))
      ∧ (∑ i, (z t).m i) = dividendPool par (z t).K
      ∧ dividendYield par (z t) = 1 :=
  fun t => ph_clearing_yield par hA hα (hz.1 t)

omit [Nonempty I] [Nonempty κ] [DecidableEq J] in
/-- **`κ` modulo scale, level by normalisation.** The fractions
are patience ratios at the normalisation level, and rescaling
them leaves the ownership successor unchanged: ratios are
derived, the level is exactly the named primitive. -/
theorem kappa_mod_scale_normalised (par : Primitives I κ J)
    {z : JointState I κ J} (hz : StateLegs par z)
    (hβsum : (∑ i, par.β i) ≠ 0) :
    (∀ i, z.kappa i
      = par.kappaNorm * par.β i / (∑ j, par.β j))
    ∧ ∀ c : ℝ, c ≠ 0 →
        ConstrainedShares.saveStep (fun i => c * z.kappa i) z.x
          = ConstrainedShares.saveStep z.kappa z.x := by
  obtain ⟨-, -, -, -, ⟨c, -, hkappa⟩, hsum, -, -, -, -, -, -, -⟩ :=
    hz
  have hc : c = par.kappaNorm / (∑ j, par.β j) := by
    have hcsum : c * (∑ i, par.β i) = par.kappaNorm := by
      rw [← hsum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => (hkappa i).symm
    field_simp
    linarith [hcsum]
  refine ⟨fun i => by rw [hkappa i, hc]; ring, fun c hc => ?_⟩
  funext i
  unfold ConstrainedShares.saveStep
  have hden : (∑ j, c * z.kappa j * z.x j)
      = c * ∑ j, z.kappa j * z.x j := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  rw [hden]
  field_simp

/-- **NEGATIVE (residual 2).** Distinct patience levels `(1, 2)`
and `(2, 4)` give the identical saving step at equal shares:
successor shares do not identify the `kappa` level. -/
theorem kappa_level_not_identified_NEGATIVE :
    (fun i : Fin 2 => if i = 0 then (1 : ℝ) else 2)
      ≠ (fun i : Fin 2 => if i = 0 then 2 else 4) ∧
    ConstrainedShares.saveStep (fun i : Fin 2 => if i = 0 then 1 else 2)
        (fun _ => 1 / 2)
      = ConstrainedShares.saveStep
          (fun i : Fin 2 => if i = 0 then 2 else 4)
          (fun _ => 1 / 2) := by
  refine ⟨fun h => by
    have := congrFun h 0
    norm_num at this, ?_⟩
  funext i
  fin_cases i <;>
    simp [ConstrainedShares.saveStep, Finset.sum_fin_eq_sum_range,
      Finset.sum_range_succ] <;> norm_num

/-- **NEGATIVE.** Dividends alone do not pin `ph`: a positive
zero-dividend bubble satisfies the pricing recursion and violates
transversality (Stage 1272 composed). -/
theorem dividends_not_pin_ph_NEGATIVE :
    FiatNoBubble.Prices (fun t => (1 / 2 : ℝ) ^ t)
        (fun t => (1 : ℝ) * (1 / 2 : ℝ)⁻¹ ^ t) (fun _ => 0) ∧
      ¬ FiatNoBubble.TVC (fun t => (1 / 2 : ℝ) ^ t)
        (fun t => (1 : ℝ) * (1 / 2 : ℝ)⁻¹ ^ t) := by
  obtain ⟨h1, h2, -, -⟩ := TransversalityNoBubble.bubble_without_tvc
    (β := 1 / 2) (p0 := 1) (by norm_num) (by norm_num) one_pos
  exact ⟨h1, h2⟩

/-- Primitives for the `s_eq` NEGATIVE: the Stage 1320 binding
clearing parameters, patience `1/2`, full depreciation, and
`kappaNorm = 1/3`. -/
noncomputable def sEqNegativePrimitives :
    Primitives (Fin 1) (Fin 1) (Fin 1) where
  β := fun _ => 1 / 2
  A := 2
  α := 1 / 4
  γ := 1 / 2
  δ := 1
  lam := 1 / 2
  Lbar := 1
  K0 := 1
  x0 := fun _ => 1
  q := fun _ => 1
  a := fun _ => 1
  cap := fun _ => 1 / 4
  retainedRate := 1 / 3
  floorRate := 0
  kappaNorm := 1 / 3

/-- State for the `s_eq` NEGATIVE: every sketch leg holds,
including the binding price leg at price `2`, but the dated
derived share `s = sOf = 1/8` differs from
`∑ kappa * x = 1/3`. -/
noncomputable def sEqNegativeState :
    JointState (Fin 1) (Fin 1) (Fin 1) where
  K := 1
  Kc := 1 / 4
  x := fun _ => 1
  s := 1 / 8
  kappa := fun _ => 1 / 3
  m := fun _ => 1 / 2
  p := fun _ => 2
  w := 1 / 4
  ph := 1 / 2
  retained := 1 / 6
  floor := 0
  ballot := fun _ => 1
  esc := fun _ => 1 / 6
  sector := fun _ => 1 / 4

/-- **NEGATIVE: canonical corrected `s_eq` is not implied by
this sketch's legs.** A concrete state satisfying every
sketch leg, binding price leg included, has corrected-leg
left side `1/4` and right side `1/3`, because this
translation carries `div = dividendPool` plus separate
positive `retained`. Hence `CorrectedSEqCondition` fails and
the translation does not satisfy Stage 1770's corrected
`s_eq` for this state. The retained-rate identification is
the named survivor for this stage. -/
theorem canonical_s_eq_not_implied_NEGATIVE :
    ∃ (par : Primitives (Fin 1) (Fin 1) (Fin 1))
      (z : JointState (Fin 1) (Fin 1) (Fin 1)),
      StateLegs par z ∧ ¬ CorrectedSEqCondition par z ∧
      (1 - par.δ) * z.K + z.s * (par.A * z.K)
        ≠ aggPatience par z.x
          * ((1 - par.δ) * z.K + dividendPool par z.K
            + z.retained) := by
  refine ⟨sEqNegativePrimitives, sEqNegativeState, ?_, ?_, ?_⟩
  · refine ⟨by simp [sEqNegativeState],
      fun i => by simp [sEqNegativeState],
      by simp [sEqNegativeState], rfl,
      ⟨2 / 3, by norm_num, fun i => by
        simp [sEqNegativeState, sEqNegativePrimitives]
        norm_num⟩,
      by simp [sEqNegativeState, sEqNegativePrimitives],
      by
        simp [sEqNegativeState, sEqNegativePrimitives, sOf,
          aggPatience]
        norm_num,
      fun i => by
        simp [sEqNegativeState, sEqNegativePrimitives,
          dividendPool]
        norm_num,
      ⟨2, 1 / 4, 1 / 4, 1 / 4, 1 / 2, 1 / 4, 1 / 2,
        fun _ => 1 / 4, fun _ => rfl,
        EndogenousFactorPriceClearing.witness_clearing.1, rfl,
        rfl, rfl⟩,
      by
        simp [sEqNegativeState, sEqNegativePrimitives,
          dividendPool]
        norm_num,
      by
        simp [sEqNegativeState, sEqNegativePrimitives,
          dividendPool]
        norm_num,
      by simp [sEqNegativeState, sEqNegativePrimitives],
      fun i => by simp [sEqNegativeState]⟩
  · simp [CorrectedSEqCondition, sOf, aggPatience, dividendPool,
      sEqNegativePrimitives, sEqNegativeState]; norm_num
  · simp [aggPatience, dividendPool,
      sEqNegativePrimitives, sEqNegativeState]; norm_num

/-- **Non-vacuity witness.** Binding clearing at price `2` above
unit cost `1`, rent `1/4` (Stage 1320): the pin is not general. -/
theorem witness_concrete :
    EndogenousFactorPriceClearing.FactorPriceClearing 2 (1 / 4)
        (1 / 2) 1 1 (fun _ : Fin 1 => (1 : ℝ))
        (fun _ : Fin 1 => (1 : ℝ)) (fun _ : Fin 1 => (1 / 4 : ℝ))
        (1 / 4) (1 / 4) 2 (1 / 4) (1 / 2) (1 / 4) (1 / 2)
        (fun _ : Fin 1 => (1 / 4 : ℝ))
      ∧ JointComputeFactorChoice.unitCost
          (fun _ : Fin 1 => (1 : ℝ)) (fun _ : Fin 1 => (1 : ℝ)) < 2
      ∧ (2 - JointComputeFactorChoice.unitCost
          (fun _ : Fin 1 => (1 : ℝ))
          (fun _ : Fin 1 => (1 : ℝ))) * (1 / 4) = 1 / 4 :=
  ⟨EndogenousFactorPriceClearing.witness_clearing.1,
    by rw [EndogenousFactorPriceClearing.witness_unit_cost]
       norm_num,
    EndogenousFactorPriceClearing.witness_clearing.2.2.1⟩

/-- **Price, kappa, ballot and floor at the Stage 1770
canonical tuple.** At any Stage 1770 joint equilibrium, at
every date the ownership-claim price is positive, ballot
weights equal ownership shares, the floor outcome is the rule
level, saving fractions sum to derived FOC sum, and
ratios equal FOC ratios (Stage 1791 correction).
This applies Stage 1770 `equilibrium_derived_coordinates` and
`kappa_ratio_derived` at that tuple; it does not identify this
file's tuple with the Stage 1770 tuple. -/
theorem canonical_tuple_price_kappa_ballot
    {I G J : Type*} [Fintype I] [Fintype G] [Fintype J]
    {par : CanonicalJointTuple.Primitives I J}
    {z : ℕ → CanonicalJointTuple.JointState I G J}
    (h : CanonicalJointTuple.JointEquilibrium par z) (t : ℕ) :
    0 < (z t).ph ∧ (z t).ballot = (z t).x ∧
      (z t).floor = par.floorRule ∧
      ∑ i, (z t).kappaS i
        = ∑ i, par.beta i / (1 + par.beta i) ∧
      ∀ i j : I, par.beta j ≠ 0 →
        (z t).kappaS i / (z t).kappaS j
          = (par.beta i / (1 + par.beta i))
            / (par.beta j / (1 + par.beta j)) := by
  obtain ⟨-, -, hballot, hfloor, -, hsum⟩ :=
    CanonicalJointTuple.equilibrium_derived_coordinates h t
  exact ⟨(h.date t).ph_pos, hballot, hfloor, hsum,
    fun i j hj =>
      CanonicalJointTuple.kappa_ratio_derived h t hj⟩

#print axioms
  BindingPriceOwnershipPrice.canonical_tuple_price_kappa_ballot

end BindingPriceOwnershipPrice

#print axioms BindingPriceOwnershipPrice.binding_price_in_tuple_PARTIAL
#print axioms BindingPriceOwnershipPrice.price_unique_in_tuple
#print axioms BindingPriceOwnershipPrice.binding_price_along_path_PARTIAL
#print axioms BindingPriceOwnershipPrice.ph_clearing_yield
#print axioms BindingPriceOwnershipPrice.ownership_price_along_path
#print axioms BindingPriceOwnershipPrice.kappa_mod_scale_normalised
#print axioms BindingPriceOwnershipPrice.toCanonical_fields
#print axioms BindingPriceOwnershipPrice.toCanonical_coordinate_legs
#print axioms BindingPriceOwnershipPrice.toCanonical_s_eq_iff
#print axioms BindingPriceOwnershipPrice.ofCanonical_toCanonical
#print axioms
  BindingPriceOwnershipPrice.canonical_projection_lossy_NEGATIVE
#print axioms
  BindingPriceOwnershipPrice.kappa_level_not_identified_NEGATIVE
#print axioms BindingPriceOwnershipPrice.dividends_not_pin_ph_NEGATIVE
#print axioms
  BindingPriceOwnershipPrice.canonical_s_eq_not_implied_NEGATIVE
#print axioms BindingPriceOwnershipPrice.witness_concrete
