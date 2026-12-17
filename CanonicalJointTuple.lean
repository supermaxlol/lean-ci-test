/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Shehzad Ahmed
-/
import ConstrainedShares

/-!
# Canonical joint tuple (Stage 1770)

Integrated in v2.34. First stage of the residual-closure plan: define once a canonical
dated joint state, a primitives record, and a joint equilibrium
predicate, so that every later stage (1771--1781) is a theorem
about this one object instead of a bridge joining unidentified
tuples. Kill criterion throughout: if closing a residual needs a
new supplied *outcome* field, it is not closed.

**Field discipline (the point of this stage).** `Primitives`
contains only supplied primitives: patience weights, endowments,
technology, depreciation, institutional rule *parameters*
(issuance mix `lam`, retained share, contestability floor rule),
the shock path, entry costs and
sector technology. It contains no saving share, no saving
fractions, no non-labour income, no price, wage, ownership-claim
price, successor share, ballot weight, retained amount, floor
outcome, ESC balance, sector allocation or active set. All of
those are coordinates of `JointState`, constrained -- not
supplied -- by `JointEquilibrium`. The `PrimitiveField` /
`OutcomeField` enumerations and `the field audit` record the
audit: 12 primitive fields, 22 outcome fields, each list
exhaustive and duplicate-free, every primitive field classified
supplied and every outcome field classified derived-constrained.
That no outcome field occurs in `Primitives` is a property of the
structure definition itself, checked by inspection against the
enumeration; Lean has no theorem form for "this structure has no
further fields", and none is pretended here.

**What the predicate does and does not do.** `JointEquilibrium`
imposes, at every date, simplex shares, corrected heterogeneous
`κ i = beta i / (1 + beta i)`, aggregate saving
share and non-labour income as dated outputs, household budgets,
production, cash-profit split into dividends and retained
earnings at the rule share, goods clearing, ownership-claim
issuance clearing at price `ph`, normalised positive goods
prices, ballot weights equal to ownership shares, the floor
coordinate maintained at the rule level with a contestability
cap on shares, ESC assets equal to capital and ESC balance,
sector allocations summing to capital, and an endogenous active
set by entry cost against claim-price-valued sector technology;
and, between dates, capital accumulation and an ownership
successor mixing the Stage 909 saving step with equalising
issuance at rate `1 - lam`; plus viability (positive capital
forever) and a boundedness transversality condition. It does
**not** yet impose household or firm optimality, Euler equations,
envelope conditions, or existence: deriving `κ`, prices and the
path from optimality is Stages 1771--1774, and until then this
predicate is an accounting/successor/price/ballot/ESC/active-set
constraint system, honestly labelled PARTIAL as economics. In
particular the Stage 1028 ten components are **not** restated
dated on this tuple here; that identification is the obstruction
recorded for 1771--1772, not a claim of this stage.

**Strong predicate.** `StrongJointEquilibrium` extends
`JointEquilibrium` along the same dated path with two further
legs, using only existing primitives and coordinates -- no new
supplied outcome field. `OptimalityLegs` imposes, at every date:
the log-utility Euler equation
`c' = beta * R * c` for the claim gross return
`R = (div' + ph') / ph`, the log-utility saving-fraction
first-order condition `kappaS = beta / (1 + beta)`, positive
consumption, interior saving fractions, the labour
Kuhn--Tucker condition `w * (1 - hours) = 0` (a positive wage
drives hours to the cap), non-negative gross investment,
non-negative cash profit (`wage bill <= output`), and firm
marginal cover: positive productive investment only when the
claim gross return does not exceed the gross marginal product
of productive capital `1 - delta + shock * techA`.
`BindingPriceLegs` imposes complementary-slackness / binding
scarcity at every date, beyond the base `price_pos`/`price_sum`:
active sectors receive positive allocation and inactive sectors
receive zero, the contestability cap binds for some holder,
issuance clears a positive quantity, dividends and output are
positive, and the claim price does not exceed its next-date
payoff `div' + ph'`. These are imposed first-order /
complementary-slackness legs, **not** derived from a utility
maximisation or firm programme: `Primitives` has no utility
field, production does not depend on hours (so a wage-equals-
marginal-product-of-labour equation is not definable on this
tuple; the labour leg is the Kuhn--Tucker corner condition
instead), gross marginal cover is an inequality, not the
equality an unconstrained interior firm optimum would give
(compute capital, with its own marginal product, is not
equalised here), and there are no per-good quantities, so
per-good excess-demand complementary slackness is not
definable either. Existence of a strong path for general
primitives is not proved; the strong witness below is one
constant path at one scale of the witness primitives.

**Results.** `field_audit`: the field classification counts,
exhaustiveness and duplicate-freedom. `equilibrium_derived_coordinates`:
at any joint equilibrium the dated saving share, non-labour
income, ballot weights, floor, ESC balance and derived `κ` sum
are the constrained outputs stated above, at every date.
`kappa_ratio_derived`: ratios of dated saving fractions equal
FOC ratios. `witness_equilibrium`: a one-agent,
one-good, one-sector constant path is a joint equilibrium for
every positive scale, so the predicate is non-vacuous.
`strong_to_base`: every strong joint equilibrium is a joint
equilibrium. `strong_derived_coordinates`: at a strong
equilibrium, consumption growth is `beta * R`, saving fractions
are the patience first-order values, active/inactive sector
allocations obey complementary slackness with entry costs
covered wherever allocation is positive, and the contestability
cap binds, at every date. `witness_strong_equilibrium`: the
constant witness path at scale `1/2` (patience `1/2`, claim
gross return `2`) is a strong joint equilibrium, so the strong
predicate is non-vacuous. `witness_strong_scale_unique`:
optimality pins the witness scale -- a strong constant witness
path has scale exactly `1/2`, breaking the base predicate's
scale multiplicity at these primitives.

**Built on.** Stage 909 `ConstrainedShares.saveStep` (ownership
successor and the scale NEGATIVE). No separate draft is imported;
Stages 1677--1679 (κ scale fibre and normalisation), 1749
(residual list) and 1656 (PARTIAL compute-regime tuple) are the
audit context this definition answers, not dependencies.

**Supplied vs derived.**

| Object | Status in this stage |
| --- | --- |
| Patience, endowments, technology, depreciation, rule parameters (`lam`, retained share, floor rule), shocks, entry costs, sector technology | Supplied (`Primitives`, 12 fields) |
| Capital, shares, dated `s`/`κ`/`m`, prices, wage, `ph`, retained, floor outcome, ballot, ESC balances, sector allocations, active set, consumption, hours, output, investment, dividends | State coordinates (22 fields), constrained by `JointEquilibrium`; not supplied |
| Ratios of `κ`; ballot = shares; ESC balance; dated `s`/`m` formulas | Derived from the predicate, every date |
| Euler equation, saving-fraction FOC, labour Kuhn--Tucker, firm marginal cover; active/inactive sector complementary slackness, binding contestability cap, positive issuance/dividends/output, claim payoff cover | Imposed legs of `StrongJointEquilibrium`, every date; no new supplied field |
| Existence of a (strong) equilibrium path for general primitives; derivation of the optimality legs from utility/firm maximisation; wage = marginal product of labour (production has no hours argument); per-good excess-demand complementary slackness (no per-good quantities); Stage 1028 ten components dated on this tuple | Not claimed; Stages 1771--1774 |
| Uniqueness of the equilibrium path; `κ` level from successor shares | False in general; NEGATIVE below |

**NEGATIVE.** `kappa_level_not_identified_NEGATIVE`: distinct
positive patience profiles `(1, 2)` and `(2, 4)` give the
identical Stage 909 saving step at equal shares, so successor
shares cannot pin the `κ` level -- the normalisation primitive
is load-bearing, permanently. `equilibrium_not_unique_NEGATIVE`:
the same witness primitives admit joint equilibria at two
different capital scales, so no uniqueness claim is available
without further named conditions (Stage 1775).
`predicate_not_vacuous_or_universal`: the predicate has a
witness and also rejects a state whose ballot weights differ
from its shares. `base_witness_not_strong_NEGATIVE`: the
scale-one base witness is not strong -- the exact obstruction
is the Euler equation, `1 ≠ (1/2) * 3 * 1` at claim gross
return `3`; accounting equilibrium does not imply optimality.

**Non-vacuity.** `witness_concrete`: the scale-one witness path,
with every coordinate computed.

**Statement change (Stages 1782-1784, adopted).** The `s_eq`
leg was `s = ∑ kappaS * x`. Stage 1782 proved that leg
interior-impossible at `kappa = beta`. It is replaced by the
corrected successor leg in `DateEquilibrium.s_eq` above, and
the witness saving share changes `1/3` to `1/4`. The original
leg is retained only as the NEGATIVE
`original_s_leg_fails_witness_NEGATIVE`.

**Statement change (Stage 1791, adopted).** Old common-c
proportionality and supplied `kappaNorm` dropped; corrected
heterogeneous `kappaS i = beta i / (1 + beta i)`, derived sum,
primitive fields 13 to 12. Old obstruction NEGATIVE Stage 1791.

**Status: PARTIAL (definition stage, strengthened).** The
canonical tuple and its field discipline are defined and
audited, the base predicate is non-vacuous and non-universal,
the strong predicate adds imposed optimality and binding-price
legs at every date with a non-vacuous witness at scale `1/2`,
and the NEGATIVE boundaries (including base-but-not-strong at
scale one) are proved at this tuple. Existence for general
primitives, derivation of the legs from maximisation, and
identification with the 1028/1038/1117/1179 paths are not
proved and not claimed.
-/

namespace CanonicalJointTuple

/-- Supplied primitives only. No outcome coordinate occurs here:
no saving share or fractions, income, price, wage, claim price,
successor share, ballot, retained amount, floor outcome, ESC
balance, sector allocation or active set. Rule *parameters*
(`lam`, `retainedShare`, `floorRule`) are primitives; their outcomes are state coordinates. -/
structure Primitives (I J : Type*) where
  /-- Patience weights (preferences). -/
  beta : I → ℝ
  /-- Exogenous endowment income. -/
  endowment : I → ℝ
  /-- Productive-capital technology coefficient. -/
  techA : ℝ
  /-- Compute-capital technology coefficient. -/
  techAc : ℝ
  /-- Productive depreciation rate. -/
  delta : ℝ
  /-- Compute depreciation rate. -/
  deltaC : ℝ
  /-- Issuance rule parameter: weight on the saving step in the
  ownership successor; `1 - lam` is the equalising component. -/
  lam : ℝ
  /-- Retained-earnings rule parameter: share of cash profit
  retained rather than paid as dividends. -/
  retainedShare : ℝ
  /-- Contestability floor rule parameter. -/
  floorRule : ℝ
  /-- Dated exogenous productivity shock. -/
  shock : ℕ → ℝ
  /-- Firm entry costs, by sector. -/
  entryCost : J → ℝ
  /-- Sector technology coefficients. -/
  sectorTech : J → ℝ

/-- Validity of primitives: sign and range conditions only. No
equilibrium outcome is assumed here. -/
def Primitives.Valid {I J : Type*} (par : Primitives I J) : Prop :=
  (∀ i, 0 < par.beta i) ∧ (∀ i, 0 ≤ par.endowment i) ∧
    0 ≤ par.techA ∧ 0 ≤ par.techAc ∧
    0 ≤ par.delta ∧ par.delta ≤ 1 ∧
    0 ≤ par.deltaC ∧ par.deltaC ≤ 1 ∧
    0 ≤ par.lam ∧ par.lam ≤ 1 ∧
    0 ≤ par.retainedShare ∧ par.retainedShare ≤ 1 ∧
    0 ≤ par.floorRule ∧ par.floorRule ≤ 1 ∧
    (∀ t, 0 < par.shock t) ∧
    (∀ j, 0 ≤ par.entryCost j) ∧ (∀ j, 0 ≤ par.sectorTech j)

/-- Canonical dated joint state. Every field is an outcome
coordinate, constrained by `JointEquilibrium`, never supplied
through `Primitives`. -/
structure JointState (I G J : Type*) where
  /-- Productive capital. -/
  K : ℝ
  /-- Compute capital. -/
  Kc : ℝ
  /-- Ownership shares. -/
  x : I → ℝ
  /-- Dated aggregate saving share (output). -/
  s : ℝ
  /-- Dated actual saving rates `s_i,t` out of income (output).
  Not patience, not ownership weight. -/
  kappaS : I → ℝ
  /-- Dated non-labour income (output). -/
  m : I → ℝ
  /-- Goods prices, including any binding scarcity price. -/
  p : G → ℝ
  /-- Wage. -/
  w : ℝ
  /-- Ownership-claim price. -/
  ph : ℝ
  /-- Retained-earnings amount. -/
  retained : ℝ
  /-- Contestability floor outcome. -/
  floor : ℝ
  /-- Governance ballot weights. -/
  ballot : I → ℝ
  /-- ESC book assets. -/
  escAssets : ℝ
  /-- ESC book liabilities. -/
  escLiabilities : ℝ
  /-- Sector capital allocations. -/
  sector : J → ℝ
  /-- Endogenous active set. -/
  active : J → Bool
  /-- Consumption. -/
  c : I → ℝ
  /-- Labour hours. -/
  hours : I → ℝ
  /-- Output. -/
  Y : ℝ
  /-- Gross investment in productive capital. -/
  invK : ℝ
  /-- Gross investment in compute capital. -/
  invC : ℝ
  /-- Dividends paid. -/
  div : ℝ

/-- Date-`t` equilibrium constraints on one state. Accounting,
price, ballot, ESC and active-set discipline; household/firm
optimality is deliberately not imposed at this stage. -/
structure DateEquilibrium {I G J : Type*} [Fintype I] [Fintype G]
    [Fintype J] (par : Primitives I J) (t : ℕ)
    (z : JointState I G J) : Prop where
  K_nonneg : 0 ≤ z.K
  Kc_nonneg : 0 ≤ z.Kc
  x_nonneg : ∀ i, 0 ≤ z.x i
  x_sum : ∑ i, z.x i = 1
  kappa_nonneg : ∀ i, 0 ≤ z.kappaS i
  /-- Corrected heterogeneous saving rate (Stage 1791 listed
  change): common-c proportionality and supplied normalisation
  dropped. Candidate log two-period regime only:
  `s i = beta i / (1 + beta i)`. Other household problems give
  other rates; see semantic audit Stage 1791. -/
  kappa_foc : ∀ i, z.kappaS i = par.beta i / (1 + par.beta i)
  kappa_sum : ∑ i, z.kappaS i
    = ∑ i, par.beta i / (1 + par.beta i)
  /-- Corrected successor saving leg (statement change,
  Stage 1782-1784): surviving capital plus saving out of
  output equals aggregate patience times surviving capital
  plus the dividend pool `div + retained`. The original leg
  `s = ∑ kappaS * x` is interior-impossible (Stage 1782). -/
  s_eq : (1 - par.delta) * z.K + z.s * z.Y
    = (∑ i, par.beta i * z.x i)
      * ((1 - par.delta) * z.K + z.div + z.retained)
  /-- Non-labour income is a dated output: dividends by share
  plus endowment. -/
  m_eq : ∀ i, z.m i = z.div * z.x i + par.endowment i
  c_eq : ∀ i, z.c i = (1 - z.kappaS i) * (z.m i + z.w * z.hours i)
  hours_mem : ∀ i, 0 ≤ z.hours i ∧ z.hours i ≤ 1
  production : z.Y = par.shock t * (par.techA * z.K + par.techAc * z.Kc)
  /-- Cash profit split: dividends plus retained earnings. -/
  profit_split :
    z.div + z.retained = z.Y - z.w * ∑ i, z.hours i
  retained_eq :
    z.retained
      = par.retainedShare * (z.Y - z.w * ∑ i, z.hours i)
  goods_clearing :
    (∑ i, z.c i) + z.invK + z.invC
      = z.Y + ∑ i, par.endowment i
  /-- Claim-market clearing: value of new claims issued equals
  household saving routed to issuance. `ph` is thereby a
  clearing output, not a parameter. -/
  issuance_clearing :
    z.ph * (z.invK + z.invC)
      = ∑ i, z.kappaS i * (z.m i + z.w * z.hours i)
  price_pos : ∀ g, 0 < z.p g
  price_sum : ∑ g, z.p g = 1
  wage_nonneg : 0 ≤ z.w
  ph_pos : 0 < z.ph
  /-- Ballot weights are the derived ownership shares. -/
  ballot_eq : z.ballot = z.x
  /-- Floor outcome maintained at the rule level. -/
  floor_eq : z.floor = par.floorRule
  contestability : ∀ i, z.x i ≤ 1 - z.floor
  esc_assets_eq : z.escAssets = z.K + z.Kc
  esc_balanced : z.escLiabilities = z.escAssets
  sector_nonneg : ∀ j, 0 ≤ z.sector j
  sector_sum : ∑ j, z.sector j = z.K
  /-- Endogenous active set: active exactly when entry cost is
  covered by claim-price-valued sector technology. -/
  active_iff :
    ∀ j, z.active j = true
      ↔ par.entryCost j ≤ z.ph * par.sectorTech j

/-- Ownership weight from actual saving amounts, only invoked
when total saving amount is nonzero:
`omega i = s i * y i / sum_j s j * y j`, where `s` is actual
saving rate and `y` income. Distinct from patience `beta`,
saving rate `s`, share `x`, and post-issuance share `x'`.
Zero total saving is separate stock-flow case below; no
division by zero is used. Semantic split Stage 1791. -/
noncomputable def ownershipWeight {I : Type*} [Fintype I]
    (s y : I → ℝ) : I → ℝ :=
  fun i => s i * y i / ∑ j, s j * y j

/-- Stock-flow post-issuance shares. Existing claim stock value
`V` at shares `x` is retained. New issuance value
`A = sum_i a_i` is allocated fraction `lam` by saving amounts
`a_i` (equivalently omega when `A` nonzero) and fraction
`1-lam` equally. Omega is not entire transition. If `A=0`
and `V` nonzero, shares unchanged. -/
noncomputable def postIssuanceShares {I : Type*} [Fintype I]
    (V lam : ℝ) (a x : I → ℝ) : I → ℝ :=
  fun i => (V * x i + lam * a i
    + (1 - lam) * (∑ j, a j) / (Fintype.card I : ℝ))
    / (V + ∑ j, a j)

/-- Successor constraints: capital accumulation and explicit
stock-flow issuance. Existing ESC stock value retained, new
saving-financed issuance allocated by amounts/equal grant.
Old `saveStep kappaS x` and pure omega mixing conflated
objects. Listed change Stage 1791. -/
structure SuccessorEquilibrium {I G J : Type*} [Fintype I]
    (par : Primitives I J) (z z' : JointState I G J) : Prop where
  K_succ : z'.K = (1 - par.delta) * z.K + z.invK
  Kc_succ : z'.Kc = (1 - par.deltaC) * z.Kc + z.invC
  x_succ :
    z'.x = postIssuanceShares z.escAssets par.lam
      (fun i => z.kappaS i * (z.m i + z.w * z.hours i)) z.x

/-- The canonical joint equilibrium predicate on a dated path.
Existence for general primitives is not asserted here. -/
structure JointEquilibrium {I G J : Type*} [Fintype I] [Fintype G]
    [Fintype J] (par : Primitives I J)
    (z : ℕ → JointState I G J) : Prop where
  valid : par.Valid
  date : ∀ t, DateEquilibrium par t (z t)
  successor : ∀ t, SuccessorEquilibrium par (z t) (z (t + 1))
  viable : ∀ t, 0 < (z t).K ∧ 0 < (z t).Kc
  transversal :
    ∃ B : ℝ, ∀ t, (z t).K ≤ B ∧ (z t).Kc ≤ B

/-! ## Strong equilibrium: optimality and binding-price legs -/

/-- Gross return on an ownership claim bought at price `z.ph`
and paying next-date dividend `z'.div` plus resale price
`z'.ph`. A derived quantity of existing coordinates only. -/
noncomputable def claimGrossReturn {I G J : Type*}
    (z z' : JointState I G J) : ℝ :=
  (z'.div + z'.ph) / z.ph

/-- **Optimality legs** along a dated path, at every date.
Imposed log-utility first-order conditions and firm/labour
marginal conditions on existing primitives and coordinates; no
new supplied outcome field. These legs are not derived from a
maximisation programme (there is no utility field, and
production has no hours argument, so the labour condition is
the Kuhn--Tucker corner condition and firm marginal cover is
an inequality). -/
structure OptimalityLegs {I G J : Type*} [Fintype I]
    (par : Primitives I J) (z : ℕ → JointState I G J) : Prop where
  /-- Euler equation: consumption growth equals patience times
  the claim gross return, for every holder. -/
  euler : ∀ t i, (z (t + 1)).c i
    = par.beta i * claimGrossReturn (z t) (z (t + 1)) * (z t).c i
  /-- Saving-fraction first-order condition: the dated saving
  fraction is the log-utility optimum `beta / (1 + beta)`. -/
  saving_fraction_optimal : ∀ t i,
    (z t).kappaS i = par.beta i / (1 + par.beta i)
  consumption_pos : ∀ t i, 0 < (z t).c i
  kappa_interior : ∀ t i, 0 < (z t).kappaS i ∧ (z t).kappaS i < 1
  /-- Labour Kuhn--Tucker: a positive wage drives hours to the
  cap; hours below the cap only at a zero wage. -/
  labour_kt : ∀ t i, (z t).w * (1 - (z t).hours i) = 0
  investment_nonneg : ∀ t, 0 ≤ (z t).invK ∧ 0 ≤ (z t).invC
  /-- Non-negative cash profit: the wage bill does not exceed
  output. -/
  profit_nonneg : ∀ t, (z t).w * ∑ i, (z t).hours i ≤ (z t).Y
  /-- Firm marginal cover: positive productive investment only
  when the claim gross return (cost of funds) does not exceed
  the gross marginal product of productive capital. -/
  firm_marginal_cover : ∀ t, 0 < (z t).invK →
    claimGrossReturn (z t) (z (t + 1))
      ≤ 1 - par.delta + par.shock t * par.techA

/-- **Binding-price legs** along a dated path, at every date:
complementary slackness and binding scarcity beyond the base
`price_pos`/`price_sum`. There are no per-good quantities in
the tuple, so per-good excess-demand complementary slackness
is not definable; the binding conditions are on sector
allocation against the active set, the contestability cap,
positive issuance/dividend/output quantities, and the claim
price against its payoff. -/
structure BindingPriceLegs {I G J : Type*}
    (par : Primitives I J) (z : ℕ → JointState I G J) : Prop where
  /-- Active sectors actually receive capital. -/
  active_sector_positive : ∀ t j, (z t).active j = true →
    0 < (z t).sector j
  /-- Inactive sectors receive no capital: allocation and
  inactivity are complementary. -/
  inactive_sector_zero : ∀ t j, (z t).active j = false →
    (z t).sector j = 0
  /-- Some sector actually operates at every date. -/
  some_sector_operates : ∀ t, ∃ j, (z t).active j = true ∧
    0 < (z t).sector j
  /-- The contestability cap binds for some holder. -/
  contestability_binds : ∀ t, ∃ i, (z t).x i = 1 - (z t).floor
  /-- Issuance clears a positive quantity, so `ph` is a binding
  clearing price, not a price on zero trade. -/
  issuance_quantity_pos : ∀ t, 0 < (z t).invK + (z t).invC
  dividend_pos : ∀ t, 0 < (z t).div
  output_pos : ∀ t, 0 < (z t).Y
  /-- The claim price does not exceed its next-date payoff:
  the gross claim return is at least one. -/
  claim_payoff_cover : ∀ t,
    (z t).ph ≤ (z (t + 1)).div + (z (t + 1)).ph

/-- **Strong joint equilibrium**: the base accounting /
successor / price / ballot / ESC / active-set predicate plus
the optimality and binding-price legs, on the same dated path
and the same canonical tuple. Existence for general primitives
is not asserted. -/
structure StrongJointEquilibrium {I G J : Type*} [Fintype I]
    [Fintype G] [Fintype J] (par : Primitives I J)
    (z : ℕ → JointState I G J) : Prop
    extends JointEquilibrium par z where
  optimality : OptimalityLegs par z
  binding : BindingPriceLegs par z

/-- **Strong implies base.** Forgetting the optimality and
binding-price legs of a strong joint equilibrium gives a joint
equilibrium on the same path. -/
theorem strong_to_base {I G J : Type*} [Fintype I] [Fintype G]
    [Fintype J] {par : Primitives I J}
    {z : ℕ → JointState I G J}
    (h : StrongJointEquilibrium par z) :
    JointEquilibrium par z :=
  h.toJointEquilibrium

/-- **Derived coordinates at a strong equilibrium.** At every
date: consumption growth is patience times the claim gross
return, saving fractions are the first-order values, sector
allocation is positive exactly on active sectors with entry
costs covered wherever allocation is positive, the
contestability cap binds, and issuance/dividends/output are
positive quantities. -/
theorem strong_derived_coordinates {I G J : Type*} [Fintype I]
    [Fintype G] [Fintype J] {par : Primitives I J}
    {z : ℕ → JointState I G J}
    (h : StrongJointEquilibrium par z) :
    ∀ t, (∀ i, (z (t + 1)).c i
        = par.beta i * claimGrossReturn (z t) (z (t + 1))
          * (z t).c i) ∧
      (∀ i, (z t).kappaS i = par.beta i / (1 + par.beta i)) ∧
      (∀ j, 0 < (z t).sector j ↔ (z t).active j = true) ∧
      (∀ j, 0 < (z t).sector j →
        par.entryCost j ≤ (z t).ph * par.sectorTech j) ∧
      (∃ i, (z t).x i = 1 - (z t).floor) ∧
      0 < (z t).invK + (z t).invC ∧ 0 < (z t).div ∧
      0 < (z t).Y := by
  intro t
  refine ⟨h.optimality.euler t,
    h.optimality.saving_fraction_optimal t, fun j => ⟨fun hj => ?_,
      fun hj => h.binding.active_sector_positive t j hj⟩,
    fun j hj => ?_, h.binding.contestability_binds t,
    h.binding.issuance_quantity_pos t, h.binding.dividend_pos t,
    h.binding.output_pos t⟩
  · by_contra hact
    have hfalse : (z t).active j = false := by
      cases hcase : (z t).active j with
      | false => rfl
      | true => exact absurd hcase hact
    rw [h.binding.inactive_sector_zero t j hfalse] at hj
    exact lt_irrefl 0 hj
  · have hact : (z t).active j = true := by
      by_contra hact
      have hfalse : (z t).active j = false := by
        cases hcase : (z t).active j with
        | false => rfl
        | true => exact absurd hcase hact
      rw [h.binding.inactive_sector_zero t j hfalse] at hj
      exact lt_irrefl 0 hj
    exact ((h.date t).active_iff j).mp hact

/-! ## Field audit -/

/-- Classification of a field of the canonical tuple. -/
inductive FieldClass where
  | suppliedPrimitive
  | derivedConstrained
deriving DecidableEq, Repr

/-- One constructor per field of `Primitives`, in order. -/
inductive PrimitiveField where
  | beta
  | endowment
  | techA
  | techAc
  | delta
  | deltaC
  | lam
  | retainedShare
  | floorRule
  | shock
  | entryCost
  | sectorTech
deriving DecidableEq, Repr

/-- One constructor per field of `JointState`, in order. -/
inductive OutcomeField where
  | K
  | Kc
  | x
  | s
  | kappaS
  | m
  | p
  | w
  | ph
  | retained
  | floor
  | ballot
  | escAssets
  | escLiabilities
  | sector
  | active
  | c
  | hours
  | Y
  | invK
  | invC
  | div
deriving DecidableEq, Repr

/-- All primitive fields, in structure order. -/
def allPrimitiveFields : List PrimitiveField :=
  [.beta, .endowment, .techA, .techAc, .delta, .deltaC, .lam,
    .retainedShare, .floorRule, .shock, .entryCost,
    .sectorTech]

/-- All outcome fields, in structure order. -/
def allOutcomeFields : List OutcomeField :=
  [.K, .Kc, .x, .s, .kappaS, .m, .p, .w, .ph, .retained, .floor,
    .ballot, .escAssets, .escLiabilities, .sector, .active, .c,
    .hours, .Y, .invK, .invC, .div]

/-- Every primitive field is supplied. -/
def classifyPrimitive (_f : PrimitiveField) : FieldClass :=
  .suppliedPrimitive

/-- Every outcome field is a constrained state coordinate. -/
def classifyOutcome (_f : OutcomeField) : FieldClass :=
  .derivedConstrained

/-- **Field audit.** 12 supplied primitive fields and 22 derived
outcome fields; both enumerations exhaustive and duplicate-free;
no outcome field is classified supplied and no primitive field
is classified derived. The absence of outcome fields from the
`Primitives` structure itself is by its definition above,
audited field-by-field in `the field audit`. -/
theorem field_audit :
    allPrimitiveFields.length = 12 ∧
      allOutcomeFields.length = 22 ∧
      allPrimitiveFields.Nodup ∧ allOutcomeFields.Nodup ∧
      (∀ f : PrimitiveField, f ∈ allPrimitiveFields) ∧
      (∀ f : OutcomeField, f ∈ allOutcomeFields) ∧
      (∀ f : PrimitiveField,
        classifyPrimitive f = .suppliedPrimitive) ∧
      (∀ f : OutcomeField,
        classifyOutcome f = .derivedConstrained) ∧
      (∀ f : OutcomeField,
        classifyOutcome f ≠ .suppliedPrimitive) := by
  refine ⟨by decide, by decide, by decide, by decide,
    fun f => by cases f <;> decide,
    fun f => by cases f <;> decide,
    fun _ => rfl, fun _ => rfl, fun f => by cases f <;> decide⟩

/-! ## Derived coordinates at an equilibrium -/

/-- **Derived coordinates.** At any joint equilibrium, at every
date: dated `s` and `m` are the stated outputs, ballot weights
equal ownership shares, the floor outcome is maintained at the
rule level, ESC books balance against capital, and `κ` sits at
the derived FOC sum. -/
theorem equilibrium_derived_coordinates {I G J : Type*}
    [Fintype I] [Fintype G] [Fintype J] {par : Primitives I J}
    {z : ℕ → JointState I G J} (h : JointEquilibrium par z) :
    ∀ t, (1 - par.delta) * (z t).K + (z t).s * (z t).Y
        = (∑ i, par.beta i * (z t).x i)
          * ((1 - par.delta) * (z t).K + (z t).div
            + (z t).retained) ∧
      (∀ i, (z t).m i = (z t).div * (z t).x i + par.endowment i) ∧
      (z t).ballot = (z t).x ∧
      (z t).floor = par.floorRule ∧
      (z t).escLiabilities = (z t).K + (z t).Kc ∧
      ∑ i, (z t).kappaS i
        = ∑ i, par.beta i / (1 + par.beta i) := by
  intro t
  have hd := h.date t
  exact ⟨hd.s_eq, hd.m_eq, hd.ballot_eq, hd.floor_eq,
    by rw [hd.esc_balanced, hd.esc_assets_eq], hd.kappa_sum⟩

/-- **Ratios of `κ` are derived.** Corrected heterogeneous
form: ratio is FOC ratio, not patience ratio. Old common-c
proportionality forced homogeneous patience (Stage 1791). -/
theorem kappa_ratio_derived {I G J : Type*} [Fintype I]
    [Fintype G] [Fintype J] {par : Primitives I J}
    {z : ℕ → JointState I G J} (h : JointEquilibrium par z)
    (t : ℕ) {i j : I} (_hj : par.beta j ≠ 0) :
    (z t).kappaS i / (z t).kappaS j
      = (par.beta i / (1 + par.beta i))
        / (par.beta j / (1 + par.beta j)) := by
  rw [(h.date t).kappa_foc i, (h.date t).kappa_foc j]

/-! ## Witness: non-vacuity and multiplicity -/

/-- One-agent, one-sector witness primitives. Patience `1/2`,
so the saving fraction `1/3` is the log-utility first-order
value `beta / (1 + beta)` and the Euler equation holds exactly
at capital scale `1/2`, where the claim gross return is `2`. -/
noncomputable def witnessPrimitives : Primitives (Fin 1) (Fin 1) where
  beta := fun _ => 1 / 2
  endowment := fun _ => 0
  techA := 2
  techAc := 0
  delta := 1 / 2
  deltaC := 1 / 2
  lam := 1 / 2
  retainedShare := 1 / 3
  floorRule := 0
  shock := fun _ => 1
  entryCost := fun _ => 0
  sectorTech := fun _ => 1

/-- Constant witness state at capital scale `a`. Output `2a`,
wage `a/2`, cash profit `3a/2` split retained `a/2` and
dividends `a`, consumption `a`, gross investment `a/2 + a/2`
exactly replacing depreciation, claim price `1/2`. -/
noncomputable def witnessState (a : ℝ) : JointState (Fin 1) (Fin 1) (Fin 1) where
  K := a
  Kc := a
  x := fun _ => 1
  s := 1 / 4
  kappaS := fun _ => 1 / 3
  m := fun _ => a
  p := fun _ => 1
  w := a / 2
  ph := 1 / 2
  retained := a / 2
  floor := 0
  ballot := fun _ => 1
  escAssets := 2 * a
  escLiabilities := 2 * a
  sector := fun _ => a
  active := fun _ => true
  c := fun _ => a
  hours := fun _ => 1
  Y := 2 * a
  invK := a / 2
  invC := a / 2
  div := a

theorem witnessPrimitives_valid : witnessPrimitives.Valid := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_⟩ <;>
    simp [witnessPrimitives] <;> norm_num

theorem witness_date {a : ℝ} (ha : 0 < a) (t : ℕ) :
    DateEquilibrium witnessPrimitives t (witnessState a) := by
  refine ⟨by simp [witnessState, le_of_lt ha],
    by simp [witnessState, le_of_lt ha], ?_, ?_, ?_,
    fun i => by
      simp [witnessState, witnessPrimitives]; norm_num, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp [witnessState, witnessPrimitives] <;> norm_num <;>
    linarith [ha]

theorem witness_successor {a : ℝ} (ha : a ≠ 0) :
    SuccessorEquilibrium witnessPrimitives (witnessState a)
      (witnessState a) := by
  refine ⟨by simp [witnessState, witnessPrimitives]; ring,
    by simp [witnessState, witnessPrimitives]; ring, ?_⟩
  funext i
  fin_cases i
  simp [witnessState, witnessPrimitives, postIssuanceShares]
  field_simp
  ring

/-- **Non-vacuity.** For every positive scale `a`, the constant
witness path is a joint equilibrium at the witness primitives.
Existence for general primitives is not claimed. -/
theorem witness_equilibrium {a : ℝ} (ha : 0 < a) :
    JointEquilibrium witnessPrimitives
      (fun _ => witnessState a) where
  valid := witnessPrimitives_valid
  date := fun t => witness_date ha t
  successor := fun _ => witness_successor ha.ne'
  viable := fun _ => ⟨by simp [witnessState, ha],
    by simp [witnessState, ha]⟩
  transversal := ⟨a, fun _ => ⟨by simp [witnessState],
    by simp [witnessState]⟩⟩

/-- **Non-vacuity witness, computed.** Scale one: capital `1`,
output `2`, dated saving share `1/4` and fraction `1/3`, claim price
`1/2`, ballot equal to the sole share. -/
theorem witness_concrete :
    JointEquilibrium witnessPrimitives
        (fun _ => witnessState 1) ∧
      (witnessState 1).K = 1 ∧ (witnessState 1).Y = 2 ∧
      (witnessState 1).s = 1 / 4 ∧ (witnessState 1).ph = 1 / 2 ∧
      (witnessState 1).ballot = (witnessState 1).x := by
  exact ⟨witness_equilibrium one_pos, rfl, by simp [witnessState], rfl, rfl,
    rfl⟩

/-- **Strong witness, non-vacuity.** At scale `1/2` the constant
witness path is a strong joint equilibrium: consumption `1/2`
constant, claim gross return `(1/2 + 1/2) / (1/2) = 2`, Euler
`1/2 = (1/2) * 2 * (1/2)`, saving fraction `1/3 =
(1/2) / (1 + 1/2)`, hours at the cap, gross marginal product
`1 - 1/2 + 2 = 5/2 ≥ 2`, the sole sector active with allocation
`1/2`, the contestability cap `1 - 0` binding at the sole
share, and positive issuance, dividends and output. Existence
for general primitives is not claimed. -/
theorem witness_strong_equilibrium :
    StrongJointEquilibrium witnessPrimitives
      (fun _ => witnessState (1 / 2)) where
  toJointEquilibrium := witness_equilibrium (by norm_num)
  optimality := {
    euler := by
      intro t i
      simp [witnessState, witnessPrimitives, claimGrossReturn]
      norm_num
    saving_fraction_optimal := by
      intro t i
      simp [witnessState, witnessPrimitives]
      norm_num
    consumption_pos := by
      intro t i
      simp [witnessState]
    kappa_interior := by
      intro t i
      simp [witnessState]
      norm_num
    labour_kt := by
      intro t i
      simp [witnessState]
    investment_nonneg := by
      intro t
      simp [witnessState]
      norm_num
    profit_nonneg := by
      intro t
      simp [witnessState]
      norm_num
    firm_marginal_cover := by
      intro t _
      simp [witnessState, witnessPrimitives, claimGrossReturn]
      norm_num }
  binding := {
    active_sector_positive := by
      intro t j _
      simp [witnessState]
    inactive_sector_zero := by
      intro t j hj
      simp [witnessState] at hj
    some_sector_operates := by
      intro t
      exact ⟨0, by simp [witnessState], by
        simp [witnessState]⟩
    contestability_binds := by
      intro t
      exact ⟨0, by simp [witnessState]⟩
    issuance_quantity_pos := by
      intro t
      simp [witnessState]
    dividend_pos := by
      intro t
      simp [witnessState]
    output_pos := by
      intro t
      simp [witnessState]
    claim_payoff_cover := by
      intro t
      simp [witnessState] }

/-- **Optimality pins the witness scale.** A strong constant
witness path has scale exactly `1/2`: the Euler equation at
scale `a` reads `a = (1/2) * (2a + 1) * a` with `a > 0`, since
the claim gross return at scale `a` is `(a + 1/2) / (1/2) =
2a + 1`. The base predicate's scale multiplicity
(`equilibrium_not_unique_NEGATIVE`) is therefore broken by the
optimality leg at these primitives. -/
theorem witness_strong_scale_unique {a : ℝ}
    (h : StrongJointEquilibrium witnessPrimitives
      (fun _ => witnessState a)) :
    a = 1 / 2 := by
  have ha : 0 < a := by
    have hc := h.optimality.consumption_pos 0 0
    simpa [witnessState] using hc
  have he := h.optimality.euler 0 0
  simp [witnessState, witnessPrimitives, claimGrossReturn] at he
  have hfactor : a * (2 * a - 1) = 0 := by
    linarith [he]
  rcases mul_eq_zero.mp hfactor with h0 | h1
  · linarith
  · linarith

/-- **NEGATIVE: base witness is not strong.** The scale-one
constant witness path is a joint equilibrium but not a strong
joint equilibrium. The exact obstruction is the Euler
equation: at scale one consumption is `1`, patience is `1/2`
and the claim gross return is `(1 + 1/2) / (1/2) = 3`, so
Euler would require `1 = (1/2) * 3 * 1`. Accounting
equilibrium does not imply optimality. -/
theorem base_witness_not_strong_NEGATIVE :
    JointEquilibrium witnessPrimitives
        (fun _ => witnessState 1) ∧
      ¬ StrongJointEquilibrium witnessPrimitives
        (fun _ => witnessState 1) := by
  refine ⟨witness_equilibrium one_pos, fun h => ?_⟩
  have he := h.optimality.euler 0 0
  simp [witnessState, witnessPrimitives, claimGrossReturn] at he
  norm_num at he

/-! ## NEGATIVE boundaries -/

/-- **NEGATIVE: `κ` level not identified by successor shares.**
Distinct positive patience profiles `(1, 2)` and `(2, 4)` give
the identical Stage 909 saving step at equal shares. The
normalisation primitive in `Primitives` is therefore
load-bearing; no later stage may claim the level is derived
from shares alone. -/
theorem kappa_level_not_identified_NEGATIVE :
    (fun i : Fin 2 => if i = 0 then (1 : ℝ) else 2)
        ≠ (fun i : Fin 2 => if i = 0 then 2 else 4) ∧
      ConstrainedShares.saveStep
          (fun i : Fin 2 => if i = 0 then 1 else 2)
          (fun _ => 1 / 2)
        = ConstrainedShares.saveStep
            (fun i : Fin 2 => if i = 0 then 2 else 4)
            (fun _ => 1 / 2) := by
  refine ⟨fun h => by
    have h0 := congrFun h 0
    norm_num at h0, ?_⟩
  funext i
  fin_cases i <;>
    simp [ConstrainedShares.saveStep,
      Finset.sum_fin_eq_sum_range, Finset.sum_range_succ] <;>
    norm_num

/-- **NEGATIVE: equilibrium not unique at fixed primitives.**
The witness primitives admit joint equilibria at capital scales
`1` and `2`. Uniqueness needs further named conditions
(Stage 1775); it is not a property of the tuple. -/
theorem equilibrium_not_unique_NEGATIVE :
    ∃ z z' : ℕ → JointState (Fin 1) (Fin 1) (Fin 1),
      JointEquilibrium witnessPrimitives z ∧
        JointEquilibrium witnessPrimitives z' ∧ z ≠ z' := by
  refine ⟨fun _ => witnessState 1, fun _ => witnessState 2,
    witness_equilibrium one_pos,
    witness_equilibrium (by norm_num), ?_⟩
  intro h
  have hK := congrArg (fun z => (z 0).K) h
  simp [witnessState] at hK

/-- **The predicate is neither vacuous nor universal.** It has
the witness equilibrium, and it rejects the witness state with
ballot weights replaced by zero, since ballot must equal
shares. -/
theorem predicate_not_vacuous_or_universal :
    (∃ z : ℕ → JointState (Fin 1) (Fin 1) (Fin 1),
      JointEquilibrium witnessPrimitives z) ∧
      ¬ DateEquilibrium witnessPrimitives 0
        { witnessState 1 with ballot := fun _ => 0 } := by
  refine ⟨⟨fun _ => witnessState 1, witness_equilibrium one_pos⟩,
    ?_⟩
  intro h
  have hb := congrFun h.ballot_eq 0
  simp [witnessState] at hb

/-- **Headline (PARTIAL, definition stage).** Field audit,
derived coordinates at any equilibrium, a non-vacuous witness,
and the two NEGATIVE boundaries, at the one canonical tuple.
Existence for general primitives and optimality derivation are
not part of this headline. -/
theorem canonical_joint_tuple_PARTIAL :
    (allPrimitiveFields.length = 12 ∧
      allOutcomeFields.length = 22) ∧
      (∀ z : ℕ → JointState (Fin 1) (Fin 1) (Fin 1),
        JointEquilibrium witnessPrimitives z →
          ∀ t, (z t).ballot = (z t).x ∧
            ∑ i, (z t).kappaS i
              = ∑ i, witnessPrimitives.beta i
                  / (1 + witnessPrimitives.beta i)) ∧
      (∃ z : ℕ → JointState (Fin 1) (Fin 1) (Fin 1),
        JointEquilibrium witnessPrimitives z) ∧
      (∃ z z' : ℕ → JointState (Fin 1) (Fin 1) (Fin 1),
        JointEquilibrium witnessPrimitives z ∧
          JointEquilibrium witnessPrimitives z' ∧ z ≠ z') := by
  refine ⟨⟨field_audit.1, field_audit.2.1⟩, ?_,
    ⟨fun _ => witnessState 1, witness_equilibrium one_pos⟩,
    equilibrium_not_unique_NEGATIVE⟩
  intro z hz t
  have hd := equilibrium_derived_coordinates hz t
  exact ⟨hd.2.2.1, hd.2.2.2.2.2⟩

/-- **Strong headline (PARTIAL).** Strong implies base, the
strong predicate is non-vacuous at witness scale `1/2` with
that scale pinned by optimality, and the scale-one base
witness is not strong. Existence for general primitives and
derivation of the legs from maximisation are not part of this
headline. -/
theorem canonical_strong_joint_tuple_PARTIAL :
    (∀ z : ℕ → JointState (Fin 1) (Fin 1) (Fin 1),
      StrongJointEquilibrium witnessPrimitives z →
        JointEquilibrium witnessPrimitives z) ∧
      StrongJointEquilibrium witnessPrimitives
        (fun _ => witnessState (1 / 2)) ∧
      ¬ StrongJointEquilibrium witnessPrimitives
        (fun _ => witnessState 1) := by
  exact ⟨fun _ h => strong_to_base h, witness_strong_equilibrium,
    base_witness_not_strong_NEGATIVE.2⟩

/-- **NEGATIVE: original saving leg fails at the witness.**
The corrected successor leg holds at the witness state, while
the original leg `s = ∑ kappaS * x` reads `1/4 = 1/3` and
fails. Dropping the corrected form for the original form
breaks the date leg at the same model. -/
theorem original_s_leg_fails_witness_NEGATIVE :
    (1 - witnessPrimitives.delta) * (witnessState 1).K
        + (witnessState 1).s * (witnessState 1).Y
      = (∑ i, witnessPrimitives.beta i * (witnessState 1).x i)
        * ((1 - witnessPrimitives.delta) * (witnessState 1).K
          + (witnessState 1).div + (witnessState 1).retained)
    ∧ (witnessState 1).s
        ≠ ∑ i, (witnessState 1).kappaS i * (witnessState 1).x i := by
  constructor
  · simp only [witnessState, witnessPrimitives]
    norm_num
  · simp only [witnessState]
    norm_num

end CanonicalJointTuple

#print axioms CanonicalJointTuple.field_audit
#print axioms CanonicalJointTuple.equilibrium_derived_coordinates
#print axioms CanonicalJointTuple.kappa_ratio_derived
#print axioms CanonicalJointTuple.witness_equilibrium
#print axioms CanonicalJointTuple.witness_concrete
#print axioms CanonicalJointTuple.kappa_level_not_identified_NEGATIVE
#print axioms CanonicalJointTuple.equilibrium_not_unique_NEGATIVE
#print axioms CanonicalJointTuple.predicate_not_vacuous_or_universal
#print axioms CanonicalJointTuple.canonical_joint_tuple_PARTIAL
#print axioms CanonicalJointTuple.strong_to_base
#print axioms CanonicalJointTuple.strong_derived_coordinates
#print axioms CanonicalJointTuple.witness_strong_equilibrium
#print axioms CanonicalJointTuple.witness_strong_scale_unique
#print axioms CanonicalJointTuple.base_witness_not_strong_NEGATIVE
#print axioms CanonicalJointTuple.canonical_strong_joint_tuple_PARTIAL
#print axioms CanonicalJointTuple.original_s_leg_fails_witness_NEGATIVE
