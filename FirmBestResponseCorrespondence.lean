/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Shehzad Ahmed
-/
import OperatorBestResponseCorrespondence
import FirmOperatorJointOptimality
import FirmSupply

/-!
# Firm best-response correspondence (Stage 1620)

Roadmap Joint Endogenous Equilibrium 1617--1666, Stage 1620:
`FirmBestResponseCorrespondence`. Separate draft; not integrated into
the formal library and not published. Classified BRIDGE by the overlap
audit: the firm/operator correspondence already exists (Stage 1239),
joint firm-operator optimality already exists (Stage 1319), and
continuous production-set supply already exists (Stage 248). This file
redefines no state, choice tuple or correspondence. It only identifies
production, factor demand, dispatch, capacity/investment, replacement
and retained-earnings funding as coordinates read off those existing
objects, in one headline statement. Investment choice itself is
Stage 1637; price formation and market clearing are not here.

**Headline.** `firm_best_response_coordinates` composes, inside its
proof, `FirmOperatorJointOptimality.joint_pinned` (Stage 1319),
`OperatorBestResponseCorrespondence.supplyBR_characterisation`
(Stage 1239, applied to the jointly optimal dispatch at its own
capacity profile and price) and `FirmSupply.firm_supply_continuous`
(Stage 248). The dispatch regime (below price at capacity, above
price shut down, bounded between) is the characterisation read at the
joint tuple, not a restated correspondence. The continuous supply
`η` is the Stage 248 production-set object; no identification of `η`
with the Stage 1319 output coordinate is supplied or claimed, since
the two firm models share no common state in the base.

**Supplied vs derived.**

| Object | Status in this stage |
| --- | --- |
| Environment prices `e.p`, `e.q`, rent, wage; requirements `e.req`; shared inputs `e.X` | Supplied (Stage 1319 `Environment` fields) |
| Production parameters `e.A`, `e.α`, `e.γ`, fixed factors `e.K`, `e.L` | Supplied |
| Capacity-game data `e.M`, `e.c`, `e.u`, capacity price `e.capPrice` | Supplied |
| Stock/investment/depreciation paths `e.Kc`, `e.I`, `e.δw`, `e.δr`, `e.δo`, date `e.t`, and the stock law `hstock` | Supplied |
| Funding sources `e.savings`, `e.retained`, goods investment `e.invGoods` | Supplied; retained earnings enter as a funding source, not as a chosen distribution (Stage 1645) |
| Joint optimality `hjoint` of the tuple `ch` | Supplied hypothesis (construction is Stage 1319) |
| Production set `Y`, cost `Cost`, compactness/closedness/nonemptiness, strict concavity of profit on `Y` | Supplied (Stage 248 hypotheses) |
| Compute coordinate `ch.compute = Cstar … e.p`, output at `Cstar`, expenditure share `e.p * ch.compute = e.γ * ch.output`, marginal product `= e.p` | Derived (Stage 1319 `joint_pinned`) |
| Dispatch bounds and below/above-price regime at `ch.capacity`, `e.p` | Derived (Stage 1239 `supplyBR_characterisation` at the joint dispatch) |
| Factor demand `ch.inputs` cost-minimal and unique at equal cost, per operator | Derived (Stage 1319 `joint_pinned`) |
| Capacity corner-or-marginal-revenue dichotomy per operator | Derived (Stage 1319 `joint_pinned`) |
| Replacement `= required …`, stock preserved `e.Kc (e.t+1) = e.Kc e.t`, funding identity `e.invGoods + e.capPrice * ch.replacement = e.savings + e.retained` | Derived (Stage 1319 `joint_pinned`) |
| Continuous profit-maximising supply `η` on the price simplex, valued in `Y` | Derived (Stage 248 `firm_supply_continuous`) |
| Identification of `η` with `ch.output`; derivation of prices; household/issuance consistency; common fixed point | Not claimed; Stages 1637--1646 and 1647 |

**NEGATIVE.** `below_price_shutdown_not_best_response_NEGATIVE`: an
operator whose unit cost is below price with positive capacity cannot
be shut down in a supply best response, by the Stage 1239
characterisation. The correspondence does not contain the zero
dispatch in that regime, so a joint tuple cannot be assembled there
by shutting the cheap operator down.

**Non-vacuity.** `witness_concrete` reuses Stage 1319
`witness_joint`: a jointly optimal tuple exists at the witness
environment with compute `1`, output `2`, dispatch `(1, 0)`, capacity
`(2, 2)` and replacement `1`, so the joint-optimality hypothesis of
the headline is inhabited. The Stage 248 production-set hypotheses
remain supplied data and are not witnessed here.

**Status: PARTIAL (BRIDGE).** The coordinate identification is proved
as stated from the three named base theorems. This is not a new firm
correspondence, not an equilibrium existence theorem, and not the
joint fixed point: prices, retained-earnings choice, investment
demand at derived saving and clearing remain supplied or later-stage
objects exactly as tabled above.
-/

namespace FirmBestResponseCorrespondence

/-- **Headline (BRIDGE).** At a jointly optimal Stage 1319 tuple, the
firm coordinates are read off in one statement: compute and output
pinned at derived demand with the expenditure share and marginal
condition, dispatch in the Stage 1239 below/above-price regime at its
own capacity, factor demand cost-minimal per operator, capacity in
the corner-or-marginal-revenue dichotomy, replacement and funding
(including supplied retained earnings) identified, and a continuous
Stage 248 production-set supply existing alongside. No identification
between that supply and the output coordinate is claimed. -/
theorem firm_best_response_coordinates {J ι S : Type*}
    [Fintype J] [DecidableEq J] [Fintype ι] [Fintype S] [Nonempty S]
    (e : FirmOperatorJointOptimality.Environment J ι)
    (ch : FirmOperatorJointOptimality.Choice J ι)
    (hjoint : FirmOperatorJointOptimality.JointOptimal e ch)
    (hA : 0 < e.A) (hK : 0 < e.K) (hL : 0 < e.L)
    (hγ : 0 < e.γ) (hγ1 : e.γ < 1) (hp : 0 < e.p)
    (hq : ∀ k, 0 < e.q k)
    (hM : 0 < e.M) (hw : 0 < e.c + e.u)
    (hstock : ∀ s, e.Kc (s + 1)
      = (1 - (e.δw s + e.δr s + e.δo s)) * e.Kc s + e.I s)
    (Y : Set (S → ℝ)) (hYcmp : IsCompact Y) (hYcl : IsClosed Y)
    (hYne : Y.Nonempty)
    (Cost : (S → ℝ) → ℝ) (hCostcont : Continuous Cost)
    (hprofit_sc : ∀ p : GEOverlap.priceSimplex S,
        StrictConcaveOn ℝ Y
          (fun y => (∑ s, (p : S → ℝ) s * y s) - Cost y)) :
    ∃ η : GEOverlap.priceSimplex S → (S → ℝ), Continuous η ∧
      (∀ p, η p ∈ Y) ∧
      (∀ (p : GEOverlap.priceSimplex S), ∀ y ∈ Y,
        (∑ s, (p : S → ℝ) s * y s) - Cost y
          ≤ (∑ s, (p : S → ℝ) s * η p s) - Cost (η p)) ∧
      ch.compute
        = FirmOptimalComputeDemand.Cstar e.A e.α e.γ e.K e.L e.p ∧
      ch.output = ComputeAugmentedProduction.Y e.A e.α e.γ e.K e.L
        (FirmOptimalComputeDemand.Cstar e.A e.α e.γ e.K e.L e.p) ∧
      e.p * ch.compute = e.γ * ch.output ∧
      ComputeAugmentedProduction.rC e.A e.α e.γ e.K e.L ch.compute
        = e.p ∧
      (∀ j, (0 ≤ ch.dispatch j ∧ ch.dispatch j ≤ ch.capacity j) ∧
        (HeterogeneousComputeOperators.unitCostOp e.q e.req j < e.p →
          ch.dispatch j = ch.capacity j) ∧
        (e.p < HeterogeneousComputeOperators.unitCostOp e.q e.req j →
          ch.dispatch j = 0)) ∧
      (∀ (j : J) (Z : ι → ℝ),
        JointComputeFactorChoice.Feasible (e.req j) (ch.dispatch j) Z →
        (∑ k, e.q k * ch.inputs j k) ≤ ∑ k, e.q k * Z k ∧
        ((∑ k, e.q k * Z k) = ∑ k, e.q k * ch.inputs j k →
          Z = ch.inputs j)) ∧
      (∀ j : J,
        (ch.capacity j = 0 ∧ e.M ≤ (e.c + e.u) * ∑ i, ch.capacity i) ∨
        (0 < ch.capacity j ∧
          e.M * (∑ i ∈ Finset.univ.erase j, ch.capacity i)
            = (e.c + e.u) * (∑ i, ch.capacity i) ^ 2)) ∧
      ch.replacement
        = ComputeReplacementPolicy.required e.Kc e.δw e.δr e.δo e.t ∧
      e.Kc (e.t + 1) = e.Kc e.t ∧
      e.invGoods + e.capPrice * ch.replacement
        = e.savings + e.retained := by
  obtain ⟨η, hηcont, hηmem, hηmax⟩ :=
    FirmSupply.firm_supply_continuous Y hYcmp hYcl hYne Cost hCostcont
      hprofit_sc
  obtain ⟨hcompute, houtput, hexpend, hmarginal, -, -, -, hinputs,
    hcapacity, hreplacement, hstock', hfunding, -⟩ :=
    FirmOperatorJointOptimality.joint_pinned e ch hjoint hA hK hL hγ
      hγ1 hp hq hM hw hstock
  have hchar :=
    (OperatorBestResponseCorrespondence.supplyBR_characterisation
      e.q e.req ch.capacity e.p ch.dispatch).mp hjoint.dispatch_supply
  exact ⟨η, hηcont, hηmem, hηmax, hcompute, houtput, hexpend,
    hmarginal, fun j => ⟨hchar.1 j, (hchar.2 j).1, (hchar.2 j).2⟩,
    hinputs, hcapacity, hreplacement, hstock', hfunding⟩

/-- **NEGATIVE.** Below price with positive capacity, the zero dispatch
is not a supply best response: the Stage 1239 characterisation forces
that operator to run at capacity. -/
theorem below_price_shutdown_not_best_response_NEGATIVE {J ι : Type*}
    [Fintype J] [Fintype ι] [DecidableEq J]
    (q : ι → ℝ) (a : J → ι → ℝ) (cap : J → ℝ) (p : ℝ) (j : J)
    (hlt : HeterogeneousComputeOperators.unitCostOp q a j < p)
    (hcap : 0 < cap j) :
    (fun _ => (0 : ℝ)) ∉
      OperatorBestResponseCorrespondence.supplyBR q a cap p := by
  intro hmem
  have hrun :=
    ((OperatorBestResponseCorrespondence.supplyBR_characterisation
      q a cap p (fun _ => (0 : ℝ))).mp hmem).2 j |>.1 hlt
  have h0 : (0 : ℝ) = cap j := hrun
  linarith

/-- **Non-vacuity witness.** Stage 1319 `witness_joint` inhabits the
joint-optimality hypothesis at concrete coordinates: compute `1`,
output `2`, dispatch `(1, 0)`, capacity `(2, 2)`, replacement `1`. -/
theorem witness_concrete :
    ∃ ch : FirmOperatorJointOptimality.Choice (Fin 2) (Fin 1),
      FirmOperatorJointOptimality.JointOptimal
        FirmOperatorJointOptimality.witnessEnv ch ∧
      ch.compute = 1 ∧ ch.output = 2 ∧
      ch.dispatch = (fun j => if j = 0 then 1 else 0) ∧
      ch.capacity = (fun _ => 2) ∧ ch.replacement = 1 := by
  obtain ⟨ch, hjoint, hcompute, houtput, hdispatch, hcapacity,
    hreplacement, -, -, -, -, -⟩ :=
    FirmOperatorJointOptimality.witness_joint
  exact ⟨ch, hjoint, hcompute, houtput, hdispatch, hcapacity,
    hreplacement⟩

end FirmBestResponseCorrespondence

#print axioms FirmBestResponseCorrespondence.firm_best_response_coordinates
#print axioms FirmBestResponseCorrespondence.below_price_shutdown_not_best_response_NEGATIVE
#print axioms FirmBestResponseCorrespondence.witness_concrete
