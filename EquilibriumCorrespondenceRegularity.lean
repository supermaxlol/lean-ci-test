/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import OperatorBestResponseCorrespondence
import HouseholdBestResponseCorrespondence
import ContractGovernanceCorrespondence
import FixedPointTheorems.kakutani

/-!
# Equilibrium correspondence regularity (Stage 1325)

Milestone 2 of the closure programme (1322--1326). Stages 1239--1241
proved regularity leg by leg: dispatch and supply are nonempty,
convex-valued and closed-graph; firm demand, log household demand
and saving are singleton-valued with continuous selections on
truncated domains; the portfolio split is interval-valued with
sequential closed graph in returns; governance is finite-valued in
the discrete topology and is neither convex-valued nor continuous
in weights. Stage 1277 packaged the fixed-point toolkit. What no
stage had done is assemble these legs into the one correspondence
of the canonical economy, state exactly on which signal domain the
assembled object is regular, and mark where regularity stops.
That assembly, with its boundaries, is this stage.

The economic correspondence `economicBR par s` is the product, in
order, of Stage 1239 `dispatchBR` in the cost vector, Stage 1239
`supplyBR` in price, Stage 1239 `firmDemandBR` in price, Stage
1240 `householdDemandBR` in price and expenditure, Stage 1240
`portfolioBR` in the two returns, and Stage 1240 `savingBR` in
the gross return. The signal is `(costs, price, expenditure,
goods return, compute return, gross return)`; everything else --
requirements, capacities, dispatch demand, operator inputs, firm
and household parameters, portfolio funds, saving parameters --
is fixed in `CanonicalParameters`, because the base theorems prove
closed graph only in the signal variables named here: dispatch at
fixed feasible set (closed graph jointly in dispatch demand is
not in Stage 1239 and is not claimed here), supply at fixed unit
costs and capacities, portfolio at fixed funds, household at
fixed taste, saving at fixed curvature and patience.

Regularity holds on the truncated signal domain `SignalDomain`:
price, expenditure and gross return in supplied compact intervals
with positive floors, costs and the two portfolio returns
unrestricted. The floors are load-bearing, not decoration:
`regularity_boundaries` transports the zero-price blow-ups of
firm and household demand and the non-existence of a continuous
supply selection at a tie. The domain itself is not compact
(costs and returns are unbounded), so regularity of values does
not by itself give a fixed point: `kakutani_ready_of_supplied_identification`
states the exact extra content Stage 1326 must supply -- a
continuous identification of choices with signals landing in the
domain, and containment of values in a supplied compact convex
set -- and derives the fixed point from `kakutani_fixed_point`
(the theorem Stage 1277 wraps as `kakutani_interface`, cited
directly here; see the lineage note below) once those supplied
clauses are present.
The Gale--Nikaido--Debreu form is not used: the signal/choice
shape here is not a price/excess-demand shape, and forcing it
into that form before Stage 1326 identifies the two sides would
repeat the shape mismatch Stage 1277 records. One lineage only,
and it is not Stage 1277's: the correspondence imports reach
`ArrowDebreuGeneral`, which carries its own copy of the
`SetValuedGND` namespace, so importing Stage 1277
`FixedPointToolkit` -- which imports the canonical `SetValuedGND`
module -- fails with a duplicate `SetValuedGND.priceAdjust`.
This stage therefore cites `FixedPointTheorems.kakutani`
directly, the same pattern as Stage 1287, and proves the
product closed-graph assembly locally
(`closedGraph_prod_assembly`, Stage 1277's `closedGraph_prod`
statement) instead of importing the toolkit. `MaximumTheorem`
enters through Stage 1239's dispatch encoding.

Governance is deliberately not a factor of `economicBR`.
`governedBR` adjoins the Stage 1241 governance correspondence as
a separate factor so the failure can be stated on the assembled
object: the governed product can be empty at an empty menu even
when the economic factor is regular, the midpoint of two
reachable successor rules is not reachable (no fake convexity,
transported), and decisive amendment flips under arbitrarily
small weight movements. A Kakutani argument over the governed
product in a convexified rule space would prove existence for a
different institution; Stage 1326 must fix the rule within the
horizon or treat governance by the discrete methods of Stages
1230--1236 and 1287--1289.

Two further legs are excluded by name. The CRRA household
correspondence of Stage 1240 (`crraDemandBR`) has membership of
the explicit demand but no proved uniqueness, convexity or closed
graph, so it is not a factor here; its regularity is an open leg,
not a silent assumption. Strategic Nash and capacity-investment
best responses (Stage 1239 `strategic_identification`) are
membership characterisations, not correspondences with proved
closed graph in a signal, and are likewise excluded.

**Supplied:** every field of `SuppliedRegularity`, each named for
what it is -- non-negative capacities, attainable dispatch demand
(a feasible dispatch exists), firm and household parameter
restrictions, non-negative portfolio funds, positive saving
parameters, and the truncation floors and ceilings. In
`kakutani_ready_of_supplied_identification`, additionally the
compact convex container, the continuous signal identification
and value containment, all named `_supplied`. **Derived:** the
assembled correspondence, nonempty/convex/compact values on the
domain, closed graph on the domain subtype, the conditional
Kakutani fixed point, and the transported boundaries.

**Results.**

* `CanonicalParameters`, `Truncation`, `SuppliedRegularity`,
  `Signal`, `Choice`, `economicBR`, `SignalDomain`,
  `economicBR_on_domain`, `governedBR`: the assembled objects.
* `portfolio_closedGraph`: Stage 1240's sequential closed graph
  of the portfolio split, in graph form.
* `singleton_closedGraph_of_continuous`,
  `closedGraph_pullback`, `closedGraph_prod_assembly`: the
  assembly steps the product proof consumes, stated once.
* `economicBR_values_regular`: on the truncated domain every
  value is nonempty, convex and compact. Compactness of dispatch
  and supply values is derived here (closed value inside the
  compact feasible polytope, resp. the capacity box); the base
  stages stated closed graph and convexity, not compact values.
* `economicBR_domain_closedGraph`: the correspondence restricted
  to the domain subtype has closed graph, by
  `closedGraph_prod_assembly` over the six legs.
* `kakutani_ready_of_supplied_identification`: conditional fixed
  point, supplied clauses named.
* `governance_leg_regular`: the governance factor is finite,
  nonempty exactly under a decisive menu item, and closed in the
  discrete topology -- and that is all.
* NEGATIVE `governedBR_empty_menu`,
  `governance_no_fake_convexity_governed`,
  `governance_weights_flip`: governance destroys nonemptiness,
  convexity and continuity of the governed product.
* NEGATIVE `economicBR_empty_of_household_full_taste`,
  `economicBR_empty_of_dispatch_above_capacity`,
  `regularity_boundaries`: the taste restriction, attainable
  demand and the price floor are each load-bearing for the
  assembled correspondence, and no continuous supply selection
  exists at a tie.
* `witnessPar`, `witnessTruncation`, `witnessSignal`,
  `witness_supplied`, `witness_regular`: explicit non-vacuity --
  one operator, one input, unit capacities and demand, price,
  expenditure and returns all `1` inside the truncation, every
  supplied clause discharged, an explicit choice with household
  bundle `(1 / 2, 1 / 2)` and interior portfolio split `1 / 2`,
  and the conditional Kakutani statement instantiated at the
  constant identification (labelled as such; it is not an
  equilibrium).

**Built on.** Stage 1239 (`dispatchBR`, `supplyBR`,
`firmDemandBR`, `dispatchBR_properties`,
`dispatchBR_identification`, `supplyBR_properties`,
`firmDemandBR_singleton_continuous`, `supply_not_function`,
`demand_no_zero_price_extension`); Stage 1240
(`householdDemandBR`, `portfolioBR`, `savingBR`,
`householdDemandBR_singleton_continuous`, `portfolioBR_interval`,
`savingBR_continuous`, `demandBR_empty_full_taste`,
`household_demand_no_zero_price_extension`,
`demandBR_corner_artefact`); Stage 1241 (`RuleSpace`,
`governanceBR`, `midpointConstitution`,
`governanceBR_finite_closed`, `restricted_rule_regressions`,
`no_fake_convexity`, `governance_not_continuous`);
`FixedPointTheorems.kakutani` (`kakutani_fixed_point`, the
theorem Stage 1277 wraps as `kakutani_interface`; the toolkit
module itself is not imported, per the lineage note above). Selection names
appearing in base statements (`Cstar`, `goodsDemand`,
`computeDemand`, `savingShare`, `FeasibleDispatch`) are used
qualified, as the base stages state them.

**Status: PARTIAL.** Assembly and boundaries, not existence.
Regularity is proved for the economic product on the truncated
domain at fixed parameters; the identification of signals with
choices, containment, successor closure of the domain (Stage
1324) and existence from the characterised domain (Stage 1326)
remain supplied or open, as named. Integrated in the integrated library, compiled in the library; CI
compiles the integrated library.

**Not claimed.** Any equilibrium or existence theorem for the
canonical economy; regularity including governance, CRRA demand
or strategic best responses; closed graph jointly in dispatch
demand, capacities, requirements, funds, taste or saving
parameters; continuity of any selection of dispatch, supply or
portfolio; compactness of the signal domain; uniqueness;
anything at price zero, taste one, or unattainable demand; any
number about a real economy.
-/

noncomputable section

namespace EquilibriumCorrespondenceRegularity

open Filter Topology
open scoped BigOperators Topology

variable {J ι : Type*} [Fintype J] [Fintype ι] [DecidableEq J]
  [DecidableEq ι]

/-- Fixed parameters of the canonical-economy correspondence.
Each field on its own line with its own type. The signal
variables of the base theorems are not fields; they form
`Signal`. -/
structure CanonicalParameters (J ι : Type*) where
  requirements : J → ι → ℝ
  inputCapacities : ι → ℝ
  dispatchDemand : ℝ
  operatorInputs : ι → ℝ
  capacities : J → ℝ
  firmProductivity : ℝ
  firmAlpha : ℝ
  firmGamma : ℝ
  firmCapital : ℝ
  firmLabour : ℝ
  householdTheta : ℝ
  portfolioFunds : ℝ
  savingSigma : ℝ
  savingBeta : ℝ

/-- The supplied truncation of the signal domain: price,
expenditure and gross return in compact intervals. Costs and
portfolio returns are not truncated, because the base closed
graphs do not need it. -/
structure Truncation where
  priceFloor : ℝ
  priceCeiling : ℝ
  expenditureFloor : ℝ
  expenditureCeiling : ℝ
  returnFloor : ℝ
  returnCeiling : ℝ

/-- Every supplied regularity clause, named. None of these is
derived in this stage; the NEGATIVE results show the taste,
attainability and floor clauses cannot be dropped. -/
structure SuppliedRegularity (par : CanonicalParameters J ι)
    (trunc : Truncation) where
  capacities_nonneg : ∀ j, 0 ≤ par.capacities j
  dispatch_attainable_supplied :
    ∃ x, CostBasedComputeDispatch.FeasibleDispatch
      par.capacities par.requirements par.inputCapacities
      par.dispatchDemand x
  firm_productivity_pos : 0 < par.firmProductivity
  firm_capital_pos : 0 < par.firmCapital
  firm_labour_pos : 0 < par.firmLabour
  firm_gamma_pos : 0 < par.firmGamma
  firm_gamma_lt_one : par.firmGamma < 1
  household_theta_pos : 0 < par.householdTheta
  household_theta_lt_one : par.householdTheta < 1
  portfolio_funds_nonneg : 0 ≤ par.portfolioFunds
  saving_sigma_pos : 0 < par.savingSigma
  saving_beta_pos : 0 < par.savingBeta
  price_floor_pos : 0 < trunc.priceFloor
  price_floor_le_ceiling : trunc.priceFloor ≤ trunc.priceCeiling
  expenditure_floor_pos : 0 < trunc.expenditureFloor
  expenditure_floor_le_ceiling :
    trunc.expenditureFloor ≤ trunc.expenditureCeiling
  return_floor_pos : 0 < trunc.returnFloor
  return_floor_le_ceiling : trunc.returnFloor ≤ trunc.returnCeiling

/-- Signal: dispatch costs, price, expenditure, goods return,
compute return, gross return. -/
abbrev Signal (J : Type*) : Type _ :=
  (J → ℝ) × ℝ × ℝ × ℝ × ℝ × ℝ

/-- Choice: dispatch, supply, firm demand, household bundle,
portfolio split, saving share. -/
abbrev Choice (J : Type*) : Type _ :=
  (J → ℝ) × (J → ℝ) × ℝ × (ℝ × ℝ) × ℝ × ℝ

/-- The canonical-economy correspondence: the product of the
Stage 1239 operator/firm legs and the Stage 1240 household legs
at fixed parameters. Governance and CRRA demand are not factors;
see the module header for why, by name. -/
def economicBR (par : CanonicalParameters J ι) (s : Signal J) :
    Set (Choice J) :=
  OperatorBestResponseCorrespondence.dispatchBR s.1
      par.capacities par.requirements par.inputCapacities
      par.dispatchDemand ×ˢ
    OperatorBestResponseCorrespondence.supplyBR
      par.operatorInputs par.requirements par.capacities s.2.1 ×ˢ
    OperatorBestResponseCorrespondence.firmDemandBR
      par.firmProductivity par.firmAlpha par.firmGamma
      par.firmCapital par.firmLabour s.2.1 ×ˢ
    HouseholdBestResponseCorrespondence.householdDemandBR
      par.householdTheta s.2.1 s.2.2.1 ×ˢ
    HouseholdBestResponseCorrespondence.portfolioBR
      s.2.2.2.1 s.2.2.2.2.1 par.portfolioFunds ×ˢ
    HouseholdBestResponseCorrespondence.savingBR
      par.savingSigma par.savingBeta s.2.2.2.2.2

/-- The truncated signal domain. Not compact: costs and
portfolio returns are unrestricted. -/
def SignalDomain (trunc : Truncation) : Set (Signal J) :=
  Set.univ ×ˢ Set.Icc trunc.priceFloor trunc.priceCeiling ×ˢ
    Set.Icc trunc.expenditureFloor trunc.expenditureCeiling ×ˢ
    Set.univ ×ˢ Set.univ ×ˢ
    Set.Icc trunc.returnFloor trunc.returnCeiling

/-- The correspondence restricted to the domain subtype, the
form in which closed graph is proved and Kakutani consumes it. -/
def economicBR_on_domain (par : CanonicalParameters J ι)
    (trunc : Truncation) (s : SignalDomain (J := J) trunc) :
    Set (Choice J) :=
  economicBR par s.1

/-- The governed product: economic choices paired with successor
rules. Stated so its failure of regularity is a theorem about
the assembled object, not a remark. Holders `κ` are independent
of operators and inputs. -/
def governedBR (κ : Type*) [Fintype κ] [DecidableEq κ]
    (menu : Finset ComputeConstitutionalAmendments.Amendment)
    (accessMenu : Finset (Finset κ × Finset κ)) (w : κ → ℝ)
    (r : ContractGovernanceCorrespondence.RuleSpace κ)
    (par : CanonicalParameters J ι) (s : Signal J) :
    Set (Choice J ×
      ContractGovernanceCorrespondence.RuleSpace κ) :=
  economicBR par s ×ˢ
    ContractGovernanceCorrespondence.governanceBR
      menu accessMenu w r

#print axioms EquilibriumCorrespondenceRegularity.CanonicalParameters
#print axioms EquilibriumCorrespondenceRegularity.Truncation
#print axioms EquilibriumCorrespondenceRegularity.SuppliedRegularity
#print axioms EquilibriumCorrespondenceRegularity.Signal
#print axioms EquilibriumCorrespondenceRegularity.Choice
#print axioms EquilibriumCorrespondenceRegularity.economicBR
#print axioms EquilibriumCorrespondenceRegularity.SignalDomain
#print axioms EquilibriumCorrespondenceRegularity.economicBR_on_domain
#print axioms EquilibriumCorrespondenceRegularity.governedBR

/-- **Portfolio closed graph, graph form.** Stage 1240 proved
sequential closed graph of the portfolio split in the two
returns; this is the same content as a closed graph set, the
form product assembly consumes. -/
theorem portfolio_closedGraph (F : ℝ) (hF : 0 ≤ F) :
    IsClosed {pr : (ℝ × ℝ) × ℝ | pr.2 ∈
      HouseholdBestResponseCorrespondence.portfolioBR
        pr.1.1 pr.1.2 F} := by
  apply IsSeqClosed.isClosed
  intro u l hu hl
  have hseq :=
    (HouseholdBestResponseCorrespondence.portfolioBR_interval
      (Rg := l.1.1) (Rc := l.1.2) (F := F) (hF := hF)).2.2.2.2.2.1
  exact hseq (fun n => (u n).1.1) (fun n => (u n).1.2)
    (fun n => (u n).2) l.1.1 l.1.2 l.2
    (((continuous_fst.comp continuous_fst).tendsto l).comp hl)
    (((continuous_snd.comp continuous_fst).tendsto l).comp hl)
    (fun n => hu n)
    ((continuous_snd.tendsto l).comp hl)

#print axioms EquilibriumCorrespondenceRegularity.portfolio_closedGraph

/-- **Singleton legs have closed graph.** A continuous selection
carried as a singleton correspondence has closed graph. This is
how the firm, household and saving legs enter the product:
continuity on the truncated domain, not global continuity. -/
theorem singleton_closedGraph_of_continuous {X Y : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] [T2Space Y]
    (f : X → Y) (hf : Continuous f) :
    closedGraph (fun x => {f x}) := by
  show IsClosed {pr : X × Y | pr.2 ∈ ({f pr.1} : Set Y)}
  have heq : {pr : X × Y | pr.2 ∈ ({f pr.1} : Set Y)}
      = {pr : X × Y | pr.2 = f pr.1} := by
    ext pr
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
  rw [heq]
  exact isClosed_eq continuous_snd (hf.comp continuous_fst)

#print axioms EquilibriumCorrespondenceRegularity.singleton_closedGraph_of_continuous

/-- **Closed graph pulls back along continuous signal maps.**
Each leg of the product is a base correspondence composed with
a continuous projection of the signal. -/
theorem closedGraph_pullback {X Y Z : Type*}
    [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace Z] (Φ : Y → Set Z) (g : X → Y)
    (hg : Continuous g) (hΦ : closedGraph Φ) :
    closedGraph (fun x => Φ (g x)) := by
  show IsClosed {pr : X × Z | pr.2 ∈ Φ (g pr.1)}
  exact IsClosed.preimage
    ((hg.comp continuous_fst).prodMk continuous_snd) hΦ

#print axioms EquilibriumCorrespondenceRegularity.closedGraph_pullback

/-- **Closed-graph assembly: products.** The product
correspondence `x ↦ Φ x ×ˢ Ψ x` of two closed-graph
correspondences has closed graph. This is Stage 1277's
`closedGraph_prod` statement, proved here because the toolkit
module cannot be imported alongside the correspondence chain
(duplicate `SetValuedGND.priceAdjust` lineage; see header). -/
theorem closedGraph_prod_assembly {X V W : Type*}
    [TopologicalSpace X] [TopologicalSpace V]
    [TopologicalSpace W] (Φ : X → Set V) (Ψ : X → Set W)
    (hΦ : closedGraph Φ) (hΨ : closedGraph Ψ) :
    closedGraph (fun x => Φ x ×ˢ Ψ x) := by
  have h1 : IsClosed {z : X × (V × W) | z.2.1 ∈ Φ z.1} :=
    IsClosed.preimage
      (continuous_fst.prodMk (continuous_fst.comp continuous_snd)) hΦ
  have h2 : IsClosed {z : X × (V × W) | z.2.2 ∈ Ψ z.1} :=
    IsClosed.preimage
      (continuous_fst.prodMk (continuous_snd.comp continuous_snd)) hΨ
  have heq : {z : X × (V × W) | z.2 ∈ Φ z.1 ×ˢ Ψ z.1}
      = {z : X × (V × W) | z.2.1 ∈ Φ z.1}
        ∩ {z : X × (V × W) | z.2.2 ∈ Ψ z.1} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_prod]
  show IsClosed {z : X × (V × W) | z.2 ∈ Φ z.1 ×ˢ Ψ z.1}
  rw [heq]
  exact h1.inter h2

#print axioms EquilibriumCorrespondenceRegularity.closedGraph_prod_assembly

omit [DecidableEq ι] in
/-- **Values on the truncated domain are nonempty, convex and
compact.** Leg by leg from Stages 1239--1240; compactness of
the dispatch and supply values is derived here from closed
values inside compact containers, and the singleton legs are
compact, convex and nonempty by their singleton forms on the
domain. -/
theorem economicBR_values_regular (par : CanonicalParameters J ι)
    (trunc : Truncation) (h : SuppliedRegularity par trunc)
    (s : Signal J) (hs : s ∈ SignalDomain (J := J) trunc) :
    (economicBR par s).Nonempty ∧
    Convex ℝ (economicBR par s) ∧
    IsCompact (economicBR par s) := by
  have hp : s.2.1 ∈ Set.Icc trunc.priceFloor trunc.priceCeiling :=
    hs.2.1
  have he : s.2.2.1 ∈
      Set.Icc trunc.expenditureFloor trunc.expenditureCeiling :=
    hs.2.2.1
  have hepos : 0 < s.2.2.1 :=
    lt_of_lt_of_le h.expenditure_floor_pos he.1
  have hdisp := OperatorBestResponseCorrespondence.dispatchBR_properties
    (c := s.1) (cap := par.capacities) (a := par.requirements)
    (X := par.inputCapacities) (D := par.dispatchDemand)
    (_hcap := h.capacities_nonneg)
    (hne := h.dispatch_attainable_supplied)
  have hdisp_compact : IsCompact
      (OperatorBestResponseCorrespondence.dispatchBR s.1
        par.capacities par.requirements par.inputCapacities
        par.dispatchDemand) := by
    apply hdisp.2.2.2.of_isClosed_subset
    · exact IsClosed.preimage
        (f := fun x : J → ℝ => (s.1, x))
        (continuous_const.prodMk continuous_id) hdisp.2.2.1
    · intro x hx
      exact ((OperatorBestResponseCorrespondence.dispatchBR_identification
        (c := s.1) (cap := par.capacities) (a := par.requirements)
        (X := par.inputCapacities) (D := par.dispatchDemand)).1 x).mp
        hx |>.1
  have hsup := OperatorBestResponseCorrespondence.supplyBR_properties
    (q := par.operatorInputs) (a := par.requirements)
    (cap := par.capacities) (hcap := h.capacities_nonneg)
  have hsup_compact : IsCompact
      (OperatorBestResponseCorrespondence.supplyBR
        par.operatorInputs par.requirements par.capacities s.2.1) := by
    apply (isCompact_univ_pi
      (fun j => isCompact_Icc (a := (0 : ℝ))
        (b := par.capacities j))).of_isClosed_subset
    · exact IsClosed.preimage
        (f := fun x : J → ℝ => (s.2.1, x))
        (continuous_const.prodMk continuous_id) hsup.2.2.1
    · intro x hx j _
      exact hx.1 j
  have hfirm := OperatorBestResponseCorrespondence.firmDemandBR_singleton_continuous
    (A := par.firmProductivity) (α := par.firmAlpha)
    (γ := par.firmGamma) (K := par.firmCapital)
    (L := par.firmLabour) (rent := 0) (wage := 0)
    (pmin := trunc.priceFloor) (pmax := trunc.priceCeiling)
    (hA := h.firm_productivity_pos) (hK := h.firm_capital_pos)
    (hL := h.firm_labour_pos) (hγ := h.firm_gamma_pos)
    (hγ1 := h.firm_gamma_lt_one) (hpmin := h.price_floor_pos)
  have hfirm_eq := hfirm.1 s.2.1 hp
  have hhouse :
      (∀ (p e : ℝ), p ∈ Set.Icc trunc.priceFloor trunc.priceCeiling → 0 < e →
        HouseholdBestResponseCorrespondence.householdDemandBR
            par.householdTheta p e =
          {(HouseholdComputeDemand.goodsDemand par.householdTheta e,
            HouseholdComputeDemand.computeDemand
              par.householdTheta p e)} ∧
          HouseholdComputeDemand.goodsDemand par.householdTheta e +
              p * HouseholdComputeDemand.computeDemand
                par.householdTheta p e = e ∧
            p * HouseholdComputeDemand.computeDemand
                par.householdTheta p e = par.householdTheta * e) ∧
      ContinuousOn
        (fun pe : ℝ × ℝ =>
          (HouseholdComputeDemand.goodsDemand par.householdTheta pe.2,
            HouseholdComputeDemand.computeDemand
              par.householdTheta pe.1 pe.2))
        (Set.Icc trunc.priceFloor trunc.priceCeiling ×ˢ Set.Ioi 0) :=
    let hfull :=
      HouseholdBestResponseCorrespondence.householdDemandBR_singleton_continuous.{0}
        (θ := par.householdTheta) (pmin := trunc.priceFloor)
        (pmax := trunc.priceCeiling) (hθ0 := h.household_theta_pos)
        (hθ1 := h.household_theta_lt_one)
        (hpmin := h.price_floor_pos)
    ⟨hfull.1, hfull.2.1⟩
  have hhouse_eq := (hhouse.1 s.2.1 s.2.2.1 hp hepos).1
  have hport := HouseholdBestResponseCorrespondence.portfolioBR_interval
    (Rg := s.2.2.2.1) (Rc := s.2.2.2.2.1)
    (F := par.portfolioFunds) (hF := h.portfolio_funds_nonneg)
  have hport_compact : IsCompact
      (HouseholdBestResponseCorrespondence.portfolioBR
        s.2.2.2.1 s.2.2.2.2.1 par.portfolioFunds) := by
    apply isCompact_Icc.of_isClosed_subset
    · exact IsClosed.preimage
        (f := fun x : ℝ => ((s.2.2.2.1, s.2.2.2.2.1), x))
        (continuous_const.prodMk continuous_id)
        (portfolio_closedGraph (F := par.portfolioFunds)
          (hF := h.portfolio_funds_nonneg))
    · intro x hx
      exact ⟨hx.1, hx.2.1⟩
  have hsaving := HouseholdBestResponseCorrespondence.savingBR_continuous
    (σ := par.savingSigma) (β := par.savingBeta)
    (Rmin := trunc.returnFloor) (hσ := h.saving_sigma_pos)
    (hβ := h.saving_beta_pos) (hRmin := h.return_floor_pos)
  have hsaving_eq := hsaving.2.1 s.2.2.2.2.2
  have hfirm_ne : (OperatorBestResponseCorrespondence.firmDemandBR
        par.firmProductivity par.firmAlpha par.firmGamma
        par.firmCapital par.firmLabour s.2.1).Nonempty := by
    rw [hfirm_eq]
    exact Set.singleton_nonempty _
  have hfirm_cvx : Convex ℝ
      (OperatorBestResponseCorrespondence.firmDemandBR
        par.firmProductivity par.firmAlpha par.firmGamma
        par.firmCapital par.firmLabour s.2.1) := by
    rw [hfirm_eq]
    exact convex_singleton _
  have hfirm_cmp : IsCompact
      (OperatorBestResponseCorrespondence.firmDemandBR
        par.firmProductivity par.firmAlpha par.firmGamma
        par.firmCapital par.firmLabour s.2.1) := by
    rw [hfirm_eq]
    exact isCompact_singleton
  have hhouse_ne :
      (HouseholdBestResponseCorrespondence.householdDemandBR
        par.householdTheta s.2.1 s.2.2.1).Nonempty := by
    rw [hhouse_eq]
    exact Set.singleton_nonempty _
  have hhouse_cvx : Convex ℝ
      (HouseholdBestResponseCorrespondence.householdDemandBR
        par.householdTheta s.2.1 s.2.2.1) := by
    rw [hhouse_eq]
    exact convex_singleton _
  have hhouse_cmp : IsCompact
      (HouseholdBestResponseCorrespondence.householdDemandBR
        par.householdTheta s.2.1 s.2.2.1) := by
    rw [hhouse_eq]
    exact isCompact_singleton
  have hsaving_ne :
      (HouseholdBestResponseCorrespondence.savingBR
        par.savingSigma par.savingBeta s.2.2.2.2.2).Nonempty := by
    rw [hsaving_eq]
    exact Set.singleton_nonempty _
  have hsaving_cvx : Convex ℝ
      (HouseholdBestResponseCorrespondence.savingBR
        par.savingSigma par.savingBeta s.2.2.2.2.2) := by
    rw [hsaving_eq]
    exact convex_singleton _
  have hsaving_cmp : IsCompact
      (HouseholdBestResponseCorrespondence.savingBR
        par.savingSigma par.savingBeta s.2.2.2.2.2) := by
    rw [hsaving_eq]
    exact isCompact_singleton
  refine ⟨?_, ?_, ?_⟩
  · exact hdisp.1.prod ((hsup.1 s.2.1).prod
      (hfirm_ne.prod (hhouse_ne.prod
        (hport.2.2.2.1.prod hsaving_ne))))
  · exact hdisp.2.1.prod ((hsup.2.1 s.2.1).prod
      (hfirm_cvx.prod (hhouse_cvx.prod
        (hport.2.2.2.2.1.prod hsaving_cvx))))
  · exact hdisp_compact.prod (hsup_compact.prod
      (hfirm_cmp.prod (hhouse_cmp.prod
        (hport_compact.prod hsaving_cmp))))

#print axioms EquilibriumCorrespondenceRegularity.economicBR_values_regular

omit [DecidableEq ι] in
/-- **Closed graph on the truncated domain.** The six legs have
closed graph as functions of the domain subtype -- dispatch,
supply and portfolio by pullback of the base closed graphs,
firm, household and saving as singleton correspondences of
selections continuous on the truncation -- and
`closedGraph_prod_assembly` assembles them. No closed graph off the
domain is claimed: at price zero the singleton legs blow up
(`regularity_boundaries`). -/
theorem economicBR_domain_closedGraph
    (par : CanonicalParameters J ι) (trunc : Truncation)
    (h : SuppliedRegularity par trunc) :
    closedGraph (economicBR_on_domain par trunc) := by
  have hprice_cont : Continuous
      (fun s : SignalDomain (J := J) trunc => s.1.2.1) :=
    continuous_fst.comp
      (continuous_snd.comp continuous_subtype_val)
  have hexp_cont : Continuous
      (fun s : SignalDomain (J := J) trunc => s.1.2.2.1) :=
    continuous_fst.comp (continuous_snd.comp
      (continuous_snd.comp continuous_subtype_val))
  have hreturn_cont : Continuous
      (fun s : SignalDomain (J := J) trunc => s.1.2.2.2.2.2) :=
    continuous_snd.comp (continuous_snd.comp
      (continuous_snd.comp (continuous_snd.comp
        (continuous_snd.comp continuous_subtype_val))))
  have hdisp : closedGraph
      (fun s : SignalDomain (J := J) trunc =>
        OperatorBestResponseCorrespondence.dispatchBR s.1.1
          par.capacities par.requirements par.inputCapacities
          par.dispatchDemand) := by
    apply closedGraph_pullback
      (Φ := fun c : J → ℝ =>
        OperatorBestResponseCorrespondence.dispatchBR c
          par.capacities par.requirements par.inputCapacities
          par.dispatchDemand)
      (g := fun s : SignalDomain (J := J) trunc => s.1.1)
    · exact continuous_fst.comp continuous_subtype_val
    · exact (OperatorBestResponseCorrespondence.dispatchBR_properties
        (c := fun _ => (0 : ℝ)) (cap := par.capacities)
        (a := par.requirements) (X := par.inputCapacities)
        (D := par.dispatchDemand)
        (_hcap := h.capacities_nonneg)
        (hne := h.dispatch_attainable_supplied)).2.2.1
  have hsup : closedGraph
      (fun s : SignalDomain (J := J) trunc =>
        OperatorBestResponseCorrespondence.supplyBR
          par.operatorInputs par.requirements par.capacities
          s.1.2.1) := by
    apply closedGraph_pullback
      (Φ := fun p : ℝ =>
        OperatorBestResponseCorrespondence.supplyBR
          par.operatorInputs par.requirements par.capacities p)
      (g := fun s : SignalDomain (J := J) trunc => s.1.2.1)
    · exact hprice_cont
    · exact (OperatorBestResponseCorrespondence.supplyBR_properties
        (q := par.operatorInputs) (a := par.requirements)
        (cap := par.capacities)
        (hcap := h.capacities_nonneg)).2.2.1
  have hfirm_base := OperatorBestResponseCorrespondence.firmDemandBR_singleton_continuous
    (A := par.firmProductivity) (α := par.firmAlpha)
    (γ := par.firmGamma) (K := par.firmCapital)
    (L := par.firmLabour) (rent := 0) (wage := 0)
    (pmin := trunc.priceFloor) (pmax := trunc.priceCeiling)
    (hA := h.firm_productivity_pos) (hK := h.firm_capital_pos)
    (hL := h.firm_labour_pos) (hγ := h.firm_gamma_pos)
    (hγ1 := h.firm_gamma_lt_one) (hpmin := h.price_floor_pos)
  have hfirm : closedGraph
      (fun s : SignalDomain (J := J) trunc =>
        OperatorBestResponseCorrespondence.firmDemandBR
          par.firmProductivity par.firmAlpha par.firmGamma
          par.firmCapital par.firmLabour s.1.2.1) := by
    have heq : (fun s : SignalDomain (J := J) trunc =>
          OperatorBestResponseCorrespondence.firmDemandBR
            par.firmProductivity par.firmAlpha par.firmGamma
            par.firmCapital par.firmLabour s.1.2.1)
        = (fun s : SignalDomain (J := J) trunc =>
          {FirmOptimalComputeDemand.Cstar par.firmProductivity
            par.firmAlpha par.firmGamma par.firmCapital
            par.firmLabour s.1.2.1}) := by
      funext s
      exact hfirm_base.1 s.1.2.1 s.2.2.1
    rw [heq]
    apply singleton_closedGraph_of_continuous
    exact ((continuousOn_iff_continuous_domRestrict).mp
      hfirm_base.2.1).comp
      (Continuous.subtype_mk hprice_cont
        (fun s : SignalDomain (J := J) trunc => s.2.2.1))
  have hhouse_base :
      (∀ (p e : ℝ), p ∈ Set.Icc trunc.priceFloor trunc.priceCeiling → 0 < e →
        HouseholdBestResponseCorrespondence.householdDemandBR
            par.householdTheta p e =
          {(HouseholdComputeDemand.goodsDemand par.householdTheta e,
            HouseholdComputeDemand.computeDemand
              par.householdTheta p e)} ∧
          HouseholdComputeDemand.goodsDemand par.householdTheta e +
              p * HouseholdComputeDemand.computeDemand
                par.householdTheta p e = e ∧
            p * HouseholdComputeDemand.computeDemand
                par.householdTheta p e = par.householdTheta * e) ∧
      ContinuousOn
        (fun pe : ℝ × ℝ =>
          (HouseholdComputeDemand.goodsDemand par.householdTheta pe.2,
            HouseholdComputeDemand.computeDemand
              par.householdTheta pe.1 pe.2))
        (Set.Icc trunc.priceFloor trunc.priceCeiling ×ˢ Set.Ioi 0) :=
    let hfull :=
      HouseholdBestResponseCorrespondence.householdDemandBR_singleton_continuous.{0}
        (θ := par.householdTheta) (pmin := trunc.priceFloor)
        (pmax := trunc.priceCeiling) (hθ0 := h.household_theta_pos)
        (hθ1 := h.household_theta_lt_one)
        (hpmin := h.price_floor_pos)
    ⟨hfull.1, hfull.2.1⟩
  have hhouse : closedGraph
      (fun s : SignalDomain (J := J) trunc =>
        HouseholdBestResponseCorrespondence.householdDemandBR
          par.householdTheta s.1.2.1 s.1.2.2.1) := by
    have heq : (fun s : SignalDomain (J := J) trunc =>
          HouseholdBestResponseCorrespondence.householdDemandBR
            par.householdTheta s.1.2.1 s.1.2.2.1)
        = (fun s : SignalDomain (J := J) trunc =>
          {(HouseholdComputeDemand.goodsDemand
              par.householdTheta s.1.2.2.1,
            HouseholdComputeDemand.computeDemand
              par.householdTheta s.1.2.1 s.1.2.2.1)}) := by
      funext s
      exact (hhouse_base.1 s.1.2.1 s.1.2.2.1 s.2.2.1
        (lt_of_lt_of_le h.expenditure_floor_pos s.2.2.2.1.1)).1
    rw [heq]
    apply singleton_closedGraph_of_continuous
    exact ((continuousOn_iff_continuous_domRestrict).mp
      hhouse_base.2).comp
      (Continuous.subtype_mk (hprice_cont.prodMk hexp_cont)
        (fun s : SignalDomain (J := J) trunc =>
          ⟨s.2.2.1, lt_of_lt_of_le h.expenditure_floor_pos
            s.2.2.2.1.1⟩))
  have hport : closedGraph
      (fun s : SignalDomain (J := J) trunc =>
        HouseholdBestResponseCorrespondence.portfolioBR
          s.1.2.2.2.1 s.1.2.2.2.2.1 par.portfolioFunds) := by
    apply closedGraph_pullback
      (Φ := fun pr : ℝ × ℝ =>
        HouseholdBestResponseCorrespondence.portfolioBR
          pr.1 pr.2 par.portfolioFunds)
      (g := fun s : SignalDomain (J := J) trunc =>
        (s.1.2.2.2.1, s.1.2.2.2.2.1))
    · exact (continuous_fst.comp (continuous_snd.comp
          (continuous_snd.comp
            (continuous_snd.comp continuous_subtype_val)))).prodMk
        (continuous_fst.comp (continuous_snd.comp
          (continuous_snd.comp (continuous_snd.comp
            (continuous_snd.comp continuous_subtype_val)))))
    · exact portfolio_closedGraph (F := par.portfolioFunds)
        (hF := h.portfolio_funds_nonneg)
  have hsaving_base := HouseholdBestResponseCorrespondence.savingBR_continuous
    (σ := par.savingSigma) (β := par.savingBeta)
    (Rmin := trunc.returnFloor) (hσ := h.saving_sigma_pos)
    (hβ := h.saving_beta_pos) (hRmin := h.return_floor_pos)
  have hsaving : closedGraph
      (fun s : SignalDomain (J := J) trunc =>
        HouseholdBestResponseCorrespondence.savingBR
          par.savingSigma par.savingBeta s.1.2.2.2.2.2) := by
    have heq : (fun s : SignalDomain (J := J) trunc =>
          HouseholdBestResponseCorrespondence.savingBR
            par.savingSigma par.savingBeta s.1.2.2.2.2.2)
        = (fun s : SignalDomain (J := J) trunc =>
          {CRRAComputeHouseholds.savingShare par.savingSigma
            par.savingBeta s.1.2.2.2.2.2}) := by
      funext s
      exact hsaving_base.2.1 s.1.2.2.2.2.2
    rw [heq]
    apply singleton_closedGraph_of_continuous
    exact ((continuousOn_iff_continuous_domRestrict).mp
      hsaving_base.1).comp
      (Continuous.subtype_mk hreturn_cont
        (fun s : SignalDomain (J := J) trunc => s.2.2.2.2.2.2.1))
  show closedGraph (fun s : SignalDomain (J := J) trunc =>
    OperatorBestResponseCorrespondence.dispatchBR s.1.1
        par.capacities par.requirements par.inputCapacities
        par.dispatchDemand ×ˢ
      OperatorBestResponseCorrespondence.supplyBR
        par.operatorInputs par.requirements par.capacities
        s.1.2.1 ×ˢ
      OperatorBestResponseCorrespondence.firmDemandBR
        par.firmProductivity par.firmAlpha par.firmGamma
        par.firmCapital par.firmLabour s.1.2.1 ×ˢ
      HouseholdBestResponseCorrespondence.householdDemandBR
        par.householdTheta s.1.2.1 s.1.2.2.1 ×ˢ
      HouseholdBestResponseCorrespondence.portfolioBR
        s.1.2.2.2.1 s.1.2.2.2.2.1 par.portfolioFunds ×ˢ
      HouseholdBestResponseCorrespondence.savingBR
        par.savingSigma par.savingBeta s.1.2.2.2.2.2)
  exact closedGraph_prod_assembly _ _ hdisp
    (closedGraph_prod_assembly _ _ hsup
      (closedGraph_prod_assembly _ _ hfirm
        (closedGraph_prod_assembly _ _ hhouse
          (closedGraph_prod_assembly _ _ hport
            hsaving))))

#print axioms EquilibriumCorrespondenceRegularity.economicBR_domain_closedGraph

omit [DecidableEq ι] in
/-- **Kakutani readiness, supplied clauses named.** Regularity
alone is not a fixed point: signals are not choices and the
domain is not compact. Given a supplied compact convex container
of choices, a supplied continuous identification of choices with
signals landing in the truncated domain, and supplied containment
of values in the container, `kakutani_fixed_point` gives a
choice that is a best response to its own identified
signal. Deriving the identification and containment from the
economy is Stage 1326's work, not assumed here. -/
theorem kakutani_ready_of_supplied_identification
    (par : CanonicalParameters J ι) (trunc : Truncation)
    (h : SuppliedRegularity par trunc) (K : Set (Choice J))
    (hKcvx : Convex ℝ K) (hKcmp : IsCompact K)
    (hKne : K.Nonempty) (signalOf : Choice J → Signal J)
    (hsignal_continuous_supplied : Continuous signalOf)
    (hsignal_domain_supplied :
      ∀ x ∈ K, signalOf x ∈ SignalDomain (J := J) trunc)
    (hcontained_supplied :
      ∀ x : K, economicBR par (signalOf x.1) ⊆ K) :
    ∃ x : K, x.1 ∈ economicBR par (signalOf x.1) := by
  have hcg : closedGraph
      (fun x : K => economicBR par (signalOf x.1)) := by
    apply closedGraph_pullback
      (Φ := economicBR_on_domain par trunc)
      (g := fun x : K =>
        (⟨signalOf x.1,
          hsignal_domain_supplied x.1 x.2⟩ :
          SignalDomain (J := J) trunc))
    · exact Continuous.subtype_mk
        (hsignal_continuous_supplied.comp continuous_subtype_val)
        (fun x : K => hsignal_domain_supplied x.1 x.2)
    · exact economicBR_domain_closedGraph par trunc h
  have hval : ∀ x : K, economicBR par (signalOf x.1) ⊆ K ∧
      Convex ℝ (economicBR par (signalOf x.1)) ∧
      (economicBR par (signalOf x.1)).Nonempty := by
    intro x
    have hreg := economicBR_values_regular par trunc h
      (signalOf x.1) (hsignal_domain_supplied x.1 x.2)
    exact ⟨hcontained_supplied x, hreg.2.1, hreg.1⟩
  exact kakutani_fixed_point K hKcvx hKcmp hKne
    (fun x : K => economicBR par (signalOf x.1)) hcg hval

#print axioms EquilibriumCorrespondenceRegularity.kakutani_ready_of_supplied_identification

/-- **The governance leg, exactly as regular as it is.** Finite
values, nonempty exactly when a menu item has a decisive
coalition, closed in the discrete topology on rule space. No
Euclidean closed graph, convexity or continuity is stated,
because none holds (`governance_no_fake_convexity_governed`,
`governance_weights_flip`). -/
theorem governance_leg_regular (κ : Type*) [Fintype κ]
    [DecidableEq κ]
    (menu : Finset ComputeConstitutionalAmendments.Amendment)
    (accessMenu : Finset (Finset κ × Finset κ)) (w : κ → ℝ)
    (r : ContractGovernanceCorrespondence.RuleSpace κ)
    (hw : ∀ i, 0 ≤ w i) :
    (ContractGovernanceCorrespondence.governanceBR
      menu accessMenu w r).Finite ∧
    ((ContractGovernanceCorrespondence.governanceBR
        menu accessMenu w r).Nonempty ↔
      (∃ a ∈ menu, ∃ S : Finset κ,
        ComputeConstitutionalAmendments.Amends w r.1 a S) ∨
      (∃ p ∈ accessMenu, ∃ S : Finset κ,
        ComputeParticipationAccessGovernance.AdmitsVote
          w r.2 S)) ∧
    IsClosed[⊥] (ContractGovernanceCorrespondence.governanceBR
      menu accessMenu w r) := by
  have hgov := ContractGovernanceCorrespondence.governanceBR_finite_closed
    (menu := menu) (accessMenu := accessMenu) (w := w) (r := r)
    (hw := hw)
  exact ⟨hgov.1, hgov.2.1, hgov.2.2.1⟩

#print axioms EquilibriumCorrespondenceRegularity.governance_leg_regular

omit [DecidableEq J] [DecidableEq ι] in
/-- **NEGATIVE: an empty governance menu empties the governed
product.** However regular the economic factor, adjoining
governance with no decisive menu item destroys nonemptiness.
Nonemptiness of the governed correspondence is agenda power,
supplied, not derived. -/
theorem governedBR_empty_menu (κ : Type*) [Fintype κ]
    [DecidableEq κ] (w : κ → ℝ)
    (r : ContractGovernanceCorrespondence.RuleSpace κ)
    (par : CanonicalParameters J ι) (s : Signal J) :
    governedBR κ ∅ ∅ w r par s = ∅ := by
  apply Set.eq_empty_iff_forall_notMem.mpr
  intro z hz
  have hgov : z.2 ∈
      ContractGovernanceCorrespondence.governanceBR ∅ ∅ w r :=
    hz.2
  rw [(ContractGovernanceCorrespondence.restricted_rule_regressions
    (ι := κ)).1 w r] at hgov
  exact hgov

#print axioms EquilibriumCorrespondenceRegularity.governedBR_empty_menu

omit [DecidableEq J] [DecidableEq ι] in
/-- **NEGATIVE: no fake convexity of the governed product.**
Stage 1241's exhibit transported to the assembled object: two
endpoint constitutions are reachable successor rules alongside
any economic choice, their midpoint constitution is reachable
alongside none, and the decisive-coalition families at the
endpoints and midpoint differ as stated. Convexifying the rule
space proves existence for a different institution. -/
theorem governance_no_fake_convexity_governed
    (par : CanonicalParameters J ι) (s : Signal J) :
    ∃ (c₁ c₂ : ComputeConstitutionalAmendments.Constitution)
        (w : Fin 3 → ℝ) (S T : Finset (Fin 3)),
      VotingPower.Decisive w c₁.quota S ∧
      ¬ VotingPower.Decisive w
          (ContractGovernanceCorrespondence.midpointConstitution
            c₁ c₂).quota S ∧
      VotingPower.Decisive w
          (ContractGovernanceCorrespondence.midpointConstitution
            c₁ c₂).quota T ∧
      ¬ VotingPower.Decisive w c₂.quota T ∧
      (∀ (menu : Finset
            ComputeConstitutionalAmendments.Amendment)
          (accessMenu : Finset (Finset (Fin 3) × Finset (Fin 3)))
          (r : ContractGovernanceCorrespondence.RuleSpace (Fin 3))
          (a₁ a₂ : ComputeConstitutionalAmendments.Amendment),
        a₁ ∈ menu → a₂ ∈ menu →
          ComputeConstitutionalAmendments.applyAmendment r.1 a₁
              = c₁ →
            ComputeConstitutionalAmendments.applyAmendment r.1 a₂
                = c₂ →
              (∀ a ∈ menu,
                ComputeConstitutionalAmendments.applyAmendment r.1 a
                    = c₁ ∨
                  ComputeConstitutionalAmendments.applyAmendment
                      r.1 a = c₂) →
                (∀ U : Finset (Fin 3),
                  ComputeConstitutionalAmendments.Amends w r.1 a₁ U) →
                  (∀ U : Finset (Fin 3),
                    ComputeConstitutionalAmendments.Amends w r.1
                      a₂ U) →
                    (∀ y ∈ economicBR par s,
                      (y, (c₁, r.2)) ∈
                        governedBR (Fin 3) menu accessMenu w r
                          par s) ∧
                    (∀ y ∈ economicBR par s,
                      (y, (c₂, r.2)) ∈
                        governedBR (Fin 3) menu accessMenu w r
                          par s) ∧
                    (∀ y : Choice J,
                      (y, (ContractGovernanceCorrespondence.midpointConstitution
                          c₁ c₂, r.2)) ∉
                        governedBR (Fin 3) menu accessMenu w r
                          par s)) := by
  obtain ⟨c₁, c₂, w, S, T, h1, h2, h3, h4, hlast⟩ :=
    ContractGovernanceCorrespondence.no_fake_convexity
  refine ⟨c₁, c₂, w, S, T, h1, h2, h3, h4,
    fun menu accessMenu r a₁ a₂ ha₁ ha₂ h₁ h₂ hmenu hA₁ hA₂ => ?_⟩
  obtain ⟨hg₁, hg₂, hgmid⟩ :=
    hlast menu accessMenu r a₁ a₂ ha₁ ha₂ h₁ h₂ hmenu hA₁ hA₂
  exact ⟨fun y hy => ⟨hy, hg₁⟩, fun y hy => ⟨hy, hg₂⟩,
    fun y hy => hgmid hy.2⟩

#print axioms EquilibriumCorrespondenceRegularity.governance_no_fake_convexity_governed

/-- **NEGATIVE: governance flips under arbitrarily small weight
movements.** Stage 1241's exhibit, restated at the assembled
stage: for every `ε > 0` there are weight vectors within `ε` at
which the same coalition amends and does not amend. No
continuity in weights is available for the governance factor,
so none is claimed for the governed product. -/
theorem governance_weights_flip :
    ∀ ε : ℝ, 0 < ε → ∃ (w w' : Fin 2 → ℝ)
        (c : ComputeConstitutionalAmendments.Constitution)
        (a : ComputeConstitutionalAmendments.Amendment),
      (∀ i, |w i - w' i| < ε) ∧
      ComputeConstitutionalAmendments.Amends w c a {0} ∧
      ¬ ComputeConstitutionalAmendments.Amends w' c a {0} :=
  ContractGovernanceCorrespondence.governance_not_continuous

#print axioms EquilibriumCorrespondenceRegularity.governance_weights_flip

omit [DecidableEq J] [DecidableEq ι] in
/-- **NEGATIVE: full taste empties the assembled
correspondence.** At `householdTheta = 1` and positive price the
household factor is empty (Stage 1240), so the product is
empty. The supplied clause `household_theta_lt_one` is
load-bearing. -/
theorem economicBR_empty_of_household_full_taste
    (par : CanonicalParameters J ι) (s : Signal J)
    (hp : 0 < s.2.1) (hθ : par.householdTheta = 1) :
    economicBR par s = ∅ := by
  apply Set.eq_empty_iff_forall_notMem.mpr
  intro choice hchoice
  have hmem : choice.2.2.2.1 ∈
      HouseholdBestResponseCorrespondence.householdDemandBR
        par.householdTheta s.2.1 s.2.2.1 :=
    hchoice.2.2.2.1
  rw [hθ,
    HouseholdBestResponseCorrespondence.demandBR_empty_full_taste
      (p := s.2.1) (e := s.2.2.1) hp] at hmem
  exact hmem

#print axioms EquilibriumCorrespondenceRegularity.economicBR_empty_of_household_full_taste

omit [DecidableEq ι] in
/-- **NEGATIVE: dispatch demand above total capacity empties
the assembled correspondence.** The dispatch factor is empty
(Stage 1239 identification), so the product is empty. The
supplied clause `dispatch_attainable_supplied` is load-bearing
and is not implied by non-negative capacities. -/
theorem economicBR_empty_of_dispatch_above_capacity
    (par : CanonicalParameters J ι) (s : Signal J)
    (hcap : ∑ j, par.capacities j < par.dispatchDemand) :
    economicBR par s = ∅ := by
  apply Set.eq_empty_iff_forall_notMem.mpr
  intro choice hchoice
  have hmem : choice.1 ∈
      OperatorBestResponseCorrespondence.dispatchBR s.1
        par.capacities par.requirements par.inputCapacities
        par.dispatchDemand :=
    hchoice.1
  rw [(OperatorBestResponseCorrespondence.dispatchBR_identification
    (c := s.1) (cap := par.capacities) (a := par.requirements)
    (X := par.inputCapacities)
    (D := par.dispatchDemand)).2.2.2.2.1 hcap] at hmem
  exact hmem

#print axioms EquilibriumCorrespondenceRegularity.economicBR_empty_of_dispatch_above_capacity

omit [DecidableEq ι] in
/-- **NEGATIVE boundaries of the economic legs.** No continuous
selection of supply exists at a tie with positive capacity, so
the correspondence route cannot be replaced by a continuous
function; firm demand is unbounded at arbitrarily small positive
prices; and household compute demand in a best-response bundle
is unbounded at arbitrarily small positive prices. The price
floor in `Truncation` is therefore load-bearing on both demand
legs. -/
theorem regularity_boundaries (par : CanonicalParameters J ι)
    (trunc : Truncation) (h : SuppliedRegularity par trunc)
    (e : ℝ) (he : 0 < e) (j₀ : J) (hj₀ : 0 < par.capacities j₀) :
    (∀ sel : ℝ → (J → ℝ),
      (∀ p, sel p ∈
        OperatorBestResponseCorrespondence.supplyBR
          par.operatorInputs par.requirements par.capacities p) →
      ¬ Continuous sel) ∧
    (∀ M : ℝ, ∃ p, 0 < p ∧ ∃ y ∈
      OperatorBestResponseCorrespondence.firmDemandBR
        par.firmProductivity par.firmAlpha par.firmGamma
        par.firmCapital par.firmLabour p, M < y) ∧
    (∀ B : ℝ, ∃ p, 0 < p ∧ ∃ gc ∈
      HouseholdBestResponseCorrespondence.householdDemandBR
        par.householdTheta p e, B < gc.2) := by
  refine ⟨?_, ?_, ?_⟩
  · exact (OperatorBestResponseCorrespondence.supply_not_function
      (q := par.operatorInputs) (a := par.requirements)
      (cap := par.capacities)
      (hcap := h.capacities_nonneg)).2.1 j₀ hj₀
  · intro M
    obtain ⟨p, hp, hM⟩ :=
      (OperatorBestResponseCorrespondence.demand_no_zero_price_extension
        (A := par.firmProductivity) (α := par.firmAlpha)
        (γ := par.firmGamma) (K := par.firmCapital)
        (L := par.firmLabour) (hA := h.firm_productivity_pos)
        (hK := h.firm_capital_pos) (hL := h.firm_labour_pos)
        (hγ := h.firm_gamma_pos)
        (hγ1 := h.firm_gamma_lt_one)).2.1 M
    exact ⟨p, hp, FirmOptimalComputeDemand.Cstar
      par.firmProductivity par.firmAlpha par.firmGamma
      par.firmCapital par.firmLabour p, Set.mem_singleton _, hM⟩
  · intro B
    obtain ⟨p, hp, hB⟩ :=
      (HouseholdBestResponseCorrespondence.household_demand_no_zero_price_extension
        (θ := par.householdTheta) (e := e)
        (hθ := h.household_theta_pos) (he := he)).1 B
    have hhouse :
          (∀ (q e : ℝ), q ∈ Set.Icc p p → 0 < e →
            HouseholdBestResponseCorrespondence.householdDemandBR
                par.householdTheta q e =
              {(HouseholdComputeDemand.goodsDemand par.householdTheta e,
                HouseholdComputeDemand.computeDemand
                  par.householdTheta q e)} ∧
              HouseholdComputeDemand.goodsDemand par.householdTheta e +
                  q * HouseholdComputeDemand.computeDemand
                    par.householdTheta q e = e ∧
                q * HouseholdComputeDemand.computeDemand
                    par.householdTheta q e = par.householdTheta * e) ∧
          ContinuousOn
            (fun pe : ℝ × ℝ =>
              (HouseholdComputeDemand.goodsDemand par.householdTheta pe.2,
                HouseholdComputeDemand.computeDemand
                  par.householdTheta pe.1 pe.2))
            (Set.Icc p p ×ˢ Set.Ioi 0) :=
      let hfull :=
        HouseholdBestResponseCorrespondence.householdDemandBR_singleton_continuous.{0}
          (θ := par.householdTheta) (pmin := p) (pmax := p)
          (hθ0 := h.household_theta_pos)
          (hθ1 := h.household_theta_lt_one) (hpmin := hp)
      ⟨hfull.1, hfull.2.1⟩
    have hmem : (HouseholdComputeDemand.goodsDemand
          par.householdTheta e,
        HouseholdComputeDemand.computeDemand
          par.householdTheta p e) ∈
        HouseholdBestResponseCorrespondence.householdDemandBR
          par.householdTheta p e := by
      rw [(hhouse.1 p e ⟨le_rfl, le_rfl⟩ he).1]
      exact Set.mem_singleton _
    exact ⟨p, hp, _, hmem, hB⟩

#print axioms EquilibriumCorrespondenceRegularity.regularity_boundaries

/-- Non-vacuity witness parameters: one operator, one input,
unit capacities, demand, funds and stocks, interior taste and
saving parameters. -/
def witnessPar : CanonicalParameters (Fin 1) (Fin 1) where
  requirements := fun _ _ => 0
  inputCapacities := fun _ => 1
  dispatchDemand := 1
  operatorInputs := fun _ => 1
  capacities := fun _ => 1
  firmProductivity := 1
  firmAlpha := 1 / 4
  firmGamma := 1 / 2
  firmCapital := 1
  firmLabour := 1
  householdTheta := 1 / 2
  portfolioFunds := 1
  savingSigma := 2
  savingBeta := 1 / 2

/-- Witness truncation: price, expenditure and gross return in
`Set.Icc (1 / 2) 2`. -/
def witnessTruncation : Truncation where
  priceFloor := 1 / 2
  priceCeiling := 2
  expenditureFloor := 1 / 2
  expenditureCeiling := 2
  returnFloor := 1 / 2
  returnCeiling := 2

/-- Witness signal: unit costs, price, expenditure and returns,
strictly inside the truncation. -/
def witnessSignal : Signal (Fin 1) :=
  (fun _ => 1, 1, 1, 1, 1, 1)

#print axioms EquilibriumCorrespondenceRegularity.witnessPar
#print axioms EquilibriumCorrespondenceRegularity.witnessTruncation
#print axioms EquilibriumCorrespondenceRegularity.witnessSignal

/-- Every supplied clause discharged at the witness. -/
theorem witness_supplied :
    SuppliedRegularity witnessPar witnessTruncation where
  capacities_nonneg := by
    intro j
    show (0 : ℝ) ≤ 1
    norm_num
  dispatch_attainable_supplied := by
    refine ⟨fun _ => 1, ⟨fun j => ⟨by norm_num [witnessPar],
      by norm_num [witnessPar]⟩,
      by simp [witnessPar], fun k => by simp [witnessPar]⟩⟩
  firm_productivity_pos := by
    show (0 : ℝ) < 1
    norm_num
  firm_capital_pos := by
    show (0 : ℝ) < 1
    norm_num
  firm_labour_pos := by
    show (0 : ℝ) < 1
    norm_num
  firm_gamma_pos := by
    show (0 : ℝ) < 1 / 2
    norm_num
  firm_gamma_lt_one := by
    show (1 : ℝ) / 2 < 1
    norm_num
  household_theta_pos := by
    show (0 : ℝ) < 1 / 2
    norm_num
  household_theta_lt_one := by
    show (1 : ℝ) / 2 < 1
    norm_num
  portfolio_funds_nonneg := by
    show (0 : ℝ) ≤ 1
    norm_num
  saving_sigma_pos := by
    show (0 : ℝ) < 2
    norm_num
  saving_beta_pos := by
    show (0 : ℝ) < 1 / 2
    norm_num
  price_floor_pos := by
    show (0 : ℝ) < 1 / 2
    norm_num
  price_floor_le_ceiling := by
    show (1 : ℝ) / 2 ≤ 2
    norm_num
  expenditure_floor_pos := by
    show (0 : ℝ) < 1 / 2
    norm_num
  expenditure_floor_le_ceiling := by
    show (1 : ℝ) / 2 ≤ 2
    norm_num
  return_floor_pos := by
    show (0 : ℝ) < 1 / 2
    norm_num
  return_floor_le_ceiling := by
    show (1 : ℝ) / 2 ≤ 2
    norm_num

#print axioms EquilibriumCorrespondenceRegularity.witness_supplied

/-- **Non-vacuity witness.** The witness signal lies in the
domain, values there are nonempty, convex and compact, the
domain correspondence has closed graph, an explicit choice has
household bundle `(1 / 2, 1 / 2)` and interior portfolio split
`1 / 2` (the split is genuinely unpinned at equal returns), and
the conditional Kakutani statement is instantiated at the
constant identification with container the witness value itself.
That instantiation discharges the supplied clauses explicitly;
it is not an equilibrium and identifies no signal endogenously. -/
theorem witness_regular :
    witnessSignal ∈ SignalDomain witnessTruncation ∧
    (economicBR witnessPar witnessSignal).Nonempty ∧
    Convex ℝ (economicBR witnessPar witnessSignal) ∧
    IsCompact (economicBR witnessPar witnessSignal) ∧
    closedGraph (economicBR_on_domain witnessPar
      witnessTruncation) ∧
    (∃ choice ∈ economicBR witnessPar witnessSignal,
      choice.2.2.2.1 = (1 / 2, 1 / 2) ∧
      choice.2.2.2.2.1 = 1 / 2) ∧
    (∃ x : economicBR witnessPar witnessSignal,
      x.1 ∈ economicBR witnessPar witnessSignal) := by
  have hdomain : witnessSignal ∈
      SignalDomain witnessTruncation := by
    refine ⟨Set.mem_univ _,
      ⟨by norm_num [witnessTruncation, witnessSignal],
        by norm_num [witnessTruncation, witnessSignal]⟩,
      ⟨by norm_num [witnessTruncation, witnessSignal],
        by norm_num [witnessTruncation, witnessSignal]⟩,
      Set.mem_univ _, Set.mem_univ _,
      ⟨by norm_num [witnessTruncation, witnessSignal],
        by norm_num [witnessTruncation, witnessSignal]⟩⟩
  have hreg := economicBR_values_regular witnessPar
    witnessTruncation witness_supplied witnessSignal hdomain
  have hcg := economicBR_domain_closedGraph witnessPar
    witnessTruncation witness_supplied
  obtain ⟨d, hd⟩ :=
    (OperatorBestResponseCorrespondence.dispatchBR_properties
      (c := fun _ => (1 : ℝ)) (cap := witnessPar.capacities)
      (a := witnessPar.requirements)
      (X := witnessPar.inputCapacities)
      (D := witnessPar.dispatchDemand)
      (_hcap := witness_supplied.capacities_nonneg)
      (hne := witness_supplied.dispatch_attainable_supplied)).1
  obtain ⟨sup, hsup⟩ :=
    (OperatorBestResponseCorrespondence.supplyBR_properties
      (q := witnessPar.operatorInputs)
      (a := witnessPar.requirements)
      (cap := witnessPar.capacities)
      (hcap := witness_supplied.capacities_nonneg)).1 1
  have hhouse : ((1 : ℝ) / 2, (1 : ℝ) / 2) ∈
      HouseholdBestResponseCorrespondence.householdDemandBR
        witnessPar.householdTheta 1 1 :=
    HouseholdBestResponseCorrespondence.demandBR_corner_artefact.2.2
  have hport : (1 : ℝ) / 2 ∈
      HouseholdBestResponseCorrespondence.portfolioBR
        1 1 witnessPar.portfolioFunds := by
    show (1 : ℝ) / 2 ∈
      HouseholdBestResponseCorrespondence.portfolioBR 1 1 1
    rw [(HouseholdBestResponseCorrespondence.portfolioBR_interval
      (Rg := (1 : ℝ)) (Rc := (1 : ℝ)) (F := (1 : ℝ))
      (hF := zero_le_one)).2.2.1 rfl]
    norm_num
  have hchoice : (d, sup,
        FirmOptimalComputeDemand.Cstar 1 (1 / 4) (1 / 2) 1 1 1,
        ((1 : ℝ) / 2, (1 : ℝ) / 2), (1 : ℝ) / 2,
        CRRAComputeHouseholds.savingShare 2 (1 / 2) 1) ∈
      economicBR witnessPar witnessSignal :=
    ⟨hd, hsup, Set.mem_singleton _, hhouse, hport,
      Set.mem_singleton _⟩
  have hkak := kakutani_ready_of_supplied_identification
    witnessPar witnessTruncation witness_supplied
    (economicBR witnessPar witnessSignal) hreg.2.1 hreg.2.2
    hreg.1 (fun _ => witnessSignal) continuous_const
    (fun _ _ => hdomain) (fun _ => subset_rfl)
  exact ⟨hdomain, hreg.1, hreg.2.1, hreg.2.2, hcg,
    ⟨_, hchoice, rfl, rfl⟩, hkak⟩

#print axioms EquilibriumCorrespondenceRegularity.witness_regular

/-- **Headline witness.** Applying
`economicBR_values_regular` at the concrete signal gives
nonempty, convex and compact values. -/
theorem economicBR_values_regular_witness :
    (economicBR witnessPar witnessSignal).Nonempty ∧
      Convex ℝ (economicBR witnessPar witnessSignal) ∧
      IsCompact (economicBR witnessPar witnessSignal) :=
  economicBR_values_regular witnessPar witnessTruncation
    witness_supplied witnessSignal witness_regular.1

#print axioms
  EquilibriumCorrespondenceRegularity.economicBR_values_regular_witness

/-- **NEGATIVE: full household taste empties the values.**
Changing only the taste share from `1 / 2` to `1` in the same
witness economy makes the best response set empty. At the
witness taste share it is nonempty. -/
theorem negative_full_taste_no_choice :
    economicBR { witnessPar with householdTheta := 1 }
        witnessSignal = ∅ ∧
      (economicBR witnessPar witnessSignal).Nonempty :=
  ⟨economicBR_empty_of_household_full_taste _ witnessSignal
      (by norm_num [witnessSignal]) rfl,
    witness_regular.2.1⟩

#print axioms
  EquilibriumCorrespondenceRegularity.negative_full_taste_no_choice

end EquilibriumCorrespondenceRegularity

end
