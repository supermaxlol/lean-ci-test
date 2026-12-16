/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import ProductiveNetwork

/-!
# Stage 1347: MultiSectorProductionNetwork

A multi-sector production network: sectors `ι` produce gross output
using intermediate inputs from each other (input-output matrix `A`,
where `A i j` is the amount of sector `i` output used per unit of
sector `j` gross output) and primary factors `κ` (labour, compute,
energy, capital services) with requirements `B k j` per unit of
sector `j` gross output, against primary-factor supplies and a final
demand vector. This is the general productive-economy model class
that the single-sector compute-augmented production stages sit
inside: one sector with no intermediate inputs is the degenerate
case, not the model.

**Results.**

* `gross_exists_unique`: under admissibility (non-negative `A`,
  `B`, final demand and supplies, and `A` productive in the sense
  of Stage 876), there is exactly one non-negative gross output
  vector serving final demand.
* `servesDemand_add`, `servesDemand_smul`: gross output is linear
  in final demand; demands add and scale sector by sector.
* `gross_ge_final`, `total_gross_ge_total_final`: gross output
  dominates final demand sector by sector and in total; the gap is
  exactly intermediate demand (`net_eq_final`).
* `factorUse_mono`, `factorUse_add`, `factorUse_smul`: primary
  factor use is monotone and linear in gross output.
* `feasible_iff_factor_gate`: a feasible gross output (serving
  final demand, non-negative, within every primary-factor supply)
  exists if and only if a non-negative gross output serving final
  demand fits inside every supply; by `feasible_unique` that
  vector is unique, so the gate is a check on one vector.
  Productivity settles quantities; factor supply is a separate
  gate.
* `value_added_eq_final_value`: total value added at any prices
  equals the value of final demand; intermediate sales cancel.
* `factor_payment_identity`: when unit value added in each sector
  equals its primary-factor payments at factor prices `w`, total
  factor payments equal the value of final demand.
* `price_exists`, `price_unique`: given a non-negative unit
  value-added vector and productivity of the transposed network
  (supplied), there is exactly one non-negative price vector whose
  unit value added is that vector.
* `negative_productive_not_feasible` (NEGATIVE): productivity and
  non-negativity alone do not imply feasibility; a productive
  one-sector network whose unique gross output needs more of the
  primary factor than supply allows has no feasible output.
* `negative_unproductive_no_output` (NEGATIVE): a sector that
  consumes its whole output as its own intermediate input cannot
  serve any positive final demand.
* `witness_two_sector`: an explicit two-sector, two-factor network
  with mutual intermediate inputs, every admissibility hypothesis
  proved, a feasible gross output exhibited, positive intermediate
  demand in each sector, and total gross output strictly above
  total final demand.
* `gross_mono_demand`, `factorUse_mono_demand`: raising final
  demand sector by sector raises gross output and every primary
  factor's use; comparative statics are monotone.
* `feasible_iff_unique_gate`: feasibility is the factor gate
  checked on the unique non-negative output serving final demand.
* `price_exists_unique`: prices for supplied unit value added
  exist and are unique, as one `∃!` statement.
* `headline_package`: the joined statement. From admissibility,
  supplied transposed productivity, a supplied unit value-added
  vector decomposed into factor payments, and a supplied feasible
  output, one pair `(x, p)` carries feasibility and its
  uniqueness, gross dominating final demand, non-negative unique
  prices realising the value added, and total factor payments
  equal to the value of final demand.
* `negative_price_not_unique_without_productivity` (NEGATIVE):
  without transposed productivity prices are not unique, so that
  hypothesis cannot be dropped.
* `witness_headline`: the headline package at the two-sector
  witness, every supplied hypothesis discharged.

**Built on.** Stage 876 (`SelfReproduction.Productive`,
`SelfReproduction.mulVec`, `SelfReproduction.vecMul`,
`SelfReproduction.ownership_prices`,
`SelfReproduction.no_reproduction_one_good`,
`SelfReproduction.mulVec_mono`), Stage 1070
(`ProductiveNetwork.network_output`,
`ProductiveNetwork.leontief_unique`,
`ProductiveNetwork.fixed_zero`,
`ProductiveNetwork.fixed_nonpos`,
`ProductiveNetwork.mulVec_sub`,
`ProductiveNetwork.value_added_identity`,
`ProductiveNetwork.valueAdded`). The single-sector
compute-augmented production of Stages 1167-1171 and the network
shock propagation of Stage 1203 are the special cases this model
class generalises; neither is imported, since no result here cites
them.

**Status: PARTIAL.** Supplied: the network data (`A`, `B`,
supplies, final demand), admissibility including productivity of
`A`, transposed productivity for the price results, and factor
prices for the payment identity. Derived here: existence and
uniqueness of gross output for the multi-sector class, linearity
in final demand, monotonicity of gross output and factor use in
final demand, the factor-supply feasibility gate in both forms,
the value-added and factor-payment identities, existence and
uniqueness of prices for a supplied unit value-added vector, and
the joined headline package.
Open: substitution between intermediate inputs and primary
factors (fixed coefficients throughout), choice of technique,
endogenous formation of the value-added vector and factor prices
(Stage 1348), entry, exit and capacity dynamics (Stage 1349),
and clearing with bottlenecks and rent allocation (Stage 1350).

**Not claimed.** That fixed-coefficient technology describes any
particular economy; that productivity, supplies or final demand
are derived rather than supplied; that prices here clear any
market; or any empirical magnitude.
-/

noncomputable section
open scoped BigOperators

namespace MultiSectorProductionNetwork

variable {ι : Type*} [Fintype ι]
variable {κ : Type*} [Fintype κ]

/-- A multi-sector production network: intermediate-input
coefficients, primary-factor requirements, primary-factor supplies
and final demand. All four components are supplied data. -/
structure Network (ι : Type*) (κ : Type*) where
  A : ι → ι → ℝ
  B : κ → ι → ℝ
  supply : κ → ℝ
  finalDemand : ι → ℝ

/-- Admissibility of a network: non-negative coefficients, demand
and supplies, and a productive intermediate-input matrix in the
sense of Stage 876. Supplied as hypotheses, not derived. -/
structure Admissible (N : Network ι κ) : Prop where
  A_nonneg : ∀ (i : ι) (j : ι), 0 ≤ N.A i j
  A_productive : SelfReproduction.Productive N.A
  B_nonneg : ∀ (k : κ) (j : ι), 0 ≤ N.B k j
  supply_nonneg : ∀ (k : κ), 0 ≤ N.supply k
  final_nonneg : ∀ (j : ι), 0 ≤ N.finalDemand j

/-- Intermediate demand generated by gross output `x`: sector `i`
must supply `(A x) i` to the other sectors (and itself). -/
def intermediate (N : Network ι κ) (x : ι → ℝ) : ι → ℝ :=
  SelfReproduction.mulVec N.A x

/-- Gross output `x` serves final demand `c` when every sector's
gross output covers its intermediate use plus final demand. -/
def ServesDemand (N : Network ι κ) (c : ι → ℝ) (x : ι → ℝ) : Prop :=
  ∀ (j : ι), x j = intermediate N x j + c j

/-- Gross output `x` serves the network's own final demand. -/
def Serves (N : Network ι κ) (x : ι → ℝ) : Prop :=
  ServesDemand N N.finalDemand x

/-- Use of primary factor `k` at gross output `x`. -/
def factorUse (N : Network ι κ) (x : ι → ℝ) (k : κ) : ℝ :=
  ∑ j : ι, N.B k j * x j

/-- A feasible gross output: serves final demand, is non-negative,
and fits inside every primary-factor supply. -/
def Feasible (N : Network ι κ) (x : ι → ℝ) : Prop :=
  Serves N x ∧ (∀ (j : ι), 0 ≤ x j) ∧
    ∀ (k : κ), factorUse N x k ≤ N.supply k

omit [Fintype κ] in
/-- **Existence and uniqueness of gross output.** An admissible
multi-sector network serves its final demand with exactly one
non-negative gross output vector (Stage 1070). -/
theorem gross_exists_unique (N : Network ι κ) (hN : Admissible N) :
    ∃! x : ι → ℝ, (∀ (j : ι), 0 ≤ x j) ∧ Serves N x :=
  ProductiveNetwork.network_output (A := N.A) (c := N.finalDemand)
    hN.A_nonneg hN.A_productive hN.final_nonneg

omit [Fintype κ] in
/-- **Uniqueness without the sign restriction.** Two gross outputs
serving the same final demand are equal, signed or not. -/
theorem gross_unique (N : Network ι κ) (hN : Admissible N)
    (c : ι → ℝ) (x : ι → ℝ) (y : ι → ℝ)
    (hx : ServesDemand N c x) (hy : ServesDemand N c y) : x = y :=
  ProductiveNetwork.leontief_unique (A := N.A) (c := c) (x := x) (y := y)
    hN.A_nonneg hN.A_productive hx hy

omit [Fintype κ] in
/-- **Demands add.** The sum of gross outputs serving two final
demands serves their sum: sectors do not interfere beyond the
intermediate requirements already counted. -/
theorem servesDemand_add (N : Network ι κ)
    (c₁ : ι → ℝ) (c₂ : ι → ℝ) (x₁ : ι → ℝ) (x₂ : ι → ℝ)
    (h₁ : ServesDemand N c₁ x₁) (h₂ : ServesDemand N c₂ x₂) :
    ServesDemand N (fun (j : ι) => c₁ j + c₂ j)
      (fun (j : ι) => x₁ j + x₂ j) := by
  intro j
  have hmul : intermediate N (fun (j : ι) => x₁ j + x₂ j) j
      = intermediate N x₁ j + intermediate N x₂ j := by
    unfold intermediate SelfReproduction.mulVec
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun (t : ι) (_ : t ∈ Finset.univ) => by ring
  show x₁ j + x₂ j
      = intermediate N (fun (j : ι) => x₁ j + x₂ j) j + (c₁ j + c₂ j)
  rw [hmul, h₁ j, h₂ j]
  ring

omit [Fintype κ] in
/-- **Demands scale.** Scaling final demand by `s` scales the gross
output that serves it by `s`. -/
theorem servesDemand_smul (N : Network ι κ) (s : ℝ)
    (c : ι → ℝ) (x : ι → ℝ) (hx : ServesDemand N c x) :
    ServesDemand N (fun (j : ι) => s * c j) (fun (j : ι) => s * x j) := by
  intro j
  have hmul : intermediate N (fun (j : ι) => s * x j) j
      = s * intermediate N x j :=
    SelfReproduction.mulVec_smul N.A s x j
  show s * x j = intermediate N (fun (j : ι) => s * x j) j + s * c j
  rw [hmul, hx j]
  ring

omit [Fintype κ] in
/-- **Net output is final demand.** Gross output minus intermediate
demand is exactly final demand, sector by sector. -/
theorem net_eq_final (N : Network ι κ) (x : ι → ℝ) (hx : Serves N x)
    (j : ι) : x j - intermediate N x j = N.finalDemand j := by
  rw [hx j]
  ring

omit [Fintype κ] in
/-- Intermediate demand is non-negative at non-negative gross
output in a network with non-negative coefficients. -/
theorem intermediate_nonneg (N : Network ι κ)
    (hA : ∀ (i : ι) (j : ι), 0 ≤ N.A i j)
    (x : ι → ℝ) (hx : ∀ (j : ι), 0 ≤ x j) (i : ι) :
    0 ≤ intermediate N x i :=
  Finset.sum_nonneg fun (j : ι) (_ : j ∈ Finset.univ) =>
    mul_nonneg (hA i j) (hx j)

omit [Fintype κ] in
/-- **Gross dominates final.** At a non-negative gross output
serving final demand, each sector's gross output is at least its
final demand; the excess is intermediate demand. -/
theorem gross_ge_final (N : Network ι κ)
    (hA : ∀ (i : ι) (j : ι), 0 ≤ N.A i j)
    (x : ι → ℝ) (hx0 : ∀ (j : ι), 0 ≤ x j) (hx : Serves N x) (j : ι) :
    N.finalDemand j ≤ x j := by
  have h1 : 0 ≤ intermediate N x j := intermediate_nonneg N hA x hx0 j
  rw [hx j]
  linarith

omit [Fintype κ] in
/-- **Total gross dominates total final.** Summing over sectors,
total gross output is at least total final demand. -/
theorem total_gross_ge_total_final (N : Network ι κ)
    (hA : ∀ (i : ι) (j : ι), 0 ≤ N.A i j)
    (x : ι → ℝ) (hx0 : ∀ (j : ι), 0 ≤ x j) (hx : Serves N x) :
    ∑ j : ι, N.finalDemand j ≤ ∑ j : ι, x j :=
  Finset.sum_le_sum fun (j : ι) (_ : j ∈ Finset.univ) =>
    gross_ge_final N hA x hx0 hx j

omit [Fintype κ] in
/-- **Factor use is monotone.** More gross output in every sector
uses at least as much of every primary factor. -/
theorem factorUse_mono (N : Network ι κ)
    (hB : ∀ (k : κ) (j : ι), 0 ≤ N.B k j)
    (x : ι → ℝ) (y : ι → ℝ) (hxy : ∀ (j : ι), x j ≤ y j) (k : κ) :
    factorUse N x k ≤ factorUse N y k :=
  Finset.sum_le_sum fun (j : ι) (_ : j ∈ Finset.univ) =>
    mul_le_mul_of_nonneg_left (hxy j) (hB k j)

omit [Fintype κ] in
/-- **Factor use adds** over sums of gross output vectors. -/
theorem factorUse_add (N : Network ι κ)
    (x : ι → ℝ) (y : ι → ℝ) (k : κ) :
    factorUse N (fun (j : ι) => x j + y j) k
      = factorUse N x k + factorUse N y k := by
  unfold factorUse
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun (j : ι) (_ : j ∈ Finset.univ) => by ring

omit [Fintype κ] in
/-- **Factor use scales** with gross output. -/
theorem factorUse_smul (N : Network ι κ) (s : ℝ)
    (x : ι → ℝ) (k : κ) :
    factorUse N (fun (j : ι) => s * x j) k = s * factorUse N x k := by
  unfold factorUse
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun (j : ι) (_ : j ∈ Finset.univ) => by ring

omit [Fintype κ] in
/-- **Intermediate demand adds** over sums of gross output
vectors. -/
theorem intermediate_add (N : Network ι κ)
    (x : ι → ℝ) (y : ι → ℝ) (i : ι) :
    intermediate N (fun (j : ι) => x j + y j) i
      = intermediate N x i + intermediate N y i := by
  unfold intermediate SelfReproduction.mulVec
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun (j : ι) (_ : j ∈ Finset.univ) => by ring

omit [Fintype κ] in
/-- **Intermediate demand scales** with gross output
(Stage 876). -/
theorem intermediate_smul (N : Network ι κ) (s : ℝ)
    (x : ι → ℝ) (i : ι) :
    intermediate N (fun (j : ι) => s * x j) i
      = s * intermediate N x i :=
  SelfReproduction.mulVec_smul N.A s x i

omit [Fintype κ] in
/-- **Intermediate demand is monotone** in gross output when
coefficients are non-negative (Stage 876). -/
theorem intermediate_mono (N : Network ι κ)
    (hA : ∀ (i : ι) (j : ι), 0 ≤ N.A i j)
    (x : ι → ℝ) (y : ι → ℝ) (hxy : ∀ (j : ι), x j ≤ y j) (i : ι) :
    intermediate N x i ≤ intermediate N y i :=
  SelfReproduction.mulVec_mono (A := N.A) (x := x) (y := y) hA hxy i

omit [Fintype κ] in
/-- Zero gross output generates zero intermediate demand. -/
theorem intermediate_zero (N : Network ι κ) (i : ι) :
    intermediate N (fun (_j : ι) => 0) i = 0 := by
  simp [intermediate, SelfReproduction.mulVec]

omit [Fintype κ] in
/-- Zero final demand is served by zero gross output: the network
does not have to produce anything to serve nothing. -/
theorem servesDemand_zero (N : Network ι κ) :
    ServesDemand N (fun (_j : ι) => 0) (fun (_j : ι) => 0) := by
  intro j
  show (0 : ℝ) = intermediate N (fun (_j : ι) => 0) j + 0
  rw [intermediate_zero]
  norm_num

omit [Fintype κ] in
/-- **The degenerate case.** With no intermediate inputs at all,
gross output serving a final demand is that demand itself, sector
by sector. This is the single-sector, no-intermediate-input model
sitting inside the multi-sector class: the gap between gross and
final demand is exactly the intermediate demand that a general
network adds. -/
theorem serves_zero_intermediate (N : Network ι κ)
    (hA : ∀ (i : ι) (j : ι), N.A i j = 0)
    (c : ι → ℝ) (x : ι → ℝ) :
    (ServesDemand N c x) ↔ (∀ (j : ι), x j = c j) := by
  have hinter : ∀ (i : ι), intermediate N x i = 0 := by
    intro i
    unfold intermediate SelfReproduction.mulVec
    simp [hA]
  constructor
  · intro hx j
    rw [hx j, hinter j]
    ring
  · intro hx j
    rw [hx j, hinter j]
    ring

omit [Fintype κ] in
/-- **Gross output is monotone in final demand.** If one final
demand dominates another sector by sector, the gross output
serving it dominates the other gross output sector by sector: no
sector produces less when final demand rises somewhere. The
difference of the two outputs is at most its own intermediate
requirement, hence non-positive by Stage 1070. -/
theorem gross_mono_demand (N : Network ι κ) (hN : Admissible N)
    (c₁ : ι → ℝ) (c₂ : ι → ℝ) (x₁ : ι → ℝ) (x₂ : ι → ℝ)
    (hc : ∀ (j : ι), c₁ j ≤ c₂ j)
    (h₁ : ServesDemand N c₁ x₁) (h₂ : ServesDemand N c₂ x₂)
    (j : ι) : x₁ j ≤ x₂ j := by
  have h₁' : ∀ (t : ι), x₁ t
      = SelfReproduction.mulVec N.A x₁ t + c₁ t := h₁
  have h₂' : ∀ (t : ι), x₂ t
      = SelfReproduction.mulVec N.A x₂ t + c₂ t := h₂
  have hd : ∀ (t : ι), x₁ t - x₂ t
      ≤ SelfReproduction.mulVec N.A (fun (s : ι) => x₁ s - x₂ s) t := by
    intro t
    rw [ProductiveNetwork.mulVec_sub, h₁' t, h₂' t]
    have hct : c₁ t ≤ c₂ t := hc t
    linarith
  have hle : x₁ j - x₂ j ≤ 0 :=
    ProductiveNetwork.fixed_nonpos (A := N.A)
      (d := fun (s : ι) => x₁ s - x₂ s)
      hN.A_nonneg hN.A_productive hd j
  linarith

omit [Fintype κ] in
/-- Factor use is non-negative at non-negative gross output in a
network with non-negative factor requirements. -/
theorem factorUse_nonneg (N : Network ι κ)
    (hB : ∀ (k : κ) (j : ι), 0 ≤ N.B k j)
    (x : ι → ℝ) (hx : ∀ (j : ι), 0 ≤ x j) (k : κ) :
    0 ≤ factorUse N x k :=
  Finset.sum_nonneg fun (j : ι) (_ : j ∈ Finset.univ) =>
    mul_nonneg (hB k j) (hx j)

omit [Fintype κ] in
/-- Zero gross output uses none of any primary factor. -/
theorem factorUse_zero (N : Network ι κ) (k : κ) :
    factorUse N (fun (_j : ι) => 0) k = 0 := by
  simp [factorUse]

omit [Fintype κ] in
/-- **Factor use is monotone in final demand.** Raising final
demand sector by sector weakly raises the use of every primary
factor at the gross outputs serving the two demands. Factor
scarcity therefore binds harder, never softer, as final demand
grows: the feasibility gate of the larger demand is the stricter
one. -/
theorem factorUse_mono_demand (N : Network ι κ) (hN : Admissible N)
    (c₁ : ι → ℝ) (c₂ : ι → ℝ) (x₁ : ι → ℝ) (x₂ : ι → ℝ)
    (hc : ∀ (j : ι), c₁ j ≤ c₂ j)
    (h₁ : ServesDemand N c₁ x₁) (h₂ : ServesDemand N c₂ x₂)
    (k : κ) : factorUse N x₁ k ≤ factorUse N x₂ k :=
  factorUse_mono N hN.B_nonneg x₁ x₂
    (fun (j : ι) => gross_mono_demand N hN c₁ c₂ x₁ x₂ hc h₁ h₂ j) k

/-- Unused supply of primary factor `k` at gross output `x`:
supply minus use. Feasibility is non-negative slack everywhere. -/
def factorSlack (N : Network ι κ) (x : ι → ℝ) (k : κ) : ℝ :=
  N.supply k - factorUse N x k

omit [Fintype κ] in
/-- A feasible gross output leaves non-negative slack in every
primary factor. -/
theorem slack_nonneg_of_feasible (N : Network ι κ)
    (x : ι → ℝ) (hx : Feasible N x) (k : κ) :
    0 ≤ factorSlack N x k := by
  unfold factorSlack
  have h : factorUse N x k ≤ N.supply k := hx.2.2 k
  linarith

omit [Fintype κ] in
/-- **Feasibility as non-negative slack.** A gross output is
feasible if and only if it serves final demand, is non-negative,
and leaves non-negative slack in every primary factor. -/
theorem feasible_iff_slack_nonneg (N : Network ι κ) (x : ι → ℝ) :
    (Feasible N x) ↔
      Serves N x ∧ (∀ (j : ι), 0 ≤ x j) ∧
        ∀ (k : κ), 0 ≤ factorSlack N x k := by
  constructor
  · intro hx
    exact ⟨hx.1, hx.2.1, fun (k : κ) => slack_nonneg_of_feasible N x hx k⟩
  · rintro ⟨hxserves, hx0, hslack⟩
    refine ⟨hxserves, hx0, fun (k : κ) => ?_⟩
    have h : 0 ≤ factorSlack N x k := hslack k
    unfold factorSlack at h
    linarith

omit [Fintype κ] in
/-- **The factor-supply gate.** For an admissible network, a
feasible gross output exists if and only if a non-negative gross
output serving final demand fits inside every primary-factor
supply; by `feasible_unique` there is at most one such vector,
and by `gross_exists_unique` exactly one candidate, so the gate
is a check on that vector. Productivity alone does not settle
feasibility. -/
theorem feasible_iff_factor_gate (N : Network ι κ) (_hN : Admissible N) :
    (∃ x : ι → ℝ, Feasible N x) ↔
      ∃ x : ι → ℝ, (∀ (j : ι), 0 ≤ x j) ∧ Serves N x ∧
        ∀ (k : κ), factorUse N x k ≤ N.supply k := by
  constructor
  · rintro ⟨x, hxserves, hx0, hxfactor⟩
    exact ⟨x, hx0, hxserves, hxfactor⟩
  · rintro ⟨x, hx0, hxserves, hxfactor⟩
    exact ⟨x, hxserves, hx0, hxfactor⟩

omit [Fintype κ] in
/-- **Feasibility is decided on the unique solution.** Any two
feasible gross outputs are equal, so the factor gate above is a
check on one vector, not a search over many. -/
theorem feasible_unique (N : Network ι κ) (hN : Admissible N)
    (x : ι → ℝ) (y : ι → ℝ) (hx : Feasible N x) (hy : Feasible N y) :
    x = y :=
  gross_unique N hN N.finalDemand x y hx.1 hy.1

omit [Fintype κ] in
/-- **Feasibility is a check on the unique solution.** For an
admissible network, a feasible gross output exists if and only
if every non-negative gross output serving final demand fits
inside every primary-factor supply. By `gross_exists_unique`
there is exactly one such vector, so the right-hand side is a
condition on that one vector: feasibility is decided by
computing the unique gross output and comparing its factor use
with supplies, not by searching over outputs. -/
theorem feasible_iff_unique_gate (N : Network ι κ) (hN : Admissible N) :
    (∃ x : ι → ℝ, Feasible N x) ↔
      ∀ x : ι → ℝ, (∀ (j : ι), 0 ≤ x j) → Serves N x →
        ∀ (k : κ), factorUse N x k ≤ N.supply k := by
  constructor
  · rintro ⟨x₀, hx₀⟩ x _hx0 hxserves k
    have hxx : x = x₀ :=
      gross_unique N hN N.finalDemand x x₀ hxserves hx₀.1
    rw [hxx]
    exact hx₀.2.2 k
  · intro hgate
    obtain ⟨x, ⟨hx0, hxserves⟩, _huniq⟩ := gross_exists_unique N hN
    exact ⟨x, hxserves, hx0, hgate x hx0 hxserves⟩

omit [Fintype κ] in
/-- **Value added equals final-demand value.** At any prices,
total value added over gross output equals the value of final
demand; payments for intermediate inputs cancel inside the
network (Stage 1070). -/
theorem value_added_eq_final_value (N : Network ι κ)
    (p : ι → ℝ) (x : ι → ℝ) (hx : Serves N x) :
    ∑ j : ι, ProductiveNetwork.valueAdded p N.A j * x j
      = ∑ j : ι, p j * N.finalDemand j :=
  ProductiveNetwork.value_added_identity (A := N.A)
    (c := N.finalDemand) (x := x) p hx

/-- **Factor payments equal final-demand value.** If unit value
added in each sector is exactly its primary-factor payments at
factor prices `w`, and prices `p` realise that value added, then
total factor payments over the whole network equal the value of
final demand. Nothing leaks to intermediate transactions. -/
theorem factor_payment_identity (N : Network ι κ)
    (p : ι → ℝ) (w : κ → ℝ) (x : ι → ℝ) (hx : Serves N x)
    (hva : ∀ (j : ι), ProductiveNetwork.valueAdded p N.A j
      = ∑ k : κ, w k * N.B k j) :
    ∑ k : κ, w k * factorUse N x k
      = ∑ j : ι, p j * N.finalDemand j := by
  have hswap : ∑ k : κ, w k * factorUse N x k
      = ∑ j : ι, (∑ k : κ, w k * N.B k j) * x j := by
    unfold factorUse
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun (j : ι) (_ : j ∈ Finset.univ) => by
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun (k : κ) (_ : k ∈ Finset.univ) => by ring
  rw [hswap, ← value_added_eq_final_value N p x hx]
  exact Finset.sum_congr rfl fun (j : ι) (_ : j ∈ Finset.univ) => by
    rw [hva j]

omit [Fintype κ] in
/-- **Prices exist for supplied unit value added.** If the
transposed network is productive (supplied hypothesis) and unit
value added `v` is non-negative, some non-negative price vector
realises exactly that value added in every sector. This is the
zero-residual case of Stage 876 ownership prices. -/
theorem price_exists (N : Network ι κ)
    (hA : ∀ (i : ι) (j : ι), 0 ≤ N.A i j)
    (hT : SelfReproduction.Productive
      (fun (j : ι) (i : ι) => (1 + (0 : ℝ)) * N.A i j))
    (v : ι → ℝ) (hv : ∀ (j : ι), 0 ≤ v j) :
    ∃ p : ι → ℝ, (∀ (j : ι), 0 ≤ p j) ∧
      ∀ (j : ι), p j = SelfReproduction.vecMul p N.A j + v j := by
  obtain ⟨p, hp0, hp⟩ := SelfReproduction.ownership_prices (A := N.A)
    (π := (0 : ℝ)) (w := (1 : ℝ)) (l := v) hA le_rfl hT zero_le_one hv
  refine ⟨p, hp0, fun (j : ι) => ?_⟩
  rw [hp j]
  ring

omit [Fintype κ] in
/-- **Prices are unique for supplied unit value added.** Under
productivity of the transposed network, two price vectors with
the same unit value added in every sector are equal. -/
theorem price_unique (N : Network ι κ)
    (hA : ∀ (i : ι) (j : ι), 0 ≤ N.A i j)
    (hT : SelfReproduction.Productive
      (fun (j : ι) (i : ι) => N.A i j))
    (v : ι → ℝ) (p : ι → ℝ) (q : ι → ℝ)
    (hp : ∀ (j : ι), p j = SelfReproduction.vecMul p N.A j + v j)
    (hq : ∀ (j : ι), q j = SelfReproduction.vecMul q N.A j + v j) :
    p = q := by
  funext j
  have hfixed : ∀ (t : ι), (fun (s : ι) => p s - q s) t
      = SelfReproduction.mulVec (fun (a : ι) (b : ι) => N.A b a)
          (fun (s : ι) => p s - q s) t := by
    intro t
    show p t - q t
      = ∑ s : ι, N.A s t * (p s - q s)
    rw [hp t, hq t]
    unfold SelfReproduction.vecMul
    have hsum : (∑ s : ι, p s * N.A s t) - ∑ s : ι, q s * N.A s t
        = ∑ s : ι, N.A s t * (p s - q s) := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun (s : ι) (_ : s ∈ Finset.univ) => by ring
    linarith
  have hzero : (fun (s : ι) => p s - q s) j = 0 :=
    ProductiveNetwork.fixed_zero
      (A := fun (a : ι) (b : ι) => N.A b a)
      (d := fun (s : ι) => p s - q s)
      (fun (a : ι) (b : ι) => hA b a) hT hfixed j
  have hzero' : p j - q j = 0 := hzero
  linarith

omit [Fintype κ] in
/-- Transposed productivity in the plain form implies the
`(1 + 0)`-scaled form that Stage 876 ownership prices consume at
zero residual rate. The two forms differ only by the trivial
factor `1 + 0`. -/
theorem productive_transpose_one_add_zero (N : Network ι κ)
    (hT : SelfReproduction.Productive
      (fun (j : ι) (i : ι) => N.A i j)) :
    SelfReproduction.Productive
      (fun (j : ι) (i : ι) => (1 + (0 : ℝ)) * N.A i j) := by
  obtain ⟨xb, hxb, hAxb⟩ := hT
  refine ⟨xb, hxb, fun (j : ι) => ?_⟩
  have h : SelfReproduction.mulVec (fun (a : ι) (b : ι) => N.A b a) xb j
      < xb j := hAxb j
  show SelfReproduction.mulVec
      (fun (a : ι) (b : ι) => (1 + (0 : ℝ)) * N.A b a) xb j < xb j
  simpa [SelfReproduction.mulVec] using h

omit [Fintype κ] in
/-- **Prices exist and are unique for supplied unit value
added.** Under supplied transposed productivity and a
non-negative unit value-added vector, exactly one non-negative
price vector realises that value added in every sector. -/
theorem price_exists_unique (N : Network ι κ)
    (hA : ∀ (i : ι) (j : ι), 0 ≤ N.A i j)
    (hT : SelfReproduction.Productive
      (fun (j : ι) (i : ι) => N.A i j))
    (v : ι → ℝ) (hv : ∀ (j : ι), 0 ≤ v j) :
    ∃! p : ι → ℝ, (∀ (j : ι), 0 ≤ p j) ∧
      ∀ (j : ι), p j = SelfReproduction.vecMul p N.A j + v j := by
  obtain ⟨p, hp0, hp⟩ := price_exists N hA
    (productive_transpose_one_add_zero N hT) v hv
  refine ⟨p, ⟨hp0, hp⟩, fun (q : ι → ℝ) hq => ?_⟩
  exact price_unique N hA hT v q p hq.2 hp

omit [Fintype κ] in
/-- **Value added at prices realising `v` is `v`.** If prices
satisfy the unit-cost equation with unit value added `v`, the
Stage 1070 value-added vector at those prices is `v` itself. -/
theorem valueAdded_of_price (N : Network ι κ)
    (p : ι → ℝ) (v : ι → ℝ)
    (hp : ∀ (j : ι), p j = SelfReproduction.vecMul p N.A j + v j)
    (j : ι) :
    ProductiveNetwork.valueAdded p N.A j = v j := by
  unfold ProductiveNetwork.valueAdded
  rw [hp j]
  ring

/-- **Factor payments at unit-cost prices.** If prices realise
unit value added `v` and `v` is exactly primary-factor payments
at factor prices `w`, total factor payments equal the value of
final demand at any gross output serving it. -/
theorem factor_payment_of_prices (N : Network ι κ)
    (p : ι → ℝ) (v : ι → ℝ) (w : κ → ℝ) (x : ι → ℝ)
    (hx : Serves N x)
    (hp : ∀ (j : ι), p j = SelfReproduction.vecMul p N.A j + v j)
    (hva : ∀ (j : ι), v j = ∑ k : κ, w k * N.B k j) :
    ∑ k : κ, w k * factorUse N x k
      = ∑ j : ι, p j * N.finalDemand j :=
  factor_payment_identity N p w x hx
    (fun (j : ι) => by rw [valueAdded_of_price N p v hp j, hva j])

/-- **Headline package.** The joined multi-sector statement at
one pair `(x, p)`. Supplied: admissibility of the network
(including productivity of `A`), transposed productivity, a
non-negative unit value-added vector `v` decomposed into
primary-factor payments at factor prices `w`, and a feasible
gross output. Derived: that feasible output is the only one,
gross output dominates final demand sector by sector and in
total, there are non-negative prices realising exactly `v` and
they are the only prices doing so, value added at those prices
is `v`, and total factor payments equal the value of final
demand. Nothing here derives the supplied objects: productivity,
supplies, final demand, `v`, `w` and feasibility itself are
inputs, and endogenous formation of `v` and `w` is Stage 1348. -/
theorem headline_package (N : Network ι κ) (hN : Admissible N)
    (hT : SelfReproduction.Productive
      (fun (j : ι) (i : ι) => N.A i j))
    (v : ι → ℝ) (hv : ∀ (j : ι), 0 ≤ v j)
    (w : κ → ℝ)
    (hva : ∀ (j : ι), v j = ∑ k : κ, w k * N.B k j)
    (hfeas : ∃ x : ι → ℝ, Feasible N x) :
    ∃ (x : ι → ℝ) (p : ι → ℝ),
      Feasible N x ∧
      (∀ (y : ι → ℝ), Feasible N y → y = x) ∧
      (∀ (j : ι), N.finalDemand j ≤ x j) ∧
      (∑ j : ι, N.finalDemand j) ≤ ∑ j : ι, x j ∧
      (∀ (j : ι), 0 ≤ p j) ∧
      (∀ (j : ι), p j = SelfReproduction.vecMul p N.A j + v j) ∧
      (∀ (q : ι → ℝ),
        (∀ (j : ι), q j = SelfReproduction.vecMul q N.A j + v j) →
        q = p) ∧
      (∀ (j : ι), ProductiveNetwork.valueAdded p N.A j = v j) ∧
      (∑ k : κ, w k * factorUse N x k)
        = ∑ j : ι, p j * N.finalDemand j := by
  obtain ⟨x, hxfeas⟩ := hfeas
  obtain ⟨p, ⟨hp0, hp⟩, _hpuniq⟩ :=
    price_exists_unique N hN.A_nonneg hT v hv
  refine ⟨x, p, hxfeas, ?_, ?_, ?_, hp0, hp, ?_, ?_, ?_⟩
  · intro y hy
    exact feasible_unique N hN y x hy hxfeas
  · intro j
    exact gross_ge_final N hN.A_nonneg x hxfeas.2.1 hxfeas.1 j
  · exact total_gross_ge_total_final N hN.A_nonneg x
      hxfeas.2.1 hxfeas.1
  · intro q hq
    exact price_unique N hN.A_nonneg hT v q p hq hp
  · intro j
    exact valueAdded_of_price N p v hp j
  · exact factor_payment_of_prices N p v w x hxfeas.1 hp hva

/-- **NEGATIVE: prices are not unique without transposed
productivity.** A sector that uses its whole output as its own
intermediate input, at zero unit value added, allows both price
zero and price one: the unit-cost equation is `p = p`. The
transposed-productivity hypothesis in `price_unique` and
`price_exists_unique` cannot be dropped, and price formation at
such a boundary is indeterminate rather than merely uncomputed. -/
theorem negative_price_not_unique_without_productivity :
    ¬ ∀ (p : Unit → ℝ) (q : Unit → ℝ),
      (∀ (j : Unit),
        p j = SelfReproduction.vecMul p
          (fun (_i : Unit) (_j : Unit) => 1) j + 0) →
      (∀ (j : Unit),
        q j = SelfReproduction.vecMul q
          (fun (_i : Unit) (_j : Unit) => 1) j + 0) →
      p = q := by
  intro h
  have h01 : (fun (_j : Unit) => (0 : ℝ))
      = fun (_j : Unit) => (1 : ℝ) :=
    h (fun (_j : Unit) => 0) (fun (_j : Unit) => 1)
      (fun (j : Unit) => by simp [SelfReproduction.vecMul])
      (fun (j : Unit) => by simp [SelfReproduction.vecMul])
  have hval : (0 : ℝ) = 1 := congrFun h01 ()
  norm_num at hval

/-- The one-sector network of the feasibility NEGATIVE: no
intermediate inputs, unit primary-factor requirement, unit
factor supply, final demand two. -/
def gateFailureNetwork : Network Unit Unit where
  A := fun (_i : Unit) (_j : Unit) => 0
  B := fun (_k : Unit) (_j : Unit) => 1
  supply := fun (_k : Unit) => 1
  finalDemand := fun (_j : Unit) => 2

/-- **NEGATIVE: productivity does not imply feasibility.** A
productive one-sector network with no intermediate inputs, unit
primary-factor requirement, unit factor supply and final demand
two is admissible and has a unique gross output, but no feasible
one: the factor gate fails. The supply hypotheses cannot be
dropped. -/
theorem negative_productive_not_feasible :
    Admissible gateFailureNetwork ∧
      ¬ ∃ x : Unit → ℝ, Feasible gateFailureNetwork x := by
  refine ⟨⟨fun (i : Unit) (j : Unit) => le_rfl, ?_,
    fun (k : Unit) (j : Unit) => by
      show (0 : ℝ) ≤ 1
      norm_num,
    fun (k : Unit) => by
      show (0 : ℝ) ≤ 1
      norm_num,
    fun (j : Unit) => by
      show (0 : ℝ) ≤ 2
      norm_num⟩, ?_⟩
  · refine ⟨fun (_j : Unit) => 1, fun (_j : Unit) => by norm_num,
      fun (j : Unit) => ?_⟩
    show (∑ t : Unit, gateFailureNetwork.A j t * 1) < 1
    simp [gateFailureNetwork]
  · rintro ⟨x, hxserves, _hx0, hxfactor⟩
    have h1 : x () = 2 := by
      have h := hxserves ()
      simp [intermediate,
        SelfReproduction.mulVec, gateFailureNetwork] at h
      exact h
    have h2 := hxfactor ()
    simp [factorUse, gateFailureNetwork, h1] at h2

/-- The one-sector network of the unproductivity NEGATIVE: the
sector uses its whole output as its own intermediate input, with
no primary-factor requirement and final demand `c`. -/
def unproductiveNetwork (c : ℝ) : Network Unit Unit where
  A := fun (_i : Unit) (_j : Unit) => 1
  B := fun (_k : Unit) (_j : Unit) => 0
  supply := fun (_k : Unit) => 0
  finalDemand := fun (_j : Unit) => c

/-- **NEGATIVE: an unproductive sector serves nothing.** A sector
that uses its whole output as its own intermediate input cannot
serve any positive final demand at non-negative gross output
(Stage 876 failure boundary). -/
theorem negative_unproductive_no_output (c : ℝ) (hc : 0 < c) :
    ¬ ∃ x : Unit → ℝ, (∀ (j : Unit), 0 ≤ x j) ∧
      ServesDemand (unproductiveNetwork c) (fun (_j : Unit) => c) x := by
  have h := SelfReproduction.no_reproduction_one_good (c := c) hc
  rintro ⟨x, hx0, hx⟩
  exact h ⟨x, hx0, fun (j : Unit) => hx j⟩

/-- The explicit two-sector, two-factor witness network: each
sector uses half a unit of the other sector's output per unit of
its own gross output, a quarter unit of each primary factor per
unit, factor supplies of three, and unit final demand in each
sector. -/
def witnessNetwork : Network (Fin 2) (Fin 2) where
  A := fun (i : Fin 2) (j : Fin 2) => if i = j then 0 else 1 / 2
  B := fun (_k : Fin 2) (_j : Fin 2) => 1 / 4
  supply := fun (_k : Fin 2) => 3
  finalDemand := fun (_j : Fin 2) => 1

/-- **Non-vacuity witness.** The two-sector network is admissible
with every hypothesis proved, gross output two in each sector is
feasible, intermediate demand is one (strictly positive) in each
sector, factor use is one against supply three for each factor,
and total gross output four strictly exceeds total final demand
two: intermediate transactions are real, not a relabelling. -/
theorem witness_two_sector :
    Admissible witnessNetwork ∧
    Feasible witnessNetwork (fun (_j : Fin 2) => 2) ∧
    (∀ (i : Fin 2),
      intermediate witnessNetwork (fun (_j : Fin 2) => 2) i = 1) ∧
    (∀ (k : Fin 2),
      factorUse witnessNetwork (fun (_j : Fin 2) => 2) k = 1) ∧
    (∑ j : Fin 2, witnessNetwork.finalDemand j)
      < ∑ _j : Fin 2, (2 : ℝ) := by
  have hsum : ∀ (f : Fin 2 → ℝ), ∑ j : Fin 2, f j = f 0 + f 1 :=
    fun (f : Fin 2 → ℝ) => Fin.sum_univ_two f
  have hA_nonneg : ∀ (i : Fin 2) (j : Fin 2),
      0 ≤ witnessNetwork.A i j := by
    intro i j
    show 0 ≤ (if i = j then (0 : ℝ) else 1 / 2)
    split <;> norm_num
  have hA_prod : SelfReproduction.Productive witnessNetwork.A := by
    refine ⟨fun (_j : Fin 2) => 1, fun (_j : Fin 2) => by norm_num,
      fun (i : Fin 2) => ?_⟩
    show (∑ j : Fin 2, witnessNetwork.A i j * 1) < 1
    rw [hsum]
    fin_cases i <;> norm_num [witnessNetwork]
  have hinter : ∀ (i : Fin 2),
      intermediate witnessNetwork (fun (_j : Fin 2) => 2) i = 1 := by
    intro i
    show (∑ j : Fin 2, witnessNetwork.A i j * 2) = 1
    rw [hsum]
    fin_cases i <;> norm_num [witnessNetwork]
  have hserves : Serves witnessNetwork (fun (_j : Fin 2) => 2) := by
    intro j
    show (2 : ℝ) = intermediate witnessNetwork (fun (_j : Fin 2) => 2) j
      + witnessNetwork.finalDemand j
    rw [hinter j]
    norm_num [witnessNetwork]
  have hfactor : ∀ (k : Fin 2),
      factorUse witnessNetwork (fun (_j : Fin 2) => 2) k = 1 := by
    intro k
    show (∑ j : Fin 2, witnessNetwork.B k j * 2) = 1
    rw [hsum]
    norm_num [witnessNetwork]
  refine ⟨⟨hA_nonneg, hA_prod, ?_, ?_, ?_⟩, ⟨hserves, ?_, ?_⟩,
    hinter, hfactor, ?_⟩
  · intro k j
    show (0 : ℝ) ≤ 1 / 4
    norm_num
  · intro k
    show (0 : ℝ) ≤ 3
    norm_num
  · intro j
    show (0 : ℝ) ≤ 1
    norm_num
  · intro j
    norm_num
  · intro k
    rw [hfactor k]
    show (1 : ℝ) ≤ 3
    norm_num
  · rw [hsum, hsum]
    norm_num [witnessNetwork]

/-- The transposed witness network is productive: the witness
coefficient matrix is symmetric, and the constant bundle one is
strictly more than its transposed intermediate requirement, as
in `witness_two_sector`. This discharges the supplied
transposed-productivity hypothesis of the price results and the
headline package at the witness. -/
theorem witness_transposed_productive :
    SelfReproduction.Productive
      (fun (j : Fin 2) (i : Fin 2) => witnessNetwork.A i j) := by
  refine ⟨fun (_j : Fin 2) => 1, fun (_j : Fin 2) => by norm_num,
    fun (i : Fin 2) => ?_⟩
  show (∑ j : Fin 2, witnessNetwork.A j i * 1) < 1
  rw [Fin.sum_univ_two]
  fin_cases i <;> norm_num [witnessNetwork]

/-- **Witness prices.** At unit value added one half in each
sector, the constant price vector one satisfies the unit-cost
equation in the witness network: each sector's intermediate bill
is one half and its value added is one half. Value added at
these prices is one half per sector, which is exactly the
primary-factor payments at unit factor prices, since each sector
uses a quarter unit of each of the two factors per unit gross. -/
theorem witness_price :
    (∀ (j : Fin 2), (1 : ℝ)
      = SelfReproduction.vecMul (fun (_i : Fin 2) => 1)
          witnessNetwork.A j + 1 / 2) ∧
    (∀ (j : Fin 2),
      ProductiveNetwork.valueAdded (fun (_i : Fin 2) => 1)
        witnessNetwork.A j = 1 / 2) ∧
    (∀ (j : Fin 2), (1 / 2 : ℝ)
      = ∑ k : Fin 2, (1 : ℝ) * witnessNetwork.B k j) := by
  have hprice : ∀ (j : Fin 2), (1 : ℝ)
      = SelfReproduction.vecMul (fun (_i : Fin 2) => 1)
          witnessNetwork.A j + 1 / 2 := by
    intro j
    show (1 : ℝ) = (∑ i : Fin 2, (1 : ℝ) * witnessNetwork.A i j) + 1 / 2
    rw [Fin.sum_univ_two]
    fin_cases j <;> norm_num [witnessNetwork]
  refine ⟨hprice, fun (j : Fin 2) => ?_, fun (j : Fin 2) => ?_⟩
  · exact valueAdded_of_price witnessNetwork
      (fun (_i : Fin 2) => 1) (fun (_j : Fin 2) => 1 / 2) hprice j
  · show (1 / 2 : ℝ) = ∑ k : Fin 2, (1 : ℝ) * (1 / 4)
    rw [Fin.sum_univ_two]
    norm_num

/-- **Headline non-vacuity witness.** The headline package
instantiated at the two-sector witness: admissibility and
feasibility from `witness_two_sector`, transposed productivity
from `witness_transposed_productive`, unit value added one half
decomposed into factor payments at unit factor prices from
`witness_price`. The joined conclusion therefore holds at a
concrete network with mutual intermediate inputs, and the
supplied hypotheses of `headline_package` are jointly
satisfiable. -/
theorem witness_headline :
    ∃ (x : Fin 2 → ℝ) (p : Fin 2 → ℝ),
      Feasible witnessNetwork x ∧
      (∀ (y : Fin 2 → ℝ), Feasible witnessNetwork y → y = x) ∧
      (∀ (j : Fin 2), witnessNetwork.finalDemand j ≤ x j) ∧
      (∀ (j : Fin 2), 0 ≤ p j) ∧
      (∀ (j : Fin 2),
        p j = SelfReproduction.vecMul p witnessNetwork.A j + 1 / 2) ∧
      (∑ k : Fin 2, (1 : ℝ) * factorUse witnessNetwork x k)
        = ∑ j : Fin 2, p j * witnessNetwork.finalDemand j := by
  obtain ⟨x, p, hxfeas, hxuniq, hxge, _hxtotal, hp0, hp,
    _hpuniq, _hva, hpay⟩ :=
    headline_package witnessNetwork witness_two_sector.1
      witness_transposed_productive (fun (_j : Fin 2) => 1 / 2)
      (fun (_j : Fin 2) => by norm_num) (fun (_k : Fin 2) => 1)
      witness_price.2.2
      ⟨fun (_j : Fin 2) => 2, witness_two_sector.2.1⟩
  exact ⟨x, p, hxfeas, hxuniq, hxge, hp0, hp, hpay⟩

end MultiSectorProductionNetwork

#print axioms MultiSectorProductionNetwork.Network
#print axioms MultiSectorProductionNetwork.Admissible
#print axioms MultiSectorProductionNetwork.intermediate
#print axioms MultiSectorProductionNetwork.ServesDemand
#print axioms MultiSectorProductionNetwork.Serves
#print axioms MultiSectorProductionNetwork.factorUse
#print axioms MultiSectorProductionNetwork.Feasible
#print axioms MultiSectorProductionNetwork.gross_exists_unique
#print axioms MultiSectorProductionNetwork.gross_unique
#print axioms MultiSectorProductionNetwork.servesDemand_add
#print axioms MultiSectorProductionNetwork.servesDemand_smul
#print axioms MultiSectorProductionNetwork.net_eq_final
#print axioms MultiSectorProductionNetwork.intermediate_nonneg
#print axioms MultiSectorProductionNetwork.gross_ge_final
#print axioms MultiSectorProductionNetwork.total_gross_ge_total_final
#print axioms MultiSectorProductionNetwork.factorUse_mono
#print axioms MultiSectorProductionNetwork.factorUse_add
#print axioms MultiSectorProductionNetwork.factorUse_smul
#print axioms MultiSectorProductionNetwork.intermediate_add
#print axioms MultiSectorProductionNetwork.intermediate_smul
#print axioms MultiSectorProductionNetwork.intermediate_mono
#print axioms MultiSectorProductionNetwork.intermediate_zero
#print axioms MultiSectorProductionNetwork.servesDemand_zero
#print axioms MultiSectorProductionNetwork.serves_zero_intermediate
#print axioms MultiSectorProductionNetwork.gross_mono_demand
#print axioms MultiSectorProductionNetwork.factorUse_nonneg
#print axioms MultiSectorProductionNetwork.factorUse_zero
#print axioms MultiSectorProductionNetwork.factorUse_mono_demand
#print axioms MultiSectorProductionNetwork.factorSlack
#print axioms MultiSectorProductionNetwork.slack_nonneg_of_feasible
#print axioms MultiSectorProductionNetwork.feasible_iff_slack_nonneg
#print axioms MultiSectorProductionNetwork.feasible_iff_factor_gate
#print axioms MultiSectorProductionNetwork.feasible_unique
#print axioms MultiSectorProductionNetwork.feasible_iff_unique_gate
#print axioms MultiSectorProductionNetwork.value_added_eq_final_value
#print axioms MultiSectorProductionNetwork.factor_payment_identity
#print axioms MultiSectorProductionNetwork.price_exists
#print axioms MultiSectorProductionNetwork.price_unique
#print axioms MultiSectorProductionNetwork.productive_transpose_one_add_zero
#print axioms MultiSectorProductionNetwork.price_exists_unique
#print axioms MultiSectorProductionNetwork.valueAdded_of_price
#print axioms MultiSectorProductionNetwork.factor_payment_of_prices
#print axioms MultiSectorProductionNetwork.headline_package
#print axioms MultiSectorProductionNetwork.negative_price_not_unique_without_productivity
#print axioms MultiSectorProductionNetwork.gateFailureNetwork
#print axioms MultiSectorProductionNetwork.negative_productive_not_feasible
#print axioms MultiSectorProductionNetwork.unproductiveNetwork
#print axioms MultiSectorProductionNetwork.negative_unproductive_no_output
#print axioms MultiSectorProductionNetwork.witnessNetwork
#print axioms MultiSectorProductionNetwork.witness_two_sector
#print axioms MultiSectorProductionNetwork.witness_transposed_productive
#print axioms MultiSectorProductionNetwork.witness_price
#print axioms MultiSectorProductionNetwork.witness_headline
