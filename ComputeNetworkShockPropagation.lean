/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import ProductiveNetwork
import NetworkResilience
import IntegratedNetwork
import SupplyChainRisk
import StochasticComputeDispatch
import StochasticComputeSolvency

/-!
# Compute network shock propagation (Stage 1203)

Compute operators buy compute services from each other: dispatch,
hosting, verification and settlement at one node are inputs to
services at another. This stage puts the stochastic compute nodes of
Stages 1187–1192 on the input–output network of Stages 1070/1078/1081
and asks how a shock at some nodes propagates to gross output,
prices and system shortfall, and how the financing link between
nodes changes the transmission.

Nodes are `J`, `A g j` is the compute service `g` used per unit of
gross output at `j`, final demand is `c`, and gross output `x`
serves the network when `x = A x + c` (`Serves`), the Leontief form
of Stage 1070.

**Results.**

* `propagation_multiplier`: a non-negative final-demand shock `Δf`
  raises gross output node by node by at least the direct shock,
  `Δf j ≤ x' j - x j`; total gross response is at least total direct
  response, with equality exactly when the induced input requirement
  `A (x' - x)` is zero at every node; with no network (`A = 0`) the
  response is the shock itself (regression). The excess over the
  direct shock is also a lower bound on the node shortfall against
  baseline capacity, `∑ j, Δf j ≤ nodeShortfall x' x`.
* `demand_drop_bounded_compute`: a demand drop `c' ≤ c` is served by
  gross outputs with `0 ≤ x' ≤ x` node by node (Stage 1078
  `demand_drop_bounded` instantiated on compute nodes), so total
  output loss is bounded by baseline total output.
* `propagation_bound_margin`: with column sums of `A` at most
  `ρ < 1` (a quantitative productivity margin), total output loss
  satisfies `(1 - ρ) * ∑ j, (x j - x' j) ≤ ∑ j, (c j - c' j)`: the
  Leontief multiplier on a demand drop is at most `1 / (1 - ρ)`,
  and the bound tightens as the margin `1 - ρ` grows.
* `technology_shock_transmission`: a unit-cost increase anywhere
  (the cost vector `w * l` rising node by node, as a Stage 1188
  technology state raises unit requirements) raises the ownership
  price at every node, `p ≤ p'`, under the scaled productivity
  hypothesis of Stage 1081; the increase in final-demand value is
  exactly the owners' residual increase plus the unit-cost increase
  on gross output (Stage 1081 `income_identity` at both prices).
  Incidence therefore lands downstream on users through prices and
  on owners through the residual, not on the shocked node alone.
* `ownership_vs_debt_links`: along a chain of nodes, ownership links
  transmit proportional loss without cut-off — every downstream node
  receives a positive payment whenever shares are positive and the
  first node earns (Stage 1076 `own_reaches`), and total ownership
  payments never exceed revenue earned upstream (`own_total_le`) —
  while a debt link cuts off: a shortfall at link `k` pays the next
  creditor less than promised (`debt_cut_off`). Propagation is
  continuous under equity links and discontinuous at the default
  threshold under fixed claims.
* `network_shortfall_mass`: expected system shortfall (Stage 1191
  `shortfallMass`) is monotone in capacity loss `ℓ`; a loss that
  falls only in states where demand already binds passes through in
  full, raising expected shortfall by exactly `∑ s, μ s * ℓ s`,
  while a loss absorbed by slack in every state leaves expected
  shortfall unchanged. Common-mode losses, which bind exactly when
  demand is high, therefore dominate equal-sized losses absorbed by
  slack.
* `network_amplification` (NEGATIVE): the multiplier is not bounded
  by diversification. Already for a single self-input node with
  coefficient `r < 1` (productive for every such `r`), unit final
  demand requires gross output `1 / (1 - r)`, which exceeds any
  bound as the productivity margin `1 - r` shrinks; at `r = 1` no
  non-negative gross output serves unit demand at all (Stage 1078
  `unproductive_fails`). Dense links near the productivity boundary
  amplify small node shocks without bound.
* `local_viability_not_system_viability` (NEGATIVE): every node
  law-solvent in the sense of Stage 1192 does not imply zero system
  shortfall. Local solvency is a statement about node cash on the
  support of the law; system shortfall is a statement about
  aggregate capacity against demand, and propagation can bind the
  second while the first holds at every node. This is the input
  Stage 1204 needs: system viability is not the conjunction of
  project viabilities.

**Built on earlier stages.** Stage 1070 `ProductiveNetwork`
(`network_output`, `leontief_unique`, `fixed_nonpos`,
`value_added_identity`); Stage 1078 `NetworkResilience`
(`output_mono_demand`, `demand_drop_bounded`, `unproductive_fails`);
Stage 1081 `IntegratedNetwork` (`network_equilibrium`,
`income_identity`, `owners_get_residual`); Stage 1076
`SupplyChainRisk` (`own_reaches`, `own_total_le`, `debt_cut_off`);
Stage 1191 `StochasticComputeDispatch` (`shortfallMass`); Stage 1192
`StochasticComputeSolvency` (`LawSolvent`); Stage 1188 technology
states enter as the unit-cost increase in
`technology_shock_transmission`. Stages 1201 (loss incidence) and
1202 (common-mode failures) are not yet in `formal/`; incidence is
stated through the price/residual channels above and common-mode
loss through the binding-state capacity loss in
`network_shortfall_mass`, so both can be slotted in later without
restatement.

**Supplied:** the network matrix `A` and its productivity, node
shock processes (demand shock `Δf`, unit-cost increase, capacity
loss `ℓ` by state), the law `μ`, and link types along the chain.
**Derived:** the multiplier and its equality case, the margin bound,
price transmission and its incidence identity, the equity/debt
transmission contrast, expected shortfall pass-through, and the two
NEGATIVE boundaries.

**Status: PARTIAL.** Finite network, fixed coefficients: no
substitution between inputs, no endogenous network formation, no
cyclic claims clearing beyond the Leontief form, and productivity
of `A` (and of its scaled transpose for prices) is assumed, not
derived. Shocks are node demand, unit cost and capacity; joint
shock laws across nodes beyond the binding/slack distinction are
not modelled.

**Not claimed here.** That local solvency plus a reserve bounds
system shortfall (Stage 1204). That ownership links make the system
viable, only that they do not cut off. Any number about a real
network.
-/

noncomputable section
open scoped BigOperators

namespace ComputeNetworkShockPropagation

open SelfReproduction

variable {J S : Type*} [Fintype J] [Fintype S]

/-- Gross output `x` serves final demand `c` on the network `A`:
`x j = (A x) j + c j` at every node, the Leontief form of
Stage 1070. -/
def Serves (A : J → J → ℝ) (c x : J → ℝ) : Prop :=
  ∀ j, x j = mulVec A x j + c j

/-- Total node shortfall of gross output `x` against node capacities
`cap`: the sum over nodes of unmet gross requirement. -/
def nodeShortfall (x cap : J → ℝ) : ℝ :=
  ∑ j, max (x j - cap j) 0

/-- **Propagation multiplier.** A non-negative final-demand shock
raises gross output at every node by at least the direct shock; the
total response is at least the total direct shock, with equality
exactly when the induced input requirement vanishes; with no
network the response is the shock itself. -/
theorem propagation_multiplier {A : J → J → ℝ} {f Δf x x' : J → ℝ}
    (hA : ∀ g j, 0 ≤ A g j) (hP : Productive A)
    (hΔ : ∀ j, 0 ≤ Δf j)
    (hx : Serves A f x) (hx' : Serves A (fun j => f j + Δf j) x') :
    (∀ j, Δf j ≤ x' j - x j) ∧
    (∑ j, Δf j ≤ ∑ j, (x' j - x j)) ∧
    (∑ j, Δf j ≤ nodeShortfall x' x) ∧
    ((∑ j, Δf j = ∑ j, (x' j - x j)) ↔
      ∀ j, mulVec A (fun k => x' k - x k) j = 0) ∧
    ((∀ g j, A g j = 0) → ∀ j, x' j - x j = Δf j) := by
  have hdeq : ∀ j, x' j - x j
      = mulVec A (fun k => x' k - x k) j + Δf j := fun j => by
    rw [ProductiveNetwork.mulVec_sub A x' x j, hx j, hx' j]; ring
  have hmono : ∀ j, Δf j ≤ x' j - x j := by
    have hle := ProductiveNetwork.fixed_nonpos (A := A)
      (d := fun j => Δf j - (x' j - x j)) hA hP (fun j => by
        rw [ProductiveNetwork.mulVec_sub A Δf (fun k => x' k - x k) j]
        have h1 : 0 ≤ mulVec A Δf j :=
          Finset.sum_nonneg fun k _ => mul_nonneg (hA j k) (hΔ k)
        have h2 := hdeq j
        linarith)
    intro j
    have := hle j
    linarith
  have hmul_nonneg : ∀ j, 0 ≤ mulVec A (fun k => x' k - x k) j :=
    fun j => Finset.sum_nonneg fun k _ =>
      mul_nonneg (hA j k) (le_trans (hΔ k) (hmono k))
  refine ⟨hmono, Finset.sum_le_sum fun j _ => hmono j, ?_, ?_, ?_⟩
  · unfold nodeShortfall
    exact Finset.sum_le_sum fun j _ =>
      le_trans (hmono j) (le_max_left _ _)
  · constructor
    · intro heq
      have hsum : ∑ j, mulVec A (fun k => x' k - x k) j = 0 := by
        have h1 : ∑ j, (x' j - x j)
            = ∑ j, mulVec A (fun k => x' k - x k) j + ∑ j, Δf j := by
          rw [← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun j _ => hdeq j
        linarith
      have := (Finset.sum_eq_zero_iff_of_nonneg
        (s := Finset.univ)
        (f := fun j => mulVec A (fun k => x' k - x k) j)
        (fun j _ => hmul_nonneg j)).mp hsum
      exact fun j => this j (Finset.mem_univ j)
    · intro hzero
      refine Finset.sum_congr rfl fun j _ => ?_
      have h2 := hdeq j
      rw [hzero j] at h2
      linarith
  · intro hA0 j
    have h2 := hdeq j
    have h3 : mulVec A (fun k => x' k - x k) j = 0 := by
      unfold mulVec
      exact Finset.sum_eq_zero fun k _ => by rw [hA0 j k]; ring
    rw [h3] at h2
    linarith

/-- **Demand drop bounded on compute nodes.** A demand drop is
served by gross outputs between zero and baseline at every node
(Stage 1078 `demand_drop_bounded`), so total output loss is bounded
by baseline total output. -/
theorem demand_drop_bounded_compute {A : J → J → ℝ} {c c' : J → ℝ}
    (hA : ∀ g j, 0 ≤ A g j) (hP : Productive A)
    (hc : ∀ g, 0 ≤ c g) (hc' : ∀ g, 0 ≤ c' g)
    (hcc : ∀ g, c' g ≤ c g) :
    ∃ x x' : J → ℝ, Serves A c x ∧ Serves A c' x' ∧
      (∀ g, 0 ≤ x' g ∧ x' g ≤ x g) ∧ ∑ g, x' g ≤ ∑ g, x g := by
  obtain ⟨x, ⟨hx0, hx⟩, -⟩ :=
    ProductiveNetwork.network_output (A := A) (c := c) hA hP hc
  obtain ⟨x', ⟨hx'0, hx'⟩, -⟩ :=
    ProductiveNetwork.network_output (A := A) (c := c') hA hP hc'
  have hbound : ∀ g, 0 ≤ x' g ∧ x' g ≤ x g := fun g =>
    NetworkResilience.demand_drop_bounded (A := A) (c := c) (c' := c')
      (x := x) (x' := x') hA hP hc' hcc hx hx' g
  exact ⟨x, x', hx, hx', hbound,
    Finset.sum_le_sum fun g _ => (hbound g).2⟩

/-- **Margin bound on propagation.** With column sums of `A` at most
`ρ < 1`, total output loss from a demand drop is at most the total
demand drop divided by the productivity margin `1 - ρ`. -/
theorem propagation_bound_margin {A : J → J → ℝ} {c c' x x' : J → ℝ}
    {ρ : ℝ}
    (hA : ∀ g j, 0 ≤ A g j) (hP : Productive A) (hρ : ρ < 1)
    (hcol : ∀ j, ∑ g, A g j ≤ ρ)
    (hcc : ∀ g, c' g ≤ c g)
    (hx : Serves A c x) (hx' : Serves A c' x') :
    (1 - ρ) * ∑ j, (x j - x' j) ≤ ∑ j, (c j - c' j) := by
  have he_nonneg : ∀ j, 0 ≤ x j - x' j := fun j => by
    have := NetworkResilience.output_mono_demand (A := A) (c := c')
      (c' := c) (x := x') (x' := x) hA hP hcc hx' hx j
    linarith
  have heeq : ∀ j, x j - x' j
      = mulVec A (fun k => x k - x' k) j + (c j - c' j) := fun j => by
    rw [ProductiveNetwork.mulVec_sub A x x' j, hx j, hx' j]; ring
  have hsum_eq : ∑ j, (x j - x' j)
      = ∑ j, mulVec A (fun k => x k - x' k) j + ∑ j, (c j - c' j) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => heeq j
  have hswap : ∑ g, mulVec A (fun k => x k - x' k) g
      = ∑ j, (∑ g, A g j) * (x j - x' j) := by
    unfold mulVec
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ => (Finset.sum_mul _ _ _).symm
  have hbound : ∑ j, mulVec A (fun k => x k - x' k) j
      ≤ ρ * ∑ j, (x j - x' j) := by
    rw [hswap, Finset.mul_sum]
    exact Finset.sum_le_sum fun j _ =>
      mul_le_mul_of_nonneg_right (hcol j) (he_nonneg j)
  have hexpand : (1 - ρ) * ∑ j, (x j - x' j)
      = ∑ j, (x j - x' j) - ρ * ∑ j, (x j - x' j) := by ring
  linarith

/-- **Technology shock transmission through prices.** A unit-cost
increase at any nodes raises the ownership price at every node; the
final-demand value increase is exactly the owners' residual
increase plus the unit-cost increase on gross output. -/
theorem technology_shock_transmission {A : J → J → ℝ}
    {π w w' : ℝ} {l l' p p' c x : J → ℝ}
    (hA : ∀ g j, 0 ≤ A g j) (hπ : 0 ≤ π)
    (hPπ : Productive (fun j g => (1 + π) * A g j))
    (hp : ∀ j, p j = (1 + π) * vecMul p A j + w * l j)
    (hp' : ∀ j, p' j = (1 + π) * vecMul p' A j + w' * l' j)
    (hcost : ∀ j, w * l j ≤ w' * l' j)
    (hc : ∀ g, 0 ≤ c g) (hx : Serves A c x) :
    (∀ j, p j ≤ p' j) ∧
    (∑ g, p g * c g ≤ ∑ g, p' g * c g) ∧
    (∑ g, p' g * c g - ∑ g, p g * c g
      = π * (∑ j, vecMul p' A j * x j - ∑ j, vecMul p A j * x j)
        + (w' * ∑ j, l' j * x j - w * ∑ j, l j * x j)) := by
  have hvec_sub : ∀ j, vecMul (fun k => p k - p' k) A j
      = vecMul p A j - vecMul p' A j := fun j => by
    unfold vecMul
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun k _ => by ring
  have hmul_eq : ∀ j,
      mulVec (fun j g => (1 + π) * A g j) (fun k => p k - p' k) j
        = (1 + π) * vecMul (fun k => p k - p' k) A j := fun j => by
    unfold mulVec vecMul
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => by ring
  have hmono : ∀ j, p j ≤ p' j := by
    have hle := ProductiveNetwork.fixed_nonpos
      (A := fun j g => (1 + π) * A g j)
      (d := fun j => p j - p' j)
      (fun j g => mul_nonneg (by linarith) (hA g j)) hPπ (fun j => by
        have heq : (1 + π) * vecMul p A j + w * l j
            - ((1 + π) * vecMul p' A j + w' * l' j)
            = (1 + π) * (vecMul p A j - vecMul p' A j)
              + (w * l j - w' * l' j) := by ring
        rw [hmul_eq j, hvec_sub j, hp j, hp' j, heq]
        have h1 := hcost j
        linarith)
    intro j
    have := hle j
    linarith
  refine ⟨hmono, ?_, ?_⟩
  · exact Finset.sum_le_sum fun g _ =>
      mul_le_mul_of_nonneg_right (hmono g) (hc g)
  · have hid := IntegratedNetwork.income_identity (A := A) (π := π)
      (w := w) (l := l) (p := p) (c := c) (x := x) hp hx
    have hid' := IntegratedNetwork.income_identity (A := A) (π := π)
      (w := w') (l := l') (p := p') (c := c) (x := x) hp' hx
    linarith

/-- **Ownership versus debt links.** Ownership links transmit
proportional loss to every downstream node without cut-off and never
pay out more than was earned upstream; a debt link cuts off at the
first shortfall. -/
theorem ownership_vs_debt_links {Y a P : ℕ → ℝ} {k : ℕ}
    (hY : ∀ k, 0 ≤ Y k) (ha : ∀ k, 0 < a k) (ha1 : ∀ k, a k ≤ 1)
    (hY0 : 0 < Y 0)
    (hk : Y k + DebtCascade.pD Y P k < P k) :
    (∀ k, 0 < DebtCascade.pO Y a (k + 1)) ∧
    (∀ n, DebtCascade.pO Y a n ≤ ∑ i ∈ Finset.range n, Y i) ∧
    DebtCascade.pD Y P (k + 1) < P k :=
  ⟨SupplyChainRisk.own_reaches (Y := Y) (a := a) hY ha hY0,
    SupplyChainRisk.own_total_le (Y := Y) (a := a) hY
      (fun k => (ha k).le) ha1,
    SupplyChainRisk.debt_cut_off (Y := Y) (P := P) (k := k) hk⟩

/-- **Expected system shortfall under node capacity loss.** Capacity
loss never reduces expected shortfall; loss falling in binding
states passes through in full, loss absorbed by slack does not
register at all. Common-mode loss dominates slack-absorbed loss. -/
theorem network_shortfall_mass {μ cap M ℓ : S → ℝ}
    (hμ : ∀ s, 0 ≤ μ s) (hℓ : ∀ s, 0 ≤ ℓ s) :
    (StochasticComputeDispatch.shortfallMass μ cap M
      ≤ StochasticComputeDispatch.shortfallMass μ
          (fun s => cap s - ℓ s) M) ∧
    ((∀ s, cap s ≤ M s) →
      StochasticComputeDispatch.shortfallMass μ (fun s => cap s - ℓ s) M
        = StochasticComputeDispatch.shortfallMass μ cap M
          + ∑ s, μ s * ℓ s) ∧
    ((∀ s, M s + ℓ s ≤ cap s) →
      StochasticComputeDispatch.shortfallMass μ (fun s => cap s - ℓ s) M
        = StochasticComputeDispatch.shortfallMass μ cap M) := by
  refine ⟨?_, ?_, ?_⟩
  · unfold StochasticComputeDispatch.shortfallMass
    exact Finset.sum_le_sum fun s _ =>
      mul_le_mul_of_nonneg_left
        (max_le_max (by have := hℓ s; linarith) le_rfl) (hμ s)
  · intro hbind
    unfold StochasticComputeDispatch.shortfallMass
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun s _ => ?_
    have h1 : max (M s - (cap s - ℓ s)) 0 = M s - (cap s - ℓ s) :=
      max_eq_left (by have h2 := hbind s; have h3 := hℓ s; linarith)
    have h2 : max (M s - cap s) 0 = M s - cap s :=
      max_eq_left (by have h3 := hbind s; linarith)
    rw [h1, h2]; ring
  · intro hslack
    unfold StochasticComputeDispatch.shortfallMass
    refine Finset.sum_congr rfl fun s _ => ?_
    have h1 : max (M s - (cap s - ℓ s)) 0 = 0 :=
      max_eq_right (by have h2 := hslack s; linarith)
    have h2 : max (M s - cap s) 0 = 0 :=
      max_eq_right (by have h3 := hslack s; have h4 := hℓ s; linarith)
    rw [h1, h2]

/-- **NEGATIVE: amplification near the productivity boundary.** For
every bound there is a productive single-node network whose unit
final demand requires gross output above the bound; at the boundary
itself no non-negative gross output serves unit demand. -/
theorem network_amplification :
    (∀ B : ℝ, ∃ r : ℝ, 0 ≤ r ∧ r < 1 ∧
      Productive (fun _ _ : Unit => r) ∧
      ∃ x : Unit → ℝ, (∀ j, 0 ≤ x j) ∧
        Serves (fun _ _ : Unit => r) (fun _ => 1) x ∧ B < x Unit.unit) ∧
    ¬ ∃ x : Unit → ℝ, (∀ j, 0 ≤ x j) ∧
      Serves (fun _ _ : Unit => 1) (fun _ => 1) x := by
  constructor
  · intro B
    refine ⟨|B| / (|B| + 1), div_nonneg (abs_nonneg B) (by
      have := abs_nonneg B; linarith), ?_, ?_, fun _ => |B| + 1, ?_, ?_, ?_⟩
    · rw [div_lt_one (by have := abs_nonneg B; linarith)]
      have := abs_nonneg B; linarith
    · refine ⟨fun _ => 1, fun _ => one_pos, fun j => ?_⟩
      have hmul : mulVec (fun _ _ : Unit => |B| / (|B| + 1))
          (fun _ => (1 : ℝ)) j = |B| / (|B| + 1) := by
        simp [mulVec, Fintype.sum_unique]
      rw [hmul, div_lt_one (by have := abs_nonneg B; linarith)]
      have := abs_nonneg B; linarith
    · intro j
      have := abs_nonneg B; linarith
    · intro j
      have hmul : mulVec (fun _ _ : Unit => |B| / (|B| + 1))
          (fun _ => |B| + 1) j = |B| := by
        have h1 : |B| / (|B| + 1) * (|B| + 1) = |B| :=
          div_mul_cancel₀ _ (ne_of_gt (by have := abs_nonneg B; linarith))
        simp only [mulVec, Fintype.sum_unique]
        exact h1
      show |B| + 1 = mulVec (fun _ _ : Unit => |B| / (|B| + 1))
          (fun _ => |B| + 1) j + 1
      rw [hmul]; ring
    · have h1 := le_abs_self B
      show B < |B| + 1
      linarith
  · exact NetworkResilience.unproductive_fails
      (A := fun _ _ : Unit => (1 : ℝ)) (q := fun _ => (1 : ℝ))
      (c := fun _ => (1 : ℝ))
      (fun j => by simp [vecMul])
      (by simp)

/-- **NEGATIVE: local viability is not system viability.** Every node
law-solvent (Stage 1192) does not imply zero expected system
shortfall (Stage 1191): node cash and aggregate capacity against
demand are different statements, and propagation binds the second
while the first holds everywhere. -/
theorem local_viability_not_system_viability :
    ¬ ∀ (μ : Unit → ℝ) (cash : Unit → Unit → ℝ) (cap M : Unit → ℝ),
      (∀ j, StochasticComputeSolvency.LawSolvent μ (cash j)) →
      StochasticComputeDispatch.shortfallMass μ cap M = 0 := by
  intro h
  have h1 := h (fun _ => 1) (fun _ _ => 0) (fun _ => 0) (fun _ => 1)
    (fun j s _ => le_refl 0)
  simp [StochasticComputeDispatch.shortfallMass, Fintype.sum_unique] at h1

end ComputeNetworkShockPropagation

#print axioms ComputeNetworkShockPropagation.Serves
#print axioms ComputeNetworkShockPropagation.nodeShortfall
#print axioms ComputeNetworkShockPropagation.propagation_multiplier
#print axioms ComputeNetworkShockPropagation.demand_drop_bounded_compute
#print axioms ComputeNetworkShockPropagation.propagation_bound_margin
#print axioms ComputeNetworkShockPropagation.technology_shock_transmission
#print axioms ComputeNetworkShockPropagation.ownership_vs_debt_links
#print axioms ComputeNetworkShockPropagation.network_shortfall_mass
#print axioms ComputeNetworkShockPropagation.network_amplification
#print axioms ComputeNetworkShockPropagation.local_viability_not_system_viability
