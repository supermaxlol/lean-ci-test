/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import InterestFreeImplementation
import EquityImplementsAD

/-!
# Decentralised equilibrium implementation (Stage 1387)

Roadmap 1367--1416, Milestone 15 (1387--1391), Stage 1387, the milestone opener:
conditions under which decentralised decisions implement the intended equilibrium.
The landed base already decentralises a planner optimum at the prices the path
generates, for log utility (`RamseyDecentral.planner_is_equilibrium`,
`RamseyDecentral.equilibrium_is_planner`, Stage 1002) and for any concave utility
with Euler supergradients and transversality (`ConcaveDecentral.planner_is_equilibrium`,
`ConcaveDecentral.equilibrium_is_planner`, Stage 1119), restates markets, transfers
and welfare for the productive-ownership economy (`DecentralWelfare`, Stage 1026),
shows spanning interest-free contracts implement every Arrow--Debreu equilibrium
(`InterestFreeImpl.implement`, `InterestFreeImpl.budget_eq`, Stage 320), and shows
the complete-markets log equilibrium is pure ownership
(`EquityImplementsAD.equity_equilibrium`, Stage 266). No landed stage isolates, in
one restricted class, exactly which conditions on price, clearing, budget and
participation are jointly necessary and sufficient for decentralised best responses
to land on the intended allocation, nor measures the loss when they fail. This stage
does that, and proves price alignment alone is not enough.

An `ImplementationEconomy` has a private benefit intercept, a curvature, a marginal
resource cost, a per-unit externality the decision-maker does not internalise, the
price agents face, an agent count, a total resource, per-agent endowment income, an
outside option, a transaction wedge and a price-perception error. Each agent chooses
a quantity maximising a quadratic payoff net of the price; the intended allocation
maximises social surplus including the externality. Agents are identical and the
allocation variable is the common quantity, so this is the symmetric interior class.

**Results.**

* `best_response_characterisation`: payoff is the optimum value minus half the
  curvature times the squared deviation from the best response
  `(benefit - price) / curvature`; the best response is the unique maximiser, and
  the first-order condition `benefit - curvature * x - price = 0` holds exactly
  there. Decentralised choice is pinned by the price agents face.
* `social_optimum_characterisation`: social surplus is its maximum minus half the
  curvature times the squared deviation from the intended allocation
  `(benefit + externality - cost) / curvature`; the intended allocation is the
  unique surplus maximiser, with first-order condition
  `benefit + externality - curvature * x - cost = 0` exactly there.
* `price_alignment_iff_and_gap`: best response equals intended allocation exactly
  when the price equals cost minus externality, the Pigouvian price. The gap is
  exactly `(cost - externality - price) / curvature`: a price below the Pigouvian
  level over-provides, above it under-provides, and a positive externality left
  uncorrected at price equal to cost under-provides by `externality / curvature`.
* `welfare_loss_of_misalignment`: surplus lost at the decentralised allocation is
  exactly half the curvature times the squared gap, equivalently
  `(cost - externality - price) ^ 2 / (2 * curvature)`; the loss is non-negative
  and zero exactly at the Pigouvian price. Misalignment costs quadratically.
* `implementation_conditions`: implementation -- best response on target, aggregate
  allocation clearing the resource, non-negative target, target affordable from
  endowment, participation against the outside option -- holds exactly when the
  price is Pigouvian and the four non-price conditions hold. Each condition is
  necessary; jointly they are sufficient.
* `implementing_price_exists_unique`: exactly one price aligns decentralised choice
  with the target, the Pigouvian price; any other price misses by the exact gap.
  Implementation by price-setting is possible, and the implementing price is unique
  in this class, not a band.
* `clearing_price_compatibility`: the price that clears the resource through best
  responses is `benefit - curvature * resource / agentCount`; it coincides with the
  Pigouvian price exactly when the resource equals the aggregate intended
  allocation. Clearing and alignment are compatible exactly at the intended
  aggregate, and the clearing price falls as the resource grows.
* `budget_participation_and_rebate`: the target is affordable exactly when endowment
  covers the payment; payoff at the best response is
  `(benefit - price) ^ 2 / (2 * curvature)`, so participation is an exact threshold
  on the outside option and a higher price lowers the best-response payoff whenever
  the best response is positive; rebating price revenue lump-sum to agents makes the
  net payment zero, so a rebate-financed price does not bind the budget.
* `frictions_and_compensating_price`: a transaction wedge and a perception error
  shift the chosen allocation by exactly `-(wedge + error) / curvature`; frictions
  are exactly compensated by lowering the posted price by `wedge + error` below the
  Pigouvian level, and the absolute gap is at most the sum of absolute price gap,
  wedge and error over curvature.
* `decentralised_equilibrium_implementation` (headline): unique best response,
  unique intended allocation, alignment exactly at the Pigouvian price with exact
  gap, quadratic welfare loss vanishing exactly there, implementation exactly under
  the five conditions, and the unique implementing price -- the Milestone 15 opener
  package, neighbouring stages 1388--1391 prose-cited only, not imported.
* `uncorrected_externality_NEGATIVE` (NEGATIVE): decentralised choice does not in
  general implement the intended allocation. At price equal to cost, a positive
  externality under-provides and a negative externality over-provides, each with
  strictly positive surplus loss; the universal claim is refuted by explicit
  economies.
* `price_alone_not_enough_NEGATIVE` (NEGATIVE): an exactly Pigouvian price with too
  little resource, too little endowment or too good an outside option does not
  implement: clearing, budget and participation each fail in an explicit economy
  whose price is aligned. Alignment is necessary, not sufficient.
* `frictions_break_implementation_NEGATIVE` (NEGATIVE): at the Pigouvian price, a
  positive transaction wedge with a positive perception error moves the chosen
  allocation strictly below target by the exact friction gap; uncompensated
  frictions break implementation even at the right posted price.
* `cited_implementation_legs`: landed legs cited whole --
  `InterestFreeImpl.budget_eq`, `InterestFreeImpl.implement` (Stage 320),
  `EquityImplementsAD.shares_sum`, `EquityImplementsAD.equity_equilibrium`
  (Stage 266).
* `witness_concrete`: benefit `10`, curvature `2`, cost `4`, externality `2`, price
  `2`, five agents, resource `20`, endowment `10`, outside option `10`, no wedge or
  error: best response and target both `4`, Pigouvian price `2`, aggregate `20`
  clearing, payment `8` within endowment, payoff and surplus both `16`, zero loss,
  clearing price `2`. Uncorrected price `4`: best response `3`, gap `-1`, surplus
  `15`, loss `1`, payoff `9`. Negative externality `-2` at price `4`: target `2`,
  best response `3`, gap `1`. Scarce economy: aligned price `2`, target `4`, but
  aggregate `20` against resource `10`, payment `8` against endowment `4`, payoff
  `16` against outside option `20`. Friction economy: wedge `1`, error `1 / 2`,
  chosen `13 / 4`, gap `-3 / 4`, compensating price `1 / 2`.

**Supplied:** benefit intercept, curvature, marginal cost, externality, price, agent
count, resource, endowment, outside option, transaction wedge, perception error.
**Derived:** best response and its uniqueness, intended allocation and its
uniqueness, the alignment condition and exact gap, quadratic welfare loss, the five
implementation conditions, existence and uniqueness of the implementing price,
clearing-price compatibility, budget and participation thresholds, rebate neutrality,
friction gaps and the compensating price, and all three NEGATIVEs.

**Built on.** `InterestFreeImplementation` (Stage 320) and `EquityImplementsAD`
(Stage 266), cited as proved there, not re-derived. `RamseyDecentral` (Stage 1002),
`ConcaveDecentral` (Stage 1119), `DecentralWelfare` (Stage 1026) and neighbouring
Milestone 15 stages 1388--1391 are prose-cited only, not imported.

**Status: PARTIAL.** The restricted class is complete as stated: identical agents,
quadratic payoff, one quantity, constant externality and marginal cost, interior
best responses, real-valued agent count. Not yet joined: heterogeneous agents and
distribution of the target across them, corners and non-negativity binding on choice,
many goods and relative prices (1388), private information and strategic reporting
(1389), coalitions and entry (1390), the planner-equivalence boundary (1391),
dynamics and price adjustment toward the Pigouvian level, endogenous externality,
join to the landed decentralisation of Stages 1002, 1119 and 1026.

**Not claimed.** The Pigouvian price is an accounting condition in this class, not a
claim that any institution sets or finds it; implementation here is equality of
allocations, not fairness, legitimacy or accountability of the outcome; surplus is
the supplied quadratic, not welfare under risk aversion or distribution weights;
rebate neutrality is budget arithmetic, not a claim rebates are feasible or
incentive-compatible; no number about any real economy, market or policy.
-/

namespace DecentralisedEquilibriumImplementation

open scoped BigOperators

/-- A symmetric decentralised economy: identical agents choose a quantity
against a price; the intended allocation internalises the externality.
Each field on its own line with its own type. -/
structure ImplementationEconomy where
  benefit : ℝ
  curvature : ℝ
  marginalCost : ℝ
  externality : ℝ
  price : ℝ
  agentCount : ℝ
  resource : ℝ
  endowment : ℝ
  outsideOption : ℝ
  transactionWedge : ℝ
  perceptionError : ℝ

#print axioms DecentralisedEquilibriumImplementation.ImplementationEconomy

/-- Quantity an agent chooses when facing price `q`: the interior best
response of the quadratic payoff. -/
noncomputable def allocAtPrice (m : ImplementationEconomy) (q : ℝ) : ℝ :=
  (m.benefit - q) / m.curvature

#print axioms DecentralisedEquilibriumImplementation.allocAtPrice

/-- Decentralised allocation: best response at the price agents face. -/
noncomputable def privateAlloc (m : ImplementationEconomy) : ℝ := allocAtPrice m m.price

#print axioms DecentralisedEquilibriumImplementation.privateAlloc

/-- Intended allocation: surplus-maximising quantity, externality
internalised, marginal cost charged. -/
noncomputable def socialAlloc (m : ImplementationEconomy) : ℝ :=
  (m.benefit + m.externality - m.marginalCost) / m.curvature

#print axioms DecentralisedEquilibriumImplementation.socialAlloc

/-- Pigouvian price: marginal cost minus externality. -/
def pigouvianPrice (m : ImplementationEconomy) : ℝ :=
  m.marginalCost - m.externality

#print axioms DecentralisedEquilibriumImplementation.pigouvianPrice

/-- Agent payoff from quantity `x` at the faced price. -/
noncomputable def payoff (m : ImplementationEconomy) (x : ℝ) : ℝ :=
  m.benefit * x - m.curvature / 2 * x ^ 2 - m.price * x

#print axioms DecentralisedEquilibriumImplementation.payoff

/-- Social surplus from common quantity `x`: benefit plus externality,
minus curvature cost and marginal resource cost. -/
noncomputable def socialSurplus (m : ImplementationEconomy) (x : ℝ) : ℝ :=
  (m.benefit + m.externality) * x - m.curvature / 2 * x ^ 2 -
    m.marginalCost * x

#print axioms DecentralisedEquilibriumImplementation.socialSurplus

/-- Allocation chosen under frictions: wedge and perception error add to
the effective price agents respond to. -/
noncomputable def frictionAlloc (m : ImplementationEconomy) : ℝ :=
  allocAtPrice m (m.price + m.transactionWedge + m.perceptionError)

#print axioms DecentralisedEquilibriumImplementation.frictionAlloc

/-- Decentralised decisions implement the intended equilibrium: best
response on target, aggregate clearing the resource, non-negative target,
target affordable, participation against the outside option. -/
def Implements (m : ImplementationEconomy) : Prop :=
  privateAlloc m = socialAlloc m ∧
  m.agentCount * socialAlloc m = m.resource ∧
  0 ≤ socialAlloc m ∧
  m.price * socialAlloc m ≤ m.endowment ∧
  m.outsideOption ≤ payoff m (socialAlloc m)

#print axioms DecentralisedEquilibriumImplementation.Implements

/-- **Best response characterisation.** Payoff is the value at the best
response minus half the curvature times the squared deviation; the best
response is the unique maximiser and the unique first-order point. -/
theorem best_response_characterisation {m : ImplementationEconomy}
    (ha : 0 < m.curvature) :
    (∀ x : ℝ, payoff m x = payoff m (privateAlloc m) -
      m.curvature / 2 * (x - privateAlloc m) ^ 2) ∧
    (∀ x : ℝ, payoff m x ≤ payoff m (privateAlloc m)) ∧
    (∀ x : ℝ, payoff m x = payoff m (privateAlloc m) ↔ x = privateAlloc m) ∧
    (∀ x : ℝ, m.benefit - m.curvature * x - m.price = 0 ↔
      x = privateAlloc m) ∧
    payoff m (privateAlloc m) =
      (m.benefit - m.price) ^ 2 / (2 * m.curvature) := by
  have hane : m.curvature ≠ 0 := ha.ne'
  have hid : ∀ x : ℝ, payoff m x = payoff m (privateAlloc m) -
      m.curvature / 2 * (x - privateAlloc m) ^ 2 := by
    intro x
    unfold payoff privateAlloc allocAtPrice
    field_simp
    ring
  refine ⟨hid, ?_, ?_, ?_, ?_⟩
  · intro x
    rw [hid x]
    have h : 0 ≤ m.curvature / 2 * (x - privateAlloc m) ^ 2 :=
      mul_nonneg (by linarith) (sq_nonneg _)
    linarith
  · intro x
    rw [hid x]
    constructor
    · intro h
      have h2 : m.curvature / 2 * (x - privateAlloc m) ^ 2 = 0 := by linarith
      have h3 : (x - privateAlloc m) ^ 2 = 0 := by
        rcases mul_eq_zero.mp h2 with h4 | h4
        · exfalso; linarith
        · exact h4
      have h4 : x - privateAlloc m = 0 :=
        (pow_eq_zero_iff (by norm_num : (2:ℕ) ≠ 0)).mp h3
      linarith
    · intro h
      rw [h]; simp
  · intro x
    unfold privateAlloc allocAtPrice
    constructor
    · intro h
      rw [eq_div_iff hane]
      linarith
    · intro h
      rw [eq_div_iff hane] at h
      linarith
  · unfold payoff privateAlloc allocAtPrice
    field_simp
    ring

#print axioms DecentralisedEquilibriumImplementation.best_response_characterisation

/-- **Social optimum characterisation.** Surplus is its maximum minus half
the curvature times the squared deviation from the intended allocation;
the intended allocation is the unique maximiser and first-order point. -/
theorem social_optimum_characterisation {m : ImplementationEconomy}
    (ha : 0 < m.curvature) :
    (∀ x : ℝ, socialSurplus m x = socialSurplus m (socialAlloc m) -
      m.curvature / 2 * (x - socialAlloc m) ^ 2) ∧
    (∀ x : ℝ, socialSurplus m x ≤ socialSurplus m (socialAlloc m)) ∧
    (∀ x : ℝ, socialSurplus m x = socialSurplus m (socialAlloc m) ↔
      x = socialAlloc m) ∧
    (∀ x : ℝ, m.benefit + m.externality - m.curvature * x -
      m.marginalCost = 0 ↔ x = socialAlloc m) ∧
    socialSurplus m (socialAlloc m) =
      (m.benefit + m.externality - m.marginalCost) ^ 2 /
        (2 * m.curvature) := by
  have hane : m.curvature ≠ 0 := ha.ne'
  have hid : ∀ x : ℝ, socialSurplus m x = socialSurplus m (socialAlloc m) -
      m.curvature / 2 * (x - socialAlloc m) ^ 2 := by
    intro x
    unfold socialSurplus socialAlloc
    field_simp
    ring
  refine ⟨hid, ?_, ?_, ?_, ?_⟩
  · intro x
    rw [hid x]
    have h : 0 ≤ m.curvature / 2 * (x - socialAlloc m) ^ 2 :=
      mul_nonneg (by linarith) (sq_nonneg _)
    linarith
  · intro x
    rw [hid x]
    constructor
    · intro h
      have h2 : m.curvature / 2 * (x - socialAlloc m) ^ 2 = 0 := by linarith
      have h3 : (x - socialAlloc m) ^ 2 = 0 := by
        rcases mul_eq_zero.mp h2 with h4 | h4
        · exfalso; linarith
        · exact h4
      have h4 : x - socialAlloc m = 0 :=
        (pow_eq_zero_iff (by norm_num : (2:ℕ) ≠ 0)).mp h3
      linarith
    · intro h
      rw [h]; simp
  · intro x
    unfold socialAlloc
    constructor
    · intro h
      rw [eq_div_iff hane]
      linarith
    · intro h
      rw [eq_div_iff hane] at h
      linarith
  · unfold socialSurplus socialAlloc
    field_simp
    ring

#print axioms DecentralisedEquilibriumImplementation.social_optimum_characterisation

/-- **Price alignment: condition, exact gap, sign regions.** Best response
equals the intended allocation exactly at the Pigouvian price; the gap is
the price shortfall over curvature; below the Pigouvian price agents
over-provide, above it under-provide; an uncorrected positive externality
at price equal to cost under-provides by externality over curvature. -/
theorem price_alignment_iff_and_gap {m : ImplementationEconomy}
    (ha : 0 < m.curvature) :
    privateAlloc m - socialAlloc m =
      (pigouvianPrice m - m.price) / m.curvature ∧
    (privateAlloc m = socialAlloc m ↔ m.price = pigouvianPrice m) ∧
    (m.price < pigouvianPrice m → socialAlloc m < privateAlloc m) ∧
    (pigouvianPrice m < m.price → privateAlloc m < socialAlloc m) ∧
    (m.price = m.marginalCost →
      privateAlloc m - socialAlloc m = -m.externality / m.curvature) ∧
    (m.price = m.marginalCost → 0 < m.externality →
      privateAlloc m < socialAlloc m) ∧
    (m.price = m.marginalCost → m.externality < 0 →
      socialAlloc m < privateAlloc m) := by
  have hane : m.curvature ≠ 0 := ha.ne'
  have hgap : privateAlloc m - socialAlloc m =
      (pigouvianPrice m - m.price) / m.curvature := by
    unfold privateAlloc allocAtPrice socialAlloc pigouvianPrice
    field_simp
    ring
  refine ⟨hgap, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · constructor
    · intro h
      have h2 : (pigouvianPrice m - m.price) / m.curvature = 0 := by
        rw [← hgap, h]; simp
      have h3 : pigouvianPrice m - m.price = 0 := by
        rcases div_eq_zero_iff.mp h2 with h4 | h4
        · exact h4
        · exfalso; exact hane h4
      linarith
    · intro h
      have h2 : privateAlloc m - socialAlloc m = 0 := by
        rw [hgap, h]; simp
      linarith
  · intro h
    have h2 : 0 < (pigouvianPrice m - m.price) / m.curvature :=
      div_pos (by linarith) ha
    linarith
  · intro h
    have h2 : (pigouvianPrice m - m.price) / m.curvature < 0 :=
      div_neg_of_neg_of_pos (by linarith) ha
    linarith
  · intro h
    rw [hgap]
    unfold pigouvianPrice
    rw [h]
    field_simp
    ring
  · intro h he
    have h2 : privateAlloc m - socialAlloc m =
        -m.externality / m.curvature := by
      rw [hgap]
      unfold pigouvianPrice
      rw [h]
      field_simp
      ring
    have h3 : -m.externality / m.curvature < 0 :=
      div_neg_of_neg_of_pos (by linarith) ha
    linarith
  · intro h he
    have h2 : privateAlloc m - socialAlloc m =
        -m.externality / m.curvature := by
      rw [hgap]
      unfold pigouvianPrice
      rw [h]
      field_simp
      ring
    have h3 : 0 < -m.externality / m.curvature :=
      div_pos (by linarith) ha
    linarith

#print axioms DecentralisedEquilibriumImplementation.price_alignment_iff_and_gap

/-- **Welfare loss of misalignment is quadratic.** Surplus lost at the
decentralised allocation is half the curvature times the squared gap,
equivalently the squared price shortfall over twice the curvature;
non-negative, and zero exactly at the Pigouvian price. -/
theorem welfare_loss_of_misalignment {m : ImplementationEconomy}
    (ha : 0 < m.curvature) :
    socialSurplus m (socialAlloc m) - socialSurplus m (privateAlloc m) =
      m.curvature / 2 * (privateAlloc m - socialAlloc m) ^ 2 ∧
    socialSurplus m (socialAlloc m) - socialSurplus m (privateAlloc m) =
      (pigouvianPrice m - m.price) ^ 2 / (2 * m.curvature) ∧
    0 ≤ socialSurplus m (socialAlloc m) - socialSurplus m (privateAlloc m) ∧
    (socialSurplus m (socialAlloc m) - socialSurplus m (privateAlloc m) = 0 ↔
      m.price = pigouvianPrice m) ∧
    (m.price ≠ pigouvianPrice m →
      0 < socialSurplus m (socialAlloc m) -
        socialSurplus m (privateAlloc m)) := by
  have hane : m.curvature ≠ 0 := ha.ne'
  have hsocial := social_optimum_characterisation (m := m) ha
  have hgap := (price_alignment_iff_and_gap (m := m) ha).1
  have hloss : socialSurplus m (socialAlloc m) -
        socialSurplus m (privateAlloc m) =
      m.curvature / 2 * (privateAlloc m - socialAlloc m) ^ 2 := by
    rw [hsocial.1 (privateAlloc m)]
    ring
  have hloss2 : socialSurplus m (socialAlloc m) -
        socialSurplus m (privateAlloc m) =
      (pigouvianPrice m - m.price) ^ 2 / (2 * m.curvature) := by
    rw [hloss, hgap]
    field_simp
  refine ⟨hloss, hloss2, ?_, ?_, ?_⟩
  · rw [hloss]
    exact mul_nonneg (by linarith) (sq_nonneg _)
  · constructor
    · intro h
      rw [hloss2] at h
      have h2 : (pigouvianPrice m - m.price) ^ 2 = 0 := by
        rcases div_eq_zero_iff.mp h with h3 | h3
        · exact h3
        · exfalso; linarith
      have h3 : pigouvianPrice m - m.price = 0 :=
        (pow_eq_zero_iff (by norm_num : (2:ℕ) ≠ 0)).mp h2
      linarith
    · intro h
      rw [hloss2, h]; simp
  · intro h
    rw [hloss2]
    apply div_pos _ (by linarith)
    have hne : pigouvianPrice m - m.price ≠ 0 :=
      sub_ne_zero.mpr (Ne.symm h)
    exact lt_of_le_of_ne (sq_nonneg _) (Ne.symm (pow_ne_zero 2 hne))

#print axioms DecentralisedEquilibriumImplementation.welfare_loss_of_misalignment

/-- **Implementation conditions: necessary and jointly sufficient.**
Implementation holds exactly when the price is Pigouvian and clearing,
non-negativity, budget and participation hold at the target. -/
theorem implementation_conditions {m : ImplementationEconomy}
    (ha : 0 < m.curvature) :
    Implements m ↔
      m.price = pigouvianPrice m ∧
      m.agentCount * socialAlloc m = m.resource ∧
      0 ≤ socialAlloc m ∧
      m.price * socialAlloc m ≤ m.endowment ∧
      m.outsideOption ≤ payoff m (socialAlloc m) := by
  have halign := (price_alignment_iff_and_gap (m := m) ha).2.1
  unfold Implements
  constructor
  · intro h
    exact ⟨halign.mp h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2⟩
  · intro h
    exact ⟨halign.mpr h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2⟩

#print axioms DecentralisedEquilibriumImplementation.implementation_conditions

/-- **The implementing price exists and is unique.** Exactly one posted
price makes decentralised choice land on the target: the Pigouvian price.
Any other price misses by the exact gap, and the gap shrinks one-for-one
in price over curvature. -/
theorem implementing_price_exists_unique {m : ImplementationEconomy}
    (ha : 0 < m.curvature) :
    allocAtPrice m (pigouvianPrice m) = socialAlloc m ∧
    (∀ q : ℝ, allocAtPrice m q = socialAlloc m ↔ q = pigouvianPrice m) ∧
    (∀ q₁ : ℝ, ∀ q₂ : ℝ, allocAtPrice m q₁ = socialAlloc m →
      allocAtPrice m q₂ = socialAlloc m → q₁ = q₂) ∧
    (∀ q : ℝ, allocAtPrice m q - socialAlloc m =
      (pigouvianPrice m - q) / m.curvature) ∧
    (∀ q₁ : ℝ, ∀ q₂ : ℝ, q₁ < q₂ →
      allocAtPrice m q₂ < allocAtPrice m q₁) := by
  have hane : m.curvature ≠ 0 := ha.ne'
  have hgap : ∀ q : ℝ, allocAtPrice m q - socialAlloc m =
      (pigouvianPrice m - q) / m.curvature := by
    intro q
    unfold allocAtPrice socialAlloc pigouvianPrice
    field_simp
    ring
  refine ⟨?_, ?_, ?_, hgap, ?_⟩
  · have h := hgap (pigouvianPrice m)
    simp at h
    linarith
  · intro q
    constructor
    · intro h
      have h2 : (pigouvianPrice m - q) / m.curvature = 0 := by
        have htmp := hgap q
        rw [h] at htmp
        simpa using htmp.symm
      have h3 : pigouvianPrice m - q = 0 := by
        rcases div_eq_zero_iff.mp h2 with h4 | h4
        · exact h4
        · exfalso; exact hane h4
      linarith
    · intro h
      rw [h]
      have h2 := hgap (pigouvianPrice m)
      simp at h2
      linarith
  · intro q₁ q₂ h₁ h₂
    have e₁ : q₁ = pigouvianPrice m := by
      have h : (pigouvianPrice m - q₁) / m.curvature = 0 := by
        have htmp := hgap q₁
        rw [h₁] at htmp
        simpa using htmp.symm
      have h3 : pigouvianPrice m - q₁ = 0 := by
        rcases div_eq_zero_iff.mp h with h4 | h4
        · exact h4
        · exfalso; exact hane h4
      linarith
    have e₂ : q₂ = pigouvianPrice m := by
      have h : (pigouvianPrice m - q₂) / m.curvature = 0 := by
        have htmp := hgap q₂
        rw [h₂] at htmp
        simpa using htmp.symm
      have h3 : pigouvianPrice m - q₂ = 0 := by
        rcases div_eq_zero_iff.mp h with h4 | h4
        · exact h4
        · exfalso; exact hane h4
      linarith
    rw [e₁, e₂]
  · intro q₁ q₂ hq
    unfold allocAtPrice
    exact (div_lt_div_iff_of_pos_right ha).mpr (by linarith)

#print axioms DecentralisedEquilibriumImplementation.implementing_price_exists_unique

/-- **Clearing price and its compatibility with alignment.** Best
responses clear the resource exactly at price
`benefit - curvature * resource / agentCount`; that price is Pigouvian
exactly when the resource is the aggregate intended allocation; a larger
resource means a lower clearing price. -/
theorem clearing_price_compatibility {m : ImplementationEconomy}
    (ha : 0 < m.curvature) (hn : 0 < m.agentCount) :
    (∀ q : ℝ, m.agentCount * allocAtPrice m q = m.resource ↔
      q = m.benefit - m.curvature * m.resource / m.agentCount) ∧
    (m.benefit - m.curvature * m.resource / m.agentCount =
        pigouvianPrice m ↔
      m.resource = m.agentCount * socialAlloc m) ∧
    (m.agentCount * allocAtPrice m (pigouvianPrice m) = m.resource ↔
      m.agentCount * socialAlloc m = m.resource) ∧
    (∀ Y₁ : ℝ, ∀ Y₂ : ℝ, Y₁ < Y₂ →
      m.benefit - m.curvature * Y₂ / m.agentCount <
        m.benefit - m.curvature * Y₁ / m.agentCount) := by
  have hane : m.curvature ≠ 0 := ha.ne'
  have hnn : m.agentCount ≠ 0 := hn.ne'
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro q
    unfold allocAtPrice
    constructor
    · intro h
      have h2 : m.agentCount * (m.benefit - q) = m.resource * m.curvature := by
        field_simp at h
        linarith [h]
      field_simp
      nlinarith [h2]
    · intro h
      rw [h]
      field_simp
      ring
  · unfold socialAlloc pigouvianPrice
    constructor
    · intro h
      field_simp at h ⊢
      nlinarith [h]
    · intro h
      field_simp at h ⊢
      nlinarith [h]
  · have h := (implementing_price_exists_unique (m := m) ha).1
    rw [h]
  · intro Y₁ Y₂ hY
    have h2 : m.curvature * Y₁ / m.agentCount <
        m.curvature * Y₂ / m.agentCount := by
      apply (div_lt_div_iff_of_pos_right hn).mpr
      exact mul_lt_mul_of_pos_left hY ha
    linarith

#print axioms DecentralisedEquilibriumImplementation.clearing_price_compatibility

/-- **Budget, participation and rebate.** Affordability is endowment
covering the payment, with exact slack; participation at the best response
is the outside option below `(benefit - price) ^ 2 / (2 * curvature)`, and
that payoff falls as price rises while the best response is positive;
rebating the payment lump-sum leaves net payment zero and the budget
unbound. -/
theorem budget_participation_and_rebate {m : ImplementationEconomy}
    (ha : 0 < m.curvature) :
    (m.price * socialAlloc m ≤ m.endowment ↔
      0 ≤ m.endowment - m.price * socialAlloc m) ∧
    (0 ≤ m.endowment → ∀ x : ℝ, m.price * x ≤ m.endowment + m.price * x) ∧
    (∀ x : ℝ, m.endowment + m.price * x - m.price * x = m.endowment) ∧
    payoff m (privateAlloc m) =
      (m.benefit - m.price) ^ 2 / (2 * m.curvature) ∧
    (m.outsideOption ≤ payoff m (privateAlloc m) ↔
      m.outsideOption ≤ (m.benefit - m.price) ^ 2 / (2 * m.curvature)) ∧
    (∀ q₁ : ℝ, ∀ q₂ : ℝ, q₁ < q₂ → q₂ < m.benefit →
      (m.benefit - q₂) ^ 2 / (2 * m.curvature) <
        (m.benefit - q₁) ^ 2 / (2 * m.curvature)) ∧
    (0 ≤ m.price → 0 ≤ socialAlloc m → 0 ≤ m.price * socialAlloc m) := by
  have hpay := (best_response_characterisation (m := m) ha).2.2.2.2
  refine ⟨⟨fun h => by linarith, fun h => by linarith⟩, ?_, ?_, hpay,
    by rw [hpay], ?_, ?_⟩
  · intro hend x
    linarith
  · intro x; ring
  · intro q₁ q₂ hq hb
    apply (div_lt_div_iff_of_pos_right (by linarith : (0:ℝ) < 2 * m.curvature)).mpr
    have h1 : 0 < m.benefit - q₂ := by linarith
    have h2 : m.benefit - q₂ < m.benefit - q₁ := by linarith
    nlinarith [mul_pos (show (0:ℝ) < (m.benefit - q₁) + (m.benefit - q₂) by
      linarith) (show (0:ℝ) < (m.benefit - q₁) - (m.benefit - q₂) by
      linarith)]
  · intro hp hx
    exact mul_nonneg hp hx

#print axioms DecentralisedEquilibriumImplementation.budget_participation_and_rebate

/-- **Frictions and the compensating price.** Wedge plus perception error
shift choice by exactly their sum over curvature; posting the Pigouvian
price lowered by wedge plus error restores the target exactly; the
absolute gap is bounded by the absolute frictions and price gap over
curvature. -/
theorem frictions_and_compensating_price {m : ImplementationEconomy}
    (ha : 0 < m.curvature) :
    frictionAlloc m - privateAlloc m =
      -(m.transactionWedge + m.perceptionError) / m.curvature ∧
    frictionAlloc m - socialAlloc m =
      (pigouvianPrice m - m.price - m.transactionWedge -
        m.perceptionError) / m.curvature ∧
    (frictionAlloc m = socialAlloc m ↔
      m.price = pigouvianPrice m - m.transactionWedge -
        m.perceptionError) ∧
    allocAtPrice m (pigouvianPrice m - m.transactionWedge -
        m.perceptionError + m.transactionWedge + m.perceptionError) =
      socialAlloc m ∧
    |frictionAlloc m - socialAlloc m| ≤
      (|pigouvianPrice m - m.price| + |m.transactionWedge| +
        |m.perceptionError|) / m.curvature := by
  have hane : m.curvature ≠ 0 := ha.ne'
  have hgap : frictionAlloc m - socialAlloc m =
      (pigouvianPrice m - m.price - m.transactionWedge -
        m.perceptionError) / m.curvature := by
    unfold frictionAlloc allocAtPrice socialAlloc pigouvianPrice
    field_simp
    ring
  refine ⟨?_, hgap, ?_, ?_, ?_⟩
  · unfold frictionAlloc privateAlloc allocAtPrice
    field_simp
    ring
  · constructor
    · intro h
      have h2 : (pigouvianPrice m - m.price - m.transactionWedge -
          m.perceptionError) / m.curvature = 0 := by
        have htmp := hgap
        rw [h] at htmp
        simpa using htmp.symm
      have h3 : pigouvianPrice m - m.price - m.transactionWedge -
          m.perceptionError = 0 := by
        rcases div_eq_zero_iff.mp h2 with h4 | h4
        · exact h4
        · exfalso; exact hane h4
      linarith
    · intro h
      have h2 := hgap
      rw [h] at h2
      have h3 : (pigouvianPrice m -
            (pigouvianPrice m - m.transactionWedge - m.perceptionError) -
            m.transactionWedge - m.perceptionError) / m.curvature = 0 := by
        have hnum : pigouvianPrice m
            - (pigouvianPrice m - m.transactionWedge
              - m.perceptionError)
            - m.transactionWedge - m.perceptionError = 0 := by
          ring
        rw [hnum, zero_div]
      rw [h3] at h2
      linarith
  · have h := (implementing_price_exists_unique (m := m) ha).1
    have heq : pigouvianPrice m - m.transactionWedge -
          m.perceptionError + m.transactionWedge + m.perceptionError =
        pigouvianPrice m := by ring
    rw [heq]
    exact h
  · rw [hgap, abs_div, abs_of_pos ha]
    apply (div_le_div_iff_of_pos_right ha).mpr
    have h1 := abs_add_le (pigouvianPrice m - m.price)
      (-(m.transactionWedge + m.perceptionError))
    have h2 : pigouvianPrice m - m.price - m.transactionWedge -
        m.perceptionError =
        (pigouvianPrice m - m.price) +
          (-(m.transactionWedge + m.perceptionError)) := by ring
    rw [h2]
    calc |(pigouvianPrice m - m.price) +
            (-(m.transactionWedge + m.perceptionError))|
        ≤ |pigouvianPrice m - m.price| +
            |-(m.transactionWedge + m.perceptionError)| := h1
      _ = |pigouvianPrice m - m.price| +
            |m.transactionWedge + m.perceptionError| := by
          rw [abs_neg]
      _ ≤ |pigouvianPrice m - m.price| + |m.transactionWedge| +
            |m.perceptionError| := by
          have h3 := abs_add_le m.transactionWedge m.perceptionError
          linarith

#print axioms DecentralisedEquilibriumImplementation.frictions_and_compensating_price

/-- Witness economy: benefit `10`, curvature `2`, cost `4`, externality
`2`, Pigouvian price `2`, five agents, resource `20`, endowment `10`,
outside option `10`, no frictions. Implementation holds here. -/
def witnessEconomy : ImplementationEconomy where
  benefit := 10
  curvature := 2
  marginalCost := 4
  externality := 2
  price := 2
  agentCount := 5
  resource := 20
  endowment := 10
  outsideOption := 10
  transactionWedge := 0
  perceptionError := 0

#print axioms DecentralisedEquilibriumImplementation.witnessEconomy

/-- Uncorrected economy: price equal to cost `4`, positive externality
`2` not internalised, so agents under-provide. -/
def uncorrectedEconomy : ImplementationEconomy where
  benefit := 10
  curvature := 2
  marginalCost := 4
  externality := 2
  price := 4
  agentCount := 5
  resource := 20
  endowment := 10
  outsideOption := 10
  transactionWedge := 0
  perceptionError := 0

#print axioms DecentralisedEquilibriumImplementation.uncorrectedEconomy

/-- Over-provision economy: negative externality `-2` at price equal to
cost `4`, so agents over-provide. -/
def overProvisionEconomy : ImplementationEconomy where
  benefit := 10
  curvature := 2
  marginalCost := 4
  externality := -2
  price := 4
  agentCount := 5
  resource := 20
  endowment := 10
  outsideOption := 10
  transactionWedge := 0
  perceptionError := 0

#print axioms DecentralisedEquilibriumImplementation.overProvisionEconomy

/-- Scarce economy: price exactly Pigouvian, but resource `10`,
endowment `4` and outside option `20` each block implementation. -/
def scarceEconomy : ImplementationEconomy where
  benefit := 10
  curvature := 2
  marginalCost := 4
  externality := 2
  price := 2
  agentCount := 5
  resource := 10
  endowment := 4
  outsideOption := 20
  transactionWedge := 0
  perceptionError := 0

#print axioms DecentralisedEquilibriumImplementation.scarceEconomy

/-- Friction economy: Pigouvian posted price `2`, wedge `1`, perception
error `1 / 2`, so chosen allocation falls short of target. -/
noncomputable def frictionEconomy : ImplementationEconomy where
  benefit := 10
  curvature := 2
  marginalCost := 4
  externality := 2
  price := 2
  agentCount := 5
  resource := 20
  endowment := 10
  outsideOption := 10
  transactionWedge := 1
  perceptionError := 1 / 2

#print axioms DecentralisedEquilibriumImplementation.frictionEconomy

/-- **NEGATIVE: uncorrected externalities are not implemented.** It is
false that decentralised choice always lands on the intended allocation:
at price equal to cost a positive externality under-provides and a
negative externality over-provides, each at strictly positive surplus
loss. Decentralisation implements only under alignment. -/
theorem uncorrected_externality_NEGATIVE :
    ¬ (∀ m : ImplementationEconomy, 0 < m.curvature →
      privateAlloc m = socialAlloc m) ∧
    privateAlloc uncorrectedEconomy = 3 ∧
    socialAlloc uncorrectedEconomy = 4 ∧
    privateAlloc uncorrectedEconomy < socialAlloc uncorrectedEconomy ∧
    socialSurplus uncorrectedEconomy (socialAlloc uncorrectedEconomy) -
        socialSurplus uncorrectedEconomy (privateAlloc uncorrectedEconomy) =
      1 ∧
    privateAlloc overProvisionEconomy = 3 ∧
    socialAlloc overProvisionEconomy = 2 ∧
    socialAlloc overProvisionEconomy < privateAlloc overProvisionEconomy ∧
    0 < socialSurplus overProvisionEconomy (socialAlloc overProvisionEconomy) -
      socialSurplus overProvisionEconomy (privateAlloc overProvisionEconomy) := by
  have hneg : ¬ (∀ m : ImplementationEconomy, 0 < m.curvature →
      privateAlloc m = socialAlloc m) := by
    intro h
    have h2 := h uncorrectedEconomy (by norm_num [uncorrectedEconomy])
    norm_num [uncorrectedEconomy, privateAlloc, allocAtPrice, socialAlloc] at h2
  refine ⟨hneg, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [uncorrectedEconomy, overProvisionEconomy, privateAlloc,
      allocAtPrice, socialAlloc, socialSurplus]

#print axioms DecentralisedEquilibriumImplementation.uncorrected_externality_NEGATIVE

/-- **NEGATIVE: price alignment alone does not implement.** The scarce
economy posts exactly the Pigouvian price and best response is on target,
yet clearing, budget and participation all fail, so implementation fails.
The non-price conditions are independent requirements. -/
theorem price_alone_not_enough_NEGATIVE :
    scarceEconomy.price = pigouvianPrice scarceEconomy ∧
    privateAlloc scarceEconomy = socialAlloc scarceEconomy ∧
    socialAlloc scarceEconomy = 4 ∧
    scarceEconomy.agentCount * socialAlloc scarceEconomy = 20 ∧
    scarceEconomy.agentCount * socialAlloc scarceEconomy ≠
      scarceEconomy.resource ∧
    scarceEconomy.endowment < scarceEconomy.price * socialAlloc scarceEconomy ∧
    ¬ (scarceEconomy.price * socialAlloc scarceEconomy ≤
      scarceEconomy.endowment) ∧
    payoff scarceEconomy (socialAlloc scarceEconomy) = 16 ∧
    ¬ (scarceEconomy.outsideOption ≤
      payoff scarceEconomy (socialAlloc scarceEconomy)) ∧
    ¬ Implements scarceEconomy := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [scarceEconomy, pigouvianPrice, privateAlloc, allocAtPrice,
      socialAlloc, payoff, Implements]

#print axioms DecentralisedEquilibriumImplementation.price_alone_not_enough_NEGATIVE

/-- **NEGATIVE: uncompensated frictions break implementation.** At the
Pigouvian posted price, wedge `1` and perception error `1 / 2` move the
chosen allocation to `13 / 4`, strictly below the target `4`, gap
`-3 / 4`. The right posted price is not the effective price. -/
theorem frictions_break_implementation_NEGATIVE :
    frictionEconomy.price = pigouvianPrice frictionEconomy ∧
    privateAlloc frictionEconomy = socialAlloc frictionEconomy ∧
    frictionAlloc frictionEconomy = 13 / 4 ∧
    socialAlloc frictionEconomy = 4 ∧
    frictionAlloc frictionEconomy < socialAlloc frictionEconomy ∧
    frictionAlloc frictionEconomy - socialAlloc frictionEconomy =
      -3 / 4 ∧
    frictionAlloc frictionEconomy ≠ socialAlloc frictionEconomy ∧
    pigouvianPrice frictionEconomy - frictionEconomy.transactionWedge -
        frictionEconomy.perceptionError = 1 / 2 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [frictionEconomy, pigouvianPrice, privateAlloc, allocAtPrice,
      socialAlloc, frictionAlloc]

#print axioms DecentralisedEquilibriumImplementation.frictions_break_implementation_NEGATIVE

/-- **Headline package: Milestone 15 opener.** With positive curvature
and agent count: unique best response, unique intended allocation,
alignment exactly at the Pigouvian price with exact gap, quadratic
welfare loss vanishing exactly there, implementation exactly under the
five conditions, the unique implementing price, and clearing compatible
with alignment exactly at the intended aggregate. Neighbouring stages
1388--1391 are prose-cited only, not imported. -/
theorem decentralised_equilibrium_implementation
    {m : ImplementationEconomy} (ha : 0 < m.curvature)
    (hn : 0 < m.agentCount) :
    (∀ x : ℝ, payoff m x ≤ payoff m (privateAlloc m) ∧
      (payoff m x = payoff m (privateAlloc m) ↔ x = privateAlloc m)) ∧
    (∀ x : ℝ, socialSurplus m x ≤ socialSurplus m (socialAlloc m) ∧
      (socialSurplus m x = socialSurplus m (socialAlloc m) ↔
        x = socialAlloc m)) ∧
    privateAlloc m - socialAlloc m =
      (pigouvianPrice m - m.price) / m.curvature ∧
    (privateAlloc m = socialAlloc m ↔ m.price = pigouvianPrice m) ∧
    socialSurplus m (socialAlloc m) - socialSurplus m (privateAlloc m) =
      (pigouvianPrice m - m.price) ^ 2 / (2 * m.curvature) ∧
    (Implements m ↔ m.price = pigouvianPrice m ∧
      m.agentCount * socialAlloc m = m.resource ∧ 0 ≤ socialAlloc m ∧
      m.price * socialAlloc m ≤ m.endowment ∧
      m.outsideOption ≤ payoff m (socialAlloc m)) ∧
    (∀ q : ℝ, allocAtPrice m q = socialAlloc m ↔
      q = pigouvianPrice m) ∧
    (m.agentCount * allocAtPrice m (pigouvianPrice m) = m.resource ↔
      m.agentCount * socialAlloc m = m.resource) ∧
    (frictionAlloc m = socialAlloc m ↔
      m.price = pigouvianPrice m - m.transactionWedge -
        m.perceptionError) := by
  have hbest := best_response_characterisation (m := m) ha
  have hsocial := social_optimum_characterisation (m := m) ha
  have halign := price_alignment_iff_and_gap (m := m) ha
  have hloss := welfare_loss_of_misalignment (m := m) ha
  have hcond := implementation_conditions (m := m) ha
  have hprice := implementing_price_exists_unique (m := m) ha
  have hclear := clearing_price_compatibility (m := m) ha hn
  have hfric := frictions_and_compensating_price (m := m) ha
  exact ⟨fun x => ⟨hbest.2.1 x, hbest.2.2.1 x⟩,
    fun x => ⟨hsocial.2.1 x, hsocial.2.2.1 x⟩,
    halign.1, halign.2.1, hloss.2.1, hcond, hprice.2.1, hclear.2.2.1,
    hfric.2.2.1⟩

#print axioms DecentralisedEquilibriumImplementation.decentralised_equilibrium_implementation

/-- **Landed legs, cited whole.** Spanning interest-free contracts make
the contract budget set equal the Arrow--Debreu budget set and implement
every Arrow--Debreu equilibrium (Stage 320); ownership shares sum to one
and the complete-markets log equilibrium is pure ownership (Stage 266). -/
theorem cited_implementation_legs {J S I : Type*} [Fintype J] [Fintype S]
    [Fintype I] [Nonempty S] (q : S → ℝ) (D : J → S → ℝ)
    (endow x : I → S → ℝ) (U : I → (S → ℝ) → ℝ)
    (hopt : ∀ i, ∀ x' ∈ InterestFreeImpl.ADbudget q (endow i),
      U i x' ≤ U i (x i))
    (hbud : ∀ i, x i ∈ InterestFreeImpl.ADbudget q (endow i))
    (hclear : ∀ s, ∑ i, x i s = ∑ i, endow i s)
    (hD : InterestFreeImpl.Spans D) (hInd : InterestFreeImpl.Indep D)
    (π Y : S → ℝ) (hπ : ∀ s, 0 < π s)
    (hπ1 : ∑ s, π s = 1) (hY : ∀ s, 0 < Y s)
    (hωpos : ∀ i s, 0 < endow i s) (hω : ∀ s, ∑ i, endow i s = Y s) :
    (∀ ω' : S → ℝ, InterestFreeImpl.Abudget q D ω' =
      InterestFreeImpl.ADbudget q ω') ∧
    (∃ θ : I → J → ℝ, (∀ i, endow i + InterestFreeImpl.pay D (θ i) = x i) ∧
      (∀ i, InterestFreeImpl.pcost q D (θ i) ≤ 0) ∧
      (∀ i θ', InterestFreeImpl.pcost q D θ' ≤ 0 →
        U i (endow i + InterestFreeImpl.pay D θ') ≤ U i (x i)) ∧
      (∀ j, ∑ i, θ i j = 0)) ∧
    (∑ i, ∑ s, π s / Y s * endow i s = 1) ∧
    (∃ w : I → ℝ, (∀ i, 0 < w i) ∧ ∑ i, w i = 1 ∧
      (∀ i, ∑ s, π s / Y s * (w i * Y s) =
        ∑ s, π s / Y s * endow i s) ∧
      (∀ i (x' : S → ℝ), (∀ s, 0 < x' s) →
        ∑ s, π s / Y s * x' s ≤ ∑ s, π s / Y s * endow i s →
        ∑ s, π s * Real.log (x' s) ≤ ∑ s, π s * Real.log (w i * Y s)) ∧
      ∀ s, ∑ i, w i * Y s = ∑ i, endow i s) := by
  refine ⟨fun ω' => InterestFreeImpl.budget_eq q D ω' hD,
    InterestFreeImpl.implement q D endow x U hopt hbud hclear hD hInd,
    EquityImplementsAD.shares_sum π Y endow hY hπ1 hω,
    EquityImplementsAD.equity_equilibrium π Y endow hπ hπ1 hY hωpos hω⟩

#print axioms DecentralisedEquilibriumImplementation.cited_implementation_legs

/-- **Non-vacuity witness.** Every headline quantity at the witness
numbers, headline hypotheses discharged in the statement: implementation
holds at the Pigouvian price, fails uncorrected, over-provides under a
negative externality, fails on non-price conditions when scarce, and
falls short under frictions. -/
theorem witness_concrete :
    0 < witnessEconomy.curvature ∧ 0 < witnessEconomy.agentCount ∧
    pigouvianPrice witnessEconomy = 2 ∧
    witnessEconomy.price = pigouvianPrice witnessEconomy ∧
    privateAlloc witnessEconomy = 4 ∧ socialAlloc witnessEconomy = 4 ∧
    privateAlloc witnessEconomy = socialAlloc witnessEconomy ∧
    witnessEconomy.agentCount * socialAlloc witnessEconomy = 20 ∧
    witnessEconomy.agentCount * socialAlloc witnessEconomy =
      witnessEconomy.resource ∧
    witnessEconomy.price * socialAlloc witnessEconomy = 8 ∧
    witnessEconomy.price * socialAlloc witnessEconomy ≤
      witnessEconomy.endowment ∧
    payoff witnessEconomy (socialAlloc witnessEconomy) = 16 ∧
    witnessEconomy.outsideOption ≤
      payoff witnessEconomy (socialAlloc witnessEconomy) ∧
    socialSurplus witnessEconomy (socialAlloc witnessEconomy) = 16 ∧
    socialSurplus witnessEconomy (socialAlloc witnessEconomy) -
        socialSurplus witnessEconomy (privateAlloc witnessEconomy) = 0 ∧
    Implements witnessEconomy ∧
    witnessEconomy.benefit - witnessEconomy.curvature *
        witnessEconomy.resource / witnessEconomy.agentCount = 2 ∧
    allocAtPrice witnessEconomy 2 = 4 ∧ allocAtPrice witnessEconomy 4 = 3 ∧
    privateAlloc uncorrectedEconomy = 3 ∧
    socialAlloc uncorrectedEconomy = 4 ∧
    privateAlloc uncorrectedEconomy - socialAlloc uncorrectedEconomy =
      -1 ∧
    socialSurplus uncorrectedEconomy (privateAlloc uncorrectedEconomy) =
      15 ∧
    payoff uncorrectedEconomy (privateAlloc uncorrectedEconomy) = 9 ∧
    privateAlloc overProvisionEconomy = 3 ∧
    socialAlloc overProvisionEconomy = 2 ∧
    privateAlloc overProvisionEconomy - socialAlloc overProvisionEconomy =
      1 ∧
    scarceEconomy.price = pigouvianPrice scarceEconomy ∧
    ¬ Implements scarceEconomy ∧
    frictionAlloc frictionEconomy = 13 / 4 ∧
    frictionAlloc frictionEconomy - socialAlloc frictionEconomy =
      -3 / 4 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [witnessEconomy, uncorrectedEconomy, overProvisionEconomy,
      scarceEconomy, frictionEconomy, pigouvianPrice, privateAlloc,
      allocAtPrice, socialAlloc, payoff, socialSurplus, frictionAlloc,
      Implements]

#print axioms DecentralisedEquilibriumImplementation.witness_concrete

end DecentralisedEquilibriumImplementation
