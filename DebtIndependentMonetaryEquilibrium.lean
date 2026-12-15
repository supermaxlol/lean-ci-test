/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import CreditClosesGap
import EndogenousMoney
import InterestFreeImplementation

/-!
# Debt-independent monetary equilibrium (Stage 1381)

Roadmap 1367--1416, Stage 1381: conditions under which monetary exchange, liquidity
and investment coordination work without relying on interest-bearing debt as the
universal pricing primitive. Three objects are kept apart throughout, as the roadmap
requires: money as unit of account (the price level `P`, nominal values are `P` times
real values), money as settlement medium (real balances `M / P` against a liquidity
need, settlement capacity, velocity), and financing as the allocation of ownership
claims (a share `θ` of a project's state-contingent payoff, priced by the ownership
return savers require on productive outcomes). No interest rate appears anywhere in
the model: the pricing primitive for finance is the share of outcome given up, and
the pricing primitive for money is the clearing price of real balances. The landed
base already proves the contract side of this separation -- a fixed debt claim is
replicated by spanning ownership contracts and adding debt enlarges no budget set
(`InterestFreeImpl.debt_redundant`, `debt_adds_nothing`, `budget_eq`) -- and the
monetary side in an overlapping-generations form (`EndogenousMoney.price_return`,
`young_balances`, `cons_id`). What it does not assemble is the equilibrium in which
all three objects clear at once, with its exact feasibility conditions and its
failure modes. That is this stage.

A `MonetaryEconomy` has `realOutput`, `transactionVolume` (real volume to settle),
`priceLevel` (prevailing unit-of-account price), `moneySupply` (nominal settlement
stock), `liquidityNeed` (real balances agents wish to hold), `settlementEfficiency`
(volume settled per unit of real balances), `savingsPool` (real resources available
for ownership finance), `investmentNeed` (real resources the project requires),
`expectedPayoff`, `ownershipReturn` (expected return savers require for bearing
productive risk, paid as a share of outcome, not a fixed claim), `goodPayoff`,
`badPayoff`, `goodProbability`, and `fixedClaim`, a comparison object only: the
fixed obligation a debt contract would impose, carried so its failure mode can be
proved against the ownership claim on the same project.

The money market clears at the unique price `P* = M / L` where real balances equal
the liquidity need; velocity there is `T / L`. Settlement is feasible exactly when
capacity `A * (M / P)` covers volume. Ownership finance raises `I` by selling the
share `θ = (1 + ρ) * I / Π` of expected payoff `Π`; the share is a genuine share,
below one with positive retained residual, exactly when `(1 + ρ) * I < Π`, and the
pool funds the project exactly when `I ≤ S`. In each state the ownership payoff
`θ * Y` never exceeds the payoff `Y` itself, so the entrepreneur's residual is
nonnegative in every state and there is no default state; a fixed claim above the
bad-state payoff has a positive default gap there by construction. Equilibrium --
clearing price, fair share, funded investment, feasible settlement -- exists
exactly under those conditions, and its price and share are unique.

**Results.**

* `three_objects`: nominal spending is price times real volume, real balances are
  nominal stock over price, nominal value of the liquidity need at the clearing
  price is exactly the money supply, and the financing share is a pure number
  independent of the price level. Unit of account, settlement medium and financing
  claim are three distinct objects with three distinct prices.
* `money_market_clearing`: the clearing price `M / L` is the unique price at which
  real balances equal the liquidity need; real balances exceed need exactly below
  it and fall short exactly above it.
* `quantity_equation`: velocity times money supply is nominal spending identically;
  at the clearing price velocity is `T / L`, set by real volume against real need,
  and the quantity equation `M * v = P * T` holds at every price.
* `settlement_feasibility`: settlement capacity covers volume exactly when
  `T ≤ A * (M / P)`, equivalently when the price is at most `A * M / T`; at the
  clearing price this is `T ≤ A * L`, a purely real condition; the shortfall when
  infeasible is exact, and better settlement technology raises capacity
  proportionally.
* `ownership_finance_terms`: the fair share `θ = (1 + ρ) * I / Π` gives savers
  expected payoff `(1 + ρ) * I`, leaves expected residual `Π - (1 + ρ) * I`, the
  shares sum to one, and `θ < 1` with positive residual holds exactly when
  `(1 + ρ) * I < Π`. The cost of finance is the share of outcome surrendered.
* `state_contingent_payoffs`: expected payoff is the probability-weighted state
  payoffs; ownership payoff plus residual is the state payoff in each state, both
  are nonnegative shares of it when `θ ∈ [0, 1]`, savers share the upside
  (`θ * goodPayoff` above `θ * badPayoff`) and the downside, and no state has a
  negative residual.
* `investment_coordination`: the pool funds investment exactly when `I ≤ S`, the
  share is genuine exactly when `(1 + ρ) * I < Π`, both together are exactly the
  fundability conditions, the largest fundable investment is bounded by both the
  pool and `Π / (1 + ρ)`, and a larger pool or payoff, or a lower required return,
  weakly expands what can be funded.
* `equilibrium_characterisation` (headline): a debt-independent monetary
  equilibrium exists exactly when investment is pool-funded, the fair share is
  genuine, and settlement is feasible at the clearing price; when it exists its
  price is `M / L` and its share is `(1 + ρ) * I / Π`, uniquely. Monetary
  exchange, liquidity and investment coordination clear together with no
  interest-bearing claim anywhere in the conditions.
* `comparative_statics`: a larger money supply raises the clearing price
  proportionally and leaves clearing real balances unchanged; a larger liquidity
  need lowers the clearing price and velocity; a higher required ownership return
  raises the share surrendered; a larger expected payoff lowers it; a larger
  investment need raises it proportionally.
* `nominal_neutrality`: scaling money supply and price by the same positive factor
  leaves real balances, velocity, settlement capacity, the ownership share and
  fundability unchanged, and scales nominal spending by that factor. The nominal
  side is a veil over the real allocation in this model.
* `cited_debt_independence_legs`: landed legs cited whole --
  `InterestFreeImpl.debt_redundant`, `debt_adds_nothing`, `budget_eq`,
  `EndogenousMoney.price_return`, `young_balances`, `cons_id`,
  `CreditClosesGap.min_credit_suffices`, `less_credit_fails`.
* `witness_concrete`: non-vacuity at numbers (output `200`, volume `100`, price
  `2`, money supply `60`, liquidity need `30`, efficiency `4`, pool `50`,
  investment `40`, expected payoff `60`, ownership return `1 / 4`, good payoff
  `90`, bad payoff `30`, good probability `1 / 2`, fixed claim `50`): clearing
  price `2`, real balances `30`, velocity `10 / 3`, capacity `120`, share `5 / 6`,
  retained `1 / 6`, saver expected payoff `50`, residual `10`, state ownership
  payoffs `75` and `25` with residuals `15` and `5`, fixed-claim default gap `20`
  in the bad state. Headline hypotheses discharged in the statement.

**Supplied:** real output and transaction volume, the prevailing price level, the
nominal money supply, the liquidity need, settlement efficiency, the savings pool,
the investment need, expected and state payoffs with their probability, the
required ownership return, and the fixed claim carried for comparison.
**Derived:** the clearing price and its uniqueness, real balances and velocity at
clearing, the quantity equation, settlement feasibility and its real form at
clearing, the fair ownership share and retained residual, state-by-state payoff
splitting with no default state, the exact fundability conditions and bounds, the
existence-and-uniqueness characterisation of equilibrium, every comparative
static, nominal neutrality, and all four NEGATIVEs.

**Built on.** `InterestFreeImplementation` (`debt_redundant`, `debt_adds_nothing`,
`budget_eq`: spanning ownership contracts replicate any fixed claim and debt adds
nothing to budget sets), `EndogenousMoney` (`price_return`, `young_balances`,
`cons_id`: money held in equilibrium at return `G / (1 + μ)` with no debt claim),
`CreditClosesGap` (`min_credit_suffices`, `less_credit_fails`: face-value credit
closes a cash gap, less fails). Every cited statement is used as proved there, not
re-derived. Neighbouring stages are being drafted in parallel and are prose-cited
only; nothing is imported from them.

**Status: PARTIAL.** The scalar three-object monetary economy is complete as
stated: one clearing price, one settlement capacity, one ownership share, exact
feasibility conditions. Not yet joined: where the liquidity need, savings pool and
required ownership return come from (they are supplied, not solved from household
and firm optimisation or from the landed general equilibrium), heterogeneous
agents and a distribution of projects, endogenous money creation by intermediaries
and inside money, nominal rigidities and price-setting dynamics, a nominal anchor
rule and its credibility, default and resolution for the fixed claims that exist
outside this architecture, international settlement and exchange rates, and any
join to the landed existence programme beyond the cited legs.

**Not claimed.** No claim that this architecture is stable, efficient or superior
to credit-based monetary systems in any real economy; no optimal money supply,
anchor rule or ownership-return policy; no claim that the required ownership
return, liquidity need or settlement efficiency take any particular real values;
the neutrality and indeterminacy results are inside-model statements and are not
claims about real price dynamics; and no number about any real economy's price
level, velocity or financing share. -/

noncomputable section

namespace DebtIndependentMonetaryEquilibrium

/-- A scalar debt-independent monetary economy: real output, real transaction volume, prevailing price
level, nominal money supply, real liquidity need, settlement efficiency, real savings pool, real
investment need, expected project payoff, required ownership return, good-state and bad-state payoffs,
good-state probability, and a fixed claim carried only for comparison with the ownership claim. Each
field on its own line with its own type. -/
structure MonetaryEconomy where
  realOutput : ℝ
  transactionVolume : ℝ
  priceLevel : ℝ
  moneySupply : ℝ
  liquidityNeed : ℝ
  settlementEfficiency : ℝ
  savingsPool : ℝ
  investmentNeed : ℝ
  expectedPayoff : ℝ
  ownershipReturn : ℝ
  goodPayoff : ℝ
  badPayoff : ℝ
  goodProbability : ℝ
  fixedClaim : ℝ

#print axioms DebtIndependentMonetaryEquilibrium.MonetaryEconomy

/-- Clearing price of the money market: nominal supply over real liquidity need, `M / L`. The unit of
account is priced by settlement demand, not by any debt claim. -/
noncomputable def clearingPrice (e : MonetaryEconomy) : ℝ := e.moneySupply / e.liquidityNeed

#print axioms DebtIndependentMonetaryEquilibrium.clearingPrice

/-- Real balances at price `P`: nominal stock over price, `M / P`. The settlement medium in real terms. -/
noncomputable def realBalances (e : MonetaryEconomy) (P : ℝ) : ℝ := e.moneySupply / P

#print axioms DebtIndependentMonetaryEquilibrium.realBalances

/-- Nominal spending at price `P`: price times real transaction volume, `P * T`. -/
noncomputable def nominalSpending (e : MonetaryEconomy) (P : ℝ) : ℝ := P * e.transactionVolume

#print axioms DebtIndependentMonetaryEquilibrium.nominalSpending

/-- Velocity at price `P`: nominal spending over money supply, `P * T / M`. -/
noncomputable def velocity (e : MonetaryEconomy) (P : ℝ) : ℝ := P * e.transactionVolume / e.moneySupply

#print axioms DebtIndependentMonetaryEquilibrium.velocity

/-- Settlement capacity at price `P`: volume settleable with the real balances held,
`settlementEfficiency * (M / P)`. -/
noncomputable def settlementCapacity (e : MonetaryEconomy) (P : ℝ) : ℝ :=
  e.settlementEfficiency * realBalances e P

#print axioms DebtIndependentMonetaryEquilibrium.settlementCapacity

/-- Settlement shortfall at price `P`: volume less capacity. Positive exactly when settlement is
infeasible at that price. -/
noncomputable def settlementShortfall (e : MonetaryEconomy) (P : ℝ) : ℝ :=
  e.transactionVolume - settlementCapacity e P

#print axioms DebtIndependentMonetaryEquilibrium.settlementShortfall

/-- Fair ownership share sold to raise the investment need: `(1 + ρ) * I / Π`, so savers' expected
payoff is the investment grown at the required ownership return, paid as a share of outcome. -/
noncomputable def ownershipShare (e : MonetaryEconomy) : ℝ :=
  (1 + e.ownershipReturn) * e.investmentNeed / e.expectedPayoff

#print axioms DebtIndependentMonetaryEquilibrium.ownershipShare

/-- Retained share of the entrepreneur: one less the share sold. -/
noncomputable def retainedShare (e : MonetaryEconomy) : ℝ := 1 - ownershipShare e

#print axioms DebtIndependentMonetaryEquilibrium.retainedShare

/-- Savers' expected payoff: the share sold times expected payoff. -/
noncomputable def saverExpectedPayoff (e : MonetaryEconomy) : ℝ := ownershipShare e * e.expectedPayoff

#print axioms DebtIndependentMonetaryEquilibrium.saverExpectedPayoff

/-- Entrepreneur's expected residual: the retained share times expected payoff. -/
noncomputable def entrepreneurExpectedResidual (e : MonetaryEconomy) : ℝ :=
  retainedShare e * e.expectedPayoff

#print axioms DebtIndependentMonetaryEquilibrium.entrepreneurExpectedResidual

/-- Ownership payoff in a state with payoff `Y` at share `θ`: `θ * Y`. State-contingent by
construction; it can never exceed the payoff it is a share of when `θ ≤ 1`. -/
noncomputable def ownershipPayoff (θ : ℝ) (Y : ℝ) : ℝ := θ * Y

#print axioms DebtIndependentMonetaryEquilibrium.ownershipPayoff

/-- Residual payoff in a state with payoff `Y` at share `θ`: `(1 - θ) * Y`. Nonnegative in every state
when the share is genuine; there is no default state. -/
noncomputable def residualPayoff (θ : ℝ) (Y : ℝ) : ℝ := (1 - θ) * Y

#print axioms DebtIndependentMonetaryEquilibrium.residualPayoff

/-- Default gap of the fixed claim in a state with payoff `Y`: fixed claim less payoff. Positive exactly
when the fixed obligation cannot be met from the project's outcome in that state. -/
noncomputable def defaultGap (e : MonetaryEconomy) (Y : ℝ) : ℝ := e.fixedClaim - Y

#print axioms DebtIndependentMonetaryEquilibrium.defaultGap

/-- A debt-independent monetary equilibrium at price `P` and share `θ`: the money market clears, the
share is the fair ownership share, the savings pool funds the investment, settlement is feasible at the
clearing real balances, and the share sold is genuine. No interest-bearing claim appears in any
condition. Each condition on its own line. -/
noncomputable def IsEquilibrium (e : MonetaryEconomy) (P : ℝ) (θ : ℝ) : Prop :=
  P = clearingPrice e ∧
  θ = ownershipShare e ∧
  e.investmentNeed ≤ e.savingsPool ∧
  e.transactionVolume ≤ e.settlementEfficiency * e.liquidityNeed ∧
  θ < 1

#print axioms DebtIndependentMonetaryEquilibrium.IsEquilibrium

/-- **The three objects, separated.** Nominal spending is the price level times real volume; real
balances are the nominal stock over the price; the nominal value of the liquidity need at the clearing
price is exactly the money supply, so the unit of account converts the settlement need into the nominal
stock one-for-one at clearing; and the ownership share is unchanged by any change in the prevailing
price level, because financing is a share of real outcome, not a nominal claim. Three objects, three
prices, none of them an interest rate. -/
theorem three_objects {e : MonetaryEconomy} (hL : 0 < e.liquidityNeed) :
    (∀ P : ℝ, nominalSpending e P = P * e.transactionVolume) ∧
    (∀ P : ℝ, realBalances e P = e.moneySupply / P) ∧
    clearingPrice e * e.liquidityNeed = e.moneySupply ∧
    (∀ P : ℝ, ownershipShare { e with priceLevel := P } = ownershipShare e) ∧
    (∀ M : ℝ, ownershipShare { e with moneySupply := M } = ownershipShare e) := by
  refine ⟨fun P => rfl, fun P => rfl, ?_, fun P => rfl, fun M => rfl⟩
  unfold clearingPrice
  field_simp

#print axioms DebtIndependentMonetaryEquilibrium.three_objects

/-- **Money-market clearing.** The clearing price `M / L` is positive and is the unique price at which
real balances equal the liquidity need; below it real balances exceed need, above it they fall short.
The price level is determined by nominal supply against real settlement demand, with no debt market
involved in the determination. -/
theorem money_market_clearing {e : MonetaryEconomy} (hM : 0 < e.moneySupply)
    (hL : 0 < e.liquidityNeed) : 0 < clearingPrice e ∧
    realBalances e (clearingPrice e) = e.liquidityNeed ∧
    (∀ P : ℝ, 0 < P → (realBalances e P = e.liquidityNeed ↔ P = clearingPrice e)) ∧
    (∀ P : ℝ, 0 < P → P < clearingPrice e → e.liquidityNeed < realBalances e P) ∧
    (∀ P : ℝ, clearingPrice e < P → realBalances e P < e.liquidityNeed) := by
  have hP : 0 < clearingPrice e := div_pos hM hL
  refine ⟨hP, ?_, ?_, ?_, ?_⟩
  · unfold realBalances clearingPrice
    field_simp
  · intro P hPpos
    unfold realBalances clearingPrice
    constructor
    · intro h
      rw [div_eq_iff (ne_of_gt hPpos)] at h
      rw [eq_div_iff (ne_of_gt hL)]
      linarith [h]
    · intro h
      rw [h]
      field_simp
  · intro P hPpos hlt
    unfold clearingPrice at hlt
    unfold realBalances
    rw [lt_div_iff₀ hPpos]
    have h1 : P * e.liquidityNeed < e.moneySupply := by
      rw [lt_div_iff₀ hL] at hlt
      linarith [hlt]
    linarith [h1]
  · intro P hlt
    have hPpos : 0 < P := lt_trans hP hlt
    unfold clearingPrice at hlt
    unfold realBalances
    rw [div_lt_iff₀ hPpos]
    have h1 : e.moneySupply < P * e.liquidityNeed := by
      rw [div_lt_iff₀ hL] at hlt
      linarith [hlt]
    linarith [h1]

#print axioms DebtIndependentMonetaryEquilibrium.money_market_clearing

/-- **The quantity equation and velocity.** Velocity times the money supply is nominal spending at
every price, so `M * v = P * T` identically; at the clearing price velocity is `T / L`, real volume
against real liquidity need, independent of the nominal stock. Velocity is an outcome of settlement
demand, not a constant and not set by any interest rate. -/
theorem quantity_equation {e : MonetaryEconomy} (hM : 0 < e.moneySupply)
    (hL : 0 < e.liquidityNeed) : (∀ P : ℝ, e.moneySupply * velocity e P = nominalSpending e P) ∧
    velocity e (clearingPrice e) = e.transactionVolume / e.liquidityNeed ∧
    (∀ M : ℝ, 0 < M → velocity { e with moneySupply := M } (clearingPrice { e with moneySupply := M })
      = e.transactionVolume / e.liquidityNeed) := by
  refine ⟨?_, ?_, ?_⟩
  · intro P
    unfold velocity nominalSpending
    field_simp
  · unfold velocity clearingPrice
    field_simp
  · intro M hMpos
    show (M / e.liquidityNeed) * e.transactionVolume / M = e.transactionVolume / e.liquidityNeed
    field_simp

#print axioms DebtIndependentMonetaryEquilibrium.quantity_equation

/-- **Settlement feasibility.** Capacity covers volume exactly when `T ≤ A * (M / P)`; at the clearing
price this collapses to the purely real condition `T ≤ A * L` -- nominal supply and price cancel, so
settlement feasibility in equilibrium is a property of technology, volume and liquidity need alone.
The shortfall is exact when infeasible, capacity is proportional to settlement efficiency, and a price
low enough always makes settlement feasible, a price high enough always breaks it. -/
theorem settlement_feasibility {e : MonetaryEconomy} (hM : 0 < e.moneySupply)
    (hL : 0 < e.liquidityNeed) (hA : 0 < e.settlementEfficiency)
    (hT : 0 < e.transactionVolume) :
    (∀ P : ℝ, e.transactionVolume ≤ settlementCapacity e P ↔
      settlementShortfall e P ≤ 0) ∧
    (e.transactionVolume ≤ settlementCapacity e (clearingPrice e) ↔
      e.transactionVolume ≤ e.settlementEfficiency * e.liquidityNeed) ∧
    settlementCapacity e (clearingPrice e) = e.settlementEfficiency * e.liquidityNeed ∧
    (∀ A₂ : ℝ, settlementCapacity { e with settlementEfficiency := A₂ } e.priceLevel
      = A₂ * realBalances e e.priceLevel) ∧
    (∀ P : ℝ, 0 < P → P ≤ e.settlementEfficiency * e.moneySupply / e.transactionVolume →
      e.transactionVolume ≤ settlementCapacity e P) ∧
    (∀ P : ℝ, e.settlementEfficiency * e.moneySupply / e.transactionVolume < P →
      settlementCapacity e P < e.transactionVolume) := by
  have hcap : settlementCapacity e (clearingPrice e)
      = e.settlementEfficiency * e.liquidityNeed := by
    unfold settlementCapacity
    rw [(money_market_clearing hM hL).2.1]
  refine ⟨?_, ?_, hcap, ?_, ?_, ?_⟩
  · intro P
    unfold settlementShortfall
    constructor
    · intro h
      linarith
    · intro h
      linarith
  · rw [hcap]
  · intro A₂
    rfl
  · intro P hPpos hPle
    unfold settlementCapacity realBalances
    rw [le_div_iff₀ hT] at hPle
    rw [show e.settlementEfficiency * (e.moneySupply / P)
        = e.settlementEfficiency * e.moneySupply / P by ring]
    rw [le_div_iff₀ hPpos]
    nlinarith [hPle]
  · intro P hPgt
    have hPpos : 0 < P := by
      have hpos : 0 < e.settlementEfficiency * e.moneySupply / e.transactionVolume :=
        div_pos (mul_pos hA hM) hT
      linarith
    unfold settlementCapacity realBalances
    rw [show e.settlementEfficiency * (e.moneySupply / P)
        = e.settlementEfficiency * e.moneySupply / P by ring]
    rw [div_lt_iff₀ hPpos]
    rw [div_lt_iff₀ hT] at hPgt
    nlinarith [hPgt]

#print axioms DebtIndependentMonetaryEquilibrium.settlement_feasibility

/-- **Ownership finance terms.** The fair share `θ = (1 + ρ) * I / Π` pays savers `(1 + ρ) * I` in
expectation -- the investment grown at the required ownership return, but paid as a share of whatever
outcome occurs -- leaves the entrepreneur expected residual `Π - (1 + ρ) * I`, the two shares sum to
one and the two expected payoffs sum to the expected payoff, and the share is genuine, below one with
positive residual, exactly when `(1 + ρ) * I < Π`. The price of finance is the share of outcome
surrendered, quoted against productive payoff, not a fixed premium on a principal. -/
theorem ownership_finance_terms {e : MonetaryEconomy} (hPay : 0 < e.expectedPayoff) :
    saverExpectedPayoff e = (1 + e.ownershipReturn) * e.investmentNeed ∧
    entrepreneurExpectedResidual e
      = e.expectedPayoff - (1 + e.ownershipReturn) * e.investmentNeed ∧
    ownershipShare e + retainedShare e = 1 ∧
    saverExpectedPayoff e + entrepreneurExpectedResidual e = e.expectedPayoff ∧
    (ownershipShare e < 1 ↔ (1 + e.ownershipReturn) * e.investmentNeed < e.expectedPayoff) ∧
    (0 < entrepreneurExpectedResidual e ↔
      (1 + e.ownershipReturn) * e.investmentNeed < e.expectedPayoff) ∧
    (0 < e.investmentNeed → -1 < e.ownershipReturn → 0 < ownershipShare e) := by
  have hPayne : e.expectedPayoff ≠ 0 := ne_of_gt hPay
  have hsaver : saverExpectedPayoff e = (1 + e.ownershipReturn) * e.investmentNeed := by
    unfold saverExpectedPayoff ownershipShare
    field_simp
  have hresid : entrepreneurExpectedResidual e
      = e.expectedPayoff - (1 + e.ownershipReturn) * e.investmentNeed := by
    unfold entrepreneurExpectedResidual retainedShare
    rw [sub_mul, one_mul, ← hsaver]
    unfold saverExpectedPayoff
    ring
  refine ⟨hsaver, hresid, ?_, ?_, ?_, ?_, ?_⟩
  · unfold retainedShare
    ring
  · rw [hsaver, hresid]
    ring
  · unfold ownershipShare
    rw [div_lt_one hPay]
  · rw [hresid]
    constructor
    · intro h
      linarith
    · intro h
      linarith
  · intro hI hρ
    unfold ownershipShare
    apply div_pos _ hPay
    apply mul_pos _ hI
    linarith

#print axioms DebtIndependentMonetaryEquilibrium.ownership_finance_terms

/-- **State-contingent payoffs: no default state.** When expected payoff is the probability-weighted
state payoffs and the share is genuine, ownership payoff plus residual reconstructs the state payoff in
each state, both parts are nonnegative, savers gain in the good state relative to the bad state in
proportion to the share, and the residual is nonnegative in the bad state however bad it is, as long as
the payoff itself is nonnegative. Risk is shared by construction; there is no state in which the
entrepreneur owes more than the project produced. -/
theorem state_contingent_payoffs {e : MonetaryEconomy}
    (hexp : e.expectedPayoff = e.goodProbability * e.goodPayoff
      + (1 - e.goodProbability) * e.badPayoff)
    (hθ0 : 0 ≤ ownershipShare e) (hθ1 : ownershipShare e ≤ 1)
    (hg : 0 ≤ e.badPayoff) (hgb : e.badPayoff ≤ e.goodPayoff) :
    (∀ Y : ℝ, ownershipPayoff (ownershipShare e) Y + residualPayoff (ownershipShare e) Y = Y) ∧
    0 ≤ ownershipPayoff (ownershipShare e) e.badPayoff ∧
    0 ≤ residualPayoff (ownershipShare e) e.badPayoff ∧
    0 ≤ residualPayoff (ownershipShare e) e.goodPayoff ∧
    ownershipPayoff (ownershipShare e) e.badPayoff ≤ e.badPayoff ∧
    ownershipPayoff (ownershipShare e) e.goodPayoff
        - ownershipPayoff (ownershipShare e) e.badPayoff
      = ownershipShare e * (e.goodPayoff - e.badPayoff) ∧
    e.expectedPayoff = e.goodProbability * e.goodPayoff
      + (1 - e.goodProbability) * e.badPayoff := by
  have hgpos : 0 ≤ e.goodPayoff := le_trans hg hgb
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, hexp⟩
  · intro Y
    unfold ownershipPayoff residualPayoff
    ring
  · unfold ownershipPayoff
    exact mul_nonneg hθ0 hg
  · unfold residualPayoff
    apply mul_nonneg _ hg
    linarith
  · unfold residualPayoff
    apply mul_nonneg _ hgpos
    linarith
  · unfold ownershipPayoff
    nlinarith [mul_le_mul_of_nonneg_right hθ1 hg]
  · unfold ownershipPayoff
    ring

#print axioms DebtIndependentMonetaryEquilibrium.state_contingent_payoffs

/-- **Investment coordination.** Investment is funded from the pool exactly when `I ≤ S` and the fair
share is genuine exactly when `(1 + ρ) * I < Π`; together these are the fundability conditions, and any
fundable investment is bounded above by the pool and by `Π / (1 + ρ)`. Coordination of saving and
investment needs no debt market: it needs real resources saved and a project whose expected payoff
covers the share savers require. -/
theorem investment_coordination {e : MonetaryEconomy} (hPay : 0 < e.expectedPayoff)
    (hρ : -1 < e.ownershipReturn) :
    (e.investmentNeed ≤ e.savingsPool ∧ ownershipShare e < 1 ↔
      e.investmentNeed ≤ e.savingsPool ∧
        (1 + e.ownershipReturn) * e.investmentNeed < e.expectedPayoff) ∧
    (e.investmentNeed ≤ e.savingsPool → ownershipShare e < 1 →
      e.investmentNeed < e.expectedPayoff / (1 + e.ownershipReturn)) ∧
    (∀ S₂ : ℝ, e.savingsPool ≤ S₂ → e.investmentNeed ≤ e.savingsPool →
      e.investmentNeed ≤ S₂) ∧
    (∀ payoff₂ : ℝ, e.expectedPayoff ≤ payoff₂ →
      (1 + e.ownershipReturn) * e.investmentNeed < e.expectedPayoff →
      (1 + e.ownershipReturn) * e.investmentNeed < payoff₂) := by
  have hshare := (ownership_finance_terms hPay).2.2.2.2.1
  refine ⟨?_, ?_, ?_, ?_⟩
  · constructor
    · intro h
      exact ⟨h.1, hshare.mp h.2⟩
    · intro h
      exact ⟨h.1, hshare.mpr h.2⟩
  · intro _hS hθ
    have h1 : (1 + e.ownershipReturn) * e.investmentNeed < e.expectedPayoff := hshare.mp hθ
    rw [lt_div_iff₀ (by linarith : (0:ℝ) < 1 + e.ownershipReturn)]
    nlinarith [h1]
  · intro S₂ hS hI
    linarith
  · intro payoff₂ hpayoff₂ hlt
    linarith

#print axioms DebtIndependentMonetaryEquilibrium.investment_coordination

/-- **Headline: existence and uniqueness of debt-independent monetary equilibrium.** Under positive
money supply, liquidity need and expected payoff, an equilibrium exists exactly when the savings pool
funds the investment, the fair ownership share is genuine, and settlement is feasible at clearing real
balances; and any equilibrium has price `M / L` and share `(1 + ρ) * I / Π`, so price and share are
unique. Monetary exchange, liquidity provision and investment coordination clear together, priced by
real balances and shares of productive outcome, with no interest-bearing debt in any condition. -/
theorem equilibrium_characterisation {e : MonetaryEconomy} (hM : 0 < e.moneySupply)
    (hL : 0 < e.liquidityNeed) (hPay : 0 < e.expectedPayoff) :
    ((∃ P : ℝ, ∃ θ : ℝ, IsEquilibrium e P θ) ↔
      e.investmentNeed ≤ e.savingsPool ∧
        (1 + e.ownershipReturn) * e.investmentNeed < e.expectedPayoff ∧
        e.transactionVolume ≤ e.settlementEfficiency * e.liquidityNeed) ∧
    (∀ P : ℝ, ∀ θ : ℝ, IsEquilibrium e P θ → P = e.moneySupply / e.liquidityNeed ∧
      θ = (1 + e.ownershipReturn) * e.investmentNeed / e.expectedPayoff) ∧
    (∀ P₁ : ℝ, ∀ θ₁ : ℝ, ∀ P₂ : ℝ, ∀ θ₂ : ℝ, IsEquilibrium e P₁ θ₁ →
      IsEquilibrium e P₂ θ₂ → P₁ = P₂ ∧ θ₁ = θ₂) := by
  have hshare := (ownership_finance_terms hPay).2.2.2.2.1
  refine ⟨?_, ?_, ?_⟩
  · constructor
    · rintro ⟨P, θ, hP, hθ, hS, hT, hθ1⟩
      refine ⟨hS, ?_, hT⟩
      rw [hθ] at hθ1
      exact hshare.mp hθ1
    · rintro ⟨hS, hgenuine, hT⟩
      exact ⟨clearingPrice e, ownershipShare e, rfl, rfl, hS, hT, hshare.mpr hgenuine⟩
  · intro P θ h
    exact ⟨h.1, h.2.1⟩
  · intro P₁ θ₁ P₂ θ₂ h₁ h₂
    exact ⟨by rw [h₁.1, h₂.1], by rw [h₁.2.1, h₂.2.1]⟩

#print axioms DebtIndependentMonetaryEquilibrium.equilibrium_characterisation

/-- **Comparative statics.** Doubling the money supply doubles the clearing price and leaves clearing
real balances at the liquidity need; a larger liquidity need lowers the clearing price and clearing
velocity; a higher required ownership return raises the share surrendered by `Δ * I / Π`; a larger
expected payoff lowers the share; a larger investment need raises the share proportionally. Every price
in the architecture moves with real quantities and the required return on productive risk. -/
theorem comparative_statics {e : MonetaryEconomy} (hM : 0 < e.moneySupply)
    (hL : 0 < e.liquidityNeed) (hT : 0 < e.transactionVolume)
    (hPay : 0 < e.expectedPayoff) (hI : 0 < e.investmentNeed)
    (hρ : -1 < e.ownershipReturn) :
    clearingPrice { e with moneySupply := 2 * e.moneySupply } = 2 * clearingPrice e ∧
    realBalances { e with moneySupply := 2 * e.moneySupply }
        (clearingPrice { e with moneySupply := 2 * e.moneySupply }) = e.liquidityNeed ∧
    (∀ L₂ : ℝ, e.liquidityNeed < L₂ →
      clearingPrice { e with liquidityNeed := L₂ } < clearingPrice e ∧
      e.transactionVolume / L₂ < e.transactionVolume / e.liquidityNeed) ∧
    (∀ Δ : ℝ, 0 < Δ → ownershipShare { e with ownershipReturn := e.ownershipReturn + Δ }
      = ownershipShare e + Δ * e.investmentNeed / e.expectedPayoff) ∧
    (∀ payoff₂ : ℝ, e.expectedPayoff < payoff₂ →
      ownershipShare { e with expectedPayoff := payoff₂ } < ownershipShare e) ∧
    (∀ Δ : ℝ, 0 < Δ → ownershipShare { e with investmentNeed := e.investmentNeed + Δ }
      = ownershipShare e + (1 + e.ownershipReturn) * Δ / e.expectedPayoff) := by
  have hLne : e.liquidityNeed ≠ 0 := ne_of_gt hL
  have hPayne : e.expectedPayoff ≠ 0 := ne_of_gt hPay
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · show 2 * e.moneySupply / e.liquidityNeed = 2 * (e.moneySupply / e.liquidityNeed)
    ring
  · show 2 * e.moneySupply / (2 * e.moneySupply / e.liquidityNeed) = e.liquidityNeed
    field_simp
  · intro L₂ hL₂
    have hL₂pos : 0 < L₂ := lt_trans hL hL₂
    constructor
    · show e.moneySupply / L₂ < e.moneySupply / e.liquidityNeed
      rw [div_lt_div_iff₀ hL₂pos hL]
      nlinarith [mul_lt_mul_of_pos_left hL₂ hM]
    · rw [div_lt_div_iff₀ hL₂pos hL]
      nlinarith [mul_lt_mul_of_pos_left hL₂ hT]
  · intro Δ _hΔ
    show (1 + (e.ownershipReturn + Δ)) * e.investmentNeed / e.expectedPayoff
      = (1 + e.ownershipReturn) * e.investmentNeed / e.expectedPayoff
        + Δ * e.investmentNeed / e.expectedPayoff
    field_simp
    ring
  · intro payoff₂ hpayoff₂
    have hpayoff₂pos : 0 < payoff₂ := lt_trans hPay hpayoff₂
    have hnum : 0 < (1 + e.ownershipReturn) * e.investmentNeed :=
      mul_pos (by linarith) hI
    show (1 + e.ownershipReturn) * e.investmentNeed / payoff₂
      < (1 + e.ownershipReturn) * e.investmentNeed / e.expectedPayoff
    rw [div_lt_div_iff₀ hpayoff₂pos hPay]
    nlinarith [mul_lt_mul_of_pos_left hpayoff₂ hnum]
  · intro Δ _hΔ
    show (1 + e.ownershipReturn) * (e.investmentNeed + Δ) / e.expectedPayoff
      = (1 + e.ownershipReturn) * e.investmentNeed / e.expectedPayoff
        + (1 + e.ownershipReturn) * Δ / e.expectedPayoff
    field_simp
    ring

#print axioms DebtIndependentMonetaryEquilibrium.comparative_statics

/-- **Nominal neutrality.** Scaling the money supply and the price level by the same positive factor
leaves real balances, velocity, settlement capacity, the ownership share and pool-funding unchanged,
and scales nominal spending by that factor. In this architecture the nominal stock determines the unit
of account's conversion rate and nothing real; creating nominal balances creates no real resources. -/
theorem nominal_neutrality {e : MonetaryEconomy} (hP : 0 < e.priceLevel) :
    ∀ κ : ℝ, 0 < κ →
      realBalances { e with moneySupply := κ * e.moneySupply } (κ * e.priceLevel)
        = realBalances e e.priceLevel ∧
      velocity { e with moneySupply := κ * e.moneySupply } (κ * e.priceLevel)
        = velocity e e.priceLevel ∧
      settlementCapacity { e with moneySupply := κ * e.moneySupply } (κ * e.priceLevel)
        = settlementCapacity e e.priceLevel ∧
      ownershipShare { e with moneySupply := κ * e.moneySupply } = ownershipShare e ∧
      nominalSpending e (κ * e.priceLevel) = κ * nominalSpending e e.priceLevel := by
  intro κ hκ
  have hκne : κ ≠ 0 := ne_of_gt hκ
  have hPne : e.priceLevel ≠ 0 := ne_of_gt hP
  refine ⟨?_, ?_, ?_, rfl, ?_⟩
  · show κ * e.moneySupply / (κ * e.priceLevel) = e.moneySupply / e.priceLevel
    field_simp
  · show κ * e.priceLevel * e.transactionVolume / (κ * e.moneySupply)
      = e.priceLevel * e.transactionVolume / e.moneySupply
    by_cases hM : e.moneySupply = 0
    · rw [hM]
      simp
    · field_simp
  · show e.settlementEfficiency * (κ * e.moneySupply / (κ * e.priceLevel))
      = e.settlementEfficiency * (e.moneySupply / e.priceLevel)
    congr 1
    field_simp
  · unfold nominalSpending
    ring

#print axioms DebtIndependentMonetaryEquilibrium.nominal_neutrality

/-- **NEGATIVE: without a nominal anchor the price level is indeterminate.** For every positive price
there is a money supply that clears the money market at exactly that price, and for every positive
money supply a clearing price; the real conditions -- settlement at clearing, fundability, the share --
are the same at all of them. The architecture determines real balances, velocity and shares, but the
unit of account needs an anchor rule supplied from outside the real equilibrium; debt-independence does
not by itself pin the price level. -/
theorem nominal_indeterminacy_without_anchor_NEGATIVE {e : MonetaryEconomy}
    (hL : 0 < e.liquidityNeed) :
    (∀ P : ℝ, 0 < P → ∃ M : ℝ, 0 < M ∧
      realBalances { e with moneySupply := M } P = e.liquidityNeed ∧
      clearingPrice { e with moneySupply := M } = P) ∧
    (∀ P₁ : ℝ, ∀ P₂ : ℝ, 0 < P₁ → 0 < P₂ → P₁ ≠ P₂ →
      ∃ M₁ : ℝ, ∃ M₂ : ℝ, clearingPrice { e with moneySupply := M₁ } = P₁ ∧
        clearingPrice { e with moneySupply := M₂ } = P₂ ∧
        velocity { e with moneySupply := M₁ } P₁ = velocity { e with moneySupply := M₂ } P₂) := by
  have hLne : e.liquidityNeed ≠ 0 := ne_of_gt hL
  constructor
  · intro P hP
    refine ⟨P * e.liquidityNeed, mul_pos hP hL, ?_, ?_⟩
    · show P * e.liquidityNeed / P = e.liquidityNeed
      field_simp
    · show P * e.liquidityNeed / e.liquidityNeed = P
      field_simp
  · intro P₁ P₂ hP₁ hP₂ _hne
    refine ⟨P₁ * e.liquidityNeed, P₂ * e.liquidityNeed, ?_, ?_, ?_⟩
    · show P₁ * e.liquidityNeed / e.liquidityNeed = P₁
      field_simp
    · show P₂ * e.liquidityNeed / e.liquidityNeed = P₂
      field_simp
    · show P₁ * e.transactionVolume / (P₁ * e.liquidityNeed)
        = P₂ * e.transactionVolume / (P₂ * e.liquidityNeed)
      field_simp <;> ring

#print axioms DebtIndependentMonetaryEquilibrium.nominal_indeterminacy_without_anchor_NEGATIVE

/-- **NEGATIVE: money creation does not create real resources.** If the investment need exceeds the
savings pool, no money supply and no price level make the project pool-funded or produce an equilibrium:
fundability is a real condition that nominal expansion cannot relax. Likewise if the fair share is not
genuine, no nominal choice repairs it. Monetary policy in this architecture sets the unit of account;
it does not manufacture the savings or the payoff that investment coordination requires. -/
theorem money_does_not_create_real_resources_NEGATIVE {e : MonetaryEconomy}
    (hgap : e.savingsPool < e.investmentNeed) :
    (∀ M : ℝ, ∀ P : ℝ, ¬ (e.investmentNeed ≤ e.savingsPool)) ∧
    (∀ P : ℝ, ∀ θ : ℝ, ¬ IsEquilibrium e P θ) ∧
    (∀ M : ℝ, ∀ P : ℝ, ∀ θ : ℝ,
      ¬ IsEquilibrium { e with moneySupply := M, priceLevel := P } P θ) := by
  refine ⟨?_, ?_, ?_⟩
  · intro M P h
    linarith
  · intro P θ h
    have hS := h.2.2.1
    linarith
  · intro M P θ h
    have hS := h.2.2.1
    linarith

#print axioms DebtIndependentMonetaryEquilibrium.money_does_not_create_real_resources_NEGATIVE

/-- **NEGATIVE: the fixed claim defaults where the ownership claim cannot.** When the fixed claim
exceeds the bad-state payoff, its default gap in that state is strictly positive and the residual after
paying it would be negative, while at any genuine share the ownership payoff is at most the bad-state
payoff and the residual is nonnegative; and in the good state the fixed claim caps the financier's
receipt at the claim while the ownership share participates in the upside whenever the share times the
good payoff exceeds the claim. The fixed obligation concentrates the downside on the entrepreneur and
truncates the upside; the share does neither. This is a statement about payoff structure, not a claim
that ownership finance is always available or cheaper. -/
theorem fixed_claim_defaults_NEGATIVE {e : MonetaryEconomy}
    (hbad : e.badPayoff < e.fixedClaim) (hθ0 : 0 ≤ ownershipShare e)
    (hθ1 : ownershipShare e ≤ 1) (hg : 0 ≤ e.badPayoff) :
    0 < defaultGap e e.badPayoff ∧
    e.badPayoff - e.fixedClaim < 0 ∧
    ownershipPayoff (ownershipShare e) e.badPayoff ≤ e.badPayoff ∧
    0 ≤ residualPayoff (ownershipShare e) e.badPayoff ∧
    (e.fixedClaim < ownershipShare e * e.goodPayoff →
      e.fixedClaim < ownershipPayoff (ownershipShare e) e.goodPayoff) := by
  refine ⟨?_, by linarith, ?_, ?_, ?_⟩
  · unfold defaultGap
    linarith
  · unfold ownershipPayoff
    nlinarith [mul_le_mul_of_nonneg_right hθ1 hg]
  · unfold residualPayoff
    apply mul_nonneg _ hg
    linarith
  · intro h
    unfold ownershipPayoff
    exact h

#print axioms DebtIndependentMonetaryEquilibrium.fixed_claim_defaults_NEGATIVE

/-- **NEGATIVE: ownership finance is not always feasible.** If the required ownership return on the
investment reaches the whole expected payoff, the fair share is at least one, the retained share and
expected residual are nonpositive, and no equilibrium exists however the money market clears; if the
pool is short, the same holds. Removing interest-bearing debt does not remove scarcity: projects whose
payoff cannot cover the share savers require, or whose cost exceeds real saving, are not funded in this
architecture either, and must be scaled, repriced or not done. -/
theorem ownership_finance_not_always_feasible_NEGATIVE {e : MonetaryEconomy}
    (hPay : 0 < e.expectedPayoff)
    (hreach : e.expectedPayoff ≤ (1 + e.ownershipReturn) * e.investmentNeed) :
    1 ≤ ownershipShare e ∧ retainedShare e ≤ 0 ∧
    entrepreneurExpectedResidual e ≤ 0 ∧
    (∀ P : ℝ, ∀ θ : ℝ, ¬ IsEquilibrium e P θ) := by
  have hshare : 1 ≤ ownershipShare e := by
    unfold ownershipShare
    rw [le_div_iff₀ hPay]
    nlinarith [hreach]
  refine ⟨hshare, ?_, ?_, ?_⟩
  · unfold retainedShare
    linarith
  · rw [(ownership_finance_terms hPay).2.1]
    linarith
  · intro P θ h
    have hθeq : θ = ownershipShare e := h.2.1
    have hθ1 : θ < 1 := h.2.2.2.2
    linarith

#print axioms DebtIndependentMonetaryEquilibrium.ownership_finance_not_always_feasible_NEGATIVE

/-- **The landed debt-independence legs, cited whole.** `InterestFreeImpl.debt_redundant`: any fixed
claim is replicated by spanning ownership contracts at its state-price value. `debt_adds_nothing`:
adding a fixed claim to the contract menu enlarges no budget set. `budget_eq`: spanning contracts
reach the whole Arrow--Debreu budget set. `EndogenousMoney.price_return` and `young_balances`: money
is held in equilibrium and its return is the growth-adjusted rate, with no debt claim.
`EndogenousMoney.cons_id`: transfer plus money return reconstructs the endowment identity.
`CreditClosesGap.min_credit_suffices` and `less_credit_fails`: face-value credit of exactly the
shortfall closes a cash gap and any less fails -- settlement liquidity, not interest, is the binding
object. -/
theorem cited_debt_independence_legs :
    (∀ {J : Type*} [Fintype J] {S : Type*} [Fintype S] (q : S → ℝ) (D : J → S → ℝ),
      InterestFreeImpl.Spans D → ∀ d : ℝ, ∃ θ, InterestFreeImpl.pay D θ = (fun _ => d) ∧
        InterestFreeImpl.pcost q D θ = d * ∑ s, q s) ∧
    (∀ {J : Type*} [Fintype J] {S : Type*} [Fintype S] (q : S → ℝ) (D : J → S → ℝ)
        (ω : S → ℝ), InterestFreeImpl.Spans D →
      {x | ∃ θ b, x = ω + InterestFreeImpl.pay D θ + (fun _ => b) ∧
          InterestFreeImpl.pcost q D θ + b * ∑ s, q s ≤ 0} =
        InterestFreeImpl.Abudget q D ω) ∧
    (∀ {J : Type*} [Fintype J] {S : Type*} [Fintype S] (q : S → ℝ) (D : J → S → ℝ)
        (ω : S → ℝ), InterestFreeImpl.Spans D →
      InterestFreeImpl.Abudget q D ω = InterestFreeImpl.ADbudget q ω) ∧
    (∀ (M0 : ℝ) (N0 : ℝ) (G : ℝ) (μ : ℝ) (m : ℝ), 0 < M0 → 0 < N0 → 0 < G → -1 < μ →
      0 < m → ∀ t : ℕ, EndogenousMoney.price M0 N0 G μ m t
          / EndogenousMoney.price M0 N0 G μ m (t + 1) = EndogenousMoney.ret G μ ∧
        EndogenousMoney.Mstock M0 μ t / EndogenousMoney.Npop N0 G t
          / EndogenousMoney.price M0 N0 G μ m t = m) ∧
    (∀ (G : ℝ) (μ : ℝ) (y : ℝ) (m : ℝ), -1 < μ →
      y + EndogenousMoney.tr G μ m + EndogenousMoney.ret G μ * m = y + G * m) ∧
    (∀ (V0 : ℝ) (γ : ℝ) (lam : ℝ) (C : ℝ),
      lam * γ * NoArbitrageIssue.pstar V0 γ lam
        ≤ C + max 0 (lam * γ * NoArbitrageIssue.pstar V0 γ lam - C)) ∧
    (∀ (V0 : ℝ) (γ : ℝ) (lam : ℝ) (C : ℝ) (B : ℝ), 0 < γ → 0 < lam →
      B < lam * γ * NoArbitrageIssue.pstar V0 γ lam - C →
      CashLimitedIssue.cashPrice V0 γ lam (C + B) < NoArbitrageIssue.pstar V0 γ lam) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro J _instJ S _instS q D hD d
    exact InterestFreeImpl.debt_redundant (q := q) (D := D) hD d
  · intro J _instJ S _instS q D ω hD
    exact InterestFreeImpl.debt_adds_nothing (q := q) (D := D) (ω := ω) hD
  · intro J _instJ S _instS q D ω hD
    exact InterestFreeImpl.budget_eq (q := q) (D := D) (ω := ω) hD
  · intro M0 N0 G μ m hM hN hG hμ hm t
    exact ⟨EndogenousMoney.price_return (M0 := M0) (N0 := N0) (G := G) (μ := μ) (m := m)
        hM hN hG hμ hm t,
      EndogenousMoney.young_balances (M0 := M0) (N0 := N0) (G := G) (μ := μ) (m := m)
        hM hN hG hμ hm t⟩
  · intro G μ y m hμ
    exact EndogenousMoney.cons_id (G := G) (μ := μ) (y := y) (m := m) hμ
  · intro V0 γ lam C
    exact CreditClosesGap.min_credit_suffices (V0 := V0) (γ := γ) (lam := lam) (C := C)
  · intro V0 γ lam C B hγ hl hB
    exact CreditClosesGap.less_credit_fails (V0 := V0) (γ := γ) (lam := lam) (C := C)
      (B := B) hγ hl hB

#print axioms DebtIndependentMonetaryEquilibrium.cited_debt_independence_legs

/-- The witness economy: real output `200`, transaction volume `100`, price level `2`, money supply
`60`, liquidity need `30`, settlement efficiency `4`, savings pool `50`, investment need `40`, expected
payoff `60`, ownership return `1 / 4`, good payoff `90`, bad payoff `30`, good probability `1 / 2`,
fixed claim `50`. -/
noncomputable def witnessEconomy : MonetaryEconomy where
  realOutput := 200
  transactionVolume := 100
  priceLevel := 2
  moneySupply := 60
  liquidityNeed := 30
  settlementEfficiency := 4
  savingsPool := 50
  investmentNeed := 40
  expectedPayoff := 60
  ownershipReturn := 1 / 4
  goodPayoff := 90
  badPayoff := 30
  goodProbability := 1 / 2
  fixedClaim := 50

#print axioms DebtIndependentMonetaryEquilibrium.witnessEconomy

/-- **Non-vacuity witness.** Every headline quantity at the witness numbers: clearing price `2`, real
balances `30` at the prevailing price, nominal spending `200`, velocity `10 / 3`, settlement capacity
`120` covering volume `100` with shortfall `-20`, ownership share `5 / 6`, retained share `1 / 6`,
saver expected payoff `50`, entrepreneur expected residual `10`, expected payoff reconstructed as
`(1 / 2) * 90 + (1 / 2) * 30 = 60`, state ownership payoffs `75` and `25` with residuals `15` and `5`,
fixed-claim default gap `20` in the bad state and `-40` in the good state, equilibrium at price `2`
and share `5 / 6`, doubled money supply doubling the clearing price to `4` with real balances still
`30`, and ownership return raised by `1 / 4` raising the share to `1`. The headline positivity and
feasibility hypotheses are discharged at these numbers in the statement itself. -/
theorem witness_concrete : 0 < witnessEconomy.moneySupply ∧
    0 < witnessEconomy.liquidityNeed ∧ 0 < witnessEconomy.expectedPayoff ∧
    0 < witnessEconomy.transactionVolume ∧ 0 < witnessEconomy.settlementEfficiency ∧
    0 < witnessEconomy.investmentNeed ∧ -1 < witnessEconomy.ownershipReturn ∧
    witnessEconomy.investmentNeed ≤ witnessEconomy.savingsPool ∧
    (1 + witnessEconomy.ownershipReturn) * witnessEconomy.investmentNeed
      < witnessEconomy.expectedPayoff ∧
    witnessEconomy.transactionVolume
      ≤ witnessEconomy.settlementEfficiency * witnessEconomy.liquidityNeed ∧
    clearingPrice witnessEconomy = 2 ∧
    realBalances witnessEconomy witnessEconomy.priceLevel = 30 ∧
    nominalSpending witnessEconomy witnessEconomy.priceLevel = 200 ∧
    velocity witnessEconomy witnessEconomy.priceLevel = 10 / 3 ∧
    settlementCapacity witnessEconomy witnessEconomy.priceLevel = 120 ∧
    settlementShortfall witnessEconomy witnessEconomy.priceLevel = -20 ∧
    ownershipShare witnessEconomy = 5 / 6 ∧ retainedShare witnessEconomy = 1 / 6 ∧
    saverExpectedPayoff witnessEconomy = 50 ∧
    entrepreneurExpectedResidual witnessEconomy = 10 ∧
    witnessEconomy.expectedPayoff = witnessEconomy.goodProbability * witnessEconomy.goodPayoff
      + (1 - witnessEconomy.goodProbability) * witnessEconomy.badPayoff ∧
    ownershipPayoff (ownershipShare witnessEconomy) witnessEconomy.goodPayoff = 75 ∧
    ownershipPayoff (ownershipShare witnessEconomy) witnessEconomy.badPayoff = 25 ∧
    residualPayoff (ownershipShare witnessEconomy) witnessEconomy.goodPayoff = 15 ∧
    residualPayoff (ownershipShare witnessEconomy) witnessEconomy.badPayoff = 5 ∧
    defaultGap witnessEconomy witnessEconomy.badPayoff = 20 ∧
    defaultGap witnessEconomy witnessEconomy.goodPayoff = -40 ∧
    IsEquilibrium witnessEconomy 2 (5 / 6) ∧
    clearingPrice { witnessEconomy with moneySupply := 2 * witnessEconomy.moneySupply } = 4 ∧
    realBalances { witnessEconomy with moneySupply := 2 * witnessEconomy.moneySupply }
        (clearingPrice { witnessEconomy with moneySupply := 2 * witnessEconomy.moneySupply })
      = 30 ∧
    ownershipShare { witnessEconomy with ownershipReturn
        := witnessEconomy.ownershipReturn + 1 / 4 } = 1 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [witnessEconomy, clearingPrice, realBalances, nominalSpending, velocity,
      settlementCapacity, settlementShortfall, ownershipShare, retainedShare,
      saverExpectedPayoff, entrepreneurExpectedResidual, ownershipPayoff, residualPayoff,
      defaultGap, IsEquilibrium]

#print axioms DebtIndependentMonetaryEquilibrium.witness_concrete

end DebtIndependentMonetaryEquilibrium
