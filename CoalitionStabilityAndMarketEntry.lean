/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import CoalitionBargaining
import ComputeOperatorEntryExit
import OwnershipFundCore

/-!
# Coalition stability and market entry (Stage 1390)

Roadmap 1367--1416, Milestone 15 (1387--1391), Stage 1390: formation, exit,
bargaining, coalitions and stability against group deviations, in a decentralised
economy with no central allocator. The landed base already splits a surplus between
two parties by the Nash product, with individual rationality and the outside-option
comparative static (`CoalitionBargaining.nash_split_best`, `nash_split_ir`,
`outside_option_helps`, Stage 1082), characterises core allocations as efficient
with every coalition receiving at least its worth
(`OwnershipFundCore.IsInCore.le_sum`, `IsInCore.isEfficient`), and makes the active
set of operators an equilibrium object: entry lowers the clearing price, can push
an incumbent below its exit threshold, and sunk entry cost against salvage opens a
hysteresis band (`ComputeOperatorEntryExit.entry_lowers_price`,
`entry_can_cause_exit`, `hysteresis_band`, Stage 1157). No landed stage joins these
into one question: when does a coalition form, when is its allocation stable
against a deviating group rather than a single member, how is the surplus bargained
between blocs with outside options, and what does a new entrant do to incumbents'
payoffs, to stability and to price? This stage builds that join.

Two layers. The general layer is a finite coalition game: a worth function on
coalitions and a payoff allocation. A coalition blocks when its worth exceeds what
its members receive; an allocation is stable when it is efficient and no coalition
blocks. The restricted layer is a symmetric three-member market: each member alone
is worth the standalone value, any pair is worth the pair worth, all three together
the grand worth, with an entry cost, a salvage value on exit, disagreement payoffs
for two bargaining blocs, and market spending over incumbent and entrant capacity
for the entry price. The symmetric allocation pays each member a third of the
grand worth.

**Results.**

* `stable_iff_no_blocking`: stability is efficiency plus every coalition receiving
  at least its worth; it implies individual rationality for every member, a
  non-positive worth for the empty coalition, and the partition bound: a coalition
  and its complement together are worth at most the grand coalition. Secession by
  both halves at once cannot beat the whole.
* `blocking_coalition_can_gain`: a blocking coalition can distribute its worth so
  that every member strictly gains; conversely, any redistribution inside a
  coalition that strictly gains every member within its worth proves it blocks.
  Group deviation is exactly the blocking inequality, member by member.
* `symmetric_stability_characterisation`: in the three-member market, stability is
  the standalone value at most a third of the grand worth and the pair worth at
  most two thirds; a singleton blocks exactly when the first fails (the exit
  condition), a pair blocks exactly when the second fails.
* `formation_and_exit`: the grand coalition forms -- beats three singletons and a
  pair plus a singleton -- exactly at the two formation inequalities, with the two
  surpluses named; stability implies formation; a member exits exactly when the
  symmetric payoff falls below the standalone value, and stays against salvage
  exactly when salvage is covered; a pair forms over two singletons exactly when
  twice the standalone value is at most the pair worth.
* `bargaining_between_blocs`: the bargained share exhausts the grand worth with
  the other bloc's share, the two gains over disagreement are equal at half the
  net surplus, both blocs are individually rational exactly when disagreement
  payoffs sum to at most the grand worth, a better outside option raises a bloc's
  share by half the improvement, and when disagreement payoffs sum above the grand
  worth no efficient split is individually rational for both: bargaining breaks
  down exactly there.
* `entry_and_dilution`: the entrant's marginal contribution is grand minus pair
  worth; entry gains exactly when that covers entry cost plus the standalone
  value; entry raises each incumbent's payoff exactly when the pair worth is
  below two thirds of the grand worth -- the pair-stability inequality itself --
  and lowers it exactly when a pair would block. Stability against pair deviation
  and entry that does not dilute incumbents are one condition.
* `market_entry_price`: entry capacity strictly lowers the market price, the
  incumbents' revenue at the new price is strictly below total spending, and the
  price fall is exactly spending times entrant capacity over the two capacities.
* `coalition_stability_and_market_entry` (headline): stability implies formation
  and no blocking group, bargaining is individually rational exactly inside the
  disagreement bound with equal gains, entry gains exactly past its threshold,
  entry does not dilute incumbents exactly under pair stability, and entry
  capacity lowers price -- joining decentralised implementation (1387), price
  discovery (1388) and incentive-compatible allocation (1389) by theme,
  neighbouring stages prose-cited only, not imported.
* `empty_core_NEGATIVE` (NEGATIVE): the majority market -- standalone `0`, pair
  worth `1`, grand worth `1` -- has no stable allocation at all: the three pair
  inequalities sum to twice the grand worth at least three times the pair worth.
  Coalition stability is not guaranteed to exist; formation can cycle.
* `formation_not_stable_NEGATIVE` (NEGATIVE): formation does not imply stability,
  and individual rationality does not imply group stability: the blocking market
  forms, every singleton is content, and a pair blocks. Checking members one at a
  time misses the deviation that matters.
* `profitable_entry_dilutes_NEGATIVE` (NEGATIVE): entry can be privately
  profitable for the entrant -- symmetric payoff above standalone value plus entry
  cost -- while strictly lowering each incumbent's payoff below the pair payoff.
  Private entry gain does not preserve incumbent payoff or stability.
* `cited_coalition_legs`: landed legs cited whole -- the Nash split is best,
  individually rational and outside-option responsive (Stage 1082); core
  allocations are efficient with every coalition paid at least its worth, and
  stability here is core membership; entry lowers price, can cause exit, and
  sunk cost opens the hysteresis band (Stage 1157).
* `witness_concrete`: standalone `2`, pair worth `9`, grand worth `15`, entry
  cost `1`, salvage `1`, disagreement `3` and `5`, spending `100`, capacities `20`
  and `5`: symmetric payoff `5`, pair payoff `9 / 2`, marginal contribution `6`,
  entry gain `3`, bargained shares `13 / 2` and `17 / 2` with equal gains `7 / 2`,
  price `5` falling to `4`; blocking market standalone `1`, pair `9`, grand `10`:
  forms, singleton content, pair blocks, entrant gains `4 / 3` over standalone
  plus entry cost while incumbents fall from `9 / 2` to `10 / 3`.

**Supplied:** the coalition worth function and allocation in the general layer;
standalone, pair and grand worth, entry cost, salvage, disagreement payoffs,
market spending and capacities in the restricted layer. **Derived:** the blocking
characterisation and partition bound, gainful redistribution inside a blocking
coalition, symmetric stability and formation thresholds, exit conditions, equal
bargaining gains and the breakdown bound, the entry threshold and the dilution
sign, the price fall and incumbent revenue loss, and all three NEGATIVEs.

**Built on.** `CoalitionBargaining` (1082), `OwnershipFundCore`,
`ComputeOperatorEntryExit` (1157), cited as proved there, not re-derived.
Neighbouring Milestone 15 stages 1387--1389 and Stage 1391 are prose-cited only,
not imported.

**Status: PARTIAL.** The general blocking layer is complete as stated for finite
coalition games with transferable payoff; the restricted layer is complete for
the symmetric three-member market. Not yet joined: asymmetric members and worth
functions with a computed core, bargaining among more than two blocs or with
asymmetric bargaining power, coalition formation dynamics and cycling over time,
entry of whole coalitions rather than one member, integer capacity and the
hysteresis band inside this market, private information about worth (1389),
price discovery dynamics behind the entry price (1388), implementation of the
stable allocation by decentralised decisions (1387), join to landed GE.

**Not claimed.** Stability is not claimed to exist in general -- the NEGATIVE
proves it need not; a stable allocation is not claimed fair, unique or reached by
any formation process; the bargained split is the equal-gains split of this
restricted class, not a prediction about real negotiation; entry thresholds are
accounting boundaries at supplied worths, not entry predictions; no number about
any real economy, coalition or market.
-/

namespace CoalitionStabilityAndMarketEntry

open scoped BigOperators

/-- A coalition blocks an allocation when its worth exceeds the total
payoff its members receive. -/
def Blocks {ι : Type*} (v : Finset ι → ℝ) (x : ι → ℝ) (S : Finset ι) : Prop :=
  ∑ i ∈ S, x i < v S

#print axioms CoalitionStabilityAndMarketEntry.Blocks

/-- An allocation is stable when it is efficient and no coalition
blocks it: stability against group deviations, not only single members. -/
def StableAlloc {ι : Type*} [Fintype ι] (v : Finset ι → ℝ) (x : ι → ℝ) : Prop :=
  (∑ i, x i = v Finset.univ) ∧ ∀ S : Finset ι, ¬ Blocks v x S

#print axioms CoalitionStabilityAndMarketEntry.StableAlloc

/-- The symmetric three-member market. Each field on its own line with
its own type. -/
structure CoalitionMarket where
  standalone : ℝ
  pairWorth : ℝ
  grandWorth : ℝ
  entryCost : ℝ
  salvage : ℝ
  disagreement1 : ℝ
  disagreement2 : ℝ
  marketSpending : ℝ
  incumbentCapacity : ℝ
  entrantCapacity : ℝ

#print axioms CoalitionStabilityAndMarketEntry.CoalitionMarket

/-- Symmetric payoff: each of the three members receives a third of
the grand worth. -/
noncomputable def symPayoff (m : CoalitionMarket) : ℝ := m.grandWorth / 3

#print axioms CoalitionStabilityAndMarketEntry.symPayoff

/-- Pair payoff: each member of a deviating or incumbent pair receives
half the pair worth. -/
noncomputable def pairPayoff (m : CoalitionMarket) : ℝ := m.pairWorth / 2

#print axioms CoalitionStabilityAndMarketEntry.pairPayoff

/-- The entrant's marginal contribution: grand worth minus the worth
of the incumbent pair without the entrant. -/
def marginalContribution (m : CoalitionMarket) : ℝ :=
  m.grandWorth - m.pairWorth

#print axioms CoalitionStabilityAndMarketEntry.marginalContribution

/-- Entry gain: marginal contribution net of entry cost and the
standalone value given up. -/
def entryGain (m : CoalitionMarket) : ℝ :=
  marginalContribution m - m.entryCost - m.standalone

#print axioms CoalitionStabilityAndMarketEntry.entryGain

/-- The grand coalition forms when it beats three singletons and a
pair plus a singleton. -/
def FormsGrand (m : CoalitionMarket) : Prop :=
  3 * m.standalone ≤ m.grandWorth ∧ m.pairWorth + m.standalone ≤ m.grandWorth

#print axioms CoalitionStabilityAndMarketEntry.FormsGrand

/-- Symmetric stability: no singleton and no pair blocks the symmetric
allocation. -/
def Stable3 (m : CoalitionMarket) : Prop :=
  m.standalone ≤ m.grandWorth / 3 ∧ m.pairWorth ≤ 2 * m.grandWorth / 3

#print axioms CoalitionStabilityAndMarketEntry.Stable3

/-- Bargained share of the first bloc: disagreement payoff plus half
the net surplus over both disagreement payoffs. -/
noncomputable def bargainShare (V : ℝ) (d1 : ℝ) (d2 : ℝ) : ℝ := d1 + (V - d1 - d2) / 2

#print axioms CoalitionStabilityAndMarketEntry.bargainShare

/-- Market price before entry: spending over incumbent capacity. -/
noncomputable def priceBefore (m : CoalitionMarket) : ℝ :=
  m.marketSpending / m.incumbentCapacity

#print axioms CoalitionStabilityAndMarketEntry.priceBefore

/-- Market price after entry: spending over incumbent plus entrant
capacity. -/
noncomputable def priceAfter (m : CoalitionMarket) : ℝ :=
  m.marketSpending / (m.incumbentCapacity + m.entrantCapacity)

#print axioms CoalitionStabilityAndMarketEntry.priceAfter

/-- **Stability is efficiency plus no blocking coalition.** A stable
allocation pays every coalition at least its worth, is individually
rational member by member, gives the empty coalition non-positive
worth, and satisfies the partition bound: any coalition and its
complement together are worth at most the grand coalition. -/
theorem stable_iff_no_blocking {ι : Type*} [Fintype ι] [DecidableEq ι]
    (v : Finset ι → ℝ) (x : ι → ℝ) :
    (StableAlloc v x ↔
      (∑ i, x i = v Finset.univ) ∧ ∀ S : Finset ι, v S ≤ ∑ i ∈ S, x i) ∧
    (StableAlloc v x → ∀ i : ι, v {i} ≤ x i) ∧
    (StableAlloc v x → v ∅ ≤ 0) ∧
    (StableAlloc v x → ∀ S : Finset ι,
      v S + v Sᶜ ≤ v Finset.univ) := by
  have hiff : StableAlloc v x ↔
      (∑ i, x i = v Finset.univ) ∧ ∀ S : Finset ι, v S ≤ ∑ i ∈ S, x i := by
    unfold StableAlloc Blocks
    constructor
    · intro h
      exact ⟨h.1, fun S => le_of_not_gt (h.2 S)⟩
    · intro h
      exact ⟨h.1, fun S hlt => by
        have hle := h.2 S
        linarith⟩
  refine ⟨hiff, ?_, ?_, ?_⟩
  · intro h i
    have hle := (hiff.mp h).2 {i}
    simpa using hle
  · intro h
    have hle := (hiff.mp h).2 ∅
    simpa using hle
  · intro h S
    obtain ⟨heff, hle⟩ := hiff.mp h
    have h1 := hle S
    have h2 := hle Sᶜ
    have hsum : (∑ i ∈ S, x i) + ∑ i ∈ Sᶜ, x i = ∑ i, x i :=
      Finset.sum_add_sum_compl S x
    linarith

#print axioms CoalitionStabilityAndMarketEntry.stable_iff_no_blocking

/-- **A blocking coalition can make every member strictly gain.**
If a non-empty coalition blocks, distributing its worth with the
surplus shared equally gains every member strictly and exhausts the
worth; conversely, a redistribution inside a non-empty coalition that
strictly gains every member within the coalition's worth proves the
coalition blocks. -/
theorem blocking_coalition_can_gain {ι : Type*} [DecidableEq ι]
    (v : Finset ι → ℝ) (x : ι → ℝ) (S : Finset ι) (hS : S.Nonempty) :
    (Blocks v x S → ∃ y : ι → ℝ,
      (∀ i ∈ S, x i < y i) ∧ ∑ i ∈ S, y i = v S) ∧
    ((∃ y : ι → ℝ, (∀ i ∈ S, x i < y i) ∧ ∑ i ∈ S, y i ≤ v S) →
      Blocks v x S) := by
  constructor
  · intro hblock
    unfold Blocks at hblock
    set c : ℝ := (v S - ∑ i ∈ S, x i) / S.card with hc
    have hcard : (0 : ℝ) < S.card := by
      exact_mod_cast Finset.card_pos.mpr hS
    have hcpos : 0 < c := by
      rw [hc]
      exact div_pos (by linarith) hcard
    refine ⟨fun i => x i + c, fun i _ => by linarith, ?_⟩
    rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
    have hmul : (S.card : ℝ) * c = v S - ∑ i ∈ S, x i := by
      rw [hc]
      exact mul_div_cancel₀ _ hcard.ne'
    linarith
  · intro h
    obtain ⟨y, hgain, hsum⟩ := h
    unfold Blocks
    obtain ⟨i0, hi0⟩ := hS
    have hlt : ∑ i ∈ S, x i < ∑ i ∈ S, y i :=
      Finset.sum_lt_sum (fun i hi => (hgain i hi).le)
        ⟨i0, hi0, hgain i0 hi0⟩
    linarith

#print axioms CoalitionStabilityAndMarketEntry.blocking_coalition_can_gain

/-- Witness market: standalone `2`, pair worth `9`, grand worth `15`,
entry cost `1`, salvage `1`, disagreement `3` and `5`, spending `100`,
capacities `20` and `5`. Stable, forms, entry gains. -/
def witnessMarket : CoalitionMarket where
  standalone := 2
  pairWorth := 9
  grandWorth := 15
  entryCost := 1
  salvage := 1
  disagreement1 := 3
  disagreement2 := 5
  marketSpending := 100
  incumbentCapacity := 20
  entrantCapacity := 5

#print axioms CoalitionStabilityAndMarketEntry.witnessMarket

/-- Blocking market: standalone `1`, pair worth `9`, grand worth `10`.
The grand coalition forms and every singleton is content, but a pair
blocks, and entry dilutes the incumbent pair. -/
def blockingMarket : CoalitionMarket where
  standalone := 1
  pairWorth := 9
  grandWorth := 10
  entryCost := 1
  salvage := 1
  disagreement1 := 4
  disagreement2 := 4
  marketSpending := 100
  incumbentCapacity := 20
  entrantCapacity := 5

#print axioms CoalitionStabilityAndMarketEntry.blockingMarket

/-- Majority market: standalone `0`, pair worth `1`, grand worth `1`.
Any pair wins everything; no allocation is stable. -/
def majorityMarket : CoalitionMarket where
  standalone := 0
  pairWorth := 1
  grandWorth := 1
  entryCost := 0
  salvage := 0
  disagreement1 := 0
  disagreement2 := 0
  marketSpending := 100
  incumbentCapacity := 20
  entrantCapacity := 5

#print axioms CoalitionStabilityAndMarketEntry.majorityMarket

/-- **Symmetric stability characterisation.** Stability is the
standalone value at most the symmetric payoff and the pair worth at
most twice it; a singleton blocks exactly when the symmetric payoff
falls below standalone (the exit condition), and a pair blocks
exactly when the pair worth exceeds twice the symmetric payoff. -/
theorem symmetric_stability_characterisation {m : CoalitionMarket} :
    (Stable3 m ↔ m.standalone ≤ symPayoff m ∧
      m.pairWorth ≤ 2 * symPayoff m) ∧
    (symPayoff m < m.standalone ↔ m.grandWorth < 3 * m.standalone) ∧
    (2 * symPayoff m < m.pairWorth ↔ 2 * m.grandWorth / 3 < m.pairWorth) ∧
    (Stable3 m → m.standalone ≤ symPayoff m ∧
      pairPayoff m ≤ symPayoff m) ∧
    (3 * symPayoff m = m.grandWorth) ∧
    (2 * pairPayoff m = m.pairWorth) := by
  unfold Stable3 symPayoff pairPayoff
  refine ⟨⟨fun h => ⟨h.1, by linarith [h.2]⟩,
    fun h => ⟨h.1, by linarith [h.2]⟩⟩,
    ⟨fun h => by linarith, fun h => by linarith⟩,
    ⟨fun h => by linarith, fun h => by linarith⟩,
    fun h => ⟨h.1, by linarith [h.2]⟩, by ring, by ring⟩

#print axioms CoalitionStabilityAndMarketEntry.symmetric_stability_characterisation

/-- **Formation and exit.** Formation is exactly the two inequalities
against three singletons and against a pair plus a singleton, with
both surpluses named; stability implies formation; a member gains by
exiting exactly when the grand worth is below three times standalone,
stays against salvage exactly when salvage is covered by the symmetric
payoff, and a pair forms over two singletons exactly when twice
standalone is at most the pair worth. -/
theorem formation_and_exit {m : CoalitionMarket} :
    (FormsGrand m ↔ 3 * m.standalone ≤ m.grandWorth ∧
      m.pairWorth + m.standalone ≤ m.grandWorth) ∧
    (FormsGrand m → 0 ≤ m.grandWorth - 3 * m.standalone ∧
      0 ≤ m.grandWorth - m.pairWorth - m.standalone) ∧
    (Stable3 m → FormsGrand m) ∧
    (0 < m.standalone - symPayoff m ↔ m.grandWorth < 3 * m.standalone) ∧
    (m.salvage ≤ symPayoff m ↔ 3 * m.salvage ≤ m.grandWorth) ∧
    (symPayoff m < m.salvage ↔ m.grandWorth < 3 * m.salvage) ∧
    (2 * m.standalone ≤ m.pairWorth ↔ m.standalone ≤ pairPayoff m) ∧
    (FormsGrand m → m.standalone ≤ symPayoff m) := by
  unfold FormsGrand Stable3 symPayoff pairPayoff
  refine ⟨Iff.rfl, fun h => ⟨by linarith [h.1], by linarith [h.2]⟩,
    fun h => ⟨by linarith [h.1], by linarith [h.1, h.2]⟩,
    ⟨fun h => by linarith, fun h => by linarith⟩,
    ⟨fun h => by linarith, fun h => by linarith⟩,
    ⟨fun h => by linarith, fun h => by linarith⟩,
    ⟨fun h => by linarith, fun h => by linarith⟩,
    fun h => by linarith [h.1]⟩

#print axioms CoalitionStabilityAndMarketEntry.formation_and_exit

/-- **Bargaining between blocs.** The bargained shares exhaust the
grand worth; gains over disagreement are equal, each half the net
surplus; both blocs are individually rational exactly when the
disagreement payoffs sum to at most the grand worth; a better outside
option raises a bloc's share by half the improvement and lowers the
other bloc's share by the same amount; above the bound, no efficient
split is individually rational for both blocs. -/
theorem bargaining_between_blocs {m : CoalitionMarket} :
    (bargainShare m.grandWorth m.disagreement1 m.disagreement2 +
      bargainShare m.grandWorth m.disagreement2 m.disagreement1
        = m.grandWorth) ∧
    (bargainShare m.grandWorth m.disagreement1 m.disagreement2
        - m.disagreement1
      = (m.grandWorth - m.disagreement1 - m.disagreement2) / 2) ∧
    (bargainShare m.grandWorth m.disagreement1 m.disagreement2
        - m.disagreement1
      = bargainShare m.grandWorth m.disagreement2 m.disagreement1
        - m.disagreement2) ∧
    ((m.disagreement1 ≤
        bargainShare m.grandWorth m.disagreement1 m.disagreement2 ∧
      m.disagreement2 ≤
        bargainShare m.grandWorth m.disagreement2 m.disagreement1) ↔
      m.disagreement1 + m.disagreement2 ≤ m.grandWorth) ∧
    (∀ d1' : ℝ, bargainShare m.grandWorth d1' m.disagreement2
        - bargainShare m.grandWorth m.disagreement1 m.disagreement2
      = (d1' - m.disagreement1) / 2) ∧
    (∀ d1' : ℝ, bargainShare m.grandWorth m.disagreement2 d1'
        - bargainShare m.grandWorth m.disagreement2 m.disagreement1
      = -(d1' - m.disagreement1) / 2) ∧
    (m.grandWorth < m.disagreement1 + m.disagreement2 →
      ∀ x : ℝ, ¬ (m.disagreement1 ≤ x ∧
        m.disagreement2 ≤ m.grandWorth - x)) ∧
    (bargainShare m.grandWorth m.disagreement1 m.disagreement2
      = CoalitionBargaining.split m.grandWorth m.disagreement1
          m.disagreement2) := by
  unfold bargainShare CoalitionBargaining.split
  refine ⟨by ring, by ring, by ring, ⟨fun h => by linarith [h.1, h.2],
    fun h => ⟨by linarith, by linarith⟩⟩, fun d1' => by ring,
    fun d1' => by ring, fun h x hx => by linarith [hx.1, hx.2], rfl⟩

#print axioms CoalitionStabilityAndMarketEntry.bargaining_between_blocs

/-- **Entry threshold and dilution.** Entry gain is the marginal
contribution net of entry cost and standalone value, positive exactly
past the threshold; entry raises each incumbent's payoff from the pair
payoff to the symmetric payoff exactly when the pair worth is below
two thirds of the grand worth, lowers it exactly when a pair blocks,
and leaves it unchanged exactly at the boundary. Pair stability and
non-diluting entry are the same inequality. -/
theorem entry_and_dilution {m : CoalitionMarket} :
    (entryGain m
      = m.grandWorth - m.pairWorth - m.entryCost - m.standalone) ∧
    (0 < entryGain m ↔
      m.pairWorth + m.entryCost + m.standalone < m.grandWorth) ∧
    (0 ≤ entryGain m ↔
      m.pairWorth + m.entryCost + m.standalone ≤ m.grandWorth) ∧
    (symPayoff m - pairPayoff m
      = (2 * m.grandWorth - 3 * m.pairWorth) / 6) ∧
    (pairPayoff m < symPayoff m ↔
      m.pairWorth < 2 * m.grandWorth / 3) ∧
    (symPayoff m < pairPayoff m ↔
      2 * m.grandWorth / 3 < m.pairWorth) ∧
    (symPayoff m = pairPayoff m ↔
      m.pairWorth = 2 * m.grandWorth / 3) ∧
    (pairPayoff m ≤ symPayoff m ↔
      m.pairWorth ≤ 2 * m.grandWorth / 3) ∧
    (marginalContribution m - symPayoff m
      = (2 * m.grandWorth - 3 * m.pairWorth) / 3) ∧
    (Stable3 m → pairPayoff m ≤ symPayoff m) := by
  unfold entryGain marginalContribution symPayoff pairPayoff Stable3
  refine ⟨by ring, ⟨fun h => by linarith, fun h => by linarith⟩,
    ⟨fun h => by linarith, fun h => by linarith⟩, by ring,
    ⟨fun h => by linarith, fun h => by linarith⟩,
    ⟨fun h => by linarith, fun h => by linarith⟩,
    ⟨fun h => by linarith, fun h => by linarith⟩,
    ⟨fun h => by linarith, fun h => by linarith⟩, by ring,
    fun h => by linarith [h.2]⟩

#print axioms CoalitionStabilityAndMarketEntry.entry_and_dilution

/-- **Market entry lowers price and incumbent revenue.** With positive
spending and capacities, entry capacity strictly lowers the price;
incumbent revenue at the post-entry price is strictly below total
spending, having equalled it before entry; the price fall is exactly
spending times entrant capacity over the two capacities. -/
theorem market_entry_price {m : CoalitionMarket}
    (hM : 0 < m.marketSpending) (hcap : 0 < m.incumbentCapacity)
    (hent : 0 < m.entrantCapacity) :
    priceAfter m < priceBefore m ∧
    priceBefore m * m.incumbentCapacity = m.marketSpending ∧
    priceAfter m * m.incumbentCapacity < m.marketSpending ∧
    priceBefore m - priceAfter m
      = m.marketSpending * m.entrantCapacity /
          (m.incumbentCapacity *
            (m.incumbentCapacity + m.entrantCapacity)) ∧
    0 < priceAfter m := by
  unfold priceBefore priceAfter
  have hsum : 0 < m.incumbentCapacity + m.entrantCapacity := by linarith
  have hfall : m.marketSpending / m.incumbentCapacity
        - m.marketSpending / (m.incumbentCapacity + m.entrantCapacity)
      = m.marketSpending * m.entrantCapacity /
          (m.incumbentCapacity *
            (m.incumbentCapacity + m.entrantCapacity)) := by
    field_simp
    ring
  refine ⟨?_, by field_simp, ?_, hfall, div_pos hM hsum⟩
  · exact div_lt_div_of_pos_left hM hcap (by linarith)
  · rw [div_mul_eq_mul_div, div_lt_iff₀ hsum]
    nlinarith [mul_pos hM hent]

#print axioms CoalitionStabilityAndMarketEntry.market_entry_price

/-- **NEGATIVE: coalition stability need not exist.** In the majority
market no efficient allocation satisfies the three pair inequalities:
they sum to twice the grand worth at least three times the pair
worth, `2 ≥ 3`. The symmetric allocation is blocked by every pair.
Formation can cycle with no stable resting point. -/
theorem empty_core_NEGATIVE :
    (∀ x1 : ℝ, ∀ x2 : ℝ, ∀ x3 : ℝ,
      ¬ (x1 + x2 + x3 = majorityMarket.grandWorth ∧
        majorityMarket.standalone ≤ x1 ∧
        majorityMarket.standalone ≤ x2 ∧
        majorityMarket.standalone ≤ x3 ∧
        majorityMarket.pairWorth ≤ x1 + x2 ∧
        majorityMarket.pairWorth ≤ x1 + x3 ∧
        majorityMarket.pairWorth ≤ x2 + x3)) ∧
    ¬ Stable3 majorityMarket ∧
    2 * symPayoff majorityMarket < majorityMarket.pairWorth ∧
    FormsGrand majorityMarket := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x1 x2 x3 h
    obtain ⟨heff, -, -, -, hp1, hp2, hp3⟩ := h
    norm_num [majorityMarket] at heff hp1 hp2 hp3
    linarith
  · norm_num [Stable3, majorityMarket]
  · norm_num [symPayoff, majorityMarket]
  · norm_num [FormsGrand, majorityMarket]

#print axioms CoalitionStabilityAndMarketEntry.empty_core_NEGATIVE

/-- **NEGATIVE: formation and individual contentment do not imply
group stability.** The blocking market forms, its symmetric payoff
covers the standalone value so no singleton exits, yet a pair blocks:
pair payoff strictly exceeds the symmetric payoff. Neither universal
-- formation implies stability, individual rationality implies
stability -- holds. Checking members one at a time misses the group
deviation. -/
theorem formation_not_stable_NEGATIVE :
    FormsGrand blockingMarket ∧
    blockingMarket.standalone ≤ symPayoff blockingMarket ∧
    symPayoff blockingMarket < pairPayoff blockingMarket ∧
    2 * blockingMarket.grandWorth / 3 < blockingMarket.pairWorth ∧
    ¬ Stable3 blockingMarket ∧
    ¬ (∀ m : CoalitionMarket, FormsGrand m → Stable3 m) ∧
    ¬ (∀ m : CoalitionMarket,
      m.standalone ≤ symPayoff m → Stable3 m) := by
  have hform : FormsGrand blockingMarket := by
    norm_num [FormsGrand, blockingMarket]
  have hsing : blockingMarket.standalone ≤ symPayoff blockingMarket := by
    norm_num [symPayoff, blockingMarket]
  have hnot : ¬ Stable3 blockingMarket := by
    norm_num [Stable3, blockingMarket]
  refine ⟨hform, hsing, by norm_num [symPayoff, pairPayoff, blockingMarket],
    by norm_num [blockingMarket], hnot, ?_, ?_⟩
  · intro h
    exact hnot (h blockingMarket hform)
  · intro h
    exact hnot (h blockingMarket hsing)

#print axioms CoalitionStabilityAndMarketEntry.formation_not_stable_NEGATIVE

/-- **NEGATIVE: privately profitable entry can dilute incumbents.**
In the blocking market the entrant's symmetric payoff strictly exceeds
standalone value plus entry cost, so entry pays the entrant, while
each incumbent falls from the pair payoff to the symmetric payoff.
The universal that profitable entry preserves incumbent payoff is
false; entry gain and incumbent dilution coexist. -/
theorem profitable_entry_dilutes_NEGATIVE :
    blockingMarket.standalone + blockingMarket.entryCost
      < symPayoff blockingMarket ∧
    symPayoff blockingMarket - blockingMarket.standalone
        - blockingMarket.entryCost = 4 / 3 ∧
    symPayoff blockingMarket < pairPayoff blockingMarket ∧
    pairPayoff blockingMarket - symPayoff blockingMarket = 7 / 6 ∧
    ¬ (∀ m : CoalitionMarket,
      m.standalone + m.entryCost < symPayoff m →
      pairPayoff m ≤ symPayoff m) := by
  refine ⟨by norm_num [symPayoff, blockingMarket],
    by norm_num [symPayoff, blockingMarket],
    by norm_num [symPayoff, pairPayoff, blockingMarket],
    by norm_num [symPayoff, pairPayoff, blockingMarket], ?_⟩
  intro h
  have hle := h blockingMarket
    (by norm_num [symPayoff, blockingMarket])
  norm_num [symPayoff, pairPayoff, blockingMarket] at hle

#print axioms CoalitionStabilityAndMarketEntry.profitable_entry_dilutes_NEGATIVE

/-- **Headline package: coalition stability and market entry.** With
positive spending and capacities: stability implies formation, no
singleton exits and entry does not dilute incumbents; bargaining
shares exhaust the grand worth with equal gains and are individually
rational exactly inside the disagreement bound; entry gains exactly
past its threshold; and entry capacity strictly lowers the price and
incumbent revenue. This joins decentralised implementation of Stage
1387, price discovery of Stage 1388 and incentive-compatible
allocation of Stage 1389 by theme -- neighbouring stages prose-cited
only, not imported. -/
theorem coalition_stability_and_market_entry {m : CoalitionMarket}
    (hM : 0 < m.marketSpending) (hcap : 0 < m.incumbentCapacity)
    (hent : 0 < m.entrantCapacity) :
    (Stable3 m → FormsGrand m ∧ m.standalone ≤ symPayoff m ∧
      pairPayoff m ≤ symPayoff m) ∧
    (bargainShare m.grandWorth m.disagreement1 m.disagreement2 +
      bargainShare m.grandWorth m.disagreement2 m.disagreement1
        = m.grandWorth) ∧
    (bargainShare m.grandWorth m.disagreement1 m.disagreement2
        - m.disagreement1
      = bargainShare m.grandWorth m.disagreement2 m.disagreement1
        - m.disagreement2) ∧
    ((m.disagreement1 ≤
        bargainShare m.grandWorth m.disagreement1 m.disagreement2 ∧
      m.disagreement2 ≤
        bargainShare m.grandWorth m.disagreement2 m.disagreement1) ↔
      m.disagreement1 + m.disagreement2 ≤ m.grandWorth) ∧
    (0 < entryGain m ↔
      m.pairWorth + m.entryCost + m.standalone < m.grandWorth) ∧
    (pairPayoff m ≤ symPayoff m ↔
      m.pairWorth ≤ 2 * m.grandWorth / 3) ∧
    priceAfter m < priceBefore m ∧
    priceAfter m * m.incumbentCapacity < m.marketSpending := by
  have hform := formation_and_exit (m := m)
  have hstab := symmetric_stability_characterisation (m := m)
  have hbarg := bargaining_between_blocs (m := m)
  have hentry := entry_and_dilution (m := m)
  have hprice := market_entry_price (m := m) hM hcap hent
  exact ⟨fun h => ⟨hform.2.2.1 h, (hstab.2.2.2.1 h).1,
      (hstab.2.2.2.1 h).2⟩,
    hbarg.1, hbarg.2.2.1, hbarg.2.2.2.1, hentry.2.1, hentry.2.2.2.2.2.2.2.1,
    hprice.1, hprice.2.2.1⟩

#print axioms CoalitionStabilityAndMarketEntry.coalition_stability_and_market_entry

/-- **Landed legs, cited whole.** The Nash split maximises the Nash
product, is individually rational inside the disagreement bound, and
responds to a better outside option by half the improvement (Stage
1082); core allocations are efficient with every coalition paid at
least its worth, and stability here is exactly core membership; entry
lowers the full-regime price, can push an incumbent below its exit
threshold, and sunk entry cost against salvage opens the hysteresis
band (Stage 1157). -/
theorem cited_coalition_legs {ι J : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype J] [DecidableEq J] {F S : J → ℝ} {T : ℕ} {j : J}
    (hSF : S j < F j) (hT : 0 < T) {M : ℝ} (hM : 0 < M)
    {s capj : ℝ} (hs : 0 < s) (hcap : 0 < capj)
    (v : Finset ι → ℝ) (x : ι → ℝ) (hx : OwnershipFundCore.IsInCore v x)
    (Sg d1 d2 y : ℝ) (hir : d1 + d2 ≤ Sg) (d1' : ℝ) :
    (CoalitionBargaining.nash Sg d1 d2 y
      ≤ CoalitionBargaining.nash Sg d1 d2
          (CoalitionBargaining.split Sg d1 d2)) ∧
    (d1 ≤ CoalitionBargaining.split Sg d1 d2 ∧
      d2 ≤ Sg - CoalitionBargaining.split Sg d1 d2) ∧
    (CoalitionBargaining.split Sg d1' d2
        - CoalitionBargaining.split Sg d1 d2 = (d1' - d1) / 2) ∧
    (∑ i, x i = v Finset.univ) ∧
    (∀ C : Finset ι, v C ≤ ∑ i ∈ C, x i) ∧
    (StableAlloc v x ↔ OwnershipFundCore.IsInCore v x) ∧
    (∃ r : ℝ, S j / T < r ∧ r < F j / T ∧ ¬ F j / T < r ∧ ¬ r < S j / T) ∧
    M / (s + capj) < M / s ∧
    (∃ M' s' capj' ci capi thresh : ℝ, 0 < M' ∧ 0 < s' ∧ 0 < capj' ∧
      thresh ≤ (M' / s' - ci) * capi ∧
      (M' / (s' + capj') - ci) * capi < thresh) := by
  refine ⟨CoalitionBargaining.nash_split_best Sg d1 d2 y,
    CoalitionBargaining.nash_split_ir hir,
    CoalitionBargaining.outside_option_helps Sg d2 d1 d1',
    hx.isEfficient, fun C => hx.le_sum C, ?_,
    ComputeOperatorEntryExit.hysteresis_band
      (F := F) (S := S) (T := T) (j := j) hSF hT,
    ComputeOperatorEntryExit.entry_lowers_price
      (M := M) (s := s) (capj := capj) hM hs hcap,
    ComputeOperatorEntryExit.entry_can_cause_exit⟩
  rw [OwnershipFundCore.isInCore_iff_forall_finset]
  exact (stable_iff_no_blocking v x).1

#print axioms CoalitionStabilityAndMarketEntry.cited_coalition_legs

/-- **Non-vacuity witness.** Every headline quantity at the witness
numbers, headline hypotheses discharged in the statement: the witness
market is stable and forms, bargaining gains are equal, entry gains,
price falls; the blocking market forms with a blocking pair and
diluting profitable entry; the majority market is unstable. -/
theorem witness_concrete :
    0 < witnessMarket.marketSpending ∧
    0 < witnessMarket.incumbentCapacity ∧
    0 < witnessMarket.entrantCapacity ∧
    Stable3 witnessMarket ∧ FormsGrand witnessMarket ∧
    symPayoff witnessMarket = 5 ∧ pairPayoff witnessMarket = 9 / 2 ∧
    pairPayoff witnessMarket < symPayoff witnessMarket ∧
    witnessMarket.standalone ≤ symPayoff witnessMarket ∧
    3 * symPayoff witnessMarket = 15 ∧
    marginalContribution witnessMarket = 6 ∧
    entryGain witnessMarket = 3 ∧ 0 < entryGain witnessMarket ∧
    bargainShare witnessMarket.grandWorth witnessMarket.disagreement1
        witnessMarket.disagreement2 = 13 / 2 ∧
    bargainShare witnessMarket.grandWorth witnessMarket.disagreement2
        witnessMarket.disagreement1 = 17 / 2 ∧
    bargainShare witnessMarket.grandWorth witnessMarket.disagreement1
          witnessMarket.disagreement2
        + bargainShare witnessMarket.grandWorth witnessMarket.disagreement2
          witnessMarket.disagreement1 = 15 ∧
    bargainShare witnessMarket.grandWorth witnessMarket.disagreement1
          witnessMarket.disagreement2 - witnessMarket.disagreement1
      = 7 / 2 ∧
    witnessMarket.disagreement1 + witnessMarket.disagreement2
      ≤ witnessMarket.grandWorth ∧
    priceBefore witnessMarket = 5 ∧ priceAfter witnessMarket = 4 ∧
    priceAfter witnessMarket < priceBefore witnessMarket ∧
    priceBefore witnessMarket - priceAfter witnessMarket = 1 ∧
    priceAfter witnessMarket * witnessMarket.incumbentCapacity = 80 ∧
    witnessMarket.salvage ≤ symPayoff witnessMarket ∧
    FormsGrand blockingMarket ∧ ¬ Stable3 blockingMarket ∧
    blockingMarket.standalone ≤ symPayoff blockingMarket ∧
    symPayoff blockingMarket = 10 / 3 ∧
    pairPayoff blockingMarket = 9 / 2 ∧
    symPayoff blockingMarket < pairPayoff blockingMarket ∧
    marginalContribution blockingMarket = 1 ∧
    entryGain blockingMarket = -1 ∧
    blockingMarket.standalone + blockingMarket.entryCost
      < symPayoff blockingMarket ∧
    ¬ Stable3 majorityMarket ∧ FormsGrand majorityMarket ∧
    symPayoff majorityMarket = 1 / 3 ∧
    2 * symPayoff majorityMarket < majorityMarket.pairWorth := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_⟩ <;>
    norm_num [witnessMarket, blockingMarket, majorityMarket, Stable3,
      FormsGrand, symPayoff, pairPayoff, marginalContribution, entryGain,
      bargainShare, priceBefore, priceAfter]

#print axioms CoalitionStabilityAndMarketEntry.witness_concrete

end CoalitionStabilityAndMarketEntry
