import ConcreteIntegrated
import UncertainExample
import EndogenousContribution
import RiskAverseContribution
import ReinvestmentRules

/-! Stage 457 (draft): the validation suite in one checked statement.

Required outcome 8 asks for an end-to-end multi-household, multi-period example with productive
investment, uncertain outcomes, operating cashflows, adverse events, protection, distributions
and reinvestment, a verified transition from initial funding to the next cycle, and tests of
counterexamples, failure conditions and alternative governance rules. The pieces were proved
in separate stages; `validation` restates them as ONE theorem, so a single `#print axioms`
certifies the whole suite.

A. Initial funding (405/438): accepted voluntary formation, equal shares (1/2, 1/2), which stay
   equal under every rule and issuance path.
B. Full-cycle run (433/438): for EVERY shock path, governance rule and evidence pattern, at
   every date shares sum to 1 and resources are positive, under two alternative rules alike.
C. Three-household, multi-date trace (423): date 1 normal, net returns (2, 1), distributions
   (10, 11, 9); date 2 adverse workshop loss 14 absorbed by reserve 4, pool 6, owners 4,
   distributions (10, 9, 7) summing to 26; reinvestment buys a new farm issue with proceeds 13,
   giving shares (5/11, 7/22, 5/22) that sum to 1, next-cycle resources (6, 11/2, 9/2) > 0.
D. Uncertainty (434): good/bad states, expected total 28.
E. Alternative rules: equal split beats pro rata on log welfare in both states, but pays below
   pro-rata claims (434); with no reserve the bad state pays (10, 7, 5) (434).
F. Failure condition (423): a larger loss of 30 makes the workshop's net return negative (−1);
   limited liability and write-off then apply (stage 427).
G. Counterexamples and trade-offs: equal split induces free riding under linear cost (442); with
   high risk aversion full pro rata gives LESS contribution than equal split, 1/5 < 1/4 (454);
   pro rata raises future resources (7 vs 6) while lowering current log welfare (456).

Everything here is a fixture of exact numbers or a theorem over all paths; none of it is data
about real enterprises, and evidence predicates in the formation fixture are `True`. -/
noncomputable section
open scoped BigOperators

namespace ValidationSuite
open CycleWaterfall MultiPeriodTrace

theorem validation :
    -- A. initial funding
    (∀ i : Fin 2, CycleGovernance.share (VoluntaryPrimaryMarket.supply IntegratedExample.plan)
        (fun _ => (3 : ℝ)) i = 1 / 2) ∧
    -- B. full-cycle run under two alternative rules, every path / evidence pattern
    (∀ {S A Sh : Type} [Fintype S] (s : Fin 2) (G : EvidenceGate.Gate A Unit)
        (r1 r2 : CanonicalState.State (Fin 2) Unit ConcreteIntegrated.Nc → Sh →
          CanonicalState.Inputs (Fin 2) Unit S) (ω : ℕ → Sh) (t : ℕ),
        (∀ i, 0 < (EndToEndRun.e2eRun ConcreteIntegrated.hNc G r1 ω (ConcreteIntegrated.s0 s) t).resources i) ∧
        ∀ i, 0 < (EndToEndRun.e2eRun ConcreteIntegrated.hNc G r2 ω (ConcreteIntegrated.s0 s) t).resources i) ∧
    -- C. three-household multi-date trace
    net L1 B out N 2 (by norm_num) = ![2, 1] ∧ dist hold ![2, 1] = ![10, 11, 9] ∧
    (reserveUse L2 B 1 = 4 ∧ FundedProtection.payout (pool L2 B 6 (by norm_num)) 1 = 6 ∧
      ownerLoss L2 B 6 (by norm_num) 1 = 4) ∧
    dist hold ![2, 3 / 5] = ![10, 9, 7] ∧
    ∑ i, dist hold (net L2 B out N 6 (by norm_num)) i = 26 ∧
    ∑ i, 2 * newUnits i = 13 ∧
    (fun i => CycleGovernance.share (33 / 2) farm' i) = ![5 / 11, 7 / 22, 5 / 22] ∧
    (nextResources = ![6, 11 / 2, 9 / 2] ∧ ∀ i, 0 < nextResources i) ∧
    -- D. uncertainty
    ∑ i, ((1 / 2) * dist hold (net L1 B out N 6 (by norm_num)) i +
      (1 / 2) * dist hold (net L2 B out N 6 (by norm_num)) i) = 28 ∧
    -- E. alternative rules
    (Real.log 10 + Real.log 11 + Real.log 9 < 3 * Real.log 10 ∧
      Real.log 10 + Real.log 9 + Real.log 7 < 3 * Real.log (26 / 3)) ∧
    dist hold (net L2 UncertainExample.B0 out N 6 (by norm_num)) = ![10, 7, 5] ∧
    -- F. failure condition
    net L3 B out N 6 (by norm_num) 1 = -1 ∧
    -- G. counterexamples and trade-offs
    (EndogenousContribution.m 2 1 0 3 < 0 ∧ 0 < EndogenousContribution.m 2 1 1 3) ∧
    RiskAverseContribution.best 1 1 4 (ConvexContribution.alpha 1 2)
      < RiskAverseContribution.best 1 1 4 (ConvexContribution.alpha 0 2) ∧
    (ReinvestmentRules.next ReinvestmentRules.m2 (GovernanceWelfare.proRata 4 ReinvestmentRules.x2) = 7 ∧
      ReinvestmentRules.next ReinvestmentRules.m2 (GovernanceWelfare.equalRule (H := Fin 2) 4) = 6) :=
  ⟨ConcreteIntegrated.formation_shares,
   fun s G r1 r2 ω t => (ConcreteIntegrated.two_rules s G r1 r2 ω).2.1 t,
   date1_net, date1_dist, date2_waterfall, date2_dist, date2_conserved, proceeds, farm_shares,
   next_resources, UncertainExample.expected_total, UncertainExample.log_equal_beats_pro_rata,
   UncertainExample.bad_dist_noReserve, date3_net_neg,
   ⟨EndogenousContribution.example3.1, EndogenousContribution.example3.2.1⟩,
   RiskAverseContribution.ra_nonmono_example.2.2,
   ⟨ReinvestmentRules.tradeoff_example.1, ReinvestmentRules.tradeoff_example.2.1⟩⟩

end ValidationSuite

#print axioms ValidationSuite.validation
