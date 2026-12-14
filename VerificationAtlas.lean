/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import Mathlib
import EscPrimitives
import EvidenceAdmission
import FinancingClaims
import DisputeFinality
import MarkovShocks
import BeliefPrices
import DynamicIncomplete
import RiskWelfare
import StochasticBoundaries
import EvidenceEconomy
import EvidenceCost
import OptimalAudit
import CorrelatedAttesters
import ReputationAttestation
import ProductionChains
import CapacityReplacement
import SectorInvestment
import NetworkResilience
import GovernanceWelfareTheorem
import AccessFinance
import ConstitutionComparison
import ErrorBounds
import IntervalParameters
import SoftwareRefinement

/-!
# Verification, replication and empirical-boundary atlas (Stage 1099)

An index of what Stages 1040-1097 prove, where each result fails, and what kind of evidence
stands behind it.

**Kinds of evidence, kept apart.**
* Lean proofs: every declaration listed here is compiled with standard axioms only.
* Numerical simulation and data: Stages 1095 (theory-data interfaces), 1096 (simulation
  benchmarks) and 1098 (a real productive-asset case study) are outside this library. None of
  their numbers counts as proved. Cbonds and Stage IV data stay outside Lean.
* Tested software: the runtime worker and SQLite adapter are tested against retained controls,
  not proved. Stage 1097 proves refinement for the two functions it names only.

**Failure boundaries (NEGATIVE results), by block.**
* ESC finance: `n01` a price is not a probability; `n02` a quorum can recognise a false
  event; `n03` par payment of all claims fails without an outside absorber; `n04` a reversed
  recognition is never paid.
* Stochastic: `n05` the alternating chain does not converge; `n06` beliefs move prices;
  `n07` closing an asset loses value; `n08` aggregate risk cannot be insured; `n09` the flip
  boundary.
* Evidence: `n10` an uninformative test; `n11` no audit, no deterrence; `n12` a short
  budget cannot deter all; `n13` a common error floor; `n14` myopic attesters are not deterred.
* Networks: `n15` an unproductive chain is unbounded; `n16` capacity decays without
  replacement; `n17` linear returns go to a corner; `n18` an unproductive network serves no
  demand.
* Governance: `n19` capture without rules; `n20` whole units exclude; `n21` no levy, no
  movement; `n22` no payout rule dominates on both floor and reward.

**Guarantees used across blocks.** Stages 1090 (certified bounds) and 1093 (parameter robustness) are not re-exported here. They import the Bellman module, which clashes with the saver module used elsewhere. `g01` network output is unique;
`g04` contraction error bounds; `g05` interval soundness;
`g06` the waterfall implementation equals its specification.

**Open across the programme.** The ESC chain is not yet linked to the prices and quantities of
the Stage 1024 economy (Stages 1100-1105). Stages 1046, 1047, 1059, 1069, 1079 and 1089 are
PARTIAL for their roadmap goals.
-/

namespace VerificationAtlas

alias n01_price_not_probability := EscPrimitives.price_not_probability
alias n02_false_recognised := EvidenceAdmission.false_recognised
alias n03_par_trilemma := FinancingClaims.par_trilemma
alias n04_reversed_unpaid := DisputeFinality.reversed_unpaid
alias n05_no_convergence_flip := MarkovShocks.no_convergence_flip
alias n06_beliefs_move_prices := BeliefPrices.beliefs_move_prices
alias n07_closing_loses := DynamicIncomplete.closing_loses
alias n08_aggregate_risk := RiskWelfare.aggregate_risk_uninsurable
alias n09_flip_boundary := StochasticBoundaries.flip_boundary
alias n10_uninformative := EvidenceEconomy.uninformative
alias n11_no_audit := EvidenceCost.no_audit_no_deterrence
alias n12_budget_short := OptimalAudit.budget_short
alias n13_common_error_floor := CorrelatedAttesters.common_error_floor
alias n14_myopic_fails := ReputationAttestation.myopic_fails
alias n15_deep_chain := ProductionChains.deep_chain_unbounded
alias n16_no_replacement := CapacityReplacement.no_replacement_decays
alias n17_linear_corner := SectorInvestment.linear_le_best
alias n18_unproductive := NetworkResilience.unproductive_fails
alias n19_capture := GovernanceWelfareTheorem.capture_without_rules
alias n20_whole_units := AccessFinance.whole_unit_excludes
alias n21_no_levy := Inheritance.no_levy_persists
alias n22_no_dominance := ConstitutionComparison.no_dominance
alias g01_unique_output := ProductiveNetwork.leontief_unique
alias g04_error_bound := ErrorBounds.a_posteriori
alias g05_interval := IntervalParameters.steady_capacity_mem
alias g06_refinement := SoftwareRefinement.wfImpl_eq

end VerificationAtlas

#print axioms VerificationAtlas.n01_price_not_probability
#print axioms VerificationAtlas.n02_false_recognised
#print axioms VerificationAtlas.n03_par_trilemma
#print axioms VerificationAtlas.n04_reversed_unpaid
#print axioms VerificationAtlas.n05_no_convergence_flip
#print axioms VerificationAtlas.n06_beliefs_move_prices
#print axioms VerificationAtlas.n07_closing_loses
#print axioms VerificationAtlas.n08_aggregate_risk
#print axioms VerificationAtlas.n09_flip_boundary
#print axioms VerificationAtlas.n10_uninformative
#print axioms VerificationAtlas.n11_no_audit
#print axioms VerificationAtlas.n12_budget_short
#print axioms VerificationAtlas.n13_common_error_floor
#print axioms VerificationAtlas.n14_myopic_fails
#print axioms VerificationAtlas.n15_deep_chain
#print axioms VerificationAtlas.n16_no_replacement
#print axioms VerificationAtlas.n17_linear_corner
#print axioms VerificationAtlas.n18_unproductive
#print axioms VerificationAtlas.n19_capture
#print axioms VerificationAtlas.n20_whole_units
#print axioms VerificationAtlas.n21_no_levy
#print axioms VerificationAtlas.n22_no_dominance
#print axioms VerificationAtlas.g01_unique_output
#print axioms VerificationAtlas.g04_error_bound
#print axioms VerificationAtlas.g05_interval
#print axioms VerificationAtlas.g06_refinement
