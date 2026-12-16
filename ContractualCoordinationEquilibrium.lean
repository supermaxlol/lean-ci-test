/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import ContractFormation

/-!
# Contractual coordination equilibrium (Stage 1561)

TEER roadmap 1517--1616, Milestone 35 (1557--1566), endogenous economic coordination, Stage 1561: `ContractualCoordinationEquilibrium`.
Separate draft in `workspace/drafts-1517-1616/`; not integrated into the
formal library, and neighbouring draft stages are prose-cited only, not
imported. Roadmap requirement: Characterise coordination through contracts, contingent claims and negotiated arrangements.

Overlap: landed `ContractFormation`, `ContractGovernanceCorrespondence` and `RiskSharingContracts` already treat contract formation and sharing; this file is a bridge/interface layer joining surplus-split participation to the landed formation example.

**Results.**

* `firstGain`
* `secondGain`
* `gains_exhaust_surplus`
* `both_gains_nonneg`
* `one_sided_split_NEGATIVE`
* `cited_leg`
* `headline`
* `witness_concrete`

The NEGATIVE and the concrete witness are among the results above;
`headline` joins the principal result of this layer with `cited_leg`,
the landed result cited whole and not re-derived.

**Supplied:** the coordination surplus, the split share, and the contract in the cited leg.
**Derived:** each party's gain, that gains exhaust the surplus, participation bounds, and the NEGATIVE.

**Built on.** `ContractFormation`: `ContractFormation.forms_example`, cited whole through
`cited_leg` and composed in `headline`.

**Status: PARTIAL.** The stated layer above is complete as stated. Not
yet joined: the full canonical TEER state and transition, derivation of
the supplied quantities from earlier TEER stages, empirical measurement,
and integration with neighbouring stages.

**Not claimed.** No claim that the split is bargained fairly, that contracts are complete, or that consent is uncoerced. Witness numbers are stated numbers, not measurements.
-/

namespace ContractualCoordinationEquilibrium

noncomputable section

def firstGain (surplus share : ℝ) : ℝ := share * surplus

def secondGain (surplus share : ℝ) : ℝ := (1 - share) * surplus

theorem gains_exhaust_surplus (surplus share : ℝ) :
    firstGain surplus share + secondGain surplus share = surplus := by
  unfold firstGain secondGain; ring

theorem both_gains_nonneg (surplus share : ℝ)
    (hs : 0 ≤ surplus) (h0 : 0 ≤ share) (h1 : share ≤ 1) :
    0 ≤ firstGain surplus share ∧ 0 ≤ secondGain surplus share := by
  unfold firstGain secondGain
  constructor
  · exact mul_nonneg h0 hs
  · exact mul_nonneg (by linarith) hs

/-- NEGATIVE: a share above one makes the second party's gain negative;
the split still exhausts the surplus but participation fails. -/
theorem one_sided_split_NEGATIVE :
    firstGain 100 2 = 200 ∧ secondGain 100 2 = -100 ∧
    secondGain 100 2 < 0 := by
  unfold firstGain secondGain; norm_num

/-- Cited landed leg: distinct parties and a positive amount form an
enforceable contract (`ContractFormation.forms_example`). -/
theorem cited_leg {P K : Type*} [DecidableEq P]
    (c : EscPrimitives.Contract P K) (hne : c.payer ≠ c.payee)
    (hpos : 0 < c.amount) :
    ContractFormation.Forms ⟨c.payer, c⟩ ⟨c.payee, c⟩ :=
  ContractFormation.forms_example c hne hpos

theorem headline {P K : Type*} [DecidableEq P]
    (c : EscPrimitives.Contract P K) (hne : c.payer ≠ c.payee)
    (hpos : 0 < c.amount) (surplus share : ℝ) :
    firstGain surplus share + secondGain surplus share = surplus ∧
    ContractFormation.Forms ⟨c.payer, c⟩ ⟨c.payee, c⟩ :=
  ⟨gains_exhaust_surplus surplus share, cited_leg c hne hpos⟩

theorem witness_concrete :
    firstGain 100 (1 / 4) = 25 ∧ secondGain 100 (1 / 4) = 75 ∧
    firstGain 100 (1 / 4) + secondGain 100 (1 / 4) = 100 := by
  unfold firstGain secondGain; norm_num

#print axioms ContractualCoordinationEquilibrium.firstGain
#print axioms ContractualCoordinationEquilibrium.secondGain
#print axioms ContractualCoordinationEquilibrium.gains_exhaust_surplus
#print axioms ContractualCoordinationEquilibrium.both_gains_nonneg
#print axioms ContractualCoordinationEquilibrium.one_sided_split_NEGATIVE
#print axioms ContractualCoordinationEquilibrium.cited_leg
#print axioms ContractualCoordinationEquilibrium.headline
#print axioms ContractualCoordinationEquilibrium.witness_concrete

end

end ContractualCoordinationEquilibrium
