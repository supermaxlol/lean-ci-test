/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import ESCIntegratedSettlementEquilibrium

/-!
# Post-wage ESC settlement equilibrium (Stage 1456) -- bridge/interface

Roadmap 1417--1466 (Post-Wage Productive Ownership Economy), Stage 1456.
Overlap audit classification: DUPLICATE. The duplicate scalar content of
the original draft has been removed; this file is now only a
bridge/interface to the existing result it restated.

**Results.**

* `headline_bridge`: corollary/instantiation of the existing
  `ESCIntegratedSettlementEquilibrium.package_funding_identity`, used as the proof. No parallel scalar
  state, kernel, ESC layer or organ architecture is defined here.
* `single_leg_failures_NEGATIVE (NEGATIVE)`: the source witness package with distributions raised
  from `1` to `100`: the distribution interface leg of `SettlementHypotheses` fails and the
  funding identity itself fails.
* `headline_bridge_witness`: `ESCIntegratedSettlementEquilibrium.witnessPackage` at date `0`, with
  `ESCIntegratedSettlementEquilibrium.witness` discharging `SettlementHypotheses`, applying
  `headline_bridge`.

**Supplied:** exactly the hypotheses of `ESCIntegratedSettlementEquilibrium.package_funding_identity`
(including any supplied prices, shares, packages or parameters in its
statement). Nothing in this file derives those hypotheses.
**Derived:** the bridge conclusion, the NEGATIVE and the witness.

**Status: PARTIAL.** Complete only as a bridge to the existing theorem
named above. integrated into the formal library in the integrated library, and no joint
equilibrium, empirical or real-economy claim is made beyond that
theorem's own statement.

**Not claimed.** Any result beyond `ESCIntegratedSettlementEquilibrium.package_funding_identity`, any
number about a real economy, or that the supplied hypotheses hold in
any particular application.
-/

namespace PostWageESCSettlementEquilibrium

/-- Headline bridge (overlap audit reuse wiring): this stage's headline
is wired to the existing `ESCIntegratedSettlementEquilibrium.package_funding_identity`, used here as the proof;
its hypotheses are supplied, not re-derived in this draft. -/
theorem headline_bridge :
    ∀ {P : Type*} {J : Type*} {H : Type*}
  [Fintype J] [Fintype H] (pkg : ESCIntegratedSettlementEquilibrium.SettlementPackage P J H) (t : ℕ)
  {adm upholds closed : ℕ → Prop},
  ESCIntegratedSettlementEquilibrium.SettlementHypotheses pkg t adm upholds closed →
    pkg.quantities.inputBill + pkg.quantities.wage * pkg.quantities.labour + pkg.quantities.maintenance +
            pkg.quantities.capex +
          pkg.quantities.distributions +
        ESCDerivedComputeFinanceEquilibrium.institutionalCost pkg.equilibrium =
      ComputeEventRevenueLedger.ledgerReceipts pkg.ledger t + pkg.quantities.financeIn :=
  @ESCIntegratedSettlementEquilibrium.package_funding_identity
#print axioms PostWageESCSettlementEquilibrium.headline_bridge

/-- NEGATIVE (same model, hypothesis dropped): the source witness
package with the distributions leg raised from `1` to `100`. The
distribution interface field of `SettlementHypotheses` fails
(equilibrium distribution `1` against quantities distributions
`100`), and the funding identity conclusion itself fails, since the
witness identity holds with distributions `1`. -/
theorem single_leg_failures_NEGATIVE :
    ¬ (({ ESCIntegratedSettlementEquilibrium.witnessPackage with
          quantities :=
            { ESCIntegratedSettlementEquilibrium.witnessPackage.quantities
              with distributions := 100 } }).quantities.inputBill +
        ({ ESCIntegratedSettlementEquilibrium.witnessPackage with
          quantities :=
            { ESCIntegratedSettlementEquilibrium.witnessPackage.quantities
              with distributions := 100 } }).quantities.wage *
          ({ ESCIntegratedSettlementEquilibrium.witnessPackage with
            quantities :=
              { ESCIntegratedSettlementEquilibrium.witnessPackage.quantities
                with distributions := 100 } }).quantities.labour +
        ({ ESCIntegratedSettlementEquilibrium.witnessPackage with
          quantities :=
            { ESCIntegratedSettlementEquilibrium.witnessPackage.quantities
              with distributions := 100 } }).quantities.maintenance +
        ({ ESCIntegratedSettlementEquilibrium.witnessPackage with
          quantities :=
            { ESCIntegratedSettlementEquilibrium.witnessPackage.quantities
              with distributions := 100 } }).quantities.capex +
        ({ ESCIntegratedSettlementEquilibrium.witnessPackage with
          quantities :=
            { ESCIntegratedSettlementEquilibrium.witnessPackage.quantities
              with distributions := 100 } }).quantities.distributions +
        ESCDerivedComputeFinanceEquilibrium.institutionalCost
          ({ ESCIntegratedSettlementEquilibrium.witnessPackage with
            quantities :=
              { ESCIntegratedSettlementEquilibrium.witnessPackage.quantities
                with distributions := 100 } }).equilibrium =
      ComputeEventRevenueLedger.ledgerReceipts
          ({ ESCIntegratedSettlementEquilibrium.witnessPackage with
            quantities :=
              { ESCIntegratedSettlementEquilibrium.witnessPackage.quantities
                with distributions := 100 } }).ledger 0 +
        ({ ESCIntegratedSettlementEquilibrium.witnessPackage with
          quantities :=
            { ESCIntegratedSettlementEquilibrium.witnessPackage.quantities
              with distributions := 100 } }).quantities.financeIn) ∧
      ¬ ESCIntegratedSettlementEquilibrium.SettlementHypotheses
          { ESCIntegratedSettlementEquilibrium.witnessPackage with
            quantities :=
              { ESCIntegratedSettlementEquilibrium.witnessPackage.quantities
                with distributions := 100 } }
          0 (fun _i : ℕ => True) (fun _i : ℕ => False)
          (fun _i : ℕ => True) := by
  constructor
  · intro hbad
    have hid := headline_bridge
      ESCIntegratedSettlementEquilibrium.witnessPackage 0
      ESCIntegratedSettlementEquilibrium.witness.1
    have hdist :
        ESCIntegratedSettlementEquilibrium.witnessPackage.quantities.distributions
          = 1 := rfl
    change ESCIntegratedSettlementEquilibrium.witnessPackage.quantities.inputBill +
        ESCIntegratedSettlementEquilibrium.witnessPackage.quantities.wage *
          ESCIntegratedSettlementEquilibrium.witnessPackage.quantities.labour +
        ESCIntegratedSettlementEquilibrium.witnessPackage.quantities.maintenance +
        ESCIntegratedSettlementEquilibrium.witnessPackage.quantities.capex +
        (100 : ℝ) +
        ESCDerivedComputeFinanceEquilibrium.institutionalCost
          ESCIntegratedSettlementEquilibrium.witnessPackage.equilibrium =
      ComputeEventRevenueLedger.ledgerReceipts
          ESCIntegratedSettlementEquilibrium.witnessPackage.ledger 0 +
        ESCIntegratedSettlementEquilibrium.witnessPackage.quantities.financeIn
      at hbad
    linarith
  · intro hhyp
    have h := hhyp.distribution_interface
    change ESCIntegratedSettlementEquilibrium.witnessPackage.equilibrium.distribution
        = (100 : ℝ) at h
    have hdist :
        ESCIntegratedSettlementEquilibrium.witnessPackage.equilibrium.distribution
          = 1 := rfl
    rw [hdist] at h
    norm_num at h
#print axioms PostWageESCSettlementEquilibrium.single_leg_failures_NEGATIVE

/-- Non-vacuity witness: the source witness package at date `0`
satisfies every `SettlementHypotheses` field (by
`ESCIntegratedSettlementEquilibrium.witness`), and `headline_bridge`
applied to it gives the funding identity conclusion. -/
theorem headline_bridge_witness :
    ESCIntegratedSettlementEquilibrium.SettlementHypotheses
        ESCIntegratedSettlementEquilibrium.witnessPackage 0
        (fun _i : ℕ => True) (fun _i : ℕ => False)
        (fun _i : ℕ => True) ∧
      ESCIntegratedSettlementEquilibrium.witnessPackage.quantities.inputBill +
          ESCIntegratedSettlementEquilibrium.witnessPackage.quantities.wage *
            ESCIntegratedSettlementEquilibrium.witnessPackage.quantities.labour +
          ESCIntegratedSettlementEquilibrium.witnessPackage.quantities.maintenance +
          ESCIntegratedSettlementEquilibrium.witnessPackage.quantities.capex +
          ESCIntegratedSettlementEquilibrium.witnessPackage.quantities.distributions +
          ESCDerivedComputeFinanceEquilibrium.institutionalCost
            ESCIntegratedSettlementEquilibrium.witnessPackage.equilibrium =
        ComputeEventRevenueLedger.ledgerReceipts
            ESCIntegratedSettlementEquilibrium.witnessPackage.ledger 0 +
          ESCIntegratedSettlementEquilibrium.witnessPackage.quantities.financeIn :=
  ⟨ESCIntegratedSettlementEquilibrium.witness.1,
    headline_bridge ESCIntegratedSettlementEquilibrium.witnessPackage 0
      ESCIntegratedSettlementEquilibrium.witness.1⟩
#print axioms PostWageESCSettlementEquilibrium.headline_bridge_witness

end PostWageESCSettlementEquilibrium
