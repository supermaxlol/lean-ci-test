import OwnershipComposition
import IntegratedExample

/-! Stage 438 (draft): the integrated theorem on a concrete accepted economy.

The economy is the accepted stage-405 voluntary formation: two CRRA households with cash 16
and 20, plan cap 6, physical cost 7, reserve 5, risky output, equilibrium price 2 and 3 units
each. Its first-date loss is 8 in formation state `s`, and the ongoing reserve and pool start
at 0. On this one economy:

* `concrete_run`: for ANY shock path, ANY governance rule and ANY evidence pattern, the full
  stage-433 conclusion holds: first-date accounting, date-0 ownership (3, 3), and at certified
  dates equilibrium, carry-forward and exact loss absorption. At every date, shares form a
  distribution and resources are positive, with provenance, replay and no look-ahead.
* `two_rules`: for two ALTERNATIVE rules on the same shock path, both runs start from the same
  formation ownership, and both satisfy all invariants at every date.
* `formation_shares`: the formation shares are (1/2, 1/2). Under the 435 share law they stay
  (1/2, 1/2) for every rule `lam` and every issuance path: equal holders remain equal.

Stage 405 gives the realized first-cycle numbers for this economy (good and bad state).
Evidence predicates in 405 are `True`; this is a fixture, not a claim about real consent or
settlement. -/
noncomputable section
open scoped BigOperators

namespace ConcreteIntegrated
open IntegratedExample CanonicalState EvidenceGate EndToEndRun

abbrev Nc : Unit → ℝ := fun _ => VoluntaryPrimaryMarket.supply plan

theorem hNc : ∀ j : Unit, 0 < Nc j := fun _ => VoluntaryPrimaryMarket.supply_pos plan

/-- The concrete date-0 state from the accepted formation. -/
def s0 (s : Fin 2) : State (Fin 2) Unit Nc :=
  ofFormation plan economy 2 (fun _ => 3) formation s 8 (fun _ => 0) (fun _ => le_rfl) 0 le_rfl

theorem concrete_run {S A Sh : Type*} [Fintype S] (s : Fin 2) (G : Gate A Unit)
    (rule : State (Fin 2) Unit Nc → Sh → Inputs (Fin 2) Unit S) (ω : ℕ → Sh) :
    type_of% (IntegratedEconomy.integrated_economy plan economy 2 (fun _ => 3) formation s 8
      (fun _ => 0) (fun _ => le_rfl) 0 le_rfl G rule ω) :=
  IntegratedEconomy.integrated_economy plan economy 2 (fun _ => 3) formation s 8
    (fun _ => 0) (fun _ => le_rfl) 0 le_rfl G rule ω

theorem two_rules {S A Sh : Type*} [Fintype S] (s : Fin 2) (G : Gate A Unit)
    (r1 r2 : State (Fin 2) Unit Nc → Sh → Inputs (Fin 2) Unit S) (ω : ℕ → Sh) :
    (e2eRun hNc G r1 ω (s0 s) 0).ownership = (e2eRun hNc G r2 ω (s0 s) 0).ownership ∧
      (∀ t, (∀ i, 0 < (e2eRun hNc G r1 ω (s0 s) t).resources i) ∧
        ∀ i, 0 < (e2eRun hNc G r2 ω (s0 s) t).resources i) ∧
      (∀ t, ∑ i, CycleGovernance.share (Nc ()) (fun i => (e2eRun hNc G r1 ω (s0 s) t).ownership i ()) i = 1 ∧
        ∑ i, CycleGovernance.share (Nc ()) (fun i => (e2eRun hNc G r2 ω (s0 s) t).ownership i ()) i = 1) :=
  ⟨rfl, fun t => ⟨(e2e_invariants hNc G r1 ω _ t).2, (e2e_invariants hNc G r2 ω _ t).2⟩,
    fun t => ⟨(e2e_invariants hNc G r1 ω _ t).1 (), (e2e_invariants hNc G r2 ω _ t).1 ()⟩⟩

theorem formation_shares (i : Fin 2) :
    CycleGovernance.share (VoluntaryPrimaryMarket.supply plan) (fun _ => (3 : ℝ)) i = 1 / 2 := by
  norm_num [CycleGovernance.share, VoluntaryPrimaryMarket.supply, plan]

theorem equal_holders_stay (γ : ℕ → ℝ) (hγ : ∀ t, 0 ≤ γ t) (lam : ℝ) :
    ∀ t, ShareConvergence.path γ lam 2 (1 / 2) t = 1 / 2
  | 0 => rfl
  | t + 1 => by
    show ShareConvergence.step (γ t) lam 2 (ShareConvergence.path γ lam 2 (1 / 2) t) = 1 / 2
    rw [equal_holders_stay γ hγ lam t]
    have : (1 + γ t) ≠ 0 := by linarith [hγ t]
    unfold ShareConvergence.step; field_simp; ring

end ConcreteIntegrated

#print axioms ConcreteIntegrated.concrete_run
#print axioms ConcreteIntegrated.two_rules
#print axioms ConcreteIntegrated.formation_shares
#print axioms ConcreteIntegrated.equal_holders_stay
