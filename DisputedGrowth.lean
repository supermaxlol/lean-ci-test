import GatedGrowth
import DisputeAudit

/-! Stage 447 (draft): the stage-413 claims and dispute process wired into the growing
stochastic run.

Enterprises are `Fin n`. For each date `t`, a protection-claims record `D t` gives the stage-413
process: claim amounts, pool funds `f0`, external predicates `attests` (independent auditor) and
`upholds` (arbiter), and a final claims state reachable from the initial one under the 413
rules. A date executes only when
* the stage-428 gate certifies it (quorum-signed loss and output, settlement evidence), AND
* `ClaimsOK`: every claim is closed (paid or rejected; no dispute open), and the protection payout
  the run uses for each enterprise equals the amount the claims process paid it.
Otherwise the state is held.

Proved for every shock path, evidence pattern and claims record:

(i) `d_provenance`: every change of state had certified evidence and closed, matching claims;
(ii) `d_invariants`: shares sum to 1 and resources are positive at every date;
(iii) `d_executed`: at an executed date the 409 equilibrium holds, losses are absorbed exactly,
      the next state is the stage-443 transition, and
      * each enterprise's protection payout is the amount of a claim that the auditor attested,
        and that the arbiter upheld if it was ever disputed (due process, stage 413);
      * total protection paid is at most the pool funds of the claims process (conservation).

The auditor's and arbiter's judgments are external facts; the software requires them, it does
not make them true. -/
noncomputable section
open scoped BigOperators

namespace DisputedGrowth
open Classical
open CanonicalState GrowingState EvidenceGate StochasticGrowth GatedGrowth

/-- A date's protection-claims record under the stage-413 rules. -/
structure DateClaims (n : ℕ) where
  attests : Fin n → Prop
  upholds : Fin n → Prop
  f0 : ℕ
  amt : Fin n → ℕ
  final : DisputeAudit.State n
  reach : DisputeAudit.Reachable attests upholds (DisputeAudit.initial f0 amt) final

variable {H S Sh A : Type*} [Fintype H] [Fintype S] [Nonempty H] {n : ℕ}
  (rate : Sh → ℝ) {g0 : ℝ} (hg0 : 0 < g0) (hr : ∀ s, g0 ≤ rate s)
  (X : Sh → Inputs H (Fin n) S) (lam : ℝ) (hl0 : 0 ≤ lam) (hl1 : lam ≤ 1)
  (G : Gate A (Fin n)) (D : ℕ → DateClaims n) (init : GState H (Fin n))

/-- Protection payout used by the run for enterprise `j` at date `t` in state `g`. -/
def payout (x : Inputs H (Fin n) S) (g : GState H (Fin n)) (j : Fin n) : ℝ :=
  FundedProtection.payout (CycleWaterfall.pool x.loss g.s.reserve g.s.pool g.s.pool_nonneg) j

def ClaimsOK (d : DateClaims n) (x : Inputs H (Fin n) S) (g : GState H (Fin n)) : Prop :=
  (∀ i, (d.final.claims i).st = .paid ∨ (d.final.claims i).st = .rejected) ∧
    ∀ j, payout x g j = (DisputeAudit.paidAmt d.final j : ℝ)

def drun (ω : ℕ → Sh) : ℕ → GState H (Fin n)
  | 0 => init
  | t + 1 => if Cert G t ∧ ClaimsOK (D t) (X (ω t)) (drun ω t)
      then tr rate hg0 hr X lam hl0 hl1 (ω t) (drun ω t) else drun ω t

variable (ω : ℕ → Sh)

theorem d_provenance (t : ℕ)
    (h : drun rate hg0 hr X lam hl0 hl1 G D init ω (t + 1)
      ≠ drun rate hg0 hr X lam hl0 hl1 G D init ω t) :
    Cert G t ∧ ClaimsOK (D t) (X (ω t)) (drun rate hg0 hr X lam hl0 hl1 G D init ω t) := by
  by_contra hc
  exact h (by simp only [drun]; simp [hc])

theorem d_invariants (t : ℕ) :
    (∀ j, ∑ i, sh (drun rate hg0 hr X lam hl0 hl1 G D init ω t) j i = 1) ∧
      ∀ i, 0 < (drun rate hg0 hr X lam hl0 hl1 G D init ω t).s.resources i :=
  ⟨fun j => (shares_distribution (drun rate hg0 hr X lam hl0 hl1 G D init ω t).hN _ j).2,
    (drun rate hg0 hr X lam hl0 hl1 G D init ω t).s.admissible.e_pos⟩

theorem d_executed (t : ℕ)
    (hc : Cert G t ∧ ClaimsOK (D t) (X (ω t)) (drun rate hg0 hr X lam hl0 hl1 G D init ω t)) :
    let g := drun rate hg0 hr X lam hl0 hl1 G D init ω t
    OwnershipPositive.IsEquilibrium (X (ω t)).data g.s.resources g.s.ownership g.N
        (market g.hN (X (ω t)) g.s).1 (market g.hN (X (ω t)) g.s).2.1
        (market g.hN (X (ω t)) g.s).2.2 ∧
      (∀ j, CycleWaterfall.reserveUse (X (ω t)).loss g.s.reserve j + payout (X (ω t)) g j
        + CycleResolution.limitedLoss (X (ω t)).loss g.s.reserve (X (ω t)).output g.N g.s.pool
            g.s.pool_nonneg j
        + CycleResolution.writeOff (X (ω t)).loss g.s.reserve (X (ω t)).output g.N g.s.pool
            g.s.pool_nonneg j = (X (ω t)).loss j) ∧
      drun rate hg0 hr X lam hl0 hl1 G D init ω (t + 1) = tr rate hg0 hr X lam hl0 hl1 (ω t) g ∧
      (∀ j, payout (X (ω t)) g j ≠ 0 →
        ((D t).final.claims j).wasDisputed = true → (D t).upholds j) ∧
      (∀ j, payout (X (ω t)) g j ≠ 0 → (D t).attests j) ∧
      ∑ j, payout (X (ω t)) g j ≤ (D t).f0 := by
  intro g
  have hnext : drun rate hg0 hr X lam hl0 hl1 G D init ω (t + 1)
      = tr rate hg0 hr X lam hl0 hl1 (ω t) g := by
    simp only [drun]; simp [hc]; rfl
  have hpaid : ∀ j, payout (X (ω t)) g j ≠ 0 → ((D t).final.claims j).st = .paid := by
    intro j hj
    rw [hc.2.2 j] at hj
    by_contra hst
    exact hj (by simp [DisputeAudit.paidAmt, hst])
  refine ⟨step_equilibrium _ _ _, fun j => step_accounting _ _ j, hnext, ?_, ?_, ?_⟩
  · intro j hj hw
    exact DisputeAudit.paid_disputed_upheld _ _ (D t).reach j (hpaid j hj) hw
  · intro j hj
    exact DisputeAudit.paid_attested _ _ (D t).reach j (hpaid j hj)
  · rw [Finset.sum_congr rfl fun j _ => hc.2.2 j, ← Nat.cast_sum]
    exact_mod_cast DisputeAudit.paid_le_funds _ _ (D t).reach

end DisputedGrowth

#print axioms DisputedGrowth.d_provenance
#print axioms DisputedGrowth.d_invariants
#print axioms DisputedGrowth.d_executed
