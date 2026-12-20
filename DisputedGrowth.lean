import GatedGrowth
import DisputeAudit

/-! Stage 447: the stage-413 claims and dispute process wired into the growing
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


/-- Shared concrete one-enterprise model for Stage 447: two households,
`6` units, resources `![10, 12]`, holdings `![3, 3]`, reserve `5`, pool `4`. -/
def stage447Data : OwnershipCRRA.Data (Fin 1) Unit where
  delta := (1 : ℝ)
  gamma := (2 : ℝ)
  eta := fun _ : Unit => (1 : ℝ)
  income := fun _ : Unit => (3 : ℝ)
  weight := fun _ : Unit => (1 : ℝ)
  payoff := fun (_ : Unit) (_ : Fin 1) => (2 : ℝ)
  delta_pos := by norm_num
  gamma_pos := by norm_num
  eta_pos := fun _ : Unit => by norm_num
  income_pos := fun _ : Unit => by norm_num
  weight_pos := fun _ : Unit => by norm_num
  payoff_nonneg := fun (_ : Unit) (_ : Fin 1) => by norm_num
  payoff_injective := by
    intro a b h
    funext u
    fin_cases u
    have h0 := congrFun h ()
    simp only [Fin.sum_univ_one] at h0
    have h2 : (2 : ℝ) * a 0 = 2 * b 0 := h0
    linarith

def stage447Inputs : Inputs (Fin 2) (Fin 1) Unit where
  data := fun _ : Fin 2 => stage447Data
  income := ![(8 : ℝ), 9]
  income_pos := fun i : Fin 2 => by fin_cases i <;> norm_num
  loss := fun _ : Fin 1 => (8 : ℝ)
  output := fun _ : Fin 1 => (2 : ℝ)
  nextReserve := fun _ : Fin 1 => (3 : ℝ)
  nextReserve_nonneg := fun _ : Fin 1 => by norm_num
  nextPool := (2 : ℝ)
  nextPool_nonneg := by norm_num

def stage447Init : GState (Fin 2) (Fin 1) where
  N := fun _ : Fin 1 => (6 : ℝ)
  hN := fun _ : Fin 1 => by norm_num
  s :=
    { resources := ![(10 : ℝ), 12]
      ownership := fun (i : Fin 2) (_ : Fin 1) => ![(3 : ℝ), 3] i
      admissible :=
        ⟨fun i : Fin 2 => by fin_cases i <;> norm_num,
         fun (i : Fin 2) (_ : Fin 1) => by fin_cases i <;> norm_num,
         fun _ : Fin 1 => by norm_num [Fin.sum_univ_two]⟩
      reserve := fun _ : Fin 1 => (5 : ℝ)
      reserve_nonneg := fun _ : Fin 1 => by norm_num
      pool := (4 : ℝ)
      pool_nonneg := by norm_num }

def stage447Gate : Gate (Fin 2) (Fin 1) where
  auth := fun _ : Fin 2 => True
  k := 2
  lossSig := fun (_ : ℕ) (_ : Fin 1) => {(0 : Fin 2), 1}
  outSig := fun (_ : ℕ) (_ : Fin 1) => {(0 : Fin 2), 1}
  settled := fun _ : ℕ => True

/-- Claims record with the single claim still filed (not closed). -/
def stage447Claims : DateClaims 1 where
  attests := fun _ : Fin 1 => True
  upholds := fun _ : Fin 1 => True
  f0 := 6
  amt := fun _ : Fin 1 => 6
  final := DisputeAudit.initial 6 (fun _ : Fin 1 => 6)
  reach := DisputeAudit.Reachable.refl

/-- Witness (Stage 447): `d_invariants` on the one-enterprise model with
two-state rates `1` and `1 / 2`, mixed rule `lam = 1 / 2`, the concrete
gate and claims record and the constant good path: at date `2` shares sum
to `1` and resources are positive. Label remains PARTIAL: auditor and
arbiter judgments are supplied. -/
theorem stage447_witness_d_invariants :
    (∀ j : Fin 1, ∑ i : Fin 2,
        sh (drun (g0 := (1 : ℝ) / 2) (fun b : Bool => if b then (1 : ℝ) else 1 / 2) (by norm_num)
          (fun b : Bool => by cases b <;> norm_num)
          (fun _ : Bool => stage447Inputs) ((1 : ℝ) / 2) (by norm_num)
          (by norm_num) stage447Gate (fun _ : ℕ => stage447Claims) stage447Init
          (fun _ : ℕ => true) 2) j i = 1) ∧
      ∀ i : Fin 2,
        0 < (drun (g0 := (1 : ℝ) / 2) (fun b : Bool => if b then (1 : ℝ) else 1 / 2) (by norm_num)
          (fun b : Bool => by cases b <;> norm_num)
          (fun _ : Bool => stage447Inputs) ((1 : ℝ) / 2) (by norm_num)
          (by norm_num) stage447Gate (fun _ : ℕ => stage447Claims) stage447Init
          (fun _ : ℕ => true) 2).s.resources i := by
  exact ⟨(d_invariants (g0 := (1 : ℝ) / 2) _ (by norm_num)
      (fun b : Bool => by cases b <;> norm_num) _ ((1 : ℝ) / 2) (by norm_num)
      (by norm_num) stage447Gate (fun _ : ℕ => stage447Claims) stage447Init
      (fun _ : ℕ => true) 2).1,
    (d_invariants (g0 := (1 : ℝ) / 2) _ (by norm_num)
      (fun b : Bool => by cases b <;> norm_num) _ ((1 : ℝ) / 2) (by norm_num)
      (by norm_num) stage447Gate (fun _ : ℕ => stage447Claims) stage447Init
      (fun _ : ℕ => true) 2).2⟩

/-- NEGATIVE (Stage 447): dropping the named hypothesis `hc`
(`Cert G t ∧ ClaimsOK ...`) of `d_executed` in the same model: the single
claim is still filed, so `ClaimsOK` fails and the run is held at the
initial state at date `1` even though the gate certifies. -/
theorem stage447_negative_drop_claims_ok :
    ¬ ClaimsOK stage447Claims stage447Inputs stage447Init ∧
      drun (g0 := (1 : ℝ) / 2) (fun b : Bool => if b then (1 : ℝ) else 1 / 2) (by norm_num)
          (fun b : Bool => by cases b <;> norm_num)
          (fun _ : Bool => stage447Inputs) ((1 : ℝ) / 2) (by norm_num)
          (by norm_num) stage447Gate (fun _ : ℕ => stage447Claims) stage447Init
          (fun _ : ℕ => true) 1 = stage447Init := by
  have hclaims : ¬ ClaimsOK stage447Claims stage447Inputs stage447Init := by
    intro h
    have h0 := h.1 0
    simp [stage447Claims, DisputeAudit.initial] at h0
  refine ⟨hclaims, ?_⟩
  show (if Cert stage447Gate 0 ∧
        ClaimsOK stage447Claims stage447Inputs
          (drun (g0 := (1 : ℝ) / 2) (fun b : Bool => if b then (1 : ℝ) else 1 / 2) (by norm_num)
            (fun b : Bool => by cases b <;> norm_num)
            (fun _ : Bool => stage447Inputs) ((1 : ℝ) / 2) (by norm_num)
            (by norm_num) stage447Gate (fun _ : ℕ => stage447Claims) stage447Init
            (fun _ : ℕ => true) 0)
      then tr (g0 := (1 : ℝ) / 2) (fun b : Bool => if b then (1 : ℝ) else 1 / 2) (by norm_num)
          (fun b : Bool => by cases b <;> norm_num)
          (fun _ : Bool => stage447Inputs) ((1 : ℝ) / 2) (by norm_num)
          (by norm_num) true
          (drun (g0 := (1 : ℝ) / 2) (fun b : Bool => if b then (1 : ℝ) else 1 / 2) (by norm_num)
            (fun b : Bool => by cases b <;> norm_num)
            (fun _ : Bool => stage447Inputs) ((1 : ℝ) / 2) (by norm_num)
            (by norm_num) stage447Gate (fun _ : ℕ => stage447Claims) stage447Init
            (fun _ : ℕ => true) 0)
      else drun (g0 := (1 : ℝ) / 2) (fun b : Bool => if b then (1 : ℝ) else 1 / 2) (by norm_num)
          (fun b : Bool => by cases b <;> norm_num)
          (fun _ : Bool => stage447Inputs) ((1 : ℝ) / 2) (by norm_num)
          (by norm_num) stage447Gate (fun _ : ℕ => stage447Claims) stage447Init
          (fun _ : ℕ => true) 0) = stage447Init
  simp [drun, hclaims]

end DisputedGrowth

#print axioms DisputedGrowth.d_provenance
#print axioms DisputedGrowth.d_invariants
#print axioms DisputedGrowth.d_executed
#print axioms DisputedGrowth.stage447_witness_d_invariants
#print axioms DisputedGrowth.stage447_negative_drop_claims_ok
