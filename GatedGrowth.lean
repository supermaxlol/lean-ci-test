import StochasticGrowth
import EvidenceGate
import UncertainRun
import GrowingState

/-! Stage 444: evidence gating, record and audit replay inside the growing stochastic run.

Stage 443's run executes every date. Here a date (market step plus issuance) executes only when
the stage-428 gate certifies it: a quorum of `k` authorized attesters signed every enterprise's
reported loss and output, and settlement evidence is present. Otherwise the state is held.
Authorization, signatures and settlement are external facts supplied by an adapter.

Proved for every shock path and every evidence pattern:

(i) `g_provenance`: every change of state was certified;
(ii) `g_invariants`: at every date shares sum to 1 and resources are positive;
(iii) `g_certified`: at a certified date the 409 equilibrium holds, losses are absorbed exactly,
      and the next state is the stage-443 transition (with the 435 share law, `grow_share`);
(iv) `g_log_prefix`, `g_replay`: the record of executed dates is append-only, and an auditor
     replaying it from the initial state reproduces the current state;
(v) `g_nonanticipating`: same shocks before `t` give the same state at `t`;
(vi) `g_truth`: if fewer than `k` authorized attesters are dishonest, the loss figures used at a
     certified date are the true ones (stage 428 `quorum_truth`). Without that condition stage
     428 `certified_not_true` applies: the software checks evidence, it does not establish
     what happened. -/
noncomputable section
open scoped BigOperators

namespace GatedGrowth
open Classical
open CanonicalState GrowingState EvidenceGate StochasticGrowth

variable {H J S Sh A : Type*} [Fintype H] [Fintype J] [Fintype S] [Nonempty H]
  (rate : Sh → ℝ) {g0 : ℝ} (hg0 : 0 < g0) (hr : ∀ s, g0 ≤ rate s)
  (X : Sh → Inputs H J S) (lam : ℝ) (hl0 : 0 ≤ lam) (hl1 : lam ≤ 1)

/-- One date's transition: market step then issuance, driven by shock `s`. -/
def tr (s : Sh) (g : GState H J) : GState H J :=
  issue (rate s) lam (rate_nonneg rate hg0 hr s) hl0 hl1 (mstep (X s) g)

variable (G : Gate A J) (init : GState H J)

def grun (ω : ℕ → Sh) : ℕ → GState H J
  | 0 => init
  | t + 1 => if Cert G t then tr rate hg0 hr X lam hl0 hl1 (ω t) (grun ω t) else grun ω t

variable (ω : ℕ → Sh)

theorem g_provenance (t : ℕ)
    (h : grun rate hg0 hr X lam hl0 hl1 G init ω (t + 1) ≠ grun rate hg0 hr X lam hl0 hl1 G init ω t) :
    Cert G t := by
  by_contra hc
  exact h (by simp [grun, hc])

theorem g_invariants (t : ℕ) :
    (∀ j, ∑ i, sh (grun rate hg0 hr X lam hl0 hl1 G init ω t) j i = 1) ∧
      ∀ i, 0 < (grun rate hg0 hr X lam hl0 hl1 G init ω t).s.resources i :=
  ⟨fun j => (shares_distribution (grun rate hg0 hr X lam hl0 hl1 G init ω t).hN _ j).2,
    (grun rate hg0 hr X lam hl0 hl1 G init ω t).s.admissible.e_pos⟩

theorem g_certified (t : ℕ) (hc : Cert G t) :
    let g := grun rate hg0 hr X lam hl0 hl1 G init ω t
    OwnershipPositive.IsEquilibrium (X (ω t)).data g.s.resources g.s.ownership g.N
        (market g.hN (X (ω t)) g.s).1 (market g.hN (X (ω t)) g.s).2.1
        (market g.hN (X (ω t)) g.s).2.2 ∧
      (∀ j, CycleWaterfall.reserveUse (X (ω t)).loss g.s.reserve j
        + FundedProtection.payout
            (CycleWaterfall.pool (X (ω t)).loss g.s.reserve g.s.pool g.s.pool_nonneg) j
        + CycleResolution.limitedLoss (X (ω t)).loss g.s.reserve (X (ω t)).output g.N g.s.pool
            g.s.pool_nonneg j
        + CycleResolution.writeOff (X (ω t)).loss g.s.reserve (X (ω t)).output g.N g.s.pool
            g.s.pool_nonneg j = (X (ω t)).loss j) ∧
      grun rate hg0 hr X lam hl0 hl1 G init ω (t + 1) = tr rate hg0 hr X lam hl0 hl1 (ω t) g ∧
      ∀ j i, sh (grun rate hg0 hr X lam hl0 hl1 G init ω (t + 1)) j i
        = ShareConvergence.step (rate (ω t)) lam (Fintype.card H) (sh (mstep (X (ω t)) g) j i) := by
  intro g
  have hnext : grun rate hg0 hr X lam hl0 hl1 G init ω (t + 1) = tr rate hg0 hr X lam hl0 hl1 (ω t) g := by
    simp [grun, hc, g]
  refine ⟨step_equilibrium _ _ _, fun j => step_accounting _ _ j, hnext, fun j i => ?_⟩
  rw [hnext]
  exact issue_share _ hl0 hl1 _ j i

/-- Record of executed dates and their shocks. -/
def glog (ω : ℕ → Sh) : ℕ → List (ℕ × Sh)
  | 0 => []
  | t + 1 => if Cert G t then glog ω t ++ [(t, ω t)] else glog ω t

omit [Fintype H] [Fintype J] [Fintype S] [Nonempty H] in
theorem g_log_prefix (t : ℕ) : ∀ k, glog G ω t <+: glog G ω (t + k)
  | 0 => List.prefix_refl _
  | k + 1 => by
    have ih := g_log_prefix t k
    show glog G ω t <+: (if Cert G (t + k) then glog G ω (t + k) ++ [(t + k, ω (t + k))]
      else glog G ω (t + k))
    split_ifs
    · exact ih.trans (List.prefix_append _ _)
    · exact ih

def greplay (r : List (ℕ × Sh)) : GState H J :=
  r.foldl (fun g e => tr rate hg0 hr X lam hl0 hl1 e.2 g) init

theorem g_replay :
    ∀ t, greplay rate hg0 hr X lam hl0 hl1 init (glog G ω t)
      = grun rate hg0 hr X lam hl0 hl1 G init ω t
  | 0 => rfl
  | t + 1 => by
    have ih := g_replay t
    by_cases hc : Cert G t
    · simp only [glog, grun, hc, ite_true]
      rw [← ih]
      simp [greplay, List.foldl_append]
    · simp only [glog, grun, hc, ite_false]
      exact ih

theorem g_nonanticipating (ω' : ℕ → Sh) :
    ∀ t, (∀ k < t, ω k = ω' k) →
      grun rate hg0 hr X lam hl0 hl1 G init ω t = grun rate hg0 hr X lam hl0 hl1 G init ω' t
  | 0, _ => rfl
  | t + 1, h => by
    have ih := g_nonanticipating ω' t fun k hk => h k (Nat.lt_succ_of_lt hk)
    simp only [grun]
    rw [ih, h t (Nat.lt_succ_self t)]

omit [Fintype H] [Fintype S] [Nonempty H] in
/-- (vi) Certified loss figures are true under the honest-quorum condition. -/
theorem g_truth [Fintype A] (t : ℕ) (hc : Cert G t) (truth : J → ℝ) (f : ℕ)
    (hf : (Finset.univ.filter fun a =>
      G.auth a ∧ ¬ Honest (G.lossSig t) (X (ω t)).loss truth a).card ≤ f)
    (hfk : f < G.k) (j : J) : (X (ω t)).loss j = truth j :=
  quorum_truth G.auth G.k f (G.lossSig t) _ truth hf hfk hc.1 j


/-- Witness (Stage 444): `g_invariants` and `g_replay` on the shared model
with two-state rates `1` and `1 / 2`, mixed rule `lam = 1 / 2`, the shared
Stage 428 gate and the constant good path: at date `2` shares sum to `1`
with positive resources, and replaying the record reproduces the state. -/
theorem stage444_witness_g_invariants_replay :
    (∀ j : Unit, ∑ i : Fin 2,
        sh (grun (g0 := (1 : ℝ) / 2) (fun b : Bool => if b then (1 : ℝ) else 1 / 2) (by norm_num)
          (fun b : Bool => by cases b <;> norm_num)
          (fun _ : Bool => UncertainRun.stage427Inputs) ((1 : ℝ) / 2)
          (by norm_num) (by norm_num) EvidenceGate.stage428Gate
          GrowingState.stage439GState (fun _ : ℕ => true) 2) j i = 1) ∧
      (∀ i : Fin 2,
        0 < (grun (g0 := (1 : ℝ) / 2) (fun b : Bool => if b then (1 : ℝ) else 1 / 2) (by norm_num)
          (fun b : Bool => by cases b <;> norm_num)
          (fun _ : Bool => UncertainRun.stage427Inputs) ((1 : ℝ) / 2)
          (by norm_num) (by norm_num) EvidenceGate.stage428Gate
          GrowingState.stage439GState (fun _ : ℕ => true) 2).s.resources i) ∧
      greplay (g0 := (1 : ℝ) / 2) (fun b : Bool => if b then (1 : ℝ) else 1 / 2) (by norm_num)
          (fun b : Bool => by cases b <;> norm_num)
          (fun _ : Bool => UncertainRun.stage427Inputs) ((1 : ℝ) / 2)
          (by norm_num) (by norm_num) GrowingState.stage439GState
          (glog EvidenceGate.stage428Gate (fun _ : ℕ => true) 2) =
        grun (g0 := (1 : ℝ) / 2) (fun b : Bool => if b then (1 : ℝ) else 1 / 2) (by norm_num)
          (fun b : Bool => by cases b <;> norm_num)
          (fun _ : Bool => UncertainRun.stage427Inputs) ((1 : ℝ) / 2)
          (by norm_num) (by norm_num) EvidenceGate.stage428Gate
          GrowingState.stage439GState (fun _ : ℕ => true) 2 := by
  exact ⟨(g_invariants (g0 := (1 : ℝ) / 2) _ (by norm_num)
      (fun b : Bool => by cases b <;> norm_num) _ ((1 : ℝ) / 2) (by norm_num)
      (by norm_num) EvidenceGate.stage428Gate GrowingState.stage439GState
      (fun _ : ℕ => true) 2).1,
    (g_invariants (g0 := (1 : ℝ) / 2) _ (by norm_num)
      (fun b : Bool => by cases b <;> norm_num) _ ((1 : ℝ) / 2) (by norm_num)
      (by norm_num) EvidenceGate.stage428Gate GrowingState.stage439GState
      (fun _ : ℕ => true) 2).2,
    g_replay (g0 := (1 : ℝ) / 2) _ (by norm_num) (fun b : Bool => by cases b <;> norm_num) _
      ((1 : ℝ) / 2) (by norm_num) (by norm_num) EvidenceGate.stage428Gate
      GrowingState.stage439GState (fun _ : ℕ => true) 2⟩

/-- NEGATIVE (Stage 444): dropping the named hypothesis `hc`
(`Cert G t`) of `g_certified` in the same model, with settlement evidence
removed from the shared gate: date `0` is not certified and the growing
run is held at the initial state, with units still `6`. -/
theorem stage444_negative_drop_cert :
    let G : Gate (Fin 2) Unit :=
      { EvidenceGate.stage428Gate with settled := fun _ : ℕ => False }
    ¬ Cert G 0 ∧
      grun (g0 := (1 : ℝ) / 2) (fun b : Bool => if b then (1 : ℝ) else 1 / 2) (by norm_num)
          (fun b : Bool => by cases b <;> norm_num)
          (fun _ : Bool => UncertainRun.stage427Inputs) ((1 : ℝ) / 2)
          (by norm_num) (by norm_num) G GrowingState.stage439GState
          (fun _ : ℕ => true) 1 = GrowingState.stage439GState ∧
      (grun (g0 := (1 : ℝ) / 2) (fun b : Bool => if b then (1 : ℝ) else 1 / 2) (by norm_num)
          (fun b : Bool => by cases b <;> norm_num)
          (fun _ : Bool => UncertainRun.stage427Inputs) ((1 : ℝ) / 2)
          (by norm_num) (by norm_num) G GrowingState.stage439GState
          (fun _ : ℕ => true) 1).N () = 6 := by
  intro G
  have hcert : ¬ Cert G 0 := fun h => h.2.2
  have hheld : grun (g0 := (1 : ℝ) / 2) (fun b : Bool => if b then (1 : ℝ) else 1 / 2) (by norm_num)
        (fun b : Bool => by cases b <;> norm_num)
        (fun _ : Bool => UncertainRun.stage427Inputs) ((1 : ℝ) / 2)
        (by norm_num) (by norm_num) G GrowingState.stage439GState
        (fun _ : ℕ => true) 1 = GrowingState.stage439GState := by
    show (if Cert G 0 then
        tr (g0 := (1 : ℝ) / 2) (fun b : Bool => if b then (1 : ℝ) else 1 / 2) (by norm_num)
          (fun b : Bool => by cases b <;> norm_num)
          (fun _ : Bool => UncertainRun.stage427Inputs) ((1 : ℝ) / 2)
          (by norm_num) (by norm_num) true
          (grun (g0 := (1 : ℝ) / 2) (fun b : Bool => if b then (1 : ℝ) else 1 / 2) (by norm_num)
            (fun b : Bool => by cases b <;> norm_num)
            (fun _ : Bool => UncertainRun.stage427Inputs) ((1 : ℝ) / 2)
            (by norm_num) (by norm_num) G GrowingState.stage439GState
            (fun _ : ℕ => true) 0)
      else grun (g0 := (1 : ℝ) / 2) (fun b : Bool => if b then (1 : ℝ) else 1 / 2) (by norm_num)
          (fun b : Bool => by cases b <;> norm_num)
          (fun _ : Bool => UncertainRun.stage427Inputs) ((1 : ℝ) / 2)
          (by norm_num) (by norm_num) G GrowingState.stage439GState
          (fun _ : ℕ => true) 0) = GrowingState.stage439GState
    simp [grun, hcert]
  refine ⟨hcert, hheld, ?_⟩
  rw [hheld]
  norm_num [GrowingState.stage439GState]

end GatedGrowth

#print axioms GatedGrowth.g_provenance
#print axioms GatedGrowth.g_invariants
#print axioms GatedGrowth.g_certified
#print axioms GatedGrowth.g_log_prefix
#print axioms GatedGrowth.g_replay
#print axioms GatedGrowth.g_nonanticipating
#print axioms GatedGrowth.g_truth
#print axioms GatedGrowth.stage444_witness_g_invariants_replay
#print axioms GatedGrowth.stage444_negative_drop_cert
