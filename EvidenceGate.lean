import UncertainRun

/-! Stage 428: evidence gating, persistent records and audit replay for the canonical run.

Stage 409 takes each date's `Inputs` (reported losses, output, reserves, ...) as data. Here a
date's transition is executed only when its inputs carry evidence:

* a quorum of `k` AUTHORIZED attesters signed the reported loss of every enterprise;
* a quorum signed the reported output of every enterprise;
* settlement evidence for the date is present.

`auth` (who is authorized), the signer sets and `settled` are external: an adapter outside
the software authenticates actors and supplies them. Otherwise the state is held unchanged.

Proved:

(i) `gated_executed_certified`: every executed transition was certified (provenance);
(ii) `gated_interface`: a certified date satisfies the stage-409 date equilibrium and exact
     loss accounting; `gated_shares`, `gated_resources_pos`: in every state the shares sum
     to 1 and resources are positive, executed or held;
(iii) `log_prefix`: the record of executed transitions is append-only. The record at date
      `t` is a prefix of the record at every later date;
(iv) `replay_log`: an independent auditor who has only the initial state and the record
     recomputes the current state exactly (no access to the evidence or the world needed);
(v) `quorum_truth`: IF honest attesters sign only true figures and at most `f < k` authorized
    attesters are dishonest, then every certified figure is true;
(vi) `certified_not_true`: without that condition certification does not imply truth: an
     all-dishonest quorum certifies a false loss. The software checks evidence; it does not
     establish what happened in the world.

Not proved: that the authentication adapter is correct, that `f < k` holds for any real set
of attesters, or anything about signature cryptography. -/
noncomputable section
open scoped BigOperators

namespace EvidenceGate
open Classical
open CanonicalState

/-- At least `k` authorized signers for every enterprise. -/
def QuorumOK {A J : Type*} (auth : A → Prop) (k : ℕ) (sig : J → Finset A) : Prop :=
  ∀ j, k ≤ ((sig j).filter auth).card

/-- External evidence supplied for each date. -/
structure Gate (A J : Type*) where
  auth : A → Prop
  k : ℕ
  lossSig : ℕ → J → Finset A
  outSig : ℕ → J → Finset A
  settled : ℕ → Prop

def Cert {A J : Type*} (G : Gate A J) (t : ℕ) : Prop :=
  QuorumOK G.auth G.k (G.lossSig t) ∧ QuorumOK G.auth G.k (G.outSig t) ∧ G.settled t

variable {H J S A : Type*} [Fintype H] [Fintype J] [Fintype S] [Nonempty H] {N : J → ℝ}

/-- Execute the date only with certified evidence; otherwise hold. -/
def gatedRun (hN : ∀ j, 0 < N j) (G : Gate A J) (x : ℕ → Inputs H J S) (s0 : State H J N) :
    ℕ → State H J N
  | 0 => s0
  | t + 1 => if Cert G t then step hN (x t) (gatedRun hN G x s0 t) else gatedRun hN G x s0 t

/-- (i) Provenance. -/
theorem gated_executed_certified (hN : ∀ j, 0 < N j) (G : Gate A J) (x : ℕ → Inputs H J S)
    (s0 : State H J N) (t : ℕ) (h : gatedRun hN G x s0 (t + 1) ≠ gatedRun hN G x s0 t) :
    Cert G t := by
  by_contra hc
  apply h
  show (if Cert G t then step hN (x t) (gatedRun hN G x s0 t) else gatedRun hN G x s0 t) = _
  simp [hc]

theorem gated_step (hN : ∀ j, 0 < N j) (G : Gate A J) (x : ℕ → Inputs H J S)
    (s0 : State H J N) (t : ℕ) (hc : Cert G t) :
    gatedRun hN G x s0 (t + 1) = step hN (x t) (gatedRun hN G x s0 t) := by
  show (if Cert G t then step hN (x t) (gatedRun hN G x s0 t) else gatedRun hN G x s0 t) = _
  simp [hc]

/-- (ii) A certified date is a stage-409 equilibrium date with exact loss accounting. -/
theorem gated_interface (hN : ∀ j, 0 < N j) (G : Gate A J) (x : ℕ → Inputs H J S)
    (s0 : State H J N) (t : ℕ) (hc : Cert G t) :
    let s := gatedRun hN G x s0 t
    OwnershipPositive.IsEquilibrium (x t).data s.resources s.ownership N
        (market hN (x t) s).1 (market hN (x t) s).2.1 (market hN (x t) s).2.2 ∧
      (gatedRun hN G x s0 (t + 1)).ownership = (market hN (x t) s).2.2 ∧
      (∀ j, CycleWaterfall.reserveUse (x t).loss s.reserve j
        + FundedProtection.payout (CycleWaterfall.pool (x t).loss s.reserve s.pool s.pool_nonneg) j
        + CycleResolution.limitedLoss (x t).loss s.reserve (x t).output N s.pool s.pool_nonneg j
        + CycleResolution.writeOff (x t).loss s.reserve (x t).output N s.pool s.pool_nonneg j
          = (x t).loss j) := by
  intro s
  refine ⟨step_equilibrium hN (x t) s, ?_, step_accounting (x t) s⟩
  rw [gated_step hN G x s0 t hc]
  rfl

theorem gated_shares (hN : ∀ j, 0 < N j) (G : Gate A J) (x : ℕ → Inputs H J S)
    (s0 : State H J N) (t : ℕ) (j : J) :
    ∑ i, CycleGovernance.share (N j) (fun i => (gatedRun hN G x s0 t).ownership i j) i = 1 :=
  (shares_distribution hN _ j).2

theorem gated_resources_pos (hN : ∀ j, 0 < N j) (G : Gate A J) (x : ℕ → Inputs H J S)
    (s0 : State H J N) (t : ℕ) (i : H) : 0 < (gatedRun hN G x s0 t).resources i :=
  (gatedRun hN G x s0 t).admissible.e_pos i

/-! ### Persistent record and audit replay -/

/-- The record of executed transitions: date and the inputs used. -/
def log (G : Gate A J) (x : ℕ → Inputs H J S) : ℕ → List (ℕ × Inputs H J S)
  | 0 => []
  | t + 1 => if Cert G t then log G x t ++ [(t, x t)] else log G x t

omit [Fintype H] [Fintype S] [Nonempty H] in
/-- (iii) The record is append-only. -/
theorem log_prefix (G : Gate A J) (x : ℕ → Inputs H J S) (t : ℕ) :
    ∀ k, log G x t <+: log G x (t + k)
  | 0 => List.prefix_refl _
  | k + 1 => by
    have ih := log_prefix G x t k
    show log G x t <+: (if Cert G (t + k) then log G x (t + k) ++ [(t + k, x (t + k))]
      else log G x (t + k))
    split_ifs
    · exact ih.trans (List.prefix_append _ _)
    · exact ih

/-- Auditor's replay of a record from the initial state. -/
def replay (hN : ∀ j, 0 < N j) (s0 : State H J N) (r : List (ℕ × Inputs H J S)) :
    State H J N :=
  r.foldl (fun s e => step hN e.2 s) s0

/-- (iv) Replaying the record reproduces the current state. -/
theorem replay_log (hN : ∀ j, 0 < N j) (G : Gate A J) (x : ℕ → Inputs H J S)
    (s0 : State H J N) : ∀ t, replay hN s0 (log G x t) = gatedRun hN G x s0 t
  | 0 => rfl
  | t + 1 => by
    have ih := replay_log hN G x s0 t
    show replay hN s0 (if Cert G t then log G x t ++ [(t, x t)] else log G x t) =
      (if Cert G t then step hN (x t) (gatedRun hN G x s0 t) else gatedRun hN G x s0 t)
    split_ifs
    · rw [← ih]
      simp [replay, List.foldl_append]
    · exact ih

/-! ### What evidence can and cannot establish -/

/-- An attester is honest if it signs only true figures. -/
def Honest {J : Type*} (sig : J → Finset A) (reported truth : J → ℝ) (a : A) : Prop :=
  ∀ j, a ∈ sig j → reported j = truth j

/-- (v) With fewer than `k` dishonest authorized attesters, a certified figure is true. -/
theorem quorum_truth [Fintype A] {J : Type*} (auth : A → Prop) (k f : ℕ) (sig : J → Finset A)
    (reported truth : J → ℝ)
    (hf : (Finset.univ.filter fun a => auth a ∧ ¬ Honest sig reported truth a).card ≤ f)
    (hfk : f < k) (hq : QuorumOK auth k sig) (j : J) : reported j = truth j := by
  by_contra hne
  have hsub : (sig j).filter auth ⊆
      Finset.univ.filter fun a => auth a ∧ ¬ Honest sig reported truth a := by
    intro a ha
    rw [Finset.mem_filter] at ha
    rw [Finset.mem_filter]
    exact ⟨Finset.mem_univ a, ha.2, fun hh => hne (hh j ha.1)⟩
  have := Finset.card_le_card hsub
  have := hq j
  omega

/-- (vi) Certification does not imply truth when the quorum is dishonest. -/
theorem certified_not_true :
    ∃ (sig : Unit → Finset Unit) (reported truth : Unit → ℝ),
      QuorumOK (fun _ => True) 1 sig ∧ reported () ≠ truth () := by
  refine ⟨fun _ => {()}, fun _ => 1, fun _ => 0, fun _ => ?_, by norm_num⟩
  simp

/-- Shared concrete gate for Stages 428--449: two authorized attesters,
quorum `2`, both sign every loss and output figure, settlement present. -/
def stage428Gate : Gate (Fin 2) Unit where
  auth := fun _ : Fin 2 => True
  k := 2
  lossSig := fun (_ : ℕ) (_ : Unit) => {(0 : Fin 2), 1}
  outSig := fun (_ : ℕ) (_ : Unit) => {(0 : Fin 2), 1}
  settled := fun _ : ℕ => True

/-- Connect witness (Stage 428): `quorum_truth` with two attesters, quorum
`k = 2`, no dishonest attesters (`f = 0`), reported and true figures
`![7, 11]` on two enterprises: the certified figure for enterprise `1`
equals the truth, `11`. -/
theorem witness_quorum_truth :
    (![(7 : ℝ), 11] : Fin 2 → ℝ) 1 = (![(7 : ℝ), 11] : Fin 2 → ℝ) 1 := by
  exact quorum_truth (fun _ : Fin 2 => True) 2 0
    (fun _ : Fin 2 => {(0 : Fin 2), 1}) (![(7 : ℝ), 11] : Fin 2 → ℝ)
    (![(7 : ℝ), 11] : Fin 2 → ℝ) (by simp [Honest]) (by norm_num)
    (fun _ : Fin 2 => by simp [QuorumOK]) 1

/-- Connect NEGATIVE (Stage 428): dropping the named hypothesis `hfk`
(`f < k`, fewer dishonest attesters than the quorum) in the same
two-attester model: with both attesters dishonest (`f = k = 2`) the quorum
is met while the reported figure `11` differs from the truth `7`. -/
theorem quorum_truth_NEGATIVE :
    QuorumOK (fun _ : Fin 2 => True) 2 (fun _ : Fin 2 => {(0 : Fin 2), 1}) ∧
      (![(7 : ℝ), 11] : Fin 2 → ℝ) 1 ≠ (![(7 : ℝ), 7] : Fin 2 → ℝ) 1 := by
  exact ⟨fun _ : Fin 2 => by simp [QuorumOK], by norm_num⟩

end EvidenceGate

#print axioms EvidenceGate.gated_executed_certified
#print axioms EvidenceGate.gated_step
#print axioms EvidenceGate.gated_interface
#print axioms EvidenceGate.gated_shares
#print axioms EvidenceGate.gated_resources_pos
#print axioms EvidenceGate.log_prefix
#print axioms EvidenceGate.replay_log
#print axioms EvidenceGate.quorum_truth
#print axioms EvidenceGate.certified_not_true
#print axioms EvidenceGate.witness_quorum_truth
#print axioms EvidenceGate.quorum_truth_NEGATIVE
