/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import AdversarialComputeEvidence
import CorrelatedAttesters
import EvidenceGate
import EvidenceAdmission
import QuorumConsistency
import StakeSlash
import PivotalAttester
import ChallengeRound
import CoalitionChallenge
import ReputationAttestation
import AdversarialEvidenceGE
import RecognisedReceipts
import EscFinancedProject

/-!
# Compute common-mode attestation equilibrium (Stage 1221)

Stages 1218–1220 priced evidence quality, appeals and audit. This stage prices the
attesters themselves. Independent attesters drive joint error to zero; a shared
common-mode failure mass floors it at that mass, and no quorum size removes the floor.
Quorum admission certifies reports, never the world: truthful and collusive reporting
are both equilibria of the stake-slash game, selection between them is supplied, and
challenge rounds restore truth dominance only at the delay cost Stage 1219 prices.
Bribing a quorum costs at least the quorum's aggregate reward plus slash, so
recognition is secure only up to that value at stake; below that coverage a profitable
bribe exists, and without a challenger whose reward covers dispute cost collusion
persists at any stake. Reputation substitutes for stake only for patient attesters,
with the patience threshold exact. The residual floor is not abstract: a false job
recognised at the floor settles into receipts identically to a real one (Stage B1), so
the financeability buffer must carry a recognition-risk term bounded below through the
floor — Stage 1225's haircut input.

Wave discipline: recognised is not settled and settled is not truth; every gate is
costed with its incidence (reward and slash are paid by someone, stake is locked up,
challenge delay is priced in Stage 1219, and the bribery bound names exactly who can
buy recognition and at what price). The attester set, quorum, correlation structure,
reward, slash, gain and challenge rule are supplied; who sets them is governance
(Wave 9), not this stage.

**Supplied:** attester set and authorised subset, quorum `k`, common-mode mass `c`,
idiosyncratic error rate `e`, reward, slash, private gain, challenge rule, honest and
dishonest counts where stated. **Derived:** the joint-error floor and its limit, the
quorum truth conditions and combinatorial boundary, equilibrium multiplicity, the
bribery bound and its converse, the reputation threshold, and the buffer consequence.

* `attestation_floor`: joint error `c + (1 - c) e^n` is at least `c` at every attester
  count and converges to `c` (Stage 1143 `common_mode_floor`); at `c = 0` it recovers
  vanishing independent error (`independent_meters`, `all_wrong_vanishes`,
  `independent_all_wrong`); in any finite state form the common-shock mass lower-bounds
  the wrong-recognition mass (`common_error_floor`).
* `quorum_truth_conditions`: with fewer dishonest authorised attesters than the quorum,
  a certified figure is the true figure (`EvidenceGate.quorum_truth`) and an admitted
  event happened (`EvidenceAdmission.honest_quorum_true`); contradictory quorums are
  impossible only above half (`QuorumConsistency.no_contradiction`) and exist whenever
  `2k ≤ card` (`contradiction_possible`). Quorum size is a safety parameter with a hard
  combinatorial boundary.
* `attester_equilibrium`: truthful reporting is an equilibrium under the stake
  condition and collusive reporting is also an equilibrium (`StakeSlash`
  `truthful_equilibrium`, `collusive_equilibrium`) — multiplicity stated, selection
  supplied. A pivotal attester's payoff difference is exactly the private gain
  (`PivotalAttester.pivotal_diff`), and negative gain breaks truth at unanimity
  (`truth_fails`). A challenge round makes truth strictly dominant
  (`ChallengeRound.truth_dominant`) and coalition-proof (`CoalitionChallenge`
  `coalition_proof`), at the Stage 1219 delay cost.
* `bribery_bound`: any bribe making every member of a dishonest quorum weakly prefer
  lying costs at least `k * (reward + slash)` in aggregate, and any budget strictly
  above that bound funds an explicit profitable bribe (Stage 855 `bribe_proof_iff` at
  liar count `k`); unchallenged collusion persists when the challenger reward does not
  cover bond plus cost, at any stake (`unchallenged_collusion_persists`), and the
  challenge pays exactly when it does (`ChallengeRound.challenge_pays`). Recognition is
  secure only up to `k * (reward + slash)` of extractable value.
* `reputation_leg`: the discounted reputation stream is worth `δg / (1 - δ)`
  (`ReputationAttestation.honest_value`), deters exactly when it covers the one-shot
  gain (`reputation_deters`), grows with patience (`patience_helps`), and is worth
  nothing to the myopic (`myopic_fails`).
* `floor_priced_into_receipts`: at positive common-mode mass the floor is positive at
  every count, a quorum-recognised false job settles `price` into receipts (Stage B1
  `false_job_funds`), and a net path losing at least the floor-scaled price each date
  needs a buffer of at least horizon times that amount (Stage B2
  `bufferNeeded_ge_of_losses`). The floor prices into financeability.
* `more_attesters_not_more_safety` (NEGATIVE): at any `c > 0` joint error stays at or
  above `c` at every count, converges to `c`, and does not converge to zero. Headcount
  is not decentralisation when failure is shared.
* `quorum_not_truth` (NEGATIVE): an on-time authorised quorum recognises and pays a
  false job exactly as a real one (`false_recognised`, Stage 1143
  `authorised_threshold_admits_and_pays`, Stage B1 `false_job_funds`), and certification without an
  honest quorum does not imply truth (`EvidenceGate.certified_not_true`). The gate
  certifies reports, never the world.

**Built on.** Stage 1143 `AdversarialComputeEvidence` (`independent_meters`,
`common_mode_floor`, `authorised_threshold_admits_and_pays`), `CorrelatedAttesters`
(`independent_all_wrong`, `all_wrong_vanishes`, `common_error_floor`), `EvidenceGate`
(`QuorumOK`, `quorum_truth`, `certified_not_true`), `EvidenceAdmission` (`Admits`,
`honest_quorum_true`, `false_recognised`), `QuorumConsistency` (`no_contradiction`,
`contradiction_possible`), `StakeSlash` (`acc`, `pay`, `truthful_equilibrium`,
`collusive_equilibrium`), `PivotalAttester` (`pivotal_diff`, `truth_fails`),
`ChallengeRound` (`truth_dominant`, `challenge_pays`), `CoalitionChallenge`
(`coalition_proof`), `ReputationAttestation` (`honest_value`, `reputation_deters`,
`patience_helps`, `myopic_fails`), Stage 855 `AdversarialEvidenceGE`
(`bribe_proof_iff`, `unchallenged_collusion_persists`), Stage B1 `RecognisedReceipts`
(`false_job_funds`), Stage B2 `EscFinancedProject` (`bufferNeeded_ge_of_losses`).
Stage 1216 is not cited; nothing here needs multi-project joint clearing.

**Status: PARTIAL.** The floor, boundary, multiplicity, bribery bound, reputation
threshold and buffer consequence are proved for the stated regime, but the correlation
structure and payoffs are supplied: endogenous attester entry, correlation formation,
and selection between the truthful and collusive equilibria are named open, and who
sets quorum, reward and slash is Wave 9 governance. The Stage 855 equilibrium-price
form of the bribery bound is stated here at an abstract briber budget, which is the
form Stage 1225's haircut consumes.

**Not claimed.** That any real attester set has the stated correlation, that metering
is truthful, or any number about a real economy.
-/

namespace ComputeCommonModeAttestationEquilibrium

open Filter Topology
open scoped Classical

/-- An attestation regime: authorised attesters, quorum, shared common-mode failure
mass, idiosyncratic error rate, and the reward, slash and private gain of the
stake-slash reporting game. Correlation and payoffs are supplied. -/
structure AttestationRegime (A : Type*) [Fintype A] where
  auth : Finset A
  k : ℕ
  commonMode : ℝ
  indepErr : ℝ
  reward : ℝ
  slash : ℝ
  gain : ℝ

/-- Joint error with `n` attesters: the shared failure mass plus the idiosyncratic
part that independence can still shrink. -/
def jointError {A : Type*} [Fintype A] (r : AttestationRegime A) (n : ℕ) : ℝ :=
  r.commonMode + (1 - r.commonMode) * r.indepErr ^ n

/-- **The attestation floor.** Joint error is bounded below by the common-mode mass at
every attester count and converges to it; independence recovers vanishing error; the
common-shock mass lower-bounds wrong-recognition mass in finite state form. -/
theorem attestation_floor {A Ω : Type*} [Fintype A] [DecidableEq Ω]
    (r : AttestationRegime A) (hc1 : r.commonMode ≤ 1)
    (he0 : 0 ≤ r.indepErr) (he1 : r.indepErr < 1)
    (μ : Ω → ℝ) (hμ : ∀ ω, 0 ≤ μ ω) {shock wrong : Finset Ω} (hsub : shock ⊆ wrong) :
    (∀ n : ℕ, r.commonMode ≤ jointError r n) ∧
      Tendsto (fun n : ℕ => jointError r n) atTop (𝓝 r.commonMode) ∧
      (r.commonMode = 0 → Tendsto (fun n : ℕ => jointError r n) atTop (𝓝 0)) ∧
      (∀ n : ℕ, ∏ _i ∈ Finset.range n, r.indepErr = r.indepErr ^ n) ∧
      ∑ ω ∈ shock, μ ω ≤ ∑ ω ∈ wrong, μ ω := by
  obtain ⟨hfloor, hlim⟩ := AdversarialComputeEvidence.common_mode_floor
    (c := r.commonMode) (e := r.indepErr) hc1 he0 he1
  refine ⟨fun n => hfloor n, ?_, fun hc0 => ?_,
    fun n => CorrelatedAttesters.independent_all_wrong r.indepErr n,
    CorrelatedAttesters.common_error_floor μ hμ hsub⟩
  · simpa [jointError] using hlim
  · have h := AdversarialComputeEvidence.independent_meters (e := r.indepErr) he0 he1
    simpa [jointError, hc0] using h

/-- **Quorum truth conditions and the combinatorial boundary.** Fewer dishonest
authorised attesters than the quorum makes certification true and admission sound;
contradictory quorums are impossible only above half and exist at `2k ≤ card`. -/
theorem quorum_truth_conditions {A J K : Type*} [Fintype A]
    (authP : A → Prop) (k fdish feq : ℕ) (sig : J → Finset A)
    (reported truth : J → ℝ)
    (hf : (Finset.univ.filter fun a => authP a ∧
      ¬ EvidenceGate.Honest sig reported truth a).card ≤ fdish)
    (hfk : fdish < k) (hq : EvidenceGate.QuorumOK authP k sig) (j : J)
    (auth : Finset A) (w t : ℕ) (prof : A → Bool)
    (e : EscPrimitives.Event K) {happened : Prop} [Decidable happened]
    (honest : A → Prop) [DecidablePred honest]
    (htruth : ∀ a ∈ auth, honest a → prof a = decide happened)
    (hfew : (auth.filter fun a => ¬ honest a).card < k)
    (hadm : EvidenceAdmission.Admits auth k w prof t e)
    (y no : A → Bool)
    (heq : (QuorumConsistency.Y y ∩ QuorumConsistency.N no).card ≤ feq)
    (hkcons : Fintype.card A + feq < 2 * k)
    (hkcontra : 2 * k ≤ Fintype.card A) :
    reported j = truth j ∧ happened ∧
      ¬ (k ≤ (QuorumConsistency.Y y).card ∧ k ≤ (QuorumConsistency.N no).card) ∧
      ∃ y' no' : A → Bool, QuorumConsistency.Y y' ∩ QuorumConsistency.N no' = ∅ ∧
        k ≤ (QuorumConsistency.Y y').card ∧ k ≤ (QuorumConsistency.N no').card :=
  ⟨EvidenceGate.quorum_truth (A := A) (J := J) authP k fdish sig reported truth hf hfk hq j,
    EvidenceAdmission.honest_quorum_true (auth := auth) (k := k) (w := w) (t := t)
      (r := prof) (e := e) (happened := happened) honest htruth hfew hadm,
    QuorumConsistency.no_contradiction (A := A) (k := k) (f := feq) (y := y) (no := no)
      heq hkcons,
    QuorumConsistency.contradiction_possible (A := A) (k := k) hkcontra⟩

/-- **Attester equilibrium multiplicity.** Truthful and collusive reporting are both
equilibria; a pivotal attester's difference is exactly the private gain, negative gain
breaks truth at unanimity, and a challenge round restores strict truth dominance and
coalition-proofness at the delay cost. -/
theorem attester_equilibrium {A : Type*} [Fintype A] (r : AttestationRegime A)
    (hRS : -r.slash ≤ r.reward) (hRS' : -r.slash < r.reward)
    (hk2 : 2 ≤ r.k) (hkn : r.k + 1 ≤ Fintype.card A) (θ : Bool) (a : A)
    (hg : r.gain < 0) (prof : A → Bool)
    (hp : ∀ b, StakeSlash.acc r.k (Function.update prof a b) = b)
    (rdev : A → Bool) (hdev : rdev ≠ fun _ => θ) :
    (∀ (a' : A) b, StakeSlash.pay r.reward r.slash r.gain r.k
        (Function.update (fun _ : A => θ) a' b) a'
      ≤ StakeSlash.pay r.reward r.slash r.gain r.k (fun _ : A => θ) a') ∧
    (∀ (a' : A) b, StakeSlash.pay r.reward r.slash r.gain r.k
        (Function.update (fun _ : A => !θ) a' b) a'
      ≤ StakeSlash.pay r.reward r.slash r.gain r.k (fun _ : A => !θ) a') ∧
    StakeSlash.pay r.reward r.slash r.gain r.k (Function.update prof a true) a
      - StakeSlash.pay r.reward r.slash r.gain r.k (Function.update prof a false) a
      = r.gain ∧
    StakeSlash.pay r.reward r.slash r.gain (Fintype.card A) (fun _ : A => true) a
      < StakeSlash.pay r.reward r.slash r.gain (Fintype.card A)
        (Function.update (fun _ : A => true) a false) a ∧
    ChallengeRound.pay' r.reward r.slash r.gain
        (ChallengeRound.final r.k (Function.update prof a (!θ)) θ
          (decide (StakeSlash.acc r.k (Function.update prof a (!θ)) ≠ θ)))
        (Function.update prof a (!θ)) a
      < ChallengeRound.pay' r.reward r.slash r.gain
        (ChallengeRound.final r.k (Function.update prof a θ) θ
          (decide (StakeSlash.acc r.k (Function.update prof a θ) ≠ θ)))
        (Function.update prof a θ) a ∧
    ∃ a', rdev a' ≠ θ ∧
      ChallengeRound.pay' r.reward r.slash r.gain
          (CoalitionChallenge.fin r.k rdev θ) rdev a'
        < ChallengeRound.pay' r.reward r.slash r.gain
          (CoalitionChallenge.fin r.k (fun _ : A => θ) θ) (fun _ : A => θ) a' :=
  ⟨StakeSlash.truthful_equilibrium (A := A) (R := r.reward) (S := r.slash) (g := r.gain)
      (k := r.k) hRS hk2 hkn θ,
    StakeSlash.collusive_equilibrium (A := A) (R := r.reward) (S := r.slash) (g := r.gain)
      (k := r.k) hRS hk2 hkn θ,
    PivotalAttester.pivotal_diff (A := A) (R := r.reward) (S := r.slash) (g := r.gain)
      (k := r.k) (r := prof) (a := a) hp,
    PivotalAttester.truth_fails (A := A) (R := r.reward) (S := r.slash) (g := r.gain) hg a,
    ChallengeRound.truth_dominant (A := A) (R := r.reward) (S := r.slash) (g := r.gain)
      hRS' r.k θ prof a,
    CoalitionChallenge.coalition_proof (A := A) (R := r.reward) (S := r.slash) (g := r.gain)
      hRS' r.k θ rdev hdev⟩

/-- **The bribery bound.** Bribing a dishonest quorum of size `k` costs at least
`k * (reward + slash)`; any larger budget funds a profitable bribe; unchallenged
collusion persists when the challenger reward does not cover bond plus cost, and the
challenge pays exactly when it does. Recognition is secure only up to the bound. -/
theorem bribery_bound {A : Type*} [Fintype A] (r : AttestationRegime A)
    (hRS : -r.slash < r.reward) (θ : Bool) (prof : A → Bool)
    (hcard : (AdversarialEvidenceGE.liars prof θ).card = r.k) (_hk1 : 1 ≤ r.k)
    (hk2 : 2 ≤ r.k) (hkn : r.k + 1 ≤ Fintype.card A)
    (ρ D_b cst : ℝ) (m : ℕ) (hnoch : ρ * r.slash * m ≤ D_b + cst) :
    (∀ b : A → ℝ,
      (∀ a ∈ AdversarialEvidenceGE.liars prof θ,
        ChallengeRound.pay' r.reward r.slash r.gain
            (CoalitionChallenge.fin r.k (fun _ : A => θ) θ) (fun _ : A => θ) a
          ≤ ChallengeRound.pay' r.reward r.slash r.gain
            (CoalitionChallenge.fin r.k prof θ) prof a + b a) →
      (r.k : ℝ) * (r.reward + r.slash) ≤ ∑ a ∈ AdversarialEvidenceGE.liars prof θ, b a) ∧
    (∀ B : ℝ, (r.k : ℝ) * (r.reward + r.slash) < B →
      ∃ b : A → ℝ, (∀ a, 0 ≤ b a) ∧
        (∑ a ∈ AdversarialEvidenceGE.liars prof θ, b a < B) ∧
        ∀ a ∈ AdversarialEvidenceGE.liars prof θ,
          ChallengeRound.pay' r.reward r.slash r.gain
              (CoalitionChallenge.fin r.k (fun _ : A => θ) θ) (fun _ : A => θ) a
            < ChallengeRound.pay' r.reward r.slash r.gain
              (CoalitionChallenge.fin r.k prof θ) prof a + b a) ∧
    ρ * r.slash * m - D_b - cst ≤ 0 ∧
    (∀ (a : A) (b : Bool),
      StakeSlash.pay r.reward r.slash r.gain r.k (Function.update (fun _ : A => !θ) a b) a
        ≤ StakeSlash.pay r.reward r.slash r.gain r.k (fun _ : A => !θ) a) ∧
    (D_b + cst < ρ * r.slash * m → 0 < ρ * r.slash * m - D_b - cst) := by
  have h := AdversarialEvidenceGE.bribe_proof_iff (A := A) (R := r.reward) (S := r.slash)
    (g := r.gain) hRS r.k θ prof
  obtain ⟨hbound, hbribe⟩ := h
  have hne : (AdversarialEvidenceGE.liars prof θ).Nonempty :=
    Finset.card_pos.1 (by omega)
  obtain ⟨hnoch', hcoll⟩ := AdversarialEvidenceGE.unchallenged_collusion_persists
    (A := A) (R := r.reward) (S := r.slash) (g := r.gain) (ρ := ρ) (D_b := D_b) (c := cst)
    (k := r.k) (m := m) hRS.le hk2 hkn hnoch θ
  refine ⟨fun b hb => by rw [← hcard]; exact hbound b hb,
    fun B hB => hbribe B hne (by rw [hcard]; exact hB),
    hnoch', hcoll,
    fun hpay => ChallengeRound.challenge_pays (ρ := ρ) (S := r.slash) (D := D_b)
      (c := cst) (m := m) hpay⟩

/-- **Reputation substitutes for stake only for the patient.** The discounted stream is
worth `δg / (1 - δ)`, deters exactly when it covers the one-shot gain, grows with
patience, and is worth nothing to the myopic. -/
theorem reputation_leg {b δ δ' g : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ < 1) (hg : 0 ≤ g)
    (hδδ' : δ ≤ δ') (hδ'1 : δ' < 1) (hb : 0 < b) :
    HasSum (fun t : ℕ => δ ^ (t + 1) * g) (δ * g / (1 - δ)) ∧
      (b - δ * g / (1 - δ) ≤ 0 ↔ b ≤ δ * g / (1 - δ)) ∧
      δ * g / (1 - δ) ≤ δ' * g / (1 - δ') ∧
      ¬ b ≤ 0 * g / (1 - 0) :=
  ⟨ReputationAttestation.honest_value (δ := δ) (g := g) hδ0 hδ1,
    ReputationAttestation.reputation_deters (b := b) (δ := δ) (g := g),
    ReputationAttestation.patience_helps (δ := δ) (δ' := δ') (g := g) hg hδδ' hδ'1,
    ReputationAttestation.myopic_fails (b := b) (g := g) hb⟩

/-- **The floor prices into receipts and the buffer.** At positive common-mode mass the
floor is positive at every count, a quorum-recognised false job settles `price` into
receipts, and a net path losing at least the floor-scaled price each date needs a
buffer of at least horizon times that amount. -/
theorem floor_priced_into_receipts {P A : Type*} [Fintype A] (r : AttestationRegime A)
    (hcpos : 0 < r.commonMode) (hc1 : r.commonMode ≤ 1)
    (he0 : 0 ≤ r.indepErr) (he1 : r.indepErr < 1)
    (b : RecognisedReceipts.DatedBook P)
    (e : EscPrimitives.Event ComputeEventStateContracts.JobKind)
    (hdone : e.kind = .done) (w t : ℕ) (prof : A → Bool)
    (hk : r.k ≤ EvidenceAdmission.authYes r.auth prof)
    (h1 : e.time ≤ t) (h2 : t ≤ e.time + w)
    (hhist0 : b.hist 0 = [e]) (hhist1 : b.hist 1 = [e])
    (hpaid0 : (b.state 0).paid = ∅) (hpaid1 : (b.state 1).paid = {e.id})
    (hout : RecognisedReceipts.settledOutage b 1 = RecognisedReceipts.settledOutage b 0)
    (n : ℕ) (xs : List ℝ) (hlen : xs.length = n)
    (hloss : ∀ x ∈ xs, x ≤ -(r.commonMode * (b.price : ℝ))) :
    EvidenceAdmission.Admits r.auth r.k w prof t e ∧
      RecognisedReceipts.receipts b 0 = (b.price : ℝ) ∧
      (∀ m : ℕ, 0 < jointError r m) ∧
      (n : ℝ) * (r.commonMode * (b.price : ℝ))
        ≤ FormationLedgerCore.bufferNeeded xs := by
  obtain ⟨hadm, hrec⟩ := RecognisedReceipts.false_job_funds (P := P) (A := A)
    (auth := r.auth) (k := r.k) (w := w) (t := t) (r := prof)
    b e hdone hk h1 h2 hhist0 hhist1 hpaid0 hpaid1 hout
  obtain ⟨hfloor, -⟩ := AdversarialComputeEvidence.common_mode_floor
    (c := r.commonMode) (e := r.indepErr) hc1 he0 he1
  exact ⟨hadm, hrec, fun m => lt_of_lt_of_le hcpos (hfloor m),
    EscFinancedProject.bufferNeeded_ge_of_losses
      (s := r.commonMode * (b.price : ℝ))
      (mul_nonneg hcpos.le (Nat.cast_nonneg b.price)) n xs hlen hloss⟩

/-- **NEGATIVE: more attesters is not more safety.** At any positive common-mode mass,
joint error stays at or above the floor at every count, converges to the floor, and
does not converge to zero. Headcount is not decentralisation when failure is shared. -/
theorem more_attesters_not_more_safety {A : Type*} [Fintype A] (r : AttestationRegime A)
    (hcpos : 0 < r.commonMode) (hc1 : r.commonMode ≤ 1)
    (he0 : 0 ≤ r.indepErr) (he1 : r.indepErr < 1) :
    (∀ n : ℕ, r.commonMode ≤ jointError r n) ∧
      Tendsto (fun n : ℕ => jointError r n) atTop (𝓝 r.commonMode) ∧
      ¬ Tendsto (fun n : ℕ => jointError r n) atTop (𝓝 0) ∧
      ∀ n : ℕ, jointError r n - r.commonMode
        = (1 - r.commonMode) * r.indepErr ^ n := by
  obtain ⟨hfloor, hlim⟩ := AdversarialComputeEvidence.common_mode_floor
    (c := r.commonMode) (e := r.indepErr) hc1 he0 he1
  have hlim' : Tendsto (fun n : ℕ => jointError r n) atTop (𝓝 r.commonMode) := by
    simpa [jointError] using hlim
  refine ⟨fun n => hfloor n, hlim', fun h0 => ?_, fun n => by unfold jointError; ring⟩
  have heq : r.commonMode = 0 := tendsto_nhds_unique hlim' h0
  linarith

/-- **NEGATIVE: quorum is not truth.** An on-time authorised quorum recognises a false
job, the triggered book owes its price, settlement pays it into receipts exactly as a
real job, and certification without an honest quorum does not imply truth. -/
theorem quorum_not_truth {P A : Type*} [Fintype A] (r : AttestationRegime A)
    (b : RecognisedReceipts.DatedBook P)
    (e : EscPrimitives.Event ComputeEventStateContracts.JobKind)
    (hdone : e.kind = .done) (w t : ℕ) (prof : A → Bool)
    (hk : r.k ≤ EvidenceAdmission.authYes r.auth prof)
    (h1 : e.time ≤ t) (h2 : t ≤ e.time + w)
    (hhist0 : b.hist 0 = [e]) (hhist1 : b.hist 1 = [e])
    (hpaid0 : (b.state 0).paid = ∅) (hpaid1 : (b.state 1).paid = {e.id})
    (hout : RecognisedReceipts.settledOutage b 1 = RecognisedReceipts.settledOutage b 0) :
    EvidenceAdmission.Admits r.auth r.k w prof t e ∧
      RightsObligations.total (EscPrimitives.triggered
        (ComputeEventStateContracts.useContract b.buyer b.op b.price) [e] {e.id})
        = b.price ∧
      RecognisedReceipts.receipts b 0 = (b.price : ℝ) ∧
      ∃ (sig : Unit → Finset Unit) (reported truth : Unit → ℝ),
        EvidenceGate.QuorumOK (fun _ => True) 1 sig ∧ reported () ≠ truth () := by
  have hadm := EvidenceAdmission.false_recognised (auth := r.auth) (k := r.k) (w := w)
    (t := t) (r := prof) (e := e) hk h1 h2
  obtain ⟨-, htotal⟩ := AdversarialComputeEvidence.authorised_threshold_admits_and_pays (P := P) (A := A)
    (auth := r.auth) (k := r.k) (w := w) (t := t) (r := prof)
    b.buyer b.op b.price e hdone hk h1 h2
  obtain ⟨-, hrec⟩ := RecognisedReceipts.false_job_funds (P := P) (A := A)
    (auth := r.auth) (k := r.k) (w := w) (t := t) (r := prof)
    b e hdone hk h1 h2 hhist0 hhist1 hpaid0 hpaid1 hout
  exact ⟨hadm, htotal, hrec, EvidenceGate.certified_not_true⟩

#print axioms ComputeCommonModeAttestationEquilibrium.AttestationRegime
#print axioms ComputeCommonModeAttestationEquilibrium.jointError
#print axioms ComputeCommonModeAttestationEquilibrium.attestation_floor
#print axioms ComputeCommonModeAttestationEquilibrium.quorum_truth_conditions
#print axioms ComputeCommonModeAttestationEquilibrium.attester_equilibrium
#print axioms ComputeCommonModeAttestationEquilibrium.bribery_bound
#print axioms ComputeCommonModeAttestationEquilibrium.reputation_leg
#print axioms ComputeCommonModeAttestationEquilibrium.floor_priced_into_receipts
#print axioms ComputeCommonModeAttestationEquilibrium.more_attesters_not_more_safety
#print axioms ComputeCommonModeAttestationEquilibrium.quorum_not_truth

end ComputeCommonModeAttestationEquilibrium
