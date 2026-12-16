/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import AdversarialComputeEvidence
import EndogenousComputeEvidenceQuality
import DynamicComputeRecognitionAppeals
import ComputeAuditBudgetEquilibrium
import ComputeCommonModeAttestationEquilibrium
import EvidenceMechanism
import ClaimsIncentive
import EvidenceGate

/-!
# Adversarial evidence and truth (Stage 1343)

ESC finance pays on recognised events, so the economy pays on evidence, not on
truth. The base prices each channel separately: Stage 1143 (false job gains
`price - a * F`; short budget leaves someone under-audited; independent meters
vanish, common failure floors error at its mass; appeals clear errors
geometrically; `k` colluding attesters get an undone job paid), Stage 1218
(evidence quality `σq` chosen, false-accept `al a σq = a (1 - σq)`,
false-reject `be b σq = b σq`, optimal quality, exact quality–penalty exchange
rate), Stage 1219 (appeal delay priced into the buffer, finality bounds
correction), Stage 1220 (deterrence budget exact, audit not self-financing),
Stage 1221 (joint error floored at common-mode mass, bribery bound, reputation
against stake). What no landed stage states is the boundary at one tuple: the
same evidence choice, appeal process, audit market and attestation regime read
together, every error term present at once, none claimed away.

`TruthPackage` joins those four landed records at one quality, benefit,
penalty, allocation and counts. Headline `truth_boundary_one_package` derives
there: false-claim gain nonpositive, an optimal quality exists, residual appeal
error vanishes in rounds, deterrence spend is exact, least-cost and inside
budget, leakage at required rates is zero, joint error floors at the
common-mode mass and does not vanish, and total error mass (joint error plus
false-accept rate plus residual error) stays at or above that mass and strictly
positive. Deterrence is bought; truth is not. The audit-bound proof assigned
to this target is `audit_bound_iff` with `audit_bound_exact_at_package`:
single-job deterrence holds exactly at audit rate at least `price / F`, the
required rate is the least deterring rate, and the budget threshold is exact.

**Results.** `TruthPackage`; readings `falseAcceptRate`, `falseRejectRate`,
`leakageAt`, `errorMassAt`, `auditBound`; quality legs `quality_leg`,
`optimal_quality_leg`, `quality_penalty_exchange` (1218); appeal legs
`appeal_leg`, `optimal_appeal_leg` (1219); audit legs `audit_budget_leg`,
`audit_allocation_leg`, `leakageAt_required` (1220); attestation legs
`attestation_leg`, `bribery_leg`, `reputation_substitute` (1221); audit bound
`audit_bound_iff`, `below_audit_bound_leaks`, `audit_bound_monotone`,
`audit_bound_exact_at_package`; `errorMass_floor_and_limits` (floor,
antitonicity in attesters and rounds, both channel limits); headline
`truth_boundary_one_package`; witness `witnessPackage` with
`witness_values_and_hypotheses` (quality `3 / 4`, false-accept `1 / 8`, joint
error `17 / 80`, residual `1 / 40`, error mass `29 / 80`, spend `1 / 2` inside
budget `1`, leakage zero, every headline hypothesis satisfied).

**NEGATIVE.** `quality_not_truth_at_package` (false-accept rate positive below
the corner; certification without an honest quorum is not truth),
`perfect_evidence_not_free_at_package` (zero false accepts and zero false
rejects cannot hold together; corner value strictly lower),
`more_attesters_not_truth` (error mass converges to a positive limit, not
zero), `short_budget_cheats_at_package` (some job cheats profitably at
unbounded scale while the budget is spent),
`audit_not_self_financing_at_package` (spend positive, nothing collected),
`recognition_not_truth_at_package` (colluding quorum gets an undone job paid),
`appeals_delay_and_uncorrecting_rounds` (delay raises the buffer past fixed
subscriptions; uncorrecting rounds leave residual error unchanged).

**Built on.** Stage 1143 (`AdversarialComputeEvidence.false_job_unprofitable`,
`underaudit_profits`, `common_mode_floor`, `authorised_threshold_admits_and_pays`,
`independent_meters`), Stage 1218 (`EndogenousComputeEvidenceQuality`
`quality_moves_receipts`, `optimal_quality_exists`, `quality_deterrence_joint`,
`quality_not_truth`, `perfect_evidence_not_free`), Stage 1219
(`DynamicComputeRecognitionAppeals.appeal_error_decay`, `optimal_appeal_length`,
`appeals_delay_funding`), Stage 1220 (`ComputeAuditBudgetEquilibrium`
`deterrence_budget_exact`, `audit_allocation_equilibrium`,
`short_budget_someone_cheats`, `audit_not_self_financing`, `regressions`),
Stage 1221 (`ComputeCommonModeAttestationEquilibrium.attestation_floor`,
`bribery_bound`, `reputation_leg`, `more_attesters_not_more_safety`), Stage 821
(`EvidenceMechanism.al`, `be`, `s0`), Stage 805 (`ClaimsIncentive.gain`), Stage
428 (`EvidenceGate.certified_not_true`).

**Status: PARTIAL.** Supplied: error technology (base rates, cost schedule,
common-mode mass, idiosyncratic rate, appeal survival factor and delay cost),
gains, penalty, unit cost, budget, quorum, rewards and slashes. Derived here:
the joint boundary at one package, audit-bound equivalence and monotonicity,
error-mass floor, antitonicity and limits, witness values. Named remainders:
binding to the canonical economic state of Stage 1317 awaits its integration,
so the boundary is stated over the landed subsystem records it will carry, not
the canonical state itself; metering truth (deriving error technology from
physical metering) remains open; endogenous attester entry, correlation
formation and strategic meter design are not derived; collectability of fines
and slashes is not addressed.

**Not claimed.** Recognition is truth at any quality, quorum size or appeal
length; more attesters of the same kind give safety; optimal evidence
eliminates error rather than pricing it; any number about a real meter, audit
market or attester set.
-/

namespace AdversarialEvidenceAndTruth

open Filter Topology

variable {ι : Type*} [Fintype ι]
variable {A : Type*} [Fintype A]

/-- One evidence tuple for the canonical economy: the Stage 1218 evidence choice, Stage 1219 appeal
process, Stage 1220 audit market over job classes `ι`, and Stage 1221 attestation regime over
attesters `A`, read at one quality (with a lower comparison quality), benefit, quality penalty,
audit allocation, attester count and appeal-round count. Every field is supplied; the stage
derives the boundary they jointly impose. -/
structure TruthPackage (ι : Type*) (A : Type*) [Fintype ι] [Fintype A] where
  evidence : EndogenousComputeEvidenceQuality.EvidenceChoice
  appeal : DynamicComputeRecognitionAppeals.AppealProcess
  market : ComputeAuditBudgetEquilibrium.AuditMarket ι
  regime : ComputeCommonModeAttestationEquilibrium.AttestationRegime A
  quality : ℝ
  lowerQuality : ℝ
  benefit : ℝ
  qualityPenalty : ℝ
  allocation : ι → ℝ
  attesters : ℕ
  appealRounds : ℕ

/-- False-accept rate at the package quality: Stage 821 `al a σq`. -/
def falseAcceptRate (p : TruthPackage ι A) : ℝ :=
  EvidenceMechanism.al p.evidence.a p.quality

/-- False-reject rate at the package quality: Stage 821 `be b σq`. -/
def falseRejectRate (p : TruthPackage ι A) : ℝ :=
  EvidenceMechanism.be p.evidence.b p.quality

/-- Undeterred gain of job `i` at allocation `a`: gain minus expected penalty, nonpositive exactly
when job `i` is deterred. -/
def leakageAt (p : TruthPackage ι A) (a : ι → ℝ) (i : ι) : ℝ :=
  p.market.gain i - a i * p.market.penalty

/-- Total error mass with `n` attesters and `r` appeal rounds: joint attestation error plus false-
accept rate plus residual appeal error. The three channels are summed, never netted: shrinking
one leaves the others standing. -/
def errorMassAt (p : TruthPackage ι A) (n : ℕ) (r : ℕ) : ℝ :=
  ComputeCommonModeAttestationEquilibrium.jointError p.regime n
    + (falseAcceptRate p
      + DynamicComputeRecognitionAppeals.residualError p.appeal r)

/-- Single-job audit bound: least audit rate deterring a false report gaining `price` against fine
`F`. -/
noncomputable def auditBound (price : ℝ) (F : ℝ) : ℝ := price / F

/-- **Quality moves the two error channels in opposite directions.** Raising quality from the lower
comparison quality to the chosen quality weakly lowers expected accepted claims and false-accept
exposure, while the false-reject rate weakly rises; accuracy is perfect only at zero error rates
(Stage 1218). -/
theorem quality_leg (p : TruthPackage ι A) (ha : 0 < p.evidence.a)
    (ha1 : p.evidence.a ≤ 1) (hb : 0 < p.evidence.b) (hb1 : p.evidence.b ≤ 1)
    (hm : 0 ≤ p.evidence.m) (hprice : 0 ≤ p.evidence.price)
    (h0 : 0 ≤ p.lowerQuality) (h1 : p.quality ≤ 1)
    (hq : p.lowerQuality ≤ p.quality) :
    EvidenceMechanism.Eacc p.evidence.b p.quality p.evidence.m
        ≤ EvidenceMechanism.Eacc p.evidence.b p.lowerQuality p.evidence.m ∧
    EvidenceMechanism.Eacc p.evidence.b p.lowerQuality p.evidence.m
        = p.evidence.m - p.evidence.b * p.lowerQuality * p.evidence.m ∧
    falseAcceptRate p ≤ EvidenceMechanism.al p.evidence.a p.lowerQuality ∧
    EvidenceMechanism.be p.evidence.b p.lowerQuality ≤ falseRejectRate p ∧
    p.evidence.price * falseAcceptRate p
        ≤ p.evidence.price * EvidenceMechanism.al p.evidence.a p.lowerQuality ∧
    EvidenceEconomy.accuracy (1 / 2) 0 0 = 1 := by
  obtain ⟨h1', h2', h3', h4', h5', -, -, h8'⟩ :=
    EndogenousComputeEvidenceQuality.quality_moves_receipts p.evidence
      (σq := p.lowerQuality) (σq' := p.quality) (p := 1 / 2)
      ha ha1 hb hb1 hm hprice h0 h1 hq (by norm_num) (by norm_num)
  exact ⟨h1', h2', h3', h4', h5', h8'⟩

/-- **An optimal quality exists, and Stage 821's is a corner.** Net evidence value attains its
maximum on `[0, 1]` under a continuous cost schedule; the Stage 821 optimum is full quality or
the incentive-compatibility floor, lies between floor and `1`, and deters false claims there
(Stage 1218). No interior optimum is claimed. -/
theorem optimal_quality_leg (p : TruthPackage ι A) (ha : 0 < p.evidence.a)
    (hB : 0 ≤ p.benefit) (hk : 0 < p.qualityPenalty)
    (hcost : Continuous p.evidence.cost) :
    (∃ σs ∈ Set.Icc (0 : ℝ) 1, ∀ σ ∈ Set.Icc (0 : ℝ) 1,
      EndogenousComputeEvidenceQuality.netEvidenceValue p.evidence σ
        ≤ EndogenousComputeEvidenceQuality.netEvidenceValue p.evidence σs) ∧
    (EvidenceMechanism.sstar p.benefit 1 1 p.evidence.a p.evidence.b
        (EvidenceMechanism.s0 p.evidence.a p.benefit p.qualityPenalty) = 1 ∨
      EvidenceMechanism.sstar p.benefit 1 1 p.evidence.a p.evidence.b
          (EvidenceMechanism.s0 p.evidence.a p.benefit p.qualityPenalty)
        = EvidenceMechanism.s0 p.evidence.a p.benefit p.qualityPenalty) ∧
    EvidenceMechanism.s0 p.evidence.a p.benefit p.qualityPenalty
      ≤ EvidenceMechanism.sstar p.benefit 1 1 p.evidence.a p.evidence.b
          (EvidenceMechanism.s0 p.evidence.a p.benefit p.qualityPenalty) ∧
    EvidenceMechanism.sstar p.benefit 1 1 p.evidence.a p.evidence.b
        (EvidenceMechanism.s0 p.evidence.a p.benefit p.qualityPenalty) ≤ 1 ∧
    ClaimsIncentive.gain
        (1 - EvidenceMechanism.al p.evidence.a
          (EvidenceMechanism.sstar p.benefit 1 1 p.evidence.a p.evidence.b
            (EvidenceMechanism.s0 p.evidence.a p.benefit p.qualityPenalty)))
        p.benefit p.qualityPenalty ≤ 0 := by
  obtain ⟨-, hmax, hcorner, hfloor, hle1, hgain, -, -⟩ :=
    EndogenousComputeEvidenceQuality.optimal_quality_exists p.evidence
      (π := p.benefit) (d := 1) (w := 1) (B := p.benefit) (k := p.qualityPenalty)
      ha hB hk hcost
  exact ⟨hmax, hcorner, hfloor, hle1, hgain⟩

/-- **Quality and penalty are substitutes at an exact exchange rate.** At the package quality, at or
above the floor `s0 a B k`, false-claim gain is nonpositive; at the lower quality deterrence
holds exactly when the least deterring penalty there is at most the package penalty; that least
penalty rises as quality falls; below the floor gain is strictly positive (1218). -/
theorem quality_penalty_exchange (p : TruthPackage ι A) (ha : 0 < p.evidence.a)
    (hB : 0 ≤ p.benefit) (hk : 0 < p.qualityPenalty) (h0' : 0 ≤ p.lowerQuality)
    (hq : p.lowerQuality < p.quality) (h1 : p.quality ≤ 1)
    (hfloor : EvidenceMechanism.s0 p.evidence.a p.benefit p.qualityPenalty
      ≤ p.quality)
    (hα : EvidenceMechanism.al p.evidence.a p.lowerQuality < 1) :
    ClaimsIncentive.gain (1 - falseAcceptRate p) p.benefit p.qualityPenalty ≤ 0 ∧
    (ClaimsIncentive.gain (1 - EvidenceMechanism.al p.evidence.a p.lowerQuality)
        p.benefit p.qualityPenalty ≤ 0 ↔
      EvidenceMechanism.al p.evidence.a p.lowerQuality * p.benefit
          / (1 - EvidenceMechanism.al p.evidence.a p.lowerQuality)
        ≤ p.qualityPenalty) ∧
    falseAcceptRate p * p.benefit / (1 - falseAcceptRate p)
      ≤ EvidenceMechanism.al p.evidence.a p.lowerQuality * p.benefit
          / (1 - EvidenceMechanism.al p.evidence.a p.lowerQuality) ∧
    (p.lowerQuality
        < EvidenceMechanism.s0 p.evidence.a p.benefit p.qualityPenalty →
      0 < ClaimsIncentive.gain
        (1 - EvidenceMechanism.al p.evidence.a p.lowerQuality)
        p.benefit p.qualityPenalty) := by
  obtain ⟨h1', h2', h3', h4', -⟩ :=
    EndogenousComputeEvidenceQuality.quality_deterrence_joint p.evidence
      (B := p.benefit) (k := p.qualityPenalty) (σq := p.quality)
      (σq' := p.lowerQuality) ha hB hk h0' hq h1 hfloor hα
  exact ⟨h1', h2', h3', h4'⟩

/-- **Appeal rounds decay error geometrically, and only geometrically.** Residual error after `r`
rounds is the `r`-fold iterate of one round's multiplication, antitone in `r`, vanishing as
rounds grow when the survival factor is below one, and exactly the initial error at every round
count when it equals one (Stage 1219). -/
theorem appeal_leg (p : TruthPackage ι A) (h1 : 0 ≤ p.appeal.e₁)
    (h0 : 0 ≤ p.appeal.e₂) (h2 : p.appeal.e₂ ≤ 1) :
    (∀ (r : ℕ), DynamicComputeRecognitionAppeals.residualError p.appeal r
        = (fun (x : ℝ) => x * p.appeal.e₂)^[r] p.appeal.e₁) ∧
    Antitone (DynamicComputeRecognitionAppeals.residualError p.appeal) ∧
    (p.appeal.e₂ < 1 →
      Tendsto (DynamicComputeRecognitionAppeals.residualError p.appeal)
        atTop (𝓝 0)) ∧
    (p.appeal.e₂ = 1 → ∀ (r : ℕ),
      DynamicComputeRecognitionAppeals.residualError p.appeal r = p.appeal.e₁) :=
  DynamicComputeRecognitionAppeals.appeal_error_decay p.appeal h1 h0 h2

/-- **A finite optimal appeal length exists when delay is priced.** With nonnegative error-loss
value, survival factor below one and delay cost growing without bound, total appeal cost attains
a minimum at some finite round count; at zero delay cost more rounds are weakly better, and at
zero error value with monotone delay cost zero rounds are optimal. Residual error at the optimum
is not claimed zero (Stage 1219). -/
theorem optimal_appeal_leg (p : TruthPackage ι A) (v : ℝ) (hv : 0 ≤ v)
    (h1 : 0 ≤ p.appeal.e₁) (h0 : 0 ≤ p.appeal.e₂) (h2 : p.appeal.e₂ < 1)
    (hdelay : Tendsto p.appeal.delayCost atTop atTop) :
    (∃ (r : ℕ), ∀ (s : ℕ),
      DynamicComputeRecognitionAppeals.totalAppealCost p.appeal v r
        ≤ DynamicComputeRecognitionAppeals.totalAppealCost p.appeal v s) ∧
    (p.appeal.delayCost = (fun _ : ℕ => (0 : ℝ)) → ∀ (r : ℕ) (s : ℕ), r ≤ s →
      DynamicComputeRecognitionAppeals.totalAppealCost p.appeal v s
        ≤ DynamicComputeRecognitionAppeals.totalAppealCost p.appeal v r) ∧
    (v = 0 → Monotone p.appeal.delayCost → ∀ (s : ℕ),
      DynamicComputeRecognitionAppeals.totalAppealCost p.appeal v 0
        ≤ DynamicComputeRecognitionAppeals.totalAppealCost p.appeal v s) :=
  DynamicComputeRecognitionAppeals.optimal_appeal_length p.appeal v hv h1 h0 h2
    hdelay

/-- **The deterrence budget is exact.** Deterring every job at the least per-job rates fits the
financed budget exactly when `unitCost * (∑ i, gain i) / penalty ≤ budget`; each job's least
deterring rate is `gain i / penalty`; that rate's cost falls as the penalty rises (1220). -/
theorem audit_budget_leg (p : TruthPackage ι A) (hF : 0 < p.market.penalty)
    (hg : ∀ (i : ι), 0 ≤ p.market.gain i) (hc : 0 ≤ p.market.unitCost) :
    (ComputeAuditBudgetEquilibrium.auditSpend p.market
        (ComputeAuditBudgetEquilibrium.requiredAudit p.market) ≤ p.market.budget ↔
      p.market.unitCost * (∑ i, p.market.gain i) / p.market.penalty
        ≤ p.market.budget) ∧
    (∀ (i : ι), p.market.gain i
        ≤ ComputeAuditBudgetEquilibrium.requiredAudit p.market i
            * p.market.penalty ∧
      ∀ (a : ℝ), p.market.gain i ≤ a * p.market.penalty →
        ComputeAuditBudgetEquilibrium.requiredAudit p.market i ≤ a) ∧
    (∀ (F' : ℝ), p.market.penalty ≤ F' → ∀ (i : ι),
      p.market.unitCost * (p.market.gain i / F')
        ≤ p.market.unitCost
            * ComputeAuditBudgetEquilibrium.requiredAudit p.market i) := by
  obtain ⟨h1, h2, h3, -, -⟩ :=
    ComputeAuditBudgetEquilibrium.deterrence_budget_exact (ι := ι) p.market hF hg
      hc
  exact ⟨h1, h2, h3⟩

/-- **The required-audit profile is the unique least-cost deterring allocation.** It deters every
job, spends exactly the deterrence budget, is least-cost among deterring allocations, and is the
unique least-cost one at positive unit cost (Stage 1220). -/
theorem audit_allocation_leg (p : TruthPackage ι A) (hF : 0 < p.market.penalty)
    (hc : 0 < p.market.unitCost) :
    (∀ (i : ι), p.market.gain i
      ≤ ComputeAuditBudgetEquilibrium.requiredAudit p.market i
          * p.market.penalty) ∧
    ComputeAuditBudgetEquilibrium.auditSpend p.market
        (ComputeAuditBudgetEquilibrium.requiredAudit p.market)
      = p.market.unitCost * (∑ i, p.market.gain i) / p.market.penalty ∧
    (∀ (a : ι → ℝ), (∀ (i : ι), p.market.gain i ≤ a i * p.market.penalty) →
      ComputeAuditBudgetEquilibrium.auditSpend p.market
          (ComputeAuditBudgetEquilibrium.requiredAudit p.market)
        ≤ ComputeAuditBudgetEquilibrium.auditSpend p.market a) ∧
    (∀ (a : ι → ℝ), (∀ (i : ι), p.market.gain i ≤ a i * p.market.penalty) →
      ComputeAuditBudgetEquilibrium.auditSpend p.market a
        ≤ ComputeAuditBudgetEquilibrium.auditSpend p.market
            (ComputeAuditBudgetEquilibrium.requiredAudit p.market) →
      ∀ (i : ι), a i = ComputeAuditBudgetEquilibrium.requiredAudit p.market i) := by
  obtain ⟨h1, h2, h3, h4, -⟩ :=
    ComputeAuditBudgetEquilibrium.audit_allocation_equilibrium.{_, 0} (ι := ι) p.market
      hF hc
  exact ⟨h1, h2, h3, h4⟩

/-- **Leakage at the required audit rates is exactly zero.** Deterrence is bought to the boundary,
and no deterred gain remains to collect. -/
theorem leakageAt_required (p : TruthPackage ι A) (hF : 0 < p.market.penalty)
    (i : ι) :
    leakageAt p (ComputeAuditBudgetEquilibrium.requiredAudit p.market) i = 0 := by
  unfold leakageAt ComputeAuditBudgetEquilibrium.requiredAudit
  rw [div_mul_cancel₀ _ hF.ne', sub_self]

/-- **The attestation floor.** Joint error is bounded below by the common-mode mass at every
attester count and converges to it; independence (zero common-mode mass) recovers vanishing
error; the common-shock mass lower-bounds wrong-recognition mass in finite state form (Stage
1221). -/
theorem attestation_leg {Ω : Type*} [DecidableEq Ω] (p : TruthPackage ι A)
    (hc1 : p.regime.commonMode ≤ 1) (he0 : 0 ≤ p.regime.indepErr)
    (he1 : p.regime.indepErr < 1) (μ : Ω → ℝ) (hμ : ∀ (ω : Ω), 0 ≤ μ ω)
    {shock : Finset Ω} {wrong : Finset Ω} (hsub : shock ⊆ wrong) :
    (∀ (n : ℕ), p.regime.commonMode
      ≤ ComputeCommonModeAttestationEquilibrium.jointError p.regime n) ∧
    Tendsto (fun (n : ℕ) =>
        ComputeCommonModeAttestationEquilibrium.jointError p.regime n)
      atTop (𝓝 p.regime.commonMode) ∧
    (p.regime.commonMode = 0 →
      Tendsto (fun (n : ℕ) =>
          ComputeCommonModeAttestationEquilibrium.jointError p.regime n)
        atTop (𝓝 0)) ∧
    (∀ (n : ℕ), ∏ _i ∈ Finset.range n, p.regime.indepErr
      = p.regime.indepErr ^ n) ∧
    ∑ ω ∈ shock, μ ω ≤ ∑ ω ∈ wrong, μ ω :=
  ComputeCommonModeAttestationEquilibrium.attestation_floor (A := A) (Ω := Ω)
    (shock := shock) (wrong := wrong) p.regime hc1 he0 he1 μ hμ hsub

/-- **The bribery bound.** Bribing a dishonest quorum of size `k` costs at least `k * (reward +
slash)` in total side payments; any larger budget funds a profitable bribe; unchallenged
collusion persists when the challenger reward does not cover bond plus cost. Recognition is
secure only up to the bound (Stage 1221). -/
theorem bribery_leg (p : TruthPackage ι A)
    (hRS : -p.regime.slash < p.regime.reward) (θ : Bool) (prof : A → Bool)
    (hcard : (AdversarialEvidenceGE.liars prof θ).card = p.regime.k)
    (hk1 : 1 ≤ p.regime.k) (hk2 : 2 ≤ p.regime.k)
    (hkn : p.regime.k + 1 ≤ Fintype.card A) (ρ : ℝ) (D_b : ℝ) (cst : ℝ)
    (m : ℕ) (hnoch : ρ * p.regime.slash * m ≤ D_b + cst) :
    (∀ (b : A → ℝ),
      (∀ (a : A), a ∈ AdversarialEvidenceGE.liars prof θ →
        ChallengeRound.pay' p.regime.reward p.regime.slash p.regime.gain
            (CoalitionChallenge.fin p.regime.k (fun _ : A => θ) θ)
            (fun _ : A => θ) a
          ≤ ChallengeRound.pay' p.regime.reward p.regime.slash p.regime.gain
              (CoalitionChallenge.fin p.regime.k prof θ) prof a + b a) →
      (p.regime.k : ℝ) * (p.regime.reward + p.regime.slash)
        ≤ ∑ a ∈ AdversarialEvidenceGE.liars prof θ, b a) ∧
    (∀ (B : ℝ), (p.regime.k : ℝ) * (p.regime.reward + p.regime.slash) < B →
      ∃ (b : A → ℝ), (∀ (a : A), 0 ≤ b a) ∧
        (∑ a ∈ AdversarialEvidenceGE.liars prof θ, b a < B) ∧
        ∀ (a : A), a ∈ AdversarialEvidenceGE.liars prof θ →
          ChallengeRound.pay' p.regime.reward p.regime.slash p.regime.gain
              (CoalitionChallenge.fin p.regime.k (fun _ : A => θ) θ)
              (fun _ : A => θ) a
            < ChallengeRound.pay' p.regime.reward p.regime.slash p.regime.gain
                (CoalitionChallenge.fin p.regime.k prof θ) prof a + b a) ∧
    ρ * p.regime.slash * m - D_b - cst ≤ 0 := by
  obtain ⟨h1, h2, h3, -, -⟩ :=
    ComputeCommonModeAttestationEquilibrium.bribery_bound (A := A) p.regime hRS θ
      prof hcard hk1 hk2 hkn ρ D_b cst m hnoch
  exact ⟨h1, h2, h3⟩

/-- **Reputation substitutes for stake only for the patient.** The discounted stream is worth `δ * g
/ (1 - δ)`, deters exactly when it covers the one-shot gain, grows with patience, and is worth
nothing to the myopic (Stage 1221). -/
theorem reputation_substitute {b : ℝ} {δ : ℝ} {δ' : ℝ} {g : ℝ}
    (hδ0 : 0 ≤ δ) (hδ1 : δ < 1) (hg : 0 ≤ g) (hδδ' : δ ≤ δ') (hδ'1 : δ' < 1)
    (hb : 0 < b) :
    HasSum (fun (t : ℕ) => δ ^ (t + 1) * g) (δ * g / (1 - δ)) ∧
    (b - δ * g / (1 - δ) ≤ 0 ↔ b ≤ δ * g / (1 - δ)) ∧
    δ * g / (1 - δ) ≤ δ' * g / (1 - δ') ∧
    ¬ b ≤ 0 * g / (1 - 0) :=
  ComputeCommonModeAttestationEquilibrium.reputation_leg (b := b) (δ := δ)
    (δ' := δ') (g := g) hδ0 hδ1 hg hδδ' hδ'1 hb

/-- **The audit bound is exact for a single job.** A false report gaining `price` against audit rate
`a` and fine `F > 0` does not pay if and only if the audit rate meets the bound `price / F`.
Sufficiency is Stage 1143 `false_job_unprofitable`; the bound is necessary as well as
sufficient. -/
theorem audit_bound_iff {price : ℝ} {a : ℝ} {F : ℝ} (hF : 0 < F) :
    price - a * F ≤ 0 ↔ auditBound price F ≤ a := by
  unfold auditBound
  constructor
  · intro h
    rw [div_le_iff₀ hF]
    linarith
  · intro h
    have h' : price ≤ a * F := by
      have h'' := (div_le_iff₀ hF).mp h
      linarith [h'']
    exact AdversarialComputeEvidence.false_job_unprofitable (price := price)
      (a := a) (F := F) h'

/-- **Below the audit bound, leakage is positive and scalable.** When `a * F < price` every false
job gains `price - a * F > 0`, and enough false jobs exceed any fixed bound (Stage 1143). The
bound cannot be relaxed. -/
theorem below_audit_bound_leaks {price : ℝ} {a : ℝ} {F : ℝ}
    (h : a * F < price) (bound : ℝ) :
    0 < price - a * F ∧ ∃ (m : ℕ), bound < m * (price - a * F) :=
  AdversarialComputeEvidence.underaudit_profits (price := price) (a := a)
    (F := F) h bound

/-- **The audit bound moves the right way.** It rises with the gain from a false report and falls as
the fine rises, at the exact rate `price / F`. -/
theorem audit_bound_monotone {price : ℝ} {price' : ℝ} {F : ℝ} {F' : ℝ}
    (hprice : price ≤ price') (hF : 0 < F) (hFF' : F ≤ F')
    (hprice0 : 0 ≤ price) :
    auditBound price F ≤ auditBound price' F ∧
    auditBound price F' ≤ auditBound price F := by
  unfold auditBound
  constructor
  · rw [div_le_div_iff₀ hF hF]
    nlinarith [mul_le_mul_of_nonneg_right hprice hF.le]
  · have hF' : 0 < F' := lt_of_lt_of_le hF hFF'
    rw [div_le_div_iff₀ hF' hF]
    nlinarith [mul_le_mul_of_nonneg_left hFF' hprice0]

/-- **The audit bound at the package, job by job and in aggregate.** Each job's required rate is
exactly the single-job audit bound of its gain; an allocation rate deters the job if and only if
it meets that bound, equivalently leakage there is nonpositive; deterring every job fits the
budget exactly at the threshold (Stage 1220, with `audit_bound_iff`). This is the audit-bound
proof the closure map assigns to this stage. -/
theorem audit_bound_exact_at_package (p : TruthPackage ι A)
    (hF : 0 < p.market.penalty) (hg : ∀ (i : ι), 0 ≤ p.market.gain i)
    (hc : 0 ≤ p.market.unitCost) :
    (∀ (i : ι), ComputeAuditBudgetEquilibrium.requiredAudit p.market i
      = auditBound (p.market.gain i) p.market.penalty) ∧
    (∀ (i : ι) (a : ℝ), p.market.gain i ≤ a * p.market.penalty ↔
      auditBound (p.market.gain i) p.market.penalty ≤ a) ∧
    (∀ (i : ι), leakageAt p p.allocation i ≤ 0 ↔
      auditBound (p.market.gain i) p.market.penalty ≤ p.allocation i) ∧
    (ComputeAuditBudgetEquilibrium.auditSpend p.market
        (ComputeAuditBudgetEquilibrium.requiredAudit p.market) ≤ p.market.budget ↔
      p.market.unitCost * (∑ i, p.market.gain i) / p.market.penalty
        ≤ p.market.budget) := by
  obtain ⟨hbudget, -, -⟩ := audit_budget_leg (ι := ι) (A := A) p hF hg hc
  refine ⟨fun (i : ι) => rfl, fun (i : ι) (a : ℝ) => ?_, fun (i : ι) => ?_,
    hbudget⟩
  · constructor
    · intro h
      unfold auditBound
      rw [div_le_iff₀ hF]
      linarith
    · intro h
      unfold auditBound at h
      have h' := (div_le_iff₀ hF).mp h
      linarith
  · unfold leakageAt
    exact audit_bound_iff (price := p.market.gain i) (a := p.allocation i)
      (F := p.market.penalty) hF

/-- **Total error mass: floor, antitonicity and limits.** Error mass is at least the common-mode
mass at every attester and round count, antitone in attesters and in rounds, converging in
attesters to common-mode mass plus false-accept rate plus residual error, and in rounds to joint
error plus false-accept rate. Each channel shrinks only to its own floor, and floors add. -/
theorem errorMass_floor_and_limits (p : TruthPackage ι A) (ha : 0 < p.evidence.a)
    (hqual1 : p.quality ≤ 1) (he1 : 0 ≤ p.appeal.e₁) (he20 : 0 ≤ p.appeal.e₂)
    (he21 : p.appeal.e₂ < 1) (hc1 : p.regime.commonMode ≤ 1)
    (hie0 : 0 ≤ p.regime.indepErr) (hie1 : p.regime.indepErr < 1) :
    (∀ (n : ℕ) (r : ℕ), p.regime.commonMode ≤ errorMassAt p n r) ∧
    (∀ (n : ℕ) (m : ℕ) (r : ℕ), n ≤ m → errorMassAt p m r ≤ errorMassAt p n r) ∧
    (∀ (n : ℕ) (r : ℕ) (s : ℕ), r ≤ s → errorMassAt p n s ≤ errorMassAt p n r) ∧
    (∀ (r : ℕ), Tendsto (fun (n : ℕ) => errorMassAt p n r) atTop
      (𝓝 (p.regime.commonMode + (falseAcceptRate p
        + DynamicComputeRecognitionAppeals.residualError p.appeal r)))) ∧
    (∀ (n : ℕ), Tendsto (fun (r : ℕ) => errorMassAt p n r) atTop
      (𝓝 (ComputeCommonModeAttestationEquilibrium.jointError p.regime n
        + (falseAcceptRate p + 0)))) := by
  obtain ⟨hfloor, hlim⟩ := AdversarialComputeEvidence.common_mode_floor
    (c := p.regime.commonMode) (e := p.regime.indepErr) hc1 hie0 hie1
  have hjoint_floor : ∀ (n : ℕ), p.regime.commonMode
      ≤ ComputeCommonModeAttestationEquilibrium.jointError p.regime n :=
    fun (n : ℕ) => hfloor n
  have hjoint_lim : Tendsto
      (fun (n : ℕ) =>
        ComputeCommonModeAttestationEquilibrium.jointError p.regime n)
      atTop (𝓝 p.regime.commonMode) := by
    simpa [ComputeCommonModeAttestationEquilibrium.jointError] using hlim
  have hfalse_nonneg : 0 ≤ falseAcceptRate p := by
    unfold falseAcceptRate EvidenceMechanism.al
    exact mul_nonneg ha.le (by linarith)
  have hres_nonneg : ∀ (r : ℕ),
      0 ≤ DynamicComputeRecognitionAppeals.residualError p.appeal r :=
    fun (r : ℕ) => mul_nonneg he1 (pow_nonneg he20 r)
  obtain ⟨-, hres_anti, hres_lim, -⟩ := appeal_leg (ι := ι) (A := A) p he1 he20
    he21.le
  refine ⟨fun (n : ℕ) (r : ℕ) => ?_, fun (n : ℕ) (m : ℕ) (r : ℕ) (hnm : n ≤ m) =>
      ?_, fun (n : ℕ) (r : ℕ) (s : ℕ) (hrs : r ≤ s) => ?_, fun (r : ℕ) => ?_,
    fun (n : ℕ) => ?_⟩
  · unfold errorMassAt
    have h1 := hjoint_floor n
    have h2 := hres_nonneg r
    linarith
  · obtain ⟨d, rfl⟩ := Nat.le.dest hnm
    unfold errorMassAt ComputeCommonModeAttestationEquilibrium.jointError
    have hpow : p.regime.indepErr ^ (n + d) ≤ p.regime.indepErr ^ n := by
      rw [pow_add]
      exact mul_le_of_le_one_right (pow_nonneg hie0 n)
        (pow_le_one₀ hie0 hie1.le)
    have hcoef : 0 ≤ 1 - p.regime.commonMode := by linarith
    have hmul := mul_le_mul_of_nonneg_left hpow hcoef
    linarith
  · unfold errorMassAt
    have h := hres_anti hrs
    linarith
  · unfold errorMassAt
    exact hjoint_lim.add_const _
  · have hlim' := hres_lim he21
    unfold errorMassAt
    exact tendsto_const_nhds.add (tendsto_const_nhds.add hlim')

/-- **Headline: the truth boundary at one package.** At one tuple — one evidence choice, appeal
process, audit market and attestation regime, read at one quality — deterrence and error pricing
hold together and truth is still not obtained. Accepted claims fall and false-accept exposure
falls as quality rises to the chosen quality; false-claim gain there is nonpositive and an
optimal quality exists; residual appeal error is antitone and vanishes in rounds; deterrence
spend is exact, least-cost and inside budget, with leakage zero at the required rates; joint
attestation error floors at the common-mode mass, converges to it and does not vanish; the
false-accept rate is strictly positive below the corner; and total error mass stays at or above
the common-mode mass and strictly positive at the package counts. Every channel is priced; none
is eliminated. -/
theorem truth_boundary_one_package (p : TruthPackage ι A) (ha : 0 < p.evidence.a)
    (ha1 : p.evidence.a ≤ 1) (hb : 0 < p.evidence.b) (hb1 : p.evidence.b ≤ 1)
    (hm : 0 ≤ p.evidence.m) (hprice : 0 ≤ p.evidence.price)
    (hcost : Continuous p.evidence.cost) (hlower0 : 0 ≤ p.lowerQuality)
    (hlower_lt : p.lowerQuality < p.quality) (hqual_lt1 : p.quality < 1)
    (hB : 0 ≤ p.benefit) (hk : 0 < p.qualityPenalty)
    (hfloor_q : EvidenceMechanism.s0 p.evidence.a p.benefit p.qualityPenalty
      ≤ p.quality)
    (hα : EvidenceMechanism.al p.evidence.a p.lowerQuality < 1)
    (he1 : 0 ≤ p.appeal.e₁) (he20 : 0 ≤ p.appeal.e₂) (he21 : p.appeal.e₂ < 1)
    (hF : 0 < p.market.penalty) (_hg : ∀ (i : ι), 0 ≤ p.market.gain i)
    (hc : 0 < p.market.unitCost)
    (hbudget : ComputeAuditBudgetEquilibrium.auditSpend p.market
        (ComputeAuditBudgetEquilibrium.requiredAudit p.market) ≤ p.market.budget)
    (hcpos : 0 < p.regime.commonMode) (hc1 : p.regime.commonMode ≤ 1)
    (hie0 : 0 ≤ p.regime.indepErr) (hie1 : p.regime.indepErr < 1) :
    EvidenceMechanism.Eacc p.evidence.b p.quality p.evidence.m
        ≤ EvidenceMechanism.Eacc p.evidence.b p.lowerQuality p.evidence.m ∧
    falseAcceptRate p ≤ EvidenceMechanism.al p.evidence.a p.lowerQuality ∧
    ClaimsIncentive.gain (1 - falseAcceptRate p) p.benefit p.qualityPenalty ≤ 0 ∧
    (∃ σs ∈ Set.Icc (0 : ℝ) 1, ∀ σ ∈ Set.Icc (0 : ℝ) 1,
      EndogenousComputeEvidenceQuality.netEvidenceValue p.evidence σ
        ≤ EndogenousComputeEvidenceQuality.netEvidenceValue p.evidence σs) ∧
    Antitone (DynamicComputeRecognitionAppeals.residualError p.appeal) ∧
    Tendsto (DynamicComputeRecognitionAppeals.residualError p.appeal) atTop
      (𝓝 0) ∧
    ComputeAuditBudgetEquilibrium.auditSpend p.market
        (ComputeAuditBudgetEquilibrium.requiredAudit p.market)
      = p.market.unitCost * (∑ i, p.market.gain i) / p.market.penalty ∧
    ComputeAuditBudgetEquilibrium.auditSpend p.market
        (ComputeAuditBudgetEquilibrium.requiredAudit p.market) ≤ p.market.budget ∧
    (∀ (a : ι → ℝ), (∀ (i : ι), p.market.gain i ≤ a i * p.market.penalty) →
      ComputeAuditBudgetEquilibrium.auditSpend p.market
          (ComputeAuditBudgetEquilibrium.requiredAudit p.market)
        ≤ ComputeAuditBudgetEquilibrium.auditSpend p.market a) ∧
    (∀ (i : ι),
      leakageAt p (ComputeAuditBudgetEquilibrium.requiredAudit p.market) i = 0) ∧
    (∀ (n : ℕ), p.regime.commonMode
      ≤ ComputeCommonModeAttestationEquilibrium.jointError p.regime n) ∧
    Tendsto (fun (n : ℕ) =>
        ComputeCommonModeAttestationEquilibrium.jointError p.regime n)
      atTop (𝓝 p.regime.commonMode) ∧
    ¬ Tendsto (fun (n : ℕ) =>
        ComputeCommonModeAttestationEquilibrium.jointError p.regime n)
      atTop (𝓝 0) ∧
    0 < falseAcceptRate p ∧
    p.regime.commonMode ≤ errorMassAt p p.attesters p.appealRounds ∧
    0 < errorMassAt p p.attesters p.appealRounds := by
  obtain ⟨hacc, -, hfalse_le, -, -, -⟩ := quality_leg (ι := ι) (A := A) p ha ha1
    hb hb1 hm hprice hlower0 hqual_lt1.le hlower_lt.le
  obtain ⟨hgain, -, -, -⟩ := quality_penalty_exchange (ι := ι) (A := A) p ha hB
    hk hlower0 hlower_lt hqual_lt1.le hfloor_q hα
  obtain ⟨hmax, -, -, -, -⟩ := optimal_quality_leg (ι := ι) (A := A) p ha hB hk
    hcost
  obtain ⟨-, hres_anti, hres_lim, -⟩ := appeal_leg (ι := ι) (A := A) p he1 he20
    he21.le
  obtain ⟨-, hspend, hleast, -⟩ := audit_allocation_leg (ι := ι) (A := A) p hF hc
  obtain ⟨hjoint_floor, hjoint_lim, -, -, -⟩ :=
    attestation_leg (ι := ι) (A := A) (Ω := Fin 2) p hc1 hie0 hie1
      (fun _ : Fin 2 => 0) (fun (ω : Fin 2) => le_rfl) (shock := ∅) (wrong := ∅)
      (Finset.empty_subset ∅)
  obtain ⟨hmass_floor, -, -, -, -⟩ := errorMass_floor_and_limits (ι := ι)
    (A := A) p ha hqual_lt1.le he1 he20 he21 hc1 hie0 hie1
  have hfalse_pos : 0 < falseAcceptRate p := by
    unfold falseAcceptRate EvidenceMechanism.al
    exact mul_pos ha (by linarith)
  have hnot_zero : ¬ Tendsto
      (fun (n : ℕ) =>
        ComputeCommonModeAttestationEquilibrium.jointError p.regime n)
      atTop (𝓝 0) := by
    intro h0
    have heq : p.regime.commonMode = 0 := tendsto_nhds_unique hjoint_lim h0
    linarith
  exact ⟨hacc, hfalse_le, hgain, hmax, hres_anti, hres_lim he21, hspend, hbudget,
    hleast, fun (i : ι) => leakageAt_required (ι := ι) (A := A) p hF i,
    hjoint_floor, hjoint_lim, hnot_zero, hfalse_pos,
    hmass_floor p.attesters p.appealRounds,
    lt_of_lt_of_le hcpos (hmass_floor p.attesters p.appealRounds)⟩

/-- **NEGATIVE: quality is not truth.** Below the corner quality, with positive false-accept scale,
the false-accept rate is strictly positive; and certification without an honest quorum does not
imply truth (Stages 1218, 428). Optimal evidence prices error; it does not eliminate it. -/
theorem quality_not_truth_at_package (p : TruthPackage ι A)
    (ha : 0 < p.evidence.a) (hqual_lt1 : p.quality < 1) :
    0 < falseAcceptRate p ∧
    ∃ (sig : Unit → Finset Unit) (reported : Unit → ℝ) (truth : Unit → ℝ),
      EvidenceGate.QuorumOK (fun _ : Unit => True) 1 sig ∧
        reported () ≠ truth () := by
  obtain ⟨hpos, -, hcert⟩ := EndogenousComputeEvidenceQuality.quality_not_truth.{0, 0}
    p.evidence (σq := p.quality) ha hqual_lt1
  exact ⟨hpos, hcert⟩

/-- **NEGATIVE: perfect evidence is not free.** Zero false accepts hold exactly at corner quality
`1` and zero false rejects exactly at quality `0`; both together are impossible at positive base
rates; at the corner false rejects are maximal and net evidence value is strictly below its
value at the lower quality of no higher cost (Stage 1218). -/
theorem perfect_evidence_not_free_at_package (p : TruthPackage ι A)
    (ha : 0 < p.evidence.a) (hb : 0 < p.evidence.b) (hm : 0 < p.evidence.m)
    (hlower_lt1 : p.lowerQuality < 1)
    (hcost : p.evidence.cost p.lowerQuality ≤ p.evidence.cost 1) :
    (EvidenceMechanism.al p.evidence.a p.lowerQuality = 0 ↔ p.lowerQuality = 1) ∧
    (EvidenceMechanism.be p.evidence.b p.lowerQuality = 0 ↔ p.lowerQuality = 0) ∧
    ¬ (EvidenceMechanism.al p.evidence.a p.lowerQuality = 0 ∧
      EvidenceMechanism.be p.evidence.b p.lowerQuality = 0) ∧
    EvidenceMechanism.al p.evidence.a 1 = 0 ∧
    EvidenceMechanism.be p.evidence.b 1 = p.evidence.b ∧
    EndogenousComputeEvidenceQuality.netEvidenceValue p.evidence 1
      < EndogenousComputeEvidenceQuality.netEvidenceValue p.evidence
          p.lowerQuality :=
  EndogenousComputeEvidenceQuality.perfect_evidence_not_free p.evidence
    (σq := p.lowerQuality) ha hb hm hlower_lt1 hcost

/-- **NEGATIVE: more attesters is not more safety, and not truth.** At positive common-mode mass
total error mass is floored by that mass at every attester count, converges to common-mode mass
plus the false-accept and residual channels, and does not converge to zero. Headcount is not
decentralisation when failure is shared (Stages 1143, 1221). -/
theorem more_attesters_not_truth (p : TruthPackage ι A) (ha : 0 < p.evidence.a)
    (hqual1 : p.quality ≤ 1) (he1 : 0 ≤ p.appeal.e₁) (he20 : 0 ≤ p.appeal.e₂)
    (he21 : p.appeal.e₂ < 1) (hcpos : 0 < p.regime.commonMode)
    (hc1 : p.regime.commonMode ≤ 1) (hie0 : 0 ≤ p.regime.indepErr)
    (hie1 : p.regime.indepErr < 1) (r : ℕ) :
    (∀ (n : ℕ), p.regime.commonMode ≤ errorMassAt p n r) ∧
    Tendsto (fun (n : ℕ) => errorMassAt p n r) atTop
      (𝓝 (p.regime.commonMode + (falseAcceptRate p
        + DynamicComputeRecognitionAppeals.residualError p.appeal r))) ∧
    ¬ Tendsto (fun (n : ℕ) => errorMassAt p n r) atTop (𝓝 0) ∧
    (∀ (n : ℕ), p.regime.commonMode
      ≤ ComputeCommonModeAttestationEquilibrium.jointError p.regime n) ∧
    ¬ Tendsto (fun (n : ℕ) =>
        ComputeCommonModeAttestationEquilibrium.jointError p.regime n)
      atTop (𝓝 0) := by
  obtain ⟨hmass_floor, -, -, hmass_lim, -⟩ := errorMass_floor_and_limits
    (ι := ι) (A := A) p ha hqual1 he1 he20 he21 hc1 hie0 hie1
  obtain ⟨hjoint_floor, -, hjoint_not_zero, -⟩ :=
    ComputeCommonModeAttestationEquilibrium.more_attesters_not_more_safety
      (A := A) p.regime hcpos hc1 hie0 hie1
  have hfalse_nonneg : 0 ≤ falseAcceptRate p := by
    unfold falseAcceptRate EvidenceMechanism.al
    exact mul_nonneg ha.le (by linarith)
  have hres_nonneg :
      0 ≤ DynamicComputeRecognitionAppeals.residualError p.appeal r :=
    mul_nonneg he1 (pow_nonneg he20 r)
  refine ⟨fun (n : ℕ) => hmass_floor n r, hmass_lim r, ?_, hjoint_floor,
    hjoint_not_zero⟩
  intro h0
  have heq : p.regime.commonMode + (falseAcceptRate p
      + DynamicComputeRecognitionAppeals.residualError p.appeal r) = 0 :=
    tendsto_nhds_unique (hmass_lim r) h0
  linarith

/-- **NEGATIVE: a short budget leaves someone cheating, at scale.** Any allocation inside a budget
below the exact threshold leaves some job below its deterring rate with positive leakage
scalable without bound; zero audit deters nothing; at zero penalty only certain audit deters.
Reporting the spend as assurance overstates recognition quality by the undeterred gain (1143,
1220). -/
theorem short_budget_cheats_at_package (p : TruthPackage ι A)
    (hF : 0 < p.market.penalty) (hc : 0 < p.market.unitCost)
    (hplan : ComputeAuditBudgetEquilibrium.auditSpend p.market p.allocation
      ≤ p.market.budget)
    (hshort : p.market.budget
      < p.market.unitCost * (∑ i, p.market.gain i) / p.market.penalty) :
    (∃ (i : ι), p.allocation i
          < ComputeAuditBudgetEquilibrium.requiredAudit p.market i ∧
        0 < leakageAt p p.allocation i ∧
        ∀ (bound : ℝ), ∃ (n : ℕ), bound < n * leakageAt p p.allocation i) ∧
    (∀ (i : ι), 0 < p.market.gain i → ¬ p.market.gain i ≤ 0 * p.market.penalty) ∧
    (∀ (a' : ℝ) (D : ℝ), 0 < D → (1 - a') * D ≤ a' * 0 → 1 ≤ a') ∧
    ComputeAuditBudgetEquilibrium.auditSpend p.market p.allocation
      ≤ p.market.budget ∧
    0 < p.market.unitCost * (∑ i, p.market.gain i) / p.market.penalty
      - p.market.budget := by
  obtain ⟨hex, hzero, hcertain⟩ :=
    ComputeAuditBudgetEquilibrium.short_budget_someone_cheats (ι := ι) p.market hF
      hc p.allocation hplan hshort
  obtain ⟨i, hi1, hi2, hi3⟩ := hex
  exact ⟨⟨i, hi1, hi2, hi3⟩, hzero, hcertain, hplan, by linarith⟩

/-- **NEGATIVE: audit does not pay for itself.** Deterrence spend is strictly positive whenever some
gain is, every deterring allocation spends at least that much, leakage at the required rates is
exactly zero so nothing is collected, and receipts net of spend are strictly below gross
receipts. The budget is a real claim on the economy, not a wash (Stage 1220). -/
theorem audit_not_self_financing_at_package (p : TruthPackage ι A)
    (hF : 0 < p.market.penalty) (hg : ∀ (i : ι), 0 ≤ p.market.gain i)
    (hc : 0 < p.market.unitCost) (hex : ∃ (i : ι), 0 < p.market.gain i) :
    0 < ComputeAuditBudgetEquilibrium.auditSpend p.market
        (ComputeAuditBudgetEquilibrium.requiredAudit p.market) ∧
    ComputeAuditBudgetEquilibrium.auditSpend p.market
        (ComputeAuditBudgetEquilibrium.requiredAudit p.market)
      = p.market.unitCost * (∑ i, p.market.gain i) / p.market.penalty ∧
    (∀ (a : ι → ℝ), (∀ (i : ι), p.market.gain i ≤ a i * p.market.penalty) →
      ComputeAuditBudgetEquilibrium.auditSpend p.market
          (ComputeAuditBudgetEquilibrium.requiredAudit p.market)
        ≤ ComputeAuditBudgetEquilibrium.auditSpend p.market a) ∧
    (∀ (i : ι),
      leakageAt p (ComputeAuditBudgetEquilibrium.requiredAudit p.market) i = 0) ∧
    (∀ (receipts : ℝ), receipts
        - ComputeAuditBudgetEquilibrium.auditSpend p.market
            (ComputeAuditBudgetEquilibrium.requiredAudit p.market) < receipts) := by
  obtain ⟨h1, h2, h3, h4, h5⟩ :=
    ComputeAuditBudgetEquilibrium.audit_not_self_financing (ι := ι) p.market hF hg
      hc hex
  exact ⟨h1, h2, h3, h4, h5⟩

/-- **NEGATIVE: recognition is not truth.** A colluding authorised quorum at the package regime's
threshold gets a job recognised on time and paid its full price whether or not it was done.
Audits bound the gain from exploiting this; they do not make recognition into truth (Stages
1142, 1143). -/
theorem recognition_not_truth_at_package {P : Type*} (p : TruthPackage ι A)
    (buyer : P) (op : P) (price : ℕ)
    (e : EscPrimitives.Event ComputeEventStateContracts.JobKind)
    (hdone : e.kind = .done) (r : A → Bool) (w : ℕ) (t : ℕ)
    (hk : p.regime.k ≤ EvidenceAdmission.authYes p.regime.auth r)
    (h1 : e.time ≤ t) (h2 : t ≤ e.time + w) :
    EvidenceAdmission.Admits p.regime.auth p.regime.k w r t e ∧
    RightsObligations.total (EscPrimitives.triggered
        (ComputeEventStateContracts.useContract buyer op price) [e] {e.id})
      = price :=
  AdversarialComputeEvidence.authorised_threshold_admits_and_pays (P := P) (A := A)
    (auth := p.regime.auth) (k := p.regime.k) (w := w) (t := t) (r := r) buyer op
    price e hdone hk h1 h2

/-- **NEGATIVE: appeals delay funding, and uncorrecting rounds correct nothing.** A net path needing
buffer `1` is financed by subscriptions of `1` with immediate settlement, while delaying a
receipt by one appeal round raises the required buffer to `2` and the same subscriptions no
longer finance it; and rounds that never correct leave residual error at its initial value at
every round count (Stage 1219). Due process has a funding price. -/
theorem appeals_delay_and_uncorrecting_rounds (p : TruthPackage ι A)
    (he1 : 0 ≤ p.appeal.e₁) :
    FormationLedgerCore.bufferNeeded ([-1, 2] : List ℝ) = 1 ∧
    FormationLedgerCore.bufferNeeded ([-2, 3] : List ℝ) = 2 ∧
    0 + 0 + FormationLedgerCore.bufferNeeded ([-1, 2] : List ℝ) ≤ 1 ∧
    ¬ 0 + 0 + FormationLedgerCore.bufferNeeded ([-2, 3] : List ℝ) ≤ 1 ∧
    (p.appeal.e₂ = 1 → ∀ (r : ℕ),
      DynamicComputeRecognitionAppeals.residualError p.appeal r = p.appeal.e₁) := by
  obtain ⟨h1, h2, h3, h4⟩ :=
    DynamicComputeRecognitionAppeals.appeals_delay_funding
  refine ⟨h1, h2, h3, h4, fun (hone : p.appeal.e₂ = 1) => ?_⟩
  obtain ⟨-, -, -, hconst⟩ := appeal_leg (ι := ι) (A := A) p he1
    (by rw [hone]; norm_num) (by rw [hone])
  exact hconst hone

/-- **Regressions.** Zero common-mode mass recovers vanishing joint error; zero gains recover zero
deterrence spend; corner quality has zero false-accept rate and zero quality zero false-reject
rate; the audit bound at unit fine is the gain itself; zero rounds recover the initial error;
independent meters vanish (Stages 1143, 1219, 1220, 1221). -/
theorem regressions (p : TruthPackage ι A) (hc1 : p.regime.commonMode ≤ 1)
    (hie0 : 0 ≤ p.regime.indepErr) (hie1 : p.regime.indepErr < 1) :
    (p.regime.commonMode = 0 →
      Tendsto (fun (n : ℕ) =>
          ComputeCommonModeAttestationEquilibrium.jointError p.regime n)
        atTop (𝓝 0)) ∧
    ((∀ (i : ι), p.market.gain i = 0) →
      ComputeAuditBudgetEquilibrium.auditSpend p.market
          (ComputeAuditBudgetEquilibrium.requiredAudit p.market) = 0) ∧
    EvidenceMechanism.al p.evidence.a 1 = 0 ∧
    EvidenceMechanism.be p.evidence.b 0 = 0 ∧
    (∀ (price : ℝ), auditBound price 1 = price) ∧
    DynamicComputeRecognitionAppeals.residualError p.appeal 0 = p.appeal.e₁ ∧
    Tendsto (fun (n : ℕ) => p.regime.indepErr ^ n) atTop (𝓝 0) := by
  obtain ⟨-, -, hzero_common, -, -⟩ :=
    attestation_leg (ι := ι) (A := A) (Ω := Fin 2) p hc1 hie0 hie1
      (fun _ : Fin 2 => 0) (fun (ω : Fin 2) => le_rfl) (shock := ∅) (wrong := ∅)
      (Finset.empty_subset ∅)
  obtain ⟨-, -, -, -, hzero_gains⟩ :=
    ComputeAuditBudgetEquilibrium.regressions.{_, 0, 0} (ι := ι) p.market
  refine ⟨hzero_common, hzero_gains, by simp [EvidenceMechanism.al],
    by simp [EvidenceMechanism.be],
    fun (price : ℝ) => by unfold auditBound; exact div_one price,
    by simp [DynamicComputeRecognitionAppeals.residualError],
    AdversarialComputeEvidence.independent_meters (e := p.regime.indepErr) hie0
      hie1⟩

/-- Non-vacuity witness package: two job classes each gaining `2` against penalty `4`, unit audit
cost `1 / 2`, budget `1`; three authorised attesters, quorum `2`, common-mode mass `1 / 10`,
idiosyncratic error `1 / 2`; evidence base rates `a = 1 / 2`, `b = 1 / 4`, cost `σq / 10`, price
`3`, claim mass `8`; appeal initial error `1 / 5` halving each round, delay cost the round
count; quality `3 / 4`, lower quality `1 / 2`, benefit and quality penalty `2`, allocation `1 /
2` per job, three attesters, three rounds. -/
noncomputable def witnessPackage : TruthPackage (Fin 2) (Fin 3) where
  evidence :=
    { a := 1 / 2
      b := 1 / 4
      cost := fun (q : ℝ) => q / 10
      price := 3
      m := 8 }
  appeal :=
    { e₁ := 1 / 5
      e₂ := 1 / 2
      rounds := 3
      delayCost := fun (r : ℕ) => (r : ℝ) }
  market :=
    { gain := fun _ : Fin 2 => 2
      penalty := 4
      unitCost := 1 / 2
      budget := 1 }
  regime :=
    { auth := Finset.univ
      k := 2
      commonMode := 1 / 10
      indepErr := 1 / 2
      reward := 3
      slash := 2
      gain := -1 }
  quality := 3 / 4
  lowerQuality := 1 / 2
  benefit := 2
  qualityPenalty := 2
  allocation := fun _ : Fin 2 => 1 / 2
  attesters := 3
  appealRounds := 3

/-- **Non-vacuity witness.** The witness package satisfies every hypothesis of
`truth_boundary_one_package` — the headline is applied to it in the proof — with explicit
values: false-accept rate `1 / 8`, false-reject rate `3 / 16`, net evidence value `257 / 40`,
false-claim gain `-3 / 2`, joint error `17 / 80` at three attesters, residual error `1 / 40`
after three rounds, error mass `29 / 80` above the floor `1 / 10`, required rate and audit bound
both `1 / 2` per job, leakage zero there, spend `1 / 2` inside budget `1`. -/
theorem witness_values_and_hypotheses :
    falseAcceptRate witnessPackage = 1 / 8 ∧
    falseRejectRate witnessPackage = 3 / 16 ∧
    EndogenousComputeEvidenceQuality.netEvidenceValue witnessPackage.evidence
        witnessPackage.quality = 257 / 40 ∧
    ClaimsIncentive.gain (1 - falseAcceptRate witnessPackage)
        witnessPackage.benefit witnessPackage.qualityPenalty = -3 / 2 ∧
    ComputeCommonModeAttestationEquilibrium.jointError witnessPackage.regime 3
      = 17 / 80 ∧
    DynamicComputeRecognitionAppeals.residualError witnessPackage.appeal 3
      = 1 / 40 ∧
    errorMassAt witnessPackage 3 3 = 29 / 80 ∧
    (∀ (i : Fin 2),
      ComputeAuditBudgetEquilibrium.requiredAudit witnessPackage.market i = 1 / 2 ∧
      auditBound (witnessPackage.market.gain i) witnessPackage.market.penalty
        = 1 / 2 ∧
      leakageAt witnessPackage witnessPackage.allocation i = 0) ∧
    ComputeAuditBudgetEquilibrium.auditSpend witnessPackage.market
        (ComputeAuditBudgetEquilibrium.requiredAudit witnessPackage.market)
      = 1 / 2 ∧
    ComputeAuditBudgetEquilibrium.auditSpend witnessPackage.market
        (ComputeAuditBudgetEquilibrium.requiredAudit witnessPackage.market)
      ≤ witnessPackage.market.budget ∧
    EvidenceMechanism.s0 witnessPackage.evidence.a witnessPackage.benefit
        witnessPackage.qualityPenalty ≤ witnessPackage.quality ∧
    EvidenceMechanism.al witnessPackage.evidence.a witnessPackage.lowerQuality
      < 1 ∧
    (∃ σs ∈ Set.Icc (0 : ℝ) 1, ∀ σ ∈ Set.Icc (0 : ℝ) 1,
      EndogenousComputeEvidenceQuality.netEvidenceValue witnessPackage.evidence σ
        ≤ EndogenousComputeEvidenceQuality.netEvidenceValue
            witnessPackage.evidence σs) ∧
    0 < falseAcceptRate witnessPackage ∧
    witnessPackage.regime.commonMode
      ≤ errorMassAt witnessPackage witnessPackage.attesters
          witnessPackage.appealRounds ∧
    0 < errorMassAt witnessPackage witnessPackage.attesters
          witnessPackage.appealRounds := by
  obtain ⟨-, -, -, hmax, -, -, -, -, -, -, -, -, -, hfalse_pos, hmass_floor,
    hmass_pos⟩ :=
    truth_boundary_one_package (ι := Fin 2) (A := Fin 3) witnessPackage
      (by norm_num [witnessPackage]) (by norm_num [witnessPackage])
      (by norm_num [witnessPackage]) (by norm_num [witnessPackage])
      (by norm_num [witnessPackage]) (by norm_num [witnessPackage])
      (continuous_id.div_const 10) (by norm_num [witnessPackage])
      (by norm_num [witnessPackage]) (by norm_num [witnessPackage])
      (by norm_num [witnessPackage]) (by norm_num [witnessPackage])
      (by norm_num [witnessPackage, EvidenceMechanism.s0])
      (by norm_num [witnessPackage, EvidenceMechanism.al])
      (by norm_num [witnessPackage]) (by norm_num [witnessPackage])
      (by norm_num [witnessPackage]) (by norm_num [witnessPackage])
      (fun (i : Fin 2) => by norm_num [witnessPackage])
      (by norm_num [witnessPackage])
      (by norm_num [witnessPackage, ComputeAuditBudgetEquilibrium.auditSpend,
        ComputeAuditBudgetEquilibrium.requiredAudit, Fin.sum_univ_two])
      (by norm_num [witnessPackage]) (by norm_num [witnessPackage])
      (by norm_num [witnessPackage]) (by norm_num [witnessPackage])
  refine ⟨by norm_num [witnessPackage, falseAcceptRate, EvidenceMechanism.al],
    by norm_num [witnessPackage, falseRejectRate, EvidenceMechanism.be],
    by norm_num [witnessPackage,
      EndogenousComputeEvidenceQuality.netEvidenceValue, EvidenceMechanism.Eacc,
      EvidenceMechanism.be],
    by norm_num [witnessPackage, falseAcceptRate, EvidenceMechanism.al,
      ClaimsIncentive.gain],
    by norm_num [witnessPackage,
      ComputeCommonModeAttestationEquilibrium.jointError],
    by norm_num [witnessPackage, DynamicComputeRecognitionAppeals.residualError],
    by norm_num [witnessPackage, errorMassAt, falseAcceptRate,
      EvidenceMechanism.al, ComputeCommonModeAttestationEquilibrium.jointError,
      DynamicComputeRecognitionAppeals.residualError],
    fun (i : Fin 2) =>
      ⟨by norm_num [witnessPackage, ComputeAuditBudgetEquilibrium.requiredAudit],
        by norm_num [witnessPackage, auditBound],
        by norm_num [witnessPackage, leakageAt]⟩,
    by norm_num [witnessPackage, ComputeAuditBudgetEquilibrium.auditSpend,
      ComputeAuditBudgetEquilibrium.requiredAudit, Fin.sum_univ_two],
    by norm_num [witnessPackage, ComputeAuditBudgetEquilibrium.auditSpend,
      ComputeAuditBudgetEquilibrium.requiredAudit, Fin.sum_univ_two],
    by norm_num [witnessPackage, EvidenceMechanism.s0],
    by norm_num [witnessPackage, EvidenceMechanism.al],
    hmax, hfalse_pos, hmass_floor, hmass_pos⟩

end AdversarialEvidenceAndTruth

#print axioms AdversarialEvidenceAndTruth.TruthPackage
#print axioms AdversarialEvidenceAndTruth.falseAcceptRate
#print axioms AdversarialEvidenceAndTruth.falseRejectRate
#print axioms AdversarialEvidenceAndTruth.leakageAt
#print axioms AdversarialEvidenceAndTruth.errorMassAt
#print axioms AdversarialEvidenceAndTruth.auditBound
#print axioms AdversarialEvidenceAndTruth.quality_leg
#print axioms AdversarialEvidenceAndTruth.optimal_quality_leg
#print axioms AdversarialEvidenceAndTruth.quality_penalty_exchange
#print axioms AdversarialEvidenceAndTruth.appeal_leg
#print axioms AdversarialEvidenceAndTruth.optimal_appeal_leg
#print axioms AdversarialEvidenceAndTruth.audit_budget_leg
#print axioms AdversarialEvidenceAndTruth.audit_allocation_leg
#print axioms AdversarialEvidenceAndTruth.leakageAt_required
#print axioms AdversarialEvidenceAndTruth.attestation_leg
#print axioms AdversarialEvidenceAndTruth.bribery_leg
#print axioms AdversarialEvidenceAndTruth.reputation_substitute
#print axioms AdversarialEvidenceAndTruth.audit_bound_iff
#print axioms AdversarialEvidenceAndTruth.below_audit_bound_leaks
#print axioms AdversarialEvidenceAndTruth.audit_bound_monotone
#print axioms AdversarialEvidenceAndTruth.audit_bound_exact_at_package
#print axioms AdversarialEvidenceAndTruth.errorMass_floor_and_limits
#print axioms AdversarialEvidenceAndTruth.truth_boundary_one_package
#print axioms AdversarialEvidenceAndTruth.quality_not_truth_at_package
#print axioms AdversarialEvidenceAndTruth.perfect_evidence_not_free_at_package
#print axioms AdversarialEvidenceAndTruth.more_attesters_not_truth
#print axioms AdversarialEvidenceAndTruth.short_budget_cheats_at_package
#print axioms AdversarialEvidenceAndTruth.audit_not_self_financing_at_package
#print axioms AdversarialEvidenceAndTruth.recognition_not_truth_at_package
#print axioms AdversarialEvidenceAndTruth.appeals_delay_and_uncorrecting_rounds
#print axioms AdversarialEvidenceAndTruth.regressions
#print axioms AdversarialEvidenceAndTruth.witnessPackage
#print axioms AdversarialEvidenceAndTruth.witness_values_and_hypotheses
