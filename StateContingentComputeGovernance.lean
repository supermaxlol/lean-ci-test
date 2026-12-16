/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import ComputeConstitutionalAmendments
import StateContingentComputeClaims
import ContingentComputePaymentRights
import RepeatedComputeIssuanceVoting
import VotingPower
import UncertainRun

/-!
# State-contingent governance (Stage 1235)

Stages 1227–1234 endogenised rule-setting across dates, but the
constitution of Stage 1230 is still one tuple: the same quota, cap,
audit budget and issuance ballot in every circumstance. This stage
makes the constitution a function of the state, chosen before the
state is known. It joins the two precedents that have never met:
the state-dependent governance rule with invariants under any rule
(Stage 427 `UncertainRun`: `closed_interface`,
`closed_nonanticipating`) and state-contingent pricing (Stage 1197
`priceOf`, `span_characterisation`; Stage 1222 `rightPrice`). The
constitution fields of Stage 1230 — quota, cap, audit budget,
attestation quorum, issuance low rule — become functions of a
demand/technology state of the Stage 1187/1188 kind, amended ex
ante by a decisive coalition, priced at state prices, with
nonanticipation proved and the value of contingency quantified
against every constant rule. Emergency powers are the sharp case:
contingent quota/cap relaxation in the bad state, and who declares
the state.

The state space is abstract finite `S` with supplied state prices,
the Stage 1197 form; the Stage 427 canonical state type does not
compose with the Stage 1230 constitution type, so the
nonanticipation precedent is carried as its own quantified leg and
the dated realised rule is proved nonanticipating directly. This
choice is flagged, per the design. The declaring coalition is
typed over the holder set: state declaration is an evidence act,
priced like one (Stages 1220/1221).

**Supplied:** the state space and state prices, the contingent
rule menu, the declaration process and declaring coalitions, the
objective at which contingency is valued, the ballot, and the
weights. **Derived:** ex ante amendment validity and version
accounting, nonanticipation, the contingency value comparison and
its incompleteness interval, emergency relaxation arithmetic,
declaration gate costs, and the capture conditions in contingent
form.

**Results.**

* `contingent_rule_validity`: a contingent constitution is amended
  ex ante exactly when the amending coalition is decisive at the
  base amendment quota — state by state, the Stage 1230 `Amends`
  form with the realised constitution as target; the realised
  rule at date `t` is `rule (σ t)` with version accounting; the
  dated rule is nonanticipating (agreement of declared states up
  to `t` gives agreement of realised constitutions up to `t`),
  with Stage 427 `closed_nonanticipating` carried in its own
  form; a blocking minority at the amendment quota vetoes the
  ex ante amendment by its complement (Stage 1230
  `entrenchment_binds`).
* `value_of_contingency`: at a supplied objective `u`, a
  contingent constitution that is statewise optimal weakly
  dominates every constant constitution at every non-negative
  state prices, strictly when the optimal rule differs from the
  constant at a state of positive price; the contingent payoff
  is a Stage 1197 claim, priced by portfolio cost when spanned
  (`span_characterisation`), and is the Stage 1222 `rightPrice`
  of a full-share right on it. Under incompleteness the value is
  an interval, not a point: perturbations pricing every traded
  claim at zero leave traded prices unchanged, and the exhibited
  untraded low-state payoff is priced `1 / 2` versus `1 / 4` at
  two positive state prices (`state_prices_not_unique_incomplete`).
* `emergency_powers_form`: contingent relaxation is decisive-
  coalition arithmetic per state — a coalition decisive at the
  bad-state quota but not the good-state quota is exactly one
  whose weight lies in the band between the two quota thresholds
  (Stage 1229 blocking characterisation carried); cap relaxation
  opens a non-empty band of caps; an emergency rule whose bad
  state is declared at every date never sunsets — the realised
  constitution is the bad-state constitution at every date, and
  the beneficiary sitting in the declaring coalition is named;
  a sunset (good state declared from some date on) restores the
  good-state constitution from that date; the priced phase-in
  precedent is Stage 835 `phase_in`.
* `state_declaration_is_evidence`: declaring the state inherits
  the Wave 8 gate costs per state — the attestation floor bounds
  false-declaration error below at every attester count (Stage
  1221 `attestation_floor`), bribing a declaring quorum costs at
  least quorum times reward-plus-slash and any larger budget
  funds a profitable bribe (Stage 1221 `bribery_bound`), and
  deterring false declaration by audit costs exactly the Stage
  1220 threshold, below which someone cheats with scalable
  profit. A declaring coalition that is not decisive at the
  amendment quota is blocked by its complement.
* `contingent_capture_avoidance`: contingency selects the regime
  per declared state — a contingent low rule equal to the grant
  rule in every state realises the grant rule at every date, and
  pro rata in the declared state realises pro rata at every date
  that state is declared. The share dynamics themselves are
  Stage 1228's, carried in exact form: under the grant-floor
  conditions the retaken vote is the grant rule at every date
  and capture never occurs (`grant_floor_protects_rule`); once
  the most patient type crosses one half, the vote is pro rata
  forever and its share tends to one (`eventual_rule_capture`).
  Contingency is a weapon both ways: it chooses which of the two
  regimes the declared state invokes, it does not change the
  dynamics inside either.
* `constant_regression`: a constant contingent constitution
  recovers the Stage 1230 constitution at every state and date,
  with the Stage 1230 amendment form; a one-state space is
  constant; a spanned contingent payoff has a point value —
  every state-price perturbation pricing traded claims at zero
  leaves its price unchanged.

* `contingency_not_commitment` (NEGATIVE): exhibited contingent
  constitution, validly amended ex ante by the weight-`3 / 5`
  holder alone at amendment quota `1 / 2`, whose realised
  bad-state rule — declared by that same holder — lowers the
  quota to `1 / 2` so the holder decides alone and the minority
  cannot block, while at the good-state quota `2 / 3` the holder
  cannot decide and the minority blocks. Contingency without
  entrenchment of the declaration process is discretion with
  extra steps.
* `unspanned_governance_risk` (NEGATIVE): a governance payoff
  that differs across states of equal aggregate output is outside
  the span of linear claims, with signed residual exactly the
  shortfall (Stage 1197 `unspanned_wage_risk` form), and its
  exhibited price is the `1 / 2` versus `1 / 4` interval:
  contingent rules allocate uninsurable political risk to named
  holders, and no state price prices it uniquely.

**Built on.** `ComputeConstitutionalAmendments` (Stage 1230:
`Constitution`, `Amendment`, `Amends`, `entrenchment_binds`, and
through it Stage 1229 `Blocking`/`blocking_characterisation`,
Stage 1228 `grant_floor_protects_rule`/`eventual_rule_capture`,
Stage 1220 `deterrence_budget_exact`/
`short_budget_someone_cheats`, Stage 1221 `attestation_floor`/
`bribery_bound`, Stage 835 `phase_in`);
`StateContingentComputeClaims` (Stage 1197: `Claim`, `priceOf`,
`Span`, `span_characterisation`, `unspanned_wage_risk`,
`state_prices_not_unique_incomplete`);
`ContingentComputePaymentRights` (Stage 1222: `PaymentRight`,
`rightPrice`); `RepeatedComputeIssuanceVoting` (Stage 1227:
`lamAt` form for the contingent low rule); `VotingPower` (Stage
1081: `weight`, `Decisive`); `UncertainRun` (Stage 427:
`closed_nonanticipating`).

**Status: PARTIAL.** The contingent constitution is a typed,
amendable, priced object with proved validity, nonanticipation,
value comparison and declaration costs. The state space, state
prices, declaration process and objective are supplied; truth of
the declared state is not claimed (the floor and bribery legs
price its failure); there is no general contingent-rule
equilibrium — who proposes the contingent menu, and whether the
ex ante vote selects the statewise-optimal rule, are supplied,
not modelled. Solvency quantifiers for contingent rules
(pathwise/expected/law, Stage 1192) are not restated: the value
comparison is at state prices, and the three quantifiers remain
distinct.

**Not claimed.** That contingency is commitment (the first
NEGATIVE is exactly its failure); that emergency relaxation is
legitimate or illegitimate; that the declared state is the true
state; that state prices are unique or that unspanned governance
risk can be hedged; identity uniqueness behind the declaring
coalition.
-/

namespace StateContingentComputeGovernance

open Finset Filter Topology

variable {S ι J : Type*} [Fintype S] [Fintype ι] [DecidableEq ι]
  [Fintype J]

/-- A contingent constitution: a Stage 1230 constitution per state,
the coalition that declares each state, and a version number.
Chosen ex ante; the declaring coalition is typed over the holders
because state declaration is an evidence act. -/
structure ContingentConstitution (S ι : Type*) where
  rule : S → ComputeConstitutionalAmendments.Constitution
  declaredBy : S → Finset ι
  version : ℕ

/-- The contingent issuance low rule at a state: the Stage 1227
ballot low rule of the realised constitution. -/
def contingentLam (c : ContingentConstitution S ι) (s : S) : ℝ :=
  (c.rule s).lo

/-- The realised constitution path under a declared-state path
`σ`: at date `t` the constitution of the state declared at `t`. -/
def datedRule (c : ContingentConstitution S ι) (σ : ℕ → S) (t : ℕ) :
    ComputeConstitutionalAmendments.Constitution :=
  c.rule (σ t)

omit [Fintype S] in
/-- **Contingent rule validity and nonanticipation.** Ex ante
amendment state by state is exactly decisiveness at the base
amendment quota; the realised rule and its version are accounted
at every date; the dated rule depends only on states declared up
to that date, with Stage 427 `closed_nonanticipating` carried;
a blocking minority vetoes the ex ante amendment. -/
theorem contingent_rule_validity [Nonempty S]
    (c0 : ComputeConstitutionalAmendments.Constitution)
    (c : ContingentConstitution S ι) (w : ι → ℝ)
    (hw : ∀ i, 0 ≤ w i) (T : Finset ι) :
    (∀ d : ℕ,
      (∀ s, ComputeConstitutionalAmendments.Amends w c0
          ⟨fun _ => c.rule s, d, true⟩ T)
        ↔ VotingPower.Decisive w c0.amendQuota T) ∧
    ((∀ s, (c.rule s).version = c.version) →
      ∀ (σ : ℕ → S) (t : ℕ),
        datedRule c σ t = c.rule (σ t) ∧
        (datedRule c σ t).version = c.version ∧
        contingentLam c (σ t) = (datedRule c σ t).lo) ∧
    (∀ (σ σ' : ℕ → S) (t : ℕ), (∀ k, k ≤ t → σ k = σ' k) →
      ∀ k, k ≤ t → datedRule c σ k = datedRule c σ' k) ∧
    (∀ {H J' Sh : Type*} [Fintype H] [Fintype J'] [Fintype Sh]
        [Nonempty H] {N : J' → ℝ} (hN : ∀ j, 0 < N j)
        (P : CanonicalState.State H J' N → Sh →
          CanonicalState.Inputs H J' Sh)
        (ω ω' : ℕ → Sh)
        (s0 : CanonicalState.State H J' N) (t : ℕ),
        (∀ k, k < t → ω k = ω' k) →
        UncertainRun.closedRun (H := H) (J := J') (S := Sh) (N := N)
            hN P ω s0 t
          = UncertainRun.closedRun (H := H) (J := J') (S := Sh)
              (N := N) hN P ω' s0 t) ∧
    (∀ (B : Finset ι),
      ComputeGovernanceCoalitions.Blocking w c0.amendQuota B →
      ¬ ∀ s, ComputeConstitutionalAmendments.Amends w c0
          ⟨fun _ => c.rule s, 0, true⟩ Bᶜ) := by
  obtain ⟨s0⟩ : Nonempty S := inferInstance
  refine ⟨fun d => ⟨fun h => ?_, fun h s => ?_⟩, fun hvers σ t =>
      ⟨rfl, hvers (σ t), rfl⟩,
    fun σ σ' _t h k hk => by rw [datedRule, datedRule, h k hk],
    by
      intro H J' Sh _ _ _ _ N hN P ω ω' s0' t h
      exact UncertainRun.closed_nonanticipating hN P ω ω' s0' t h,
    fun B hblock h => ?_⟩
  · have hs := h s0
    unfold ComputeConstitutionalAmendments.Amends at hs
    simpa using hs
  · unfold ComputeConstitutionalAmendments.Amends
    simpa using h
  · exact ((ComputeConstitutionalAmendments.entrenchment_binds
      (ι := ι) hw).2.1 c0 ⟨fun _ => c.rule s0, 0, true⟩ B hblock
      rfl).1 (h s0)

omit [Fintype ι] [DecidableEq ι] in
/-- **The value of contingency.** A statewise-optimal contingent
constitution weakly dominates every constant constitution at
non-negative state prices, strictly at a positive-price state
where the optimal rule differs; its payoff is a Stage 1197 claim,
priced by portfolio cost when spanned and equal to the Stage 1222
full-share right price; under incompleteness the value is an
interval, exhibited at `1 / 2` versus `1 / 4`. -/
theorem value_of_contingency
    (u : S → ComputeConstitutionalAmendments.Constitution → ℝ)
    (c : ContingentConstitution S ι) (ψ : S → ℝ)
    (hψ : ∀ s, 0 ≤ ψ s)
    (hopt : ∀ s k, u s k ≤ u s (c.rule s)) (i0 : ι) :
    (∀ k : ComputeConstitutionalAmendments.Constitution,
      StateContingentComputeClaims.priceOf ψ (fun s => u s k)
        ≤ StateContingentComputeClaims.priceOf ψ
            (fun s => u s (c.rule s))) ∧
    (∀ (k : ComputeConstitutionalAmendments.Constitution) (s0 : S),
      0 < ψ s0 → u s0 k < u s0 (c.rule s0) →
      StateContingentComputeClaims.priceOf ψ (fun s => u s k)
        < StateContingentComputeClaims.priceOf ψ
            (fun s => u s (c.rule s))) ∧
    (∀ (d : J → StateContingentComputeClaims.Claim S),
      (fun s => u s (c.rule s))
          ∈ StateContingentComputeClaims.Span d →
      ∃ θ : J → ℝ,
        (∀ s, u s (c.rule s)
          = IncompleteNegishi.pay d θ s) ∧
        StateContingentComputeClaims.priceOf ψ
            (fun s => u s (c.rule s))
          = ∑ j, StateContingentComputeClaims.priceOf ψ (d j)
              * θ j) ∧
    ContingentComputePaymentRights.rightPrice ψ
        ⟨i0, 1, fun s => u s (c.rule s)⟩
      = StateContingentComputeClaims.priceOf ψ
          (fun s => u s (c.rule s)) ∧
    (∀ (d : J → StateContingentComputeClaims.Claim S) (η : S → ℝ),
      (∀ j, StateContingentComputeClaims.priceOf η (d j) = 0) →
      ∀ j, StateContingentComputeClaims.priceOf
          (fun s => ψ s + η s) (d j)
        = StateContingentComputeClaims.priceOf ψ (d j)) ∧
    StateContingentComputeClaims.priceOf
        (fun _ => (1 / 2 : ℝ) : Fin 2 → ℝ)
        (fun s => if s = (0 : Fin 2) then (1 : ℝ) else 0 :
          StateContingentComputeClaims.Claim (Fin 2)) = 1 / 2 ∧
    StateContingentComputeClaims.priceOf
        (fun s => if s = (0 : Fin 2) then (1 / 4 : ℝ) else 3 / 4)
        (fun s => if s = (0 : Fin 2) then (1 : ℝ) else 0 :
          StateContingentComputeClaims.Claim (Fin 2)) = 1 / 4 := by
  have hdiff : ∀ k : ComputeConstitutionalAmendments.Constitution,
      StateContingentComputeClaims.priceOf ψ
          (fun s => u s (c.rule s))
        - StateContingentComputeClaims.priceOf ψ (fun s => u s k)
      = ∑ s, ψ s * (u s (c.rule s) - u s k) := by
    intro k
    unfold StateContingentComputeClaims.priceOf
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun s _ => by ring
  have hnn : ∀ (k : ComputeConstitutionalAmendments.Constitution)
      (s : S), 0 ≤ ψ s * (u s (c.rule s) - u s k) :=
    fun k s => mul_nonneg (hψ s) (sub_nonneg.2 (hopt s k))
  have hinc := StateContingentComputeClaims.state_prices_not_unique_incomplete (S := S) (J := J)
  refine ⟨fun k => by
      have hsum : 0 ≤ ∑ s, ψ s * (u s (c.rule s) - u s k) :=
        Finset.sum_nonneg fun s _ => hnn k s
      linarith [hdiff k],
    fun k s0 hψ0 hlt => by
      have hsingle : ψ s0 * (u s0 (c.rule s0) - u s0 k)
          ≤ ∑ s, ψ s * (u s (c.rule s) - u s k) :=
        Finset.single_le_sum
          (f := fun s => ψ s * (u s (c.rule s) - u s k))
          (fun s _ => hnn k s) (Finset.mem_univ s0)
      have hpos : 0 < ψ s0 * (u s0 (c.rule s0) - u s0 k) :=
        mul_pos hψ0 (sub_pos.2 hlt)
      linarith [hdiff k],
    fun d hspan => ?_, ?_, fun d η hη j => hinc.1 d ψ η hη j,
    hinc.2.2.2.2.2.2.1, hinc.2.2.2.2.2.2.2⟩
  · obtain ⟨θ, hθ⟩ := (StateContingentComputeClaims.span_characterisation (S := S) (J := J) d
      (fun s => u s (c.rule s))).1.1 hspan
    refine ⟨θ, hθ, ?_⟩
    have heq : (fun s => u s (c.rule s))
        = fun s => IncompleteNegishi.pay d θ s := funext hθ
    rw [heq]
    exact (StateContingentComputeClaims.span_characterisation
      (S := S) (J := J) d
      (fun s => u s (c.rule s))).2.2.1 ψ θ
  · unfold ContingentComputePaymentRights.rightPrice
      ContingentComputePaymentRights.rightClaim
    simp

omit [Fintype S] in
/-- **Emergency powers.** Relaxation is decisive-coalition
arithmetic per state: decisive at the bad-state quota but not the
good-state quota exactly when coalition weight lies in the band
between the quota thresholds; blocking is characterised at the
bad-state quota; cap relaxation opens a non-empty cap band; a bad
state declared at every date never sunsets, with the beneficiary
in the declaring coalition named; a sunset restores the
good-state constitution; the priced phase-in is Stage 835. -/
theorem emergency_powers_form
    (c : ContingentConstitution S ι) (w : ι → ℝ)
    (hw : ∀ i, 0 ≤ w i) (b g : S) (T : Finset ι) :
    ((VotingPower.Decisive w (c.rule b).quota T ∧
        ¬ VotingPower.Decisive w (c.rule g).quota T)
      ↔ (c.rule b).quota * VotingPower.weight w Finset.univ
          < VotingPower.weight w T ∧
        VotingPower.weight w T
          ≤ (c.rule g).quota * VotingPower.weight w Finset.univ) ∧
    (∀ B : Finset ι,
      ComputeGovernanceCoalitions.Blocking w (c.rule b).quota B
        ↔ (1 - (c.rule b).quota)
            * VotingPower.weight w Finset.univ
          ≤ VotingPower.weight w B) ∧
    ((c.rule g).voteCap < (c.rule b).voteCap →
      ∃ κ : ℝ, (c.rule g).voteCap < κ ∧ κ < (c.rule b).voteCap) ∧
    (∀ σ : ℕ → S, (∀ t, σ t = b) →
      ∀ t, datedRule c σ t = c.rule b ∧
        (datedRule c σ t).quota = (c.rule b).quota) ∧
    (∀ i : ι, i ∈ c.declaredBy b →
      ∀ σ : ℕ → S, (∀ t, σ t = b) →
        i ∈ c.declaredBy (σ 0) ∧
        ∀ t, datedRule c σ t = c.rule b) ∧
    (∀ (σ : ℕ → S) (T0 : ℕ), (∀ t, T0 ≤ t → σ t = g) →
      ∀ t, T0 ≤ t → datedRule c σ t = c.rule g ∧
        (datedRule c σ t).quota = (c.rule g).quota) ∧
    (∀ (L0 L1 Tv : ℝ) (t0 k : ℕ), 0 ≤ L0 → L0 < L1 →
      (ConstitutionTransition.coversTV
          (ConstitutionTransition.Lb t0 L0 L1)
          (ConstitutionTransition.Cp t0 k L0 L1) Tv
        ↔ (k : ℝ) * (L1 - L0) ≤ Tv)) := by
  refine ⟨⟨fun h => ⟨h.1, le_of_not_gt h.2⟩,
      fun h => ⟨h.1, not_lt.2 h.2⟩⟩,
    fun B => (ComputeGovernanceCoalitions.blocking_characterisation (w := w) hw
      (q := (c.rule b).quota) (S := B)).1,
    fun hcap => exists_between hcap,
    fun σ hσ t => by rw [datedRule, hσ t]; exact ⟨rfl, rfl⟩,
    fun i hi σ hσ => ⟨by rw [hσ 0]; exact hi,
      fun t => by rw [datedRule, hσ t]⟩,
    fun σ T0 hσ t ht => by
      rw [datedRule, hσ t ht]; exact ⟨rfl, rfl⟩,
    fun L0 L1 Tv t0 k hL0 hL =>
      ConstitutionTransition.phase_in (L0 := L0) (L1 := L1)
        (T := Tv) t0 k hL0 hL⟩

omit [Fintype S] in
/-- **State declaration is evidence.** False declaration inherits
the attestation floor at every attester count, the bribery bound
for a declaring quorum and its converse, and the exact audit
deterrence threshold with scalable cheating below it. A declaring
coalition not decisive at the amendment quota is blocked by its
complement. Contingent governance inherits the Wave 8 gate costs
per state. -/
theorem state_declaration_is_evidence
    (c : ContingentConstitution S ι) (w : ι → ℝ) :
    (∀ {A Ω : Type*} [Fintype A] [DecidableEq Ω]
        (r : ComputeCommonModeAttestationEquilibrium.AttestationRegime A),
        r.commonMode ≤ 1 → 0 ≤ r.indepErr → r.indepErr < 1 →
        ∀ (μ : Ω → ℝ), (∀ ω, 0 ≤ μ ω) →
        ∀ {shock wrong : Finset Ω}, shock ⊆ wrong →
        (∀ n : ℕ, r.commonMode
          ≤ ComputeCommonModeAttestationEquilibrium.jointError r n) ∧
        Tendsto (fun n : ℕ =>
            ComputeCommonModeAttestationEquilibrium.jointError r n)
          atTop (𝓝 r.commonMode)) ∧
    (∀ {A : Type*} [Fintype A]
        (r : ComputeCommonModeAttestationEquilibrium.AttestationRegime A),
        -r.slash < r.reward → ∀ (θ : Bool) (prof : A → Bool),
        (AdversarialEvidenceGE.liars prof θ).card = r.k →
        1 ≤ r.k → 2 ≤ r.k → r.k + 1 ≤ Fintype.card A →
        ∀ (ρ D_b cst : ℝ) (m : ℕ),
        ρ * r.slash * m ≤ D_b + cst →
        (∀ b : A → ℝ,
          (∀ a ∈ AdversarialEvidenceGE.liars prof θ,
            ChallengeRound.pay' r.reward r.slash r.gain
                (CoalitionChallenge.fin r.k (fun _ : A => θ) θ)
                (fun _ : A => θ) a
              ≤ ChallengeRound.pay' r.reward r.slash r.gain
                  (CoalitionChallenge.fin r.k prof θ) prof a
                + b a) →
          (r.k : ℝ) * (r.reward + r.slash)
            ≤ ∑ a ∈ AdversarialEvidenceGE.liars prof θ, b a) ∧
        (∀ B : ℝ, (r.k : ℝ) * (r.reward + r.slash) < B →
          ∃ b : A → ℝ, (∀ a, 0 ≤ b a) ∧
            (∑ a ∈ AdversarialEvidenceGE.liars prof θ, b a < B) ∧
            ∀ a ∈ AdversarialEvidenceGE.liars prof θ,
              ChallengeRound.pay' r.reward r.slash r.gain
                  (CoalitionChallenge.fin r.k (fun _ : A => θ) θ)
                  (fun _ : A => θ) a
                < ChallengeRound.pay' r.reward r.slash r.gain
                    (CoalitionChallenge.fin r.k prof θ) prof a
                  + b a)) ∧
    (∀ (m : ComputeAuditBudgetEquilibrium.AuditMarket ι),
      0 < m.penalty → (∀ i, 0 ≤ m.gain i) → 0 ≤ m.unitCost →
      (ComputeAuditBudgetEquilibrium.auditSpend m
          (ComputeAuditBudgetEquilibrium.requiredAudit m)
        ≤ m.budget ↔
        m.unitCost * (∑ i, m.gain i) / m.penalty ≤ m.budget)) ∧
    (∀ (m : ComputeAuditBudgetEquilibrium.AuditMarket ι),
      0 < m.penalty → 0 < m.unitCost →
      ∀ (a : ι → ℝ),
      ComputeAuditBudgetEquilibrium.auditSpend m a ≤ m.budget →
      m.budget < m.unitCost * (∑ i, m.gain i) / m.penalty →
      ∃ i, a i
          < ComputeAuditBudgetEquilibrium.requiredAudit m i ∧
        0 < m.gain i - a i * m.penalty ∧
        ∀ bound : ℝ, ∃ n : ℕ,
          bound < n * (m.gain i - a i * m.penalty)) ∧
    (∀ s : S,
      ¬ VotingPower.Decisive w (c.rule s).amendQuota
          (c.declaredBy s) →
      ComputeGovernanceCoalitions.Blocking w
        (c.rule s).amendQuota (c.declaredBy s)ᶜ) := by
  refine ⟨by
      intro A Ω _ _ r hc1 he0 he1 μ hμ shock wrong hsub
      have h := ComputeCommonModeAttestationEquilibrium.attestation_floor (A := A) (Ω := Ω) r hc1 he0 he1 μ hμ
        hsub
      exact ⟨h.1, h.2.1⟩,
    by
      intro A _ r hRS θ prof hcard hk1 hk2 hkn ρ D_b cst m hnoch
      have h := ComputeCommonModeAttestationEquilibrium.bribery_bound (A := A) r hRS θ prof hcard hk1 hk2 hkn
        ρ D_b cst m hnoch
      exact ⟨h.1, h.2.1⟩,
    fun m hF hg hc =>
      (ComputeAuditBudgetEquilibrium.deterrence_budget_exact
        (ι := ι) m hF hg hc).1,
    fun m hF hc a hplan hshort =>
      (ComputeAuditBudgetEquilibrium.short_budget_someone_cheats (ι := ι) m hF hc a hplan
        hshort).1,
    fun s hdec => by
      unfold ComputeGovernanceCoalitions.Blocking
      simpa using hdec⟩

omit [Fintype S] [DecidableEq ι] in
/-- **Contingent capture avoidance, and its converse.**
Contingency selects the regime per declared state: grant rule in
every state realises the grant rule at every date, pro rata in the
declared state realises pro rata whenever that state is declared.
Inside each regime the dynamics are Stage 1228's, carried exact:
the grant floor protects the rule and capture never occurs under
its conditions; crossing one half makes the vote pro rata forever
with share tending to one. -/
theorem contingent_capture_avoidance [Nonempty ι]
    (c : ContingentConstitution S ι) :
    (∀ (lo : ℝ), (∀ s, contingentLam c s = lo) →
      ∀ (σ : ℕ → S) (t : ℕ), (datedRule c σ t).lo = lo) ∧
    (∀ (b : S), contingentLam c b = 1 →
      ∀ (σ : ℕ → S) (t : ℕ), σ t = b →
        (datedRule c σ t).lo = 1) ∧
    (∀ (p : UnequalPatienceComputeVoting.PatienceVote ι),
      0 ≤ p.γ → 0 ≤ p.lo → p.lo ≤ 1 → (∀ i, 0 < p.β i) →
      VotedOwnership.Simplex p.x0 →
      ∀ {i : ι}, 0 < p.x0 i →
      (∀ j, j ≠ i → p.β j < p.β i) →
      (∀ T, 1 / 2 <
          RepeatedComputeIssuanceVoting.votePath
            (UnequalPatienceComputeVoting.toRepeated p) T i →
        (∀ t, T ≤ t →
          RepeatedComputeIssuanceVoting.lamAt
              (UnequalPatienceComputeVoting.toRepeated p) t = 1 ∧
          1 / 2 < RepeatedComputeIssuanceVoting.votePath
              (UnequalPatienceComputeVoting.toRepeated p) t i) ∧
        Tendsto (fun t =>
          RepeatedComputeIssuanceVoting.votePath
            (UnequalPatienceComputeVoting.toRepeated p) t i)
          atTop (𝓝 1) ∧
        ∀ j, j ≠ i → Tendsto (fun t =>
          RepeatedComputeIssuanceVoting.votePath
            (UnequalPatienceComputeVoting.toRepeated p) t j)
          atTop (𝓝 0)) ∧
      (1 / 2 < p.x0 i → ∀ t,
        RepeatedComputeIssuanceVoting.lamAt
          (UnequalPatienceComputeVoting.toRepeated p) t = 1)) ∧
    (∀ [DecidableEq ι]
        (p : UnequalPatienceComputeVoting.PatienceVote ι),
      0 ≤ p.γ → 0 ≤ p.lo → p.lo ≤ 1 → (∀ i, 0 < p.β i) →
      VotedOwnership.Simplex p.x0 →
      ∀ {i : ι}, 3 ≤ Fintype.card ι →
      (∀ j, j ≠ i → (Fintype.card ι : ℝ) * p.β j ≤ p.β i) →
      (Fintype.card ι : ℝ) * (1 + p.γ)
        < 2 * ((Fintype.card ι : ℝ) - 1) * (1 - p.lo) * p.γ →
      ((∀ j, j ≠ i → p.x0 j < 1 / (Fintype.card ι : ℝ)) ∧
        p.x0 i < 1 / 2) →
      (∀ t, RepeatedComputeIssuanceVoting.lamAt
          (UnequalPatienceComputeVoting.toRepeated p) t = p.lo ∧
        (∀ j, j ≠ i →
          RepeatedComputeIssuanceVoting.votePath
              (UnequalPatienceComputeVoting.toRepeated p) t j
            < 1 / (Fintype.card ι : ℝ)) ∧
        RepeatedComputeIssuanceVoting.votePath
            (UnequalPatienceComputeVoting.toRepeated p) t i
          < 1 / 2 ∧
        1 / (Fintype.card ι : ℝ) <
          RepeatedComputeIssuanceVoting.votePath
            (UnequalPatienceComputeVoting.toRepeated p) t i) ∧
      (∀ t j, (1 - p.lo) * p.γ / (Fintype.card ι : ℝ)
          / (1 + p.γ) ≤
        RepeatedComputeIssuanceVoting.votePath
          (UnequalPatienceComputeVoting.toRepeated p) (t + 1) j) ∧
      ¬ ∃ T, ∀ t, T ≤ t →
        RepeatedComputeIssuanceVoting.lamAt
          (UnequalPatienceComputeVoting.toRepeated p) t = 1) := by
  refine ⟨fun lo hlo σ t => hlo (σ t),
    fun b hb σ t hσ => by rw [datedRule, hσ]; exact hb,
    by
      intro p hγ hlo0 hlo1 hβ hx0 i hi0 hmax
      exact UnequalPatienceComputeVoting.eventual_rule_capture
        (I := ι) p hγ hlo0 hlo1 hβ hx0 hi0 hmax,
    by
      intro _ p hγ hlo0 hlo1 hβ hx0 i hcard hspread hthresh
        hregion0
      exact UnequalPatienceComputeVoting.grant_floor_protects_rule (I := ι) p hγ hlo0 hlo1 hβ
        hx0 hcard hspread hthresh hregion0⟩

omit [DecidableEq ι] in
/-- **Constant regression.** A constant contingent constitution
recovers the Stage 1230 constitution at every state and date with
its amendment form; a one-state space is constant; a spanned
contingent payoff has a point value, unchanged by every
state-price perturbation pricing traded claims at zero. -/
theorem constant_regression
    (c : ContingentConstitution S ι)
    (k : ComputeConstitutionalAmendments.Constitution)
    (hconst : c.rule = fun _ => k) :
    (∀ s, c.rule s = k ∧ contingentLam c s = k.lo) ∧
    (∀ (σ : ℕ → S) (t : ℕ), datedRule c σ t = k) ∧
    (∀ (w : ι → ℝ)
        (a : ComputeConstitutionalAmendments.Amendment)
        (T : Finset ι),
      ComputeConstitutionalAmendments.Amends w k a T ↔
        VotingPower.Decisive w
          (if a.entrenched then k.amendQuota else k.quota) T) ∧
    (∀ (c' : ContingentConstitution (Fin 1) ι) (s : Fin 1),
      c'.rule s = c'.rule 0) ∧
    (∀ (d : J → StateContingentComputeClaims.Claim S)
        (x : StateContingentComputeClaims.Claim S),
      x ∈ StateContingentComputeClaims.Span d →
      ∀ (ψ η : S → ℝ),
      (∀ j, StateContingentComputeClaims.priceOf η (d j) = 0) →
      StateContingentComputeClaims.priceOf
          (fun s => ψ s + η s) x
        = StateContingentComputeClaims.priceOf ψ x) := by
  refine ⟨fun s => ⟨by rw [hconst], by simp [contingentLam, hconst]⟩,
    fun σ t => by rw [datedRule, hconst],
    fun w a T =>
      ((ComputeConstitutionalAmendments.amendment_validity.{u_2, 0, 0}
        (ι := ι)).2.1 w k a T).1,
    fun c' s => by
      have hs : s = 0 := Subsingleton.elim s 0
      rw [hs],
    fun d x hx ψ η hη => ?_⟩
  obtain ⟨θ, hθ⟩ := (StateContingentComputeClaims.span_characterisation (S := S) (J := J) d x).1.1 hx
  have heq : x = fun s => IncompleteNegishi.pay d θ s :=
    funext hθ
  have hinc := StateContingentComputeClaims.state_prices_not_unique_incomplete (S := S) (J := J)
  rw [heq,
    (StateContingentComputeClaims.span_characterisation
      (S := S) (J := J) d x).2.2.1 (fun s => ψ s + η s) θ,
    (StateContingentComputeClaims.span_characterisation
      (S := S) (J := J) d x).2.2.1 ψ θ]
  exact Finset.sum_congr rfl fun j _ => by
    rw [hinc.1 d ψ η hη j]

/-- **NEGATIVE: contingency is not commitment.** Exhibited
contingent constitution, validly amended ex ante by the
weight-`3 / 5` holder alone at amendment quota `1 / 2`, whose
bad-state rule is declared by that same holder and lowers the
quota to `1 / 2`: the holder decides alone in the bad state and
the minority cannot block, while at the good-state quota `2 / 3`
the holder cannot decide and the minority blocks. The realised
bad-state rule is exactly what the decisive holder would have
chosen ex post against the minority. -/
theorem contingency_not_commitment :
    ∃ c : ContingentConstitution (Fin 2) (Fin 3),
      ∃ c0 : ComputeConstitutionalAmendments.Constitution,
      (∀ s, ComputeConstitutionalAmendments.Amends
          ![3 / 5, 1 / 5, 1 / 5] c0
          ⟨fun _ => c.rule s, 0, true⟩ {0}) ∧
      c.version = c0.version + 1 ∧
      c.declaredBy 1 = {0} ∧
      (c.rule 0).quota = 2 / 3 ∧
      (c.rule 1).quota = 1 / 2 ∧
      VotingPower.Decisive ![3 / 5, 1 / 5, 1 / 5]
        (c.rule 1).quota {0} ∧
      ¬ VotingPower.Decisive ![3 / 5, 1 / 5, 1 / 5]
          (c.rule 0).quota {0} ∧
      ¬ ComputeGovernanceCoalitions.Blocking
          ![3 / 5, 1 / 5, 1 / 5] (c.rule 1).quota {0}ᶜ ∧
      ComputeGovernanceCoalitions.Blocking
        ![3 / 5, 1 / 5, 1 / 5] (c.rule 0).quota {0}ᶜ ∧
      (∀ σ : ℕ → Fin 2, (∀ t, σ t = 1) →
        ∀ t, datedRule c σ t = c.rule 1 ∧
          (datedRule c σ t).quota = 1 / 2) := by
  have hdec_bad : VotingPower.Decisive ![3 / 5, 1 / 5, 1 / 5]
      (1 / 2) {0} := by
    unfold VotingPower.Decisive VotingPower.weight
    norm_num [Fin.sum_univ_three]
  have hdec_good : ¬ VotingPower.Decisive ![3 / 5, 1 / 5, 1 / 5]
      (2 / 3) {0} := by
    unfold VotingPower.Decisive VotingPower.weight
    norm_num [Fin.sum_univ_three]
  refine ⟨⟨![⟨0, 2 / 3, 2 / 3, 1 / 3, 1, 2, 1, 1⟩,
        ⟨0, 1 / 2, 1 / 2, 1, 0, 1, 0, 1⟩],
      ![{1, 2}, {0}], 1⟩,
    ⟨0, 1 / 2, 1 / 2, 1, 1, 2, 1, 0⟩,
    fun s => by
      simpa [ComputeConstitutionalAmendments.Amends] using hdec_bad,
    rfl, by simp, by simp, by simp,
    by simpa using hdec_bad, by simpa using hdec_good, ?_, ?_,
    fun σ hσ t => ⟨by rw [datedRule, hσ t], by
      rw [datedRule, hσ t]; simp⟩⟩
  · simpa [ComputeGovernanceCoalitions.Blocking] using
      not_not_intro hdec_bad
  · simpa [ComputeGovernanceCoalitions.Blocking] using hdec_good

/-- **NEGATIVE: unspanned governance risk.** A governance payoff
differing across states of equal aggregate output is outside the
span of linear claims, with signed residual exactly the
shortfall; its exhibited price is the `1 / 2` versus `1 / 4`
interval. Contingent rules allocate uninsurable political risk to
named holders. -/
theorem unspanned_governance_risk
    (β : J → ℝ) (Y w : S → ℝ) (F : ℝ)
    {s₁ s₂ : S} (hY : Y s₁ = Y s₂) (hw₁ : w s₁ < F)
    (hw₂ : F ≤ w s₂) (μ : S → ℝ) :
    StateContingentComputeClaims.wageClaim w F ∉
        StateContingentComputeClaims.Span
          (fun j s => β j * Y s) ∧
    (∀ x ∈ StateContingentComputeClaims.Span
        (fun j s => β j * Y s),
      x s₁ = x s₂ ∧
      (StateContingentComputeClaims.wageClaim w F s₁ - x s₁)
        + (x s₂ - StateContingentComputeClaims.wageClaim w F s₂)
        = F - w s₁ ∧
      0 < F - w s₁) ∧
    StateContingentComputeClaims.priceOf
        (fun _ => (1 / 2 : ℝ) : Fin 2 → ℝ)
        (fun s => if s = (0 : Fin 2) then (1 : ℝ) else 0 :
          StateContingentComputeClaims.Claim (Fin 2)) = 1 / 2 ∧
    StateContingentComputeClaims.priceOf
        (fun s => if s = (0 : Fin 2) then (1 / 4 : ℝ) else 3 / 4)
        (fun s => if s = (0 : Fin 2) then (1 : ℝ) else 0 :
          StateContingentComputeClaims.Claim (Fin 2)) = 1 / 4 := by
  have h := StateContingentComputeClaims.unspanned_wage_risk
    (S := S) (J := J) β Y w F hY hw₁ hw₂ μ
  have hinc := StateContingentComputeClaims.state_prices_not_unique_incomplete (S := S) (J := J)
  exact ⟨h.1, h.2.1, hinc.2.2.2.2.2.2.1, hinc.2.2.2.2.2.2.2⟩

#print axioms StateContingentComputeGovernance.ContingentConstitution
#print axioms StateContingentComputeGovernance.contingentLam
#print axioms StateContingentComputeGovernance.datedRule
#print axioms StateContingentComputeGovernance.contingent_rule_validity
#print axioms StateContingentComputeGovernance.value_of_contingency
#print axioms StateContingentComputeGovernance.emergency_powers_form
#print axioms StateContingentComputeGovernance.state_declaration_is_evidence
#print axioms StateContingentComputeGovernance.contingent_capture_avoidance
#print axioms StateContingentComputeGovernance.constant_regression
#print axioms StateContingentComputeGovernance.contingency_not_commitment
#print axioms StateContingentComputeGovernance.unspanned_governance_risk

end StateContingentComputeGovernance
