/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import EvidenceAdmission
import HeterogeneousIssuance
import LongRunOwnership
import AccessFinance
import EndogenousComputeSubscriptions
import VoluntaryComputeRiskPool
import ComputeOperatorEntryExit
import ReserveExit
import VotingPower
import ComputeGovernanceCoalitions
import ComputeConstitutionalAmendments
import ComputeCommonModeAttestationEquilibrium
import RiskAdjustedComputeEquityValuation
import DynamicOwnershipVoteCaps

/-!
# Participation and access governance (Stage 1233)

Earlier stages supplied the boundary of the system: the authorised
attester set `auth` (Stage 1062), the issuance access set (Stages
356/357), the rationing rule (Stage 1207), pool participation (Stage
1198), the operator active set (Stage 1157). This stage makes the
boundary itself a governance object: admission, exclusion, rationing
and exit are decisions taken by a decisive coalition at a stated
quota, with versioning in the Stage 1230 form, and their incidence
on shares, votes, receipts and reserves is derived from the proved
consequences already in the repo. Access is conversion power at the
boundary: whoever controls admission controls who can turn work into
ownership.

Three access margins are kept distinct throughout, and every theorem
states which margin moves: **attest** (whose reports count as
evidence, Stage 1062), **subscribe** (who may take up primary
issuance, Stages 356/357 and 1207), **operate** (who is in the
active operator set, Stage 1157). Conflating them is this stage's
cardinal error; a regime can open one margin and close another.

**Supplied:** the identity assignment (which identities exist and
who holds them — no stage proves a person cannot obtain two
identities, and this one does not either), the initial regime, the
quotas, the thresholds, admission preferences. **Derived:** the
admission decision form, exclusion incidence rates, trap permanence
under a blocking coalition, rationing entrenchment, compounded
exclusion across pool and subscription margins, exit pricing.

* `admission_decision_form` (attest margin): admission and exclusion
  are decisive-coalition decisions at the regime quota
  (`VotingPower.Decisive`, Stage 1081); applying one increments the
  version by exactly one and preserves the quota (Stage 1230 form);
  unauthorised reports are ignored before and after the change
  (Stage 1062 `unauthorised_ignored` at both authorised sets);
  admitting a dishonest attester re-opens the false-recognition
  channel (`false_recognised`: an on-time authorised quorum
  recognises any event, happened or not), while an honest quorum
  still certifies only truth (`honest_quorum_true`); and the Stage
  1221 common-mode floor reprices at the new attester count — joint
  error stays at or above the common-mode mass at every count, so
  widening `auth` never buys error below the floor.
* `exclusion_incidence` (subscribe margin): an excluded holder
  receives only the equal part each date (`excluded_step`); under
  pro-rata issuance (`σ = 0`) their share decays at least
  geometrically at rate `κ / (1 + g)` (`excluded_dilution`), while
  under a grant rule (`σ > 0`) it is floor-protected above the
  comparison sequence (`excluded_floor`, eventually above any
  target below `g σ c / (1 + g - lo / hi)`); full access recovers
  the ordinary post-issuance share (`full_access_prorata`); and vote
  weight follows share exactly — a singleton is decisive at quota
  `q` along the path exactly when its share exceeds `q`, so
  exclusion from subscription is, at the stated rate, eventual
  exclusion from governance.
* `access_trap_governed` (subscribe and operate margins): below the
  access threshold `θ` an excluded holder never re-qualifies by
  saving alone (`trapped`, with geometric decay `trapped_decay`);
  escape is possible exactly when the grant floor level exceeds `θ`
  (`escape`), otherwise the admission vote is the only exit — and a
  blocking coalition (Stage 1229 `Blocking`) makes the trap
  permanent, since its complement is not decisive and cannot pass
  admission. On the operate margin, entry is taken exactly when
  cumulative rent exceeds entry cost and entry is financeable
  (Stage 1157 `entry_threshold`), and the salvage/entry-cost gap
  leaves a hysteresis band in which the same rent is consistent
  with the operator active or inactive depending on history
  (`hysteresis_band`): the active set is path-dependent governance,
  not a price.
* `rationing_rule_governed` (subscribe margin): pro-rata and
  priority-to-existing-owners rationing both allocate exactly the
  cap, but a subscribing non-owner receives a positive allocation
  under pro-rata and zero under priority (Stage 1207
  `rationing_rule_incidence`); post-subscription shares are the
  Stage 356 simplex with positive share exactly for positive
  subscribers (`post_subscription_shares`). The priority rule is
  self-entrenching: at any quota below one, the owner coalition
  that imposes priority allocation is decisive at the resulting
  allocation weights, since it holds the whole cap — rationing
  chosen by owners reproduces owner decisiveness.
* `participation_margin` (subscribe margin, pool and primary
  issue joined): voluntary pool participation is exactly a premium
  bound (Stage 1198 `participation_iff_premium_bound`), and at a
  pooled premium the worst risks are excluded — they do not
  participate, though risk-rated premiums restore participation
  (`voluntary_pool_excludes_worst_risks`). Compounded exclusion is
  exhibited at stated parameters: the same holder is out of the
  pool at the pooled premium and rationed to zero under priority
  rationing, while pro-rata would allocate positively. The
  countervailing mechanism is fractional and pooled access: every
  positive saving subscribes a positive number of fractional units
  spending exactly itself (`fractional_access`), a whole-unit
  minimum above saving subscribes zero units
  (`whole_unit_excludes`), and pooled shares sum to one
  (`pooled_access`, Stage 1207 `fractional_access_leg`).
* `exit_rights_form` (exit margin): exit at NAV is honoured exactly
  when the reserve covers exits plus the loss share
  (`ReserveExit.honoured_iff`, with `guarantee`/`sharp` bounds in
  the base module); a short reserve gives stayers a run incentive
  (`run_incentive`) and a full run cannot be paid at NAV
  (`full_run_fails`). A lock-up amendment is a Stage 1230
  constitutional act — passed by a decisive coalition, version
  incremented — and it reprices shares without changing their
  value: positive equity value at state prices funds no spending
  at zero cash (Stage 1210 `value_not_liquidity`), so restricting
  exit converts value into illiquidity at unchanged prices.

* `access_control_is_control` (NEGATIVE): exhibited on three
  holders with equal weights `1 / 3`, quota `1 / 2`: shares are
  egalitarian, the Stage 1231 vote cap holds at `κ = 1 / 3`, no
  singleton is decisive — and the coalition `{0, 1}` is decisive,
  excludes holder `2` from both the attester set and the subscriber
  set by a versioned regime change, after which holder `2`'s
  reports cannot affect recognition at all and the remaining quorum
  recognises any on-time event. Formal decentralisation of votes
  with a centralised boundary.
* `exclusion_without_expropriation` (NEGATIVE): exclusion takes no
  shares and no cash — the excluded holder's share stays strictly
  positive at every date — yet under pro-rata issuance with saving
  at most the floor rate their share, and with it their vote
  weight, tends to zero, and eventually they are not decisive
  alone at any positive quota. Expropriation by dilution
  arithmetic, every step valid.

**Built on.** `EvidenceAdmission` (Stage 1062: `authYes`, `Admits`,
`unauthorised_ignored`, `honest_quorum_true`, `false_recognised`);
`HeterogeneousIssuance` (Stages 356/357: `path`, `excluded_step`,
`excluded_dilution`, `excluded_floor`, `excluded_floor_eventually`,
`full_access_prorata`, `path_pos_sum`); `LongRunOwnership`
(`above`, `pathA`, `trapped`, `trapped_decay`, `escape`);
`AccessFinance` (`whole_unit_excludes`, `fractional_access`,
`pooled_access`); `EndogenousComputeSubscriptions` (Stage 1207:
`rationing_rule_incidence`, `fractional_access_leg`,
`post_subscription_shares`); `VoluntaryComputeRiskPool` (Stage
1198: `Participates`, `participation_iff_premium_bound`,
`voluntary_pool_excludes_worst_risks`); `ComputeOperatorEntryExit`
(Stage 1157: `entry_threshold`, `hysteresis_band`); `ReserveExit`
(`Honoured`, `honoured_iff`, `run_incentive`, `full_run_fails`);
`VotingPower` (Stage 1081: `weight`, `Decisive`);
`ComputeGovernanceCoalitions` (Stage 1229: `Blocking`,
`blocking_characterisation`); `ComputeConstitutionalAmendments`
(Stage 1230: `Constitution`, `Amendment`, `Amends`,
`applyAmendment`); `ComputeCommonModeAttestationEquilibrium`
(Stage 1221: `AttestationRegime`, `jointError`,
`attestation_floor`); `RiskAdjustedComputeEquityValuation` (Stage
1210: `equityValue`, `value_not_liquidity`);
`DynamicOwnershipVoteCaps` (Stage 1231: `CapHolds`).

**Status: PARTIAL.** Admission, exclusion, rationing and exit are
stated as governance decisions with derived incidence at supplied
identity assignment, quotas and thresholds. Identity uniqueness in
the world is not claimed: splitting and exclusion arithmetic is
proved given an identity assignment, and no stage proves a person
cannot obtain two identities. Admission preferences — who wants
whom admitted, and coalition formation around the vote — are
supplied, not modelled. The excluded operator's ledger receipts
(Stage 1217) are not restated; the attest-margin legs run through
Stage 1062 recognition, which is what feeds receipts.

**Not claimed.** That any particular quota, threshold or authorised
set is right; that exclusion is illegitimate; that fractional access
is costless to administer; or any number about a real economy.
-/

namespace ComputeParticipationAccessGovernance

open Finset Filter Topology
open scoped BigOperators

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- An access regime: the authorised attester set (attest margin),
the subscriber set (subscribe margin), the quota at which admission
and exclusion decisions are taken, and the regime version. The
operate margin (Stage 1157 active set) is governed by the same
decision form; it is not a field here because entry also has to be
financeable, which is priced in `access_trap_governed`. -/
structure AccessRegime (A : Type*) where
  auth : Finset A
  subscribers : Finset A
  quota : ℝ
  version : ℕ

/-- A coalition carries an access decision — admission, exclusion,
rationing rule, lock-up — when it is decisive at the regime quota
at current weights (Stage 1081 decisiveness). -/
def AdmitsVote (w : ι → ℝ) (r : AccessRegime ι) (S : Finset ι) : Prop :=
  VotingPower.Decisive w r.quota S

/-- Applying an access decision: new authorised and subscriber sets,
quota preserved, version incremented by exactly one whatever the
decision says — versioning is not itself decidable in one step
(Stage 1230 form). -/
def applyAccess (r : AccessRegime ι) (auth' subscribers' : Finset ι) :
    AccessRegime ι :=
  ⟨auth', subscribers', r.quota, r.version + 1⟩

omit [DecidableEq ι] in
/-- **Admission and exclusion are governance decisions (attest
margin).** The decision form is decisiveness at the regime quota;
application increments the version by one and preserves the quota;
unauthorised reports are ignored at the old and the new authorised
set alike; an on-time authorised quorum recognises any event
(admitting a dishonest attester re-opens that channel), while an
honest quorum certifies only truth; and joint attestation error
stays at or above the common-mode floor at every attester count, so
widening the authorised set never buys error below the floor. -/
theorem admission_decision_form :
    (∀ (w : ι → ℝ) (r : AccessRegime ι) (S : Finset ι),
      AdmitsVote w r S ↔ VotingPower.Decisive w r.quota S) ∧
    (∀ (r : AccessRegime ι) (auth' subscribers' : Finset ι),
      (applyAccess r auth' subscribers').version = r.version + 1 ∧
      (applyAccess r auth' subscribers').auth = auth' ∧
      (applyAccess r auth' subscribers').subscribers = subscribers' ∧
      (applyAccess r auth' subscribers').quota = r.quota) ∧
    (∀ (K : Type*) (auth _auth' : Finset ι) (k w t : ℕ)
        (r r' : ι → Bool) (e : EscPrimitives.Event K),
      (∀ a ∈ auth, r a = r' a) →
        (EvidenceAdmission.Admits auth k w r t e ↔
          EvidenceAdmission.Admits auth k w r' t e)) ∧
    (∀ (K : Type*) (_auth auth' : Finset ι) (k w t : ℕ)
        (r r' : ι → Bool) (e : EscPrimitives.Event K),
      (∀ a ∈ auth', r a = r' a) →
        (EvidenceAdmission.Admits auth' k w r t e ↔
          EvidenceAdmission.Admits auth' k w r' t e)) ∧
    (∀ (K : Type*) (auth : Finset ι) (k w t : ℕ) (r : ι → Bool)
        (e : EscPrimitives.Event K),
      k ≤ EvidenceAdmission.authYes auth r → e.time ≤ t →
        t ≤ e.time + w → EvidenceAdmission.Admits auth k w r t e) ∧
    (∀ (K : Type*) (auth : Finset ι) (k w t : ℕ) (r : ι → Bool)
        (e : EscPrimitives.Event K) (happened : Prop)
        [Decidable happened] (honest : ι → Prop)
        [DecidablePred honest],
      (∀ a ∈ auth, honest a → r a = decide happened) →
        (auth.filter fun a => ¬ honest a).card < k →
        EvidenceAdmission.Admits auth k w r t e → happened) ∧
    (∀ (regime : ComputeCommonModeAttestationEquilibrium.AttestationRegime ι),
      regime.commonMode ≤ 1 → 0 ≤ regime.indepErr →
        regime.indepErr < 1 → ∀ n : ℕ,
        regime.commonMode ≤
          ComputeCommonModeAttestationEquilibrium.jointError regime n) := by
  refine ⟨fun w r S => Iff.rfl, fun r auth' subscribers' =>
    ⟨rfl, rfl, rfl, rfl⟩, fun K auth auth' k w t r r' e hr =>
    EvidenceAdmission.unauthorised_ignored (auth := auth) (k := k)
      (w := w) (t := t) (r := r) (r' := r') (e := e) hr,
    fun K auth auth' k w t r r' e hr =>
    EvidenceAdmission.unauthorised_ignored (auth := auth') (k := k)
      (w := w) (t := t) (r := r) (r' := r') (e := e) hr,
    fun K auth k w t r e hk h1 h2 =>
    EvidenceAdmission.false_recognised (auth := auth) (k := k)
      (w := w) (t := t) (r := r) (e := e) hk h1 h2,
    ?_, fun regime hc1 he0 he1 n => ?_⟩
  · intro K auth k w t r e happened _inst1 honest _inst2 htruth hfew h
    exact EvidenceAdmission.honest_quorum_true (auth := auth) (k := k)
      (w := w) (t := t) (r := r) (e := e) (happened := happened)
      honest htruth hfew h
  · exact (ComputeCommonModeAttestationEquilibrium.attestation_floor
    (A := ι) (Ω := Fin 1) regime hc1 he0 he1 (fun _ => 1)
    (fun _ => zero_le_one) (shock := ∅) (wrong := ∅)
    (Finset.empty_subset ∅)).1 n

/-- **Exclusion incidence (subscribe margin).** An excluded holder
receives only the equal part each date; under pro-rata issuance
their share decays at least geometrically; under a grant rule it is
floor-protected and eventually exceeds any target below the floor
level; full access recovers the ordinary post-issuance share; and
vote weight follows share exactly, so exclusion from subscription
is eventual exclusion from governance at the stated rate. -/
theorem exclusion_incidence :
    (∀ (g σ c : ℝ) (A : Finset ι) (s x : ι → ℝ) (h : ι), h ∉ A →
      HeterogeneousIssuance.step g σ c A s x h =
        (HeterogeneousIssuance.post s x h + g * σ * c) / (1 + g)) ∧
    (∀ (g c : ℝ) (A : Finset ι), A.Nonempty →
      ∀ (s : ℕ → ι → ℝ) (x0 : ι → ℝ) (h : ι), h ∉ A →
      ∀ (lo κ : ℝ), 0 < lo → 0 < g → 0 ≤ c →
        (Fintype.card ι : ℝ) * c = 1 → (∀ t k, lo ≤ s t k) →
        (∀ t, s t h ≤ κ * lo) → (∀ k, 0 < x0 k) →
        ∑ k, x0 k = 1 → ∀ n : ℕ,
        HeterogeneousIssuance.path g 0 c A s x0 n h ≤
          (κ / (1 + g)) ^ n * x0 h) ∧
    (∀ (g σ c : ℝ) (A : Finset ι), A.Nonempty →
      ∀ (s : ℕ → ι → ℝ) (x0 : ι → ℝ) (h : ι), h ∉ A →
      ∀ (lo hi : ℝ), 0 < lo → 0 < g → 0 ≤ σ → σ ≤ 1 → 0 ≤ c →
        (Fintype.card ι : ℝ) * c = 1 → (∀ t k, lo ≤ s t k) →
        (∀ t k, s t k ≤ hi) → (∀ k, 0 < x0 k) →
        ∑ k, x0 k = 1 → ∀ n : ℕ,
        HeterogeneousIssuance.low (lo / hi) g σ c (x0 h) n ≤
          HeterogeneousIssuance.path g σ c A s x0 n h) ∧
    (∀ (g σ c : ℝ) (A : Finset ι), A.Nonempty →
      ∀ (s : ℕ → ι → ℝ) (x0 : ι → ℝ) (h : ι), h ∉ A →
      ∀ (lo hi : ℝ), 0 < lo → 0 < g → 0 ≤ σ → σ ≤ 1 → 0 ≤ c →
        (Fintype.card ι : ℝ) * c = 1 → (∀ t k, lo ≤ s t k) →
        (∀ t k, s t k ≤ hi) → (∀ k, 0 < x0 k) →
        ∑ k, x0 k = 1 → ∀ f : ℝ,
        f < g * σ * c / (1 + g - lo / hi) →
        ∀ᶠ n in atTop, f < HeterogeneousIssuance.path g σ c A s x0 n h) ∧
    (∀ (s x : ι → ℝ), HeterogeneousIssuance.B s x ≠ 0 → ∀ h : ι,
      HeterogeneousIssuance.prorata Finset.univ s x h =
        HeterogeneousIssuance.post s x h) ∧
    (∀ (x : ι → ℝ) (q : ℝ) (h : ι), ∑ k, x k = 1 →
      (VotingPower.Decisive x q {h} ↔ q < x h)) := by
  refine ⟨fun g σ c A s x h hA =>
    HeterogeneousIssuance.excluded_step (H := ι) g σ c A s x h hA,
    fun g c A hAne s x0 h hA lo κ hlo hg hc0 hc hs hκ hx0 hsum n =>
    HeterogeneousIssuance.excluded_dilution (H := ι) g c A hAne s x0 h
      hA lo κ hlo hg hc0 hc hs hκ hx0 hsum n,
    fun g σ c A hAne s x0 h hA lo hi hlo hg hσ0 hσ1 hc0 hc hs hhi
      hx0 hsum n =>
    HeterogeneousIssuance.excluded_floor (H := ι) g σ c A hAne s x0 h
      hA lo hi hlo hg hσ0 hσ1 hc0 hc hs hhi hx0 hsum n,
    fun g σ c A hAne s x0 h hA lo hi hlo hg hσ0 hσ1 hc0 hc hs hhi
      hx0 hsum f hf =>
    HeterogeneousIssuance.excluded_floor_eventually (H := ι) g σ c A
      hAne s x0 h hA lo hi hlo hg hσ0 hσ1 hc0 hc hs hhi hx0 hsum f hf,
    fun s x hB h =>
    HeterogeneousIssuance.full_access_prorata (H := ι) s x hB h,
    fun x q h hsum => ?_⟩
  show q * VotingPower.weight x Finset.univ <
      VotingPower.weight x {h} ↔ q < x h
  rw [show VotingPower.weight x Finset.univ = 1 from hsum,
    show VotingPower.weight x {h} = x h from
      Finset.sum_singleton _ _, mul_one]

/-- **The access trap as a governance outcome (subscribe and
operate margins).** Below the threshold an excluded holder stays
below it forever by saving alone, decaying geometrically under
pro-rata issuance; escape through the grant floor is possible
exactly when the floor level exceeds the threshold; otherwise the
admission vote is the only exit, and a blocking coalition makes
the trap permanent because its complement cannot decide. Entry to
the operator set is rent against entry cost plus financeability,
with a hysteresis band between salvage and entry cost. -/
theorem access_trap_governed :
    (∀ (g σ c θ : ℝ), θ ≤ c → ∀ (s : ℕ → ι → ℝ) (x0 : ι → ℝ)
        (h : ι) (lo κ : ℝ), 0 < lo → 0 < κ → 0 < g → 0 ≤ σ →
        σ ≤ 1 → 0 ≤ c → (Fintype.card ι : ℝ) * c = 1 →
        (∀ t k, lo ≤ s t k) → (∀ t, s t h ≤ κ * lo) →
        (∀ k, 0 < x0 k) → ∑ k, x0 k = 1 →
        κ * θ + g * σ * c ≤ (1 + g) * θ → ∀ (n0 : ℕ),
        LongRunOwnership.pathA g σ c (LongRunOwnership.above θ) s x0
            n0 h < θ → ∀ m : ℕ,
        LongRunOwnership.pathA g σ c (LongRunOwnership.above θ) s x0
            (n0 + m) h < θ ∧
        h ∉ LongRunOwnership.above θ
          (LongRunOwnership.pathA g σ c (LongRunOwnership.above θ)
            s x0 (n0 + m))) ∧
    (∀ (g c θ : ℝ), θ ≤ c → ∀ (s : ℕ → ι → ℝ) (x0 : ι → ℝ)
        (h : ι) (lo κ : ℝ), 0 < lo → 0 < κ → 0 < g → 0 ≤ c →
        (Fintype.card ι : ℝ) * c = 1 → (∀ t k, lo ≤ s t k) →
        (∀ t, s t h ≤ κ * lo) → (∀ k, 0 < x0 k) →
        ∑ k, x0 k = 1 → κ * θ ≤ (1 + g) * θ → ∀ (n0 : ℕ),
        LongRunOwnership.pathA g 0 c (LongRunOwnership.above θ) s x0
            n0 h < θ → ∀ m : ℕ,
        LongRunOwnership.pathA g 0 c (LongRunOwnership.above θ) s x0
            (n0 + m) h ≤ (κ / (1 + g)) ^ m *
          LongRunOwnership.pathA g 0 c (LongRunOwnership.above θ)
            s x0 n0 h) ∧
    (∀ (g σ c θ : ℝ), θ ≤ c → ∀ (s : ℕ → ι → ℝ) (x0 : ι → ℝ)
        (h : ι) (lo hi : ℝ), 0 < lo → 0 < g → 0 ≤ σ → σ ≤ 1 →
        0 ≤ c → (Fintype.card ι : ℝ) * c = 1 →
        (∀ t k, lo ≤ s t k) → (∀ t k, s t k ≤ hi) →
        (∀ k, 0 < x0 k) → ∑ k, x0 k = 1 →
        θ < g * σ * c / (1 + g - lo / hi) →
        ∀ᶠ n in atTop, θ <
          LongRunOwnership.pathA g σ c (LongRunOwnership.above θ)
            s x0 n h) ∧
    (∀ (w : ι → ℝ) (r : AccessRegime ι) (B : Finset ι),
      ComputeGovernanceCoalitions.Blocking w r.quota B →
        ¬ AdmitsVote w r Bᶜ) ∧
    (∀ (F : ι → ℝ) (T : ℕ) (j : ι) (r : ℕ → ℝ) (Sub R : ℝ)
        (xs : List ℝ),
      (F j < ComputeOperatorEntryExit.cumRent r T ∧
          FormationLedgerCore.CashSafe (Sub - (F j + R)) xs) ↔
        F j < ComputeOperatorEntryExit.cumRent r T ∧
          F j + R + FormationLedgerCore.bufferNeeded xs ≤ Sub) ∧
    (∀ (F S : ι → ℝ) (T : ℕ) (j : ι), S j < F j → 0 < T →
      ∃ rent : ℝ, S j / T < rent ∧ rent < F j / T ∧
        ¬ F j / T < rent ∧ ¬ rent < S j / T) := by
  refine ⟨fun g σ c θ hθ s x0 h lo κ hlo hκ0 hg hσ0 hσ1 hc0 hc hs
      hκ hx0 hsum hcond n0 hstart m => ?_,
    fun g c θ hθ s x0 h lo κ hlo hκ0 hg hc0 hc hs hκ hx0 hsum
      hcond n0 hstart m =>
    LongRunOwnership.trapped_decay (H := ι) g c θ hθ s x0 h lo κ
      hlo hκ0 hg hc0 hc hs hκ hx0 hsum hcond n0 hstart m,
    fun g σ c θ hθ s x0 h lo hi hlo hg hσ0 hσ1 hc0 hc hs hhi hx0
      hsum hθlt =>
    LongRunOwnership.escape (H := ι) g σ c θ hθ s x0 h lo hi hlo hg
      hσ0 hσ1 hc0 hc hs hhi hx0 hsum hθlt,
    fun w r B hB => hB,
    fun F T j r Sub R xs =>
    ComputeOperatorEntryExit.entry_threshold (J := ι) (F := F)
      (T := T) (j := j) (r := r) (Sub := Sub) (R := R) (xs := xs),
    fun F S T j hSF hT =>
    ComputeOperatorEntryExit.hysteresis_band (J := ι) (F := F)
      (S := S) (T := T) (j := j) hSF hT⟩
  have htr := LongRunOwnership.trapped (H := ι) g σ c θ hθ s x0 h
    lo κ hlo hκ0 hg hσ0 hσ1 hc0 hc hs hκ hx0 hsum hcond n0 hstart m
  refine ⟨htr, ?_⟩
  simp only [LongRunOwnership.above, Finset.mem_filter,
    Finset.mem_univ, true_and, not_le]
  exact htr

/-- **Rationing as access governance (subscribe margin).** Both
rationing rules allocate exactly the cap; the non-owner's
allocation is positive under pro-rata and zero under
priority-to-owners; post-subscription shares sum to one with
positive share exactly for positive subscribers. And priority is
self-entrenching: the owner coalition holds the whole cap under
priority allocation, so it is decisive at the resulting weights at
every quota below one. -/
theorem rationing_rule_governed :
    (∀ (cap : ℝ) (d : ι → ℝ) (A : Finset ι), 0 < cap →
        0 < ∑ i, d i → 0 < ∑ i ∈ A, d i → ∀ j : ι, j ∉ A →
        0 < d j →
        (∑ i, cap * d i / (∑ k, d k)) = cap ∧
        (∑ i, if i ∈ A then cap * d i / (∑ k ∈ A, d k) else 0)
          = cap ∧
        0 < cap * d j / (∑ k, d k) ∧
        (if j ∈ A then cap * d j / (∑ k ∈ A, d k) else 0) = 0) ∧
    (∀ (m : EndogenousComputeSubscriptions.SubscriptionMarket ι),
        0 < ∑ i, m.alloc i * m.saving i →
        (∑ i, HeterogeneousIssuance.post m.alloc m.saving i) = 1 ∧
        (∀ i, 0 < HeterogeneousIssuance.post m.alloc m.saving i ↔
          0 < m.alloc i * m.saving i)) ∧
    (∀ (cap : ℝ) (d : ι → ℝ) (A : Finset ι) (q : ℝ), 0 < cap →
        0 < ∑ i ∈ A, d i → q < 1 →
        VotingPower.Decisive
          (fun i => if i ∈ A then cap * d i / (∑ k ∈ A, d k) else 0)
          q A) := by
  refine ⟨fun cap d A hcap hD hDA j hjA hjd => ?_,
    fun m hB => ?_, fun cap d A q hcap hDA hq => ?_⟩
  · obtain ⟨h1, h2, -, h4, h5, -⟩ :=
      EndogenousComputeSubscriptions.rationing_rule_incidence
        (ι := ι) (cap := cap) d A hcap hD hDA j hjA hjd
    refine ⟨h1, ?_, h4, ?_⟩
    · convert h2 using 2
      simp
    · convert h5 using 2
  · obtain ⟨h1, -, h3, -⟩ :=
      EndogenousComputeSubscriptions.post_subscription_shares
        (ι := ι) m hB
    exact ⟨h1, h3⟩
  · have htot : ∑ i, (if i ∈ A then cap * d i / (∑ k ∈ A, d k)
        else 0) = cap := by
      rw [Finset.sum_ite_mem, Finset.univ_inter, ← Finset.sum_div,
        ← Finset.mul_sum, div_eq_iff hDA.ne']
    have hA : ∑ i ∈ A, (if i ∈ A then cap * d i / (∑ k ∈ A, d k)
        else 0) = cap := by
      exact (Finset.sum_subset
        (f := fun i => if i ∈ A then cap * d i / (∑ k ∈ A, d k)
          else 0)
        (Finset.subset_univ A)
        (fun i _ hi => by simp [hi])).trans htot
    show q * VotingPower.weight _ Finset.univ <
      VotingPower.weight _ A
    rw [show VotingPower.weight
          (fun i => if i ∈ A then cap * d i / (∑ k ∈ A, d k) else 0)
          Finset.univ = cap from htot,
      show VotingPower.weight
          (fun i => if i ∈ A then cap * d i / (∑ k ∈ A, d k) else 0)
          A = cap from hA]
    simpa using mul_lt_mul_of_pos_right hq hcap

/-- **The participation margin, compounded (subscribe margin).**
Pool participation is exactly a premium bound; at a pooled premium
the worst risks stay out, though risk-rated premiums restore
participation. At stated parameters the same holder is out of the
pool and rationed to zero under priority rationing, while pro-rata
allocates positively — exclusion compounds across margins.
Fractional and pooled access are the countervailing mechanism,
with exact conditions. -/
theorem participation_margin :
    (∀ (u : ℝ → ℝ) (μ y pay : ι → ℝ) (F prem : ℝ),
        (∀ s, y s + pay s = F) → (∀ s, 0 ≤ μ s) → ∑ s, μ s = 1 →
        (VoluntaryComputeRiskPool.Participates u μ y prem pay ↔
          ∑ s, μ s * u (y s) ≤ u (F - prem))) ∧
    (∀ a b : ℝ, a < b →
        ¬ VoluntaryComputeRiskPool.Participates id (fun _ : Fin 1 => 1)
            (fun _ => 0) ((a + b) / 2) (fun _ => a) ∧
        VoluntaryComputeRiskPool.Participates id (fun _ : Fin 1 => 1)
            (fun _ => 0) ((a + b) / 2) (fun _ => b) ∧
        VoluntaryComputeRiskPool.Participates id (fun _ : Fin 1 => 1)
            (fun _ => 0) a (fun _ => a) ∧
        VoluntaryComputeRiskPool.Participates id (fun _ : Fin 1 => 1)
            (fun _ => 0) b (fun _ => b)) ∧
    (∀ (a b cap : ℝ) (d : ι → ℝ) (A : Finset ι) (j : ι), a < b →
        0 < cap → 0 < ∑ i, d i → 0 < ∑ i ∈ A, d i → j ∉ A →
        0 < d j →
        ¬ VoluntaryComputeRiskPool.Participates id (fun _ : Fin 1 => 1)
            (fun _ => 0) ((a + b) / 2) (fun _ => a) ∧
        (if j ∈ A then cap * d j / (∑ k ∈ A, d k) else 0) = 0 ∧
        0 < cap * d j / (∑ k, d k)) ∧
    (∀ (m : EndogenousComputeSubscriptions.SubscriptionMarket ι)
        (P : ℝ), 0 < P → (∀ i, 0 < m.saving i) →
        0 < ∑ i, m.saving i →
        (∀ i, 0 < m.saving i / P ∧ m.saving i / P * P = m.saving i) ∧
        (∀ i, m.saving i < P → ∀ k : ℕ, (k : ℝ) * P ≤ m.saving i →
          k = 0) ∧
        (∑ i, m.saving i / (∑ j, m.saving j)) = 1) ∧
    (∀ P m : ℝ, 0 < P → 0 < m → 0 < m / P ∧ m / P * P = m) ∧
    (∀ P m : ℝ, m < P → ∀ k : ℕ, (k : ℝ) * P ≤ m → 0 ≤ m → k = 0) := by
  refine ⟨fun u μ y pay F prem hfull hμnn hμ1 =>
      (VoluntaryComputeRiskPool.participation_iff_premium_bound
        (S := ι) u μ y pay F prem hfull hμnn hμ1).1,
    fun a b hab => ?_, fun a b cap d A j hab hcap hD hDA hjA hjd => ?_,
    fun m P hP hsav hagg => ?_,
    fun P m hP hm =>
      AccessFinance.fractional_access (P := P) (m := m) hP hm,
    fun P m hm k hk hm0 =>
      AccessFinance.whole_unit_excludes (P := P) (m := m) hm (k := k)
        hk hm0⟩
  · obtain ⟨h1, h2, h3, h4, -⟩ :=
      VoluntaryComputeRiskPool.voluntary_pool_excludes_worst_risks
        (S := Fin 1) (fun _ => 1) (fun _ => zero_le_one)
        (by simp) hab
    exact ⟨h1, h2, h3, h4⟩
  · obtain ⟨h1, -, -, -, -⟩ :=
      VoluntaryComputeRiskPool.voluntary_pool_excludes_worst_risks
        (S := Fin 1) (fun _ => 1) (fun _ => zero_le_one)
        (by simp) hab
    obtain ⟨-, -, -, h4, h5, -⟩ :=
      EndogenousComputeSubscriptions.rationing_rule_incidence
        (ι := ι) (cap := cap) d A hcap hD hDA j hjA hjd
    refine ⟨h1, ?_, h4⟩
    convert h5 using 2
  · obtain ⟨h1, h2, h3, -⟩ :=
      EndogenousComputeSubscriptions.fractional_access_leg
        (ι := ι) m (P := P) hP hsav hagg
    exact ⟨h1, h2, h3⟩

omit [DecidableEq ι] in
/-- **Exit rights and their governance (exit margin).** Exit at NAV
is honoured exactly when the reserve covers exits plus the loss
share; a short reserve gives stayers a run incentive and a full
run cannot be paid at NAV. Restricting exit is a constitutional
act — decisive coalition, version incremented (Stage 1230) — and
it reprices shares into illiquidity at unchanged value: positive
equity value at state prices funds no spending at zero cash
(Stage 1210). -/
theorem exit_rights_form :
    (∀ ρ ℓ e : ℝ, 0 ≤ e → ℓ ≤ 1 →
        (ReserveExit.Honoured ρ ℓ e ↔ e + (1 - e) * ℓ ≤ ρ)) ∧
    (∀ ρ ℓ e φ : ℝ, ρ - ℓ < e * (1 - ℓ) → 0 < φ → φ < 1 →
        e < 1 → ReserveExit.fireStay ρ ℓ e φ < 1 - ℓ) ∧
    (∀ ρ ℓ φ : ℝ, ρ < 1 → φ < 1 →
        ρ - ℓ + φ * (1 - ρ) < 1 * (1 - ℓ)) ∧
    (∀ (w : ι → ℝ)
        (c : ComputeConstitutionalAmendments.Constitution)
        (a : ComputeConstitutionalAmendments.Amendment)
        (S : Finset ι),
      ComputeConstitutionalAmendments.Amends w c a S →
        (ComputeConstitutionalAmendments.applyAmendment c a).version
          = c.version + 1) ∧
    (∀ (ψ cf : ι → ℝ), (∀ s, 0 < ψ s) → (∀ s, 0 ≤ cf s) →
        ∀ s₀ : ι, 0 < cf s₀ →
        0 < RiskAdjustedComputeEquityValuation.equityValue ψ cf ∧
        ∀ spend : ℝ, spend ≤ 0 → ¬ 0 < spend) := by
  refine ⟨fun ρ ℓ e he hℓ =>
      ReserveExit.honoured_iff (ρ := ρ) (ℓ := ℓ) (e := e) he hℓ,
    fun ρ ℓ e φ hshort hφ0 hφ1 he1 =>
      ReserveExit.run_incentive (ρ := ρ) (ℓ := ℓ) (e := e) (φ := φ)
        hshort hφ0 hφ1 he1,
    fun ρ ℓ φ hρ1 hφ1 =>
      ReserveExit.full_run_fails (ρ := ρ) (ℓ := ℓ) (φ := φ) hρ1 hφ1,
    fun w c a S _ => rfl,
    fun ψ cf hψ hcf s₀ hs₀ => ?_⟩
  obtain ⟨h1, h2, -⟩ :=
    RiskAdjustedComputeEquityValuation.value_not_liquidity
      (S := ι) ψ cf hψ hcf s₀ hs₀
  exact ⟨h1, h2⟩

/-- **NEGATIVE: access control is control.** Three holders, equal
weights `1 / 3`, quota `1 / 2`: shares egalitarian, the Stage 1231
vote cap holds at `κ = 1 / 3`, no singleton decisive — and the
coalition `{0, 1}` is decisive, excludes holder `2` from the
attester and subscriber sets by a versioned regime change, after
which holder `2`'s reports cannot affect recognition and the
remaining quorum recognises any on-time event. Formal
decentralisation of votes with a centralised boundary. -/
theorem access_control_is_control :
    (∀ i : Fin 3, ¬ VotingPower.Decisive (fun _ => (1 : ℝ) / 3)
        (1 / 2) {i}) ∧
    DynamicOwnershipVoteCaps.CapHolds (1 / 3) (1 / 2)
      (fun _ : Fin 3 => (1 : ℝ) / 3) ∧
    AdmitsVote (fun _ : Fin 3 => (1 : ℝ) / 3)
      ⟨Finset.univ, Finset.univ, 1 / 2, 0⟩ {0, 1} ∧
    (applyAccess (⟨Finset.univ, Finset.univ, 1 / 2, 0⟩ :
        AccessRegime (Fin 3)) {0, 1} {0, 1}).version = 1 ∧
    (2 : Fin 3) ∉ (applyAccess (⟨Finset.univ, Finset.univ, 1 / 2, 0⟩ :
        AccessRegime (Fin 3)) {0, 1} {0, 1}).auth ∧
    (2 : Fin 3) ∉ (applyAccess (⟨Finset.univ, Finset.univ, 1 / 2, 0⟩ :
        AccessRegime (Fin 3)) {0, 1} {0, 1}).subscribers ∧
    (∀ (K : Type*) (w t : ℕ) (r r' : Fin 3 → Bool)
        (e : EscPrimitives.Event K),
      (∀ a ∈ ({0, 1} : Finset (Fin 3)), r a = r' a) →
        (EvidenceAdmission.Admits {0, 1} 2 w r t e ↔
          EvidenceAdmission.Admits {0, 1} 2 w r' t e)) ∧
    (∀ (K : Type*) (w t : ℕ) (r : Fin 3 → Bool)
        (e : EscPrimitives.Event K),
      r 0 = true → r 1 = true → e.time ≤ t → t ≤ e.time + w →
        EvidenceAdmission.Admits {0, 1} 2 w r t e) := by
  have htot : VotingPower.weight (fun _ : Fin 3 => (1 : ℝ) / 3)
      Finset.univ = 1 := by
    norm_num [VotingPower.weight, Finset.sum_const, Finset.card_univ]
  have hpair : VotingPower.weight (fun _ : Fin 3 => (1 : ℝ) / 3)
      {0, 1} = 2 / 3 := by
    norm_num [VotingPower.weight, Finset.sum_pair]
  refine ⟨fun i hi => ?_, ?_, ?_, rfl, by decide, by decide,
    fun K w t r r' e hr =>
      EvidenceAdmission.unauthorised_ignored (auth := {0, 1}) (k := 2)
        (w := w) (t := t) (r := r) (r' := r') (e := e) hr,
    fun K w t r e h0 h1 ht1 ht2 => ?_⟩
  · have hsing : VotingPower.weight (fun _ : Fin 3 => (1 : ℝ) / 3)
        {i} = 1 / 3 := Finset.sum_singleton _ _
    rw [show VotingPower.Decisive (fun _ : Fin 3 => (1 : ℝ) / 3)
        (1 / 2) {i} ↔ (1 : ℝ) / 2 * 1 < 1 / 3 from by
      show (1 : ℝ) / 2 * VotingPower.weight _ Finset.univ <
          VotingPower.weight _ {i} ↔ _
      rw [htot, hsing]] at hi
    norm_num at hi
  · show (1 : ℝ) / 3 ≤ 1 / 2 * VotingPower.weight
      (DynamicOwnershipVoteCaps.cappedWeights (1 / 3)
        (fun _ : Fin 3 => (1 : ℝ) / 3)) Finset.univ
    have hcap : DynamicOwnershipVoteCaps.cappedWeights (1 / 3)
        (fun _ : Fin 3 => (1 : ℝ) / 3) = fun _ => (1 : ℝ) / 3 := by
      funext i
      simp [DynamicOwnershipVoteCaps.cappedWeights,
        UnilateralControl.capped]
    rw [hcap, htot]
    norm_num
  · show VotingPower.Decisive (fun _ : Fin 3 => (1 : ℝ) / 3)
      (1 / 2) {0, 1}
    show (1 : ℝ) / 2 * VotingPower.weight _ Finset.univ <
      VotingPower.weight _ {0, 1}
    rw [htot, hpair]
    norm_num
  · refine EvidenceAdmission.false_recognised (auth := {0, 1})
      (k := 2) (w := w) (t := t) (r := r) (e := e) ?_ ht1 ht2
    have hsub : ({0, 1} : Finset (Fin 3)) ⊆
        ({0, 1} : Finset (Fin 3)).filter (fun a => r a = true) := by
      intro a ha
      simp only [Finset.mem_insert, Finset.mem_singleton] at ha
      simp only [Finset.mem_filter, Finset.mem_insert,
        Finset.mem_singleton]
      rcases ha with rfl | rfl
      · exact ⟨Or.inl rfl, h0⟩
      · exact ⟨Or.inr rfl, h1⟩
    have hcard := Finset.card_le_card hsub
    rw [show ({0, 1} : Finset (Fin 3)).card = 2 from by decide] at hcard
    exact hcard

/-- **NEGATIVE: exclusion without expropriation.** Exclusion takes
no shares and no cash — the excluded holder's share stays strictly
positive at every date — yet under pro-rata issuance with saving
at most the floor rate, share and vote weight tend to zero, and
eventually the holder is not decisive alone at any positive quota.
Expropriation by dilution arithmetic, every step valid. -/
theorem exclusion_without_expropriation :
    ∀ (g c : ℝ) (A : Finset ι), A.Nonempty →
      ∀ (s : ℕ → ι → ℝ) (x0 : ι → ℝ) (h : ι), h ∉ A →
      ∀ lo : ℝ, 0 < lo → 0 < g → 0 ≤ c →
        (Fintype.card ι : ℝ) * c = 1 → (∀ t k, lo ≤ s t k) →
        (∀ t, s t h ≤ lo) → (∀ k, 0 < x0 k) → ∑ k, x0 k = 1 →
        (∀ n : ℕ, 0 < HeterogeneousIssuance.path g 0 c A s x0 n h) ∧
        Tendsto (fun n => HeterogeneousIssuance.path g 0 c A s x0 n h)
          atTop (𝓝 0) ∧
        (∀ q : ℝ, 0 < q → ∀ᶠ n in atTop,
          ¬ VotingPower.Decisive
            (HeterogeneousIssuance.path g 0 c A s x0 n) q {h}) := by
  intro g c A hAne s x0 h hA lo hlo hg hc0 hc hs hκ hx0 hsum
  have hpos : ∀ n : ℕ,
      0 < HeterogeneousIssuance.path g 0 c A s x0 n h ∧
      ∑ k, HeterogeneousIssuance.path g 0 c A s x0 n k = 1 := by
    intro n
    obtain ⟨hp, hps⟩ := HeterogeneousIssuance.path_pos_sum (H := ι)
      g 0 c A hAne s x0 hg le_rfl zero_le_one hc0 hc
      (fun t k => lt_of_lt_of_le hlo (hs t k)) hx0 hsum n
    exact ⟨hp h, hps⟩
  have hbound : ∀ n : ℕ,
      HeterogeneousIssuance.path g 0 c A s x0 n h ≤
        (1 / (1 + g)) ^ n * x0 h := by
    intro n
    have := HeterogeneousIssuance.excluded_dilution (H := ι) g c A
      hAne s x0 h hA lo 1 hlo hg hc0 hc hs
      (fun t => by simpa using hκ t) hx0 hsum n
    simpa using this
  have hlim : Tendsto (fun n => (1 / (1 + g)) ^ n * x0 h) atTop
      (𝓝 0) := by
    have h1 : (0 : ℝ) ≤ 1 / (1 + g) := div_nonneg zero_le_one (by linarith)
    have h2 : (1 : ℝ) / (1 + g) < 1 := by
      rw [div_lt_one (by linarith)]
      linarith
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one h1 h2).mul_const
      (x0 h)
  have htend : Tendsto
      (fun n => HeterogeneousIssuance.path g 0 c A s x0 n h) atTop
      (𝓝 0) :=
    squeeze_zero (fun n => (hpos n).1.le) hbound hlim
  refine ⟨fun n => (hpos n).1, htend, fun q hq => ?_⟩
  filter_upwards [htend.eventually (Iio_mem_nhds hq)] with n hn
  intro hdec
  have hsing : VotingPower.weight
      (HeterogeneousIssuance.path g 0 c A s x0 n) {h} =
      HeterogeneousIssuance.path g 0 c A s x0 n h :=
    Finset.sum_singleton _ _
  have htot : VotingPower.weight
      (HeterogeneousIssuance.path g 0 c A s x0 n) Finset.univ = 1 :=
    (hpos n).2
  have hdec' : q * VotingPower.weight
      (HeterogeneousIssuance.path g 0 c A s x0 n) Finset.univ <
      VotingPower.weight (HeterogeneousIssuance.path g 0 c A s x0 n)
        {h} := hdec
  rw [htot, hsing, mul_one] at hdec'
  linarith

end ComputeParticipationAccessGovernance

#print axioms ComputeParticipationAccessGovernance.AccessRegime
#print axioms ComputeParticipationAccessGovernance.AdmitsVote
#print axioms ComputeParticipationAccessGovernance.applyAccess
#print axioms ComputeParticipationAccessGovernance.admission_decision_form
#print axioms ComputeParticipationAccessGovernance.exclusion_incidence
#print axioms ComputeParticipationAccessGovernance.access_trap_governed
#print axioms ComputeParticipationAccessGovernance.rationing_rule_governed
#print axioms ComputeParticipationAccessGovernance.participation_margin
#print axioms ComputeParticipationAccessGovernance.exit_rights_form
#print axioms ComputeParticipationAccessGovernance.access_control_is_control
#print axioms ComputeParticipationAccessGovernance.exclusion_without_expropriation
