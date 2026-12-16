/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import ContractLifecycle
import VotingPower
import ComputeGovernanceCoalitions
import UnequalPatienceComputeVoting
import ComputeAuditBudgetEquilibrium
import ComputeCommonModeAttestationEquilibrium
import ComputeFirmBudgetPath
import ConstitutionEquilibrium
import ConstitutionTransition
import GovernanceComparison
import DesignRule
import PoolVote

/-!
# Constitutional amendments at dated weights (Stage 1230)

Waves 1–8 supplied the institutional rule tuple: the issuance ballot
low rule (Stage 1227), the decision quota (Stage 1229), the vote cap
(Stage 1231), the audit budget (Stage 1220), the attestation quorum
and admission window (Stage 1221). Stage 1227 retook the issuance
vote each date and Stage 1228 showed where unequal patience drives
it. This stage makes the constitution itself a state: the tuple
above, plus an amendment quota and a version number, amended by a
coalition decisive at the applicable quota of current weights —
`ContractLifecycle.amend` (both-party consent, version + 1)
generalised from contracts to constitutions, with the consent
predicate replaced by `VotingPower.Decisive`. Entrenchment is a
higher quota for marked amendments; delay is the gap between
passage and effect. The question is what parchment can and cannot
do against the share dynamics of Stages 1228/1229.

**Supplied:** the constitution fields and the menu of amendments
(each amendment is a target function, a delay and an entrenchment
mark), the quotas, the entrenchment assignment, the weights at each
date, and the agenda — who proposes an amendment is itself a power
and is named here as supplied, not modelled. Priority order and
the access rule are not typed as fields in this stage; they remain
supplied predicates until Stage 1233 needs them typed. **Derived:**
validity and versioning, entrenchment arithmetic, capture under
concentration, amendment cost incidence, and delay effects.

**Results.**

* `amendment_validity`: applying an amendment increments the
  version by exactly one and changes no field the target does not
  change (stated field by field); there is no amendment without
  decisiveness at the applicable quota — `Amends` is that
  decisiveness, the constitutional form of
  `ContractLifecycle.terms_change_consent`; version along any list
  of amendments is initial version plus the number applied, the
  `step_version` form; the contract template itself is carried as
  a regression.
* `entrenchment_binds`: with `amendQuota > quota`, a coalition
  decisive for ordinary decisions but not at `amendQuota` passes
  the same amendment unentrenched and cannot pass it entrenched;
  a blocking minority at `amendQuota` — weight at least
  `1 - amendQuota` of total, Stage 1229
  `blocking_characterisation` — vetoes every entrenched amendment
  by its complement, and the veto persists at any later
  constitution with the same amendment quota, in particular when
  the amendment rule itself is entrenched. Exhibited at weights
  `![2, 2, 3]`, quota `2 / 3` (Stage 1229
  `blocking_minority_veto`): the weight-3 minority blocks, the
  complementary majority cannot amend.
* `amendment_under_concentration`: along the Stage 1229 full-sale
  path the most patient type eventually amends alone, entrenched
  or not, at any quota below one — entrenchment delays capture, it
  does not prevent it; at `amendQuota = 1` no coalition at all
  amends, since decisiveness is strict and shares sum to one;
  under the equal-grant floor no singleton amends at any quota at
  or above the floor bound after the first issuance. The Stage
  1228 form is carried too: once the most patient type crosses
  one half on the retaken-vote path, its share tends to one and
  it eventually amends alone at any `amendQuota < 1`.
  Constitutional stability is a property of the share dynamics,
  not of the parchment.
* `amendment_cost_incidence`: amending the audit budget below the
  Stage 1220 deterrence threshold re-opens false-job profit —
  some job is left below its deterring rate with positive,
  scalable gain (`short_budget_someone_cheats`), and the exact
  threshold is `deterrence_budget_exact` at the amended budget.
  Amending the attestation quorum down weakly raises joint error
  and never below the common-mode floor (Stage 1221
  `attestation_floor`). The amendment's own cost, booked on the
  Stage 1149 maintenance line, reduces net cash flow by exactly
  the spend at every date and closing cash by the spend times
  dates elapsed, with the distributions line untouched: amending
  the gate is priced like setting it, and the incidence falls on
  cash, not on a named beneficiary.
* `delay_protects_minority`: delay does not enter validity at
  passage — the same coalition passes the same amendment at any
  delay — so with delay at least one an amendment can take
  effect under weights that would not pass it, exhibited:
  weights `![3 / 5, 1 / 5, 1 / 5]` pass at quota `1 / 2`, weights
  `![1 / 5, 2 / 5, 2 / 5]` would not, and the version still
  increments. A re-vote requirement at the effect date restores
  contemporaneous consent and the exhibited amendment lapses —
  consistency against liveness, constitutional form. The priced
  transition precedent is Stage 835 `phase_in`: a phase-in of
  `k` dates covers exactly when `k * (L1 - L0) ≤ T`.
* `median_amendment_regression`: a one-dimensional amendment
  chosen by weighted median exists and is undefeated under
  single-peaked preferences (Stage 526 `median_exists`,
  `median_undefeated`); the concave form is Stage 494
  `condorcet`; constitution numbers at amended parameters recover
  the Stage 806 existence form (`constitution_exists`: payout
  share and claims cap in `(0, 1)` funding the enterprise
  exactly); equal weights at quota `1 / 2` recover ordinary
  majority amendment, decisive exactly above half the head
  count; the grant-mix budget identity is Stage 1088
  `mix_tradeoff`.

* `amendment_capture` (NEGATIVE): exhibited path on which every
  amendment is entrenched, passes by the stated supermajority
  `2 / 3` at current weights, increments the version validly,
  and halves the audit budget each date, so the constitution
  converges to the concentrating holder's preferred budget of
  zero while the version runs to infinity. Procedural validity
  does not imply constitutional stability.
* `entrenchment_not_protection` (NEGATIVE): the entrenched
  amendment rule is itself amended by the coalition it once
  blocked, once weights concentrate — at weights `![2, 2, 3]`
  the complement of the weight-3 holder cannot amend at quota
  `2 / 3`; at weights `![5, 1, 1]` the same complement amends
  the amendment quota itself down to `1 / 2`. Entrenchment binds
  only coalitions that stay minorities.

**Built on.** `ContractLifecycle` (Stage 1066: `Live`, `Step`,
`terms_change_consent`, `step_version` — the amendment template);
`VotingPower` (Stage 1081: `weight`, `Decisive`, `decisive_mono`);
`ComputeGovernanceCoalitions` (Stage 1229: `Blocking`,
`blocking_characterisation`, `coalition_dynamics`,
`blocking_minority_veto`); `UnequalPatienceComputeVoting` (Stage
1228: `PatienceVote`, `toRepeated`, `patience_path`,
`eventual_rule_capture`); `ComputeAuditBudgetEquilibrium` (Stage
1220: `AuditMarket`, `requiredAudit`, `auditSpend`,
`deterrence_budget_exact`, `short_budget_someone_cheats`);
`ComputeCommonModeAttestationEquilibrium` (Stage 1221:
`AttestationRegime`, `jointError`, `attestation_floor`);
`ComputeFirmBudgetPath` (Stage 1149: `Budget`, `Budget.net`,
`Budget.cash`, `budget_identity`); `ConstitutionEquilibrium`
(Stage 806: `rh`, `kh`, `constitution_exists`);
`ConstitutionTransition` (Stage 835: `coversTV`, `Lb`, `Cp`,
`phase_in`); `GovernanceComparison` (Stage 1088: `mix_tradeoff`);
`DesignRule` (Stage 526: `Median`, `median_exists`,
`median_undefeated`); `PoolVote` (Stage 494: `condorcet`).

**Status: PARTIAL.** The constitution is a versioned state amended
by decisive coalitions at dated weights, with entrenchment, delay
and priced amendment incidence. Agenda-setting and strategic
proposal are supplied, not modelled; there is no amendment
equilibrium, and the target-function form of an amendment makes
"changes only field X" a hypothesis per theorem rather than a
type. Priority order and access rule are supplied predicates,
typed in Stage 1233 if needed. Weights are the Stage 1181/1228
share paths or supplied; prices and production do not respond to
amendments inside this stage.

**Not claimed.** That any quota, entrenchment assignment or delay
is right; that blocking is illegitimate; that a decisive
coalition forms or proposes the amendments exhibited; identity
uniqueness behind the weights; or that procedural validity
tracks welfare — the two NEGATIVEs are exactly the failure of
that inference.
-/

namespace ComputeConstitutionalAmendments

open Finset Filter Topology

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The constitution as a state: the rule tuple earlier stages
supplied, now versioned. `lo` is the Stage 1227 issuance ballot low
rule, `quota` the ordinary decision quota, `amendQuota` the
supermajority for entrenched amendments, `voteCap` the Stage 1231
cap parameter, `auditBudget` the Stage 1220 deterrence budget line,
`attestK` the Stage 1221 attestation quorum, `attestWindow` the
admission window, `version` the amendment count. -/
structure Constitution where
  lo : ℝ
  quota : ℝ
  amendQuota : ℝ
  voteCap : ℝ
  auditBudget : ℝ
  attestK : ℕ
  attestWindow : ℕ
  version : ℕ

/-- One amendment: a target constitution as a function of the
current one, the delay in dates between passage and effect, and
whether it is entrenched (needs `amendQuota` rather than `quota`).
The menu of amendments and who proposes them are supplied. -/
structure Amendment where
  target : Constitution → Constitution
  delay : ℕ
  entrenched : Bool

/-- A coalition amends when it is decisive at the applicable quota
of current weights: `amendQuota` if the amendment is entrenched,
`quota` otherwise. This is `ContractLifecycle.amend` with the
both-party consent predicate replaced by decisiveness. -/
def Amends (w : ι → ℝ) (c : Constitution) (a : Amendment)
    (S : Finset ι) : Prop :=
  VotingPower.Decisive w
    (if a.entrenched then c.amendQuota else c.quota) S

/-- Applying an amendment: the target constitution, with the
version incremented by one whatever the target says — versioning
is not itself amendable in one step. -/
def applyAmendment (c : Constitution) (a : Amendment) :
    Constitution :=
  { a.target c with version := c.version + 1 }

omit [DecidableEq ι] in
/-- **Amendment validity and versioning.** Application increments
the version by exactly one and preserves every field the target
preserves; no amendment passes without decisiveness at the
applicable quota; version along any list of amendments is initial
version plus the number applied. The contract template —
terms change only with consent, version monotone — is the
regression. -/
theorem amendment_validity :
    (∀ (c : Constitution) (a : Amendment),
      (applyAmendment c a).version = c.version + 1 ∧
      (∀ (f : Constitution → ℝ), (∀ c', f (a.target c') = f c') →
        (∀ (c' : Constitution) (n : ℕ),
          f { c' with version := n } = f c') →
        f (applyAmendment c a) = f c) ∧
      ((∀ c', (a.target c').lo = c'.lo) →
        (applyAmendment c a).lo = c.lo) ∧
      ((∀ c', (a.target c').quota = c'.quota) →
        (applyAmendment c a).quota = c.quota) ∧
      ((∀ c', (a.target c').amendQuota = c'.amendQuota) →
        (applyAmendment c a).amendQuota = c.amendQuota) ∧
      ((∀ c', (a.target c').auditBudget = c'.auditBudget) →
        (applyAmendment c a).auditBudget = c.auditBudget) ∧
      ((∀ c', (a.target c').attestK = c'.attestK) →
        (applyAmendment c a).attestK = c.attestK)) ∧
    (∀ (w : ι → ℝ) (c : Constitution) (a : Amendment)
        (S : Finset ι),
      (Amends w c a S ↔
        VotingPower.Decisive w
          (if a.entrenched then c.amendQuota else c.quota) S) ∧
      (¬ VotingPower.Decisive w
          (if a.entrenched then c.amendQuota else c.quota) S →
        ¬ Amends w c a S) ∧
      (a.entrenched = true →
        (Amends w c a S ↔
          VotingPower.Decisive w c.amendQuota S)) ∧
      (a.entrenched = false →
        (Amends w c a S ↔ VotingPower.Decisive w c.quota S))) ∧
    (∀ (c : Constitution) (l : List Amendment),
      (l.foldl applyAmendment c).version = c.version + l.length) ∧
    (∀ (P K : Type*) (consents : P → Prop) (now : ℕ)
        (l l' : ContractLifecycle.Live P K),
      ContractLifecycle.Step consents now l l' →
      (l'.terms ≠ l.terms → consents l.terms.payee) ∧
        l.version ≤ l'.version) := by
  refine ⟨fun c a => ⟨rfl, fun f hf hfv => by
        show f { a.target c with version := c.version + 1 } = f c
        rw [hfv]; exact hf c, fun h => h c,
      fun h => h c, fun h => h c, fun h => h c, fun h => h c⟩,
    fun w c a S => ⟨Iff.rfl, fun h => h, fun h => by
      unfold Amends; rw [h]; simp, fun h => by
      unfold Amends; rw [h]; simp⟩, ?_,
    fun P K consents now l l' h =>
      ⟨ContractLifecycle.terms_change_consent h,
        ContractLifecycle.step_version h⟩⟩
  intro c l
  induction l generalizing c with
  | nil => simp
  | cons a l ih =>
    simp only [List.foldl_cons, List.length_cons]
    rw [ih]
    show (c.version + 1) + l.length = c.version + (l.length + 1)
    omega

/-- **Entrenchment binds — while the blockers stay a blocking
minority.** A coalition decisive at the ordinary quota but not at
the amendment quota passes unentrenched and fails entrenched; a
blocking minority at `amendQuota` vetoes its complement's
entrenched amendments, at this constitution and at any later one
with the same amendment quota; decisiveness at the higher quota
implies decisiveness at the lower. Exhibited at weights
`![2, 2, 3]`, quota `2 / 3`. -/
theorem entrenchment_binds {w : ι → ℝ} (hw : ∀ i, 0 ≤ w i) :
    (∀ (c : Constitution) (a : Amendment) (S : Finset ι),
      c.quota < c.amendQuota →
      VotingPower.Decisive w c.quota S →
      ¬ VotingPower.Decisive w c.amendQuota S →
      a.entrenched = true →
      ¬ Amends w c a S ∧
        Amends w c ⟨a.target, a.delay, false⟩ S) ∧
    (∀ (c : Constitution) (a : Amendment) (B : Finset ι),
      ComputeGovernanceCoalitions.Blocking w c.amendQuota B →
      a.entrenched = true →
      ¬ Amends w c a Bᶜ ∧
        (1 - c.amendQuota) * VotingPower.weight w Finset.univ
          ≤ VotingPower.weight w B ∧
        ∀ c' : Constitution, c'.amendQuota = c.amendQuota →
          ¬ Amends w c' a Bᶜ) ∧
    (∀ (c : Constitution) (S : Finset ι),
      c.quota ≤ c.amendQuota →
      VotingPower.Decisive w c.amendQuota S →
      VotingPower.Decisive w c.quota S) ∧
    (ComputeGovernanceCoalitions.Blocking ![2, 2, 3] (2 / 3) {2} ∧
      ∀ (c : Constitution) (a : Amendment),
        c.amendQuota = 2 / 3 → a.entrenched = true →
        ¬ Amends ![2, 2, 3] c a ({2} : Finset (Fin 3))ᶜ) := by
  have htot : 0 ≤ VotingPower.weight w Finset.univ := by
    unfold VotingPower.weight
    exact Finset.sum_nonneg fun i _ => hw i
  refine ⟨fun c a S _ hdec hnot hent => ⟨fun h => hnot (by
        unfold Amends at h; rw [hent] at h; simpa using h), by
        unfold Amends; simpa using hdec⟩, ?_, fun c S hq hdec => ?_, ?_⟩
  · intro c a B hblock hent
    have hchar := (ComputeGovernanceCoalitions.blocking_characterisation
      (w := w) hw (q := c.amendQuota) (S := B)).1.mp hblock
    refine ⟨fun h => hblock (by
        unfold Amends at h; rw [hent] at h; simpa using h),
      hchar, fun c' hc' h => hblock (by
        unfold Amends at h; rw [hent, hc'] at h; simpa using h)⟩
  · unfold VotingPower.Decisive at hdec ⊢
    exact lt_of_le_of_lt
      (mul_le_mul_of_nonneg_right hq htot) hdec
  · have hex := (ComputeGovernanceCoalitions.blocking_minority_veto
      (ι := Fin 3)).2
    refine ⟨hex.1, fun c a hc hent h => hex.2.2.1 (by
      unfold Amends at h; rw [hent, hc] at h; simpa using h)⟩

/-- **Amendment under concentration.** Along the full-sale share
path the most patient type eventually amends alone at any quota
below one, entrenched or not; at amendment quota one no coalition
amends at any date; under the equal-grant floor no singleton
amends at or above the floor bound after the first issuance; on
the retaken-vote path, crossing one half makes the most patient
type eventually able to amend alone at any `amendQuota < 1`.
Entrenchment delays capture; the share dynamics decide it. -/
theorem amendment_under_concentration [Nonempty ι]
    {γ : ℝ} {β x0 : ι → ℝ} {i : ι}
    (hγ : 0 ≤ γ) (hβ : ∀ j, 0 < β j)
    (hx0 : VotedOwnership.Simplex x0) (hi0 : 0 < x0 i)
    (hmax : ∀ j, j ≠ i → β j < β i) :
    (∀ (c : Constitution) (a : Amendment),
      a.entrenched = true → c.amendQuota < 1 →
      ∀ᶠ t in atTop, Amends
        (UnequalPatienceComputeGE.sharePath γ 1 β x0 t) c a {i}) ∧
    (∀ (c : Constitution) (a : Amendment),
      a.entrenched = false → c.quota < 1 →
      ∀ᶠ t in atTop, Amends
        (UnequalPatienceComputeGE.sharePath γ 1 β x0 t) c a {i}) ∧
    (∀ (c : Constitution) (a : Amendment) (t : ℕ) (S : Finset ι),
      c.amendQuota = 1 → a.entrenched = true →
      ¬ Amends (UnequalPatienceComputeGE.sharePath γ 1 β x0 t)
        c a S) ∧
    (∀ (lam : ℝ), 0 ≤ lam → lam < 1 → 0 < γ →
      ∀ (t : ℕ) (j : ι) (c : Constitution) (a : Amendment),
        a.entrenched = true →
        1 - ((Fintype.card ι : ℝ) - 1) *
            ((1 - lam) * γ / (Fintype.card ι : ℝ) / (1 + γ))
          ≤ c.amendQuota →
        ¬ Amends
          (UnequalPatienceComputeGE.sharePath γ lam β x0 (t + 1))
          c a {j}) ∧
    (∀ (p : UnequalPatienceComputeVoting.PatienceVote ι),
      0 ≤ p.γ → 0 ≤ p.lo → p.lo ≤ 1 → (∀ j, 0 < p.β j) →
      VotedOwnership.Simplex p.x0 → 0 < p.x0 i →
      (∀ j, j ≠ i → p.β j < p.β i) →
      ∀ (T : ℕ), 1 / 2 <
          RepeatedComputeIssuanceVoting.votePath
            (UnequalPatienceComputeVoting.toRepeated p) T i →
        ∀ (c : Constitution) (a : Amendment),
          a.entrenched = true → c.amendQuota < 1 →
          ∀ᶠ t in atTop, Amends
            (RepeatedComputeIssuanceVoting.votePath
              (UnequalPatienceComputeVoting.toRepeated p) t)
            c a {i}) := by
  obtain ⟨hcapture, -, hfloor, -, -⟩ :=
    ComputeGovernanceCoalitions.coalition_dynamics.{_, 0}
      (γ := γ) (β := β) (x0 := x0) (i := i) hγ hβ hx0 hi0 hmax
  have hquota_anti : ∀ (w : ι → ℝ) (q q' : ℝ) (S : Finset ι),
      VotingPower.weight w Finset.univ = 1 → q ≤ q' →
      VotingPower.Decisive w q' S →
      VotingPower.Decisive w q S := by
    intro w q q' S htot hq hdec
    unfold VotingPower.Decisive at hdec ⊢
    rw [htot] at hdec ⊢
    linarith
  have hweight_one : ∀ (lam : ℝ), 0 ≤ lam → lam ≤ 1 → ∀ t,
      VotingPower.weight
        (UnequalPatienceComputeGE.sharePath γ lam β x0 t)
        Finset.univ = 1 := by
    intro lam hl0 hl1 t
    obtain ⟨hsimplex, -, -⟩ := UnequalPatienceComputeGE.share_dynamics
      (γ := γ) (lam := lam) (β := β) (x0 := x0) hγ hl0 hl1 hβ hx0
    unfold VotingPower.weight
    exact (hsimplex t).2
  refine ⟨fun c a hent hq => ?_, fun c a hent hq => ?_,
    fun c a t S hc hent h => ?_,
    fun lam hl0 hl1 hγpos t j c a hent hbound h => ?_,
    fun p hpγ hplo0 hplo1 hpβ hpx0 hpi0 hpmax T hT c a hent hq => ?_⟩
  · filter_upwards [hcapture c.amendQuota hq] with t ht
    unfold Amends
    rw [hent]
    simpa [ComputeGovernanceCoalitions.decisiveAt] using ht
  · filter_upwards [hcapture c.quota hq] with t ht
    unfold Amends
    rw [hent]
    simpa [ComputeGovernanceCoalitions.decisiveAt] using ht
  · unfold Amends at h
    rw [hent, hc] at h
    simp only [ite_true] at h
    obtain ⟨hsimplex, -, -⟩ := UnequalPatienceComputeGE.share_dynamics
      (γ := γ) (lam := 1) (β := β) (x0 := x0) hγ (by norm_num)
      (le_refl 1) hβ hx0
    unfold VotingPower.Decisive VotingPower.weight at h
    have hle : ∑ k ∈ S,
        UnequalPatienceComputeGE.sharePath γ 1 β x0 t k ≤ 1 := by
      exact le_trans
        (Finset.sum_le_sum_of_subset_of_nonneg
          (Finset.subset_univ S) fun k _ _ => (hsimplex t).1 k)
        (le_of_eq (hsimplex t).2)
    rw [(hsimplex t).2] at h
    linarith
  · unfold Amends at h
    rw [hent] at h
    simp only [ite_true] at h
    exact hfloor lam hl0 hl1 hγpos t j
      (hquota_anti _ _ _ _
        (hweight_one lam hl0 hl1.le (t + 1)) hbound h)
  · obtain ⟨-, hlim, -⟩ :=
      (UnequalPatienceComputeVoting.eventual_rule_capture
        (I := ι) (i := i) p hpγ hplo0 hplo1 hpβ hpx0 hpi0 hpmax).1 T hT
    obtain ⟨hsimplex, -, -, -, -, -, -, -⟩ :=
      UnequalPatienceComputeVoting.patience_path
        (I := ι) p hpγ hplo0 hplo1 hpβ hpx0
    have hev : ∀ᶠ t in atTop, c.amendQuota <
        RepeatedComputeIssuanceVoting.votePath
          (UnequalPatienceComputeVoting.toRepeated p) t i :=
      hlim.eventually (eventually_gt_nhds hq)
    filter_upwards [hev] with t ht
    unfold Amends VotingPower.Decisive VotingPower.weight
    rw [hent]
    simp only [ite_true, Finset.sum_singleton,
      (hsimplex t).2]
    linarith

omit [DecidableEq ι] in
/-- **Amendment cost incidence.** Amending the audit budget below
the Stage 1220 deterrence threshold leaves some job cheating at
positive scalable profit, and the threshold at the amended budget
is exact. Amending the attestation quorum down weakly raises
joint error, never below the common-mode floor. The amendment's
own spend, booked on the Stage 1149 maintenance line, cuts net
cash flow by exactly the spend each date and closing cash by the
spend times dates elapsed, distributions untouched. -/
theorem amendment_cost_incidence :
    (∀ (m : ComputeAuditBudgetEquilibrium.AuditMarket ι)
        (c' : Constitution),
      0 < m.penalty → 0 < m.unitCost →
      c'.auditBudget
        < m.unitCost * (∑ i, m.gain i) / m.penalty →
      ∀ alloc : ι → ℝ,
        ComputeAuditBudgetEquilibrium.auditSpend m alloc
          ≤ c'.auditBudget →
        ∃ i, alloc i
            < ComputeAuditBudgetEquilibrium.requiredAudit m i ∧
          0 < m.gain i - alloc i * m.penalty ∧
          ∀ bound : ℝ, ∃ n : ℕ,
            bound < n * (m.gain i - alloc i * m.penalty)) ∧
    (∀ (m : ComputeAuditBudgetEquilibrium.AuditMarket ι)
        (c' : Constitution),
      0 < m.penalty → (∀ i, 0 ≤ m.gain i) → 0 ≤ m.unitCost →
      (ComputeAuditBudgetEquilibrium.auditSpend m
          (ComputeAuditBudgetEquilibrium.requiredAudit m)
        ≤ c'.auditBudget ↔
        m.unitCost * (∑ i, m.gain i) / m.penalty
          ≤ c'.auditBudget)) ∧
    (∀ (A : Type*) [Fintype A]
        (r : ComputeCommonModeAttestationEquilibrium.AttestationRegime A)
        (c c' : Constitution),
      r.commonMode ≤ 1 → 0 ≤ r.indepErr → r.indepErr < 1 →
      c'.attestK ≤ c.attestK →
      ComputeCommonModeAttestationEquilibrium.jointError r c.attestK
        ≤ ComputeCommonModeAttestationEquilibrium.jointError
          r c'.attestK ∧
      r.commonMode
        ≤ ComputeCommonModeAttestationEquilibrium.jointError
          r c'.attestK) ∧
    (∀ (b : ComputeFirmBudgetPath.Budget) (spend : ℝ) (t : ℕ),
      ({ b with maintenance :=
          fun s => b.maintenance s + spend } :
        ComputeFirmBudgetPath.Budget).net t = b.net t - spend ∧
      ({ b with maintenance :=
          fun s => b.maintenance s + spend } :
        ComputeFirmBudgetPath.Budget).cash (t + 1)
        = b.cash (t + 1) - (t + 1 : ℝ) * spend ∧
      ({ b with maintenance :=
          fun s => b.maintenance s + spend } :
        ComputeFirmBudgetPath.Budget).distributions
        = b.distributions ∧
      b.cash (t + 1) = b.cash t + b.receipts t
        + b.resaleProceeds t + b.financeIn t - b.inputCost t
        - b.wages t - b.maintenance t - b.capex t
        - b.distributions t) := by
  refine ⟨fun m c' hF hc hshort alloc hplan =>
      (ComputeAuditBudgetEquilibrium.short_budget_someone_cheats
        (ι := ι) { m with budget := c'.auditBudget } hF hc alloc
        hplan hshort).1,
    fun m c' hF hg hc =>
      (ComputeAuditBudgetEquilibrium.deterrence_budget_exact
        (ι := ι) { m with budget := c'.auditBudget } hF hg hc).1,
    fun A _ r c c' hc1 he0 he1 hk => ⟨?_, ?_⟩,
    fun b spend t => by
      have hnet : ∀ s : ℕ,
          ({ b with maintenance :=
              fun u => b.maintenance u + spend } :
            ComputeFirmBudgetPath.Budget).net s
            = b.net s - spend := by
        intro s
        show b.receipts s + b.resaleProceeds s + b.financeIn s
            - b.inputCost s - b.wages s - (b.maintenance s + spend)
            - b.capex s - b.distributions s = b.net s - spend
        unfold ComputeFirmBudgetPath.Budget.net
        ring
      refine ⟨hnet t, ?_, rfl,
        ComputeFirmBudgetPath.budget_identity (b := b) t⟩
      show b.cash0 + ∑ s ∈ Finset.range (t + 1),
          ({ b with maintenance :=
              fun u => b.maintenance u + spend } :
            ComputeFirmBudgetPath.Budget).net s
        = b.cash (t + 1) - (t + 1 : ℝ) * spend
      rw [Finset.sum_congr rfl (fun s _ => hnet s),
        Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range,
        nsmul_eq_mul]
      unfold ComputeFirmBudgetPath.Budget.cash
      push_cast
      ring⟩
  · unfold ComputeCommonModeAttestationEquilibrium.jointError
    have hpow : r.indepErr ^ c.attestK ≤ r.indepErr ^ c'.attestK :=
      pow_le_pow_of_le_one he0 he1.le hk
    have hcoef : 0 ≤ 1 - r.commonMode := by linarith
    linarith [mul_le_mul_of_nonneg_left hpow hcoef]
  · exact ((ComputeCommonModeAttestationEquilibrium.attestation_floor
      (A := A) (Ω := Fin 1) r hc1 he0 he1 (fun _ => 0)
      (fun _ => le_rfl) (shock := ∅) (wrong := ∅)
      (Finset.empty_subset ∅)).1 c'.attestK)

omit [DecidableEq ι] in
/-- **Delay protects the minority — or lapses the amendment.**
Delay does not enter validity at passage, so an amendment passed
by a coalition decisive today takes effect after delay even if
weights have moved against it, exhibited at quota `1 / 2`. A
re-vote requirement at the effect date restores contemporaneous
consent, and the exhibited amendment lapses: consistency against
liveness. The priced phase-in precedent is Stage 835. -/
theorem delay_protects_minority :
    (∀ (w : ι → ℝ) (c : Constitution) (a : Amendment)
        (d : ℕ) (S : Finset ι),
      Amends w c ⟨a.target, d, a.entrenched⟩ S ↔ Amends w c a S) ∧
    (let c0 : Constitution := ⟨0, 1 / 2, 1 / 2, 1, 0, 1, 0, 0⟩
     let a : Amendment :=
       ⟨fun c => { c with auditBudget := 1 }, 1, true⟩
     Amends ![3 / 5, 1 / 5, 1 / 5] c0 a {0} ∧
       ¬ Amends ![1 / 5, 2 / 5, 2 / 5] c0 a {0} ∧
       (applyAmendment c0 a).version = 1 ∧
       (applyAmendment c0 a).auditBudget = 1 ∧
       a.delay = 1) ∧
    (∀ (L0 L1 T : ℝ) (t0 k : ℕ), 0 ≤ L0 → L0 < L1 →
      (ConstitutionTransition.coversTV
          (ConstitutionTransition.Lb t0 L0 L1)
          (ConstitutionTransition.Cp t0 k L0 L1) T ↔
        k * (L1 - L0) ≤ T)) := by
  refine ⟨fun w c a d S => Iff.rfl, ⟨?_, ?_, rfl, rfl, rfl⟩,
    fun L0 L1 T t0 k hL0 hL =>
      ConstitutionTransition.phase_in t0 k hL0 hL⟩
  · show VotingPower.Decisive ![3 / 5, 1 / 5, 1 / 5] (1 / 2) {0}
    unfold VotingPower.Decisive VotingPower.weight
    norm_num [Fin.sum_univ_three]
  · show ¬ VotingPower.Decisive ![1 / 5, 2 / 5, 2 / 5] (1 / 2) {0}
    unfold VotingPower.Decisive VotingPower.weight
    norm_num [Fin.sum_univ_three]

omit [DecidableEq ι] in
/-- **Median amendment regression.** A one-dimensional amendment
chosen by weighted median exists and is undefeated under
single-peaked preferences; the concave-preference form is the
Condorcet median; constitution numbers at amended parameters
recover the Stage 806 existence form; equal weights at quota
`1 / 2` are ordinary majority amendment; the grant-mix identity
is Stage 1088. -/
theorem median_amendment_regression :
    (∀ (D V : Type*) [LinearOrder D] [Fintype D] [Nonempty D]
        [Fintype V] (w : V → ℝ),
      (∀ k, 0 ≤ w k) → ∀ (p : V → D) (U : V → D → ℝ),
      (∀ k, DesignRule.SinglePeaked (U k) (p k)) →
      ∃ m, DesignRule.Median w p m ∧ ∀ x : D,
        ∑ k, w k ≤ 2 * ∑ k ∈ Finset.univ.filter
          (fun k => U k x ≤ U k m), w k) ∧
    (∀ (V : Type*) [Fintype V] [Nonempty V] (w t : V → ℝ),
      (∀ i, 0 ≤ w i) → ∀ Vv : V → ℝ → ℝ,
      (∀ i, ConcaveOn ℝ (Set.Icc (0 : ℝ) 1) (Vv i)) →
      (∀ i, t i ∈ Set.Icc (0 : ℝ) 1) →
      (∀ i, ∀ x ∈ Set.Icc (0 : ℝ) 1, Vv i x ≤ Vv i (t i)) →
      ∃ m ∈ Set.Icc (0 : ℝ) 1,
        (∀ x ∈ Set.Icc (0 : ℝ) 1,
          ∑ k, w k ≤ 2 * ∑ k ∈ Finset.univ.filter
            (fun k => Vv k x ≤ Vv k m), w k) ∧
        ∑ k, w k ≤ 2 * ∑ k ∈ Finset.univ.filter
          (fun k => t k ≤ m), w k) ∧
    (∀ (H : Type*) [Fintype H] (τ : H → ℝ) (D E T : ℝ),
      0 < ∑ k, τ k → 0 ≤ D → 0 < T → 0 < E →
      E < ∑ k, τ k + D →
      ∃ ρ κ : ℝ, 0 < ρ ∧ ρ < 1 ∧ 0 < κ ∧ κ < 1 ∧
        SustainablePayout.fund κ (∑ k, τ k + D) ρ
          = (∑ k, τ k + D) + T ∧
        ClaimsIncentive.capc (∑ k, τ k + D) ρ κ = E ∧
        SustainablePayout.pay κ (∑ k, τ k + D) ρ
          = (∑ k, τ k + D) - E) ∧
    (∀ S : Finset ι,
      VotingPower.Decisive (fun _ => (1 : ℝ)) (1 / 2) S ↔
        (Fintype.card ι : ℝ) / 2 < (S.card : ℝ)) ∧
    (∀ (V : Type*) [Fintype V] [Nonempty V] (μ T : ℝ),
      (Fintype.card V : ℝ) * (μ * T / Fintype.card V)
        + (1 - μ) * T = T) := by
  refine ⟨fun D V _ _ _ _ w hw p U hU => ?_,
    fun V _ _ w t hw Vv hV ht hpk =>
      PoolVote.condorcet (ι := V) w t hw Vv hV ht hpk,
    fun H _ τ D E T hS hD hT hE hEI => ?_, fun S => ?_,
    fun V _ _ μ T => GovernanceComparison.mix_tradeoff (ι := V) μ T⟩
  · obtain ⟨m, hm⟩ := DesignRule.median_exists (D := D) (V := V) hw p
    exact ⟨m, hm, fun x =>
      DesignRule.median_undefeated (D := D) (V := V) hw hU hm x⟩
  · have h := ConstitutionEquilibrium.constitution_exists
      (H := H) (τ := τ) (D := D) (E := E) (T := T) hS hD hT hE hEI
    exact ⟨ConstitutionEquilibrium.rh (∑ k, τ k + D) E T,
      ConstitutionEquilibrium.kh E T, h.1.1, h.1.2, h.2.1.1, h.2.1.2,
      h.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1⟩
  · simp only [VotingPower.Decisive, VotingPower.weight,
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
    constructor <;> intro h <;> linarith

/-- **NEGATIVE: amendment capture.** Every amendment is
entrenched, passes by the supermajority `2 / 3` at current
weights, and increments the version validly; the audit budget
halves each date and tends to the concentrating holder's
preferred zero, while the version runs to infinity. Procedural
validity does not imply constitutional stability. -/
theorem amendment_capture :
    let c : ℕ → Constitution := fun n =>
      ⟨0, 1 / 2, 2 / 3, 1, (1 / 2) ^ n, 1, 0, n⟩
    let a : Amendment :=
      ⟨fun c' => { c' with auditBudget := c'.auditBudget / 2 },
        0, true⟩
    let w : ℕ → Fin 2 → ℝ := fun n =>
      ![((n : ℝ) + 3) / ((n : ℝ) + 4), 1 / ((n : ℝ) + 4)]
    (∀ n, Amends (w n) (c n) a {0}) ∧
    (∀ n, applyAmendment (c n) a = c (n + 1)) ∧
    (∀ n, (c n).version = n ∧ (c n).amendQuota = 2 / 3) ∧
    Tendsto (fun n => (c n).auditBudget) atTop (𝓝 0) ∧
    Tendsto (fun n => (c n).version) atTop atTop ∧
    (c 0).auditBudget = 1 := by
  refine ⟨fun n => ?_, fun n => ?_, fun n => ⟨rfl, rfl⟩, ?_, ?_,
    rfl⟩
  · have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    show VotingPower.Decisive
      ![((n : ℝ) + 3) / ((n : ℝ) + 4), 1 / ((n : ℝ) + 4)] (2 / 3) {0}
    unfold VotingPower.Decisive VotingPower.weight
    norm_num only [Finset.sum_singleton]
    rw [Fin.sum_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    have htot : ((n : ℝ) + 3) / ((n : ℝ) + 4)
        + 1 / ((n : ℝ) + 4) = 1 := by
      field_simp
      ring
    rw [htot]
    rw [lt_div_iff₀ (by linarith : (0 : ℝ) < (n : ℝ) + 4)]
    linarith
  · show (⟨0, 1 / 2, 2 / 3, 1, (1 / 2) ^ n / 2, 1, 0, n + 1⟩ :
        Constitution)
      = ⟨0, 1 / 2, 2 / 3, 1, (1 / 2) ^ (n + 1), 1, 0, n + 1⟩
    have hpow : (1 / 2 : ℝ) ^ n / 2 = (1 / 2) ^ (n + 1) := by
      rw [pow_succ]
      ring
    rw [hpow]
  · exact tendsto_pow_atTop_nhds_zero_of_lt_one
      (by norm_num) (by norm_num)
  · exact tendsto_id

omit [DecidableEq ι] in
/-- **NEGATIVE: entrenchment is not protection.** In general an
entrenched amendment passes exactly when its coalition is
decisive at `amendQuota` — no more is claimed by the parchment.
Exhibited: at weights `![2, 2, 3]` the complement of the
weight-3 holder cannot amend the entrenched amendment rule at
quota `2 / 3`; at weights `![5, 1, 1]` the same complement
amends `amendQuota` itself down to `1 / 2`, version incrementing
validly. Entrenchment binds only coalitions that stay
minorities. -/
theorem entrenchment_not_protection :
    (∀ (w : ι → ℝ) (c : Constitution) (a : Amendment)
        (S : Finset ι),
      a.entrenched = true →
      (Amends w c a S ↔
        VotingPower.Decisive w c.amendQuota S)) ∧
    (let c0 : Constitution := ⟨0, 1 / 2, 2 / 3, 1, 0, 1, 0, 0⟩
     let a : Amendment :=
       ⟨fun c => { c with amendQuota := 1 / 2 }, 0, true⟩
     ¬ Amends ![2, 2, 3] c0 a ({2} : Finset (Fin 3))ᶜ ∧
       Amends ![5, 1, 1] c0 a ({2} : Finset (Fin 3))ᶜ ∧
       (applyAmendment c0 a).amendQuota = 1 / 2 ∧
       (applyAmendment c0 a).version = 1) := by
  refine ⟨fun w c a S hent => by
      unfold Amends; rw [hent]; simp, ⟨?_, ?_, rfl, rfl⟩⟩
  · have hex := (ComputeGovernanceCoalitions.blocking_minority_veto
      (ι := Fin 3)).2
    intro h
    exact hex.2.2.1 (by
      unfold Amends at h; simpa using h)
  · show VotingPower.Decisive ![5, 1, 1] (2 / 3)
      ({2} : Finset (Fin 3))ᶜ
    have hcompl : VotingPower.weight ![5, 1, 1]
        ({2} : Finset (Fin 3))ᶜ = 6 := by
      have hset : ({2} : Finset (Fin 3))ᶜ = {0, 1} := by decide
      rw [hset]
      norm_num [VotingPower.weight, Finset.sum_pair]
    unfold VotingPower.Decisive
    rw [hcompl]
    norm_num [VotingPower.weight, Fin.sum_univ_three]

#print axioms ComputeConstitutionalAmendments.Constitution
#print axioms ComputeConstitutionalAmendments.Amendment
#print axioms ComputeConstitutionalAmendments.Amends
#print axioms ComputeConstitutionalAmendments.applyAmendment
#print axioms ComputeConstitutionalAmendments.amendment_validity
#print axioms ComputeConstitutionalAmendments.entrenchment_binds
#print axioms ComputeConstitutionalAmendments.amendment_under_concentration
#print axioms ComputeConstitutionalAmendments.amendment_cost_incidence
#print axioms ComputeConstitutionalAmendments.delay_protects_minority
#print axioms ComputeConstitutionalAmendments.median_amendment_regression
#print axioms ComputeConstitutionalAmendments.amendment_capture
#print axioms ComputeConstitutionalAmendments.entrenchment_not_protection

end ComputeConstitutionalAmendments
