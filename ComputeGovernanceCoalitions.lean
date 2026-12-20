/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import VotingPower
import UnequalPatienceComputeGE
import ControlInheritance
import OwnershipFundCore
import CaptureConcentration
import QuorumConsistency
import ComputeGovernance
import RepeatedComputeIssuanceVoting
import UnequalPatienceComputeVoting

/-!
# Governance coalitions at dated weights (Stage 1229)

Stage 1081 defined decisiveness statically: a coalition `S` is decisive
at quota `q` when its weight exceeds `q` times total weight
(`VotingPower.Decisive`), and Stage 1145 used it for one decision at a
time. But the weights are not static. Differential saving moves shares
along the Stage 1181 path, concentrating ownership on the most patient
type under full sale and holding every type above an issuance floor
under an equal grant. This stage characterises who can actually decide
at the weights the dynamics produce: blocking coalitions (whose
complement cannot decide), minimal winning coalitions, how both evolve
along the dated share path, what the quota choice does to each, and
where coalition-proof allocation stops (the Stage 863 empty core).

**Supplied:** the quota `q`, the weight function at each date (the
Stage 1181 share path, driven by supplied issuance `(γ, lam)`, patience
weights `β` and initial shares `x0`), and the ballot — one binary
change at a time, as in Stage 1145. **Derived:** the blocking and
minimal-winning characterisations, dated coalition dynamics under
capture and under the grant floor, quota incidence, the concentration
link, and the core boundary.

* `blocking_characterisation`: `S` blocks at quota `q` exactly when its
  weight is at least `(1 - q)` of total weight; blocking is monotone in
  the coalition; at `q = 1/2` this is Stage 1081 `complement_blocks`,
  and at `q ≥ 1/2` two disjoint coalitions are never both decisive
  (Stage 1145 `one_decision`).
* `minimal_winning_exists`: every decisive coalition contains a minimal
  winning sub-coalition (finite descent on cardinality); minimal
  winning coalitions form an antichain; a singleton is minimal winning
  exactly when its holder is a dictator in the Stage 1081
  `single_decisive_iff` form, and such a holder decides alone
  (Stage 1145 `uncapped_dictator`).
* `coalition_dynamics`: along the Stage 1181 full-sale path with a
  uniquely most patient type `i`, `{i}` is eventually decisive at every
  quota `q < 1`, and every coalition not containing `i` eventually
  stops blocking at every quota `q < 1` — capture of the rule by
  concentration. Under an equal grant (`lam < 1`, `γ > 0`) the
  issuance floor bounds every share above, hence bounds every singleton
  above, so no singleton is decisive at the stated quota after the
  first issuance. The Stage 359 inheritance precedent is carried as a
  regression: a minority coalition's majority dissolves under equal
  issuance and persists under pro-rata issuance, with patience in place
  of inheritance in the dated legs.
* `quota_tradeoff`: raising the quota weakly shrinks the decisive sets
  and weakly grows the blocking sets; at `q ≥ 1` no coalition is
  decisive at all (decisiveness is strict, so not even unanimity
  decides) and every coalition blocks; at `q ≥ 1/2` disjoint
  coalitions cannot both decide (Stage 1081 `quota_proper`); below
  `1/2` they can, exhibited at `q = 1/3`. The head-count contrast is
  Stage 1221's quorum arithmetic: at `2k ≤ n` honest disjoint yes/no
  quorums both reach `k` (`contradiction_possible`), and they cannot
  when `n + f < 2k` (`no_contradiction`). Quota is a constitutional
  choice with proved incidence, taken up in Stage 1230.
* `concentration_power_link`: at shares summing to one, a singleton is
  decisive at quota `q` exactly when its share exceeds `q`; a majority
  holder decides at `q = 1/2` and forces the Herfindahl index above
  `1/4` (Stage 1083 `majority_floor`); conversely if no singleton is
  decisive at `q` then every share is at most `q` and the index is at
  most `q` (`herfindahl_le_max`). Concentration index and coalition
  structure are the same fact read two ways.
* `core_boundary_join`: at equal weights on three owners and quota
  `1/2`, the decisive coalitions are exactly those of size at least
  two, so the Stage 863 majority game is the decisive-coalition game;
  its core is empty (`majority_blocking_empty_core_limit`), so no
  allocation of a divisible surplus is coalition-proof against all
  decisive coalitions. Governance stability cannot come from the
  allocation alone.

* `retaken_vote_coalition_capture`: on the Stage 1227 retaken-vote
  path of a Stage 1228 patience vote, crossing one half makes the
  most patient type decisive, minimal winning and blocking at quota
  `1 / 2` at every later date. The voted rule is pro rata there.
  Eventually that type is decisive at every quota below one.
* `blocking_minority_veto` (NEGATIVE): a coalition blocks without being
  able to enact exactly when its weight lies in the band
  `[(1 - q) W, q W]`, nonempty only above majority quota. Exhibited:
  weights `![2, 2, 3]` at quota `2/3`, where the holder of weight `3`
  of `7` — a minority by weight and by head count — blocks every rule
  change, while the complementary majority by weight and head count
  cannot enact any. Entrenchment by quota arithmetic, not by consent
  of the governed majority; Stage 1230's amendment design inherits
  this band.
* `coalition_not_stable` (NEGATIVE): coalition agreements priced at
  today's weights expire. In general, along the capture path every
  coalition excluding the most patient type eventually stops being
  decisive at any quota in `[1/2, 1)`, minimal winning or not.
  Exhibited: shares `![3/5, 2/5]`, where `{0}` is minimal winning at
  quota `1/2` today and is not decisive at some later date under
  patience `![1, 2]` and full sale.

**Built on.** `VotingPower` (Stage 1081: `weight`, `Decisive`,
`quota_proper`, `single_decisive_iff`, `complement_blocks`,
`decisive_mono`); `UnequalPatienceComputeGE` (Stage 1181: `sharePath`,
`share_dynamics`, `patient_concentration`, `cap_binds_eventually`);
`ControlInheritance` (Stage 359: `coalition_next`,
`majority_dissolves`, `pro_rata_majority_persists`);
`OwnershipFundCore` (Stage 863: `IsInCore`, `coreSet`,
`majorityGame3`, `IsGrounded`, `majority_blocking_empty_core_limit`);
`CaptureConcentration` (Stage 1083: `herf`, `majority_floor`,
`herfindahl_le_max`); `QuorumConsistency` (`no_contradiction`,
`contradiction_possible`); `ComputeGovernance` (Stage 1145:
`one_decision`, `uncapped_dictator`).

**Status: PARTIAL.** Decisive, blocking and minimal winning structure
is characterised at abstract weights and along the Stage 1181 share
path at constant issuance rule. The composition theorem binds that
structure to the Stage 1227 retaken-vote path under Stage 1228
patience capture. `decisiveAt` itself stays over the Stage 1181 path.
Coalition formation and bargaining are supplied, not modelled.

**Not claimed.** Power indices (Shapley-Shubik, Banzhaf) are not
computed — the Stage 1081 boundary is retained. No claim that a
decisive coalition forms, that blocking is illegitimate, or that any
particular quota is right; the quota's incidence is proved, its
choice is Stage 1230's constitutional question.
-/

namespace ComputeGovernanceCoalitions

open VotingPower
open scoped Topology

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- A coalition blocks at quota `q` when its complement cannot decide.
Stated over abstract weights so Stages 1230, 1231 and 1236 reuse it. -/
def Blocking (w : ι → ℝ) (q : ℝ) (S : Finset ι) : Prop :=
  ¬ Decisive w q Sᶜ

/-- A coalition is minimal winning when it is decisive and removing any
single member destroys decisiveness. -/
def MinimalWinning (w : ι → ℝ) (q : ℝ) (S : Finset ι) : Prop :=
  Decisive w q S ∧ ∀ i ∈ S, ¬ Decisive w q (S.erase i)

/-- Decisiveness at a date, at the weights the Stage 1181 share path
produces: issuance `(γ, lam)`, patience `β`, initial shares `x0`. -/
def decisiveAt (γ lam : ℝ) (β x0 : ι → ℝ) (q : ℝ) (t : ℕ) (S : Finset ι) : Prop :=
  Decisive (UnequalPatienceComputeGE.sharePath γ lam β x0 t) q S

/-- **Blocking characterisation.** `S` blocks exactly when its weight is
at least `(1 - q)` of total weight. Blocking is monotone in the
coalition, and the majority-quota regressions are Stage 1081
`complement_blocks` and Stage 1145 `one_decision`. -/
theorem blocking_characterisation {w : ι → ℝ} (hw : ∀ i, 0 ≤ w i) {q : ℝ}
    {S : Finset ι} :
    (Blocking w q S ↔ (1 - q) * weight w Finset.univ ≤ weight w S) ∧
    (∀ T : Finset ι, S ⊆ T → Blocking w q S → Blocking w q T) ∧
    (¬ Decisive w (1 / 2) S → 1 / 2 * weight w Finset.univ ≤ weight w Sᶜ) ∧
    (1 / 2 ≤ q → ∀ T : Finset ι, Disjoint S T →
      ¬ (Decisive w q S ∧ Decisive w q T)) := by
  have hcompl : weight w S + weight w Sᶜ = weight w Finset.univ := by
    unfold weight
    exact Finset.sum_add_sum_compl S w
  refine ⟨?_, ?_, fun h => complement_blocks h,
    fun hq T hST => ComputeGovernance.one_decision hw hq hST⟩
  · constructor
    · intro h
      unfold Blocking Decisive at h
      push Not at h
      linarith
    · intro h
      unfold Blocking Decisive
      push Not
      linarith
  · intro T hST hS hTdec
    exact hS (decisive_mono hw
      (fun j hj => by
        simp only [Finset.mem_compl] at hj ⊢
        exact fun hjS => hj (hST hjS)) hTdec)

/-- **Minimal winning coalitions exist and form an antichain.** Every
decisive coalition contains a minimal winning sub-coalition; no minimal
winning coalition strictly contains another; a singleton is minimal
winning exactly when its holder exceeds the quota alone. -/
theorem minimal_winning_exists {w : ι → ℝ} (hw : ∀ i, 0 ≤ w i) {q : ℝ}
    {S : Finset ι} (hS : Decisive w q S) :
    (∃ T : Finset ι, T ⊆ S ∧ MinimalWinning w q T) ∧
    (∀ T U : Finset ι, MinimalWinning w q T → MinimalWinning w q U →
      T ⊆ U → T = U) ∧
    (∀ i : ι, 0 ≤ q →
      (MinimalWinning w q {i} ↔ q * weight w Finset.univ < w i)) ∧
    (∀ i : ι, q * weight w Finset.univ < w i → Decisive w q {i}) := by
  classical
  refine ⟨?_, ?_, ?_, fun i h => ComputeGovernance.uncapped_dictator h⟩
  · obtain ⟨T, hTmem, hTmin⟩ := Finset.exists_min_image
      (S.powerset.filter (fun T => Decisive w q T)) Finset.card
      ⟨S, by simp [hS]⟩
    simp only [Finset.mem_filter, Finset.mem_powerset] at hTmem
    refine ⟨T, hTmem.1, hTmem.2, fun i hi hdec => ?_⟩
    have hmem : T.erase i ∈ S.powerset.filter (fun T => Decisive w q T) := by
      simp only [Finset.mem_filter, Finset.mem_powerset]
      exact ⟨(Finset.erase_subset i T).trans hTmem.1, hdec⟩
    have hle := hTmin (T.erase i) hmem
    rw [Finset.card_erase_of_mem hi] at hle
    have hpos : 0 < T.card := Finset.card_pos.mpr ⟨i, hi⟩
    omega
  · intro T U hT hU hTU
    by_contra hne
    obtain ⟨i, hiU, hiT⟩ : ∃ i ∈ U, i ∉ T := by
      by_contra h
      push Not at h
      exact hne (Finset.Subset.antisymm hTU fun i hi => h i hi)
    exact hU.2 i hiU (decisive_mono hw
      (fun j hj => Finset.mem_erase.mpr ⟨fun h => hiT (h ▸ hj), hTU hj⟩)
      hT.1)
  · intro i hq
    constructor
    · intro h
      exact (single_decisive_iff w q i).mp h.1
    · intro h
      refine ⟨(single_decisive_iff w q i).mpr h, fun j hj hdec => ?_⟩
      rw [Finset.mem_singleton] at hj
      subst hj
      have herase : ({j} : Finset ι).erase j = ∅ := by simp
      rw [herase] at hdec
      have htot : 0 ≤ weight w Finset.univ := by
        unfold weight
        exact Finset.sum_nonneg fun j _ => hw j
      have hempty : weight w (∅ : Finset ι) = 0 := by simp [weight]
      unfold Decisive at hdec
      rw [hempty] at hdec
      nlinarith [mul_nonneg hq htot]

/-- **Coalition dynamics along the share path.** Under full sale with a
uniquely most patient type, that type eventually decides alone at any
quota below one and every coalition excluding it eventually stops
blocking. Under an equal grant the issuance floor keeps every singleton
below the stated quota after the first issuance. The Stage 359
inheritance forms are carried as regressions. -/
theorem coalition_dynamics [Nonempty ι] {γ : ℝ} {β x0 : ι → ℝ} {i : ι}
    (hγ : 0 ≤ γ) (hβ : ∀ j, 0 < β j) (hx0 : VotedOwnership.Simplex x0)
    (hi0 : 0 < x0 i) (hmax : ∀ j, j ≠ i → β j < β i) :
    (∀ q : ℝ, q < 1 →
      ∀ᶠ t in Filter.atTop, decisiveAt γ 1 β x0 q t {i}) ∧
    (∀ (S : Finset ι), i ∉ S → ∀ q : ℝ, q < 1 →
      ∀ᶠ t in Filter.atTop,
        ¬ Blocking (UnequalPatienceComputeGE.sharePath γ 1 β x0 t) q S) ∧
    (∀ (lam : ℝ), 0 ≤ lam → lam < 1 → 0 < γ → ∀ (t : ℕ) (j : ι),
      ¬ Decisive (UnequalPatienceComputeGE.sharePath γ lam β x0 (t + 1))
        (1 - ((Fintype.card ι : ℝ) - 1) *
          ((1 - lam) * γ / (Fintype.card ι : ℝ) / (1 + γ))) {j}) ∧
    (∀ (g σ cS s0 : ℝ), 0 < g → 0 < σ → σ ≤ 1 → cS < 1 / 2 →
      (∀ᶠ n in Filter.atTop, ControlInheritance.iter g σ cS s0 n < 1 / 2) ∧
      (∀ n, ControlInheritance.iter g 0 cS s0 n = s0)) ∧
    (∀ (H : Type*) (S : Finset H) (g σ c : ℝ) (x : H → ℝ),
      ∑ h ∈ S, ControlInheritance.next g σ c (x h) =
        ControlInheritance.next g σ ((S.card : ℝ) * c) (∑ h ∈ S, x h)) := by
  obtain ⟨hsimplex, -, -⟩ := UnequalPatienceComputeGE.share_dynamics
    (γ := γ) (lam := 1) (β := β) (x0 := x0) hγ (by norm_num) (le_refl 1)
    hβ hx0
  obtain ⟨-, hvanish, hlim⟩ := UnequalPatienceComputeGE.patient_concentration
    (γ := γ) (β := β) (x0 := x0) (i := i) hγ hβ hx0 hi0 hmax
  have htot : ∀ t, weight (UnequalPatienceComputeGE.sharePath γ 1 β x0 t)
      Finset.univ = 1 :=
    fun t => (hsimplex t).2
  have hsing : ∀ (w : ι → ℝ) (j : ι), weight w {j} = w j :=
    fun w j => by simp [weight]
  refine ⟨?_, ?_, ?_, ?_,
    fun H S g σ c x => ControlInheritance.coalition_next S g σ c x⟩
  · intro q hq
    filter_upwards [hlim.eventually (eventually_gt_nhds hq)] with t ht
    unfold decisiveAt Decisive
    rw [htot t, hsing]
    linarith
  · intro S hiS q hq
    have hsum : Filter.Tendsto
        (fun t => weight (UnequalPatienceComputeGE.sharePath γ 1 β x0 t) S)
        Filter.atTop (𝓝 0) := by
      have h := tendsto_finsetSum S
        (fun j hj => hvanish j (fun hji => hiS (hji ▸ hj)))
      simpa [weight] using h
    filter_upwards [hsum.eventually
      (gt_mem_nhds (show (0 : ℝ) < 1 - q by linarith))] with t ht
    intro hblock
    have hchar := (blocking_characterisation
      (w := UnequalPatienceComputeGE.sharePath γ 1 β x0 t) (q := q)
      (S := S) (fun j => (hsimplex t).1 j)).1.mp hblock
    rw [htot t] at hchar
    linarith
  · intro lam hl0 hl1 hγ' t j
    obtain ⟨hsimplex', -, -⟩ := UnequalPatienceComputeGE.share_dynamics
      (γ := γ) (lam := lam) (β := β) (x0 := x0) hγ hl0 hl1.le hβ hx0
    have hfloor := (UnequalPatienceComputeGE.cap_binds_eventually
      (γ := γ) (κ := 0) (β := β) (x0 := x0) (i := i) hγ hβ hx0 hi0 hmax
      (by norm_num)).2 lam hl0 hl1 hγ' t
    intro hdec
    unfold Decisive at hdec
    have htot' : weight (UnequalPatienceComputeGE.sharePath γ lam β x0 (t + 1))
        Finset.univ = 1 := (hsimplex' (t + 1)).2
    rw [hsing, htot'] at hdec
    simp only [mul_one] at hdec
    have herase : ((Finset.univ.erase j).card : ℝ) *
        ((1 - lam) * γ / (Fintype.card ι : ℝ) / (1 + γ)) ≤
        ∑ k ∈ Finset.univ.erase j,
          UnequalPatienceComputeGE.sharePath γ lam β x0 (t + 1) k := by
      rw [← nsmul_eq_mul, ← Finset.sum_const]
      exact Finset.sum_le_sum fun k _ => (hfloor k).1
    have hcard : (Finset.univ.erase j).card = Fintype.card ι - 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_univ]
    have hsplit : UnequalPatienceComputeGE.sharePath γ lam β x0 (t + 1) j +
        ∑ k ∈ Finset.univ.erase j,
          UnequalPatienceComputeGE.sharePath γ lam β x0 (t + 1) k = 1 := by
      have h := Finset.add_sum_erase Finset.univ
        (UnequalPatienceComputeGE.sharePath γ lam β x0 (t + 1))
        (Finset.mem_univ j)
      rw [(hsimplex' (t + 1)).2] at h
      exact h
    have hcardpos : 1 ≤ Fintype.card ι := Fintype.card_pos
    rw [hcard] at herase
    have hcast : ((Fintype.card ι - 1 : ℕ) : ℝ) =
        (Fintype.card ι : ℝ) - 1 := by
      rw [Nat.cast_sub hcardpos, Nat.cast_one]
    rw [hcast] at herase
    linarith
  · intro g σ cS s0 hg hσ hσ1 hcS
    exact ⟨ControlInheritance.majority_dissolves g σ cS s0 hg hσ hσ1 hcS,
      fun n => ControlInheritance.pro_rata_majority_persists g cS s0
        (ne_of_gt (by linarith)) n⟩

/-- **Quota incidence.** Raising the quota shrinks decisive sets and
grows blocking sets; at quota at least one nothing decides and
everything blocks; majority quota forbids two disjoint decisive
coalitions, minority quota permits them. Head-count quorums contrast:
both sides can reach `k` exactly when `2k ≤ n`. -/
theorem quota_tradeoff {w : ι → ℝ} (hw : ∀ i, 0 ≤ w i) :
    (∀ (q₁ q₂ : ℝ) (S : Finset ι), q₁ ≤ q₂ →
      Decisive w q₂ S → Decisive w q₁ S) ∧
    (∀ (q₁ q₂ : ℝ) (S : Finset ι), q₁ ≤ q₂ →
      Blocking w q₁ S → Blocking w q₂ S) ∧
    (∀ (q : ℝ) (S : Finset ι), 1 ≤ q →
      ¬ Decisive w q S ∧ Blocking w q S) ∧
    (∀ (q : ℝ) (S T : Finset ι), 1 / 2 ≤ q → Disjoint S T →
      ¬ (Decisive w q S ∧ Decisive w q T)) ∧
    (∃ (w : Fin 2 → ℝ) (S T : Finset (Fin 2)), Disjoint S T ∧
      Decisive w (1 / 3) S ∧ Decisive w (1 / 3) T) ∧
    (∀ k : ℕ, 2 * k ≤ Fintype.card ι →
      ∃ y no : ι → Bool,
        QuorumConsistency.Y y ∩ QuorumConsistency.N no = ∅ ∧
        k ≤ (QuorumConsistency.Y y).card ∧
        k ≤ (QuorumConsistency.N no).card) ∧
    (∀ (k f : ℕ) (y no : ι → Bool),
      (QuorumConsistency.Y y ∩ QuorumConsistency.N no).card ≤ f →
      Fintype.card ι + f < 2 * k →
      ¬ (k ≤ (QuorumConsistency.Y y).card ∧
        k ≤ (QuorumConsistency.N no).card)) := by
  have htot : 0 ≤ weight w Finset.univ := by
    unfold weight
    exact Finset.sum_nonneg fun j _ => hw j
  refine ⟨?_, ?_, ?_, fun q S T hq hST => quota_proper hw hq hST, ?_,
    fun k hk => by
      obtain ⟨y, no, h1, h2, h3⟩ :=
        QuorumConsistency.contradiction_possible (A := ι) hk
      refine ⟨y, no, ?_, h2, h3⟩
      convert h1 using 1
      ext a
      simp only [Finset.mem_inter],
    fun k f y no heq hk => by
      apply QuorumConsistency.no_contradiction (A := ι) _ hk
      convert heq using 2
      ext a
      simp only [Finset.mem_inter]⟩
  · intro q₁ q₂ S hq hdec
    unfold Decisive at *
    have hle := mul_le_mul_of_nonneg_right hq htot
    linarith
  · intro q₁ q₂ S hq hblock
    have h1 := (blocking_characterisation hw (q := q₁) (S := S)).1.mp hblock
    apply (blocking_characterisation hw (q := q₂) (S := S)).1.mpr
    have hle : (1 - q₂) * weight w Finset.univ ≤
        (1 - q₁) * weight w Finset.univ :=
      mul_le_mul_of_nonneg_right (by linarith) htot
    linarith
  · intro q S hq
    have hqtot : weight w Finset.univ ≤ q * weight w Finset.univ := by
      nth_rewrite 1 [← one_mul (weight w Finset.univ)]
      exact mul_le_mul_of_nonneg_right hq htot
    have hle : ∀ T : Finset ι, weight w T ≤ weight w Finset.univ := by
      intro T
      unfold weight
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ T)
        fun j _ _ => hw j
    constructor
    · intro hdec
      unfold Decisive at hdec
      have := hle S
      linarith
    · intro hdec
      unfold Decisive at hdec
      have := hle Sᶜ
      linarith
  · have htot2 : weight (fun _ : Fin 2 => (1 : ℝ)) Finset.univ = 2 := by
      norm_num [weight, Fin.sum_univ_two]
    have h0 : weight (fun _ : Fin 2 => (1 : ℝ)) {0} = 1 := by
      norm_num [weight]
    have h1 : weight (fun _ : Fin 2 => (1 : ℝ)) {1} = 1 := by
      norm_num [weight]
    refine ⟨fun _ => 1, {0}, {1}, by decide, ?_, ?_⟩
    · unfold Decisive
      rw [htot2, h0]
      norm_num
    · unfold Decisive
      rw [htot2, h1]
      norm_num

omit [DecidableEq ι] in
/-- **Concentration and coalition structure.** At shares summing to
one, singleton decisiveness is share above quota; a majority holder
decides and forces the Herfindahl index above `1/4`; no singleton
decisive at `q` bounds every share and the index by `q`. -/
theorem concentration_power_link {s : ι → ℝ} (hs0 : ∀ i, 0 ≤ s i)
    (hs : ∑ i, s i = 1) :
    (∀ (q : ℝ) (k : ι), Decisive s q {k} ↔ q < s k) ∧
    (∀ k : ι, 1 / 2 < s k →
      Decisive s (1 / 2) {k} ∧ 1 / 4 < CaptureConcentration.herf s) ∧
    (∀ q : ℝ, (∀ i, ¬ Decisive s q {i}) →
      (∀ i, s i ≤ q) ∧ CaptureConcentration.herf s ≤ q) := by
  have htot : weight s Finset.univ = 1 := hs
  refine ⟨fun q k => ?_, fun k hk => ⟨?_,
    CaptureConcentration.majority_floor hk⟩, fun q hq => ?_⟩
  · rw [single_decisive_iff, htot, mul_one]
  · rw [single_decisive_iff, htot, mul_one]
    exact hk
  · have hle : ∀ i, s i ≤ q := fun i => by
      by_contra h
      push Not at h
      exact hq i ((single_decisive_iff s q i).mpr (by
        rw [htot, mul_one]
        exact h))
    exact ⟨hle, CaptureConcentration.herfindahl_le_max hs0 hs hle⟩

open Classical in
/-- **Core boundary.** At equal weights on three owners and quota
`1/2` the decisive coalitions are exactly the Stage 863 majority
game's winning coalitions, and that game's core is empty: no
allocation is coalition-proof against all decisive coalitions. -/
theorem core_boundary_join :
    (∀ S : Finset (Fin 3), OwnershipFundCore.majorityGame3 S =
      if Decisive (fun _ : Fin 3 => (1 : ℝ)) (1 / 2) S then 1 else 0) ∧
    OwnershipFundCore.coreSet OwnershipFundCore.majorityGame3 = ∅ ∧
    (∀ x : Fin 3 → ℝ,
      ¬ OwnershipFundCore.IsInCore OwnershipFundCore.majorityGame3 x) ∧
    OwnershipFundCore.IsGrounded OwnershipFundCore.majorityGame3 := by
  obtain ⟨hground, hempty⟩ :=
    OwnershipFundCore.majority_blocking_empty_core_limit
  refine ⟨fun S => ?_, hempty, fun x hx => ?_, hground⟩
  · unfold OwnershipFundCore.majorityGame3 Decisive
    rw [show weight (fun _ : Fin 3 => (1 : ℝ)) Finset.univ = 3 from by
        norm_num [weight, Fin.sum_univ_three],
      show weight (fun _ : Fin 3 => (1 : ℝ)) S = (S.card : ℝ) from by
        simp [weight]]
    by_cases hcard : 2 ≤ S.card
    · rw [ite_eq_left hcard, ite_eq_left]
      have h2 : (2 : ℝ) ≤ S.card := by exact_mod_cast hcard
      linarith
    · rw [ite_eq_right hcard, ite_eq_right]
      push Not
      have h1 : S.card ≤ 1 := by omega
      have h1' : (S.card : ℝ) ≤ 1 := by exact_mod_cast h1
      linarith
  · simp [OwnershipFundCore.isInCore_iff, hempty] at hx

/-- **NEGATIVE: a blocking minority vetoes without enacting.** Blocking
without decisiveness is exactly the weight band
`[(1 - q) W, q W]`. Exhibited at weights `![2, 2, 3]` and quota `2/3`:
the weight-`3` holder blocks every change, cannot enact any, and the
complementary majority by weight and head count cannot enact either. -/
theorem blocking_minority_veto :
    (∀ (w : ι → ℝ) (q : ℝ) (S : Finset ι),
      Blocking w q S ∧ ¬ Decisive w q S ↔
        (1 - q) * weight w Finset.univ ≤ weight w S ∧
        weight w S ≤ q * weight w Finset.univ) ∧
    (Blocking ![2, 2, 3] (2 / 3) {2} ∧
     ¬ Decisive ![2, 2, 3] (2 / 3) {2} ∧
     ¬ Decisive ![2, 2, 3] (2 / 3) ({2} : Finset (Fin 3))ᶜ ∧
     weight ![2, 2, 3] {2} < weight ![2, 2, 3] Finset.univ / 2 ∧
     (1 / 2) * weight ![2, 2, 3] Finset.univ <
       weight ![2, 2, 3] ({2} : Finset (Fin 3))ᶜ) := by
  refine ⟨fun w q S => ?_, ?_⟩
  · have hcompl : weight w S + weight w Sᶜ = weight w Finset.univ := by
      unfold weight
      exact Finset.sum_add_sum_compl S w
    unfold Blocking Decisive
    push Not
    constructor
    · rintro ⟨h1, h2⟩
      constructor <;> linarith
    · rintro ⟨h1, h2⟩
      constructor <;> linarith
  · have htot : weight ![2, 2, 3] Finset.univ = 7 := by
      norm_num [weight, Fin.sum_univ_three]
    have hS : weight ![2, 2, 3] {2} = 3 := by
      norm_num [weight]
    have hcompl : weight ![2, 2, 3] ({2} : Finset (Fin 3))ᶜ = 4 := by
      have hset : ({2} : Finset (Fin 3))ᶜ = {0, 1} := by decide
      rw [hset]
      norm_num [weight, Finset.sum_pair]
    refine ⟨?_, ?_, ?_, by rw [hS, htot]; norm_num,
      by rw [hcompl, htot]; norm_num⟩
    · intro hdec
      unfold Decisive at hdec
      rw [htot, hcompl] at hdec
      norm_num at hdec
    · intro hdec
      unfold Decisive at hdec
      rw [htot, hS] at hdec
      norm_num at hdec
    · intro hdec
      unfold Decisive at hdec
      rw [htot, hcompl] at hdec
      norm_num at hdec

/-- **NEGATIVE: coalitions priced at today's weights expire.** Along
the capture path every coalition excluding the most patient type
eventually stops being decisive at any quota in `[1/2, 1)`. Exhibited:
`{0}` is minimal winning at shares `![3/5, 2/5]` and quota `1/2`, and
is not decisive at some later date under patience `![1, 2]`. -/
theorem coalition_not_stable_aux.{u} {κ : Type u} [Fintype κ] [DecidableEq κ]
    (γ : ℝ) (β x0 : κ → ℝ) (i : κ) (S : Finset κ)
    (hγ : 0 ≤ γ) (hβ : ∀ j, 0 < β j) (hx0 : VotedOwnership.Simplex x0)
    (hi0 : 0 < x0 i) (hmax : ∀ j, j ≠ i → β j < β i) (hiS : i ∉ S)
    (q : ℝ) (hq1 : 1 / 2 ≤ q) (hq2 : q < 1) :
    ∀ᶠ t in Filter.atTop,
      ¬ Decisive (UnequalPatienceComputeGE.sharePath γ 1 β x0 t) q S := by
  have : Nonempty κ := ⟨i⟩
  obtain ⟨hsimplex, -, -⟩ := UnequalPatienceComputeGE.share_dynamics
    (γ := γ) (lam := 1) (β := β) (x0 := x0) hγ (by norm_num)
    (le_refl 1) hβ hx0
  obtain ⟨-, hnonblock, -⟩ := coalition_dynamics.{u, 0} (ι := κ) (γ := γ)
    (β := β) (x0 := x0) (i := i) hγ hβ hx0 hi0 hmax
  have hdisj : Disjoint S Sᶜ :=
    Finset.disjoint_left.mpr (fun a haS haC => by
      simp only [Finset.mem_compl] at haC
      exact haC haS)
  filter_upwards [hnonblock S hiS q hq2] with t ht
  intro hdec
  apply ht
  intro hcompl
  exact quota_proper (fun j => (hsimplex t).1 j) hq1 hdisj ⟨hdec, hcompl⟩

theorem coalition_not_stable :
    (∀ (γ : ℝ) (β x0 : ι → ℝ) (i : ι) (S : Finset ι),
      0 ≤ γ → (∀ j, 0 < β j) → VotedOwnership.Simplex x0 → 0 < x0 i →
      (∀ j, j ≠ i → β j < β i) → i ∉ S →
      ∀ q : ℝ, 1 / 2 ≤ q → q < 1 →
      ∀ᶠ t in Filter.atTop,
        ¬ Decisive (UnequalPatienceComputeGE.sharePath γ 1 β x0 t) q S) ∧
    (MinimalWinning ![3 / 5, 2 / 5] (1 / 2) {0} ∧
     ∃ t, ¬ Decisive
       (UnequalPatienceComputeGE.sharePath 0 1 ![1, 2] ![3 / 5, 2 / 5] t)
       (1 / 2) {0}) := by
  refine ⟨fun γ β x0 i S hγ hβ hx0 hi0 hmax hiS q hq1 hq2 =>
    coalition_not_stable_aux γ β x0 i S hγ hβ hx0 hi0 hmax hiS q hq1 hq2,
    ?_, ?_⟩
  · refine ⟨?_, fun j hj hdec => ?_⟩
    · unfold Decisive
      norm_num [weight, Fin.sum_univ_two, Finset.sum_singleton]
    · rw [Finset.mem_singleton] at hj
      subst hj
      have herase : ({0} : Finset (Fin 2)).erase 0 = ∅ := by simp
      rw [herase] at hdec
      unfold Decisive at hdec
      norm_num [weight, Fin.sum_univ_two] at hdec
  · have hβ : ∀ j : Fin 2, 0 < (![1, 2] : Fin 2 → ℝ) j := by
      intro j
      fin_cases j <;> norm_num
    have hx0 : VotedOwnership.Simplex (![3 / 5, 2 / 5] : Fin 2 → ℝ) := by
      refine ⟨fun j => ?_, by norm_num [Fin.sum_univ_two]⟩
      fin_cases j <;> norm_num
    have hi0 : 0 < (![3 / 5, 2 / 5] : Fin 2 → ℝ) 1 := by
      simp only [Matrix.cons_val_one]
      norm_num
    have hmax : ∀ j : Fin 2, j ≠ 1 →
        (![1, 2] : Fin 2 → ℝ) j < (![1, 2] : Fin 2 → ℝ) 1 := by
      intro j hj
      fin_cases j
      · norm_num
      · exact absurd rfl hj
    exact (coalition_not_stable_aux (κ := Fin 2) 0 ![1, 2] ![3 / 5, 2 / 5]
      1 {0} (le_refl 0) hβ hx0 hi0
      hmax (by decide) (1 / 2 : ℝ) (le_refl (1 / 2 : ℝ))
        (by norm_num : (1 / 2 : ℝ) < 1)).exists


/-- **Composition with Stages 1227 and 1228.** On the retaken-vote
path of a patience vote, crossing one half captures the rule.
The most patient type is then decisive, minimal winning and
blocking at quota `1 / 2` at every later date. Eventually it is
decisive at every quota below one. Shares stay on the simplex and
the voted rule stays on the ballot at every date. -/
theorem retaken_vote_coalition_capture [Nonempty ι]
    (p : UnequalPatienceComputeVoting.PatienceVote ι) {i : ι}
    (hγ : 0 ≤ p.γ) (hlo0 : 0 ≤ p.lo) (hlo1 : p.lo ≤ 1)
    (hβ : ∀ j, 0 < p.β j) (hx0 : VotedOwnership.Simplex p.x0)
    (hi0 : 0 < p.x0 i) (hmax : ∀ j, j ≠ i → p.β j < p.β i)
    (T : ℕ) (hcross : 1 / 2 <
      RepeatedComputeIssuanceVoting.votePath
        (UnequalPatienceComputeVoting.toRepeated p) T i) :
    (∀ t, T ≤ t →
      RepeatedComputeIssuanceVoting.lamAt
          (UnequalPatienceComputeVoting.toRepeated p) t = 1 ∧
        Decisive (RepeatedComputeIssuanceVoting.votePath
          (UnequalPatienceComputeVoting.toRepeated p) t) (1 / 2) {i} ∧
        MinimalWinning (RepeatedComputeIssuanceVoting.votePath
          (UnequalPatienceComputeVoting.toRepeated p) t) (1 / 2) {i} ∧
        Blocking (RepeatedComputeIssuanceVoting.votePath
          (UnequalPatienceComputeVoting.toRepeated p) t) (1 / 2) {i}) ∧
    (∀ q : ℝ, q < 1 → ∀ᶠ t in Filter.atTop,
      Decisive (RepeatedComputeIssuanceVoting.votePath
        (UnequalPatienceComputeVoting.toRepeated p) t) q {i}) ∧
    (∀ t, VotedOwnership.Simplex
        (RepeatedComputeIssuanceVoting.votePath
          (UnequalPatienceComputeVoting.toRepeated p) t) ∧
      (RepeatedComputeIssuanceVoting.lamAt
          (UnequalPatienceComputeVoting.toRepeated p) t = p.lo ∨
        RepeatedComputeIssuanceVoting.lamAt
          (UnequalPatienceComputeVoting.toRepeated p) t = 1)) := by
  have hcap := UnequalPatienceComputeVoting.eventual_rule_capture
    p hγ hlo0 hlo1 hβ hx0 hi0 hmax
  have hpath : ∀ t, VotedOwnership.Simplex
        (RepeatedComputeIssuanceVoting.votePath
          (UnequalPatienceComputeVoting.toRepeated p) t) ∧
      (RepeatedComputeIssuanceVoting.lamAt
          (UnequalPatienceComputeVoting.toRepeated p) t = p.lo ∨
        RepeatedComputeIssuanceVoting.lamAt
          (UnequalPatienceComputeVoting.toRepeated p) t = 1) :=
    fun t =>
      let h := RepeatedComputeIssuanceVoting.vote_path_simplex
        (UnequalPatienceComputeVoting.toRepeated p) i hγ hlo0 hlo1
        (fun _ j => (hβ j).le) (fun _ => hβ i) hx0 hi0 t
      ⟨h.1, h.2.2.1⟩
  obtain ⟨hlater, hlim, -⟩ := hcap.1 T hcross
  refine ⟨fun t ht => ?_, fun q hq => ?_, hpath⟩
  · obtain ⟨hlam, hshare⟩ := hlater t ht
    have hsimp := (hpath t).1
    have hlink := concentration_power_link hsimp.1 hsimp.2
    have hdec : Decisive (RepeatedComputeIssuanceVoting.votePath
        (UnequalPatienceComputeVoting.toRepeated p) t) (1 / 2) {i} :=
      (hlink.2.1 i hshare).1
    have hmin : MinimalWinning
        (RepeatedComputeIssuanceVoting.votePath
          (UnequalPatienceComputeVoting.toRepeated p) t) (1 / 2) {i} := by
      have hmw := minimal_winning_exists hsimp.1 hdec
      refine (hmw.2.2.1 i (by norm_num)).mpr ?_
      have htot : weight (RepeatedComputeIssuanceVoting.votePath
          (UnequalPatienceComputeVoting.toRepeated p) t)
          Finset.univ = 1 := hsimp.2
      rw [htot, mul_one]
      exact hshare
    have hblock : Blocking (RepeatedComputeIssuanceVoting.votePath
        (UnequalPatienceComputeVoting.toRepeated p) t) (1 / 2) {i} := by
      have hchar := blocking_characterisation hsimp.1
        (q := (1 / 2 : ℝ)) (S := {i})
      refine hchar.1.mpr ?_
      have htot : weight (RepeatedComputeIssuanceVoting.votePath
          (UnequalPatienceComputeVoting.toRepeated p) t)
          Finset.univ = 1 := hsimp.2
      have hsing : weight (RepeatedComputeIssuanceVoting.votePath
          (UnequalPatienceComputeVoting.toRepeated p) t) {i}
          = RepeatedComputeIssuanceVoting.votePath
            (UnequalPatienceComputeVoting.toRepeated p) t i := by
        simp [weight]
      rw [htot, hsing]
      linarith
    exact ⟨hlam, hdec, hmin, hblock⟩
  · filter_upwards [hlim.eventually (Ioi_mem_nhds hq)] with t ht
    have hsimp := (hpath t).1
    exact ((concentration_power_link hsimp.1 hsimp.2).1 q i).mpr ht

#print axioms ComputeGovernanceCoalitions.Blocking
#print axioms ComputeGovernanceCoalitions.MinimalWinning
#print axioms ComputeGovernanceCoalitions.decisiveAt
#print axioms ComputeGovernanceCoalitions.blocking_characterisation
#print axioms ComputeGovernanceCoalitions.minimal_winning_exists
#print axioms ComputeGovernanceCoalitions.coalition_dynamics
#print axioms ComputeGovernanceCoalitions.quota_tradeoff
#print axioms ComputeGovernanceCoalitions.concentration_power_link
#print axioms ComputeGovernanceCoalitions.core_boundary_join
#print axioms ComputeGovernanceCoalitions.blocking_minority_veto
#print axioms ComputeGovernanceCoalitions.coalition_not_stable_aux
#print axioms ComputeGovernanceCoalitions.coalition_not_stable
#print axioms ComputeGovernanceCoalitions.retaken_vote_coalition_capture

end ComputeGovernanceCoalitions
