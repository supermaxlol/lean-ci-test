/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import ConstitutionalSafeguards
import AmendmentCycles
import ViabilityForever
import DynamicOwnershipVoteCaps

/-!
# Entrenchment (Stage 1289)

Which constitutional locks make the governed economy stable
*forever*? "Stable" is decomposed before it is proved, because
the base contains stable-but-bad states: closure is absorbing
(Stage 1268), capture is valid (Stage 1230), quota one is
paralysis (Stage 1267). The senses distinguished here are
absorption (every successor path eventually constant),
non-paralysis (a unanimous challenger can still amend),
invariance (a safeguarded set is forward-invariant), and
viability (Stage 1275's cumulative criterion). The headline is
absorption plus non-paralysis; invariance and viability are
separate legs, and stability is never mere constancy.

The engine is `potential_eventually_constant`: on a finite menu,
a successor path whose every adoption strictly increases a
potential is eventually constant. A stabilising amendment quota
— no coalition missing one holder decisive — forces every
adopting coalition to be the whole electorate, so adoption is
unanimous strict preference and the payoff sum is a potential
(`supermajority_absorption`, the path form of Stage 1267
`supermajority_stable_choice`). On the simplex the stabilising
condition at quota `q` is exactly `1 - x i ≤ q` for every
holder (`stabilising_iff_quota`), so a share floor `x i ≥ f > 0`
maintained at every date makes any fixed quota in `[1 - f, 1)`
stabilising forever and non-paralysing
(`floor_quota_lock`, `entrenchment_headline`). The lock is the
interval, not "higher is better": at `q = 1` nothing decides
(Stage 1267 `quota_one_paralysis`), and the price inside the
interval is status-quo bias (Stage 1267
`stability_is_status_quo_bias`).

The converse is the headline NEGATIVE. Without a floor, every
fixed quota below one eventually fails under concentration:
Stage 1230 `amendment_under_concentration` has the most patient
type amending alone eventually at any `amendQuota < 1`, and
`no_floor_fixed_quota_fails` exhibits, for every quota in
`[0, 1)`, simplex shares at which a singleton is already
decisive and the complementary holder sits below the floor the
quota would need. Fixed-quota entrenchment plus non-paralysis
plus forever therefore requires a maintained share floor (or a
menu restriction, or channel payoffs in the sense of Stage
1267 `channel_single_crossing`); the necessity is relative to
that stated class — abstract payoff, agenda free to propose
unlocking, shares free to concentrate.

The remaining locks are classified, not bundled. A safeguarded
menu (Stage 1269) gives invariance — the floor is preserved at
every date because violating regimes were removed from the
reachable set — but not absorption: NEGATIVE
`floor_not_stability` exhibits the Stage 1267 cycle
constitutions all safeguarded at amendment floor `1 / 2`, still
cycling under majority rule. The floor prevents closure, not
cycling. Appeal and separation are per-date gates, not path
locks: Stage 1234 `appeal_theatre` and Stage 1236
`separation_not_stability` stand, and standing is lost when a
holder's share falls below the threshold — concentration again.
A vote cap prevents singleton capture only while the cap holds
and leaves a veto player (Stage 1231
`cap_not_decentralisation`, transported in
`entrenchment_regressions`). Delay is not a lock: decisiveness
is invariant in it (Stage 1230 `delay_protects_minority`) and
finite delay postpones without preventing.

Principal NEGATIVE `self_entrenchment_impossible`: no lock
internal to the constitution fields is self-enforcing against a
decisive coalition plus an agenda proposing to unlock. A
coalition decisive at the current `amendQuota` lowers
`amendQuota` itself, to any value, in one valid entrenched step
(Stage 1269 `safeguards_amendable`, Stage 1230
`entrenchment_not_protection`). The safeguarded menu works by
removing low-quota constitutions from the reachable set; that
removal is the supplied primitive, stated plainly. Unanimous
unlocking under a stabilising quota is the non-paralysis
feature, distinguished from majority or minority
capture-unlocking.

Finally stability is not viability: a constitution path can be
eventually constant while its governance cost path violates
Stage 1275's cumulative slack criterion, and then the governed
budget is not viable forever (`stable_not_viable`, contrapositive
of Stage 1275 `governance_cost_preserves_forever`). No clearing
conclusion follows from governance stability either (Stage 1253
`median_blocks_clearing` retained).

**Results.** `potential_eventually_constant`; `Absorbing` and
`NonParalysing` as the named stability senses;
`stabilising_iff_quota`; `floor_quota_lock`;
`supermajority_absorption`; `entrenchment_headline` (floor
maintained plus quota in `[1 - f, 1)` gives absorption,
non-paralysis and the stabilising condition at every date);
NEGATIVEs `no_floor_fixed_quota_fails`, `floor_not_stability`,
`self_entrenchment_impossible`, `stable_not_viable`;
`entrenchment_regressions`; `entrenchment_witness`.

**Built on.** Stage 1267 `AmendmentCycles` (`majority_cycle`,
`supermajority_stable_choice`, `quota_one_paralysis`,
`stability_is_status_quo_bias`, `channel_single_crossing`);
Stage 1269 `ConstitutionalSafeguards` (`Safeguarded`,
`safeguarded_successor_preserves_floor`,
`safeguard_amendment_needs_unanimity`, `safeguards_amendable`);
Stage 1230 `ComputeConstitutionalAmendments`
(`entrenchment_binds`, `amendment_under_concentration`,
`entrenchment_not_protection`, `delay_protects_minority`);
Stage 1234 `appeal_theatre`; Stage 1231
`cap_not_decentralisation`; Stage 1275 `ViabilityForever`
(`governance_cost_preserves_forever`); Stage 1081 `VotingPower`
(`Decisive`, `weight`, `decisive_mono`); `VotedOwnership.Simplex`.

**Status: PARTIAL.** The classification is proved for abstract
payoff, a finite menu, a supplied agenda and a share path whose
floor maintenance is a named hypothesis (the Stage 1285/1286
interface), not derived here. Stage 1288's infinite-cycle
module is not landed at drafting time, so the cycle leg is
Stage 1267's majority cycle, not a Markov successor cycle; the
potential lemma is stated here as its single home and Stage
1288's channel-acyclicity leg should cite it rather than
restate it.

**Not claimed.** That any lock is self-enforcing; that the
share floor is maintained by the economy rather than assumed;
that stability implies viability, welfare or clearing; that
necessity of the floor holds outside the stated class
(abstract payoff, unlocking agenda, concentrating shares);
anything about identity or Sybil resistance behind a vote cap.
-/

namespace Entrenchment

open Finset

variable {G : Type*} [Fintype G]
variable {I : Type*} [Fintype I] [DecidableEq I]

/-- Absorption: a successor path is eventually constant. This
is one sense of "stable forever", distinguished from invariance,
non-paralysis and viability in the header; a constant path at a
closed or captured constitution satisfies it, which is why it
is never stated alone as the goal. -/
def Absorbing (c : ℕ → G) : Prop :=
  ∃ T : ℕ, ∀ t : ℕ, T ≤ t → c t = c T

#print axioms Entrenchment.Absorbing

/-- Non-paralysis at shares `x` and quota `q`: the whole
electorate is decisive, so a unanimous challenger can still
amend. At quota one on the simplex this fails (Stage 1267
`quota_one_paralysis`); a lock that only ever says no is
paralysis, not entrenchment. -/
def NonParalysing (x : I → ℝ) (q : ℝ) : Prop :=
  VotingPower.Decisive x q Finset.univ

#print axioms Entrenchment.NonParalysing

/-- **Potential absorption.** On a finite menu, a successor
path whose every step is either constancy or a strict increase
of a potential `Φ` is eventually constant. The potential is
monotone along the path and attains its maximum over the
(finite) range at some date `T`; after `T` no strict increase
is possible, so every step is constancy. Both positive locks
below are instances; a cycle is a contrapositive exhibit, since
no potential can strictly increase around a cycle. -/
theorem potential_eventually_constant
    (Φ : G → ℝ) (c : ℕ → G)
    (hstep : ∀ t : ℕ, c (t + 1) = c t ∨ Φ (c t) < Φ (c (t + 1))) :
    Absorbing c := by
  have hle : ∀ t : ℕ, Φ (c t) ≤ Φ (c (t + 1)) := by
    intro t
    rcases hstep t with h | h
    · rw [h]
    · exact le_of_lt h
  have hmono : ∀ s t : ℕ, s ≤ t → Φ (c s) ≤ Φ (c t) := by
    intro s t hst
    obtain ⟨k, rfl⟩ := Nat.le.dest hst
    clear hst
    induction k with
    | zero => exact le_rfl
    | succ k ih =>
      exact le_trans ih (by
        have h := hle (s + k)
        rwa [show s + (k + 1) = (s + k) + 1 by ring])
  have hfin : (Set.range c).Finite :=
    Set.Finite.subset Set.finite_univ (Set.subset_univ _)
  obtain ⟨g, hg, hmax⟩ := Finset.exists_max_image
    hfin.toFinset Φ
    ⟨c 0, by rw [Set.Finite.mem_toFinset]; exact ⟨0, rfl⟩⟩
  rw [Set.Finite.mem_toFinset] at hg
  obtain ⟨T, rfl⟩ := hg
  have hΦ : ∀ t : ℕ, T ≤ t → Φ (c t) = Φ (c T) := by
    intro t ht
    exact le_antisymm
      (hmax (c t) (by
        rw [Set.Finite.mem_toFinset]
        exact ⟨t, rfl⟩))
      (hmono T t ht)
  refine ⟨T, fun t ht => ?_⟩
  induction t, ht using Nat.le_induction with
  | base => rfl
  | succ t ht ih =>
    rcases hstep t with h | h
    · rw [h, ih]
    · have h1 := hΦ t ht
      have h2 := hΦ (t + 1) (le_trans ht (Nat.le_succ t))
      linarith

#print axioms Entrenchment.potential_eventually_constant

/-- **The stabilising condition is exact quota arithmetic.**
On the simplex, no coalition missing one holder is decisive at
quota `q` if and only if `1 - x i ≤ q` for every holder: the
weight of `univ \ {i}` is `1 - x i` and decisiveness is
strict, so equality already stabilises. This is the arithmetic
behind Stage 1267's condition and Stage 1269's
`safeguard_amendment_needs_unanimity`. -/
theorem stabilising_iff_quota
    (x : I → ℝ) (hsum : ∑ i, x i = 1) (q : ℝ) :
    (∀ i : I, ¬ VotingPower.Decisive x q (Finset.univ \ {i})) ↔
      ∀ i : I, 1 - x i ≤ q := by
  have htot : VotingPower.weight x Finset.univ = 1 := hsum
  have hcompl : ∀ i : I,
      VotingPower.weight x (Finset.univ \ {i}) = 1 - x i := by
    intro i
    have h := Finset.add_sum_erase Finset.univ x
      (Finset.mem_univ i)
    rw [hsum] at h
    unfold VotingPower.weight
    rw [Finset.sdiff_singleton_eq_erase]
    linarith
  constructor
  · intro h i
    have hi := h i
    unfold VotingPower.Decisive at hi
    rw [htot, hcompl i, mul_one] at hi
    exact le_of_not_gt hi
  · intro h i hdec
    unfold VotingPower.Decisive at hdec
    rw [htot, hcompl i, mul_one] at hdec
    exact absurd hdec (not_lt_of_ge (h i))

#print axioms Entrenchment.stabilising_iff_quota

/-- **A share floor makes a fixed quota a forever lock.** If
every holder's share is at least `f`, shares sum to one, and
the quota lies in `[1 - f, 1)`, then no coalition missing one
holder is decisive — every decisive coalition is the whole
electorate — and the whole electorate is decisive, so the lock
absorbs without paralysing. Feasible exactly when `f > 0`
makes the interval nonempty; the interval, not the height of
the quota, is the lock. -/
theorem floor_quota_lock
    (x : I → ℝ) (hsum : ∑ i, x i = 1)
    (f q : ℝ) (hf : ∀ i : I, f ≤ x i)
    (hqlo : 1 - f ≤ q) (hqhi : q < 1) :
    (∀ i : I, ¬ VotingPower.Decisive x q (Finset.univ \ {i})) ∧
      NonParalysing x q := by
  refine ⟨(stabilising_iff_quota x hsum q).2
    (fun i => le_trans (by linarith [hf i]) hqlo), ?_⟩
  unfold NonParalysing VotingPower.Decisive
  have htot : VotingPower.weight x Finset.univ = 1 := hsum
  rw [htot, mul_one]
  exact hqhi

#print axioms Entrenchment.floor_quota_lock

/-- **A stabilising quota absorbs.** At non-negative shares
satisfying the stabilising condition, any successor path on a
finite menu whose adoptions are carried by a decisive
coalition strictly preferring the successor is eventually
constant, for any agenda: the adopting coalition must be the
whole electorate (Stage 1269's argument), so the payoff sum
strictly increases and `potential_eventually_constant`
applies. The price is status-quo bias (Stage 1267
`stability_is_status_quo_bias`), recorded, not hidden. -/
theorem supermajority_absorption [Nonempty I]
    (pay : G → I → ℝ) (x : I → ℝ) (hx : ∀ i, 0 ≤ x i) (q : ℝ)
    (hstab : ∀ i : I,
      ¬ VotingPower.Decisive x q (Finset.univ \ {i}))
    (c : ℕ → G)
    (hstep : ∀ t : ℕ, c (t + 1) = c t ∨
      ∃ S : Finset I, VotingPower.Decisive x q S ∧
        ∀ i ∈ S, pay (c t) i < pay (c (t + 1)) i) :
    Absorbing c := by
  apply potential_eventually_constant (fun g => ∑ i, pay g i) c
  intro t
  rcases hstep t with h | ⟨S, hdec, hpref⟩
  · exact Or.inl h
  · right
    have hS : S = Finset.univ := by
      by_contra hne
      obtain ⟨i, -, hi⟩ := Finset.exists_of_ssubset
        (Finset.ssubset_univ_iff.mpr hne)
      exact hstab i (VotingPower.decisive_mono hx
        (fun j hj => Finset.mem_sdiff.mpr
          ⟨Finset.mem_univ j, fun hji =>
            hi (Finset.mem_singleton.mp hji ▸ hj)⟩) hdec)
    obtain ⟨i₀⟩ := ‹Nonempty I›
    exact Finset.sum_lt_sum
      (fun i _ => le_of_lt (hpref i (hS ▸ Finset.mem_univ i)))
      ⟨i₀, Finset.mem_univ i₀,
        hpref i₀ (hS ▸ Finset.mem_univ i₀)⟩

#print axioms Entrenchment.supermajority_absorption

/-- **Headline: floor plus quota interval is stable forever,
in the absorption-plus-non-paralysis sense.** Along a share
path on the simplex with a maintained floor `f` — maintenance
is a named hypothesis, the Stage 1285/1286 interface, not
derived here — at any fixed quota in `[1 - f, 1)`, every
successor path whose adoptions are carried by a coalition
decisive at that date's shares is eventually constant, the
whole electorate is decisive at every date, and no coalition
missing one holder ever is. Each conjunct of the hypothesis
set is matched to a NEGATIVE below when dropped. -/
theorem entrenchment_headline [Nonempty I]
    (pay : G → I → ℝ) (x : ℕ → I → ℝ)
    (hsum : ∀ t : ℕ, ∑ i, x t i = 1)
    (f q : ℝ) (hf : ∀ t : ℕ, ∀ i : I, f ≤ x t i)
    (hqlo : 1 - f ≤ q) (hqhi : q < 1)
    (c : ℕ → G)
    (hstep : ∀ t : ℕ, c (t + 1) = c t ∨
      ∃ S : Finset I, VotingPower.Decisive (x t) q S ∧
        ∀ i ∈ S, pay (c t) i < pay (c (t + 1)) i) :
    Absorbing c ∧
      (∀ t : ℕ, NonParalysing (x t) q) ∧
      (∀ t : ℕ, ∀ i : I,
        ¬ VotingPower.Decisive (x t) q (Finset.univ \ {i})) := by
  have hlock : ∀ t : ℕ,
      (∀ i : I,
        ¬ VotingPower.Decisive (x t) q (Finset.univ \ {i})) ∧
        NonParalysing (x t) q :=
    fun t => floor_quota_lock (x t) (hsum t) f q (hf t) hqlo hqhi
  refine ⟨?_, fun t => (hlock t).2, fun t => (hlock t).1⟩
  apply potential_eventually_constant (fun g => ∑ i, pay g i) c
  intro t
  rcases hstep t with h | ⟨S, hdec, hpref⟩
  · exact Or.inl h
  · right
    have hx : ∀ i, 0 ≤ x t i := by
      intro i
      have hfi := hf t i
      have hq : (0 : ℝ) ≤ 1 - q := by linarith
      have : (0 : ℝ) ≤ f := by linarith
      linarith
    have hS : S = Finset.univ := by
      by_contra hne
      obtain ⟨i, -, hi⟩ := Finset.exists_of_ssubset
        (Finset.ssubset_univ_iff.mpr hne)
      exact (hlock t).1 i (VotingPower.decisive_mono hx
        (fun j hj => Finset.mem_sdiff.mpr
          ⟨Finset.mem_univ j, fun hji =>
            hi (Finset.mem_singleton.mp hji ▸ hj)⟩) hdec)
    obtain ⟨i₀⟩ := ‹Nonempty I›
    exact Finset.sum_lt_sum
      (fun i _ => le_of_lt (hpref i (hS ▸ Finset.mem_univ i)))
      ⟨i₀, Finset.mem_univ i₀,
        hpref i₀ (hS ▸ Finset.mem_univ i₀)⟩

#print axioms Entrenchment.entrenchment_headline

/-- **NEGATIVE: without a floor, every fixed quota fails.**
For every quota in `[0, 1)` there are simplex shares on two
holders at which a singleton is already decisive — it amends
alone, entrenched or not — and the other holder sits below
`(1 - q) / 2`, under any floor the quota interval would need.
Stage 1230 `amendment_under_concentration` is the dynamic
form: under unequal patience the most patient type reaches
such shares eventually at any `amendQuota < 1`. Entrenchment
binds only while blockers stay blocking (Stage 1230
`entrenchment_binds`). -/
theorem no_floor_fixed_quota_fails :
    ∀ q : ℝ, 0 ≤ q → q < 1 →
      ∃ x : Fin 2 → ℝ, VotedOwnership.Simplex x ∧
        VotingPower.Decisive x q {0} ∧
        x 1 < (1 - q) / 2 := by
  intro q hq0 hq1
  refine ⟨![(3 + q) / 4, (1 - q) / 4], ⟨?_, ?_⟩, ?_, ?_⟩
  · intro i
    fin_cases i <;> simp <;> linarith
  · simp only [Fin.sum_univ_two, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.head_cons]
    ring
  · have htot : VotingPower.weight ![((3 + q) / 4), (1 - q) / 4]
        Finset.univ = 1 := by
      unfold VotingPower.weight
      simp only [Fin.sum_univ_two, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.head_cons]
      ring
    unfold VotingPower.Decisive
    rw [htot, mul_one]
    unfold VotingPower.weight
    simp only [Finset.sum_singleton, Matrix.cons_val_zero]
    linarith
  · simp
    linarith

#print axioms Entrenchment.no_floor_fixed_quota_fails

-- Classical decidability for the constitution menu finset,
-- as in Stage 1267 `majority_cycle`; statement unchanged.
open Classical in
/-- **NEGATIVE: a safeguarded floor is invariance, not
absorption.** The Stage 1267 cycle constitutions are all
safeguarded at amendment floor `1 / 2` with empty entry floor,
yet majority rule still cycles among them and none is
unbeaten. The safeguarded menu (Stage 1269) prevents closure
by removing violating regimes from the reachable set; it does
not prevent cycling inside the safeguarded set. Floor and
quota interval do different work, and neither substitutes for
the other. -/
theorem floor_not_stability :
    ∃ sg : ConstitutionalSafeguards.Safeguards (Fin 3),
      (∀ c ∈ ({AmendmentCycles.cycleA, AmendmentCycles.cycleB,
          AmendmentCycles.cycleC} :
          Finset ComputeConstitutionalAmendments.Constitution),
        ConstitutionalSafeguards.Safeguarded sg
          AmendmentCycles.cycleShares c
          ⟨Finset.univ, Finset.univ, 1 / 2, 0⟩) ∧
      VotingRulesOnMenu.Beats VotingRulesOnMenu.majorityRule
        AmendmentCycles.cyclePay AmendmentCycles.cycleShares
        AmendmentCycles.cycleA AmendmentCycles.cycleB ∧
      VotingRulesOnMenu.Beats VotingRulesOnMenu.majorityRule
        AmendmentCycles.cyclePay AmendmentCycles.cycleShares
        AmendmentCycles.cycleB AmendmentCycles.cycleC ∧
      VotingRulesOnMenu.Beats VotingRulesOnMenu.majorityRule
        AmendmentCycles.cyclePay AmendmentCycles.cycleShares
        AmendmentCycles.cycleC AmendmentCycles.cycleA := by
  refine ⟨⟨∅, 0, 1 / 2,
    ⟨∅, 0, 1, 2, Finset.univ⟩,
    ⟨by simp, by simp, by simp, by decide, by decide,
      by decide⟩⟩, ?_,
    AmendmentCycles.majority_cycle.1,
    AmendmentCycles.majority_cycle.2.1,
    AmendmentCycles.majority_cycle.2.2.1⟩
  intro c hc
  simp only [Finset.mem_insert, Finset.mem_singleton] at hc
  refine ⟨Finset.empty_subset _, fun i hi => by simp at hi, ?_⟩
  rcases hc with rfl | rfl | rfl <;>
    norm_num [AmendmentCycles.cycleA, AmendmentCycles.cycleB,
      AmendmentCycles.cycleC]

#print axioms Entrenchment.floor_not_stability

/-- **NEGATIVE (principal): no self-entrenchment.** A
coalition decisive at the current amendment quota lowers
`amendQuota` itself — to any value whatsoever — in one valid
entrenched amendment step, version incrementing. No lock
internal to the constitution fields is self-enforcing against
a decisive coalition plus an agenda proposing to unlock
(Stage 1269 `safeguards_amendable`, Stage 1230
`entrenchment_not_protection`). What the safeguarded menu
adds is removal of low-quota constitutions from the reachable
set, a supplied primitive; unanimous unlocking under a
stabilising quota is non-paralysis, not capture. -/
theorem self_entrenchment_impossible :
    ∀ (x : I → ℝ)
        (c : ComputeConstitutionalAmendments.Constitution)
        (S : Finset I) (q' : ℝ),
      VotingPower.Decisive x c.amendQuota S →
      ComputeConstitutionalAmendments.Amends x c
          ⟨fun c' => { c' with amendQuota := q' }, 0, true⟩ S ∧
        (ComputeConstitutionalAmendments.applyAmendment c
          ⟨fun c' => { c' with amendQuota := q' }, 0,
            true⟩).amendQuota = q' ∧
        (ComputeConstitutionalAmendments.applyAmendment c
          ⟨fun c' => { c' with amendQuota := q' }, 0,
            true⟩).version = c.version + 1 :=
  (ConstitutionalSafeguards.safeguards_amendable (I := I)).1

#print axioms Entrenchment.self_entrenchment_impossible

/-- **NEGATIVE: stability is not viability.** If cumulative
governance cost ever exceeds Stage 1246's viability slack,
the governed budget is not viable forever — whatever the
constitution path does, eventually constant or not. The
contrapositive of Stage 1275
`governance_cost_preserves_forever`: procedural stability
with an unaffordable audit and governance bill is a stable
route to insolvency, and no clearing conclusion follows from
governance stability (Stage 1253 `median_blocks_clearing`). -/
theorem stable_not_viable
    (b : ComputeFirmBudgetPath.Budget)
    (Kc I δw δr δo : ℕ → ℝ) (Clearing : ℕ → Prop) (B : ℝ)
    (cost : ℕ → ℝ) (hc : ∀ t, 0 ≤ cost t) (t : ℕ)
    (hexceed : ComputeEquilibriumViability.viabilitySlack b t <
      ∑ s ∈ Finset.range t, cost s) :
    ¬ ViabilityForever.ViableForever
      (ComputeEquilibriumViability.governanceBudget b cost)
      Kc I δw δr δo Clearing B := by
  intro h
  have h2 := (ViabilityForever.governance_cost_preserves_forever
    (b := b) (Kc := Kc) (I := I) (δw := δw) (δr := δr)
    (δo := δo) (Clearing := Clearing) (B := B) cost hc).1 h
  linarith [h2.2 t]

#print axioms Entrenchment.stable_not_viable

/-- **Regressions: the per-date gates and the degenerate
ends.** Quota one paralyses (Stage 1267); the small holder
has no appeal standing at threshold `1 / 2` (Stage 1234
`appeal_theatre` — appeal is a per-date gate whose standing
concentration removes); under a vote cap no singleton is
decisive yet pairs containing the capped holder are, so a
veto player remains (Stage 1231 `cap_not_decentralisation` —
the cap alone is not a forever lock, and identity behind it
is supplied). Delay adds nothing: decisiveness is invariant
in it (Stage 1230 `delay_protects_minority`, cited in the
header). -/
theorem entrenchment_regressions :
    (∀ (pay : ComputeConstitutionalAmendments.Constitution
          → I → ℝ)
        (x : I → ℝ), (∀ i, 0 ≤ x i) →
        ∀ c c' : ComputeConstitutionalAmendments.Constitution,
        ¬ VotingRulesOnMenu.Beats
          (VotingRulesOnMenu.supermajorityRule 1) pay x c' c) ∧
    (¬ ComputeGovernanceAppeals.Standing
        (![3 / 5, 2 / 5] : Fin 2 → ℝ) (1 / 2) 1) ∧
    (VotingPower.Decisive
        (DynamicOwnershipVoteCaps.cappedWeights (2 / 5)
          ![3 / 5, 1 / 5, 1 / 5]) (1 / 2) {0, 1} ∧
      ∀ i, ¬ VotingPower.Decisive
        (DynamicOwnershipVoteCaps.cappedWeights (2 / 5)
          ![3 / 5, 1 / 5, 1 / 5]) (1 / 2) {i}) := by
  refine ⟨fun pay x hx c c' =>
      (AmendmentCycles.quota_one_paralysis (I := I) pay x hx
        c c').1,
    ComputeGovernanceAppeals.appeal_theatre.1,
    DynamicOwnershipVoteCaps.cap_not_decentralisation.2.1,
    fun i =>
      (DynamicOwnershipVoteCaps.cap_not_decentralisation.1 0).2 i⟩

#print axioms Entrenchment.entrenchment_regressions

/-- **Non-vacuity witness, computed in full.** Three equal
holders, shares `1 / 3` on the simplex, floor `f = 1 / 3`
maintained at every date, quota `q = 3 / 4 ∈ [2 / 3, 1)`:
the stabilising condition holds, the whole electorate is
decisive, and the headline applies on the finite menu of
Stage 1267's three cycle constitutions, indexed by `Fin 3`,
to the constant path at index `0` (constitution A) under the
cycle payoff — every hypothesis discharged, absorption and
non-paralysis concluded; absorption of the constant
constitution-A path itself is direct. The boundary quota
`q = 2 / 3` already stabilises, by strictness of
decisiveness; and the Fin 2 concentration
counterexample at the same quota `2 / 3` has a singleton
decisive, so the floor hypothesis is doing real work. -/
theorem entrenchment_witness :
    (∀ i : Fin 3, (1 : ℝ) / 3 ≤ AmendmentCycles.cycleShares i) ∧
    (∑ i, AmendmentCycles.cycleShares i = 1) ∧
    (∀ i : Fin 3, ¬ VotingPower.Decisive
      AmendmentCycles.cycleShares (3 / 4) (Finset.univ \ {i})) ∧
    NonParalysing AmendmentCycles.cycleShares (3 / 4) ∧
    (∀ i : Fin 3, ¬ VotingPower.Decisive
      AmendmentCycles.cycleShares (2 / 3) (Finset.univ \ {i})) ∧
    Absorbing (fun _ : ℕ => AmendmentCycles.cycleA) ∧
    (∃ x : Fin 2 → ℝ, VotedOwnership.Simplex x ∧
      VotingPower.Decisive x (2 / 3) {0}) := by
  have hfloor : ∀ i : Fin 3,
      (1 : ℝ) / 3 ≤ AmendmentCycles.cycleShares i :=
    fun i => le_rfl
  have hsum : ∑ i, AmendmentCycles.cycleShares i = 1 := by
    norm_num [AmendmentCycles.cycleShares, Fin.sum_univ_three]
  have hlock23 := floor_quota_lock AmendmentCycles.cycleShares
    hsum (1 / 3) (2 / 3) hfloor (by norm_num) (by norm_num)
  have hhead := entrenchment_headline
    (fun k i => AmendmentCycles.cyclePay
      (![AmendmentCycles.cycleA, AmendmentCycles.cycleB,
        AmendmentCycles.cycleC] k) i)
    (fun _ : ℕ => AmendmentCycles.cycleShares)
    (fun _ => hsum) (1 / 3) (3 / 4) (fun _ => hfloor)
    (by norm_num) (by norm_num)
    (fun _ : ℕ => (0 : Fin 3))
    (fun _ => Or.inl rfl)
  obtain ⟨x, hxsimplex, hxdec, -⟩ :=
    no_floor_fixed_quota_fails (2 / 3) (by norm_num)
      (by norm_num)
  exact ⟨hfloor, hsum, hhead.2.2 0, hhead.2.1 0, hlock23.1,
    ⟨0, fun t _ => rfl⟩, x, hxsimplex, hxdec⟩

#print axioms Entrenchment.entrenchment_witness

end Entrenchment
