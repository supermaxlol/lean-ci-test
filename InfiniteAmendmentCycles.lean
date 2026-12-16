/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import MarkovGovernance
import AmendmentCycles
import InvariantLaws
import MarkovShocks
import GovernanceFeedbackAndAmendment
import ComputeConstitutionalAmendments

/-!
# Infinite amendment cycles (Stage 1288)

Stage 1267 exhibited a majority cycle on a finite menu and Stage 1287
built stationary voting equilibrium on an infinite horizon. This stage
joins them, and the join is a NEGATIVE: the cycle is not a finite-horizon
artefact that patience or stationarity removes. On Stage 1267's exhibit
with the agenda proposing the majority beater, the cyclic successor is a
pure stationary voting equilibrium at **every** discount `β ∈ [0, 1)`:
the adopting coalitions strictly prefer adoption at the continuation
value, with margins `(1 - β)(1 + 2β)/(1 - β^3)` and `(1 - β)^2/(1 - β^3)`.
The equilibrium path has period three, visits every constitution
infinitely often, and never settles. No constant-successor equilibrium
exists on the same data at any `β < 1`.

**Results.**

* `cycle_value_eq`, `cycle_beats_all_beta`: closed-form continuation
  values of the cyclic rule and adoption strictly preferred at them for
  every `β ∈ [0, 1)`. Patience does not break the cycle.
* `cycle_is_stationary_equilibrium` (principal, NEGATIVE): the cyclic
  rule is a pure stationary voting equilibrium (Stage 1287 sense) whose
  path is periodic, recurrent at every constitution, and not eventually
  constant.
* `no_constant_successor_equilibrium` (NEGATIVE): refusing to move is
  not an equilibrium either; at the constant rule's value the beater
  still beats.
* `stationary_law_not_stability` (NEGATIVE): the uniform law is
  invariant for the cycle kernel (Stage 1110 `uniform_doubly`), the
  long-run average payoff is `1` for every holder, and the path from a
  deterministic start still never settles — invariant laws and averages
  both hide the cycle. The Fin 2 flip of Stage 449
  (`MarkovShocks.no_convergence_flip`) is the companion.
* `finite_horizon_hides_cycle`: every finite horizon has a finite path
  whose terminal constitution cycles with the horizon and has no limit,
  while finite-horizon values (value iteration) converge to the cycle
  value. Values settle; governance does not. Stated against the
  abstract finite path and Stage 1287 value iteration, since Stage
  1266's backward-induction recursion is the interface this transports
  to when restated there.
* `supermajority_breaks_cycle_at_price`: at quota `3 / 4` on the same
  exhibit no challenger beats any status quo at any continuation value
  of the constant rule, the constant rule is an equilibrium and the
  path is constant forever — stability bought with status-quo bias
  (Stage 1267 `stability_is_status_quo_bias`,
  `quota_one_paralysis` at quota one).
* `weighted_median_exists`, `channel_payoffs_do_not_cycle` (positive
  boundary): payoffs through Stage 1253's channels,
  `pay c i = x i * d c + e c`, have a weighted-median holder whose
  payoff strictly rises at every adoption at quota at least one half;
  hence no infinite strictly-beating channel path exists. Infinite
  cycles need payoff variation beyond the landed channels
  (continuation values, state-contingent payoffs, moving shares); the
  abstract cycle is not a channel cycle (Stage 1267
  `cycle_not_channel_realisable`, transported in
  `cycle_regressions`).
* `cycle_or_capture` (NEGATIVE): with moving shares and unequal
  patience the dilemma is cycle or capture — at equal weights the
  cycle equilibrium stands, while along the full-sale share path the
  most patient type eventually amends alone (Stage 1230
  `amendment_under_concentration`). The cycle breaks by capture, not
  by stability.
* `infinite_cycles_witness`: the Fin 3 exhibit at `β = 1 / 2` with
  every hypothesis computed and values `18 / 7` etc. recovered.

**Built on.** Stage 1287 `MarkovGovernance` (`BeatsG`,
`StatusQuoBeats`, `kernelOf`, `valueOp`,
`MixedStationaryVotingEquilibrium`, `cyclePayG`, `cyclePropG`,
`stationary_value_exists_unique`, `beats_not_both_ways`); Stage 1267
`AmendmentCycles` (`majority_cycle`, `cycle_not_channel_realisable`,
`stability_is_status_quo_bias`, `quota_one_paralysis`); Stage 1110
`InvariantLaws.uniform_doubly`; Stage 449
`MarkovShocks.no_convergence_flip`; Stage 1253
`GovernanceFeedbackAndAmendment.amendmentPayoff` channel form; Stage
1230 `amendment_under_concentration`. The issuance-margin analogue is
Stage 1227's retaken-vote flip, distinguished from this constitution
cycle: there the rule flips, here the constitution itself cycles.

**Status.** PARTIAL, principal theorem NEGATIVE. Supplied: menu,
agenda, abstract payoff, shares, discount. Derived: cycle equilibrium
at every `β < 1`, non-settling, law/path separation, channel
acyclicity. The channel result is stated for the channel form
`x i * d c + e c` with constant weights; state-dependent weights and
moving shares are the named routes back to cycles, priced in
`cycle_or_capture`.

**Not claimed.** That the abstract cycle is realisable through Stage
1253's channels (it is not — proved); ballot-game equilibrium (OPEN,
Stage 1287); that supermajority stability is responsive or desirable
(it is status-quo bias); convergence of the law from a deterministic
start; any statement at `β = 1`.
-/

open Filter Topology

namespace InfiniteAmendmentCycles

open MarkovGovernance

/-- Continuation values of the cyclic rule at discount `β`, in closed
form: three dates of payoff around the cycle, discounted, over
`1 - β^3`. -/
noncomputable def cycleValueβ (β : ℝ) (c i : Fin 3) : ℝ :=
  (cyclePayG c i + β * cyclePayG (cyclePropG c) i
    + β ^ 2 * cyclePayG (cyclePropG (cyclePropG c)) i) / (1 - β ^ 3)

#print axioms InfiniteAmendmentCycles.cycleValueβ

/-- The cyclic path from constitution `0`: period three. -/
def cyclePath (t : ℕ) : Fin 3 := cyclePropG^[t] 0

#print axioms InfiniteAmendmentCycles.cyclePath

theorem cyclePropG_ne_self : ∀ c : Fin 3, cyclePropG c ≠ c := by
  intro c
  fin_cases c <;> decide

#print axioms InfiniteAmendmentCycles.cyclePropG_ne_self

theorem cyclePropG_cube : ∀ c : Fin 3,
    cyclePropG (cyclePropG (cyclePropG c)) = c := by
  intro c
  fin_cases c <;> rfl

#print axioms InfiniteAmendmentCycles.cyclePropG_cube

/-- **Closed-form values satisfy the value equation.** For
`0 ≤ β < 1`, `cycleValueβ β` is the continuation value of the cyclic
rule `p ≡ 1`. -/
theorem cycle_value_eq {β : ℝ} (hβ : 0 ≤ β) (hβ1 : β < 1) :
    cycleValueβ β = valueOp cyclePropG cyclePayG β (fun _ => 1)
      (cycleValueβ β) := by
  have hden : (1 : ℝ) - β ^ 3 ≠ 0 := by
    have h : β ^ 3 < 1 := pow_lt_one₀ hβ hβ1 (by norm_num)
    exact ne_of_gt (by linarith)
  funext c i
  fin_cases c <;> fin_cases i <;>
    simp only [valueOp, cycleValueβ, cyclePayG, cyclePropG] <;>
    norm_num [Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.head_cons] <;>
    field_simp <;> ring

#print axioms InfiniteAmendmentCycles.cycle_value_eq

/-- **Adoption is strictly preferred at the cycle value, at every
patience.** For every `β ∈ [0, 1)` and every constitution, the agenda
proposal beats the status quo at `cycleValueβ β`. The margins are
`(1 - β)(1 + 2β)/(1 - β^3)` and `(1 - β)^2/(1 - β^3)`; both vanish
only in the excluded limit `β = 1`. -/
theorem cycle_beats_all_beta {β : ℝ} (hβ : 0 ≤ β) (hβ1 : β < 1)
    (c : Fin 3) :
    BeatsG (fun _ _ => (1 : ℝ) / 3) (fun _ => 1 / 2)
      (cycleValueβ β) (cyclePropG c) c := by
  have hD : (0 : ℝ) < 1 - β ^ 3 := by
    have h : β ^ 3 < 1 := pow_lt_one₀ hβ hβ1 (by norm_num)
    linarith
  have hdec : ∀ S : Finset (Fin 3), S.card = 2 →
      VotingPower.Decisive (fun _ => (1 : ℝ) / 3) (1 / 2) S := by
    intro S hS
    unfold VotingPower.Decisive VotingPower.weight
    rw [Finset.sum_const, Finset.sum_const, hS]
    simp [Finset.card_univ]
    norm_num
  have hgain : ∀ a b : ℝ, a < b → a / (1 - β ^ 3) < b / (1 - β ^ 3) :=
    fun a b hab => (div_lt_div_iff_of_pos_right hD).mpr hab
  fin_cases c
  · refine ⟨{1, 2}, hdec {1, 2} (by decide), ?_⟩
    intro i hi
    fin_cases i
    · simp at hi
    · norm_num [cycleValueβ, cyclePayG, cyclePropG]
      apply hgain
      nlinarith [mul_pos (sub_pos.mpr hβ1)
        (show (0 : ℝ) < 1 + 2 * β by linarith)]
    · norm_num [cycleValueβ, cyclePayG, cyclePropG]
      apply hgain
      nlinarith [sq_pos_of_pos (sub_pos.mpr hβ1)]
  · refine ⟨{0, 2}, hdec {0, 2} (by decide), ?_⟩
    intro i hi
    fin_cases i
    · norm_num [cycleValueβ, cyclePayG, cyclePropG]
      apply hgain
      nlinarith [sq_pos_of_pos (sub_pos.mpr hβ1)]
    · simp at hi
    · norm_num [cycleValueβ, cyclePayG, cyclePropG]
      apply hgain
      nlinarith [mul_pos (sub_pos.mpr hβ1)
        (show (0 : ℝ) < 1 + 2 * β by linarith)]
  · refine ⟨{0, 1}, hdec {0, 1} (by decide), ?_⟩
    intro i hi
    fin_cases i
    · norm_num [cycleValueβ, cyclePayG, cyclePropG]
      apply hgain
      nlinarith [mul_pos (sub_pos.mpr hβ1)
        (show (0 : ℝ) < 1 + 2 * β by linarith)]
    · norm_num [cycleValueβ, cyclePayG, cyclePropG]
      apply hgain
      nlinarith [sq_pos_of_pos (sub_pos.mpr hβ1)]
    · simp at hi

#print axioms InfiniteAmendmentCycles.cycle_beats_all_beta

/-- **NEGATIVE (principal): the cycle is a stationary equilibrium and
never settles.** At every `β ∈ [0, 1)` the cyclic rule is a pure
stationary voting equilibrium; its path has period three, visits every
constitution at arbitrarily late dates, and is not eventually constant.
Stationarity of the rule does not imply stability of the constitution. -/
theorem cycle_is_stationary_equilibrium {β : ℝ} (hβ : 0 ≤ β)
    (hβ1 : β < 1) :
    (∃ eq : MixedStationaryVotingEquilibrium
        (fun _ _ => (1 : ℝ) / 3) (fun _ => 1 / 2) cyclePropG
        cyclePayG β,
      (∀ c, eq.p c = 1) ∧ eq.V = cycleValueβ β) ∧
    (∀ t, cyclePath (t + 3) = cyclePath t) ∧
    (∀ c : Fin 3, ∀ T : ℕ, ∃ t ≥ T, cyclePath t = c) ∧
    ¬ ∃ T : ℕ, ∀ t ≥ T, cyclePath t = cyclePath T := by
  have hbeat := cycle_beats_all_beta hβ hβ1
  have hnobeat : ∀ c, ¬ StatusQuoBeats (fun _ _ => (1 : ℝ) / 3)
      (fun _ => 1 / 2) cyclePropG (cycleValueβ β) c :=
    fun c h => beats_not_both_ways (fun _ _ => by norm_num)
      (fun _ => le_refl _) c ⟨hbeat c, h⟩
  have hperiod : ∀ t, cyclePath (t + 3) = cyclePath t := by
    intro t
    unfold cyclePath
    rw [Function.iterate_add_apply]
    have h3 : cyclePropG^[3] = id := by
      funext c
      fin_cases c <;> rfl
    rw [h3]
    rfl
  refine ⟨⟨⟨fun _ => 1, cycleValueβ β,
    fun c => ⟨zero_le_one, le_refl 1⟩, cycle_value_eq hβ hβ1,
    fun c _ => rfl, fun c h => absurd h (hnobeat c)⟩,
    fun c => rfl, rfl⟩, hperiod, ?_, ?_⟩
  · intro c T
    fin_cases c
    · exact ⟨3 * T, by omega, by
        have h : cyclePath (3 * T) = cyclePath 0 := by
          induction T with
          | zero => rfl
          | succ k ih =>
            rw [show 3 * (k + 1) = 3 * k + 3 by ring, hperiod, ih]
        rw [h]; rfl⟩
    · refine ⟨3 * T + 2, by omega, ?_⟩
      have h : cyclePath (3 * T + 2) = cyclePath 2 := by
        induction T with
        | zero => rfl
        | succ k ih =>
          rw [show 3 * (k + 1) + 2 = (3 * k + 2) + 3 by ring,
            hperiod, ih]
      rw [h]; rfl
    · refine ⟨3 * T + 1, by omega, ?_⟩
      have h : cyclePath (3 * T + 1) = cyclePath 1 := by
        induction T with
        | zero => rfl
        | succ k ih =>
          rw [show 3 * (k + 1) + 1 = (3 * k + 1) + 3 by ring,
            hperiod, ih]
      rw [h]; rfl
  · rintro ⟨T, hT⟩
    have h1 := hT (T + 1) (by omega)
    unfold cyclePath at h1
    rw [Function.iterate_succ_apply'] at h1
    exact cyclePropG_ne_self _ h1

#print axioms InfiniteAmendmentCycles.cycle_is_stationary_equilibrium

/-- **NEGATIVE: no constant-successor equilibrium.** At every
`β ∈ [0, 1)`, the status-quo rule `p ≡ 0` is not a stationary voting
equilibrium on the cycle data: its value is `cyclePayG / (1 - β)` and
the beater still beats there. -/
theorem no_constant_successor_equilibrium {β : ℝ} (_hβ : 0 ≤ β)
    (hβ1 : β < 1) :
    ¬ ∃ eq : MixedStationaryVotingEquilibrium
        (fun _ _ => (1 : ℝ) / 3) (fun _ => 1 / 2) cyclePropG
        cyclePayG β, ∀ c, eq.p c = 0 := by
  rintro ⟨eq, hp⟩
  have hV : ∀ c i, (1 - β) * eq.V c i = cyclePayG c i := by
    intro c i
    have h := congrFun (congrFun eq.value_eq c) i
    simp only [valueOp, hp c] at h
    linarith
  have hbeat : BeatsG (fun _ _ => (1 : ℝ) / 3) (fun _ => 1 / 2)
      eq.V (cyclePropG 0) 0 := by
    have hdec : VotingPower.Decisive (fun _ => (1 : ℝ) / 3)
        (1 / 2) ({1, 2} : Finset (Fin 3)) := by
      unfold VotingPower.Decisive VotingPower.weight
      rw [Finset.sum_const, Finset.sum_const]
      simp [Finset.card_univ]
      norm_num
    refine ⟨({1, 2} : Finset (Fin 3)), hdec, ?_⟩
    intro i hi
    have hV' : ∀ c i, eq.V c i = cyclePayG c i / (1 - β) := by
      intro c i
      rw [eq_div_iff (ne_of_gt (sub_pos.mpr hβ1))]
      linarith [hV c i]
    fin_cases i
    · simp at hi
    · show eq.V 0 1 < eq.V (cyclePropG 0) 1
      rw [hV' 0 1, hV' (cyclePropG 0) 1]
      refine (div_lt_div_iff_of_pos_right (sub_pos.mpr hβ1)).mpr ?_
      norm_num [cyclePayG, cyclePropG]
    · show eq.V 0 2 < eq.V (cyclePropG 0) 2
      rw [hV' 0 2, hV' (cyclePropG 0) 2]
      refine (div_lt_div_iff_of_pos_right (sub_pos.mpr hβ1)).mpr ?_
      norm_num [cyclePayG, cyclePropG]
  have := eq.adopt_of_beats 0 hbeat
  rw [hp 0] at this
  norm_num at this

#print axioms InfiniteAmendmentCycles.no_constant_successor_equilibrium

/-- **NEGATIVE: a stationary law is not stability.** The uniform law
is invariant for the cycle kernel and the cycle-average payoff is `1`
for every holder, yet the deterministic path never settles; the Fin 2
flip chain likewise has a stationary law and no convergence from
`x ≠ 1 / 2`. Averages and invariant laws both hide the cycle. -/
theorem stationary_law_not_stability :
    InvariantLaws.Stationary (kernelOf cyclePropG (fun _ => 1))
      (fun _ => (1 : ℝ) / 3) ∧
    (∀ i : Fin 3, (∑ c, cyclePayG c i) / 3 = 1) ∧
    (¬ ∃ T : ℕ, ∀ t ≥ T, cyclePath t = cyclePath T) ∧
    (∀ x : ℝ, x ≠ 1 / 2 → ¬ ∃ L, Tendsto
      (fun n => (MarkovShocks.step 1 1)^[n] x) atTop (𝓝 L)) := by
  refine ⟨?_, ?_, (cycle_is_stationary_equilibrium
    (β := 1 / 2) (by norm_num) (by norm_num)).2.2.2,
    fun x hx => MarkovShocks.no_convergence_flip hx⟩
  · have hcol : ∀ c' : Fin 3,
        ∑ c, kernelOf cyclePropG (fun _ => (1 : ℝ)) c c' = 1 := by
      intro c'
      fin_cases c' <;>
        norm_num [kernelOf, cyclePropG, Fin.sum_univ_three] <;>
        decide
    have h := InvariantLaws.uniform_doubly hcol (1 / 3 : ℝ)
    exact h
  · intro i
    fin_cases i <;> norm_num [cyclePayG, Fin.sum_univ_three]

#print axioms InfiniteAmendmentCycles.stationary_law_not_stability

/-- **Finite horizons hide the cycle.** Each finite horizon `T` has
the finite path `cyclePath` with terminal constitution
`cyclePath T`, which cycles with `T` and has no limit; meanwhile
finite-horizon values (value iteration of the cyclic rule from any
start) converge to the cycle value. Values settle; governance does
not. -/
theorem finite_horizon_hides_cycle {β : ℝ} (hβ : 0 ≤ β)
    (hβ1 : β < 1) :
    (∀ T, cyclePath (T + 3) = cyclePath T) ∧
    (¬ ∃ T : ℕ, ∀ t ≥ T, cyclePath t = cyclePath T) ∧
    ∀ V0 : Fin 3 → Fin 3 → ℝ,
      Tendsto (fun n =>
        (valueOp cyclePropG cyclePayG β (fun _ => 1))^[n] V0)
        atTop (𝓝 (cycleValueβ β)) := by
  obtain ⟨V, hVeq, huniq, hiter⟩ :=
    stationary_value_exists_unique cyclePropG cyclePayG hβ hβ1
      (p := fun _ => 1) (fun c => ⟨zero_le_one, le_refl 1⟩)
  have hV : V = cycleValueβ β :=
    (huniq (cycleValueβ β) (cycle_value_eq hβ hβ1)).symm
  obtain ⟨-, hperiod, -, hnever⟩ :=
    cycle_is_stationary_equilibrium hβ hβ1
  refine ⟨hperiod, hnever, fun V0 => ?_⟩
  have h := hiter V0
  rwa [hV] at h

#print axioms InfiniteAmendmentCycles.finite_horizon_hides_cycle

/-- **Supermajority breaks the cycle, at a price.** At quota `3 / 4`
on the same exhibit, no challenger beats any status quo at the
constant rule's value, the constant rule is a stationary equilibrium,
and the path is constant forever. The stability is status-quo bias:
Stage 1267's majority-preferred challenger is blocked by one holder,
and at quota one nothing is decisive at all. -/
theorem supermajority_breaks_cycle_at_price {β : ℝ} (_hβ : 0 ≤ β)
    (hβ1 : β < 1) :
    (∃ eq : MixedStationaryVotingEquilibrium
        (fun _ _ => (1 : ℝ) / 3) (fun _ => 3 / 4) cyclePropG
        cyclePayG β, ∀ c, eq.p c = 0) ∧
    (VotingRulesOnMenu.Beats VotingRulesOnMenu.majorityRule
      AmendmentCycles.cyclePay AmendmentCycles.cycleShares
      AmendmentCycles.cycleA AmendmentCycles.cycleB) ∧
    (∀ (pay : ComputeConstitutionalAmendments.Constitution
        → Fin 3 → ℝ) (x : Fin 3 → ℝ), (∀ i, 0 ≤ x i) →
      ∀ c c' : ComputeConstitutionalAmendments.Constitution,
        ¬ VotingRulesOnMenu.Beats
          (VotingRulesOnMenu.supermajorityRule 1) pay x c' c) := by
  have hnodec : ∀ S : Finset (Fin 3),
      VotingPower.Decisive (fun _ => (1 : ℝ) / 3) (3 / 4) S →
      S = Finset.univ := by
    intro S hdec
    by_contra hne
    obtain ⟨i, -, hi⟩ := Finset.exists_of_ssubset
      (Finset.ssubset_univ_iff.mpr hne)
    have hsub : S ⊆ Finset.univ \ {i} :=
      fun j hj => Finset.mem_sdiff.mpr
        ⟨Finset.mem_univ j, fun hji => hi (Finset.mem_singleton.mp hji ▸ hj)⟩
    have hle : ∑ j ∈ S, (1 : ℝ) / 3
        ≤ ∑ j ∈ Finset.univ \ {i}, (1 : ℝ) / 3 :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub
        (fun j _ _ => by norm_num)
    have hcard : (Finset.univ \ {i}).card = 2 := by
      rw [Finset.card_sdiff]
      simp [Finset.card_univ]
    rw [Finset.sum_const, Finset.sum_const, hcard] at hle
    unfold VotingPower.Decisive VotingPower.weight at hdec
    rw [Finset.sum_const] at hdec
    simp [Finset.card_univ] at hdec
    norm_num at hle hdec
    linarith
  have hrowsum : ∀ c : Fin 3, ∑ i, cyclePayG c i = 3 := by
    intro c
    fin_cases c <;> norm_num [cyclePayG, Fin.sum_univ_three]
  have hnobeat : ∀ c' c : Fin 3,
      ¬ ∃ S : Finset (Fin 3),
        VotingPower.Decisive (fun _ => (1 : ℝ) / 3) (3 / 4) S ∧
        ∀ i ∈ S, cyclePayG c i / (1 - β)
          < cyclePayG c' i / (1 - β) := by
    rintro c' c ⟨S, hdec, hpref⟩
    rw [hnodec S hdec] at hpref
    have hsum : ∑ i, cyclePayG c i / (1 - β)
        < ∑ i, cyclePayG c' i / (1 - β) :=
      Finset.sum_lt_sum (fun i _ => (hpref i (Finset.mem_univ i)).le)
        ⟨0, Finset.mem_univ 0, hpref 0 (Finset.mem_univ 0)⟩
    rw [← Finset.sum_div, ← Finset.sum_div, hrowsum c,
      hrowsum c'] at hsum
    exact lt_irrefl _ hsum
  refine ⟨⟨⟨fun _ => 0, fun c i => cyclePayG c i / (1 - β),
    fun c => ⟨le_refl 0, zero_le_one⟩, ?_, ?_, ?_⟩,
    fun c => rfl⟩,
    (AmendmentCycles.stability_is_status_quo_bias.1),
    fun pay x hx c c' =>
      (AmendmentCycles.quota_one_paralysis (I := Fin 3)
        pay x hx c c').1⟩
  · funext c i
    have hβ' : (1 : ℝ) - β ≠ 0 := ne_of_gt (sub_pos.mpr hβ1)
    simp only [valueOp, sub_zero, one_mul, zero_mul, add_zero]
    field_simp
    ring
  · intro c hbeat
    exact absurd hbeat (hnobeat (cyclePropG c) c)
  · intro c hbeat
    obtain ⟨S, hdec, hpref⟩ := hbeat
    exact (hnobeat c (cyclePropG c) ⟨S, hdec, hpref⟩).elim

#print axioms InfiniteAmendmentCycles.supermajority_breaks_cycle_at_price

variable {G I : Type*} [Fintype G] [DecidableEq G] [Nonempty G]
  [Fintype I] [DecidableEq I] [Nonempty I]

omit [DecidableEq I] in
/-- **Weighted median holder exists.** For slopes `x` and
non-negative weights `w`, some holder `m` has at most half the total
weight strictly above its slope and at most half strictly below. -/
theorem weighted_median_exists (x w : I → ℝ) (hw : ∀ i, 0 ≤ w i) :
    ∃ m : I,
      (∑ i ∈ Finset.univ.filter (fun i => x m < x i), w i)
        ≤ (∑ i, w i) / 2 ∧
      (∑ i ∈ Finset.univ.filter (fun i => x i < x m), w i)
        ≤ (∑ i, w i) / 2 := by
  classical
  set W := ∑ i, w i with hW
  have hWnn : 0 ≤ W := Finset.sum_nonneg fun i _ => hw i
  set A := Finset.univ.filter (fun m =>
    ∑ i ∈ Finset.univ.filter (fun i => x i < x m), w i ≤ W / 2)
    with hA
  have hAne : A.Nonempty := by
    obtain ⟨m0, -, hm0⟩ := Finset.exists_min_image Finset.univ x
      Finset.univ_nonempty
    refine ⟨m0, ?_⟩
    rw [hA]
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ m0, ?_⟩
    have hempty : Finset.univ.filter (fun i => x i < x m0) = ∅ := by
      apply Finset.filter_false_of_mem
      intro i _
      exact not_lt_of_ge (hm0 i (Finset.mem_univ i))
    rw [hempty]
    simp only [Finset.sum_empty]
    linarith
  obtain ⟨m, hmA, hmmax⟩ := Finset.exists_max_image A x hAne
  rw [hA] at hmA
  have hbelow : ∑ i ∈ Finset.univ.filter (fun i => x i < x m), w i
      ≤ W / 2 := (Finset.mem_filter.mp hmA).2
  refine ⟨m, ?_, hbelow⟩
  by_contra habove
  push Not at habove
  have hpart := Finset.sum_filter_add_sum_filter_not Finset.univ
    (fun i => x m < x i) w
  have hle : ∑ i ∈ Finset.univ.filter
        (fun i => ¬ x m < x i), w i < W / 2 := by
    linarith [hpart, habove, hW]
  have habne : (Finset.univ.filter
      (fun i => x m < x i)).Nonempty := by
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty] at hempty
    rw [hempty] at habove
    simp at habove
    linarith
  obtain ⟨i, hiA, himin⟩ := Finset.exists_min_image
    (Finset.univ.filter (fun i => x m < x i)) x habne
  have hxi : x m < x i := (Finset.mem_filter.mp hiA).2
  have hsub : Finset.univ.filter (fun j => x j < x i)
      ⊆ Finset.univ.filter (fun j => ¬ x m < x j) := by
    intro j hj
    rw [Finset.mem_filter] at hj ⊢
    refine ⟨hj.1, fun hmj => ?_⟩
    have hjA : j ∈ Finset.univ.filter (fun i => x m < x i) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ j, hmj⟩
    exact absurd hj.2 (not_lt_of_ge (himin j hjA))
  have hiA' : i ∈ A := by
    rw [hA]
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ i, ?_⟩
    exact le_trans
      (Finset.sum_le_sum_of_subset_of_nonneg hsub
        (fun j _ _ => hw j)) hle.le
  exact absurd (hmmax i hiA') (not_le_of_gt hxi)

#print axioms InfiniteAmendmentCycles.weighted_median_exists

omit [Fintype G] [DecidableEq G] [Nonempty G] [DecidableEq I] in
/-- **Channel payoffs do not cycle (positive boundary).** Through
Stage 1253's channels, `pay c i = x i * d c + e c` with constant
non-negative weights and quota at least one half, some weighted-median
holder's payoff strictly rises at every adoption. The median payoff is
a potential; no agenda successor path through channel payoffs cycles. -/
theorem channel_payoffs_do_not_cycle {d e : G → ℝ} {x w : I → ℝ}
    (hw : ∀ i, 0 ≤ w i) {q : ℝ} (hq : 1 / 2 ≤ q) :
    ∃ m : I, ∀ c' c : G,
      BeatsG (fun _ => w) (fun _ => q)
        (fun c i => x i * d c + e c) c' c →
      x m * d c + e c < x m * d c' + e c' := by
  classical
  obtain ⟨m, habove, hbelow⟩ := weighted_median_exists x w hw
  refine ⟨m, fun c' c hbeat => ?_⟩
  obtain ⟨S, hdec, hpref⟩ := hbeat
  by_contra hgm
  push Not at hgm
  have hg : ∀ i, (x i * d c' + e c') - (x i * d c + e c)
      = x i * (d c' - d c) + (e c' - e c) := fun i => by ring
  have hWnn : 0 ≤ ∑ i, w i := Finset.sum_nonneg fun i _ => hw i
  have hdec' : q * (∑ i, w i) < ∑ i ∈ S, w i := hdec
  have hhalf : (∑ i, w i) / 2 ≤ q * (∑ i, w i) := by
    linarith [mul_le_mul_of_nonneg_right hq hWnn]
  rcases lt_trichotomy (d c' - d c) 0 with hΔ | hΔ | hΔ
  · have hsub : S ⊆ Finset.univ.filter (fun i => x i < x m) := by
      intro i hiS
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ i, ?_⟩
      by_contra hxi
      push Not at hxi
      have hprod : 0 ≤ (x i - x m) * (-(d c' - d c)) :=
        mul_nonneg (sub_nonneg.mpr hxi) (by linarith)
      rw [sub_mul] at hprod
      have hgi := hpref i hiS
      linarith [hg i, hg m]
    have hle : ∑ i ∈ S, w i
        ≤ ∑ i ∈ Finset.univ.filter (fun i => x i < x m), w i :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub
        (fun j _ _ => hw j)
    linarith
  · have hSne : S.Nonempty := by
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty] at hempty
      subst hempty
      simp at hdec'
      linarith
    obtain ⟨i, hi⟩ := hSne
    have hgi := hpref i hi
    have h1 := hg i
    have h2 := hg m
    rw [hΔ] at h1 h2
    simp at h1 h2
    linarith
  · have hsub : S ⊆ Finset.univ.filter (fun i => x m < x i) := by
      intro i hiS
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ i, ?_⟩
      by_contra hxi
      push Not at hxi
      have hprod : 0 ≤ (x m - x i) * (d c' - d c) :=
        mul_nonneg (sub_nonneg.mpr hxi) hΔ.le
      rw [sub_mul] at hprod
      have hgi := hpref i hiS
      linarith [hg i, hg m]
    have hle : ∑ i ∈ S, w i
        ≤ ∑ i ∈ Finset.univ.filter (fun i => x m < x i), w i :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub
        (fun j _ _ => hw j)
    linarith

#print axioms InfiniteAmendmentCycles.channel_payoffs_do_not_cycle

omit [DecidableEq G] [Nonempty G] [DecidableEq I] in
/-- **No infinite strictly-beating channel path.** The median
potential strictly increases at every step and takes finitely many
values, so an infinite beating path through channel payoffs is
impossible: channel governance eventually settles. -/
theorem channel_no_infinite_beating_path {d e : G → ℝ} {x w : I → ℝ}
    (hw : ∀ i, 0 ≤ w i) {q : ℝ} (hq : 1 / 2 ≤ q)
    (c : ℕ → G)
    (hstep : ∀ t, BeatsG (fun _ => w) (fun _ => q)
      (fun c i => x i * d c + e c) (c (t + 1)) (c t)) : False := by
  obtain ⟨m, hm⟩ := channel_payoffs_do_not_cycle (G := G) hw hq
  have hmono : StrictMono (fun t => x m * d (c t) + e (c t)) :=
    strictMono_nat_of_lt_succ fun t => hm (c (t + 1)) (c t) (hstep t)
  have hinj : Function.Injective c := by
    intro a b hab
    by_contra hne
    rcases lt_or_gt_of_ne hne with h | h
    · have h1 := hmono h
      dsimp only at h1
      rw [hab] at h1
      exact lt_irrefl _ h1
    · have h1 := hmono h
      dsimp only at h1
      rw [hab] at h1
      exact lt_irrefl _ h1
  have hcard := Fintype.card_le_of_injective
    (fun k : Fin (Fintype.card G + 1) => c k)
    (fun a b hab => by
      have h := hinj hab
      exact Fin.ext h)
  simp only [Fintype.card_fin] at hcard
  omega

#print axioms InfiniteAmendmentCycles.channel_no_infinite_beating_path

/-- **NEGATIVE: cycle or capture.** At equal weights the cycle
equilibrium stands at every patience; with moving shares and a unique
most patient type, along the full-sale share path that type eventually
amends alone at any amendment quota below one, entrenched or not
(Stage 1230). The cycle breaks by capture, not by stability. -/
theorem cycle_or_capture {γ : ℝ} {β x0 : Fin 3 → ℝ} {i : Fin 3}
    (hγ : 0 ≤ γ) (hβ : ∀ j, 0 < β j)
    (hx0 : VotedOwnership.Simplex x0) (hi0 : 0 < x0 i)
    (hmax : ∀ j, j ≠ i → β j < β i) :
    (∀ β' : ℝ, 0 ≤ β' → β' < 1 →
      ∃ eq : MixedStationaryVotingEquilibrium
          (fun _ _ => (1 : ℝ) / 3) (fun _ => 1 / 2) cyclePropG
          cyclePayG β', ∀ c, eq.p c = 1) ∧
    (∀ (c : ComputeConstitutionalAmendments.Constitution)
        (a : ComputeConstitutionalAmendments.Amendment),
      a.entrenched = true → c.amendQuota < 1 →
      ∀ᶠ t in atTop, ComputeConstitutionalAmendments.Amends
        (UnequalPatienceComputeGE.sharePath γ 1 β x0 t) c a {i}) := by
  refine ⟨fun β' hβ' hβ'1 => ?_, ?_⟩
  · obtain ⟨eq, hp, -⟩ :=
      (cycle_is_stationary_equilibrium hβ' hβ'1).1
    exact ⟨eq, hp⟩
  exact (ComputeConstitutionalAmendments.amendment_under_concentration
    (ι := Fin 3) hγ hβ hx0 hi0 hmax).1

#print axioms InfiniteAmendmentCycles.cycle_or_capture

/-- **Regressions.** The infinite cycle rests on Stage 1267's finite
majority cycle, and that cycle is not realisable through Stage 1253's
channels: continuation-value variation, not the landed channels, is
what cycles forever. -/
theorem cycle_regressions :
    VotingRulesOnMenu.Beats VotingRulesOnMenu.majorityRule
      AmendmentCycles.cyclePay AmendmentCycles.cycleShares
      AmendmentCycles.cycleC AmendmentCycles.cycleA ∧
    ¬ ∃ menu : GovernanceFeedbackAndAmendment.GovernanceMenu
        (Fin 3),
      VotingRulesOnMenu.Beats VotingRulesOnMenu.majorityRule
        (GovernanceFeedbackAndAmendment.amendmentPayoff menu
          AmendmentCycles.cycleShares)
        AmendmentCycles.cycleShares
        AmendmentCycles.cycleA AmendmentCycles.cycleB ∧
      VotingRulesOnMenu.Beats VotingRulesOnMenu.majorityRule
        (GovernanceFeedbackAndAmendment.amendmentPayoff menu
          AmendmentCycles.cycleShares)
        AmendmentCycles.cycleShares
        AmendmentCycles.cycleB AmendmentCycles.cycleC ∧
      VotingRulesOnMenu.Beats VotingRulesOnMenu.majorityRule
        (GovernanceFeedbackAndAmendment.amendmentPayoff menu
          AmendmentCycles.cycleShares)
        AmendmentCycles.cycleShares
        AmendmentCycles.cycleC AmendmentCycles.cycleA :=
  ⟨AmendmentCycles.majority_cycle.2.2.1,
    AmendmentCycles.cycle_not_channel_realisable⟩

#print axioms InfiniteAmendmentCycles.cycle_regressions

/-- **Non-vacuity witness, computed.** The Fin 3 exhibit at
`β = 1 / 2`: hypotheses hold numerically, the cyclic rule is a pure
stationary equilibrium with the Stage 1287 values (`V 0 0 = 18 / 7`),
the path cycles with period three and never settles, the uniform law
is invariant, and no constant successor is an equilibrium. -/
theorem infinite_cycles_witness :
    (0 : ℝ) ≤ 1 / 2 ∧ (1 : ℝ) / 2 < 1 ∧
    cycleValueβ (1 / 2) = cycleValueG ∧
    cycleValueβ (1 / 2) 0 0 = 18 / 7 ∧
    (∃ eq : MixedStationaryVotingEquilibrium
        (fun _ _ => (1 : ℝ) / 3) (fun _ => 1 / 2) cyclePropG
        cyclePayG (1 / 2), (∀ c, eq.p c = 1) ∧
      eq.V = cycleValueG) ∧
    (∀ t, cyclePath (t + 3) = cyclePath t) ∧
    (¬ ∃ T : ℕ, ∀ t ≥ T, cyclePath t = cyclePath T) ∧
    InvariantLaws.Stationary (kernelOf cyclePropG (fun _ => 1))
      (fun _ => (1 : ℝ) / 3) ∧
    ¬ ∃ eq : MixedStationaryVotingEquilibrium
        (fun _ _ => (1 : ℝ) / 3) (fun _ => 1 / 2) cyclePropG
        cyclePayG (1 / 2), ∀ c, eq.p c = 0 := by
  have hval : cycleValueβ (1 / 2) = cycleValueG := by
    funext c i
    fin_cases c <;> fin_cases i <;>
      norm_num [cycleValueβ, cyclePayG, cyclePropG, cycleValueG]
  obtain ⟨heq, hperiod, -, hnever⟩ :=
    cycle_is_stationary_equilibrium (β := 1 / 2)
      (by norm_num) (by norm_num)
  obtain ⟨eq, hp, hV⟩ := heq
  exact ⟨by norm_num, by norm_num, hval,
    by norm_num [cycleValueβ, cyclePayG, cyclePropG],
    ⟨eq, hp, by rw [hV, hval]⟩, hperiod, hnever,
    stationary_law_not_stability.1,
    no_constant_successor_equilibrium (by norm_num) (by norm_num)⟩

#print axioms InfiniteAmendmentCycles.infinite_cycles_witness

end InfiniteAmendmentCycles
