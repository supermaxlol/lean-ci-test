/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import VotingRulesOnMenu
import ComputeGovernanceCoalitions
import GovernanceFeedbackAndAmendment

/-!
# Amendment cycles (Stage 1267)

Stage 1265 defined `Beats` and `Unbeaten` for a voting rule on a
menu of constitutions and expressly did not claim that an unbeaten
constitution exists. This stage is the NEGATIVE heart of the
finite-governance milestone: under majority rule over three
constitutions the beat relation can cycle, so no unbeaten choice
exists and agenda order, not majority preference, selects the
outcome. It then prices the two standard escapes. A supermajority
quota high enough that no proper sub-coalition is decisive
restores an unbeaten choice, at the cost of status-quo bias: a
strict majority can strictly prefer a challenger that still cannot
carry. And one-dimensional policy has a median choice (Stage 1253).

**Channel check, recorded plainly.** The cyclic payoff below is
*not* realisable through Stage 1253's payoff channels at equal
shares, and the design flagged exactly this risk.
`amendmentPayoff menu x c i = x i * menu.distribution c -
menu.auditIncidence c + menu.accessValue c`: holder variation
enters only through the share-weighted distribution term, the
audit and access terms are common to every holder. At equal shares
every holder therefore ranks constitutions identically, and no
cycle through the channels exists (`cycle_not_channel_realisable`).
More generally the channel payoff difference is single-crossing in
the holder's share (`channel_single_crossing`): the channels are
one-dimensional in the holder, so a Condorcet cycle needs payoff
variation the landed channels do not carry — genuinely
multi-dimensional constitutions, or channels yet to be modelled.
The abstract cycle is still the correct NEGATIVE for the `Beats`
relation Stage 1266 consumes at continuation payoffs, because
continuation values are not channel payoffs: they depend on the
whole future path and need not be single-crossing in shares.

**Results.**

* NEGATIVE `majority_cycle` (principal): three holders at equal
  shares, three constitutions, cyclic payoff matrix stated
  numerically; each constitution majority-beats the next and is
  beaten by the previous, so no constitution on the menu is
  unbeaten. Pairwise elimination order then determines the
  winner: agenda power, not a majority-preferred constitution.
* `channel_single_crossing`: through Stage 1253's channels, the
  payoff gain from a constitution with weakly higher distribution
  is monotone in the holder's share.
* NEGATIVE `cycle_not_channel_realisable`: no Stage 1253 menu
  realises the three-cycle at equal shares through
  `amendmentPayoff`. The cycle is a property of general
  continuation payoffs, not of the landed channels.
* `supermajority_stable_choice`: if no coalition missing one
  holder is decisive at quota `q`, every nonempty finite menu has
  an unbeaten constitution at the supermajority rule — a
  payoff-sum maximiser, beaten only by a unanimously preferred
  challenger, which the maximiser excludes. Stability restored.
* NEGATIVE `quota_one_paralysis`: at quota one nothing beats
  anything, even unanimously preferred challengers. That is
  stability by paralysis, named as such, not celebrated. The
  stabilising quota must stay below one to decide anything.
* `median_restores_stability_1d`: one-dimensional single-peaked
  policy has a median choice carrying at least half the weight
  against every alternative (Stage 1253
  `median_policy_equilibrium`, transported). The cycle needs
  genuinely multi-dimensional constitutions; this is the exact
  scope boundary.
* NEGATIVE `stability_is_status_quo_bias`: on the cycle exhibit
  at quota `3 / 4`, a strict majority (two of three equal holders)
  strictly prefers the challenger, yet the status quo is unbeaten
  and the remaining holder blocks. Cycle-freedom and majority
  responsiveness are not jointly available in this rule family —
  stated as the exhibited pair, with Stage 1229
  `blocking_minority_veto` transported. No Arrow theorem is
  claimed; no Arrow object exists in the base.
* `amendment_cycles_witness`: the non-vacuity instance computed
  in full — the cycle at majority, the quota condition of
  `supermajority_stable_choice` verified on the same exhibit at
  `3 / 4` (no pair of equal thirds is decisive there), an
  unbeaten constitution at that quota, and shares on the simplex.

**Built on.** Stage 1265 `VotingRule`, `majorityRule`,
`supermajorityRule`, `Beats`, `Unbeaten`; Stage 1081
`VotingPower.Decisive`, `weight`, `decisive_mono`; Stage 1253
`GovernanceMenu`, `amendmentPayoff`, `median_policy_equilibrium`;
Stage 1229 `blocking_minority_veto`, `quota_tradeoff`. No
Condorcet object existed in the base; `Beats`/`Unbeaten` are
Stage 1265's, and the cycle is a property of that landed
relation, so no new definition beyond the exhibit is introduced.

**Status.** PARTIAL with NEGATIVE principal; the stability leg is
proved for the stated rule family. Menu, payoffs and shares are
supplied; the cycle, the stability condition and the bias price
are derived. Two design deviations are recorded. First, the
cyclic payoff is stated directly as `pay`, not through Stage 1253
channels, because the channel check above shows it cannot be:
the design's alternative ("or directly as `pay`") is the route
taken, and non-realisability through the channels is proved
rather than assumed. Second, the agenda corollary is stated as
pairwise-elimination dependence on the exhibit, not as a
Stage 1266 subgame-perfect path statement, because Stage 1266 is
not yet landed; when it lands, the cycle exhibit is the payoff
input its agenda-dependence result should consume.

**Not claimed.** An Arrow impossibility theorem, that any quota
is the right quota, that supermajority stability is welfare
improving, that channel payoffs can cycle at unequal shares
(single-crossing is proved; a median-holder unbeaten theorem at
general shares is not), or that a decisive coalition forms.
-/

namespace AmendmentCycles

open Finset

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- Cycle exhibit, constitution A: `lo = 0`, quotas one half. -/
noncomputable def cycleA : ComputeConstitutionalAmendments.Constitution :=
  ⟨0, 1 / 2, 1 / 2, 1, 0, 0, 0, 0⟩

#print axioms AmendmentCycles.cycleA

/-- Cycle exhibit, constitution B: differs only in `lo = 1`. -/
noncomputable def cycleB : ComputeConstitutionalAmendments.Constitution :=
  ⟨1, 1 / 2, 1 / 2, 1, 0, 0, 0, 0⟩

#print axioms AmendmentCycles.cycleB

/-- Cycle exhibit, constitution C: differs only in `lo = 2`. -/
noncomputable def cycleC : ComputeConstitutionalAmendments.Constitution :=
  ⟨2, 1 / 2, 1 / 2, 1, 0, 0, 0, 0⟩

#print axioms AmendmentCycles.cycleC

/-- Cyclic payoff matrix, indexed by `lo`: holder `0` ranks
A > B > C, holder `1` ranks B > C > A, holder `2` ranks
C > A > B. Stated directly as `pay`; see the header for why it
is not routed through Stage 1253's channels. -/
noncomputable def cyclePay :
    ComputeConstitutionalAmendments.Constitution → Fin 3 → ℝ :=
  fun c i =>
    if c.lo = 0 then ![2, 0, 1] i
    else if c.lo = 1 then ![1, 2, 0] i
    else ![0, 1, 2] i

#print axioms AmendmentCycles.cyclePay

/-- Equal shares: each of three holders holds one third. -/
noncomputable def cycleShares : Fin 3 → ℝ := fun _ => 1 / 3

#print axioms AmendmentCycles.cycleShares

open Classical in
/-- **NEGATIVE: majority rule cycles.** On the exhibit, A
majority-beats B (holders `0, 2`), B majority-beats C (holders
`0, 1`), and C majority-beats A (holders `1, 2`); hence no
constitution on the menu is unbeaten. Pairwise elimination order
therefore selects the winner — agenda power, not a
majority-preferred constitution. This is the failure of
existence Stage 1265 left open. -/
theorem majority_cycle :
    VotingRulesOnMenu.Beats VotingRulesOnMenu.majorityRule
      cyclePay cycleShares cycleA cycleB ∧
    VotingRulesOnMenu.Beats VotingRulesOnMenu.majorityRule
      cyclePay cycleShares cycleB cycleC ∧
    VotingRulesOnMenu.Beats VotingRulesOnMenu.majorityRule
      cyclePay cycleShares cycleC cycleA ∧
    ¬ ∃ c ∈ ({cycleA, cycleB, cycleC} :
        Finset ComputeConstitutionalAmendments.Constitution),
      VotingRulesOnMenu.Unbeaten VotingRulesOnMenu.majorityRule
        cyclePay cycleShares {cycleA, cycleB, cycleC} c := by
  have hdec : ∀ S : Finset (Fin 3), S.card = 2 →
      VotingPower.Decisive cycleShares (1 / 2) S := by
    intro S hS
    unfold VotingPower.Decisive VotingPower.weight cycleShares
    rw [Finset.sum_const, Finset.sum_const, hS]
    simp [Finset.card_univ]
    norm_num
  have hAB : VotingRulesOnMenu.Beats
      VotingRulesOnMenu.majorityRule cyclePay cycleShares
      cycleA cycleB := by
    refine ⟨{0, 2}, hdec {0, 2} (by decide), ?_⟩
    intro i hi
    fin_cases i
    · norm_num [cyclePay, cycleA, cycleB]
    · simp at hi
    · norm_num [cyclePay, cycleA, cycleB]
  have hBC : VotingRulesOnMenu.Beats
      VotingRulesOnMenu.majorityRule cyclePay cycleShares
      cycleB cycleC := by
    refine ⟨{0, 1}, hdec {0, 1} (by decide), ?_⟩
    intro i hi
    fin_cases i
    · norm_num [cyclePay, cycleB, cycleC]
    · norm_num [cyclePay, cycleB, cycleC]
    · simp at hi
  have hCA : VotingRulesOnMenu.Beats
      VotingRulesOnMenu.majorityRule cyclePay cycleShares
      cycleC cycleA := by
    refine ⟨{1, 2}, hdec {1, 2} (by decide), ?_⟩
    intro i hi
    fin_cases i
    · simp at hi
    · norm_num [cyclePay, cycleC, cycleA]
    · norm_num [cyclePay, cycleC, cycleA]
  refine ⟨hAB, hBC, hCA, ?_⟩
  rintro ⟨c, hc, -, hun⟩
  simp only [Finset.mem_insert, Finset.mem_singleton] at hc
  rcases hc with rfl | rfl | rfl
  · exact hun cycleC (by simp) hCA
  · exact hun cycleA (by simp) hAB
  · exact hun cycleB (by simp) hBC

#print axioms AmendmentCycles.majority_cycle

/-- **Channel payoffs are single-crossing in shares.** Through
Stage 1253's channels, the gain from moving to a constitution
with weakly higher distribution is monotone in the holder's
share: holder variation enters only through the share-weighted
distribution term, audit and access terms being common. This is
the exact sense in which the landed channels are
one-dimensional in the holder. -/
theorem channel_single_crossing
    (menu : GovernanceFeedbackAndAmendment.GovernanceMenu I)
    (x : I → ℝ)
    (c c' : ComputeConstitutionalAmendments.Constitution)
    (i j : I) (hx : x i ≤ x j)
    (hd : menu.distribution c ≤ menu.distribution c') :
    GovernanceFeedbackAndAmendment.amendmentPayoff menu x c' i
        - GovernanceFeedbackAndAmendment.amendmentPayoff menu x c i
      ≤ GovernanceFeedbackAndAmendment.amendmentPayoff menu x c' j
        - GovernanceFeedbackAndAmendment.amendmentPayoff menu x c j := by
  have hkey : (GovernanceFeedbackAndAmendment.amendmentPayoff
        menu x c' j
      - GovernanceFeedbackAndAmendment.amendmentPayoff menu x c j)
    - (GovernanceFeedbackAndAmendment.amendmentPayoff menu x c' i
      - GovernanceFeedbackAndAmendment.amendmentPayoff menu x c i)
    = (x j - x i) * (menu.distribution c' - menu.distribution c) := by
    unfold GovernanceFeedbackAndAmendment.amendmentPayoff
    ring
  have hnonneg : 0 ≤ (x j - x i)
      * (menu.distribution c' - menu.distribution c) :=
    mul_nonneg (sub_nonneg.mpr hx) (sub_nonneg.mpr hd)
  linarith

#print axioms AmendmentCycles.channel_single_crossing

/-- **NEGATIVE: the cycle is not channel-realisable.** No
Stage 1253 menu realises the three-cycle at equal shares through
`amendmentPayoff`: at equal shares every holder's channel payoff
is the same number, so the three strict preferences the cycle
needs sum to a contradiction. The abstract cycle of
`majority_cycle` is a property of general continuation payoffs,
which Stage 1266 will feed to `Beats`; it is not a property of
the landed payoff channels. -/
theorem cycle_not_channel_realisable :
    ¬ ∃ menu : GovernanceFeedbackAndAmendment.GovernanceMenu
        (Fin 3),
      VotingRulesOnMenu.Beats VotingRulesOnMenu.majorityRule
        (GovernanceFeedbackAndAmendment.amendmentPayoff menu
          cycleShares) cycleShares cycleA cycleB ∧
      VotingRulesOnMenu.Beats VotingRulesOnMenu.majorityRule
        (GovernanceFeedbackAndAmendment.amendmentPayoff menu
          cycleShares) cycleShares cycleB cycleC ∧
      VotingRulesOnMenu.Beats VotingRulesOnMenu.majorityRule
        (GovernanceFeedbackAndAmendment.amendmentPayoff menu
          cycleShares) cycleShares cycleC cycleA := by
  rintro ⟨menu, ⟨S₁, hdec₁, hp₁⟩, ⟨S₂, hdec₂, hp₂⟩,
    ⟨S₃, hdec₃, hp₃⟩⟩
  have hne : ∀ S : Finset (Fin 3),
      VotingPower.Decisive cycleShares (1 / 2) S → S.Nonempty := by
    intro S hdec
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty] at hempty
    subst hempty
    unfold VotingPower.Decisive VotingPower.weight cycleShares
      at hdec
    simp only [Finset.sum_const,
      Finset.card_univ, Fintype.card_fin] at hdec
    norm_num at hdec
  obtain ⟨i₁, hi₁⟩ := hne S₁ hdec₁
  obtain ⟨i₂, hi₂⟩ := hne S₂ hdec₂
  obtain ⟨i₃, hi₃⟩ := hne S₃ hdec₃
  have h₁ := hp₁ i₁ hi₁
  have h₂ := hp₂ i₂ hi₂
  have h₃ := hp₃ i₃ hi₃
  unfold GovernanceFeedbackAndAmendment.amendmentPayoff
    cycleShares at h₁ h₂ h₃
  linarith

#print axioms AmendmentCycles.cycle_not_channel_realisable

/-- **Supermajority restores a stable choice.** If no coalition
missing one holder is decisive at quota `q` — equivalently, on
the simplex, `q` at least one minus the smallest share — then
every nonempty finite menu has an unbeaten constitution at the
supermajority rule. The witness is a payoff-sum maximiser: a
challenger beating it would need a decisive coalition, the quota
condition forces that coalition to be the whole electorate, and
unanimous strict preference contradicts maximality. The boundary
is strict decisiveness (Stage 1081): the condition is stated
exactly, not as a non-strict quota inequality. -/
theorem supermajority_stable_choice [Nonempty I]
    (pay : ComputeConstitutionalAmendments.Constitution → I → ℝ)
    (x : I → ℝ) (hx : ∀ i, 0 ≤ x i) (q : ℝ)
    (hcond : ∀ i, ¬ VotingPower.Decisive x q (Finset.univ \ {i}))
    (menu : Finset ComputeConstitutionalAmendments.Constitution)
    (hmenu : menu.Nonempty) :
    ∃ c ∈ menu, VotingRulesOnMenu.Unbeaten
      (VotingRulesOnMenu.supermajorityRule q) pay x menu c := by
  obtain ⟨c, hc, hmax⟩ := Finset.exists_max_image menu
    (fun c => ∑ i, pay c i) hmenu
  refine ⟨c, hc, hc, ?_⟩
  rintro c' hc' ⟨S, hdec, hpref⟩
  have hS : S = Finset.univ := by
    by_contra hne
    obtain ⟨i, -, hi⟩ := Finset.exists_of_ssubset
      (Finset.ssubset_univ_iff.mpr hne)
    exact hcond i (VotingPower.decisive_mono hx
      (fun j hj => Finset.mem_sdiff.mpr
        ⟨Finset.mem_univ j, fun hji => hi (by rw [← Finset.mem_singleton.mp hji]; exact hj)⟩) hdec)
  obtain ⟨i₀⟩ := ‹Nonempty I›
  have hsum : (∑ i, pay c i) < ∑ i, pay c' i :=
    Finset.sum_lt_sum
      (fun i _ => le_of_lt (hpref i (hS ▸ Finset.mem_univ i)))
      ⟨i₀, Finset.mem_univ i₀,
        hpref i₀ (hS ▸ Finset.mem_univ i₀)⟩
  exact absurd (hmax c' hc') (not_le_of_gt hsum)

#print axioms AmendmentCycles.supermajority_stable_choice

/-- **NEGATIVE: quota one is stability by paralysis.** At quota
one, no constitution beats any other at non-negative shares —
not even a unanimously strictly preferred challenger, since
strict decisiveness would need coalition weight above total
weight. Stage 1229 `quota_tradeoff` records the same boundary
for decisive sets. A stabilising quota must stay below one to
decide anything; stability at quota one is not a governance
result. -/
theorem quota_one_paralysis
    (pay : ComputeConstitutionalAmendments.Constitution → I → ℝ)
    (x : I → ℝ) (hx : ∀ i, 0 ≤ x i)
    (c c' : ComputeConstitutionalAmendments.Constitution) :
    ¬ VotingRulesOnMenu.Beats
      (VotingRulesOnMenu.supermajorityRule 1) pay x c' c ∧
    (∀ S : Finset I, ¬ VotingPower.Decisive x 1 S) := by
  have htot : ∀ S : Finset I,
      VotingPower.weight x S ≤ VotingPower.weight x Finset.univ :=
    fun S => Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.subset_univ S) (fun i _ _ => hx i)
  have hnone : ∀ S : Finset I, ¬ VotingPower.Decisive x 1 S := by
    intro S hdec
    unfold VotingPower.Decisive at hdec
    simp only [one_mul] at hdec
    exact absurd hdec (not_lt_of_ge (htot S))
  exact ⟨fun ⟨S, hdec, _⟩ => hnone S hdec, hnone⟩

#print axioms AmendmentCycles.quota_one_paralysis

/-- **One-dimensional policy has a median choice.** Transport of
Stage 1253 `median_policy_equilibrium`: single-peaked payoff in
a scalar policy has a median carrying at least half the weight
against every alternative. Together with
`channel_single_crossing`, this is the exact scope boundary of
`majority_cycle`: the cycle needs genuinely multi-dimensional
constitutions or payoff variation beyond the landed channels. -/
theorem median_restores_stability_1d :
    ∀ (D V : Type*) [LinearOrder D] [Fintype D] [Nonempty D]
        [Fintype V] (w : V → ℝ),
      (∀ k, 0 ≤ w k) → ∀ (p : V → D) (U : V → D → ℝ),
      (∀ k, DesignRule.SinglePeaked (U k) (p k)) →
      ∃ m, DesignRule.Median w p m ∧ ∀ y : D,
        ∑ k, w k ≤ 2 * ∑ k ∈ Finset.univ.filter
          (fun k => U k y ≤ U k m), w k :=
  fun D V _ _ _ _ w hw p U hU =>
    GovernanceFeedbackAndAmendment.median_policy_equilibrium.1
      D V w hw p U hU

#print axioms AmendmentCycles.median_restores_stability_1d

open Classical in
/-- **NEGATIVE: stability is status-quo bias.** On the cycle
exhibit at quota `3 / 4`: holders `0, 2` — a strict majority of
equal holders — strictly prefer A to the status quo B and carry
it at majority quota, yet B is unbeaten at quota `3 / 4`, the
pair `{0, 2}` is not decisive there, and holder `1` alone
blocks. Cycle-freedom and majority responsiveness are not
jointly available in this rule family, exhibited as a pair;
Stage 1229 `blocking_minority_veto` is transported as the
general blocking boundary. No Arrow theorem is claimed. -/
theorem stability_is_status_quo_bias :
    VotingRulesOnMenu.Beats VotingRulesOnMenu.majorityRule
      cyclePay cycleShares cycleA cycleB ∧
    VotingRulesOnMenu.Unbeaten
      (VotingRulesOnMenu.supermajorityRule (3 / 4)) cyclePay
      cycleShares {cycleA, cycleB, cycleC} cycleB ∧
    VotingPower.Decisive cycleShares (1 / 2) {0, 2} ∧
    ¬ VotingPower.Decisive cycleShares (3 / 4) {0, 2} ∧
    (ComputeGovernanceCoalitions.Blocking ![2, 2, 3] (2 / 3)
        {2} ∧
      ¬ VotingPower.Decisive ![2, 2, 3] (2 / 3) {2}) := by
  have hpair : ∀ S : Finset (Fin 3), S.card = 2 →
      VotingPower.weight cycleShares S = 2 / 3 := by
    intro S hS
    unfold VotingPower.weight cycleShares
    rw [Finset.sum_const, hS]
    norm_num
  have htot : VotingPower.weight cycleShares Finset.univ = 1 := by
    unfold VotingPower.weight cycleShares
    rw [Finset.sum_const]
    simp [Finset.card_univ]
  refine ⟨majority_cycle.1, ⟨by simp, ?_⟩, ?_, ?_,
    (ComputeGovernanceCoalitions.blocking_minority_veto
      (ι := Fin 3)).2.1,
    (ComputeGovernanceCoalitions.blocking_minority_veto
      (ι := Fin 3)).2.2.1⟩
  · -- No challenger beats B at quota 3/4: a decisive coalition
    -- there is the whole electorate, and no constitution is
    -- unanimously strictly preferred to B.
    rintro c' hc' ⟨S, hdec, hpref⟩
    have hS : S = Finset.univ := by
      by_contra hne
      obtain ⟨i, -, hi⟩ := Finset.exists_of_ssubset
        (Finset.ssubset_univ_iff.mpr hne)
      have hsub : S ⊆ Finset.univ \ {i} :=
        fun j hj => Finset.mem_sdiff.mpr
          ⟨Finset.mem_univ j, fun hji => hi (by rw [← Finset.mem_singleton.mp hji]; exact hj)⟩
      have hle : VotingPower.weight cycleShares S
          ≤ VotingPower.weight cycleShares (Finset.univ \ {i}) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub
          (fun j _ _ => by unfold cycleShares; norm_num)
      have hcard : (Finset.univ \ {i}).card = 2 := by
        rw [Finset.card_sdiff_of_subset (Finset.subset_univ {i})]
        simp [Finset.card_univ]
      have hdec' : (3 / 4 : ℝ)
          * VotingPower.weight cycleShares Finset.univ
          < VotingPower.weight cycleShares S := hdec
      rw [htot] at hdec'
      rw [hpair _ hcard] at hle
      norm_num at hdec'
      linarith
    simp only [Finset.mem_insert, Finset.mem_singleton] at hc'
    rcases hc' with rfl | rfl | rfl
    · have h := hpref 1 (hS ▸ Finset.mem_univ 1)
      norm_num [cyclePay, cycleA, cycleB] at h
    · have h := hpref 0 (hS ▸ Finset.mem_univ 0)
      norm_num [cyclePay, cycleB] at h
    · have h := hpref 0 (hS ▸ Finset.mem_univ 0)
      norm_num [cyclePay, cycleB, cycleC] at h
  · unfold VotingPower.Decisive
    rw [htot, hpair {0, 2} (by decide)]
    norm_num
  · intro hdec
    unfold VotingPower.Decisive at hdec
    rw [htot, hpair {0, 2} (by decide)] at hdec
    norm_num at hdec

#print axioms AmendmentCycles.stability_is_status_quo_bias

open Classical in
/-- **Non-vacuity witness, computed.** The cycle exhibit itself:
shares on the simplex; the majority cycle with no unbeaten
constitution; the quota condition of
`supermajority_stable_choice` verified at `3 / 4` on the same
exhibit (no coalition missing one holder is decisive — its
weight is `2 / 3`, and `3 / 4 < 2 / 3` is false); and an
unbeaten constitution at that quota, obtained from the
stability theorem at its verified hypotheses, not assumed. -/
theorem amendment_cycles_witness :
    VotedOwnership.Simplex cycleShares ∧
    (¬ ∃ c ∈ ({cycleA, cycleB, cycleC} :
        Finset ComputeConstitutionalAmendments.Constitution),
      VotingRulesOnMenu.Unbeaten VotingRulesOnMenu.majorityRule
        cyclePay cycleShares {cycleA, cycleB, cycleC} c) ∧
    (∀ i : Fin 3,
      ¬ VotingPower.Decisive cycleShares (3 / 4)
        (Finset.univ \ {i})) ∧
    (∃ c ∈ ({cycleA, cycleB, cycleC} :
        Finset ComputeConstitutionalAmendments.Constitution),
      VotingRulesOnMenu.Unbeaten
        (VotingRulesOnMenu.supermajorityRule (3 / 4)) cyclePay
        cycleShares {cycleA, cycleB, cycleC} c) := by
  have hcond : ∀ i : Fin 3,
      ¬ VotingPower.Decisive cycleShares (3 / 4)
        (Finset.univ \ {i}) := by
    intro i hdec
    have hcard : (Finset.univ \ {i}).card = 2 := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ {i})]
      simp [Finset.card_univ]
    unfold VotingPower.Decisive VotingPower.weight cycleShares
      at hdec
    rw [Finset.sum_const, Finset.sum_const, hcard] at hdec
    simp [Finset.card_univ] at hdec
    norm_num at hdec
  refine ⟨⟨fun i => by unfold cycleShares; norm_num, ?_⟩,
    majority_cycle.2.2.2, hcond, ?_⟩
  · unfold cycleShares
    rw [Finset.sum_const]
    simp [Finset.card_univ]
  · exact supermajority_stable_choice cyclePay cycleShares
      (fun i => by unfold cycleShares; norm_num) (3 / 4) hcond
      {cycleA, cycleB, cycleC} ⟨cycleA, by simp⟩

#print axioms AmendmentCycles.amendment_cycles_witness

end AmendmentCycles
