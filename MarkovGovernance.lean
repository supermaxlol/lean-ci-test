/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import VotingPower
import VotingRulesOnMenu
import MarkovStationary
import FixedPointTheorems.kakutani

/-!
# Markov governance: stationary voting equilibrium (Stage 1287)

Finite governance (Milestone 3) chose amendments by backward induction
over a finite horizon. This stage is the infinite-horizon analogue in
the landed adoption form of Stages 1253/1265/1268: a finite state space
`G` (constitutions, access regimes, or shock-constitution pairs), a
supplied agenda proposal `prop : G → G`, state-dependent decisiveness
weights and quota at the status-quo state, and an abstract payoff
`pay : G → I → ℝ`. A stationary voting equilibrium is a time-homogeneous
adoption probability `p : G → ℝ` together with a continuation value
`V : G → I → ℝ` satisfying `V = T p V`, such that the proposal is
adopted for sure when a decisive coalition strictly prefers it at `V`,
and rejected for sure when a decisive coalition strictly prefers the
status quo at `V`.

Four objects must not be conflated. (1) An invariant law of a supplied
amendment kernel: existence is Stage 1110, cited here as a derived leg;
it is not an equilibrium (the identity kernel makes every law
stationary even when a beater exists, proved below) and not stability.
(2) A stationary distribution supported on unbeaten constitutions:
fails exactly at Stage 1267's cycle. (3) Ballot-game Markov-perfect
equilibrium: **OPEN, named** — the base has no individual-ballot or
aggregation primitive and no mixed-Nash machinery, and inventing
ballots would smuggle in the aggregation the earlier NEGATIVEs refuse.
(4) The adopted notion above. The mixed `p` is a supplied
agenda/coalition randomisation device, not holder mixed strategies and
not Nash. Mixing is over adoption lotteries on menu items actually
visited; it never forms a midpoint constitution and never averages
quotas, so `no_fake_convexity` (Stage 1241) is respected: every
realised constitution is a menu item with its own decisive family.
Lottery mixing restores existence of a self-consistent adoption rule,
not of an unbeaten constitution.

**Results.**

* `beatsG_regression`: at constant weights and quota one half, `BeatsG`
  is Stage 1265 `VotingRulesOnMenu.Beats` under `majorityRule`.
* `beats_not_both_ways`: at quota at least one half, the proposal and
  the status quo cannot both be strictly preferred by decisive
  coalitions (Stage 1265 `quota_proper`).
* `stationary_value_exists_unique`: for `0 ≤ β < 1` and any adoption
  probabilities, a unique continuation value exists, by Stage 258
  `blackwell_fixed_point`; value iteration converges to it. The
  operator is affine — no maximisation, in contrast to `mdp_bellman`.
* `mixed_stationary_equilibrium_exists` (headline): at quotas at least
  one half and non-negative weights, a mixed stationary voting
  equilibrium exists. Route: Kakutani (Stage 1277 interface) on the
  joint cube-and-value-box, with best-response correspondence in `p`
  times the value operator in `V`; closed graph because strict beats
  is open in `V` and the value operator is jointly continuous.
  **Strengthened hypotheses, for the release notes:** `β < 1` (the
  finite horizon allowed `β = 1`) and `q ≥ 1/2` (below one half both
  directions can beat at once and the correspondence is
  empty-valued).
* `invariant_law_of_equilibrium`: the equilibrium kernel has an
  invariant law (Stage 1110 `exists_stationary`, cited, not
  re-proved). The law is derived; the equilibrium is `(p, V)`; neither
  implies the path settles.
* `pure_equilibrium_of_prop_id`: a status-quo agenda has the pure
  equilibrium `p = 0`. Pure existence in general is **OPEN, named** —
  no pure-failure exhibit is known in adoption form, and
  non-existence is not claimed.
* NEGATIVE `beta_one_no_value`: at `β = 1` with constant unit payoff
  no continuation value exists at all; the discount strengthening is
  essential, not technical.
* NEGATIVE `equilibrium_not_unique`: constant payoff with a swapping
  agenda — every adoption rule is an equilibrium, so the agenda, not
  preferences, selects the path.
* NEGATIVE `invariant_law_not_equilibrium`: the identity kernel has a
  stationary law while a decisive beater exists and adoption is zero.
* `markov_governance_witness` (non-vacuity): Stage 1267's three-cycle
  at `β = 1/2`, quotas one half, equal weights: the cyclic pure
  equilibrium `p ≡ 1` with values computed explicitly
  (`V A 0 = 18 / 7`), every headline hypothesis discharged
  numerically, and the status-quo rule `p ≡ 0` shown not to be an
  equilibrium on the same data.

**Built on.** Stage 1265 `VotingPower.Decisive`, `quota_proper`,
`VotingRulesOnMenu.Beats`, `majorityRule`; Stage 258
`BellmanContraction.blackwell_fixed_point`; Stage 1110
`MarkovStationary.exists_stationary`; Stage 1277
`kakutani_fixed_point` (Stage 1277 interface form; the
toolkit module itself cannot be imported here because its
`SetValuedGND` lineage duplicates the copy already carried by
the Stage 1265 chain); Stage 1267's cycle exhibit
values. Boundary citations, not imported: Stage 1241
`no_fake_convexity`, Stage 1235 contingent constitutions (the shock
instantiation `G = S × menu`), Stages 1253/1268 successor forms.

**Status: PARTIAL.** Existence is for the mixed adoption form at
quotas at least one half, with menu, agenda, weights, quotas, payoff,
shares and discount supplied. Derived: the value, the self-consistent
adoption rule, the invariant law.

**Not claimed.** Ballot-game Markov-perfect equilibrium (OPEN); pure
existence in general (OPEN); uniqueness; that an invariant law is an
equilibrium or that paths settle; generated shares (Milestone 2 /
Stage 1270 interface — shares here are a fixed supplied interface);
any statement at `β = 1` or quota below one half.
-/

open Filter Topology

namespace MarkovGovernance

variable {G I : Type*} [Fintype G] [DecidableEq G] [Nonempty G]
  [Fintype I] [DecidableEq I] [Nonempty I]

/-- The proposal `c'` beats the status quo `c` at payoff `pay` when a
coalition decisive at the status-quo state's weights and quota
strictly prefers `c'`, member by member. -/
def BeatsG (w : G → I → ℝ) (q : G → ℝ) (pay : G → I → ℝ) (c' c : G) :
    Prop :=
  ∃ S : Finset I,
    VotingPower.Decisive (w c) (q c) S ∧ ∀ i ∈ S, pay c i < pay c' i

#print axioms MarkovGovernance.BeatsG

/-- The status quo `c` beats its agenda proposal `prop c` at payoff
`pay`: decisiveness is still evaluated at the status-quo state, so
both directions of comparison use the same decisive family. -/
def StatusQuoBeats (w : G → I → ℝ) (q : G → ℝ) (prop : G → G)
    (pay : G → I → ℝ) (c : G) : Prop :=
  ∃ S : Finset I,
    VotingPower.Decisive (w c) (q c) S ∧
      ∀ i ∈ S, pay (prop c) i < pay c i

#print axioms MarkovGovernance.StatusQuoBeats

/-- Amendment kernel of an adoption rule `p`: move to the proposal
with probability `p c`, stay with probability `1 - p c`. -/
def kernelOf (prop : G → G) (p : G → ℝ) : G → G → ℝ :=
  fun c c' =>
    (if c' = prop c then p c else 0) + (if c' = c then 1 - p c else 0)

#print axioms MarkovGovernance.kernelOf

/-- Continuation-value operator of an adoption rule: current payoff
plus discounted expected continuation under the kernel. Affine in
`V` — there is no maximisation. -/
def valueOp (prop : G → G) (pay : G → I → ℝ) (β : ℝ) (p : G → ℝ)
    (V : G → I → ℝ) : G → I → ℝ :=
  fun c i => pay c i + β * ((1 - p c) * V c i + p c * V (prop c) i)

#print axioms MarkovGovernance.valueOp

/-- **Stationary voting equilibrium, mixed adoption form.** The
adoption probability is one when the proposal beats the status quo
at the continuation value, zero when the status quo beats the
proposal at the value, and unrestricted between. -/
structure MixedStationaryVotingEquilibrium (w : G → I → ℝ) (q : G → ℝ)
    (prop : G → G) (pay : G → I → ℝ) (β : ℝ) where
  p : G → ℝ
  V : G → I → ℝ
  p_mem : ∀ c, p c ∈ Set.Icc (0 : ℝ) 1
  value_eq : V = valueOp prop pay β p V
  adopt_of_beats : ∀ c, BeatsG w q V (prop c) c → p c = 1
  reject_of_beats : ∀ c, StatusQuoBeats w q prop V c → p c = 0

#print axioms MarkovGovernance.MixedStationaryVotingEquilibrium

omit [Nonempty I] in
/-- **Regression to Stage 1265.** At constant share weights and quota
one half, `BeatsG` is `VotingRulesOnMenu.Beats` under the majority
rule. -/
theorem beatsG_regression (x : I → ℝ)
    (pay : ComputeConstitutionalAmendments.Constitution → I → ℝ)
    (c' c : ComputeConstitutionalAmendments.Constitution) :
    BeatsG (fun _ => x) (fun _ => 1 / 2) pay c' c ↔
      VotingRulesOnMenu.Beats VotingRulesOnMenu.majorityRule pay x c' c := by
  unfold BeatsG VotingRulesOnMenu.Beats VotingRulesOnMenu.majorityRule
  simp

#print axioms MarkovGovernance.beatsG_regression

omit [Fintype G] [DecidableEq G] [Nonempty G] [DecidableEq I] [Nonempty I] in
/-- No decisive coalition strictly prefers a payoff to itself. -/
theorem no_decisive_self_preference {w : G → I → ℝ} {q : G → ℝ}
    (hw : ∀ c i, 0 ≤ w c i) (hq : ∀ c, 0 ≤ q c) (a : I → ℝ) (c : G) :
    ¬ ∃ S : Finset I,
      VotingPower.Decisive (w c) (q c) S ∧ ∀ i ∈ S, a i < a i := by
  rintro ⟨S, hdec, hpref⟩
  by_cases hS : S.Nonempty
  · obtain ⟨i, hi⟩ := hS
    exact lt_irrefl _ (hpref i hi)
  · rw [Finset.not_nonempty_iff_eq_empty] at hS
    subst hS
    unfold VotingPower.Decisive VotingPower.weight at hdec
    simp only [Finset.sum_empty] at hdec
    have hW : 0 ≤ ∑ i, w c i :=
      Finset.sum_nonneg fun i _ => hw c i
    exact absurd hdec (not_lt_of_ge (mul_nonneg (hq c) hW))

#print axioms MarkovGovernance.no_decisive_self_preference

omit [Fintype G] [DecidableEq G] [Nonempty G] [Nonempty I] in
/-- **Both directions cannot beat at once at quota at least one
half.** Decisive coalitions intersect (Stage 1265 `quota_proper`),
and a common member cannot strictly prefer each side to the other.
This is what makes the best-response correspondence nonempty-valued;
below quota one half it fails. -/
theorem beats_not_both_ways {w : G → I → ℝ} {q : G → ℝ} {prop : G → G}
    {pay : G → I → ℝ} (hw : ∀ c i, 0 ≤ w c i) (hq : ∀ c, 1 / 2 ≤ q c)
    (c : G) :
    ¬ (BeatsG w q pay (prop c) c ∧ StatusQuoBeats w q prop pay c) := by
  rintro ⟨⟨S, hS, hSpref⟩, ⟨T, hT, hTpref⟩⟩
  by_cases hdis : Disjoint S T
  · exact VotingPower.quota_proper (w := w c) (q := q c)
      (fun i => hw c i) (hq c) hdis ⟨hS, hT⟩
  · rw [Finset.not_disjoint_iff] at hdis
    obtain ⟨i, hiS, hiT⟩ := hdis
    exact absurd (lt_trans (hSpref i hiS) (hTpref i hiT)) (lt_irrefl _)

#print axioms MarkovGovernance.beats_not_both_ways

omit [DecidableEq G] [Nonempty G] [DecidableEq I] [Nonempty I] in
/-- **Unique stationary continuation value.** For `0 ≤ β < 1` and any
adoption probabilities, exactly one `V` satisfies `V = T p V`, and
value iteration converges to it from any start (Stage 258
`blackwell_fixed_point` on the product state-holder space). -/
theorem stationary_value_exists_unique (prop : G → G) (pay : G → I → ℝ)
    {β : ℝ} (hβ : 0 ≤ β) (hβ1 : β < 1) {p : G → ℝ}
    (hp : ∀ c, p c ∈ Set.Icc (0 : ℝ) 1) :
    ∃ V : G → I → ℝ, V = valueOp prop pay β p V ∧
      (∀ W : G → I → ℝ, W = valueOp prop pay β p W → W = V) ∧
      ∀ V0 : G → I → ℝ,
        Tendsto (fun n => (valueOp prop pay β p)^[n] V0) atTop (𝓝 V) := by
  classical
  set T : (G × I → ℝ) → (G × I → ℝ) := fun v x =>
    pay x.1 x.2 +
      β * ((1 - p x.1) * v (x.1, x.2) + p x.1 * v (prop x.1, x.2)) with hT
  have hmono : ∀ v w : G × I → ℝ, (∀ x, v x ≤ w x) → ∀ x, T v x ≤ T w x := by
    intro v w hvw x
    have h1 : (1 - p x.1) * v (x.1, x.2) + p x.1 * v (prop x.1, x.2)
        ≤ (1 - p x.1) * w (x.1, x.2) + p x.1 * w (prop x.1, x.2) := by
      have ha : 0 ≤ 1 - p x.1 := by
        have := (hp x.1).2; linarith
      have hb : 0 ≤ p x.1 := (hp x.1).1
      exact add_le_add (mul_le_mul_of_nonneg_left (hvw _) ha)
        (mul_le_mul_of_nonneg_left (hvw _) hb)
    have h2 := mul_le_mul_of_nonneg_left h1 hβ
    show pay x.1 x.2 + β * _ ≤ pay x.1 x.2 + β * _
    linarith
  have hdisc : ∀ (v : G × I → ℝ) (k : ℝ), 0 ≤ k →
      ∀ x, T (fun y => v y + k) x ≤ T v x + β * k := by
    intro v k _ x
    have heq : T (fun y => v y + k) x = T v x + β * k := by
      show pay x.1 x.2 +
          β * ((1 - p x.1) * (v (x.1, x.2) + k) +
            p x.1 * (v (prop x.1, x.2) + k))
        = (pay x.1 x.2 +
          β * ((1 - p x.1) * v (x.1, x.2) + p x.1 * v (prop x.1, x.2)))
          + β * k
      ring
    exact heq.le
  obtain ⟨v, hv, huniq, hiter⟩ :=
    BellmanContraction.blackwell_fixed_point T β hβ hβ1 hmono hdisc
  refine ⟨fun c i => v (c, i), ?_, ?_, ?_⟩
  · funext c i
    have h := congrFun hv (c, i)
    show v (c, i) = valueOp prop pay β p (fun c i => v (c, i)) c i
    unfold valueOp
    exact h.symm
  · intro W hW
    have hWT : T (fun x => W x.1 x.2) = (fun x => W x.1 x.2) := by
      funext x
      have h := congrFun (congrFun hW x.1) x.2
      show pay x.1 x.2 +
          β * ((1 - p x.1) * W x.1 x.2 + p x.1 * W (prop x.1) x.2)
        = W x.1 x.2
      unfold valueOp at h
      rw [← h]
    have h : (fun x => W x.1 x.2) = v :=
      huniq (fun x => W x.1 x.2) hWT
    funext c i
    exact congrFun h (c, i)
  · intro V0
    have h := hiter (fun x => V0 x.1 x.2)
    have hcont : Continuous (fun u : G × I → ℝ => fun c i => u (c, i)) :=
      continuous_pi fun c => continuous_pi fun i => continuous_apply (c, i)
    have hlim := (hcont.tendsto v).comp h
    refine hlim.congr (fun n => ?_)
    induction n with
    | zero => rfl
    | succ n ih =>
      show (fun c i => (T^[n + 1] (fun x => V0 x.1 x.2)) (c, i))
        = (valueOp prop pay β p)^[n + 1] V0
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      funext c i
      show pay c i +
          β * ((1 - p c) * (T^[n] (fun x => V0 x.1 x.2)) (c, i) +
            p c * (T^[n] (fun x => V0 x.1 x.2)) (prop c, i))
        = valueOp prop pay β p ((valueOp prop pay β p)^[n] V0) c i
      show pay c i +
          β * ((1 - p c) * (T^[n] (fun x => V0 x.1 x.2)) (c, i) +
            p c * (T^[n] (fun x => V0 x.1 x.2)) (prop c, i))
        = pay c i +
          β * ((1 - p c) * ((valueOp prop pay β p)^[n] V0) c i +
            p c * ((valueOp prop pay β p)^[n] V0) (prop c) i)
      rw [show (T^[n] (fun x => V0 x.1 x.2)) (c, i)
            = ((valueOp prop pay β p)^[n] V0) c i from
          congrFun (congrFun ih c) i,
        show (T^[n] (fun x => V0 x.1 x.2)) (prop c, i)
            = ((valueOp prop pay β p)^[n] V0) (prop c) i from
          congrFun (congrFun ih (prop c)) i]

#print axioms MarkovGovernance.stationary_value_exists_unique

/-- Best-response adoption rules at a continuation value `V`: adopt
for sure where the proposal beats, reject for sure where the status
quo beats, anything between elsewhere. -/
def bestResponse (w : G → I → ℝ) (q : G → ℝ) (prop : G → G)
    (V : G → I → ℝ) : Set (G → ℝ) :=
  {r | ∀ c, r c ∈ Set.Icc (0 : ℝ) 1 ∧
    (BeatsG w q V (prop c) c → r c = 1) ∧
    (StatusQuoBeats w q prop V c → r c = 0)}

#print axioms MarkovGovernance.bestResponse

omit [DecidableEq G] [Nonempty G] [Nonempty I] in
/-- **Headline: mixed stationary voting equilibrium exists.** At
quotas at least one half, non-negative weights and `0 ≤ β < 1`, some
adoption rule and continuation value are mutually consistent.
Kakutani (Stage 1277) on the joint adoption-cube × value-box; the
joint formulation avoids proving continuity of the value in `p` —
the value operator is jointly continuous and strict beats is open
in `V`. -/
theorem mixed_stationary_equilibrium_exists {w : G → I → ℝ} {q : G → ℝ}
    {prop : G → G} {pay : G → I → ℝ} {β : ℝ}
    (hw : ∀ c i, 0 ≤ w c i) (hq : ∀ c, 1 / 2 ≤ q c)
    (hβ : 0 ≤ β) (hβ1 : β < 1)
    (B : ℝ) (hB0 : 0 ≤ B) (hB : ∀ c i, |pay c i| ≤ B) :
    Nonempty (MixedStationaryVotingEquilibrium w q prop pay β) := by
  classical
  set M : ℝ := B / (1 - β) with hM
  have hβ' : (0 : ℝ) < 1 - β := by linarith
  have hM0 : 0 ≤ M := div_nonneg hB0 hβ'.le
  have hBM : B + β * M = M := by
    rw [hM]
    field_simp [hβ'.ne']; ring
  set s : Set ((G → ℝ) × (G → I → ℝ)) :=
    Set.Icc (fun _ => 0) (fun _ => 1) ×ˢ
      Set.Icc (fun _ _ => -M) (fun _ _ => M) with hs
  have hcvx : Convex ℝ s :=
    (convex_Icc _ _).prod (convex_Icc _ _)
  have hcmpct : IsCompact s := by
    have h1 : IsCompact (Set.Icc (fun _ => (0 : ℝ)) (fun _ => 1) :
        Set (G → ℝ)) := by
      rw [← Set.pi_univ_Icc]
      exact isCompact_univ_pi fun _ => isCompact_Icc
    have h2 : IsCompact (Set.Icc (fun _ _ => -M) (fun _ _ => M) :
        Set (G → I → ℝ)) := by
      rw [← Set.pi_univ_Icc]
      refine isCompact_univ_pi fun _ => ?_
      rw [← Set.pi_univ_Icc]
      exact isCompact_univ_pi fun _ => isCompact_Icc
    exact h1.prod h2
  have hne : s.Nonempty :=
    ⟨(fun _ => 0, fun _ _ => 0),
      ⟨⟨fun c => le_refl 0, fun c => zero_le_one⟩,
        ⟨fun c i => by linarith, fun c i => hM0⟩⟩⟩
  set f : s → Set ((G → ℝ) × (G → I → ℝ)) := fun x =>
    bestResponse w q prop x.1.2 ×ˢ {valueOp prop pay β x.1.1 x.1.2} with hf
  have hval : ∀ x : s, f x ⊆ s ∧ Convex ℝ (f x) ∧ (f x).Nonempty := by
    intro x
    obtain ⟨⟨p, V⟩, hp, hV⟩ := x
    have hp' : ∀ c, p c ∈ Set.Icc (0 : ℝ) 1 :=
      fun c => ⟨hp.1 c, hp.2 c⟩
    have hV' : ∀ c i, |V c i| ≤ M :=
      fun c i => abs_le.mpr ⟨hV.1 c i, hV.2 c i⟩
    refine ⟨?_, ?_, ?_⟩
    · rintro ⟨r, W⟩ ⟨hr, rfl⟩
      have hbound : ∀ c i, |valueOp prop pay β p V c i| ≤ M := by
        intro c i
        unfold valueOp
        calc |pay c i + β * ((1 - p c) * V c i + p c * V (prop c) i)|
            ≤ B + β * M := by
              refine le_trans (abs_add_le _ _) ?_
              have h1 : |β * ((1 - p c) * V c i + p c * V (prop c) i)|
                  ≤ β * M := by
                rw [abs_mul, abs_of_nonneg hβ]
                refine mul_le_mul_of_nonneg_left ?_ hβ
                calc |(1 - p c) * V c i + p c * V (prop c) i|
                    ≤ (1 - p c) * M + p c * M := by
                      refine le_trans (abs_add_le _ _) ?_
                      have ha : 0 ≤ 1 - p c := by
                        have := (hp' c).2; linarith
                      have hb : 0 ≤ p c := (hp' c).1
                      rw [abs_mul, abs_mul, abs_of_nonneg ha,
                        abs_of_nonneg hb]
                      exact add_le_add
                        (mul_le_mul_of_nonneg_left (hV' c i) ha)
                        (mul_le_mul_of_nonneg_left (hV' (prop c) i) hb)
                  _ = M := by ring
              exact add_le_add (hB c i) h1
          _ = M := hBM
      exact ⟨⟨fun c => (hr c).1.1, fun c => (hr c).1.2⟩,
        ⟨fun c i => (abs_le.mp (hbound c i)).1,
          fun c i => (abs_le.mp (hbound c i)).2⟩⟩
    · refine Convex.prod ?_ (convex_singleton _)
      intro r hr r' hr' a b ha hb hab c
      obtain ⟨hrc, hadopt, hreject⟩ := hr c
      obtain ⟨hr'c, hadopt', hreject'⟩ := hr' c
      refine ⟨?_, ?_, ?_⟩
      · have h := (convex_Icc (0 : ℝ) 1) hrc hr'c ha hb hab
        simpa [Pi.add_apply, Pi.smul_apply, smul_eq_mul] using h
      · intro hbeat
        have e1 : r c = 1 := hadopt hbeat
        have e2 : r' c = 1 := hadopt' hbeat
        show (a • r + b • r') c = 1
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, e1, e2, mul_one]
        exact hab
      · intro hbeat
        have e1 : r c = 0 := hreject hbeat
        have e2 : r' c = 0 := hreject' hbeat
        show (a • r + b • r') c = 0
        simp [Pi.add_apply, Pi.smul_apply, smul_eq_mul, e1, e2]
    · refine ⟨(fun c => if BeatsG w q V (prop c) c then 1 else 0,
        valueOp prop pay β p V), ?_, rfl⟩
      intro c
      refine ⟨?_, ?_, ?_⟩
      · by_cases h : BeatsG w q V (prop c) c <;> simp [h]
      · intro h
        simp [h]
      · intro h
        have hnb : ¬ BeatsG w q V (prop c) c := fun hb =>
          beats_not_both_ways hw hq c ⟨hb, h⟩
        simp [hnb]
  have hcg : closedGraph f := by
    apply IsSeqClosed.isClosed
    intro u l hu hl
    obtain ⟨⟨⟨p, V⟩, hmem⟩, r, W⟩ := l
    have hplim : Tendsto (fun n => (u n).1.1.1) atTop (𝓝 p) :=
      ((continuous_fst.comp
        (continuous_subtype_val.comp continuous_fst)).tendsto _).comp hl
    have hVlim : Tendsto (fun n => (u n).1.1.2) atTop (𝓝 V) :=
      ((continuous_snd.comp
        (continuous_subtype_val.comp continuous_fst)).tendsto _).comp hl
    have hrlim : Tendsto (fun n => (u n).2.1) atTop (𝓝 r) :=
      ((continuous_fst.comp continuous_snd).tendsto _).comp hl
    have hWlim : Tendsto (fun n => (u n).2.2) atTop (𝓝 W) :=
      ((continuous_snd.comp continuous_snd).tendsto _).comp hl
    have hVpt : ∀ c i, Tendsto (fun n => (u n).1.1.2 c i) atTop (𝓝 (V c i)) :=
      fun c i => (((continuous_apply i).comp (continuous_apply c) :
        Continuous fun V : G → I → ℝ => V c i).tendsto V).comp hVlim
    have hrpt : ∀ c, Tendsto (fun n => (u n).2.1 c) atTop (𝓝 (r c)) :=
      fun c => (continuous_apply c).tendsto _ |>.comp hrlim
    have hW : W = valueOp prop pay β p V := by
      have hcont : Continuous
          (fun x : (G → ℝ) × (G → I → ℝ) => valueOp prop pay β x.1 x.2) := by
        unfold valueOp
        refine continuous_pi fun c => continuous_pi fun i => ?_
        refine Continuous.add continuous_const ?_
        refine Continuous.mul continuous_const ?_
        refine Continuous.add ?_ ?_
        · exact ((continuous_const.sub
            ((continuous_apply c).comp continuous_fst))).mul
            ((continuous_apply i).comp
              ((continuous_apply c).comp continuous_snd))
        · exact ((continuous_apply c).comp continuous_fst).mul
            ((continuous_apply i).comp
              ((continuous_apply (prop c)).comp continuous_snd))
      have hlim := (hcont.tendsto (p, V)).comp (hplim.prodMk_nhds hVlim)
      have heq : (fun n => valueOp prop pay β (u n).1.1.1 (u n).1.1.2)
          = (fun n => (u n).2.2) := by
        funext n
        exact ((hu n).2).symm
      have hlim' : Tendsto
          (fun n => valueOp prop pay β (u n).1.1.1 (u n).1.1.2)
          atTop (𝓝 (valueOp prop pay β p V)) := hlim
      rw [heq] at hlim'
      exact tendsto_nhds_unique hWlim hlim'
    refine ⟨?_, hW⟩
    intro c
    have hmem : ∀ n, (u n).2.1 c ∈ Set.Icc (0 : ℝ) 1 :=
      fun n => ((hu n).1 c).1
    refine ⟨?_, ?_, ?_⟩
    · exact isClosed_Icc.mem_of_tendsto (hrpt c)
        (Filter.Eventually.of_forall hmem)
    · rintro ⟨S, hdec, hpref⟩
      have hev : ∀ᶠ n in atTop, ∀ i ∈ S,
          (u n).1.1.2 c i < (u n).1.1.2 (prop c) i := by
        rw [Filter.eventually_all_finset]
        intro i hi
        exact (hVpt c i).eventually_lt (hVpt (prop c) i) (hpref i hi)
      have hone : ∀ᶠ n in atTop, (u n).2.1 c = 1 := by
        filter_upwards [hev] with n hn
        exact ((hu n).1 c).2.1 ⟨S, hdec, hn⟩
      exact tendsto_nhds_unique (hrpt c)
        (tendsto_const_nhds.congr' (hone.mono fun n hn => hn.symm))
    · rintro ⟨S, hdec, hpref⟩
      have hev : ∀ᶠ n in atTop, ∀ i ∈ S,
          (u n).1.1.2 (prop c) i < (u n).1.1.2 c i := by
        rw [Filter.eventually_all_finset]
        intro i hi
        exact (hVpt (prop c) i).eventually_lt (hVpt c i) (hpref i hi)
      have hzero : ∀ᶠ n in atTop, (u n).2.1 c = 0 := by
        filter_upwards [hev] with n hn
        exact ((hu n).1 c).2.2 ⟨S, hdec, hn⟩
      exact tendsto_nhds_unique (hrpt c)
        (tendsto_const_nhds.congr' (hzero.mono fun n hn => hn.symm))
  obtain ⟨x, hx⟩ := kakutani_fixed_point s hcvx hcmpct hne f hcg hval
  obtain ⟨⟨p, V⟩, hp, hV⟩ := x
  obtain ⟨hbr, hW⟩ := hx
  exact ⟨⟨p, V, fun c => (hbr c).1, hW,
    fun c => (hbr c).2.1, fun c => (hbr c).2.2⟩⟩

#print axioms MarkovGovernance.mixed_stationary_equilibrium_exists

omit [DecidableEq I] [Nonempty I] in
/-- **Invariant law of an equilibrium kernel, derived.** Stage 1110
`exists_stationary` cited, not re-proved. The law is a consequence
of the equilibrium, not the equilibrium itself. -/
theorem invariant_law_of_equilibrium {w : G → I → ℝ} {q : G → ℝ}
    {prop : G → G} {pay : G → I → ℝ} {β : ℝ}
    (eq : MixedStationaryVotingEquilibrium w q prop pay β) :
    ∃ μ : G → ℝ, MarkovStationary.Law μ ∧
      InvariantLaws.Stationary (kernelOf prop eq.p) μ := by
  classical
  refine MarkovStationary.exists_stationary (P := kernelOf prop eq.p) ?_ ?_
  · intro c c'
    unfold kernelOf
    have h1 : 0 ≤ eq.p c := (eq.p_mem c).1
    have h2 : 0 ≤ 1 - eq.p c := by
      have := (eq.p_mem c).2; linarith
    split_ifs <;> linarith
  · intro c
    unfold kernelOf
    rw [Finset.sum_add_distrib]
    simp

#print axioms MarkovGovernance.invariant_law_of_equilibrium

omit [DecidableEq G] [Nonempty G] [DecidableEq I] [Nonempty I] in
/-- **Pure equilibrium at a status-quo agenda.** If the agenda only
ever proposes the status quo, `p = 0` is a pure stationary
equilibrium: no decisive coalition strictly prefers a state to
itself. Pure existence beyond stated conditions is OPEN. -/
theorem pure_equilibrium_of_prop_id {w : G → I → ℝ} {q : G → ℝ}
    {pay : G → I → ℝ} {β : ℝ}
    (hw : ∀ c i, 0 ≤ w c i) (hq : ∀ c, 0 ≤ q c)
    (hβ : 0 ≤ β) (hβ1 : β < 1) :
    ∃ eq : MixedStationaryVotingEquilibrium w q id pay β,
      ∀ c, eq.p c = 0 := by
  obtain ⟨V, hV, -, -⟩ := stationary_value_exists_unique id pay hβ hβ1
    (p := fun _ => 0) (fun c => ⟨le_refl 0, zero_le_one⟩)
  refine ⟨⟨fun _ => 0, V, fun c => ⟨le_refl 0, zero_le_one⟩, hV, ?_,
    fun c _ => rfl⟩, fun c => rfl⟩
  intro c hbeat
  exfalso
  obtain ⟨S, hdec, hpref⟩ := hbeat
  exact no_decisive_self_preference hw hq (V c) c ⟨S, hdec, hpref⟩

#print axioms MarkovGovernance.pure_equilibrium_of_prop_id

omit [DecidableEq G] [Fintype I] [DecidableEq I] in
/-- **NEGATIVE: no continuation value at `β = 1`.** Constant unit
payoff gives `V = 1 + V` at adoption probabilities in `[0, 1]`
(the bound is essential: outside it the equation can hold).
The discount strengthening in the headline
is essential; finite-horizon values grow without bound instead. -/
theorem beta_one_no_value (prop : G → G) (p : G → ℝ)
    (hp : ∀ c, p c ∈ Set.Icc (0 : ℝ) 1) :
    ¬ ∃ V : G → I → ℝ,
      V = valueOp prop (fun _ _ => 1) 1 p V := by
  rintro ⟨V, hV⟩
  obtain ⟨i⟩ := ‹Nonempty I›
  obtain ⟨c, -, hcmin⟩ := Finset.exists_min_image Finset.univ
    (fun c => V c i) Finset.univ_nonempty
  have h := congrFun (congrFun hV c) i
  unfold valueOp at h
  have hle : V c i ≤ V (prop c) i :=
    hcmin (prop c) (Finset.mem_univ _)
  have h1 : (0 : ℝ) ≤ p c := (hp c).1
  have h2 : p c ≤ 1 := (hp c).2
  nlinarith [h, mul_nonneg h1 (sub_nonneg.mpr hle)]

#print axioms MarkovGovernance.beta_one_no_value

/-- **NEGATIVE: equilibrium is not unique.** Constant payoff, swapping
agenda on two states: no coalition strictly prefers anything, so
both `p = 0` and `p = 1` are equilibria. The agenda selects the
path, not preferences. -/
theorem equilibrium_not_unique :
    ∃ eq₀ eq₁ : MixedStationaryVotingEquilibrium
        ((fun _ _ => (1 : ℝ)) : Fin 2 → Fin 2 → ℝ)
        ((fun _ => 1 / 2) : Fin 2 → ℝ)
        (fun c : Fin 2 => 1 - c)
        ((fun _ _ => 0) : Fin 2 → Fin 2 → ℝ) (1 / 2),
      (∀ c, eq₀.p c = 0) ∧ (∀ c, eq₁.p c = 1) := by
  have hmk : ∀ k : ℝ, k ∈ Set.Icc (0 : ℝ) 1 →
      ∃ eq : MixedStationaryVotingEquilibrium
          ((fun _ _ => (1 : ℝ)) : Fin 2 → Fin 2 → ℝ)
          ((fun _ => 1 / 2) : Fin 2 → ℝ) (fun c : Fin 2 => 1 - c)
          ((fun _ _ => 0) : Fin 2 → Fin 2 → ℝ)
          (1 / 2), ∀ c, eq.p c = k := by
    intro k hk
    refine ⟨⟨fun _ => k, fun _ _ => 0, fun c => hk, ?_, ?_, ?_⟩,
      fun c => rfl⟩
    · funext c i
      simp [valueOp]
    · rintro c ⟨S, hdec, hpref⟩
      exfalso
      exact no_decisive_self_preference
        (w := fun _ _ => (1 : ℝ)) (q := fun _ => 1 / 2)
        (fun _ _ => zero_le_one)
        (fun _ => by norm_num) (fun _ => (0 : ℝ)) c ⟨S, hdec, hpref⟩
    · rintro c ⟨S, hdec, hpref⟩
      exfalso
      exact no_decisive_self_preference
        (w := fun _ _ => (1 : ℝ)) (q := fun _ => 1 / 2)
        (fun _ _ => zero_le_one)
        (fun _ => by norm_num) (fun _ => (0 : ℝ)) c ⟨S, hdec, hpref⟩
  obtain ⟨eq₀, h₀⟩ := hmk 0 ⟨le_refl 0, zero_le_one⟩
  obtain ⟨eq₁, h₁⟩ := hmk 1 ⟨zero_le_one, le_refl 1⟩
  exact ⟨eq₀, eq₁, h₀, h₁⟩

#print axioms MarkovGovernance.equilibrium_not_unique

/-- **NEGATIVE: an invariant law is not an equilibrium.** Two states,
adoption zero: the kernel is the identity, the uniform law is
stationary, yet a decisive coalition strictly prefers state `1` to
state `0` at the payoff, so the adoption rule violates the
equilibrium condition. -/
theorem invariant_law_not_equilibrium :
    MarkovStationary.Law (fun _ : Fin 2 => (1 : ℝ) / 2) ∧
    InvariantLaws.Stationary
      (kernelOf (fun c : Fin 2 => 1 - c) (fun _ => 0))
      (fun _ => (1 : ℝ) / 2) ∧
    BeatsG ((fun _ _ => (1 : ℝ)) : Fin 2 → Fin 1 → ℝ)
      ((fun _ => 1 / 2) : Fin 2 → ℝ)
      ((fun c _ => if c = 0 then 0 else 1) : Fin 2 → Fin 1 → ℝ) 1 0 := by
  classical
  refine ⟨⟨fun _ => by norm_num, by norm_num [Fin.sum_univ_two]⟩,
    ?_, ?_⟩
  · intro c'
    unfold kernelOf
    simp [Finset.sum_ite_eq, Finset.mem_univ]
  · refine ⟨{0}, ?_, ?_⟩
    · unfold VotingPower.Decisive VotingPower.weight
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        Finset.card_singleton, nsmul_eq_mul]
      norm_num
    · intro i _
      norm_num

#print axioms MarkovGovernance.invariant_law_not_equilibrium

/-- Cycle payoff of Stage 1267, abstracted to `Fin 3` states:
holder `0` ranks A > B > C, holder `1` ranks B > C > A, holder `2`
ranks C > A > B. -/
def cyclePayG : Fin 3 → Fin 3 → ℝ :=
  ![![2, 0, 1], ![1, 2, 0], ![0, 1, 2]]

#print axioms MarkovGovernance.cyclePayG

/-- Agenda proposing the majority beater: A → C, B → A, C → B. -/
def cyclePropG : Fin 3 → Fin 3 := ![2, 0, 1]

#print axioms MarkovGovernance.cyclePropG

/-- Continuation values of the cyclic rule at `β = 1/2`, computed
from `V = pay + (1/2) V ∘ prop`. -/
noncomputable def cycleValueG : Fin 3 → Fin 3 → ℝ :=
  ![![18 / 7, 8 / 7, 16 / 7], ![16 / 7, 18 / 7, 8 / 7],
    ![8 / 7, 16 / 7, 18 / 7]]

#print axioms MarkovGovernance.cycleValueG

/-- **Non-vacuity witness.** Stage 1267's cycle at `β = 1/2`, quotas
one half, equal weights one third: every headline hypothesis holds
numerically, the cyclic rule `p ≡ 1` is a pure stationary voting
equilibrium with the computed values, and the status-quo rule
`p ≡ 0` is not an equilibrium on the same data — patience does not
break the cycle, and neither does refusing to move. -/
theorem markov_governance_witness :
    (∀ c i : Fin 3, 0 ≤ (fun _ _ => (1 : ℝ) / 3) c i) ∧
    (∀ c : Fin 3, 1 / 2 ≤ (fun _ => (1 : ℝ) / 2) c) ∧
    (0 : ℝ) ≤ 1 / 2 ∧ (1 : ℝ) / 2 < 1 ∧
    (∀ c i, |cyclePayG c i| ≤ 2) ∧
    ∃ eq : MixedStationaryVotingEquilibrium (fun _ _ => (1 : ℝ) / 3)
        (fun _ => 1 / 2) cyclePropG cyclePayG (1 / 2),
      (∀ c, eq.p c = 1) ∧ eq.V = cycleValueG ∧ eq.V 0 0 = 18 / 7 ∧
      BeatsG (fun _ _ => (1 : ℝ) / 3) (fun _ => 1 / 2)
        (fun c i => 2 * cyclePayG c i) (cyclePropG 0) 0 := by
  classical
  have hdec : ∀ S : Finset (Fin 3), S.card = 2 →
      VotingPower.Decisive (fun _ => (1 : ℝ) / 3) (1 / 2) S := by
    intro S hS
    unfold VotingPower.Decisive VotingPower.weight
    simp only [Finset.sum_const, hS, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    norm_num
  have hbeat : ∀ c, BeatsG (fun _ _ => (1 : ℝ) / 3) (fun _ => 1 / 2)
      cycleValueG (cyclePropG c) c := by
    intro c
    fin_cases c
    · refine ⟨{1, 2}, hdec {1, 2} (by decide), ?_⟩
      intro i hi
      fin_cases i
      · simp at hi
      · norm_num [cycleValueG, cyclePropG]
      · norm_num [cycleValueG, cyclePropG]
    · refine ⟨{0, 2}, hdec {0, 2} (by decide), ?_⟩
      intro i hi
      fin_cases i
      · norm_num [cycleValueG, cyclePropG]
      · simp at hi
      · norm_num [cycleValueG, cyclePropG]
    · refine ⟨{0, 1}, hdec {0, 1} (by decide), ?_⟩
      intro i hi
      fin_cases i
      · norm_num [cycleValueG, cyclePropG]
      · norm_num [cycleValueG, cyclePropG]
      · simp at hi
  have hnobeat : ∀ c, ¬ StatusQuoBeats (fun _ _ => (1 : ℝ) / 3)
      (fun _ => 1 / 2) cyclePropG cycleValueG c := by
    intro c h
    exact beats_not_both_ways (fun _ _ => by norm_num)
      (fun _ => le_refl _) c ⟨hbeat c, h⟩
  refine ⟨fun _ _ => by norm_num, fun _ => le_refl _, by norm_num,
    by norm_num, ?_, ⟨⟨fun _ => 1, cycleValueG,
      fun c => ⟨zero_le_one, le_refl 1⟩, ?_,
      fun c _ => rfl, fun c h => absurd h (hnobeat c)⟩,
      fun c => rfl, rfl, by norm_num [cycleValueG], ?_⟩⟩
  · intro c i
    fin_cases c <;> fin_cases i <;> norm_num [cyclePayG]
  · funext c i
    fin_cases c <;> fin_cases i <;>
      norm_num [valueOp, cyclePayG, cyclePropG, cycleValueG]
  · refine ⟨{1, 2}, hdec {1, 2} (by decide), ?_⟩
    intro i hi
    fin_cases i
    · simp at hi
    · norm_num [cyclePayG, cyclePropG]
    · norm_num [cyclePayG, cyclePropG]

#print axioms MarkovGovernance.markov_governance_witness

end MarkovGovernance
