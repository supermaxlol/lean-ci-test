import SelectProfile
import NetMaster

/-! Stage 712: the retention rate chosen by a vote (689's open item; A2 of CLOSE_PLAN).

689/702/703 took the share `λ` of the protection surplus carried as reserve as GIVEN. 711 allows any rule
`Λ(state, shock, realised state) ∈ [0, 1]`. Here the rule is a vote: each household `k` has an ideal retention
rate `t_k ∈ [0, 1]` and a weight `w_k ≥ 0` (both may depend on the state), and preferences over the rate are
single-peaked at `t_k`.

(i)   `rmed_mem`: the lowest weighted median `rmed w t` lies in `[0, 1]`.
(ii)  `rmed_low`, `rmed_high`: it is a weighted median: at least half the weight has ideal rate at or below it, and
      at least half at or above it.
(iii) `rmed_undefeated`: against ANY alternative rate `x`, at least half the weight weakly prefers `rmed` (the
      median voter theorem, single-peaked preferences).
(iv)  `voted_path`: with `Λ(p, ξ, s) = rmed (w p ξ s) (t p ξ s)`, 711's master loop has exactly one path for every
      sequence of shocks and states. The retention rate is then chosen inside the model, not given.

Not claimed: derivation of the ideal rates `t_k` from households' intertemporal problems (they are taken as
state-dependent primitives); strategic voting.
Status: PARTIAL. Ideal retention rates, weights and single peaked preferences are supplied. Deriving ideal points from household optimisation is OPEN. Later stages partly close it.
Update 2026-12-02: partly closed by later stages: ideal points taken as given (723, 745). The rest stays OPEN.
-/
noncomputable section
open scoped BigOperators
open scoped Classical
open Finset Set

namespace RetentionVote
open ControlVotesForeseen SelectProfile

variable {ι : Type*} [Fintype ι]

/-- The lowest weighted median of ideal rates in `[0, 1]`. -/
def rmed (w t : ι → ℝ) : ℝ := sInf {m | m ∈ Icc (0 : ℝ) 1 ∧ Low w t m}

section
variable {w t : ι → ℝ} (hw : ∀ k, 0 ≤ w k) (ht : ∀ k, t k ∈ Icc (0 : ℝ) 1)
include hw ht

lemma one_mem : (1 : ℝ) ∈ {m | m ∈ Icc (0 : ℝ) 1 ∧ Low w t m} := by
  refine ⟨⟨zero_le_one, le_rfl⟩, ?_⟩
  unfold Low
  rw [filter_true_of_mem fun k _ => (ht k).2]
  have : 0 ≤ ∑ k, w k := sum_nonneg fun k _ => hw k
  linarith

omit hw ht in
lemma bdd : BddBelow {m | m ∈ Icc (0 : ℝ) 1 ∧ Low w t m} := ⟨0, fun _m hm => hm.1.1⟩

/-- (i) The median rate lies in `[0, 1]`. -/
theorem rmed_mem : rmed w t ∈ Icc (0 : ℝ) 1 :=
  ⟨le_csInf ⟨1, one_mem hw ht⟩ fun _m hm => hm.1.1, csInf_le (bdd (w := w) (t := t)) (one_mem hw ht)⟩

/-- (ii) At least half the weight is at or below it. -/
theorem rmed_low : Low w t (rmed w t) :=
  low_inf hw ⟨1, one_mem hw ht⟩ fun _m hm => hm.2

/-- (ii) At least half the weight is at or above it. -/
theorem rmed_high : High w t (rmed w t) := by
  by_contra hH
  obtain ⟨m', hm0, hlt, hl⟩ := low_of_not_high hw (fun k => (ht k).1) hH
  have hm1 : m' ≤ 1 := hlt.le.trans (rmed_mem hw ht).2
  have := csInf_le (bdd (w := w) (t := t)) (show m' ∈ {m | m ∈ Icc (0 : ℝ) 1 ∧ Low w t m} from ⟨⟨hm0, hm1⟩, hl⟩)
  exact absurd hlt (not_lt.2 this)

/-- (iii) No alternative rate is preferred by a strict majority of the weight. -/
theorem rmed_undefeated {U : ι → ℝ → ℝ}
    (hsp : ∀ k a b, (t k ≤ a ∧ a ≤ b) ∨ (b ≤ a ∧ a ≤ t k) → U k b ≤ U k a) (x : ℝ) :
    ∑ k, w k ≤ 2 * ∑ k ∈ univ.filter (fun k => U k x ≤ U k (rmed w t)), w k := by
  rcases le_total (rmed w t) x with hx | hx
  · have hL := rmed_low hw ht
    unfold Low at hL
    have hsub : univ.filter (fun k => t k ≤ rmed w t) ⊆ univ.filter (fun k => U k x ≤ U k (rmed w t)) :=
      fun k hk => Finset.mem_filter.2 ⟨Finset.mem_univ _, hsp k _ _ (Or.inl ⟨(Finset.mem_filter.1 hk).2, hx⟩)⟩
    have := sum_le_sum_of_subset_of_nonneg hsub fun k _ _ => hw k
    linarith
  · have hH := rmed_high hw ht
    unfold High at hH
    have hsub : univ.filter (fun k => rmed w t ≤ t k) ⊆ univ.filter (fun k => U k x ≤ U k (rmed w t)) :=
      fun k hk => Finset.mem_filter.2 ⟨Finset.mem_univ _, hsp k _ _ (Or.inr ⟨hx, (Finset.mem_filter.1 hk).2⟩)⟩
    have := sum_le_sum_of_subset_of_nonneg hsub fun k _ _ => hw k
    linarith

end

open OverlapUniqueness OverlapHeteroExistence EndogenousCycle InstalledCapital JointLoop PooledLoop
  Reserves OperatingCost OutsideClaims CombinedLoop EndogenousMenu FailureLoop FullCycle NetVote MasterLoop
  NetMaster

/-- (iv) The master loop with a voted retention rate has exactly one path. -/
theorem voted_path {Sx J Hh Ξ : Type*} [Fintype Sx] [Fintype J] [Fintype Hh] [Nonempty Hh]
    {Av : (J → ℝ) → Finset J} {P : ∀ X : J → ℝ, Ξ → (J → ℝ) → Setup Sx (Av X) Hh}
    {oc : ∀ X : J → ℝ, Ξ → Sx → Av X → ℝ} {ω : J → Icc (0 : ℝ) 1} {F : Sx → J → Prop}
    {dS : Sx → J → ℝ} {lr : J → ℝ} (hd1 : ∀ s j, dS s j ≤ 1) (hr0 : ∀ j, 0 ≤ lr j) (hr1 : ∀ j, lr j < 1)
    {wv tv : MSt Hh J → Ξ → Sx → ι → ℝ} (hw : ∀ p ξ s k, 0 ≤ wv p ξ s k)
    (ht : ∀ p ξ s k, tv p ξ s k ∈ Icc (0 : ℝ) 1) {p0 : MSt Hh J} (hp0 : MOk p0)
    (ξ : ℕ → Ξ) (σ : ℕ → Sx) :
    ∃ Pa : ℕ → MSt Hh J,
      (Pa 0 = p0 ∧ ∀ t, NMStep Av P oc ω F dS lr (fun p ξ s => rmed (wv p ξ s) (tv p ξ s))
        (Pa t) (ξ t) (σ t) (Pa (t + 1))) ∧
      (∀ t, MOk (Pa t)) ∧
      ∀ Qa : ℕ → MSt Hh J,
        (Qa 0 = p0 ∧ ∀ t, NMStep Av P oc ω F dS lr (fun p ξ s => rmed (wv p ξ s) (tv p ξ s))
          (Qa t) (ξ t) (σ t) (Qa (t + 1))) → Qa = Pa :=
  nmpath_exists_unique hd1 (fun p ξ s => (rmed_mem (hw p ξ s) (ht p ξ s)).1)
    (fun p ξ s => (rmed_mem (hw p ξ s) (ht p ξ s)).2) hr0 hr1 hp0 ξ σ

end RetentionVote

end

#print axioms RetentionVote.rmed_undefeated
#print axioms RetentionVote.voted_path
